import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B021
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ: Type w₁) where
 data: Env Γ
 holds: (j: Stage)→(Sample→Γ)→Prop
 valid: ∃ j s,Models j data s∧holds j s
 move: ∀ {j s},holds j s→∀ r: Reidx j,holds r.stage (fun i=>s (r i))
private abbrev wdBase: CapturePack Unit where
 data:= empty
 holds _ _:= True
 valid:= ⟨.first,_,models_empty,trivial⟩
 move _ _:= trivial
private abbrev wdPush {Γ: Type w₁} (b: CapturePack Γ) (F: Γ→Type w₂)
   {I: Obj.{w₂}} (x: I)
   (hr: ∀ j s,b.holds j s→Rep j I (fun i=>F (s i)):=by
     intro j s h
     repeat' (change _∧_ at h; obtain ⟨h, hp⟩:= h)
     solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
   CapturePack (Sigma F) where
 data:= push _ F _ b.data x
 holds j u:= b.holds j (fun i=>(u i).1)∧Rep j x (fun i=>(u i).2)
 valid:=by
   obtain ⟨j,s,m,h⟩:= b.valid
   obtain ⟨r,y,k⟩:= (hr j s h).exists_rep x
   exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
 move h r:= ⟨b.move h.1 r,h.2.reidx r⟩
private abbrev wdRead {Γ: Type w₁} (b: CapturePack Γ) (F: Γ→Type w₂)
   (f: ∀ u,F u) {I: Obj.{w₂}}
   (hr: ∀ j s,b.holds j s→Rep j I (fun i=>F (s i)):=by
     intro j s h
     repeat' (change _∧_ at h; obtain ⟨h, hp⟩:= h)
     solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
   I:= read _ F f b.data I (by
     obtain ⟨j,s,m,h⟩:= b.valid
     exact fits _ _ _ _ _ _ m (hr j s h))
end
-- OAI.NumberTheory.RankCircuits.MW.Kite.Basic
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Tally
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC} {V: C.Obj}
def mom (X: V.Flag) (U: V.Sub):= X.moment U/V.dim
def dot (X Y: V.Flag):= X.pair Y/V.dim
def sqDist (X Y: V.Flag):= dot X X+dot Y Y-2*dot X Y
theorem legal_mom: Legal (@mom G _ C V):=by
 exact legal_fun fun _ _ p=>plot_fun fun I r _ q=>(Scale.legal_div_const V.dim).map
   (((Flag.legal_moment.map (legal_auto V I)).app (p.reindex r)).app q)
theorem legal_dot: Legal (@dot G _ C V):=by
 exact legal_fun fun _ _ p=>plot_fun fun I r _ q=>(Scale.legal_div_const V.dim).map
   (((Flag.legal_pair.map (legal_auto V I)).app (p.reindex r)).app q)
theorem legal_sqDist: Legal (@sqDist G _ C V):=by
 refine legal_fun fun _ _ a=>plot_fun fun I r _ b=>?_
 have u:=a.reindex r
 exact (Scale.legal_sub.map ((Scale.legal_add.map ((legal_dot.map u).app u)).app
   ((legal_dot.map b).app b))).app
     ((Scale.legal_mul.map (legal_auto (2:G.R) I)).app ((legal_dot.map u).app b))
variable (X Y: V.Flag)
@[simp] theorem mom_bot: mom X ⊥=0:=by simp [mom]
theorem dot_lift: dot X Y=X.lift (mom Y):=
 (X.lift_div Y.moment _ Y.legal_moment_at).symm
theorem dot_comm: dot X Y=dot Y X:=by unfold dot; rw [Flag.pair_comm]
theorem sqDist_comm: sqDist X Y=sqDist Y X:=by
 unfold sqDist; rw [dot_comm X Y]; (first | linarith | nlinarith | ring | positivity | grind)
@[simp] theorem dot_scale (a ma) :
   dot (X.scale a ma) Y=max (G.res a) 0*dot X Y:=by
 simp only [dot,Flag.scale_pair]; (first | linarith | nlinarith | ring | positivity | grind)
@[simp] theorem mom_scale (a ma U) :
   mom (X.scale a ma) U=max (G.res a) 0*mom X U:=by
 unfold mom Flag.moment; rw [X.lift_scale _ a ma (Flag.legal_dim_at U)]; ring
theorem sqDist_frame {X Y: V.Flag} {F: V.Frame} (x: F.Code X) (y: F.Code Y) :
   sqDist X Y=Scale.sum (fun i=>(x.res i-y.res i)^2*F.mass i)/V.dim:=by
 simp only [sqDist,dot,x.pair x,y.pair y,x.pair y]
 have l (a b:F.index→G.R) (u:Legal a) (v:Legal b):Legal (fun i=>a i*b i*F.mass i):=
   legal_bin Scale.legal_mul (legal_bin Scale.legal_mul u v) F.legal_mass
 have p:=l _ _ x.legal_res x.legal_res
 have q:=l _ _ y.legal_res y.legal_res
 have r:=l _ _ x.legal_res y.legal_res
 rw [←add_div,←mul_div_assoc,←sub_div,←Scale.sum_add p q,←Scale.sum_mul _ r,
   ←Scale.sum_sub (legal_bin Scale.legal_add p q) (legal_bin Scale.legal_mul (legalK 2) r)]
 apply congrArg (fun z=>z/V.dim)
 apply congrArg Scale.sum
 funext i; ring
@[simp] theorem sqDist_shift (a ma):sqDist (X.shift a ma) (Y.shift a ma)=sqDist X Y:=by
 obtain ⟨_,x,y,_⟩:= X.frame Y
 rw [sqDist_frame (x.shift a ma) (y.shift a ma),sqDist_frame x y]
 simp
set_option maxHeartbeats 650000 in
theorem sqDist_clamp {a b} (hy: Y.Within a b) {ma mb} :
   sqDist (X.clamp a b ma mb) Y ≤ sqDist X Y:=by
 obtain ⟨F,x,y,_⟩:= X.frame Y
 rw [sqDist_frame (x.clamp a b ma mb) y,sqDist_frame x y]
 refine div_le_div_of_nonneg_right ?_ V.dim_nonneg
 have l {Z:V.Flag} (c:F.Code Z):Legal (fun i=>(c.res i-y.res i)^2*F.mass i):=
   legal_bin Scale.legal_mul (legal_fun fun _ _ u=>(Scale.legal_pow 2).map
     ((Scale.legal_sub.map (c.legal_res.map u)).app (y.legal_res.map u))) F.legal_mass
 refine Scale.sum_mono (l _) (l _) ?_
 intro i
 rw [Frame.Code.res_clamp]
 rcases (F.mass_nonneg i).eq_or_lt with e|p
 · rw [← e];simp
 have m:= (y.within_iff _ _).mp hy i p
 have a':G.res a ≤ y.res i:=(Scale.res_le_iff ma (y.mod i)).mpr (AlmostLE.of_le m.1)
 have b':y.res i ≤ G.res b:=(Scale.res_le_iff (y.mod i) mb).mpr (AlmostLE.of_le m.2)
 apply mul_le_mul_of_nonneg_right _ p.le
 rcases le_total (x.res i) (G.res a) with l|l
 · rw [max_eq_right l,min_eq_left (a'.trans b')]
   rw [←neg_sq,←neg_sq (x.res i-y.res i),neg_sub,neg_sub]
   exact pow_le_pow_left₀ (sub_nonneg.mpr a') (sub_le_sub_left l _) 2
 rw [max_eq_left l]
 rcases le_total (x.res i) (G.res b) with r|r
 · rw [min_eq_left r]
 rw [min_eq_right r]
 exact pow_le_pow_left₀ (sub_nonneg.mpr b') (sub_le_sub_right r _) 2
variable {X Y}
theorem dot_bound {a} (hx: X.box a) (hy: Y.box a) (p: 0 ≤ a)
   (m: G.Mod a:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]):|dot X Y| ≤ G.res a ^ 2:=by
 unfold dot
 rw [abs_div,abs_of_nonneg V.dim_nonneg]
 rcases V.dim_nonneg.eq_or_lt with e|h
 · rw [←e,div_zero]; exact sq_nonneg _
 exact (div_le_iff₀ h).mpr (hx.pair_bound hy p m)
theorem dot_small {a} {b: G.R} (hx: X.Within a 0) (hy: Y.Within a 0)
   (p: a ≤ 0) (m: (OAI.NumberTheory.RankCircuits.Growth.Grow b.val a 1)):(OAI.NumberTheory.RankCircuits.Growth.Grow b (dot X Y) 1):=by
 have t:G.Mod a:=Grow.change m b.mod
 have h:=dot_bound (a:= -a) (hx.mono (by linarith) (by linarith))
   (hy.mono (by linarith) (by linarith)) (by linarith) t.neg
 rw [Scale.res_neg,neg_sq] at h
 have c:Grow b (G.res a) 1:=by
   change Grow b.val (G.res a).val (1:G.R).val
   rw [Scale.R.val_one]
   have d:Grow b.val (a-(G.res a).val) 1:=
     Grow.of_abs_le (Much.abs_lt (Scale.res_approx t)).le
   simpa only [sub_sub_cancel] using (show Grow b.val (a-(a-(G.res a).val)) 1 from
     by rw [sub_eq_add_neg]; exact m.add ((Grow.of_abs_le (abs_neg _).le).trans d))
 exact Grow.trans (Grow.of_abs_le (h.trans (le_abs_self _))) (by simpa using c.pow 2)
theorem lift_neg_window {a} (hx:X.Within a 0) (p:a ≤ 0) (f)
   (ma:G.Mod a:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) (hf:Legal f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
   X.lift f=lineInt a 0 (fun t=>f (X.cut t)-f ⊤) ma:=by
 have L:Legal (fun t=>f (X.cut t)-f ⊤):=
   legal_fun fun I _ p=>(Scale.legal_sub.map (hf.map (X.legal.map p))).app (legal_auto _ I)
 rw [X.lift_layer f hf,lineInt_layer a 0 _ ma (Scale.mod_zero _) L]
 apply congrArg Piece.integral
 apply Piece.ext
 intro t
 rw [Flag.density_val,Piece.window_val]
 rw [Flag.cut_zero]
 rcases le_or_gt t a with e|e
 · simp [hx.low e,e.trans p,not_lt.mpr e]
 rcases le_or_gt t 0 with w|w
 · rw [ite_eq_left w,ite_eq_left (And.intro e w)]
 · simp [hx.high w,not_le.mpr w]
structure Levy (V:C.Obj) where
 rate:V.Sub→G.R
 legal_rate:Legal rate
 nn (U):0 ≤ rate U
 bot:rate ⊥=0
 top:rate ⊤=0
namespace Levy
variable (h:Levy V) (X:V.Flag)
def cost:G.R:= X.lift h.rate
theorem legal_cost:Legal h.cost:=by
 exact legal_fun fun I _ p=>((Flag.legal_lift.map (legal_auto V I)).app p).app (h.legal_rate I)
theorem nonneg:0 ≤ h.cost X:=by
 exact X.lift_nonneg _ h.nn h.bot h.top h.legal_rate
theorem clamp (a b) {ma mb} :
   h.cost (X.clamp a b ma mb) ≤ h.cost X:=by
 unfold cost
 rw [Flag.lift_layer _ _ h.legal_rate, X.lift_layer _ h.legal_rate]
 apply Piece.integral_le
 intro t
 rw [Flag.density_val,Flag.density_val,Flag.cut_clamp]
 refine sub_le_sub ?_ le_rfl
 split_ifs <;> simp [h.bot,h.top,h.nn]
@[simp] theorem shift (a ma):h.cost (X.shift a ma)=h.cost X:=by
 rw [cost,X.lift_shift _ a ma h.legal_rate]; simp [cost,h.top,h.bot]
@[simp] theorem scale (a ma) :
   h.cost (X.scale a ma)=max (G.res a) 0*h.cost X:=by
 rw [cost,X.lift_scale _ a ma h.legal_rate,cost]
end Levy
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Stage.Tariff
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Square
def tariffSpace (k:NF):Obj:= (readType _ (fun η=>Divisor η.2.K) (wdPush wdBase (fun _=>Square.StationField) k).data)
abbrev Tariff (k:NF):Type:= tariffSpace k
namespace Tariff
open NSA.Pin21
variable {k:NF}
instance:Zero (tariffSpace k):= ⟨(wdRead (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) (fun _=>0))⟩
instance:Add (tariffSpace k):= ⟨fun x y=>(wdRead (wdPush (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) x) (fun η=>Divisor η.1.2.K) y) (fun η=>Divisor η.1.1.2.K) (fun η=>η.1.2+η.2))⟩
instance:Neg (tariffSpace k):= ⟨fun x=>(wdRead (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) x) (fun η=>Divisor η.1.2.K) (fun η=>-η.2))⟩
instance:Sub (tariffSpace k):= ⟨fun x y=>(wdRead (wdPush (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) x) (fun η=>Divisor η.1.2.K) y) (fun η=>Divisor η.1.1.2.K) (fun η=>η.1.2-η.2))⟩
instance:LE (tariffSpace k):= ⟨fun x y=>(readProp _ (fun η=>η.1.2 ≤ η.2) (wdPush (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) x) (fun η=>Divisor η.1.2.K) y).data)⟩
instance:LT (tariffSpace k):= ⟨fun x y=>(readProp _ (fun η=>η.1.2<η.2) (wdPush (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) x) (fun η=>Divisor η.1.2.K) y).data)⟩
instance:PartialOrder (tariffSpace k) where
 le_refl x:=by
   refine (ask (ad (ad start k) x) _).use ?_
   rintro ⟨⟨_,k⟩,x⟩
   exact le_rfl
 le_trans x y z:=by
   refine (ask (ad (ad (ad (ad start k) x) y) z) _).use ?_
   rintro ⟨⟨⟨⟨_,k⟩,x⟩,y⟩,z⟩
   exact le_trans
 lt_iff_le_not_ge x y:=by
   refine (ask (ad (ad (ad start k) x) y) _).use ?_
   rintro ⟨⟨⟨_,k⟩,x⟩,y⟩
   exact lt_iff_le_not_ge
 le_antisymm x y:=by
   refine (ask (ad (ad (ad start k) x) y) _).use ?_
   rintro ⟨⟨⟨_,k⟩,x⟩,y⟩
   exact le_antisymm
instance:AddCommGroup (tariffSpace k):= {
 nsmul:= nsmulRec
 zsmul:=zsmulRec, add_assoc x y z:=by
   refine (ask (ad (ad (ad (ad start k) x) y) z) _).use ?_
   rintro ⟨⟨⟨⟨_,k⟩,x⟩,y⟩,z⟩
   exact add_assoc ..
 zero_add x:=by
   refine (ask (ad (ad start k) x) _).use ?_
   rintro ⟨⟨_,k⟩,x⟩
   exact zero_add x, add_zero x:=by
   refine (ask (ad (ad start k) x) _).use ?_
   rintro ⟨⟨_,k⟩,x⟩
   exact add_zero x, add_comm x y:=by
   refine (ask (ad (ad (ad start k) x) y) _).use ?_
   rintro ⟨⟨⟨_,k⟩,x⟩,y⟩
   exact add_comm ..
 neg_add_cancel x:=by
   refine (ask (ad (ad start k) x) _).use ?_
   rintro ⟨⟨_,k⟩,x⟩
   exact neg_add_cancel x
 sub_eq_add_neg x y:=by
   refine (ask (ad (ad (ad start k) x) y) _).use ?_
   rintro ⟨⟨⟨_,k⟩,x⟩,y⟩
   exact sub_eq_add_neg .. }
instance:IsOrderedAddMonoid (tariffSpace k):= { add_le_add_left a b:=by refine (ask (ad (ad (ad start k) a) b) _).use ?_; rintro ⟨⟨⟨_,k⟩,a⟩,b⟩; exact add_le_add_left }
def deg (D:Tariff k):(fixed ℝ):= (wdRead (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) D) (fun _=>ℝ) (fun η=>η.2.deg))
def posD (D:Tariff k):Tariff k:= (wdRead (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) D) (fun η=>Divisor η.1.2.K) (fun η=>η.2 ⊔ 0))
def prin (x:k.K):Tariff k:= (wdRead (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>η.2.K) x) (fun η=>Divisor η.1.2.K) (fun η=>Divisor.prin η.2))
def arch (r:(fixed ℝ)):Tariff k:= (wdRead (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun _=>ℝ) r) (fun η=>Divisor η.1.2.K) (fun η=>Divisor.arch η.2))
def Cost (D:Tariff k) (x:k.K):= (readProp _ (fun η=>η.1.2.Cost η.2) (wdPush (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) D) (fun η=>η.1.2.K) x).data)
def Apart (D E:Tariff k):= (readProp _ (fun η=>η.1.2 ⊓ η.2 ≤ 0) (wdPush (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>Divisor η.2.K) D) (fun η=>Divisor η.1.2.K) E).data)
def logHt (x:k.K):(fixed ℝ):= (wdRead (wdPush (wdPush wdBase (fun _=>Square.StationField) k) (fun η=>η.2.K) x) (fun _=>ℝ) (fun η=>ht η.2))
def hurdle (k:NF):(fixed ℝ):= (wdRead (wdPush wdBase (fun _=>Square.StationField) k) (fun _=>ℝ) (fun η=>adelicCost η.2.K))
@[simp] theorem deg_zero:(0:Tariff k).deg=0:=by
 refine (ask (ad start k) _).use ?_
 rintro ⟨_,k⟩
 simp
@[simp] theorem deg_add (D E:Tariff k):(D+E).deg=D.deg+E.deg:=by
 refine (ask (ad (ad (ad start k) D) E) _).use ?_
 rintro ⟨⟨⟨_,k⟩,D⟩,E⟩
 simp
@[simp] theorem deg_neg (D:Tariff k):(-D).deg = -D.deg:=by
 refine (ask (ad (ad start k) D) _).use ?_
 rintro ⟨⟨_,k⟩,D⟩
 simp
@[simp] theorem deg_sub (D E:Tariff k):(D-E).deg=D.deg-E.deg:=by
 refine (ask (ad (ad (ad start k) D) E) _).use ?_
 rintro ⟨⟨⟨_,k⟩,D⟩,E⟩
 simp
@[simp] theorem deg_arch (r:(fixed ℝ)):(arch r:Tariff k).deg=r:=by
 refine (ask (ad (ad start k) r) _).use ?_
 rintro ⟨⟨_,k⟩,r⟩
 simp
@[simp] theorem deg_prin (x:k.K):(prin x).deg=0:=by
 refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩
 simp
@[simp] theorem arch_zero:(arch 0:Tariff k)=0:=by
 refine (ask (ad start k) _).use ?_
 rintro ⟨_,k⟩
 simp
@[simp] theorem arch_add (r s:(fixed ℝ)):(arch (r+s):Tariff k)=arch r+arch s:=by
 refine (ask (ad (ad (ad start k) r) s) _).use ?_
 rintro ⟨⟨⟨_,k⟩,r⟩,s⟩
 simp
@[simp] theorem arch_sub (r s:(fixed ℝ)):(arch (r-s):Tariff k)=arch r-arch s:=by
 refine (ask (ad (ad (ad start k) r) s) _).use ?_
 rintro ⟨⟨⟨_,k⟩,r⟩,s⟩
 simp
@[simp] theorem arch_neg (r:(fixed ℝ)):(arch (-r):Tariff k) = -arch r:=by
 refine (ask (ad (ad start k) r) _).use ?_
 rintro ⟨⟨_,k⟩,r⟩
 simp
@[simp] theorem logHt_mul (x y:k.K):logHt (x*y) ≤ logHt x+logHt y:=by
 refine (ask (ad (ad (ad start k) x) y) _).use ?_
 rintro ⟨⟨⟨_,k⟩,x⟩,y⟩
 exact ht_mul_le _ _
@[simp] theorem logHt_inv (x:k.K):logHt x⁻¹=logHt x:=by
 refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩
 simp
@[simp] theorem logHt_one:logHt (1:k.K)=0:=by
 refine (ask (ad start k) _).use ?_
 rintro ⟨_,k⟩
 simp
theorem logHt_nn (x:k.K):0 ≤ logHt x:=by
 refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩
 exact ht_nonneg _
variable {D E:Tariff k} {x y:k.K}
theorem deg_mono (h:D ≤ E):D.deg ≤ E.deg:=by
 revert h
 refine (ask (ad (ad (ad start k) D) E) _).use ?_
 rintro ⟨⟨⟨_,k⟩,D⟩,E⟩ h
 exact Divisor.deg_mono h
theorem deg_nn (h:0 ≤ D):0 ≤ D.deg:=by simpa using deg_mono h
theorem arch_mono {r s} (h:r ≤ s):(arch r:Tariff k) ≤ arch s:=by
 revert h
 refine (ask (ad (ad (ad start k) r) s) _).use ?_
 rintro ⟨⟨⟨_,k⟩,r⟩,s⟩ h
 exact Divisor.arch_mono h
theorem arch_nn {r} (h:0 ≤ r):(0:Tariff k) ≤ arch r:=by
 simpa using arch_mono (k:=k) h
theorem le_posD (D:Tariff k):D ≤ D.posD:=by
 refine (ask (ad (ad start k) D) _).use ?_
 rintro ⟨⟨_,k⟩,D⟩
 exact le_sup_left
theorem posD_nn (D:Tariff k):0 ≤ D.posD:=by
 refine (ask (ad (ad start k) D) _).use ?_
 rintro ⟨⟨_,k⟩,D⟩
 exact le_sup_right
theorem posD_le (h:D ≤ E) (h':0 ≤ E):D.posD ≤ E:=by
 revert h h'
 refine (ask (ad (ad (ad start k) D) E) _).use ?_
 rintro ⟨⟨⟨_,k⟩,D⟩,E⟩ h h'
 exact sup_le h h'
theorem posD_eq (h:0 ≤ D):D.posD=D:=
 (posD_le le_rfl h).antisymm D.le_posD
theorem posD_neg (D:Tariff k):(-D).posD=D.posD-D:=by
 refine (ask (ad (ad start k) D) _).use ?_
 rintro ⟨⟨_,k⟩,D⟩
 apply Divisor.ext
 intro v
 simp only [Divisor.sup_apply,Divisor.neg_apply,Divisor.zero_apply,Divisor.sub_apply,max_def]
 split_ifs <;> linarith
theorem cost_prin (x:k.K):(prin x).Cost x:=by
 refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩
 exact Divisor.cost_prin _
theorem Cost.prin_le (h:D.Cost x) (n:x≠0):prin x ≤ D:=by
 revert h n
 refine (ask (ad (ad (ad start k) D) x) _).use ?_
 rintro ⟨⟨⟨_,k⟩,D⟩,x⟩ h n
 exact (Divisor.cost_iff n).mp h
theorem Cost.mono (h:D.Cost x) (e:D ≤ E):E.Cost x:=by
 revert h e
 refine (ask (ad (ad (ad (ad start k) D) E) x) _).use ?_
 rintro ⟨⟨⟨⟨_,k⟩,D⟩,E⟩,x⟩ h e
 exact h.mono e
theorem Cost.mul (h:D.Cost x) (e:E.Cost y):(D+E).Cost (x*y):=by
 revert h e
 refine (ask (ad (ad (ad (ad (ad start k) D) E) x) y) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,k⟩,D⟩,E⟩,x⟩,y⟩ h e
 exact h.mul e
theorem Cost.deg_nn (h:D.Cost x) (n:x≠0):0 ≤ D.deg:=by
 simpa using deg_mono (h.prin_le n)
theorem Cost.ht (h:D.Cost x):logHt x ≤ D.posD.deg:=by
 revert h
 refine (ask (ad (ad (ad start k) D) x) _).use ?_
 rintro ⟨⟨⟨_,k⟩,D⟩,x⟩ h
 exact (h.mono le_sup_left).ht_le le_sup_right
theorem cost_one:(0:Tariff k).Cost 1:=by
 refine (ask (ad start k) _).use ?_
 rintro ⟨_,k⟩
 simpa using Divisor.cost_prin (1:k.K)
@[simp] theorem prin_one:prin (1:k.K)=0:=by
 refine (ask (ad start k) _).use ?_
 rintro ⟨_,k⟩
 simp
@[simp] theorem prin_inv:prin x⁻¹ = -prin x:=by
 refine (ask (ad (ad start k) x) _).use ?_
 rintro ⟨⟨_,k⟩,x⟩
 simp
theorem cost_arch {r}:(arch r).Cost x↔NF.Whole x∧(0 ≤ r→NF.home x ≤ r)∧(x≠0→0 ≤ r):=by
 constructor
 · intro h
   refine ⟨?_,?_,fun n=>by simpa using h.deg_nn n⟩
   · revert h
     refine (ask (ad (ad (ad start k) r) x) _).use ?_
     rintro ⟨⟨⟨_,k⟩,r⟩,x⟩ h
     exact (Divisor.cost_arch.mp h).1
   · revert h
     refine (ask (ad (ad (ad start k) r) x) _).use ?_
     rintro ⟨⟨⟨_,k⟩,r⟩,x⟩ h
     exact fun hr=>house_le.mpr ⟨hr,(Divisor.cost_arch.mp h).2⟩
 · refine (ask (ad (ad (ad start k) r) x) _).use ?_
   rintro ⟨⟨⟨_,k⟩,r⟩,x⟩
   rintro ⟨i,e,n⟩
   by_cases h:x=0
   · simp [h]
   exact Divisor.cost_arch.mpr ⟨i,(house_le.mp (e (n h))).2⟩
theorem small [PlaceAPI] (D:Tariff k) (h:hurdle k ≤ D.deg):∃ x≠0,D.Cost x:=by
 revert h
 refine (ask (ad (ad start k) D) _).use ?_
 rintro ⟨⟨_,k⟩,D⟩ h
 exact D.small h
end Tariff
end OAI.NumberTheory.RankCircuits.MW
end
end
section
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLE, Much → pinMuch
-- OAI.NumberTheory.RankCircuits.MW.Ticket.Book
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj
variable {G:Scale}
structure Book {κC:HX.Sig G} (C:HX G κC) where
 unit:G.R
 unit_pos:0 < unit
 r:G.R
 slope:G.R
 Label:C.Obj→Type 1
 space:Space.{2}
 [law: ∀ X,Law (Label X) space]
 [allLegal: ∀ X,AllLegal (Label X)]
 d' {X}:Label X→X.Sub→G.R
 prod' {X Y}:Label X→Label Y→Label ((HX.Obj.prod X Y))
 arrow {X Y}:Label X→Label Y→((HX.Hom X Y))→Prop
 legal_d:Legal @d'
 legal_prod:Legal @prod'
 d_bot' {X} (a:Label X):d' a ⊥=0
 slope_mono {X} (a:Label X):Monotone (fun U=>d' a U+slope*(U.dim/unit))
 prod_add {X Y} (a:Label X) (b:Label Y) (U V) :
   (pinEq r (d' (prod' a b) (U.prod V)) (d' a U+d' b V))
 grade {X Y} {a:Label X} {b:Label Y} {f}:arrow a b f→∀ U V,
   (pinLE r (d' a U+d' b V) (d' a (f.stop U V)+d' b (f.pass U V)))
 id {X} (a:Label X):arrow a a (Hom.id X)
 comp {X Y Z} {a:Label X} {b:Label Y} {c:Label Z} {f g} :
   arrow b c g→arrow a b f→arrow a c (g.comp f)
 zero {X Y} (a:Label X) (b:Label Y):arrow a b 0
 neg {X Y} {a:Label X} {b:Label Y} {f} :
   arrow a b f→arrow a b (-f)
 add {X Y} {a:Label X} {b:Label Y} {f g} :
   arrow a b f→arrow a b g→arrow a b (f+g)
 inl {X Y} (a:Label X) (b:Label Y):arrow a (prod' a b) (Hom.inl X Y)
 inr {X Y} (a:Label X) (b:Label Y):arrow b (prod' a b) (Hom.inr X Y)
 fst {X Y} (a:Label X) (b:Label Y):arrow (prod' a b) a (Hom.fst X Y)
 snd {X Y} (a:Label X) (b:Label Y):arrow (prod' a b) b (Hom.snd X Y)
namespace Book
instance {κC:HX.Sig G} {C:HX G κC} (b:Book C) (X:C.Obj):Law (b.Label X) b.space:= b.law X
instance {κC:HX.Sig G} {C:HX G κC} (b:Book C) (X:C.Obj):AllLegal (b.Label X):= b.allLegal X
variable {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X Y Z:C.Obj}
section
open scoped Sizes
variable (B) (U V W:X.Sub)
def len:G.R:= U.dim/B.unit
def leak:G.R:= U.leak V/B.unit
theorem legal_len:Legal (fun {X}=>@len G _ C B X):=by
 exact legal_fun fun _ _ x=>plot_fun fun _ r _ u=>
   (Scale.legal_div_const B.unit).map ((Sub.legal_dim.map (x.reindex r)).app u)
theorem legal_leak:Legal (fun {X}=>@leak G _ C B X):=by
 exact legal_fun fun _ _ x=>plot_fun fun _ r _ u=>plot_fun fun _ s _ w=>
   (Scale.legal_div_const B.unit).map
     (((Sub.legal_leak.map ((x.reindex r).reindex s)).app (u.reindex s)).app w)
theorem len_nn:0 ≤ B.len U:= div_nonneg U.dim_nonneg B.unit_pos.le
theorem leak_nn:0 ≤ B.leak U V:= div_nonneg (U.leak_nonneg V) B.unit_pos.le
theorem len_mono:Monotone (B.len (X:= X)):=by
 intro A D h
 exact div_le_div_of_nonneg_right (Sub.dim_mono h) B.unit_pos.le
theorem leak_inf:B.leak U V=B.len U-B.len (U ⊓ V):=by
 unfold leak len Sub.leak; rw [sub_div]
theorem leak_sup:B.leak U V=B.len (U ⊔ V)-B.len V:=by
 unfold leak len; rw [U.leak_eq V,sub_div]
theorem len_inf_sup:B.len (U ⊓ V)+B.len (U ⊔ V)=B.len U+B.len V:=by
 unfold len; rw [← add_div,← add_div,U.dim_inf_add_sup V]
@[simp] theorem len_bot:B.len (⊥:X.Sub)=0:=by simp [len]
@[simp] theorem len_prod (D:Y.Sub):B.len (U.prod D)=B.len U+B.len D:=by
 unfold len; rw [U.dim_prod D,add_div]
theorem len_stop_pass (f:(HX.Hom X Y)) (A D) :
   B.len (f.stop A D)+B.len (f.pass A D)=B.len A+B.len D:=by
 unfold len; rw [← add_div,← add_div,f.dim_stop_pass A D]
end
namespace Label
def prod (a:B.Label X) (b:B.Label Y):B.Label ((HX.Obj.prod X Y)):= B.prod' a b
def Arrow (a:B.Label X) (b:B.Label Y):((HX.Hom X Y))→Prop:= B.arrow a b
theorem legal_prod:Legal (@prod G _ C B):= B.legal_prod
variable (a:B.Label X) (b:B.Label Y) (c:B.Label Z)
theorem arrow_id:a.Arrow a (Hom.id _):= B.id _
theorem arrow_zero:a.Arrow b 0:= B.zero ..
theorem arrow_inl:a.Arrow (a.prod b) (Hom.inl X Y):= B.inl ..
theorem arrow_inr:b.Arrow (a.prod b) (Hom.inr X Y):= B.inr ..
theorem arrow_fst:(a.prod b).Arrow a (Hom.fst X Y):= B.fst ..
theorem arrow_snd:(a.prod b).Arrow b (Hom.snd X Y):= B.snd ..
namespace Arrow
variable {a b c}
theorem comp {g f}:b.Arrow c g→a.Arrow b f→a.Arrow c (g.comp f):=
 B.comp
theorem add {f g}:a.Arrow b f→a.Arrow b g→a.Arrow b (f+g):=
 B.add
theorem neg {f}:a.Arrow b f→a.Arrow b (-f):= B.neg
theorem pair {f g} (hf:a.Arrow b f) (hg:a.Arrow c g) :
   a.Arrow (b.prod c) (f.pair g):=by
 have e:f.pair g=(Hom.inl Y Z).comp f+(Hom.inr Y Z).comp g:=by apply Hom.ext; intro x; apply El.ext_iff.mpr; constructor <;> simp
 exact e.symm ▸ ((b.arrow_inl c).comp hf).add ((b.arrow_inr c).comp hg)
theorem copair {f g} (hf:a.Arrow c f) (hg:b.Arrow c g) :
   (a.prod b).Arrow c (f.copair g):=
 (hf.comp (arrow_fst ..)).add (hg.comp (arrow_snd ..))
end Arrow
theorem Arrow.prod {W:C.Obj} {a b c} {d:B.Label W} {f g}
   (hf:(a:B.Label X).Arrow (c:B.Label Z) f) (hg:(b:B.Label Y).Arrow d g) :
   (a.prod b).Arrow (c.prod d) (f.prod g):=
 (hf.comp (arrow_fst ..)).pair (hg.comp (arrow_snd ..))
def d:X.Sub→G.R:= B.d' a
theorem legal_d:Legal (@d G _ C B):= B.legal_d
@[simp] theorem d_bot:a.d ⊥=0:= B.d_bot' a
theorem d_prod (U V):(pinEq B.r ((a.prod b).d (U.prod V)) (a.d U+b.d V)):=
 B.prod_add a b U V
variable {a b} in
theorem Arrow.grade {f} (h:a.Arrow b f) (U V) :
   (pinLE B.r (a.d U+b.d V) (a.d (f.stop U V)+b.d (f.pass U V))):=
 B.grade h U V
theorem supermod (U V) :
   (pinLE B.r (a.d U+a.d V) (a.d (U ⊓ V)+a.d (U ⊔ V))):=by
 simpa only [Hom.id_stop,Hom.id_pass] using a.arrow_id.grade U V
variable {a b} in
theorem Arrow.image {f} (h:a.Arrow b f) (U) :
   (pinLE B.r (a.d U) (a.d (U ⊓ f.ker)+b.d (f.image U))):=by
 simpa [Hom.stop,Hom.pass] using h.grade U ⊥
variable {a b} in
theorem Arrow.inject {f} (h:a.Arrow b f) (hi:f.Injective) (U) :
   (pinLE B.r (a.d U) (b.d (f.image U))):=by
 simpa [hi.ker] using h.image U
def g (U:X.Sub):G.R:= a.d U+B.slope*B.len U
theorem legal_g:Legal (@g G _ C B):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ a=>plot_fun fun W t _ u=>?_
 have v:=(x.reindex r).reindex t
 exact (Scale.legal_add.map (((legal_d.map v).app (a.reindex t)).app u)).app
   ((Scale.legal_mul.map (legal_auto B.slope W)).app (((legal_len B).map v).app u))
theorem mono:Monotone a.g:= B.slope_mono a
@[simp] theorem g_bot:a.g ⊥=0:=by simp [g]
theorem g_prod (U V):(pinEq B.r ((a.prod b).g (U.prod V)) (a.g U+b.g V)):=by
 unfold g
 rw [len_prod,mul_add]
 unfold pinEq
 rw [show (a.prod b).d (U.prod V)+(B.slope*B.len U+B.slope*B.len V)-
   (a.d U+B.slope*B.len U+(b.d V+B.slope*B.len V))=
   (a.prod b).d (U.prod V)-(a.d U+b.d V) by ring]
 exact a.d_prod b U V
variable {a b} in
theorem Arrow.gap {f} (_h:a.Arrow b f) (U V) :
   b.g (f.pass U V)-b.g V-(a.g U-a.g (f.stop U V)) =
     b.d (f.pass U V)-b.d V-(a.d U-a.d (f.stop U V)):=by
 unfold g
 linear_combination B.slope*B.len_stop_pass f U V
variable {a b}
theorem Arrow.grade_g {f} (h:a.Arrow b f) (U V) :
   (pinLE B.r (a.g U+b.g V) (a.g (f.stop U V)+b.g (f.pass U V))):=by
 unfold pinLE
 rw [show a.g U+b.g V-(a.g (f.stop U V)+b.g (f.pass U V))=
   a.d U+b.d V-(a.d (f.stop U V)+b.d (f.pass U V)) by linarith only [h.gap U V]]
 exact h.grade U V
theorem Arrow.rect {f} (h:a.Arrow b f)
   {U U':X.Sub} {V V':Y.Sub}
   (i:V ≤ V') (send:f.image U' ≤ V') (back:f.stop U' V ≤ U) :
   (pinLE B.r (a.g U' - a.g U) (b.g V' - b.g V)):=by
 have z:f.pass U' V ≤ V':= sup_le send i
 refine Grow.trans_much (Grow.of_abs_le ?_) (h.grade_g U' V)
 rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg (le_max_right _ _)]
 exact max_le_max (by linarith only [a.mono back,b.mono z]) le_rfl
theorem Arrow.graph {f} (h:a.Arrow b f)
   {U:X.Sub} {V:Y.Sub}
   (send:f.image U ≤ V) (back:U ⊓ f.ker ≤ ⊥) :
   (pinLE B.r (a.g U) (b.g V)):=by
 have e:= h.rect (V:= ⊥) (U:= ⊥) bot_le send (by simpa [Hom.stop] using back)
 simpa using e
end Label
namespace Label
def Cheap (a:B.Label X) (U:X.Sub):Prop:=
 (OAI.NumberTheory.RankCircuits.Growth.Grow B.r (a.d U) 1)
theorem cheap_bot (a:B.Label X):a.Cheap ⊥:=by
 unfold Cheap; rw [d_bot]; exact Grow.zero _
structure Solid (a:B.Label X):Prop where
 len:(OAI.NumberTheory.RankCircuits.Growth.Grow B.r (B.len (⊤:X.Sub)) 1)
 upper (U):(OAI.NumberTheory.RankCircuits.Growth.Grow B.r (max (a.d U) 0) 1)
 top:a.Cheap ⊤
variable {a:B.Label X} {b:B.Label Y}
theorem Solid.len_cut (h:a.Solid) (U:X.Sub):(OAI.NumberTheory.RankCircuits.Growth.Grow B.r (B.len U) 1):=by
 refine Grow.trans (Grow.of_abs_le ?_) h.len
 rw [abs_of_nonneg (B.len_nn U),abs_of_nonneg (B.len_nn _)]
 exact B.len_mono le_top
theorem Cheap.prod {U V} (h:a.Cheap U) (k:b.Cheap V) :
   (a.prod b).Cheap (U.prod V):=by
 exact AlmostEq.bounded (a.d_prod b U V) (Grow.add h k)
theorem Solid.cut (sa:a.Solid) (sb:b.Solid) {f} (h:a.Arrow b f)
   {U V} (u:a.Cheap U) (v:b.Cheap V) :
   a.Cheap (f.stop U V)∧b.Cheap (f.pass U V):=by
 let x:=a.d (f.stop U V)
 let y:=b.d (f.pass U V)
 let z:=max (a.d U+b.d V-(x+y)) 0
 have gz:Grow B.r z 1:=Much.grow (h.grade U V)
 have ga:Grow B.r |a.d U| 1:=(Grow.of_abs_le (abs_abs _).le).trans u
 have gb:Grow B.r |b.d V| 1:=(Grow.of_abs_le (abs_abs _).le).trans v
 let w:=max x 0+max y 0+z + |a.d U| + |b.d V|
 have gw:Grow B.r w 1:=((((sa.upper _).add (sb.upper _)).add gz).add ga).add gb
 have ex:=le_max_left x 0
 have ey:=le_max_left y 0
 have ez:a.d U+b.d V-(x+y) ≤ z:=le_max_left _ _
 have nx:=le_max_right x 0
 have ny:=le_max_right y 0
 have nz:0 ≤ z:=le_max_right _ _
 have wa:=neg_le_abs (a.d U)
 have wb:=neg_le_abs (b.d V)
 have na:=abs_nonneg (a.d U)
 have nb:=abs_nonneg (b.d V)
 suffices |x| ≤ w∧|y| ≤ w from ⟨(Grow.of_abs_le (this.1.trans (le_abs_self _))).trans gw,
   (Grow.of_abs_le (this.2.trans (le_abs_self _))).trans gw⟩
 unfold w
 rw [abs_le,abs_le]
 constructor <;> constructor <;> linarith only [ex,ey,ez,nx,ny,nz,wa,wb,na,nb]
theorem Solid.inf (sa:a.Solid) {U V} (u:a.Cheap U) (v:a.Cheap V) :
   a.Cheap (U ⊓ V):=by
 simpa only [Hom.id_stop] using (sa.cut sa a.arrow_id u v).1
theorem Solid.sup (sa:a.Solid) {U V} (u:a.Cheap U) (v:a.Cheap V) :
   a.Cheap (U ⊔ V):=by
 simpa only [Hom.id_pass] using (sa.cut sa a.arrow_id u v).2
theorem Solid.image (sa:a.Solid) (sb:b.Solid) {f} (h:a.Arrow b f)
   {U} (u:a.Cheap U):b.Cheap (f.image U):=by
 simpa [Hom.pass] using (sa.cut sb h u b.cheap_bot).2
end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Desk.Frame
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [C.Compact]
variable {t:Roof G} {W:Curve C H t} [W.Graded]
variable {X Y Z:C.Obj}
structure Desk (W:Curve C H t) where
 r:G.R
 r_limit:t.r.Mod r
 unit:G.R
 unit_good:0 < unit∧t.r.Mod unit∧t.r.Mod unit⁻¹
 mult:G.R
 mult_good:0 < mult∧t.r.Mod mult∧t.r.Mod mult⁻¹
 k:t.Speed
 high:(pinMuch r 1 (mult*k.rate*unit))
namespace Desk
variable {D:Desk W}
structure Label (_D:Desk W) (X:C.Obj) where
 hot:HPrime→H.Obj
 a:W.Bundle X hot
 frame:X.Aut
namespace Label
def space (_D:Desk W):Space.{2}:=
 ((internalSpace Dyn.{0}).hom ((internalSpace Dyn.{1}).prod
   (H.zoneSpace.prod H.zoneSpace))).prod (W.space.prod C.zoneSpace)
instance:Law (D.Label X) (space D):=
 Law.pull (β:= Σ h,W.Bundle X h × X.Aut) (fun x=>⟨x.hot,x.a,x.frame⟩)
instance:AllLegal (D.Label X):=
 ⟨fun x I=>⟨x.a.legal_hot I,legal_all x.a I,legal_all x.frame I⟩⟩
theorem legal_mk:Legal (@mk G _ C _ H t W D):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ h=>plot_fun fun _ r _ a=>plot_fun fun _ s _ f=>
   ⟨(h.reindex r).reindex s,a.reindex s,f⟩
theorem legal_hot:Legal (@hot G _ C _ H t W D):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ ha=>ha.1
theorem legal_a:Legal (@a G _ C _ H t W D):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ ha=>ha.2.1
theorem legal_frame:Legal (@frame G _ C _ H t W D):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ ha=>ha.2.2
variable (A:D.Label X) (B:D.Label Y)
def product:D.Label ((HX.Obj.prod X Y)):=
 ⟨_,Bundle.prod A.a B.a,⟨A.frame.hom.prod B.frame.hom,by
   constructor
   · intro s x y h
     simpa [El.ext_iff] using h
   · intro s x
     exact ⟨(A.frame.symm x.fst).pair (B.frame.symm x.snd),by simp⟩⟩⟩
theorem legal_product:Legal (fun {X Y}=>@product G _ C _ H t W X Y D):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ y=>plot_fun fun _ s _ a=>plot_fun fun _ t _ b=>?_
 have X:=((x.reindex r).reindex s).reindex t
 have Y:=(y.reindex s).reindex t
 have A:=a.reindex t
 refine ⟨plot_fun (fun _ w _ i=>((Obj.legal_prod.map (((legal_hot.map X |>.app A).reindex w).app i)).app
   (((legal_hot.map Y |>.app b).reindex w).app i))),?_,?_⟩
 · exact ((((((Bundle.legal_prod (W:=W)).map X).app Y).app A.1).app b.1).app A.2.1).app b.2.1
 · exact (((((Hom.legal_prod.map X).app X).app Y).app Y).app A.2.2).app b.2.2
@[simp] theorem product_a:(A.product B).a=(Bundle.prod A.a B.a):= rfl
@[simp] theorem product_frame_apply {s} (x:((HX.Obj.prod X Y)).El s) :
   (A.product B).frame x=(A.frame x.fst).pair (B.frame x.snd):=
 Hom.prod_apply ..
@[simp] theorem product_image (U:X.Sub) (V:Y.Sub) :
   (A.product B).frame.image (U.prod V) =
     (A.frame.image U).prod (B.frame.image V):=by
 rw [← (A.product B).frame.image_preimage ((A.frame.image U).prod _)]
 congr 1
 apply Sub.ext; intro x; simp
def dress (f:(HX.Hom X Y)):=
 B.frame.hom.comp (f.comp A.frame.symm.hom)
@[simp] theorem dress_apply (f:(HX.Hom X Y)) {s} (x:X.El s) :
   (A.dress B f) x=B.frame (f (A.frame.symm x)):=by simp [dress]
theorem dress_eq (f g:(HX.Hom X Y))
   (h: ∀ ⦃s⦄ (x:X.El s),B.frame (f x)=g (A.frame x)) :
   A.dress B f=g:=by apply Hom.ext; intro x; simp [h]
theorem dress_image (f:(HX.Hom X Y)) (U:X.Sub) :
   (A.dress B f).image (A.frame.image U)=B.frame.image (f.image U):=by
 simp [dress,Hom.image_comp]
theorem dress_pass (f:(HX.Hom X Y)) (U:X.Sub) (V:Y.Sub) :
   (A.dress B f).pass (A.frame.image U) (B.frame.image V)=B.frame.image (f.pass U V):=by
 simp [Hom.pass,dress_image,Hom.image_sup]
theorem dress_stop (f:(HX.Hom X Y)) (U:X.Sub) (V:Y.Sub) :
   (A.dress B f).stop (A.frame.image U) (B.frame.image V)=A.frame.image (f.stop U V):=by
 simp [dress,Hom.stop,Iso.image_inf,Hom.preimage_comp,Iso.preimage_eq]
def raw (U:X.Sub):G.R:=
 D.mult*A.a.d (A.frame.image U)
theorem legal_raw:Legal (fun {X}=>@raw G _ C _ H t W X D):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ a=>plot_fun fun V s _ u=>?_
 have X:=(x.reindex r).reindex s
 have A:=a.reindex s
 have j:=((((Hom.legal_image.map X).app X).app A.2.2).app u)
 have g:=((((((Bundle.legal_d (W:=W)).map X).app A.1).app A.2.1).app j).app (legal_auto t.fast V))
 exact (Scale.legal_mul.map (legal_auto D.mult V)).app g
def Flow (f:(HX.Hom X Y)):Prop:=
 (pinLE D.r (D.mult*A.a.pole B.a (A.dress B f)) 0)
end Label
variable (D)
def slope:G.R:= D.mult*D.k.rate*D.unit
theorem slope_nn:0 ≤ D.slope:=mul_nonneg (mul_nonneg D.mult_good.1.le D.k.nonneg) D.unit_good.1.le
theorem slope_high:(pinMuch D.r 1 D.slope):= D.high
theorem unit_pos:0 < D.unit:= D.unit_good.1
theorem mult_pos:0 < D.mult:= D.mult_good.1
namespace Bounds
end Bounds
open scoped Bounds
private theorem scale_transfer {g:Scale} {r m x y:G.R}
   (hr:g.Mod r.val) (hm:g.Mod m.val) (p:0 < m)
   (h:AlmostLE g.v x.val y.val):pinLE r (m*x) (m*y):=by
 have u:0 ≤ m.val:=(D37.positive38 p).le
 intro e
 have z:Grow r.val 1 (max (m.val*x.val-m.val*y.val) 0):=
   (RTrop.grow r 1 (max (m*x-m*y) 0)).mp e
 exact h.mul_left_nonneg u hm (z.change hr)
theorem scale_le {x y:G.R} (h:(pinLE t.h.v x y)) :
   (pinLE D.r (D.mult*x) (D.mult*y)):=
 scale_transfer (g:=t.h) (r:=D.r) (m:=D.mult) (x:=x) (y:=y)
   (D.r_limit.mono t.gaps.2.1.le) (D.mult_good.2.1.mono t.gaps.2.1.le) D.mult_pos h
theorem scale_eq {x y:G.R} (h:(pinEq t.h.v x y)) :
   (pinEq D.r (D.mult*x) (D.mult*y)):=
 AlmostLE.antisymm (D.scale_le (AlmostEq.le h)) (D.scale_le (AlmostEq.le (AlmostEq.symm h)))
theorem scale_split {x y z:G.R} (h:(pinLE t.h.v x (y+z))) :
   (pinLE D.r (D.mult*x) (D.mult*y+D.mult*z)):=by
 rw [← mul_add]; exact D.scale_le h
theorem scale_strip {x y z:G.R} (hz:(pinLE D.r (D.mult*z) 0)) (h:(pinLE t.h.v x (y+z))) :
   (pinLE D.r (D.mult*x) (D.mult*y)):=by
 apply AlmostLE.trans (D.scale_split h)
 simpa only [add_zero] using AlmostLE.add (AlmostLE.refl (D.mult*y)) hz
variable {D}
namespace Label
variable {A:D.Label X} {B:D.Label Y} {R:D.Label Z}
theorem Flow.comp {f g} (g₀:B.Flow R g) (f₀:A.Flow B f) :
   A.Flow R (g.comp f):=by
 have e:A.dress R (g.comp f)=(B.dress R g).comp (A.dress B f):=by apply Hom.ext; intro x; simp
 unfold Flow at *
 rw [e]
 have k:= D.scale_split (A.a.pole_comp B.a R.a (A.dress B f) (B.dress R g))
 exact AlmostLE.trans k (by simpa using AlmostLE.add f₀ g₀)
theorem Flow.add {f g} (f₀:A.Flow B f) (g₀:A.Flow B g):A.Flow B (f+g):=by
 have e:A.dress B (f+g)=A.dress B f+A.dress B g:=by apply Hom.ext; intro x; simp
 unfold Flow at *
 rw [e]
 have k:= D.scale_split (A.a.pole_add B.a (A.dress B f) (A.dress B g))
 exact AlmostLE.trans k (by simpa using AlmostLE.add f₀ g₀)
theorem Flow.neg {f} (f₀:A.Flow B f):A.Flow B (-f):=by
 have e:A.dress B (-f) = -A.dress B f:=by apply Hom.ext; intro x; simp
 unfold Flow
 rw [e]
 exact AlmostLE.trans (D.scale_le (AlmostEq.le (A.a.pole_neg B.a _))) f₀
theorem structural (f:(HX.Hom X Y)) {g:(HX.Hom X Y)} {i} (h:A.a.Arrow B.a g i)
   (e: ∀ ⦃s⦄ (x:X.El s),B.frame (f x)=g (A.frame x)) :
   A.Flow B f:=by
 rw [Flow,dress_eq A B f g e]
 simpa only [mul_zero] using D.scale_le (y:=0) (AlmostEq.le h.pole)
variable (A)
def deg (U:X.Sub):G.R:=
 D.mult*A.a.d (A.frame.image U) D.k
theorem legal_deg:Legal (fun {X}=>@deg G _ C _ H t W X D):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ a=>plot_fun fun V s _ u=>?_
 have X:=(x.reindex r).reindex s
 have A:=a.reindex s
 have j:=((((Hom.legal_image.map X).app X).app A.2.2).app u)
 have g:=((((((Bundle.legal_d (W:=W)).map X).app A.1).app A.2.1).app j).app (legal_auto D.k V))
 exact (Scale.legal_mul.map (legal_auto D.mult V)).app g
theorem deg_bot:A.deg ⊥=0:=by simp [deg]
theorem lip (U V) :
   |A.deg U-A.deg V| ≤ D.slope*(U.delta V/D.unit):=by
 have h:= A.a.d_lip (A.frame.image U) (A.frame.image V) D.k
 simp only [Sub.delta,Iso.leak_image] at h
 rw [deg,deg,← mul_sub,abs_mul,abs_of_pos D.mult_pos]
 apply le_trans (mul_le_mul_of_nonneg_left h D.mult_pos.le)
 unfold slope Sub.delta
 exact le_of_eq (by field_simp [D.unit_pos.ne'])
theorem deg_prod (B:D.Label Y) (U V) :
   (pinEq D.r ((A.product B).deg (U.prod V)) (A.deg U+B.deg V)):=by
 rw [deg,deg,deg,product_image,← mul_add]
 exact D.scale_eq (A.a.d_prod B.a _ _ D.k)
variable {A}
theorem grade {f} (h:A.Flow B f) (U V) :
   (pinLE D.r (A.deg U+B.deg V) (A.deg (f.stop U V)+B.deg (f.pass U V))):=by
 have le:= A.a.grade_reclip B.a (l:= t.fast) D.k.le (A.dress B f)
   (A.frame.image U) (B.frame.image V)
 rw [dress_stop,dress_pass] at le
 unfold deg
 rw [← mul_add,← mul_add]
 exact D.scale_strip h le
end Label
def book (D:Desk W):Book C where
 unit:= D.unit
 unit_pos:= D.unit_pos
 r:= D.r
 slope:= D.slope
 Label:= D.Label
 space:= Label.space D
 d':= Label.deg
 prod':= Label.product
 arrow:= Label.Flow
 legal_d:= Label.legal_deg
 legal_prod:= Label.legal_product
 d_bot':= Label.deg_bot
 slope_mono A U V h:=by
   have k:= A.lip U V
   have e:U.delta V=V.dim-U.dim:=by
     simp [Sub.delta,Sub.leak,inf_comm V,inf_eq_left.mpr h]
   rw [e] at k
   rw [sub_div,mul_sub] at k
   linarith only [(abs_le.mp k).2]
 prod_add:= Label.deg_prod
 grade:= Label.grade
 id A:= Label.structural _ (A.a.arrow_id) (by simp)
 comp:= Label.Flow.comp
 zero A B:= Label.structural _ (A.a.arrow_zero B.a) (by simp)
 neg:= Label.Flow.neg
 add:= Label.Flow.add
 inl A B:= Label.structural _ (A.a.arrow_inl B.a) (by simp)
 inr A B:= Label.structural _ (A.a.arrow_inr B.a) (by simp)
 fst A B:= Label.structural _ (A.a.arrow_fst B.a) (by simp)
 snd A B:= Label.structural _ (A.a.arrow_snd B.a) (by simp)
end Desk
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Kite.Split
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Tally
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
namespace Levy
theorem test_le (H:Levy V) {X:V.Flag} {r} {s:G.R} (hx:X.box r)
   (pos:0 ≤ r) (m:(Grow s.val r 1))
   (cheap:(Grow s (H.cost X) 1))
   (f:V.Sub→G.R)
   (bot:f ⊥=0)
   (top:f ⊤=0)
   (test: ∀ U,(Grow s (max (f U) 0) 1)∧((Grow s (H.rate U) 1)→(pinLE s (f U) 0)))
   (lf:Legal f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot]) :
   (pinLE s (X.lift f) 0):=by
 by_contra fail
 let w:=X.lift f/(1+2*H.cost X)
 have a:=H.nonneg X
 have b:0<1+2*H.cost X:=by positivity
 have c:0<X.lift f:=lt_of_not_ge fun e=>fail (AlmostLE.of_le e)
 have z:w*(1+2*H.cost X)=X.lift f:=div_mul_cancel₀ _ b.ne'
 have p:0<w:=div_pos c b
 have l:Grow s 1 (X.lift f):=by
   have v:Grow s 1 (max (X.lift f-0) 0):=not_not.mp fail
   rwa [sub_zero,max_eq_left c.le] at v
 have d:Grow s (1+2*H.cost X) 1:=by
   rw [two_mul];exact (Grow.refl 1).add (cheap.add cheap)
 have g:Grow s 1 w:=l.trans (by
   have k:=(Grow.refl w).mul d
   rwa [z,mul_one] at k)
 suffices pinLE s (X.lift f) (w*H.cost X) by
   apply this
   apply g.trans
   apply Grow.of_abs_le
   rw [abs_of_pos p]
   refine le_trans ?_ ((le_max_left _ _).trans (le_abs_self _))
   nlinarith only [z,mul_nonneg p.le a]
 have up (U):pinLE s (f U) (w*H.rate U):=by
   have nn:=mul_nonneg p.le (H.nn U)
   by_cases j:Grow s (H.rate U) 1
   · exact AlmostLE.trans ((test U).2 j) (AlmostLE.of_le nn)
   apply AlmostLE.of_le
   by_contra! h
   apply j
   have m:=g.mul (Grow.refl (H.rate U))
   rw [one_mul] at m
   refine m.trans (Grow.trans (Grow.of_abs_le ?_) (test U).1)
   rw [abs_of_nonneg nn]
   exact h.le.trans ((le_max_left _ _).trans (le_abs_self _))
 unfold cost
 rw [Flag.lift_layer _ _ lf,Flag.lift_layer _ _ H.legal_rate,←Piece.integral_smul]
 apply Piece.Layer.both
 intro x
 dsimp only [Piece.Layer.Rule.Goal]
 rw [Piece.smul_val,Flag.density_val,Flag.density_val,Flag.cut_zero]
 rcases le_or_gt x (-r) with e|e
 · left; simp [hx.low e,show x ≤ 0 by linarith]
 rcases le_or_gt x r with d|d
 · right
   refine ⟨?_,Grow.trans (Grow.of_abs_le ?_) m⟩
   · split <;> simp only [top,bot,H.top,H.bot,sub_zero] <;> exact up _
   · rw [abs_of_nonneg pos];exact abs_le.mpr ⟨e.le,d⟩
 · left; simp [hx.high d,not_le.mpr (pos.trans_lt d)]
def loss (f:(HX.Hom V V)):Levy V where
 rate U:= (f.image U).leak U/V.dim
 legal_rate:=by
   refine legal_fun fun W _ u=>?_
   have v:=legal_auto V W
   exact (Scale.legal_div_const V.dim).map (((Sub.legal_leak.map v).app
     ((((Hom.legal_image.map v).app v).app (legal_auto f W)).app u)).app u)
 nn U:= div_nonneg (Sub.leak_nonneg ..) V.dim_nonneg
 bot:=by simp
 top:=by simp [Sub.leak]
theorem loss_cost (f:(HX.Hom V V)) (X:V.Flag) :
   (loss f).cost X=X.leak f X/V.dim:=by
 unfold cost
 rw [Flag.lift_layer _ _ (loss f).legal_rate,Flag.leak_layer,←Piece.integral_div]
 apply congrArg Piece.integral
 apply Piece.ext
 intro x
 rw [Piece.div_val,Flag.leakDensity_val,Flag.density_val,Flag.cut_zero]
 split
 · rw [(loss f).top,sub_zero];rfl
 · rw [(loss f).bot,sub_zero];rfl
end Levy
namespace Split
variable (a b:V.Aut)
def up (X:V.Flag):= b.move X ⊔ a.move X
def down (X:V.Flag):= b.symm.move X ⊓ a.symm.move X
def ratio:= a⁻¹*b
theorem legal_up:Legal (@up G _ C V) :=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun W s _ x=>?_
 have v:=legal_auto V W
 have m:=(Iso.legal_move.map v).app v
 have a:=(a.reindex r).reindex s
 have b:=b.reindex s
 exact ((Flag.legal_sup.map v).app ((m.app b).app x)).app ((m.app a).app x)
theorem legal_down:Legal (@down G _ C V) :=by
 refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun W s _ x=>?_
 have v:=legal_auto V W
 have m:=(Iso.legal_move.map v).app v
 have a:=(a.reindex r).reindex s
 have b:=b.reindex s
 have a:=((Iso.legal_symm.map v).app v).app a
 have b:=((Iso.legal_symm.map v).app v).app b
 exact ((Flag.legal_inf.map v).app ((m.app b).app x)).app ((m.app a).app x)
theorem legal_ratio:Legal (@ratio G _ C V) :=by
 refine legal_fun fun _ _ a=>plot_fun fun W r _ b=>?_
 have v:=legal_auto V W
 exact ((Iso.legal_mul.map v).app ((Iso.legal_inv.map v).app (a.reindex r))).app b
variable {X:V.Flag}
theorem up_box {r} (hx:X.box r):(up a b X).box r:=
 (hx.move b).sup (hx.move a)
theorem down_box {r} (hx:X.box r):(down a b X).box r:=
 (hx.move b.symm).inf (hx.move a.symm)
theorem ratio_id:a.hom.comp (ratio a b).hom=b.hom:=by
 have h:a*ratio a b=b:=by simp [ratio]
 exact congrArg Iso.hom h
end Split
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Ticket.Ticket
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj
variable {G:Scale}
namespace Book
variable {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X Y Z:C.Obj} {T:C.Obj}
structure Ticket (B:Book C) (T:C.Obj) where
 X:C.Obj
 a:B.Label X
 U:X.Sub
 f:(HX.Hom X T)
namespace Ticket
instance:Law (B.Ticket T)
   (((internalSpace Dyn.{1}).prod (C.zoneSpace.prod C.zoneSpace)).prod
     (B.space.prod (C.zoneSpace.prod C.zoneSpace))):=
 Law.pull (β:= Σ X:C.Obj,B.Label X × X.Sub × ((HX.Hom X T)))
   (fun P=>⟨P.X,P.a,P.U,P.f⟩)
instance:AllLegal (B.Ticket T):=
 ⟨fun P I=>⟨legal_all P.X I,legal_all P.a I,legal_all P.U I,legal_all P.f I⟩⟩
theorem legal_mk:Legal (@mk G _ C B):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ x=>plot_fun fun _ r _ a=>
   plot_fun fun _ s _ u=>plot_fun fun _ t _ f=>
   ⟨((x.reindex r).reindex s).reindex t,(a.reindex s).reindex t,u.reindex t,f⟩
theorem legal_X:Legal (@Ticket.X G _ C B):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ hp=>hp.1
theorem legal_a:Legal (@Ticket.a G _ C B):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ hp=>hp.2.1
theorem legal_U:Legal (@Ticket.U G _ C B):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ hp=>hp.2.2.1
theorem legal_f:Legal (@Ticket.f G _ C B):=by
 exact legal_fun fun _ _ _=>plot_fun fun _ _ _ hp=>hp.2.2.2
variable (P Q R S:B.Ticket T)
instance:Max (B.Ticket T):=
 ⟨fun P Q=>⟨(HX.Obj.prod P.X Q.X),P.a.prod Q.a,P.U.prod Q.U,P.f.copair Q.f⟩⟩
theorem legal_sup:Legal (fun (T:C.Obj) (P Q:B.Ticket T)=>P ⊔ Q):=by
 refine legal_fun fun _ _ t=>plot_fun fun _ r _ p=>plot_fun fun _ s _ q=>?_
 have a:=p.reindex s
 have b:=(t.reindex r).reindex s
 refine ⟨(Obj.legal_prod.map a.1).app q.1,?_,?_,?_⟩
 · exact (((Label.legal_prod.map a.1).app q.1).app a.2.1).app q.2.1
 · exact (((Sub.legal_prod.map a.1).app q.1).app a.2.2.1).app q.2.2.1
 · exact ((((Hom.legal_copair.map a.1).app q.1).app b).app a.2.2.2).app q.2.2.2
def K:P.X.Sub:= P.U ⊓ P.f.ker
def H:G.R:= P.a.g P.U-P.a.g P.K
def m:G.R:= (P ⊔ Q).H-Q.H
theorem legal_K:Legal (@K G _ C B):=by
 refine legal_fun fun _ _ t=>plot_fun fun _ r _ p=>?_
 exact ((Sub.legal_inf.map p.1).app p.2.2.1).app
   (((Hom.legal_ker.map p.1).app (t.reindex r)).app p.2.2.2)
theorem legal_H:Legal (@H G _ C B):=by
 refine legal_fun fun _ _ t=>plot_fun fun _ r _ p=>?_
 have g:=((Label.legal_g (B:=B)).map p.1).app p.2.1
 exact (Scale.legal_sub.map (g.app p.2.2.1)).app (g.app (((legal_K (B:=B)).map (t.reindex r)).app p))
theorem legal_m:Legal (@m G _ C B):=by
 refine legal_fun fun _ _ t=>plot_fun fun _ r _ p=>plot_fun fun _ s _ q=>?_
 have a:=(t.reindex r).reindex s
 have g:=(legal_H (B:=B)).map a
 exact (Scale.legal_sub.map (g.app ((((legal_sup (B:=B)).map a).app (p.reindex s)).app q))).app (g.app q)
private theorem leMove {g a b x y:G.R} (h:pinLE g a b) (e:x-y=a-b):pinLE g x y:=by
 unfold pinLE;rw [e];exact h
private theorem eqMove {g a b x y:G.R} (h:pinEq g a b) (e:x-y=a-b):pinEq g x y:=by
 unfold pinEq;rw [e];exact h
theorem k_le:P.K ≤ P.U:= inf_le_left
theorem nonneg:0 ≤ P.H:= sub_nonneg.mpr (P.a.mono P.k_le)
@[simp] theorem mem_K {o:Obs G} {x:P.X.El o}:((P.K).contains x)↔((P.U).contains x)∧P.f x=0:=by simp [K]
def KK:((HX.Obj.prod P.X Q.X)).Sub:= (P ⊔ Q).K
@[simp] theorem mem_KK {o:Obs G} {x:((HX.Obj.prod P.X Q.X)).El o} :
   ((P.KK Q).contains x)↔(((P.U).contains x.fst)∧((Q.U).contains x.snd))∧P.f x.fst+Q.f x.snd=0:=by
 change (((P.U.prod Q.U ⊓ (P.f.copair Q.f).ker)).contains _)↔_
 simp
theorem expand :
   (pinEq B.r (P.m Q) (P.a.g P.U-((P.a.prod Q.a).g (P.KK Q)-(P.a.prod Q.a).g ((⊥:P.X.Sub).prod Q.K)))):=by
 have h:=AlmostEq.sub (P.a.g_prod Q.a P.U Q.U) (P.a.g_prod Q.a ⊥ Q.K)
 rw [Label.g_bot,zero_add] at h
 change pinEq B.r ((P.a.prod Q.a).g (P.U.prod Q.U)-(P.a.prod Q.a).g (P.KK Q)-
   (Q.a.g Q.U-Q.a.g Q.K)) _
 exact eqMove h (by abel)
def Factor:Prop:=
 ∃ f:(HX.Hom P.X Q.X),P.a.Arrow Q.a f∧∀ {o:Obs G} {x:P.X.El o},
   ((P.U).contains x)→((Q.U).contains (f x))∧Q.f (f x)=P.f x
theorem fac_self:P.Factor P:=by
 refine ⟨_,P.a.arrow_id,?_⟩
 simp
theorem fac_left:P.Factor (P ⊔ Q):=by
 refine ⟨Hom.inl P.X Q.X,P.a.arrow_inl Q.a,?_⟩
 change ∀ {_ _},_→((P.U.prod Q.U).contains _)∧P.f.copair Q.f _=_
 simp
theorem fac_right:Q.Factor (P ⊔ Q):=by
 refine ⟨Hom.inr P.X Q.X,P.a.arrow_inr Q.a,?_⟩
 change ∀ {_ _},_→((P.U.prod Q.U).contains _)∧P.f.copair Q.f _=_
 simp
namespace Factor
variable {P Q R}
theorem sup (p:P.Factor R) (q:Q.Factor R):(P ⊔ Q).Factor R:=by
 obtain ⟨f,af,sf⟩:= p
 obtain ⟨g,ag,sg⟩:= q
 refine ⟨f.copair g,af.copair ag,?_⟩
 change ∀ {o} {x:((HX.Obj.prod P.X Q.X)).El o},((P.U.prod Q.U).contains x)→_∧_=P.f.copair Q.f _
 simp only [Sub.mem_prod,Hom.copair_apply,Hom.apply_add]
 rintro o x ⟨i,j⟩
 exact ⟨R.U.add_mem (sf i).1 (sg j).1,congrArg₂ _ (sf i).2 (sg j).2⟩
theorem entropy (p:P.Factor Q):(pinLE B.r P.H Q.H):=by
 obtain ⟨f,h,s⟩:= p
 apply h.rect Q.k_le
 · intro o y hy
   obtain ⟨x,hx,rfl⟩:= Hom.mem_image.mp hy
   exact (s hx).1
 · intro o x hx
   obtain ⟨hx,h⟩:= f.mem_stop.mp hx
   exact (P.mem_K).mpr ⟨hx,(s hx).2.symm.trans ((Q.mem_K).mp h).2⟩
variable (P)
theorem diminish (p:Q.Factor R):(pinLE B.r (P.m R) (P.m Q)):=by
 obtain ⟨f,h,s⟩:= p
 let F:= (Hom.id P.X).prod f
 have aF:= P.a.arrow_id.prod h
 have i:(⊥:P.X.Sub).prod R.K ≤ P.KK R:=by
   intro o x
   simp
   intro a b c
   simp [a,b,c]
 have j:F.image (P.KK Q) ≤ P.KK R:=by
   rw [Hom.image_le]
   intro o x
   simp [F]
   rintro a b c
   refine ⟨⟨a,(s b).1⟩,?_⟩
   rw [(s b).2]
   exact c
 have k:F.stop (P.KK Q) ((⊥:P.X.Sub).prod R.K) ≤ (⊥:P.X.Sub).prod Q.K:=by
   intro o x
   simp [F]
   intro _ b c d _ _
   exact ⟨d,b,by simpa [d] using c⟩
 refine AlmostLE.trans (AlmostEq.le (P.expand R)) (AlmostLE.trans ?_
   (AlmostEq.le (AlmostEq.symm (P.expand Q))))
 exact leMove (aF.rect i j k) (by abel)
end Factor
theorem m_nn:(pinLE B.r 0 (P.m Q)):=leMove (fac_right P Q).entropy (by unfold m;abel)
variable {P Q R} in
theorem Factor.trans (p:P.Factor Q) (q:Q.Factor R):P.Factor R:=by
 obtain ⟨f,af,sf⟩:= p
 obtain ⟨g,ag,sg⟩:= q
 refine ⟨_,ag.comp af,?_⟩
 intro o x hx
 simpa [(sf hx).2] using sg (sf hx).1
theorem triangle:(pinLE B.r (P.m R) (P.m Q+Q.m R)):=by
 have l:= fac_left P (Q ⊔ R)
 have r:= (fac_right Q R).trans (fac_right P _)
 refine AlmostLE.trans ?_ (AlmostLE.add ((fac_left Q R).diminish P) (AlmostLE.refl _))
 exact leMove (l.sup r).entropy (by unfold m;abel)
variable {P Q} in
theorem Factor.m (p:P.Factor Q):(pinLE B.r (P.m Q) 0):=by
 exact leMove (p.sup Q.fac_self).entropy (by unfold Ticket.m;abel)
instance:Preorder (B.Ticket T) where
 le P Q:= (pinLE B.r (P.m Q) 0)
 le_refl P:= P.fac_self.m
 le_trans P Q R:=by
   intro p q
   refine AlmostLE.trans (P.triangle Q R) ?_
   simpa only [add_zero] using AlmostLE.add (show pinLE B.r (P.m Q) 0 from p)
     (show pinLE B.r (Q.m R) 0 from q)
variable {P Q R S}
theorem le_iff:P ≤ Q↔(pinLE B.r (P.m Q) 0):= .rfl
theorem Factor.le (p:P.Factor Q):P ≤ Q:= p.m
theorem sub₁:P ≤ P ⊔ Q:= (fac_left ..).le
theorem sub₂:Q ≤ P ⊔ Q:= (fac_right ..).le
theorem diminish (P:B.Ticket T) (h:Q ≤ R):(pinLE B.r (P.m R) (P.m Q)):=by
 refine AlmostLE.trans (P.triangle Q R) ?_
 simpa only [add_zero] using AlmostLE.add (AlmostLE.refl (P.m Q)) (le_iff.mp h)
theorem entropy (h:P ≤ Q):(pinLE B.r P.H Q.H):=by
 exact AlmostLE.trans (fac_left P Q).entropy (leMove (le_iff.mp h) (by unfold m;abel))
theorem supLE (p:P ≤ R) (q:Q ≤ R):P ⊔ Q ≤ R:=by
 rw [le_iff]
 have i:= fac_left P (Q ⊔ R)
 have j:= (fac_left Q R).trans (fac_right P _)
 have k:= (fac_right Q R).trans (fac_right P _)
 have a:=AlmostLE.trans ((fac_right Q R).diminish P) (le_iff.mp p)
 have b:=AlmostLE.add a (le_iff.mp q)
 rw [add_zero] at b
 refine AlmostLE.trans ?_ b
 exact leMove ((i.sup j).sup k).entropy (by unfold m;abel)
theorem lub (p:P ≤ R) (q:Q ≤ S):P ⊔ Q ≤ R ⊔ S:=
 supLE (p.trans sub₁) (q.trans sub₂)
theorem diff (h:Q ≤ P):(pinEq B.r (P.m Q) (P.H-Q.H)):=by
 have a:=AlmostLE.antisymm (entropy (supLE le_rfl h)) (entropy (sub₁ (P:=P) (Q:=Q)))
 exact eqMove a (by unfold m;abel)
theorem reverse (h:P ≤ Q) (k:(pinLE B.r Q.H P.H)):Q ≤ P:=by
 rw [le_iff]
 exact AlmostLE.trans (AlmostEq.le (diff h)) (leMove k (by abel))
theorem charge (p:P ≤ R ⊔ Q) (s:S ≤ Q):(pinLE B.r (P.m Q) (R.m S)):=by
 exact AlmostLE.trans (leMove (entropy (supLE p sub₂)) (by unfold m;abel)) (diminish R s)
theorem mono_right (p:P ≤ Q) (R:B.Ticket T):(pinLE B.r (P.m R) (Q.m R)):=
 charge (p.trans sub₁) le_rfl
theorem chain (P Q R:B.Ticket T) :
   (pinEq B.r ((P ⊔ Q).m R) (P.m (Q ⊔ R)+Q.m R)):=by
 have i:P ⊔ Q ⊔ R ≤ P ⊔ (Q ⊔ R):= supLE
   (supLE sub₁ (sub₁.trans sub₂)) (sub₂.trans sub₂)
 have j:P ⊔ (Q ⊔ R) ≤ P ⊔ Q ⊔ R:=
   supLE (sub₁.trans sub₁) (supLE (sub₂.trans sub₁) sub₂)
 exact eqMove (AlmostLE.antisymm (entropy i) (entropy j)) (by unfold m;abel)
theorem split (q:Q ≤ P) (R:B.Ticket T):(pinEq B.r (P.m (Q ⊔ R)) (P.m R-Q.m R)):=by
 have b:=AlmostLE.antisymm (mono_right (supLE le_rfl q) R) (mono_right (sub₁ (P:=P) (Q:=Q)) R)
 exact eqMove (AlmostEq.trans (AlmostEq.symm (chain P Q R)) b) (by abel)
end Ticket
end Book
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Desk.Balance
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [C.Compact]
variable {t:Roof G} {W:Curve C H t} [W.Graded]
variable {X Y Z:C.Obj}
namespace Desk
open scoped Bounds
variable {D:Desk W}
section
variable (D:Desk W)
def len (U:X.Sub):= U.dim/D.unit
def delta (U V:X.Sub):= U.delta V/D.unit
theorem legal_len:Legal (fun {X}=>@len G _ C _ H t W X D):= D.book.legal_len
theorem legal_delta:Legal (fun {X}=>@delta G _ C _ H t W X D):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ u=>plot_fun fun _ s _ w=>?_
 have f:=Sub.legal_leak.map ((x.reindex r).reindex s)
 have v:=u.reindex s
 exact (Scale.legal_div_const D.unit).map ((Scale.legal_add.map ((f.app v).app w)).app ((f.app w).app v))
theorem len_nn (U:X.Sub):0 ≤ D.len U:= D.book.len_nn U
theorem len_top (U:X.Sub):D.len U ≤ D.len (⊤:X.Sub):= D.book.len_mono le_top
@[simp] theorem len_bot:D.len (⊥:X.Sub)=0:=by simp [len]
@[simp] theorem len_prod (U:X.Sub) (V:Y.Sub):D.len (U.prod V)=D.len U+D.len V:= D.book.len_prod ..
@[simp] theorem len_iso (U:X.Sub) (i:(HX.Obj.Iso X Y)):D.len (i.image U)=D.len U:=by simp [len]
open scoped HX.Sizes
theorem delta_nn (U V:X.Sub):0 ≤ D.delta U V:= div_nonneg (U.delta_nonneg V) D.unit_pos.le
@[simp] theorem delta_self (U:X.Sub):D.delta U U=0:=by simp [delta]
@[simp] theorem delta_bot (U:X.Sub):D.delta U ⊥=D.len U:=by simp [delta,len]
theorem delta_comm (U V:X.Sub):D.delta U V=D.delta V U:=by rw [delta,Sub.delta_comm,delta]
theorem triangle (U V A:X.Sub):D.delta U A ≤ D.delta U V+D.delta V A:=by
 unfold delta;rw [←add_div]
 exact div_le_div_of_nonneg_right (U.delta_triangle V A) D.unit_pos.le
theorem len_delta (U V:X.Sub):|D.len U-D.len V| ≤ D.delta U V:=by
 have h:= D.triangle U V ⊥
 have g:= D.triangle V U ⊥
 simp only [delta_bot,D.delta_comm V U] at h g
 exact abs_le.mpr ⟨by linarith only [g],by linarith only [h]⟩
theorem len_tilt {c} (hc:(Grow D.r c 1)) (U V:X.Sub) :
   c*D.len V-D.slope*D.delta U V ≤ c*D.len U:=by
 have b:|c| ≤ D.slope:=le_of_not_gt fun e=>D.slope_high
   ((Grow.of_abs_le (by rw [abs_of_nonneg D.slope_nn];exact e.le)).trans hc)
 have u:=mul_le_mul b (D.len_delta U V) (abs_nonneg _) D.slope_nn
 rw [←abs_mul] at u
 linarith only [(abs_le.mp u).1]
end
namespace Label
variable (A:D.Label X)
def bump:= D.mult*A.a.bump D.k
theorem bump_nn:0 ≤ A.bump:=
 mul_nonneg D.mult_pos.le (A.a.bump_nonneg D.k.le)
def Reaches (U V:X.Sub):Prop:=
 A.deg U+A.bump=A.raw V-D.slope*D.delta U V
theorem delta_mul (U V:X.Sub) :
   D.slope*D.delta U V =
   D.mult*(D.k.rate*(A.frame.image U).delta (A.frame.image V)):=by
 rw [A.frame.injective.delta_image]
 unfold slope delta;field_simp [D.unit_pos.ne']
theorem reclip (U V:X.Sub) :
   A.raw V-D.slope*D.delta U V ≤ A.deg U+A.bump:=by
 rw [A.delta_mul]
 unfold raw deg bump;rw [←mul_sub,←mul_add]
 exact mul_le_mul_of_nonneg_left (A.a.le_reclip (l:=t.fast) D.k.le _ _) D.mult_pos.le
theorem recovery (U):∃ V,A.Reaches U V:=by
 obtain ⟨V,h⟩:= A.a.best (A.frame.image U) D.k
 refine ⟨A.frame.symm.image V,?_⟩
 unfold Reaches raw
 rw [A.delta_mul,A.frame.image_symm_image]
 unfold deg bump;rw [←mul_add,←mul_sub,h.reclip (l:=t.fast) D.k.le]
theorem raw_top:A.raw ⊤=D.mult*A.a.vol:=by simp [raw]
theorem raw_bot:A.raw ⊥=0:=by simp [raw]
theorem raw_prod (B:D.Label Y) (U V) :
   (pinEq D.r ((A.product B).raw (U.prod V)) (A.raw U+B.raw V)):=by
 rw [raw,raw,raw,product_image,← mul_add]
 exact D.scale_eq (A.a.d_prod B.a _ _)
theorem Flow.raw_grade {A:D.Label X} {B:D.Label Y} {f} (h:A.Flow B f) (U V) :
   (pinLE D.r (A.raw U+B.raw V) (A.raw (f.stop U V)+B.raw (f.pass U V))):=by
 have le:= A.a.grade B.a (A.dress B f) (A.frame.image U) (B.frame.image V)
 rw [dress_stop,dress_pass] at le
 unfold raw
 rw [← mul_add,← mul_add]
 exact D.scale_strip h le
theorem Flow.raw_image {A:D.Label X} {B:D.Label Y} {f} (h:A.Flow B f) (U) :
   (pinLE D.r (A.raw U) (A.raw (U ⊓ f.ker)+B.raw (f.image U))):=by
 simpa [raw_bot] using h.raw_grade U ⊥
theorem raw_split (B:D.Label Y) (T:((HX.Obj.prod X Y)).Sub) :
   ∃ U V,D.len T=D.len U+D.len V ∧
     (pinLE D.r ((A.product B).raw T) (A.raw U+B.raw V)):=by
 let f:= Hom.fst X Y
 let g:= Hom.snd X Y
 refine ⟨f.image T,g.image (T ⊓ f.ker),?_⟩
 have joint:T ⊓ f.ker ⊓ g.ker=⊥:=by
   rw [inf_assoc,show f.ker ⊓ g.ker=⊥ by apply Sub.ext;intro x; simp [f,g,El.ext_iff],inf_bot_eq]
 constructor
 · have h:= g.dim_inf_ker_add_image (T ⊓ f.ker)
   rw [joint,Sub.dim_bot] at h
   unfold len;rw [←add_div];congr 1;linarith only [h,f.dim_inf_ker_add_image T]
 · have hi:(A.product B).Flow A f:= D.book.fst A B
   have hj:(A.product B).Flow B g:= D.book.snd A B
   have e:= hj.raw_image (T ⊓ f.ker)
   rw [joint,raw_bot] at e
   rw [zero_add] at e
   refine AlmostLE.trans (hi.raw_image T) ?_
   rw [add_comm];exact AlmostLE.add (AlmostLE.refl _) e
structure Balanced (c:G.R):Prop where
 len:(Grow D.r (D.len (⊤:X.Sub)) 1)
 price:(Grow D.r c 1)
 upper (U):(pinLE D.r (A.raw U) (c*D.len U))
 top:(pinEq D.r (A.raw ⊤) (c*D.len (⊤:X.Sub)))
namespace Balanced
variable {A} {c:G.R}
theorem product {B:D.Label Y} (a:A.Balanced c) (b:B.Balanced c) :
   (A.product B).Balanced c:=by
 have t:(⊤:X.Sub).prod (⊤:Y.Sub)=⊤:=by apply Sub.ext;intro x; simp
 refine ⟨?_,a.price,?_,?_⟩
 · rw [← t,len_prod];exact a.len.add b.len
 · intro T
   obtain ⟨U,V,l,r⟩:= A.raw_split B T
   rw [l,mul_add]
   exact AlmostLE.trans r (AlmostLE.add (a.upper U) (b.upper V))
 · rw [← t,len_prod,mul_add]
   exact AlmostEq.trans (A.raw_prod B ⊤ ⊤) (AlmostEq.add a.top b.top)
theorem len_mod (a:A.Balanced c) (U:X.Sub) :
   (Grow D.r (D.len U) 1):=by
 refine Grow.trans (Grow.of_abs_le ?_) a.len
 rw [abs_of_nonneg (D.len_nn U)];exact (D.len_top U).trans (le_abs_self _)
theorem upper_bump (a:A.Balanced c) (U) :
   (pinLE D.r (A.deg U+A.bump) (c*D.len U)):=by
 obtain ⟨V,e⟩:= A.recovery U
 rw [e]
 exact almost_shift (a.upper V) (AlmostLE.of_le (D.len_tilt a.price U V)) (by abel)
theorem bump (a:A.Balanced c):(pinEq D.r A.bump 0):=by
 have h:= a.upper_bump ⊥
 rw [len_bot,deg_bot] at h
 rw [zero_add,mul_zero] at h;exact AlmostLE.antisymm h (AlmostLE.of_le A.bump_nn)
theorem bound (a:A.Balanced c) (U):(pinLE D.r (A.deg U) (c*D.len U)):=by
 exact AlmostLE.trans (AlmostLE.of_le (le_add_of_nonneg_right A.bump_nn)) (a.upper_bump U)
theorem raw_le (a:A.Balanced c) (U):(pinLE D.r (A.raw U) (A.deg U)):=by
 have h:= A.reclip U U
 rw [delta_self] at h
 rw [mul_zero,sub_zero] at h
 refine AlmostLE.trans (AlmostLE.of_le h) ?_
 simpa only [add_zero] using AlmostLE.add (AlmostLE.refl (A.deg U)) (AlmostEq.le a.bump)
theorem vol (a:A.Balanced c):(pinEq D.r (A.deg ⊤) (c*D.len (⊤:X.Sub))):=by
 exact AlmostLE.antisymm (a.bound _) (AlmostLE.trans (AlmostEq.le (AlmostEq.symm a.top)) (a.raw_le _))
theorem recovery {U V} (a:A.Balanced c) (u:(Grow D.r (A.deg U) 1)) (h:A.Reaches U V) :
   (Grow D.r (D.slope*D.delta U V) 1)∧(pinMuch D.r (D.delta U V) 1) ∧
     (Grow D.r (A.raw V) 1):=by
 unfold Reaches at h
 have l:=u.add (AlmostEq.bounded a.bump (Grow.zero _))
 rw [h] at l
 have t:=a.price.mul (a.len_mod V)
 rw [one_mul] at t
 have v:Grow D.r (max (A.raw V-c*D.len V) 0) 1:=Much.grow (a.upper V)
 have b:Grow D.r (D.slope*D.delta U V) 1:=by
   refine Grow.trans (Grow.of_abs_le ?_) ((t.add v).add (Grow.trans (Grow.of_abs_le (abs_neg _).le) l))
   rw [abs_of_nonneg (mul_nonneg D.slope_nn (D.delta_nn U V))]
   apply le_trans _ (le_abs_self _);linarith only [le_max_left (A.raw V-c*D.len V) 0]
 refine ⟨b,fun e=>D.slope_high (Grow.trans ?_ b),?_⟩
 · simpa only [mul_one] using (Grow.refl D.slope).mul e
 · simpa only [sub_add_cancel] using l.add b
end Balanced
end Label
end Desk
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Desk.Copy
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [C.Compact]
variable {t:Roof G} {W:Curve C H t} [W.Graded]
variable {X Y Z:C.Obj}
namespace Desk
open scoped Bounds
variable {D:Desk W}
namespace Label
open Tally
variable [W.HasPi] (A:D.Label X)
variable (I:NSA.Obj.{0}) [G.Small I] [t.r.Small I]
def copies:D.Label (HX.Obj.pi (fun _:I=>X)):=
 ⟨_,A.a.copow I,.refl _⟩
theorem cost_copies (small:Grow (D.r) (G.res (hcard I)) (1))
   (z:pinEq (D.r) (A.deg ⊤) (0)):pinEq (D.r) ((A.copies I).deg ⊤) (0):=by
 simp only [deg,Hom.image_top,Iso.range_eq,Bundle.d_top] at z ⊢
 refine AlmostEq.trans (D.scale_eq (Bundle.vol_pi (fun _:I=>A.a) D.k
     (legal_fun fun _ _ _=>(legal_all X).plot)
     (legal_fun fun _ _ _=>A.a.legal_hot.plot) (legal_fun fun _ _ _=>(legal_all A.a).plot))) ?_
 rw [Scale.sum_const,mul_left_comm]
 simpa only [mul_zero] using AlmostEq.mul_left z small
private theorem sumTiny {r m:G.R} (small:Grow r (G.res (hcard I)) 1)
   {a:I→G.R} (ha:Legal a) (h:∀ i,AlmostLE r (m*a i) 0):AlmostLE r (m*Scale.sum a) 0:=by
 have b:Legal (fun i=>m*a i):=legal_fun fun J _ i=>(Scale.legal_mul.map (legal_auto m J)).app (ha.map i)
 rw [←Scale.sum_mul m ha]
 by_cases g:∀ i,m*a i ≤ 0
 · apply AlmostLE.of_le
   simpa only [Scale.sum_const,mul_zero] using Scale.sum_mono b (legal_fun fun _ _ _=>(legal_all (0:G.R)).plot) g
 push Not at g
 obtain ⟨i,p⟩:=g
 letI:Nonempty I:=⟨i⟩
 letI:=Scale.Small.testable G I
 obtain ⟨j,l⟩:=b.exists_max
 have c:=Scale.sum_mono b (legal_fun fun _ _ _=>(legal_all (m*a j)).plot) l
 rw [Scale.sum_const] at c
 refine AlmostLE.trans (AlmostLE.of_le c) (AlmostEq.le ?_)
 have u:=AlmostLE.antisymm (h j) (AlmostLE.of_le (p.le.trans (l i)))
 simpa only [mul_zero] using AlmostEq.mul_left u small
theorem flow_copies (small:Grow (D.r) (G.res (hcard I)) (1))
   (h:A.frame = .refl _)
   (B:D.Label Y) (f:(HX.Hom ((HX.Obj.pi (fun _:I=>X))) Y))
   (le: ∀ i,A.Flow B (f.comp (Hom.single (fun _:I=>X) i))) :
   (A.copies I).Flow B f:=by
 have x:Legal (fun _:I=>X):=legal_fun fun _ _ _=>(legal_all X).plot
 have y:Legal (fun _:I=>A.hot):=legal_fun fun _ _ _=>A.a.legal_hot.plot
 have a:Legal (fun _:I=>A.a):=legal_fun fun _ _ _=>(legal_all A.a).plot
 let g:=(A.copies I).dress B f
 refine AlmostLE.trans (D.scale_le (B.a.pole_cocoords (fun _:I=>A.a) g t.fast x y a)) ?_
 apply sumTiny I small
 · refine legal_fun fun J _ j=>?_
   have s:=((((Hom.legal_single (C:=C)).app (legal_all I)).app (legal_all (inferInstance:G.Small I))).app x).map j
   have p:=(((((Hom.legal_comp (C:=C)).map (x.map j)).app (legal_auto _ J)).app (legal_auto Y J)).app (legal_auto g J)).app s
   exact ((((((((Bundle.legal_pole (W:=W)).map (x.map j)).app (legal_auto Y J)).app (y.map j)).app B.a.legal_hot.plot).app (a.map j)).app (legal_auto B.a J)).app p).app (legal_auto t.fast J)
 unfold g
 intro i
 rw [← A.dress_eq B (f.comp (Hom.single (fun _:I=>X) i))
   (((A.copies I).dress B f).comp (Hom.single (fun _:I=>X) i)) ?_]
 · exact le i
 · have e:(A.copies I).frame = .refl _:= rfl
   simp [e,h]
end Label
end Desk
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Ticket.Cut
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj
variable {G:Scale}
namespace Book
variable {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X Y Z:C.Obj} {T:C.Obj}
namespace Label
open Ticket
def send (a:B.Label X) (U:X.Sub) (f:(HX.Hom X T)):B.Ticket T:= ⟨X,a,U,f⟩
def cut (a:B.Label X) (U:X.Sub):B.Ticket X:= a.send U (Hom.id X)
theorem legal_send:Legal (@send G _ C B):=by
 exact legal_fun fun _ _ x=>plot_fun fun _ r _ _=>plot_fun fun _ s _ a=>
   plot_fun fun _ u _ p=>plot_fun fun _ v _ f=>
     ⟨(((x.reindex r).reindex s).reindex u).reindex v,(a.reindex u).reindex v,p.reindex v,f⟩
theorem legal_cut:Legal (@cut G _ C B):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ a=>plot_fun fun _ s _ p=>?_
 have v:=(x.reindex r).reindex s
 exact ⟨v,a.reindex s,p,Hom.legal_id.map v⟩
variable (a:B.Label X) (b:B.Label Y)
theorem entropy_send (U) (f:(HX.Hom X T)) :
   (a.send U f).H=a.g U-a.g (U ⊓ f.ker):= rfl
theorem ker_id:(Hom.id X).ker=⊥:=by apply Sub.ext; intro x; simp
theorem entropy_cut (U):(a.cut U).H=a.g U:=by
 simp [cut,entropy_send,ker_id]
variable {a b}
theorem Arrow.sendLE {f} (h:a.Arrow b f)
   {U V} (i:f.image U ≤ V):a.send U f ≤ b.cut V:=
 Factor.le ⟨_,h,fun hx=>⟨i (f.mem_image_of_mem hx),by simp [cut,send]⟩⟩
theorem Arrow.cutLE {b:B.Label X} (h:a.Arrow b (Hom.id X))
   {U V} (i:U ≤ V):a.cut U ≤ b.cut V:=by
 apply h.sendLE
 intro o x hx
 obtain ⟨y,hy,rfl⟩:= Hom.mem_image.mp hx
 simpa using i hy
theorem cut_mono (a:B.Label X):Monotone a.cut:=
 fun _ _=>a.arrow_id.cutLE
theorem botCut (a:B.Label X) (P:B.Ticket X):a.cut ⊥ ≤ P:=by
 refine Factor.le ⟨_,a.arrow_zero P.a,?_⟩
 simp [cut,send]
theorem Arrow.mCut {f} (h:a.Arrow b f) (U V) :
   (pinEq B.r ((a.send U f).m (b.cut V)) (a.g U-a.g (f.stop U V))):=by
 let J:= U.prod V ⊓ (f.copair (Hom.id Y)).ker
 have lo:(pinLE B.r (a.g (f.stop U V)) ((a.prod b).g J)):=by
   apply (a.arrow_id.pair h.neg).graph
   · rw [Hom.image_le]
     intro o x
     simp [J]
   · intro o x
     simp
     exact fun _ _ e _=>e
 have hi:(pinLE B.r ((a.prod b).g J) (a.g (f.stop U V))):=by
   apply (a.arrow_fst b).graph
   · rw [Hom.image_le]
     intro o x
     simp [J]
     intro u v e
     rw [eq_neg_of_add_eq_zero_left e]
     simpa using And.intro u v
   · intro o x
     simp [J]
     intro _ _ e z
     have er:x.snd=0:=by simpa [z] using e
     apply Obj.El.ext <;> simp [z,er]
 unfold Ticket.m
 rw [entropy_cut]
 change (pinEq B.r ((a.prod b).g (U.prod V)-(a.prod b).g J-_) _)
 exact Ticket.eqMove (AlmostEq.sub (a.g_prod b U V) (AlmostLE.antisymm hi lo)) (by abel)
theorem Arrow.bound {f} (h:a.Arrow b f) (U V) :
   a.send U f ⊔ b.cut V ≤ b.cut (f.pass U V):=
 supLE (h.sendLE le_sup_left) (b.cut_mono le_sup_right)
theorem Arrow.defect {f} (h:a.Arrow b f) (U V) :
   (pinEq B.r ((b.cut (f.pass U V)).m (a.send U f ⊔ b.cut V)) (a.d (f.stop U V)+b.d (f.pass U V)-(a.d U+b.d V))):=by

 refine AlmostEq.trans (diff (h.bound U V)) ?_
 rw [b.entropy_cut]
 have j:=AlmostEq.symm (h.mCut U V)
 unfold Ticket.m at j
 rw [b.entropy_cut] at j
 exact Ticket.eqMove j (by linear_combination h.gap U V)
theorem join_defect (a:B.Label X) (U V) :
   (pinEq B.r ((a.cut (U ⊔ V)).m (a.cut U ⊔ a.cut V)) (a.d (U ⊓ V)+a.d (U ⊔ V)-(a.d U+a.d V))):=by

 simpa [cut] using a.arrow_id.defect U V
end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Desk.Align
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [C.Compact]
variable {t:Roof G} {W:Curve C H t} [W.Graded]
variable {X Y Z:C.Obj}
namespace Desk
open scoped Bounds
variable {D:Desk W}
namespace Label
private theorem pmul {x y r:G.R} (a:Grow r x 1) (b:Grow r y 1):Grow r (x*y) 1:=by
 simpa only [mul_one] using a.mul b
set_option maxHeartbeats 550000 in
private theorem modUp {D:Desk W} {x:G.R} (h:Grow D.r x 1):t.r.Mod x.val:=
 Grow.change (g:=t.r.v) (x:=D.r.val) (y:=x.val) (z:=1) h D.r_limit
private theorem modBetween {r x y z:G.R} (a:Grow r x 1) (b:Grow r z 1)
   (i:pinLE r x y) (j:pinLE r y z):Grow r y 1:=by
 have d {u v:G.R} (h:pinLE r u v):u-v ≤ 1:=by
   have q:=Much.abs_lt (show Much r (max (u-v) 0) 1 from h)
   rw [abs_one,abs_of_nonneg (le_max_right _ _)] at q
   exact (le_max_left _ _).trans q.le
 refine Grow.trans (Grow.of_abs_le ?_) (((Grow.trans (Grow.of_abs_le (abs_abs _).le) a).add
   (Grow.trans (Grow.of_abs_le (abs_abs _).le) b)).add (Grow.refl _))
 apply le_trans _ (le_abs_self _);rw [abs_le]
 constructor <;> linarith only [d i,d j,abs_nonneg x,abs_nonneg z,neg_le_abs x,le_abs_self z]
section
variable (A:D.Label X)
def Ok (U:X.Sub):Prop:=
 t.r.Mod (A.raw U)
theorem ok_iff (U):A.Ok U↔t.r.Mod (A.a.d (A.frame.image U)):=by
 unfold Ok raw
 constructor
 · intro u
   have m:=D.mult_good.2.2.mul u
   rw [Scale.R.val_mul,inv_mul_cancel_left₀ (D37.positive38 D.mult_pos).ne'] at m
   exact m
 · exact D.mult_good.2.1.mul
theorem ok_top:A.Ok ⊤:=by
 rw [ok_iff,Hom.image_top,Iso.range_eq]
 exact A.a.mod_vol t.fast
theorem ok (U) (h:(Grow D.r (A.raw U) 1)):A.Ok U:=modUp (D:=D) h
theorem not_ok {U} (h: ¬ A.Ok U) (x:G.R) (small:t.r.Mod x):A.raw U ≤ x:=by
 unfold Ok raw at h
 unfold raw
 apply le_of_not_gt
 intro e
 apply h
 have q:=D.mult_good.2.1.mul (A.a.d_upper (A.frame.image U))
 refine Grow.trans (Grow.of_abs_le ?_) (small.abs.add q.abs)
 apply le_trans _ (le_abs_self _)
 have j:=mul_le_mul_of_nonneg_left (le_max_left (A.a.d (A.frame.image U)) 0) D.mult_pos.le
 have v:=(RTrop.lt _ _).mp e
 have w:=(RTrop.le _ _).mp j
 simp only [Scale.R.val_mul,Scale.R.val_max,Scale.R.val_zero] at v w ⊢
 rw [abs_le]
 constructor <;> linarith only [v,w,neg_le_abs x.val,abs_nonneg x.val,
   le_abs_self (D.mult.val*max (A.a.d (A.frame.image U)).val 0),
   abs_nonneg (D.mult.val*max (A.a.d (A.frame.image U)).val 0)]
end
structure Align (A B:D.Label X) (i:X.Aut) (p:G.R):Prop where
 price:(Grow D.r p 1)
 ok (U):A.Ok U↔B.Ok (i.image U)
 eq {U}:A.Ok U→(pinEq D.r (B.raw (i.image U)) (A.raw U+p*D.len U))
variable {A B C₀:D.Label X} {i j:X.Aut} {p q c e:G.R}
theorem Align.symm (a:A.Align B i p):B.Align A i.symm (-p) where
 price:=Grow.trans (Grow.of_abs_le (abs_neg _).le) a.price
 ok U:=by rw [a.ok,i.image_symm_image]
 eq {U} u:=by
   have v:A.Ok (i.symm.image U):=by rwa [a.ok,i.image_symm_image]
   have h:= a.eq v
   rw [i.image_symm_image,len_iso] at h
   rw [neg_mul]
   exact Book.Ticket.eqMove (AlmostEq.symm h) (by abel)
theorem Align.trans (a:A.Align B i p) (b:B.Align C₀ j q) :
   A.Align C₀ (i.trans j) (p+q) where
 price:=a.price.add b.price
 ok U:=by rw [Iso.image_trans,a.ok,b.ok]
 eq {U} u:=by
   rw [Iso.image_trans,add_mul]
   have h:= b.eq ((a.ok U).mp u)
   rw [len_iso] at h
   exact AlmostEq.trans h (Book.Ticket.eqMove (a.eq u) (by abel))
theorem flow_align
   (f:A.Flow B i) (g:B.Flow A i.symm):A.Align B i 0:=by
 have e U:(pinEq D.r (B.raw (i.image U)) (A.raw U)):=
   AlmostLE.antisymm
     (by have q:=g.raw_image (i.image U);simp [raw_bot] at q;exact q)
     (by have q:=f.raw_image U;simp [raw_bot] at q;exact q)
 refine ⟨Grow.zero _,fun U=>?_,fun {U} _=>by simpa only [zero_mul,add_zero] using e U⟩
 have z:=modUp (D:=D) (Much.grow (show Much D.r (B.raw (i.image U)-A.raw U) 1 from e U))
 constructor
 · intro k
   unfold Ok;simpa only [Scale.R.val_sub,sub_add_cancel] using z.add (show t.r.Mod (A.raw U).val from k)
 · intro k
   unfold Ok;simpa only [Scale.R.val_sub,sub_sub_cancel] using (show t.r.Mod (B.raw (i.image U)).val from k).sub z
theorem Align.update (a:A.Align B i p) (l:(Grow D.r (D.len (⊤:X.Sub)) 1))
   (pq:(pinEq D.r p q)):A.Align B i q where
 price:=AlmostEq.bounded (AlmostEq.symm pq) a.price
 ok:= a.ok
 eq {U} u:=by
   have m:Grow D.r (D.len U) 1:=by
     refine Grow.trans (Grow.of_abs_le ?_) l
     rw [abs_of_nonneg (D.len_nn U)];exact (D.len_top U).trans (le_abs_self _)
   exact AlmostEq.trans (a.eq u) (AlmostEq.add (AlmostEq.refl _) (AlmostEq.mul_right pq m))
theorem Balanced.align (h:A.Balanced c) (a:A.Align B i p):B.Balanced (c+p) where
 len:= h.len
 price:=h.price.add a.price
 upper U:=by
   by_cases u:B.Ok U
   · have x:= a.symm.eq u
     rw [neg_mul] at x
     have y:= h.upper (i.symm.image U)
     rw [len_iso] at y
     rw [add_mul]
     exact almost_shift (AlmostEq.le (AlmostEq.symm x)) y (by abel)
   · exact AlmostLE.of_le (B.not_ok u _ (modUp (D:=D) (pmul (h.price.add a.price) (h.len_mod U))))
 top:=by
   have x:= a.eq A.ok_top
   rw [Hom.image_top,i.range_eq] at x
   rw [add_mul];exact AlmostEq.trans x (AlmostEq.add h.top (AlmostEq.refl _))
structure Tint (A B:D.Label X) (p:G.R):Prop where
 cheap (U):(Grow D.r (A.deg U) 1)↔(Grow D.r (B.deg U) 1)
 eq {U}:(Grow D.r (A.deg U) 1)→(pinEq D.r (B.deg U) (A.deg U+p*D.len U))
def Still (A:D.Label X) (i:X.Aut):Prop:=
 ∀ U,(Grow D.r (A.raw U) 1)→(pinEq D.r (D.slope*D.delta U (i.image U)) 0)
theorem still_refl (A:D.Label X):A.Still (.refl X):=by
 intro U _
 rw [Iso.image_refl,delta_self,mul_zero];exact AlmostEq.refl _
set_option maxHeartbeats 500000 in
theorem Still.symm (s:A.Still i) (h:A.Balanced c) (a:A.Align B i p) :
   B.Still i.symm:=by
 intro U u
 have z:= a.symm.eq (B.ok U u)
 rw [neg_mul] at z
 have y:=AlmostEq.bounded z (u.add (Grow.trans (Grow.of_abs_le (abs_neg _).le) (pmul a.price (h.len_mod U))))
 simpa only [i.image_symm_image,D.delta_comm _ U] using s _ y
private theorem one_way (h:A.Balanced c) (k:B.Balanced e)
   (a:A.Align B i p) (s:A.Still i)
   {U} (u:(Grow D.r (A.deg U) 1)) :
   (Grow D.r (B.deg U) 1)∧(pinLE D.r (A.deg U+p*D.len U) (B.deg U)):=by
 obtain ⟨V,v⟩:= A.recovery U
 have hv:= h.recovery u v
 have y:= B.reclip U (i.image V)
 have z:= a.eq (A.ok V hv.2.2)
 have l:pinEq D.r (D.len U) (D.len V):=
   Grow.trans_much (Grow.of_abs_le ((D.len_delta U V).trans (le_abs_self _))) hv.2.1
 have g:= mul_le_mul_of_nonneg_left (D.triangle U V (i.image V)) D.slope_nn
 rw [mul_add] at g
 have le:(pinLE D.r (A.deg U+p*D.len U) (B.deg U)):=by
   unfold Reaches at v
   have r:=AlmostEq.add (AlmostEq.sub (AlmostEq.mul_left l a.price) z)
     (AlmostEq.add (s V hv.2.2) (AlmostEq.sub k.bump h.bump))
   exact almost_shift (AlmostLE.add (AlmostLE.of_le y) (AlmostLE.of_le g)) (AlmostEq.le r)
     (by linear_combination v)
 exact ⟨modBetween (u.add (pmul a.price (h.len_mod U))) (pmul k.price (k.len_mod U)) le (k.bound U),le⟩
theorem Align.tint (a:A.Align B i p) (h:A.Balanced c) (s:A.Still i) :
   A.Tint B p:=by
 have k:= h.align a
 have r:= s.symm h a
 refine ⟨fun U=>⟨fun u=>(one_way h k a s u).1,fun u=>(one_way k h a.symm r u).1⟩,?_⟩
 intro U u
 have x:= one_way h k a s u
 have y:= one_way k h a.symm r x.1
 rw [neg_mul] at y
 exact AlmostLE.antisymm (Book.Ticket.leMove y.2 (by abel)) x.2
theorem Tint.symm (a:A.Tint B p):B.Tint A (-p) where
 cheap U:= (a.cheap U).symm
 eq {U} u:=by
   rw [neg_mul]
   exact Book.Ticket.eqMove (AlmostEq.symm (a.eq ((a.cheap U).mpr u))) (by abel)
theorem Tint.trans (a:A.Tint B p) (b:B.Tint C₀ q):A.Tint C₀ (p+q) where
 cheap U:= (a.cheap U).trans (b.cheap U)
 eq {U} u:=by
   rw [add_mul]
   exact AlmostEq.trans (b.eq ((a.cheap U).mp u)) (Book.Ticket.eqMove (a.eq u) (by abel))
end Label
end Desk
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Desk.Levy
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Desk
open NSA Growth HX HX.Obj Square Square.Curve
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [C.Compact]
variable {t:Roof G} {W:Curve C H t} [W.Graded]
variable {D:Desk W} {X:C.Obj}
open scoped Bounds
namespace Label
variable (A:D.Label X)
structure Home:Prop where
 size:D.len (⊤:X.Sub)=1
 balanced:A.Balanced 0
def excess (U:X.Sub):= A.deg U-A.deg ⊤*D.len U
theorem legal_excess:Legal (fun {X}=>@excess G _ C _ H t W D X):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ a=>plot_fun fun _ s _ u=>?_
 have y:=(x.reindex r).reindex s
 have b:=((legal_deg (D:=D)).map y).app (a.reindex s)
 exact (Scale.legal_sub.map (b.app u)).app ((Scale.legal_mul.map (b.app (Sub.legal_top.map y))).app ((D.legal_len.map y).app u))
section
variable {I:NSA.Obj.{3}} {Y:I→C.Obj}
 {B: ∀ i,D.Label (Y i)} {U: ∀ i,(Y i).Sub}
private theorem pl {E:∀ x:C.Obj,D.Label x→Type*} {S:Space} [∀ x a,Law (E x a) S]
   (hy:Petit Y) (hb:Petit B) (f:∀ x a,E x a) (hf:Legal f):
   Petit (fun i=>f (Y i) (B i)):=by
 refine ⟨legal_fun fun _ _ u=>(hf.map (hy.legal.map u)).app (hb.legal.map u),(hy.small.and hb.small).mp ?_⟩
 rintro i j ⟨h,k⟩
 exact (show ∀ {x y:C.Obj}{a:D.Label x}{b:D.Label y},x=y→a≍b→f x a≍f y b from
   by rintro _ _ _ _ rfl e;rw [eq_of_heq e]) (eq_of_heq h) k
private theorem rd (hy:Petit Y) (hb:Petit B) (hu:Richly U) (k:t.Speed):
   Reward (fun i=>D.mult*(B i).a.d ((B i).frame.image (U i)) k):=by
 have w:Petit (fun i=>((B i).frame.hom)):=by
   refine ⟨legal_fun fun _ _ u=>(hb.legal.map u).2.2,(hy.small.and hb.small).mp ?_⟩
   rintro i j ⟨h,l⟩
   exact (show ∀ {x y:C.Obj}{a:D.Label x}{b:D.Label y},x=y→a≍b→a.frame.hom≍b.frame.hom from
     by rintro _ _ _ _ rfl e;rw [eq_of_heq e]) (eq_of_heq h) l
 have v:=Hom.rich_image hy hy hu (pg hy hy w)
 have q:Petit (fun _:I=>k):=⟨legal_fun fun _ _ _=>(legal_all k).plot,OnKernel.all fun _ _=>HEq.rfl⟩
 exact (Bundle.reward_d hy (pl hy hb _ (legal_hot (D:=D))) (pl hy hb _ (legal_a (D:=D))) v q).mul_left
   (Global.const D.mult) (fun _=>D.mult_pos.le)
private theorem lenTwo (hy:Petit Y) (hu:Richly U):TwoWay (fun i=>D.len (U i)):=by
 simpa only [len,div_eq_mul_inv] using (Sub.twoway_dim hy hu).mul_right (Global.const D.unit⁻¹)
theorem reward_raw (hy:Petit Y) (hb:Petit B) (hu:Richly U) :
   Reward (fun i=>(B i).raw (U i)):=rd hy hb hu t.fast
theorem reward_deg (hy:Petit Y) (hb:Petit B) (hu:Richly U) :
   Reward (fun i=>(B i).deg (U i)):=rd hy hb hu D.k
theorem reward_excess (hy:Petit Y) (hb:Petit B) (hu:Richly U) :
   Reward (fun i=>(B i).excess (U i)):=by
 have v:Petit (fun i=>(B i).deg ⊤):=pl hy hb (fun _ a=>a.deg ⊤) (legal_fun fun _ _ y=>plot_fun fun _ r _ b=>
   (((legal_deg (D:=D)).map (y.reindex r)).app b).app (Sub.legal_top.map (y.reindex r)))
 exact (reward_deg hy hb hu).sub_penalty (((lenTwo (D:=D) hy hu).mul_left v.global).penalty)
end
open Classical in
def slack:=
 if h: ∃ U,∀ V,A.excess V ≤ A.excess U then A.excess h.choose else 0
theorem slack_eq {U} (u: ∀ V,A.excess V ≤ A.excess U) :
   A.slack=A.excess U:=by
 let h: ∃ U,∀ V,A.excess V ≤ A.excess U:= ⟨_,u⟩
 rw [slack,dite_eq_left h]
 exact le_antisymm (u _) (h.choose_spec _)
theorem legal_slack:Legal (fun {X}=>@slack G _ C _ H t W D X):=by
 refine legal_fun fun _ _ y=>plot_fun fun J r a la=>?_
 have x:=(y.reindex r).asLegal
 obtain ⟨U,l,u⟩:=(stocked_sub _ x).max (fun i=>(a i).excess)
   (fun _ f h _ k=>reward_excess (x.petit.pull f h) (la.asLegal.petit.pull f h) k)
 rw [funext fun i=>(a i).slack_eq (u i)]
 exact (((legal_excess.map (y.reindex r)).app la).app (plot_iff_legal.mpr l))
theorem high: ∃ U,A.slack=A.excess U∧∀ V,A.excess V ≤ A.excess U:=by
 obtain ⟨U,_,u⟩:=(stocked_sub (fun _:fixed Unit=>X) (legal_fun fun _ _ _=>(legal_all X).plot)).max
   (fun _=>A.excess) (fun _ _ _ _ k=>reward_excess
     (Y:=fun _=>X) (B:=fun _=>A) ⟨legal_fun fun _ _ _=>(legal_all X).plot,OnKernel.all fun _ _=>HEq.rfl⟩
     ⟨legal_fun fun _ _ _=>(legal_all A).plot,OnKernel.all fun _ _=>HEq.rfl⟩ k)
 exact ⟨_,A.slack_eq (u (std ())),u (std ())⟩
theorem slack_bound (U):A.excess U ≤ A.slack:=
 let ⟨_,e,h⟩:= A.high
 (h U).trans_eq e.symm
def tent (x):= min A.slack (min (2*D.slope*x) (2*D.slope*(1-x)))
def rate (U:X.Sub):= A.tent (D.len U)-A.excess U
theorem legal_rate:Legal (fun {X}=>@rate G _ C _ H t W D X):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ a=>plot_fun fun J s _ u=>?_
 have y:=(x.reindex r).reindex s
 have b:=a.reindex s
 have v:=(D.legal_len.map y).app u
 have m:=Scale.legal_mul.map (legal_auto (2*D.slope) J)
 have q:=(Scale.legal_min.map (m.app v)).app (m.app ((Scale.legal_sub.map (legal_auto (1:G.R) J)).app v))
 exact (Scale.legal_sub.map ((Scale.legal_min.map ((legal_slack.map y).app b)).app q)).app
   (((legal_excess.map y).app b).app u)
theorem penalty_rate {I:NSA.Obj.{3}} {Y:I→C.Obj}
   {B: ∀ i,D.Label (Y i)} {U: ∀ i,(Y i).Sub}
   (hy:Petit Y) (hb:Petit B) (hu:Richly U) :
   Penalty (fun i=>(B i).rate (U i)):=by
 have m:=lenTwo (D:=D) hy hu
 have c:=Global.const (I:=I) (2*D.slope)
 have q:Petit (fun i=>(B i).slack):=pl hy hb (fun _ a=>a.slack) (legal_slack (D:=D))
 exact (q.global.penalty.min ((m.mul_left c).penalty.min
   (((TwoWay.const 1).sub m).mul_left c).penalty)).sub_reward (reward_excess hy hb hu)
theorem slack_nn:0 ≤ A.slack:=by simpa [excess,deg_bot] using A.slack_bound ⊥
@[simp] theorem rate_bot:A.rate ⊥=0:=by
 have n:=mul_nonneg (show (0:G.R) ≤ 2 by norm_num) D.slope_nn
 simp [rate,excess,deg_bot,tent,min_eq_left n,min_eq_right A.slack_nn]
section
variable (size:D.len (⊤:X.Sub)=1)
include size
theorem excess_lip (U V) :
   |A.excess U-A.excess V| ≤ 2*D.slope*D.delta U V:=by
 have t: |A.deg ⊤| ≤ D.slope:=by
   have l: |A.deg ⊤-A.deg ⊥| ≤ _*D.delta ⊤ ⊥:= A.lip ⊤ ⊥
   simpa [A.deg_bot,size] using l
 have l: |A.deg U-A.deg V| ≤ _*D.delta U V:= A.lip U V
 have j:=mul_le_mul t (D.len_delta U V) (abs_nonneg _) D.slope_nn
 rw [←abs_mul] at j
 unfold excess;rw [abs_le]
 constructor <;> linarith only [(abs_le.mp l).1,(abs_le.mp l).2,(abs_le.mp j).1,(abs_le.mp j).2]
theorem rate_top:A.rate ⊤=0:=by
 have n:=mul_nonneg (show (0:G.R) ≤ 2 by norm_num) D.slope_nn
 simp [rate,excess,size,tent,min_eq_right n,min_eq_right A.slack_nn]
theorem rate_lip (U V) :
   |A.rate U-A.rate V| ≤ 4*D.slope*D.delta U V:=by
 have n:=mul_nonneg (show (0:G.R) ≤ 2 by norm_num) D.slope_nn
 have l:=mul_le_mul_of_nonneg_left (D.len_delta U V) n
 rw [←abs_of_nonneg n,←abs_mul,abs_of_nonneg n] at l
 have sm {x y z w d:G.R} (a:|x-z| ≤ d) (b:|y-w| ≤ d):|min x y-min z w| ≤ d:=by
   rw [abs_le] at a b ⊢
   rcases min_choice x y with i|i <;> rcases min_choice z w with j|j <;>
     constructor <;> linarith only [a.1,a.2,b.1,b.2,i,j,min_le_left x y,min_le_right x y,min_le_left z w,min_le_right z w]
 have j:|A.tent (D.len U)-A.tent (D.len V)| ≤ 2*D.slope*D.delta U V:=by
   refine sm (by rw [sub_self,abs_zero];exact mul_nonneg n (D.delta_nn U V)) (sm ?_ ?_)
   · rw [←mul_sub];exact l
   · rw [←mul_sub,sub_sub_sub_cancel_left,←neg_sub, mul_neg,abs_neg];exact l
 have e:=A.excess_lip size U V
 unfold rate;rw [abs_le]
 constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp j).1,(abs_le.mp j).2]
theorem rate_nn (U):0 ≤ A.rate U:=by
 have l:= A.excess_lip size U ⊥
 have u:= A.excess_lip size U ⊤
 have top:D.delta U ⊤=1-D.len U:=by
   rw [← size,len,len,delta,Sub.delta,Sub.leak,Sub.leak,top_inf_eq,inf_top_eq]
   simp only [sub_self,zero_add];ring
 rw [delta_bot,show A.excess ⊥=0 by simp [excess,deg_bot]] at l
 rw [top,show A.excess ⊤=0 by simp [excess,size]] at u
 rw [sub_zero] at l u
 exact sub_nonneg.mpr (le_min (A.slack_bound U) (le_min ((le_abs_self _).trans l) ((le_abs_self _).trans u)))
def levy:Levy X where
 rate:= A.rate
 nn:= A.rate_nn size
 bot:= A.rate_bot
 top:= A.rate_top size
 legal_rate:=((legal_rate (D:=D)).app (legal_all X)).app (legal_all A)
end
theorem scale_strong (D:Desk W) {x y:G.R} (h:(pinLE t.h.v x y)) :
   (pinLE (G.res t.h.v) (D.mult*x) (D.mult*y)):=
 scale_transfer (g:=t.h) (m:=D.mult) (x:=x) (y:=y) (by
   have q:AlmostEq t.h.v (G.res t.h.v).val t.h.v:=fun e=>
     AlmostEq.symm (Scale.res_approx (G:=G) (x:=t.h.v) t.gaps.2.2.le) (e.change t.gaps.2.2.le)
   exact AlmostEq.bounded q (Scale.le_def.mp (le_refl t.h)))
   (D.mult_good.2.1.mono t.gaps.2.1.le) D.mult_pos h
theorem raw_super (U V:X.Sub) :
   (pinLE (G.res t.h.v) (A.raw U+A.raw V) (A.raw (U ⊓ V)+A.raw (U ⊔ V))):=by
 rw [raw,raw,raw,raw,← mul_add,← mul_add,Iso.image_inf,Hom.image_sup]
 exact scale_strong D (A.a.super _ _)
theorem deg_super (U V:X.Sub) :
   (pinLE (G.res t.h.v) (A.deg U+A.deg V) (A.deg (U ⊓ V)+A.deg (U ⊔ V))):=by
 rw [deg,deg,deg,deg,← mul_add,← mul_add,Iso.image_inf,Hom.image_sup]
 exact scale_strong D (A.a.super _ _ D.k)
private theorem tent_quad {x y z w:G.R} (h:z+w=x+y)
   (l:z ≤ x) (r:z ≤ y) :
   A.tent z+A.tent w ≤ A.tent x+A.tent y:=by
 have q (u:G.R):A.tent u ≤ A.slack∧A.tent u ≤ 2*D.slope*u∧A.tent u ≤ 2*D.slope*(1-u):=
   ⟨min_le_left ..,(min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..)⟩
 have b (u:G.R):A.tent u=A.slack ∨ A.tent u=2*D.slope*u ∨ A.tent u=2*D.slope*(1-u):=by
   unfold tent
   rcases min_choice A.slack (min (2*D.slope*u) (2*D.slope*(1-u))) with g|g
   · exact .inl g
   · rw [g];exact .inr (min_choice ..)
 have n:=mul_nonneg (show (0:G.R) ≤ 2 by norm_num) D.slope_nn
 have m:=congrArg (2*D.slope*·) h
 rcases b x with i|i|i <;> rcases b y with j|j|j <;>
   linarith only [i,j,m,mul_le_mul_of_nonneg_left l n,mul_le_mul_of_nonneg_left r n,
     (q z).1,(q z).2.1,(q z).2.2,(q w).1,(q w).2.1,(q w).2.2]
theorem rate_submod (U V:X.Sub) :
   (pinLE (G.res t.h.v) (A.rate (U ⊓ V)+A.rate (U ⊔ V)) (A.rate U+A.rate V)):=by
 have len:D.len (U ⊓ V)+D.len (U ⊔ V)=D.len U+D.len V:=
   D.book.len_inf_sup U V
 have tent:= A.tent_quad len (D.book.len_mono inf_le_left) (D.book.len_mono inf_le_right)
 unfold rate excess
 exact almost_shift (AlmostLE.of_le tent) (A.deg_super U V)
   (by linear_combination A.deg ⊤*len)
theorem rate_move (i:X.Aut) (U) :
   (pinLE (G.res t.h.v) (A.rate (i.image U)) (A.rate U+D.mult*A.a.pole A.a (A.dress A i.hom))):=by

 have h:= A.a.grade_reclip A.a (l:= t.fast) D.k.le (A.dress A i.hom)
   (A.frame.image U) (A.frame.image ⊥)
 rw [dress_stop,dress_pass,Hom.stop_bot,Hom.pass_bot,
   i.ker_eq,inf_bot_eq] at h
 simp at h
 have k:= scale_strong D
   (x:= A.a.d _ D.k)
   (y:= A.a.d _ D.k+A.a.pole A.a _) h
 simp only [rate,excess,D.len_iso,deg]
 exact Book.Ticket.leMove k (by ring)
namespace Home
variable {A} (h:A.Home)
include h
theorem excess_eq (U):(pinEq D.r (A.excess U) (A.deg U)):=by
 unfold excess
 have v:=AlmostEq.mul_right h.balanced.vol (h.balanced.len_mod U)
 rw [zero_mul,zero_mul] at v
 exact Book.Ticket.eqMove (AlmostEq.symm v) (by abel)
theorem slack_tiny:(pinEq D.r A.slack 0):=by
 obtain ⟨V,s,_⟩:= A.high
 have q:=h.balanced.bound V
 rw [zero_mul] at q
 refine AlmostLE.antisymm ?_ (AlmostLE.of_le A.slack_nn)
 rw [s];exact AlmostLE.trans (AlmostEq.le (h.excess_eq V)) q
theorem tent_tiny (U:X.Sub):(pinEq D.r (A.tent (D.len U)) 0):=by
 unfold tent
 refine AlmostLE.antisymm (AlmostLE.trans (AlmostLE.of_le (min_le_left ..)) (AlmostEq.le h.slack_tiny)) ?_
 have n:=mul_nonneg (show (0:G.R) ≤ 2 by norm_num) D.slope_nn
 exact AlmostLE.of_le (le_min A.slack_nn (le_min (mul_nonneg n (D.len_nn U))
   (mul_nonneg n (sub_nonneg.mpr ((D.len_top U).trans_eq h.size)))))
theorem rate_eq (U):(pinEq D.r (A.deg U) (-A.rate U)):=by
 unfold rate;exact Book.Ticket.eqMove (AlmostEq.sub (h.tent_tiny U) (h.excess_eq U)) (by abel)
theorem raw_le (U):(pinLE D.r (A.raw U) (-A.rate U)):=
 AlmostLE.trans (h.balanced.raw_le U) (AlmostEq.le (h.rate_eq U))
end Home
end Label
end OAI.NumberTheory.RankCircuits.MW.Desk
end
end
-- OAI.NumberTheory.RankCircuits.MW.Stage.Station
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees
structure Stage (z:Station) where
 k:SQ.Setup z
 s:Slot
 u:(fixed ℝ)
 r:Scale
 gaps: ⊥ < r∧r < k.f
 good:s.Good k.f
 unit:0 < u∧k.f.Mod u∧k.f.Mod u⁻¹
 thin:((pinMuch r.v s.ell 1))∧((pinMuch r.v ((u/s.nu)*s.self) 1))
namespace Stage
variable {z:Station} (S:Stage z)
def N:= (z.n:(fixed ℝ))/S.u
theorem r_info:(pinMuch 2 1 S.r.v)∧S.r < S.k.f:=by
 rw [←Scale.v_bot];exact ⟨Scale.lt_def.mp S.gaps.1,S.gaps.2⟩
theorem t_info:0 < S.s.t∧S.s.Good S.k.f:= ⟨Slot.t_pos _,S.good⟩
namespace Bounds
end Bounds
open scoped Bounds
theorem N_pos:0 < S.N:=div_pos z.on_n.1 S.unit.1
theorem N_high:(pinMuch z.G.v 1 S.N):=by
 have n:=B35.nLarge z.bounds.1 z.bounds.2 (trop_hnatCast _)
 intro e
 have q:=((n.mono z.sharp_ge).mul_mod (S.unit.2.1.mono (S.k.fu37.trans z.ug35))).mul_mod (show z.G.Mod S.N from e)
 unfold N at q
 rw [show (z.n:Hy ℝ)⁻¹*S.u*((z.n:Hy ℝ)/S.u)=1 by field_simp [S.unit.1.ne',z.on_n.1.ne']] at q
 exact q (Grow.refl _)
theorem live:z.Live S.s:=z.live (Slot.later35 S.good.1 S.k.fu37)
theorem ok:S.s.Mod z.u:=Slot.later35 S.good.1 S.k.fu37
theorem thin_t:(pinMuch S.r.v (S.u*S.s.t) 1):=by
 have p:=div_pos S.unit.1 S.s.nu_pos
 have l:=mul_le_mul_of_nonneg_left S.s.self_bounds.1 p.le
 rw [show S.u/S.s.nu*(S.s.t*S.s.nu/2)=S.u*S.s.t/2 by field_simp [S.s.nu_pos.ne']] at l
 refine Grow.trans_much (Grow.of_abs_le ?_) (Much.add S.thin.2 S.thin.2)
 rw [abs_of_pos (mul_pos S.unit.1 S.s.t_pos)]
 apply le_trans _ (le_abs_self _);linarith only [l]
theorem thin_mu:(pinMuch S.r.v (S.u*S.s.mu) 1):=by
 rw [Slot.mu,←mul_assoc]
 exact Much.mul_bounded S.thin_t (Much.grow S.thin.1)
def m:= S.u/S.s.nu
theorem m_info:0 < S.m∧S.k.f.Mod S.m∧S.k.f.Mod S.m⁻¹:=by
 unfold m;rw [inv_div,div_eq_mul_inv,div_eq_mul_inv]
 exact ⟨mul_pos S.unit.1 (inv_pos.mpr S.s.nu_pos),S.unit.2.1.mul (Slot.miNu37 S.good),(Slot.nu35 S.good.1).mul S.unit.2.2⟩
theorem release (x:(fixed ℝ)):S.m*(x*S.s.nu)=S.u*x:=by
 unfold m;field_simp [S.s.nu_pos.ne']
theorem scales :
   ⊥ < S.r∧S.r < S.k.f∧S.k.f < z.u∧z.u < z.r∧z.r < z.G:=
 ⟨S.gaps.1,S.gaps.2,S.k.gaps_f.2.2.1.trans S.k.gaps_f.2.2.2,
   lt_of_not_ge fun e=>z.on_u.2 (z.on_r.2.mono e),z.on_h.2.trans z.on_G.2.1⟩
private theorem fr:S.k.f ≤ z.r:=S.k.fu37.trans z.ur35
private theorem rg:S.r ≤ z.G:=S.gaps.2.le.trans (S.k.fu37.trans z.ug35)
private theorem pack {x:Hy ℝ} (p:0<x) (u:z.r.Mod x) (v:z.r.Mod x⁻¹):
   0<z.G.res x∧z.r.Mod (z.G.res x).val∧z.r.Mod ((z.G.res x)⁻¹).val:=by
 have g:=(z.on_h.2.trans z.on_G.2.1).le
 have e:=Scale.res_inv (u.mono g) (C38.nz (v.mono g) p)
 have j:=C38.ip (u.mono g) (v.mono g) p
 rw [e,inv_pos] at j
 exact ⟨j,B35.resMod g u,by rw [←e];exact B35.resMod g v⟩
private theorem ms:0<z.G.res S.m∧z.r.Mod (z.G.res S.m).val∧z.r.Mod ((z.G.res S.m)⁻¹).val:=
 pack S.m_info.1 (S.m_info.2.1.mono S.fr) (S.m_info.2.2.mono S.fr)
private theorem us:0<z.G.res S.s.mu∧z.r.Mod (z.G.res S.s.mu).val∧z.r.Mod ((z.G.res S.s.mu)⁻¹).val:=
 pack S.s.mu_pos ((Slot.mu35 S.good.1).mono S.fr) ((Slot.miMu37 S.good).mono S.fr)
set_option maxHeartbeats 650000 in
private theorem highRes {r h G:Scale} (a:r<h) (b:h ≤ G):pinMuch (G.res r.v) 1 (G.res h.v):=by
 intro e
 have g:=a.le.trans b
 have j:r.Mod (G.res h.v).val:=(C38.changeG (x:=G.res h.v) (y:=1) g).mp e
 have w:G.Tiny (h.v-(G.res h.v).val):=Scale.res_approx (Scale.le_def.mp b)
 exact (Scale.lt_def.mp a) (B35.approx (w.mono g) j)
namespace Bounds
end Bounds
abbrev V:= z.X S.s
private theorem capAux {r h G:Scale} (a:r<h) (b:h≤G) (x:G.R) (m:r.Mod x.val):x≤G.res h.v:=by
 have j:0≤G.res h.v:=B35.nonneg (Scale.le_def.mp b) h.v_pos.le
 apply le_of_not_gt
 intro e
 have q:r.Mod (G.res h.v).val:=D37.md (y:=x) m j e.le
 exact highRes a b (D37.grow (x:=G.res h.v) (a.le.trans b) q)
private theorem capS:z.G.res S.k.f.v/z.G.res S.m/z.G.res S.s.mu≤z.G.res z.h.v:=by
 apply capAux z.on_h.2 z.on_G.2.1.le
 rw [div_eq_mul_inv,div_eq_mul_inv,Scale.R.val_mul,Scale.R.val_mul]
 exact ((B35.resMod (z.on_h.2.trans z.on_G.2.1).le (Scale.le_def.mp S.fr)).mul S.ms.2.2).mul S.us.2.2
set_option maxHeartbeats 550000 in
def D:Desk S.k.curve where
 r:= z.G.res S.r.v
 r_limit:=B35.resMod (z.on_h.2.trans z.on_G.2.1).le (Scale.le_def.mp (S.gaps.2.le.trans S.fr))
 unit:= z.G.res S.s.mu
 unit_good:=S.us
 mult:= z.G.res S.m
 mult_good:=S.ms
 k:= ⟨(z.G.res S.k.f.v/z.G.res S.m/z.G.res S.s.mu),
   div_nonneg (div_nonneg (B35.nonneg (Scale.le_def.mp (S.k.fu37.trans z.ug35))
     S.k.f.v_pos.le) S.ms.1.le) S.us.1.le,S.capS⟩
 high:=by
   change (pinMuch (z.G.res S.r.v) 1 (_*(z.G.res S.k.f.v/z.G.res S.m/z.G.res S.s.mu)*_))
   rw [show z.G.res S.m*(z.G.res S.k.f.v/z.G.res S.m/z.G.res S.s.mu)*z.G.res S.s.mu=z.G.res S.k.f.v by
     field_simp [S.ms.1.ne',S.us.1.ne']]
   exact highRes S.gaps.2 (S.k.fu37.trans z.ug35)
theorem r_def:S.D.r=z.G.res S.r.v:= rfl
theorem unit_def:S.D.unit=z.G.res S.s.mu:= rfl
theorem mult_def:S.D.mult=z.G.res S.m:= rfl
namespace Bounds
end Bounds
theorem slope_def:S.D.slope=z.G.res S.k.f.v:=by
 unfold Desk.slope
 change S.D.mult*(z.G.res S.k.f.v/S.D.mult/S.D.unit)*S.D.unit=_
 field_simp [S.D.mult_pos.ne',S.D.unit_pos.ne']
namespace Bounds
end Bounds
theorem dim:S.V.dim=S.D.unit:= z.dim_X S.live
theorem dim_pos:0 < S.V.dim:=by rw [S.dim]; exact S.D.unit_pos
theorem len:S.D.len (⊤:S.V.Sub)=1:=by
 simp only [Desk.len,Sub.dim_top,S.dim,div_self S.D.unit_pos.ne']
def arc (x:(fixed ℝ)):S.D.Label S.V:= ⟨_,S.k.body S.s x,Iso.refl _⟩
theorem legal_arc:Legal S.arc:=by
 refine legal_fun fun J _ u=>?_
 exact ⟨(S.k.body S.s 0).legal_hot.plot,((S.k.legal_body.map (legal_auto S.s J)).app u),legal_auto _ J⟩
abbrev base:= S.arc 0
theorem raw (x) (U) :
   (S.arc x).raw U=S.D.mult*(S.k.body S.s x).d U:=by
 simp [arc,Desk.Label.raw]
theorem tax:(pinMuch S.r.v (S.m*S.k.tax S.s) 1):=by
 unfold m SQ.Fixture.tax
 rw [←mul_assoc,mul_comm (S.u/S.s.nu),mul_assoc]
 exact (show S.r.Tiny (S.u/S.s.nu*S.s.self) from S.thin.2).mul_mod
   (B35.unif S.k.K_bounds.2 S.r) |> fun h=>by rw [mul_comm] at h;exact h
theorem normalized (x:z.G.R):(pinEq S.r.v ((S.D.mult*x).val) (S.m*x.val)):=by
 have q:=Scale.Tiny.mono ((Scale.Tiny.mul_mod (Scale.res_approx
   (S.m_info.2.1.mono (S.k.fu37.trans z.ug35)))) x.mod) S.rg
 rw [sub_mul] at q
 exact AlmostEq.symm q
theorem absorb {x:z.G.R} {b:(fixed ℝ)}
   (h:(pinLE S.k.f.v x.val b)) (e:(pinLE S.r.v (S.m*b) 0)):(pinLE S.D.r (S.D.mult*x) 0):=by
 have g:(pinLE S.r.v (S.m*x.val) 0):=by
   exact B35.seq (B35.weaken S.gaps.2.le
     (AlmostLE.mul_left_nonneg h S.m_info.1.le S.m_info.2.1)) e
 exact (C38.pass S.rg).mpr (B35.seq (AlmostEq.le (S.normalized x)) g)
variable [SQ.Passage]
theorem raw_upper (U:S.V.Sub):(pinLE S.D.r (S.base.raw U) 0):=by
 rw [raw]
 refine S.absorb (S.k.body_upper S.good (x:=0) S.k.f.mod_zero U) ?_
 simpa only [max_self,zero_mul,add_zero] using
   show (pinLE S.r.v (S.m*S.k.tax S.s) 0) from B35.bound S.tax (sub_zero _).le
theorem balanced:S.base.Balanced 0 where
 len:=by rw [S.len];exact Grow.refl _
 price:=Grow.zero _
 upper U:=by rw [zero_mul]; exact S.raw_upper U
 top:=by
   rw [zero_mul]
   refine AlmostLE.antisymm (S.raw_upper ⊤) ?_
   rw [raw,Bundle.d_top]
   have h:=S.k.body_vol_lower S.good (x:=0) S.k.f.mod_zero
   rw [zero_mul,add_zero] at h
   have g:(pinLE S.r.v 0 (S.m*(S.k.body S.s 0).vol.val)):=by
     have j:=B35.weaken S.gaps.2.le (AlmostLE.mul_left_nonneg h S.m_info.1.le S.m_info.2.1)
     rw [mul_neg,S.release] at j
     exact B35.seq (B35.bound S.thin_mu (by simp)) j
   exact (C38.pass S.rg).mpr (B35.seq g (AlmostEq.le (AlmostEq.symm (S.normalized _))))
end Stage
end OAI.NumberTheory.RankCircuits.MW
end
end
-- OAI.NumberTheory.RankCircuits.MW.Ticket.Penalty
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW
open NSA Growth HX HX.Obj
variable {G:Scale}
namespace Book
variable {κC:HX.Sig G} {C:HX G κC} {B:Book C} {X Y Z:C.Obj} {T:C.Obj}
namespace Label
open Ticket
structure Drop (a b:B.Label X) (p:G.R):Prop where
 arrow:b.Arrow a (Hom.id X)
 solid:a.Solid
 nn:0 ≤ p
 mod_p:(Grow B.r p 1)
 twist {U}:a.Cheap U→(pinEq B.r (a.d U-b.d U) (p*B.len U))
def pen (a b:B.Label X) (V U:X.Sub):G.R:=
 (a.cut U).m (a.cut V ⊔ b.cut ⊤)
theorem legal_pen:Legal (@pen G _ C B):=by
 refine legal_fun fun _ _ x=>plot_fun fun _ r _ a=>plot_fun fun _ s _ b=>
   plot_fun fun _ u _ v=>plot_fun fun _ w _ i=>?_
 have y:=(((x.reindex r).reindex s).reindex u).reindex w
 have c:=(legal_cut (B:=B)).map y
 have d:=c.app (((a.reindex s).reindex u).reindex w)
 exact ((legal_m.map y).app (d.app i)).app (((legal_sup.map y).app (d.app (v.reindex w))).app
   ((c.app ((b.reindex u).reindex w)).app (Sub.legal_top.map y)))
variable {a b:B.Label X} {U V W:X.Sub}
theorem pen_nn:(pinLE B.r 0 (a.pen b V U)):= m_nn _ _
theorem pen_mono (h:U ≤ W):(pinLE B.r (a.pen b V U) (a.pen b V W)):=
 mono_right (a.cut_mono h) _
theorem pen_anti (h:V ≤ W):(pinLE B.r (a.pen b W U) (a.pen b V U)):=
 diminish _ (lub (a.cut_mono h) le_rfl)
theorem pen_eq (i:U ≤ V):(pinEq B.r (a.pen b V U) 0):=by
 have h:a.cut U ≤ a.cut V ⊔ b.cut ⊤:= (a.cut_mono i).trans sub₁
 have le:(pinLE B.r (a.pen b V U) 0):= le_iff.mp h
 have ge:(pinLE B.r 0 (a.pen b V U)):= pen_nn
 exact AlmostLE.antisymm le ge
theorem delta_cost (h:b.Arrow a (Hom.id X)) (U:X.Sub) :
   (pinEq B.r ((a.cut U).m (b.cut ⊤)) (a.d U-b.d U)):=by
 have g:a.g U-b.g U=a.d U-b.d U:=by unfold g;abel
 have k:(pinEq B.r ((b.cut ⊤).m (a.cut U)) (b.g ⊤-b.g U)):=by
   simpa [cut] using h.mCut ⊤ U
 have i:a.cut U ⊔ b.cut ⊤ ≤ b.cut ⊤ ⊔ a.cut U:= supLE sub₂ sub₁
 have j:b.cut ⊤ ⊔ a.cut U ≤ a.cut U ⊔ b.cut ⊤:= supLE sub₂ sub₁
 have z:=AlmostLE.antisymm (entropy i) (entropy j)
 unfold m at k ⊢
 rw [a.entropy_cut] at k
 rw [b.entropy_cut,←g]
 exact Ticket.eqMove (AlmostEq.add z k) (by abel)
namespace Drop
variable {p:G.R}
theorem price (h:a.Drop b p) (u:a.Cheap U) :
   (pinEq B.r ((a.cut U).m (b.cut ⊤)) (p*B.len U)):=by
 exact AlmostEq.trans (delta_cost h.arrow U) (h.twist u)
theorem bounds (h:a.Drop b p) (U:X.Sub) :
   (pinLE B.r (b.d U) (a.d U))∧(pinLE B.r (a.d U-b.d U) (p*B.len (⊤:X.Sub))):=by
 have i:a.cut U ≤ a.cut ⊤:= a.cut_mono le_top
 have k:=delta_cost h.arrow U
 exact ⟨Ticket.leMove (AlmostLE.trans (m_nn _ _) (AlmostEq.le k)) (by abel),
   AlmostLE.trans (AlmostEq.le (AlmostEq.symm k)) (AlmostLE.trans (mono_right i _) (AlmostEq.le (h.price h.solid.top)))⟩
private theorem soft {r x y:G.R} (h:pinLE r x y):x ≤ y+1:=by
 have q:max (x-y) 0<1:=by
   have u:=Much.abs_lt (show pinMuch r (max (x-y) 0) 1 from h)
   rwa [abs_one,abs_of_nonneg (le_max_right _ _)] at u
 linarith only [lt_of_le_of_lt (le_max_left (x-y) 0) q]
theorem cheap_iff (h:a.Drop b p):a.Cheap U↔b.Cheap U:=by
 have j:=soft (h.bounds U).1
 have k:=soft (h.bounds U).2
 have t:=h.mod_p.mul h.solid.len
 rw [one_mul] at t
 have n:=mul_nonneg h.nn (B.len_nn (⊤:X.Sub))
 unfold Cheap
 constructor <;> intro v <;>
   refine Grow.trans (Grow.of_abs_le ?_) (((Grow.trans (Grow.of_abs_le (abs_abs _).le) v).add t).add (Grow.refl _)) <;>
   apply le_trans _ (le_abs_self _) <;> rw [abs_le] <;> constructor <;>
   linarith only [j,k,n,neg_le_abs (a.d U),le_abs_self (a.d U),neg_le_abs (b.d U),le_abs_self (b.d U)]
theorem solid_right (h:a.Drop b p):b.Solid where
 len:= h.solid.len
 upper U:=by
   refine Grow.trans (Grow.of_abs_le ?_) ((h.solid.upper U).add (Grow.refl _))
   rw [abs_of_nonneg (le_max_right _ _)]
   apply le_trans _ (le_abs_self _)
   apply max_le <;> linarith only [soft (h.bounds U).1,le_max_left (a.d U) 0,le_max_right (a.d U) 0]
 top:= h.cheap_iff.mp h.solid.top
theorem pen_bound (h:a.Drop b p) (V U:X.Sub) :
   (pinLE B.r (a.pen b V U) (p*B.len (⊤:X.Sub))):=by
 have i:a.cut U ≤ a.cut ⊤:= a.cut_mono le_top
 have j:(pinLE B.r (a.pen b V U) ((a.cut ⊤).m (b.cut ⊤))):=
   charge (i.trans sub₁) sub₂
 exact AlmostLE.trans j (AlmostEq.le (h.price h.solid.top))
theorem pen_cost (h:a.Drop b p) (v:a.Cheap V) (u:a.Cheap U) (i:V ≤ U) :
   (pinEq B.r (a.pen b V U) (p*(B.len U-B.len V))):=by
 unfold pen
 rw [mul_sub]
 exact AlmostEq.trans (split (a.cut_mono i) _) (AlmostEq.sub (h.price u) (h.price v))
theorem discount (h:a.Drop b p) (v:a.Cheap V) (u:a.Cheap U) :
   (pinLE B.r (a.pen b V U) (p*B.leak U V)):=by
 have j:U ≤ U ⊔ V:= le_sup_left
 have i:(pinLE B.r (a.pen b V U) (a.pen b V (U ⊔ V))):= pen_mono j
 rw [leak_sup]
 exact AlmostLE.trans i (AlmostEq.le (h.pen_cost v (h.solid.sup u v) le_sup_right))
variable (V) in
theorem lip (h:a.Drop b p) (u:a.Cheap U) (w:a.Cheap W) :
   (pinLE B.r (a.pen b V U-a.pen b V W) (p*B.leak U W)):=by
 have d:= h.discount w u
 unfold pen at *
 have g:pinLE B.r ((a.cut W ⊔ b.cut ⊤).m (a.cut V ⊔ b.cut ⊤)) ((a.cut W).m (a.cut V ⊔ b.cut ⊤)):=
   charge (supLE sub₁ (sub₂.trans sub₂)) le_rfl
 exact almost_shift (triangle (a.cut U) (a.cut W ⊔ b.cut ⊤) (a.cut V ⊔ b.cut ⊤)) (AlmostLE.add d g) (by abel)
variable (U) in
theorem lip_opp (h:a.Drop b p) (v:a.Cheap V) (w:a.Cheap W) :
   (pinLE B.r (a.pen b V U-a.pen b W U) (p*B.leak W V)):=by
 have d:= h.discount v w
 unfold pen at *
 have g:pinLE B.r ((a.cut W ⊔ b.cut ⊤).m (a.cut V ⊔ b.cut ⊤)) ((a.cut W).m (a.cut V ⊔ b.cut ⊤)):=
   charge (supLE sub₁ (sub₂.trans sub₂)) le_rfl
 exact almost_shift (triangle (a.cut U) (a.cut W ⊔ b.cut ⊤) (a.cut V ⊔ b.cut ⊤)) (AlmostLE.trans g d) (by abel)
theorem defect (h:a.Drop b p) (v:a.Cheap V) (u:a.Cheap U) :
   (pinEq B.r (p*B.leak U V-a.pen b V U) ((a.cut (U ⊔ V)).m (a.cut U ⊔ a.cut V ⊔ b.cut ⊤))):=by

 rw [leak_sup,mul_sub]
 have i:a.cut U ⊔ a.cut V ≤ a.cut (U ⊔ V):=
   supLE (a.cut_mono le_sup_left) (a.cut_mono le_sup_right)
 unfold pen
 refine AlmostEq.symm (AlmostEq.trans (split i _) ?_)
 exact Ticket.eqMove (AlmostEq.sub (h.price (h.solid.sup u v))
   (AlmostEq.add (chain (a.cut U) (a.cut V) (b.cut ⊤)) (h.price v))) (by abel)
theorem close (h:a.Drop b p) (v:a.Cheap V) (u:a.Cheap U)
   (tiny:(pinMuch B.r (B.leak U V) 1)) :
   a.cut U ≤ a.cut V ⊔ b.cut ⊤:=by
 rw [le_iff]
 change (pinLE B.r (a.pen b V U) 0)
 refine AlmostLE.trans (h.discount v u) (AlmostEq.le ?_)
 unfold AlmostEq;rw [sub_zero,mul_comm];exact Much.mul_bounded tiny h.mod_p
end Drop
theorem charge_inc (i:U ≤ W)
   {P:B.Ticket X} (h:P ≤ a.cut V ⊔ b.cut ⊤) :
   (pinLE B.r (a.pen b V W-a.pen b V U) ((a.cut W).m (P ⊔ a.cut U ⊔ b.cut ⊤))):=by

 unfold pen
 have j:P ⊔ a.cut U ⊔ b.cut ⊤ ≤ a.cut U ⊔ (a.cut V ⊔ b.cut ⊤):=
   supLE (supLE (h.trans sub₂) sub₁) (sub₂.trans sub₂)
 exact AlmostLE.trans (AlmostEq.le (AlmostEq.symm (split (a.cut_mono i) _))) (diminish (a.cut W) j)
theorem drop_self (h:a.Solid):a.Drop a 0 where
 arrow:= a.arrow_id
 solid:= h
 nn:= le_rfl
 mod_p:=Grow.zero _
 twist:=by intros;rw [sub_self,zero_mul];exact AlmostEq.refl _
end Label
end Book
end OAI.NumberTheory.RankCircuits.MW
end
end
end
-- OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Kernel
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
namespace Fermion
open PowerSeries
open scoped PowerSeries
def kernelNumerator (i j:ℕ):ℤ:= (-1)^i*((i+j).choose i:ℤ)
def forwardKernel (k:ℕ):ℤ→ℤ
 | .ofNat n=>coeff n (invOneSubPow ℤ k).val
 | .negSucc _=>0
def reverseKernel (k:ℕ) (s:ℤ):ℤ:= (-1)^k*forwardKernel k (-s-k)
theorem forwardKernel_succ_nat (k n:ℕ) :
   forwardKernel (k+1) n=((k+n).choose k:ℤ):=by
 simp [forwardKernel,invOneSubPow_val_succ_eq_mk_add_choose]
theorem differentiated_kernel (r i j:ℕ) :
   negativeChoose r i*(r.choose j:ℤ) =
     kernelNumerator i j*forwardKernel (i+j+1) ((r:ℤ)-j):=by
 by_cases h:j ≤ r
 · obtain ⟨t,rfl⟩:= Nat.exists_eq_add_of_le h
   rw [Nat.cast_add,add_sub_cancel_left,forwardKernel_succ_nat]
   have hn:= Nat.choose_mul (n:= i+j+t) (k:= i+j) (s:= i) (by omega)
   have hsub:i+j+t-i=j+t:=by omega
   rw [hsub,Nat.add_sub_cancel_left] at hn
   have hn':((j+t+i).choose i:ℤ)*(j+t).choose j =
       ((i+j).choose i:ℤ)*(i+j+t).choose (i+j):=by
     exact_mod_cast (by simpa [add_assoc,add_comm,add_left_comm,mul_comm] using hn.symm :
       (j+t+i).choose i*(j+t).choose j=(i+j).choose i*(i+j+t).choose (i+j))
   simpa only [negativeChoose,kernelNumerator,mul_assoc] using congrArg ((-1:ℤ)^i * ·) hn'
 · rw [Nat.choose_eq_zero_of_lt (by omega:r < j)]
   have he:(r:ℤ)-j = .negSucc (j-r-1):=by omega
   simp [he,forwardKernel]
def kernelDifference (f:ℤ→ℤ) (s:ℤ):= f s-f (s-1)
private theorem annihilate (k:ℕ):(1-(X:ℤ⟦X⟧))*(invOneSubPow ℤ (k+1)).val =
   (invOneSubPow ℤ k).val:=by
 simpa using one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ k 1
theorem difference_forwardKernel (k:ℕ) :
   kernelDifference (forwardKernel (k+1))=forwardKernel k:=by
 funext s
 cases s with
 | negSucc n =>
   have he:Int.negSucc n-1 = .negSucc (n+1):=by omega
   simp [kernelDifference,forwardKernel,he]
 | ofNat n =>
   have h:= congrArg (coeff n) (annihilate k)
   cases n with
   | zero =>
     change coeff 0 (invOneSubPow ℤ (k+1)).val-0=coeff 0 (invOneSubPow ℤ k).val
     simpa [sub_mul] using h
   | succ n =>
     unfold kernelDifference
     rw [show Int.ofNat (n+1)-1=Int.ofNat n by simp [Int.ofNat_eq_natCast]]
     change coeff (n+1) (invOneSubPow ℤ (k+1)).val-coeff n (invOneSubPow ℤ (k+1)).val =
       coeff (n+1) (invOneSubPow ℤ k).val
     simpa [sub_mul] using h
theorem difference_reverseKernel (k:ℕ) :
   kernelDifference (reverseKernel (k+1))=reverseKernel k:=by
 funext s
 have h:= congrFun (difference_forwardKernel k) (-s-k)
 unfold kernelDifference at h
 simp only [kernelDifference,reverseKernel,Nat.cast_add,Nat.cast_one,pow_succ]
 rw [show -s-((k:ℤ)+1) = -s-k-1 by ring,
   show -(s-1)-((k:ℤ)+1) = -s-k by ring,← h]
 ring
private theorem iterate_forwardKernel (n k:ℕ) :
   kernelDifference^[n] (forwardKernel (k+n))=forwardKernel k:=by
 induction n with
 | zero=>rfl
 | succ n ih =>
   rw [Function.iterate_succ_apply]
   change kernelDifference^[n] (kernelDifference (forwardKernel ((k+n)+1)))=_
   rw [difference_forwardKernel,ih]
private theorem iterate_reverseKernel (n k:ℕ) :
   kernelDifference^[n] (reverseKernel (k+n))=reverseKernel k:=by
 induction n with
 | zero=>rfl
 | succ n ih =>
   rw [Function.iterate_succ_apply]
   change kernelDifference^[n] (kernelDifference (reverseKernel ((k+n)+1)))=_
   rw [difference_reverseKernel,ih]
theorem kernel_zero_equal:forwardKernel 0=reverseKernel 0:=by
 funext s
 unfold reverseKernel
 simp only [pow_zero,one_mul,Nat.cast_zero,sub_zero]
 rcases s with (_ | n) | n
 · rfl
 · rw [show -Int.ofNat (n+1)=Int.negSucc n by simp [Int.ofNat_eq_natCast,Int.negSucc_eq]]
   simp [forwardKernel,invOneSubPow_zero]
 · rw [show -Int.negSucc n=Int.ofNat (n+1) by simp [Int.ofNat_eq_natCast,Int.negSucc_eq]]
   simp [forwardKernel,invOneSubPow_zero]
theorem kernel_partial_cancellation (L k:ℕ) (h:k ≤ L) :
   kernelDifference^[L] (forwardKernel k)=kernelDifference^[L] (reverseKernel k):=by
 obtain ⟨n,rfl⟩:= Nat.exists_eq_add_of_le h
 rw [add_comm k n,Function.iterate_add_apply,Function.iterate_add_apply]
 rw [show kernelDifference^[k] (forwardKernel k)=forwardKernel 0 by
       simpa using iterate_forwardKernel k 0,
     show kernelDifference^[k] (reverseKernel k)=reverseKernel 0 by
       simpa using iterate_reverseKernel k 0,kernel_zero_equal]
theorem kernel_full_delta (L:ℕ) (s:ℤ) :
   (kernelDifference^[L] (forwardKernel (L+1))) s -
     (kernelDifference^[L] (reverseKernel (L+1))) s=1:=by
 rw [add_comm L 1,iterate_forwardKernel,iterate_reverseKernel]
 rcases s with n | n
 · rw [reverseKernel,show -Int.ofNat n-(↑(1:ℕ):ℤ)=Int.negSucc n by simp [Int.ofNat_eq_natCast,Int.negSucc_eq]; omega]
   simp [forwardKernel,invOneSubPow]
 · rw [reverseKernel,show -Int.negSucc n-(↑(1:ℕ):ℤ)=Int.ofNat n by simp [Int.ofNat_eq_natCast,Int.negSucc_eq]]
   simp [forwardKernel,invOneSubPow]
end Fermion
end
end
section
noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators
def poleEmbed (rev:Bool) (k:ℕ) (P:Polynomial ℤ):LaurentPolynomial ℤ:=
 if rev then LaurentPolynomial.C ((-1)^k)*(T (-(k:ℤ))*invert P.toLaurent)
 else P.toLaurent
private theorem poleEmbed_mul (rev:Bool) (k l:ℕ) (P Q:Polynomial ℤ) :
   poleEmbed rev (k+l) (P*Q)=poleEmbed rev k P*poleEmbed rev l Q:=by
 cases rev
 · simp [poleEmbed]
 · simp only [poleEmbed,ite_true,pow_add,map_mul,Nat.cast_add,neg_add,T_add]
   ring
def PoleApprox (rev:Bool) (k:ℕ) (c:ℤ) (p:ℕ→LaurentPolynomial ℤ):Prop:=
 ∃ P:ℕ→Polynomial ℤ,(∀ N,p N=poleEmbed rev k (P N)) ∧
   ∀ n:ℕ,∀ᶠ N in atTop,(P N).coeff n=c*forwardKernel k n
namespace PoleApprox
theorem constant (rev:Bool) (c:ℤ) :
   PoleApprox rev 0 c (fun _ ↦ LaurentPolynomial.C c):=by
 refine ⟨fun _ ↦ Polynomial.C c,fun N ↦ ?_,fun n ↦ Eventually.of_forall fun N ↦ ?_⟩
 · cases rev <;> simp [poleEmbed]
 · change (Polynomial.C c).coeff n=c*PowerSeries.coeff n _
   rw [Polynomial.coeff_C,invOneSubPow_zero]
   simp [mul_ite]
theorem mul {rev:Bool} {k l:ℕ} {c d:ℤ} {p q:ℕ→LaurentPolynomial ℤ}
   (hp:PoleApprox rev k c p) (hq:PoleApprox rev l d q) :
   PoleApprox rev (k+l) (c*d) (fun N ↦ p N*q N):=by
 obtain ⟨P,hP,cp⟩:= hp
 obtain ⟨Q,hQ,cq⟩:= hq
 refine ⟨fun N ↦ P N*Q N,fun N ↦ by dsimp only; rw [hP,hQ,poleEmbed_mul],fun n ↦ ?_⟩
 filter_upwards [(eventually_all_finset (Finset.HasAntidiagonal.antidiagonal n)).mpr
     (fun (t:ℕ × ℕ) _ ↦ (cp t.1).and (cq t.2))] with N hN
 rw [Polynomial.coeff_mul]
 change _=(c*d)*coeff n (invOneSubPow ℤ (k+l)).val
 rw [invOneSubPow_add,Units.val_mul,PowerSeries.coeff_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro t ht
 rw [(hN t ht).1,(hN t ht).2]
 unfold forwardKernel
 ring
end PoleApprox
def trimPole (rev:Bool) (k:ℕ) (c:ℤ) (n:ℕ):LaurentPolynomial ℤ:=
 if rev then ∑ t∈Finset.range n,
   LaurentPolynomial.C ((-1)^k*c*forwardKernel k (t:ℤ))*T (-(t:ℤ)-k)
 else ∑ t∈Finset.range n,LaurentPolynomial.C (c*forwardKernel k (t:ℤ))*T t
private def approxPoly (k:ℕ) (c:ℤ) (n:ℕ):Polynomial ℤ:=
 ∑ t∈Finset.range n,Polynomial.monomial t (c*forwardKernel k t)
private theorem trimPole_eq_embed (rev:Bool) (k:ℕ) (c:ℤ) (n:ℕ) :
   trimPole rev k c n=poleEmbed rev k (approxPoly k c n):=by
 cases rev
 · simp [trimPole,poleEmbed,approxPoly,map_sum]
 · simp only [trimPole,poleEmbed,ite_true,approxPoly,map_sum,Polynomial.toLaurent_C_mul_T,
     map_mul,invert_C,invert_T,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro t _
   rw [sub_eq_add_neg,T_add]
   ring
theorem PoleApprox.trim (rev:Bool) (k:ℕ) (c:ℤ) (d:ℕ) :
   PoleApprox rev k c (fun N ↦ trimPole rev k c (N-d)):=by
 refine ⟨fun N ↦ approxPoly k c (N-d),fun N ↦ trimPole_eq_embed _ _ _ _,fun n ↦ ?_⟩
 filter_upwards [eventually_ge_atTop (n+d+1)] with N hN
 have hn:n < N-d:=by omega
 rw [approxPoly,← Polynomial.lcoeff_apply,map_sum]
 simp [Polynomial.lcoeff_apply,Polynomial.coeff_monomial,Finsupp.single_apply,hn]
private theorem coeff_toLaurent_nat (P:Polynomial ℤ) (n:ℕ) :
   P.toLaurent.coeff n=P.coeff n:=by
 rw [LaurentPolynomial.coeff_toLaurent]
 exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n
private theorem coeff_toLaurent_neg (P:Polynomial ℤ) (n:ℕ) :
   P.toLaurent.coeff (.negSucc n)=0:=by
 rw [LaurentPolynomial.coeff_toLaurent]
 apply Finsupp.mapDomain_of_not_mem_image_support
 rintro ⟨a,_,ha⟩
 change (a:ℤ) = .negSucc n at ha
 omega
theorem PoleApprox.coeff {rev:Bool} {k:ℕ} {c:ℤ} {p:ℕ→LaurentPolynomial ℤ}
   (h:PoleApprox rev k c p) (s:ℤ) :
   ∀ᶠ N in atTop,(p N).coeff s=c*(if rev then reverseKernel else forwardKernel) k s:=by
 obtain ⟨P,hP,cp⟩:= h
 have hcoeff (t:ℤ):∀ᶠ N in atTop,(P N).toLaurent.coeff t=c*forwardKernel k t:=by
   cases t with
   | ofNat n=>simpa only [Int.ofNat_eq_natCast,coeff_toLaurent_nat] using cp n
   | negSucc n=>exact Eventually.of_forall fun N ↦ by rw [coeff_toLaurent_neg]; simp [forwardKernel]
 cases rev
 · simpa [hP,poleEmbed] using hcoeff s
 · filter_upwards [hcoeff (-s-k)] with N hN
   rw [hP]
   simp only [poleEmbed,ite_true,reverseKernel]
   change (AddMonoidAlgebra.single 0 ((-1:ℤ)^k) *
     (AddMonoidAlgebra.single (-(k:ℤ)) 1*invert (P N).toLaurent)).coeff s=_
   simp only [AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add,neg_neg,
     one_mul,invert_apply]
   rw [show -((k:ℤ)+s) = -s-k by ring,hN]
   ring
end Fermion
end
end
section
namespace Fermion
open LaurentPolynomial Finset
noncomputable section
theorem contractionPolynomial_forward (N i j:ℕ) :
   contractionPolynomial N (false,i) (true,j) =
     ∑ t∈range (N-j),C (kernelNumerator i j*forwardKernel (i+j+1) (t:ℤ)) *
       T (t:ℤ):=by
 rw [contractionPolynomial,Fin.sum_univ_eq_sum_range
   (fun r ↦ annihilationCoeff (false,i) r*creationCoeff (true,j) r)]
 induction N with
 | zero=>simp
 | succ N ih =>
   rw [sum_range_succ,ih]
   by_cases hj:j ≤ N
   · rw [show N+1-j=(N-j)+1 by omega,sum_range_succ]
     congr 1
     simp only [annihilationCoeff,creationCoeff,fieldExponent,Bool.false_eq_true,ite_false,
       ite_true,T_zero,mul_one,Nat.cast_sub hj,← mul_assoc,← map_mul,differentiated_kernel]
   · have h₀:N.choose j=0:= Nat.choose_eq_zero_of_lt (by omega)
     simp [show N+1-j=0 by omega,show N-j=0 by omega,creationCoeff,h₀]
end
end Fermion
end
section
namespace Fermion
open LaurentPolynomial
private theorem reverse_kernelNumerator (i j:ℕ) :
   -kernelNumerator j i=(-1) ^ (i+j+1)*kernelNumerator i j:=by
 have hsign:(-1:ℤ)^i*(-1)^i=1:=by rw [← mul_pow]; simp
 unfold kernelNumerator
 rw [add_comm j i,← Nat.choose_symm_add (a:= i) (b:= j),pow_succ,pow_add]
 linear_combination ((-1:ℤ)^j*((i+j).choose i:ℤ))*hsign
private theorem reverse_contraction_mode (i j t:ℕ) :
   -(annihilationCoeff (true,j) (i+t)*creationCoeff (false,i) (i+t)) =
     C (((-1) ^ (i+j+1):ℤ)*kernelNumerator i j*forwardKernel (i+j+1) (t:ℤ)) *
       T (-(t:ℤ)-i-j-1):=by
 have hd:= differentiated_kernel (i+t) j i
 rw [Nat.cast_add,add_sub_cancel_left,add_comm j i] at hd
 simp only [annihilationCoeff,creationCoeff,fieldExponent,ite_true,Bool.false_eq_true,ite_false,
   T_zero,mul_one,Nat.cast_add]
 rw [mul_right_comm (C _) (T _) (C _),← map_mul,← neg_mul,← map_neg,hd,← neg_mul,
   reverse_kernelNumerator]
 congr 2
 ring
theorem neg_contractionPolynomial_reverse (N i j:ℕ) :
   -contractionPolynomial N (true,j) (false,i) =
     ∑ t∈Finset.range (N-i),
       C (((-1)^(i+j+1):ℤ)*kernelNumerator i j*forwardKernel (i+j+1) (t:ℤ)) *
         T (-(t:ℤ)-i-j-1):=by
 unfold contractionPolynomial
 rw [Fin.sum_univ_eq_sum_range (fun r ↦ annihilationCoeff (true,j) r*creationCoeff (false,i) r),
   ← Finset.sum_neg_distrib]
 have hvanish (n:ℕ) (hn:n ≤ i) :
     ∑ r∈Finset.range n,-(annihilationCoeff (true,j) r*creationCoeff (false,i) r)=0:=by
   apply Finset.sum_eq_zero
   intro r hr
   simp [creationCoeff,Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hr).trans_le hn)]
 rcases le_total N i with hN | hN
 · rw [hvanish N hN,Nat.sub_eq_zero_of_le hN]
   simp
 · obtain ⟨k,rfl⟩:= Nat.exists_eq_add_of_le hN
   rw [Finset.sum_range_add,hvanish i le_rfl,zero_add,Nat.add_sub_cancel_left]
   exact Finset.sum_congr rfl fun t _ ↦ reverse_contraction_mode i j t
end Fermion
end
section
namespace Fermion
theorem poleApprox_contractionPolynomial (rev:Bool) (i j:ℕ) :
   PoleApprox rev (i+j+1) (kernelNumerator i j)
     (fun N ↦ if rev then -contractionPolynomial N (true,j) (false,i)
       else contractionPolynomial N (false,i) (true,j)):=by
 cases rev
 · simpa only [Bool.false_eq_true,ite_false,contractionPolynomial_forward,trimPole] using
     PoleApprox.trim false (i+j+1) (kernelNumerator i j) j
 · simpa only [ite_true,neg_contractionPolynomial_reverse,trimPole,Nat.cast_add,Nat.cast_one,
     sub_add_eq_sub_sub] using PoleApprox.trim true (i+j+1) (kernelNumerator i j) i
end Fermion
end
section
namespace Fermion
variable {α:Type*}
def wordWeight (mode:α→ℕ) (l:List α):ℕ:= (l.map (fun x ↦ 2*mode x+1)).sum
theorem wordWeight_eq (mode:α→ℕ) (l:List α) :
   wordWeight mode l=2*(l.map mode).sum+l.length:=by
 induction l with
 | nil=>rfl
 | cons x l ih =>
   simp only [wordWeight,List.map_cons,List.sum_cons,List.length_cons] at *
   omega
private theorem wordWeight_erase (mode:α→ℕ) (l:List α) (j:Fin l.length) :
   wordWeight mode (l.eraseIdx j.val)+(2*mode l[j.val]+1)=wordWeight mode l:=by
 induction l with
 | nil=>exact Fin.elim0 j
 | cons x l ih =>
   cases j using Fin.cases with
   | zero=>simp [wordWeight,Nat.add_comm]
   | succ k =>
     have h:= ih k
     simp only [wordWeight,List.map_cons,List.sum_cons,Fin.val_succ,
       List.eraseIdx_cons_succ,List.getElem_cons_succ] at *
     omega
namespace Matching
def poleOrder (mode:α→ℕ):{l r:List α}→Matching l r→ℕ
 | [],_,_=>0
 | _ :: _,_,.inl p=>poleOrder mode p
 | x :: _,r,.inr ⟨j,p⟩=>mode x+mode r[j.val]+1+poleOrder mode p
theorem twice_poleOrder_add_residual (mode:α→ℕ) (l r:List α) (p:Matching l r) :
   2*p.poleOrder mode+wordWeight mode p.residual=wordWeight mode l+wordWeight mode r:=by
 induction l generalizing r with
 | nil=>simp [poleOrder,residual,wordWeight]
 | cons x l ih =>
   rcases p with p | ⟨j,p⟩
   · have h:= ih r p
     simp only [poleOrder,residual,wordWeight,List.map_cons,List.sum_cons] at *
     omega
   · have h:= ih _ p
     have h':= wordWeight_erase mode r j
     simp only [poleOrder,residual,wordWeight,List.map_cons,List.sum_cons] at *
     omega
theorem poleOrder_le_of_residual_ne_nil (mode:α→ℕ) {l r:List α}
   (p:Matching l r) (hlr:l.length=r.length) (hp:p.residual≠[]) :
   p.poleOrder mode ≤ order (wordWeight mode l) (wordWeight mode r):=by
 have h:= p.twice_poleOrder_add_residual mode ..
 rw [wordWeight_eq,wordWeight_eq mode l,wordWeight_eq mode r] at h
 have hn:0 < p.residual.length:= List.length_pos_iff.mpr hp
 simp only [order,wordWeight_eq]
 omega
theorem poleOrder_eq_of_residual_nil (mode:α→ℕ) {l r:List α}
   (p:Matching l r) (hlr:l.length=r.length) (hl:l≠[]) (hp:p.residual = []) :
   p.poleOrder mode=order (wordWeight mode l) (wordWeight mode r)+1:=by
 have h:= p.twice_poleOrder_add_residual mode ..
 rw [hp] at h
 have hn:0 < l.length:= List.length_pos_iff.mpr hl
 simp only [show wordWeight mode []=0 from rfl,add_zero,wordWeight_eq] at h
 simp only [order,wordWeight_eq]
 omega
end Matching
end Fermion
end
section
namespace Fermion.Matching
open LaurentPolynomial
noncomputable section
theorem weight_product_estimate {α:Type*} (mode:α→ℕ)
   (R:ℕ→ℤ→(ℕ→LaurentPolynomial ℤ)→Prop)
   (hC: ∀ c,R 0 c (fun _ ↦ C c))
   (hmul: ∀ {i j c d f g},R i c f→R j d g→R (i+j) (c*d) (fun N ↦ f N*g N))
   (num:α→α→ℤ) (kern:ℕ→α→α→LaurentPolynomial ℤ)
   (l r:List α) (p:Matching l r)
   (hatom: ∀ x∈l,∀ y∈r,R (mode x+mode y+1) (num x y) (fun N ↦ kern N x y)) :
   R (p.poleOrder mode) (p.weight num) (fun N ↦ p.weight (kern N)):=by
 induction l generalizing r with
 | nil=>simpa [poleOrder,weight] using hC 1
 | cons x l ih =>
   rcases p with p | ⟨j,p⟩
   · exact ih _ p (fun y hy ↦ hatom y (List.mem_cons_of_mem _ hy))
   · have htail:= ih _ p (fun y hy z hz ↦
       hatom y (List.mem_cons_of_mem _ hy) z (List.mem_of_mem_eraseIdx hz))
     have hpair:= hatom x List.mem_cons_self _ (List.getElem_mem j.isLt)
     have hsign:= hC (((-1:ℤ)^l.length)*((-1:ℤ)^j.val))
     have hprod:= hmul (hmul hsign hpair) htail
     simpa only [poleOrder,weight,Nat.zero_add,map_mul,map_pow,map_neg,map_one,
       mul_assoc] using hprod
end
end Fermion.Matching
end
section
namespace Fermion.Matching
theorem weightPoleApprox (rev:Bool) (l r:List FieldLabel) (p:Matching l r)
   (hl: ∀ f∈l,f.1=false) (hr: ∀ g∈r,g.1=true) :
   PoleApprox rev (p.poleOrder Prod.snd) (p.weight (fun x y ↦ kernelNumerator x.2 y.2))
     (fun N ↦ p.weight (fun x y ↦ if rev then -contractionPolynomial N y x
       else contractionPolynomial N x y)):=by
 apply weight_product_estimate Prod.snd (PoleApprox rev) (PoleApprox.constant rev)
   (fun h g ↦ PoleApprox.mul h g)
 intro x hx y hy
 have hxy:= poleApprox_contractionPolynomial rev x.2 y.2
 obtain ⟨side,i⟩:= x
 obtain ⟨other,j⟩:= y
 have hs:side=false:= hl _ hx
 have ht:other=true:= hr _ hy
 subst side other
 exact hxy
end Fermion.Matching
end
section
noncomputable section
namespace Fermion
open Filter LaurentPolynomial
def laurentAction (P:LaurentPolynomial ℤ) (f:ℤ→ℤ) (s:ℤ):ℤ:=
 ∑ t∈P.coeff.support,f (s-t)*P.coeff t
theorem laurentAction_coeff (P Q:LaurentPolynomial ℤ) (s:ℤ) :
   (Q*P).coeff s=laurentAction P Q.coeff s:=by
 simpa only [laurentAction,Finsupp.sum,sub_eq_add_neg] using
   AddMonoidAlgebra.coeff_mul_apply_right Q P s
theorem eventually_coeff_mul_residual (p:ℕ→LaurentPolynomial ℤ) (f:ℤ→ℤ)
   (h: ∀ s,∀ᶠ N:ℕ in atTop,(p N).coeff s=f s)
   (P:LaurentPolynomial ℤ) (s:ℤ) :
   ∀ᶠ N:ℕ in atTop,(p N*P).coeff s=laurentAction P f s:=by
 have hall: ∀ᶠ N:ℕ in atTop,∀ t∈P.coeff.support,(p N).coeff (s-t)=f (s-t):=
   (eventually_all_finset _).mpr (fun t _=>h (s-t))
 filter_upwards [hall] with N hN
 rw [laurentAction_coeff]
 exact Finset.sum_congr rfl fun t ht=>congrArg (· * P.coeff t) (hN t ht)
theorem coeff_clear_pow (Q:LaurentPolynomial ℤ) (L:ℕ) (s:ℤ) :
   ((1-T 1)^L*Q).coeff s=(kernelDifference^[L] Q.coeff) s:=by
 induction L generalizing s with
 | zero=>simp
 | succ L ih =>
   rw [pow_succ',mul_assoc,sub_mul,one_mul,Function.iterate_succ_apply']
   rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
   simp only [kernelDifference,T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,← ih]
   rw [show -(1:ℤ)+s=s-1 by omega]
private theorem eventually_kernelDifference_iterate (p:ℕ→ℤ→ℤ) (f:ℤ→ℤ)
   (h: ∀ s,∀ᶠ N:ℕ in atTop,p N s=f s) (L:ℕ) (s:ℤ) :
   ∀ᶠ N:ℕ in atTop,(kernelDifference^[L] (p N)) s=(kernelDifference^[L] f) s:=by
 induction L generalizing s with
 | zero=>exact h s
 | succ L ih =>
   filter_upwards [ih s,ih (s-1)] with N h₁ h₂
   simp only [Function.iterate_succ_apply',kernelDifference,h₁,h₂]
theorem eventually_coeff_clear_residual (p:ℕ→LaurentPolynomial ℤ) (f:ℤ→ℤ)
   (h: ∀ s,∀ᶠ N:ℕ in atTop,(p N).coeff s=f s)
   (P:LaurentPolynomial ℤ) (L:ℕ) (s:ℤ) :
   ∀ᶠ N:ℕ in atTop,((1-T 1)^L*(p N*P)).coeff s =
     laurentAction P (kernelDifference^[L] f) s:=by
 simp_rw [← mul_assoc]
 apply eventually_coeff_mul_residual
 intro t
 simp_rw [coeff_clear_pow]
 exact eventually_kernelDifference_iterate (fun N=>(p N).coeff) f h L t
theorem laurentAction_kernel_partial_cancellation (P:LaurentPolynomial ℤ) (L k:ℕ)
   (h:k ≤ L) (s:ℤ) :
   laurentAction P (kernelDifference^[L] (forwardKernel k)) s =
     laurentAction P (kernelDifference^[L] (reverseKernel k)) s:=by
 rw [kernel_partial_cancellation L k h]
theorem laurentAction_kernel_full_delta (P:LaurentPolynomial ℤ) (L:ℕ) (s:ℤ) :
   laurentAction P (kernelDifference^[L] (forwardKernel (L+1))) s -
     laurentAction P (kernelDifference^[L] (reverseKernel (L+1))) s =
     ∑ t∈P.coeff.support,P.coeff t:=by
 unfold laurentAction
 rw [← Finset.sum_sub_distrib]
 exact Finset.sum_congr rfl fun t _=>by rw [← sub_mul,kernel_full_delta,one_mul]
theorem iterate_kernelDifference_const_mul (a:ℤ) (f:ℤ→ℤ) (L:ℕ) :
   kernelDifference^[L] (fun s=>a*f s)=fun s=>a*(kernelDifference^[L] f) s:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
   funext s
   simp only [Function.iterate_succ_apply',ih,kernelDifference,mul_sub]
theorem laurentAction_const_mul (P:LaurentPolynomial ℤ) (a:ℤ) (f:ℤ→ℤ) (s:ℤ) :
   laurentAction P (fun t=>a*f t) s=a*laurentAction P f s:=by
 simp only [laurentAction,Finset.mul_sum,mul_assoc]
theorem eventually_coeff_clear_residual_const_mul (p:ℕ→LaurentPolynomial ℤ)
   (a:ℤ) (f:ℤ→ℤ) (h: ∀ s,∀ᶠ N:ℕ in atTop,(p N).coeff s=a*f s)
   (P:LaurentPolynomial ℤ) (L:ℕ) (s:ℤ) :
   ∀ᶠ N:ℕ in atTop,((1-T 1)^L*(p N*P)).coeff s =
     a*laurentAction P (kernelDifference^[L] f) s:=by
 simpa only [iterate_kernelDifference_const_mul,laurentAction_const_mul] using
   eventually_coeff_clear_residual p _ h P L s
theorem eventually_coeff_clear_partial (p q:ℕ→LaurentPolynomial ℤ) (a:ℤ)
   (k L:ℕ) (hk:k ≤ L)
   (hp: ∀ s,∀ᶠ N:ℕ in atTop,(p N).coeff s=a*forwardKernel k s)
   (hq: ∀ s,∀ᶠ N:ℕ in atTop,(q N).coeff s=a*reverseKernel k s)
   (P:LaurentPolynomial ℤ) (s:ℤ) :
   ∀ᶠ N:ℕ in atTop,((1-T 1)^L*(p N*P)).coeff s -
     ((1-T 1)^L*(q N*P)).coeff s=0:=by
 filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
   eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
 rw [h₁,h₂,laurentAction_kernel_partial_cancellation P L k hk,sub_self]
theorem eventually_coeff_clear_full (p q:ℕ→LaurentPolynomial ℤ) (a:ℤ) (L:ℕ)
   (hp: ∀ s,∀ᶠ N:ℕ in atTop,(p N).coeff s=a*forwardKernel (L+1) s)
   (hq: ∀ s,∀ᶠ N:ℕ in atTop,(q N).coeff s=a*reverseKernel (L+1) s)
   (P:LaurentPolynomial ℤ) (s:ℤ) :
   ∀ᶠ N:ℕ in atTop,((1-T 1)^L*(p N*P)).coeff s -
     ((1-T 1)^L*(q N*P)).coeff s=a * ∑ t∈P.coeff.support,P.coeff t:=by
 filter_upwards [eventually_coeff_clear_residual_const_mul p a _ hp P L s,
   eventually_coeff_clear_residual_const_mul q a _ hq P L s] with N h₁ h₂
 rw [h₁,h₂,← mul_sub,laurentAction_kernel_full_delta]
end Fermion
end
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial Filter
private theorem sum_empty_residual (α β:State) :
   ∑ t∈(mixedNormal [] α β).coeff.support,(mixedNormal [] α β).coeff t =
     (if α=β then 1 else 0):=by
 by_cases h:α=β
 · simp only [mixedNormal,ite_eq_left h,AddMonoidAlgebra.one_def,AddMonoidAlgebra.coeff_single,
     Finsupp.support_single _ (one_ne_zero:(1:ℤ)≠0),Finset.sum_singleton,
     Finsupp.single_eq_same]
 · simp [mixedNormal,h]
theorem Matching.eventually_clear_of_coeff {l r:List FieldLabel} (p:Matching l r)
   (hlen:l.length=r.length) (hne:l≠[])
   (f g:ℕ→LaurentPolynomial ℤ) (a:ℤ)
   (hf: ∀ t,∀ᶠ N in atTop,(f N).coeff t=a*forwardKernel (p.poleOrder Prod.snd) t)
   (hg: ∀ t,∀ᶠ N in atTop,(g N).coeff t=a*reverseKernel (p.poleOrder Prod.snd) t)
   (α β:State) (s:ℤ) :
   let L:= order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
   let P:= mixedNormal p.residual α β
   ∀ᶠ N in atTop,((1-T 1)^L*(f N*P)).coeff s -
     ((1-T 1)^L*(g N*P)).coeff s =
     if p.residual = [] then a*(if α=β then 1 else 0) else 0:=by
 dsimp only
 by_cases hp:p.residual = []
 · have hk:= p.poleOrder_eq_of_residual_nil Prod.snd hlen hne hp
   rw [hk] at hf hg
   simpa only [hp,ite_true,sum_empty_residual] using
     eventually_coeff_clear_full f g a _ hf hg (mixedNormal p.residual α β) s
 · simpa only [ite_eq_right hp] using eventually_coeff_clear_partial f g a _ _
     (p.poleOrder_le_of_residual_ne_nil Prod.snd hlen hp) hf hg (mixedNormal p.residual α β) s
end Fermion
end
end
section
noncomputable section
namespace Fermion
open LaurentPolynomial Filter
theorem Matching.eventually_clear_term {l r:List FieldLabel} (p:Matching l r)
   (hlen:l.length=r.length) (hne:l≠[])
   (hl: ∀ f∈l,f.1=false) (hr: ∀ g∈r,g.1=true) (α β:State) (s:ℤ) :
   let L:= order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
   let P:= mixedNormal p.residual α β
   ∀ᶠ N in atTop,((1-T 1)^L*(p.weight (contractionPolynomial N)*P)).coeff s -
     ((1-T 1)^L*(p.weight (fun x y=>-contractionPolynomial N y x)*P)).coeff s =
     if p.residual = [] then p.weight (fun x y=>kernelNumerator x.2 y.2) *
       (if α=β then 1 else 0) else 0:=by
 apply p.eventually_clear_of_coeff hlen hne
 · intro t
   simpa only [Bool.false_eq_true,↓reduceIte] using
     (Matching.weightPoleApprox false l r p hl hr).coeff t
 · intro t
   simpa only [↓reduceIte] using (Matching.weightPoleApprox true l r p hl hr).coeff t
end Fermion
end
end
section
namespace Fermion
open Finset LaurentPolynomial
private theorem multiplier_succ_succ (L a:ℕ) :
   multiplier (L+1) (a+1)=multiplier L (a+1)-multiplier L a:=by
 simp only [multiplier,pow_succ,Nat.choose_succ_succ,Nat.cast_add]
 ring
theorem iterate_kernelDifference_eq_sum (f:ℤ→ℤ) (L:ℕ) (s:ℤ) :
   (kernelDifference^[L] f) s = ∑ a∈range (L+1),multiplier L a*f (s-a):=by
 induction L generalizing s with
 | zero=>simp [multiplier]
 | succ L ih =>
   rw [Function.iterate_succ_apply',kernelDifference,ih,ih,sum_range_succ' (n:= L+1)]
   simp_rw [multiplier_succ_succ,sub_mul]
   rw [sum_sub_distrib]
   have hsum:(∑ a∈range (L+1),multiplier L (a+1)*f (s-(a+1:ℕ))) +
       multiplier L 0*f (s-(0:ℕ)) = ∑ a∈range (L+1),multiplier L a*f (s-a):=by
     rw [← sum_range_succ' (fun a ↦ multiplier L a*f (s-a))]
     rw [sum_range_succ]
     simp [multiplier]
   have hshift (a:ℕ):s-(a+1:ℕ)=s-1-a:=by push_cast; ring
   simp only [hshift] at *
   simp only [multiplier,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,
     Nat.cast_zero,sub_zero] at *
   omega
theorem iterate_kernelDifference_eq_fin_sum (f:ℤ→ℤ) {L H:ℕ} (h:L ≤ H) (s:ℤ) :
   (kernelDifference^[L] f) s = ∑ a:Fin (H+1),multiplier L a*f (s-a):=by
 rw [iterate_kernelDifference_eq_sum,Fin.sum_univ_eq_sum_range (fun a:ℕ ↦ multiplier L a*f (s-a))]
 apply sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
 · intro a ha
   have hla:L < a:=by simpa using (mem_sdiff.mp ha).2
   simp [multiplier,Nat.choose_eq_zero_of_lt hla]
 · intro _ _
   rfl
theorem coeff_clear_pow_multiplier (f:LaurentPolynomial ℤ) (L:ℕ) (s:ℤ) :
   ((1-T 1)^L*f).coeff s = ∑ a∈range (L+1),multiplier L a*f.coeff (s-a):=by
 rw [coeff_clear_pow,iterate_kernelDifference_eq_sum]
end Fermion
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
