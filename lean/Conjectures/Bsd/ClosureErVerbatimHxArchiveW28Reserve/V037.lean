import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V036
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostLE → leq37, AlmostEq → aeq37, Much → much37
namespace OAI.NumberTheory.RankCircuits
namespace NSA
private lemma qPlot37 {I:Probe} {α:I→Sort*} {S:Space} [∀ i,Law (α i) S]
  (x: ∀ i,α i) (h:Plot x:=by
   with_reducible repeat' first
    | assumption | exact (legal_all _).plot
    | apply PV.mul | apply PV.div | apply PV.add | apply PV.sub | apply PV.hi | apply PV.lo
    | apply PV.inv | apply PV.castN | apply PV.log | apply PV.succ | apply Transfer.Prog.plot_read
    | apply Transfer.Prog.plot_readType | apply Transfer.Prog.plot_readProp | apply Transfer.Prog.plot_push
    | apply Transfer.Prog.plot_assumeProof | apply plot_ite
    | apply Lift.plot_map₂ | apply Lift.plot_map) :
  Plot x:=h
private theorem constPlot37 {α:Sort*} {β:Type*} {S T:Space}
    [Law α S] [Law β T] {x:β} (h:Legal x):Legal (fun _:α=>x):=
  legal_fun fun _ _ _=>h.plot
end NSA
namespace NSA
open OAI.NumberTheory.RankCircuits.Growth
section
variable {F:Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {g x y z a b c d m n w v:F}
private theorem le31 (h:x≤y):AlmostLE g x y:=by
  unfold AlmostLE
  rw [max_eq_right (sub_nonpos.mpr h)]
  exact fun e=>one_ne_zero e.eq_zero
private theorem bound31 (e:Much g z 1) (h:x-y≤z):AlmostLE g x y:=by
  refine Grow.trans_much (Grow.of_abs_le ?_) e
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le (h.trans (le_abs_self _)) (abs_nonneg _)
private theorem move31 (p:AlmostLE g a b) (h:x-y≤a-b):AlmostLE g x y:=
  bound31 (z:=max (a-b) 0) p (h.trans (le_max_left ..))
private theorem mod31 (p:Grow g y 1) (l:0≤x) (u:x≤y):Grow g x 1:=
  Grow.trans (Grow.of_abs_le ((abs_of_nonneg l).le.trans (u.trans (le_abs_self _)))) p
private theorem tinyMul31 (p:Much g x 1) (m:Grow g y 1):Much g (x*y) 1:=by
  intro h
  apply p
  exact h.trans (by simpa only [mul_one] using (Grow.refl x).mul m)
private theorem sumBound32 (h:0<m) (e:x-y≤m*(a-b)) (p:Grow g m 1)
    (q:AlmostLE g a b):AlmostLE g x y:=by
  apply bound31 (tinyMul31 (x:=max (a-b) 0) q p)
  rw [mul_comm]
  exact e.trans (mul_le_mul_of_nonneg_left (le_max_left ..) h.le)
end
end NSA
namespace NSA
open Transfer
private theorem truth32 {j:ShelfModel.Stage} {x:Hy Prop}
    {s:ShelfModel.Sample→Prop} (h:Rep j x s):Tr j (Truth x) s:=by
  have e:Truth x↔x=std True:=
    ⟨fun u=>truth_ext (iff_of_true u ((truth_std True).mpr trivial)),
      fun t=>t.symm ▸ (truth_std True).mpr trivial⟩
  exact e.trans ((h.eq_iff (rep_std j True)).trans (by simp))
private theorem cell37 {a x:Hy Real} {g:Scale} (p:0<a) (u:g.Mod a)
    (v:g.Mod a⁻¹) (h:a≤x) (l:x≤2*a):0<x∧g.Mod x∧g.Mod x⁻¹:=by
  have t:=p.trans_le h
  rw [two_mul] at l
  exact ⟨t,mod31 (u.add u) t.le l,mod31 v (inv_nonneg.mpr t.le) ((inv_le_inv₀ t p).mpr h)⟩
private theorem res37 {g G:Scale} {x y:Hy Real} (h:g≤G) (k:G.R) (m:G.Mod y) :
    Growth.AlmostEq g.v x (k*G.res y).val↔Growth.AlmostEq g.v x (k.val*y):=by
  have a:=Scale.Tiny.mono (G:=G) (Scale.Tiny.mul_mod (G:=G) (Scale.res_approx m) k.mod) h
  rw [sub_mul,mul_comm y,mul_comm (G.res y).val] at a
  rw [Scale.R.val_mul]
  constructor
  · intro e
    have b:=Scale.Tiny.sub (G:=g) e a
    rwa [sub_sub_sub_cancel_right] at b
  · intro e
    have b:=Scale.Tiny.add (G:=g) e a
    rwa [sub_add_sub_cancel] at b
private theorem powOne37 (x:Hy Real):x^(1:Hy Nat)=x:=by
  obtain ⟨j,s,h⟩ :=exists_rep_hy x
  exact ((Lift.rep_map₂ (· ^ ·) h (rep_std j (1:Nat))).eq_iff h).mpr
    (Filter.Eventually.of_forall fun _=>pow_one _)
private theorem powLe37 (x:Hy Real) (n:Hy Nat) (hx:1≤x):1≤x^n:=by
  obtain ⟨j,s,t,h,k⟩ :=pair_rep_hy x n
  have v:=rep_std j (1:Real)
  exact (truth32 (Lift.rep_map₂ (· ≤ ·) v (Lift.rep_map₂ (· ^ ·) h k))).mpr
    (((truth32 (Lift.rep_map₂ (· ≤ ·) v h)).mp hx).mono fun _ e=>one_le_pow₀ e)
end NSA
-- Unit OAI.NumberTheory.RankCircuits.Lens.HMass
section
noncomputable section
namespace Square
open NSA HX Growth
open RateGrid
open scoped Tally
variable {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {s:Slot}
namespace RadialView
variable {X Y:C.Obj}
abbrev dimMass (P:RadialView X) (U:X.Sub):CellMass G:=
  fun x y=>((P.slice x y).image U).dim
abbrev hlMass (P:RadialView X) (s:Slot) (U:X.Sub):CellMass G:=
  fun x y=>P.hl s ((P.slice x y).image U)
variable {P:RadialView X} {U:X.Sub}
namespace On
theorem slice_image_all (p:P.On s.a s.b) (U:X.Sub):(P.slice s.a s.b).image U=U:=by
  rw [p.slice_all]
  apply Obj.Sub.ext; intro x; simp [Hom.mem_image]
theorem dimMass_full (p:P.On s.a s.b) (U:X.Sub) :
    P.dimMass U s.a s.b=U.dim:=by rw [dimMass,p.slice_image_all]
theorem hlMass_full (p:P.On s.a s.b) (U:X.Sub) :
    P.hlMass s U s.a s.b=P.hl s U:=by rw [hlMass,p.slice_image_all]
variable {x y:(Hy ℝ)}
private theorem slice_mod (P:RadialView X) (m:g.Mod U.dim.val) (x y:(Hy ℝ)) :
    g.Mod ((P.slice x y).image U).dim.val:=by
  exact mod31 m ((P.slice x y).image U).dim_nonneg (Scale.R.val_le.mpr ((P.slice x y).dim_image_le U))
set_option maxHeartbeats 500000 in
theorem hlMass_upper (p:P.On s.a s.b) (hs:s.Warm g G) (m:g.Mod U.dim.val) :
    (P.hlMass s U).Upper s g where
  legal:=
    legal_fun fun _ _ x=>plot_fun fun _ r1 _ y =>
      by
        have b:Legal X:=legal_all X
        have t:=(((legal_slice.app b).app p.legal).map (x.r7 r1)).app y
        exact (((legal_hl.app (legal_all X)).app p.legal).app (legal_all s)).map ((((Hom.legal_image.app b).app b).map t).app (legal_all U).plot)
  nonneg:=by
    intro x y _
    have e:=Scale.R.val_le.mpr (p.hl_nonneg ((P.slice x y).image U))
    rw [Scale.R.val_zero] at e
    exact e
  mod:=by
    intro x y _
    exact p.hl_mod hs (slice_mod P m x y)
  subadd:=by
    intro x y z c d
    unfold hlMass
    have e:=Scale.R.val_le.mpr (p.hl_slice_le_add U c.2.1 d.2.1)
    rw [Scale.R.val_add] at e
    exact le31 e
theorem scale_iff {a b x:(Hy ℝ)} {g:Scale}
    (h:0<x) (m:g.Mod x) (n:g.Mod x⁻¹) :
    (leq37 (g.v) (x⁻¹*a) (b)↔leq37 (g.v) (a) (x*b)) ∧
    (leq37 (g.v) (b) (x⁻¹*a)↔leq37 (g.v) (x*b) (a)):=by
  have h':=inv_pos.mpr h
  exact ⟨⟨sumBound32 h (by simp only [mul_sub,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul,le_refl]) m,
    sumBound32 h' (by simp only [mul_sub,← mul_assoc,inv_mul_cancel₀ h.ne',one_mul,le_refl]) n⟩,
    ⟨sumBound32 h (by simp only [mul_sub,← mul_assoc,mul_inv_cancel₀ h.ne',one_mul,le_refl]) m,
    sumBound32 h' (by simp only [mul_sub,← mul_assoc,inv_mul_cancel₀ h.ne',one_mul,le_refl]) n⟩⟩
theorem hlMass_ratio (p:P.On s.a s.b) (hs:s.Warm g G) (m:g.Mod U.dim.val) (c:s.Cell x y) :
    leq37 (g.v) (x*(P.hlMass s U x y).val) ((P.dimMass U x y).val) ∧
      leq37 (g.v) ((P.dimMass U x y).val) (y*(P.hlMass s U x y).val):=by
  have u:=cell37 s.a_pos hs.1.1 hs.1.2.1 c.1 (c.2.1.trans (c.2.2.trans s.b_le))
  have v:=cell37 s.a_pos hs.1.1 hs.1.2.1 (c.1.trans c.2.1) (c.2.2.trans s.b_le)
  rw [← (scale_iff v.1 v.2.1 v.2.2).1,← (scale_iff u.1 u.2.1 u.2.2).2]
  have j:=p.hl_slice_at hs c (Hom.image_le_range _ U) (slice_mod _ m _ _)
  exact ⟨j.2,move31 j.1 (sub_le_sub_left (Scale.R.val_le.mpr (p.hl'_le _)) _)⟩
end On
theorem Split.dual (u:P.Split g U) (p:P.On s.a s.b) (hs:s.Warm g G)
    (m:g.Mod U.dim.val) :
    CellMass.Dual s g (P.dimMass U) (P.hlMass s U) where
  mu:={
    legal:=
      legal_fun fun _ _ x=>plot_fun fun _ r1 _ y =>
        by
          have b:Legal X:=legal_all X
          have t:=(((legal_slice.app b).app p.legal).map (x.r7 r1)).app y
          exact (Obj.Sub.legal_dim.app (legal_all X)).map ((((Hom.legal_image.app b).app b).map t).app (legal_all U).plot)
    nonneg:=fun _=>Obj.Sub.dim_nonneg _
    mod:=fun _=>On.slice_mod _ m _ _
    add:=fun c d=>u.dim_slice_add p c.2.1 d.2.1
  }
  nu:={ p.hlMass_upper hs m with add:=fun c d=>u.hl_slice_add p hs c.2.1 d.2.1 }
  lo:=fun c=>(p.hlMass_ratio hs m c).1
  hi:=fun c=>(p.hlMass_ratio hs m c).2
private theorem same_k {f:(Hy ℝ)→(Hy ℝ)→(Hy ℝ)} (mf: ∀ x y,G.Mod (f x y))
    (gG:g≤G) (ν:CellMass G) (k:G.R) :
    CellMass.Same s g ν (fun x y=>k*G.res (f x y)) ↔
      ∀ {x y},s.Cell x y→aeq37 (g.v) ((ν x y).val) (k.val*f x y):=by
  unfold CellMass.Same
  apply forall₃_congr
  intro x y c
  exact res37 gG k (mf x y)
theorem Split.proportional (u:P.Split g U) (p:P.On s.a s.b) (hs:s.Warm g G)
    (m:g.Mod U.dim.val) (k:G.R) (k0:0≤k) (mk:g.Mod k.val) :
    (∀ {x y},s.Cell x y→aeq37 (g.v) (((P.slice x y).image U).dim.val) (k.val*s.muOn x y)) ↔
    (∀ {x y},s.Cell x y→aeq37 (g.v) ((P.hl s ((P.slice x y).image U)).val) (k.val*s.nuOn x y)):=by
  exact ((same_k (f:=s.muOn) (Slot.mm36 (Slot.later35 hs.1 hs.2.le)) hs.2.le (P.dimMass U) k).symm.trans
    ((u.dual p hs m).same (hs.dual.scale k0 mk) hs)).trans
    (same_k (f:=s.nuOn) (Slot.mn36 (Slot.later35 hs.1 hs.2.le)) hs.2.le (P.hlMass s U) k)
namespace Sized
variable {k:G.R}
theorem hl_slice_top (p:P.Sized s k) (hs:s.Warm g G) {x y:(Hy ℝ)} (c:s.Cell x y) :
    aeq37 (g.v) ((P.hl s (P.slice x y).range).val) (k.val*s.nuOn x y):=by
  apply (Split.top.proportional p.toOn hs (p.dim_mod hs.1 ⊤) k p.k0 (B35.unif p.klim _)).mp _ c
  intro x y c
  change aeq37 (g.v) ((P.slice x y).rank.val) (_)
  rw [p.rank c]
  exact (res37 hs.2.le k ((Slot.mm36 hs.1 x y).mono hs.2.le)).mp
    (B36.anti (B35.le le_rfl) (B35.le le_rfl))
theorem hl_top (p:P.Sized s k) (hs:s.Warm g G) :
    aeq37 (g.v) ((P.hl s ⊤).val) (k.val*s.nu):=by
  rw [← s.nuOn_full, ← p.slice_image_all ⊤]
  exact p.hl_slice_top hs s.full
end Sized
end RadialView
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.PrimeInterval
section
noncomputable section
namespace PNT
open NSA NSA.Transfer
open NSA.Pin35
open OAI_S2Pin.NumberTheory.RankCircuits.Growth
variable {N x y:(Hy ℝ)}
private def θ (x:(Hy ℝ)):(Hy ℝ):=Prog.read _ (fun _:(Sigma (fun _:Unit=>Real))=>Real) (fun s:(Sigma (fun _:Unit=>Real))=>W (Real.log s.2)) (Prog.push _ (fun _:Unit=>Real) (fixed (Real)) Prog.empty (x)) (fixed Real) (by
    obtain ⟨r0,y0,h0⟩ :=(rep_std ShelfModel.Stage.first (Real)).exists_rep (x)
    have u1:=Prog.models_push _ (fun _:Unit=>Real) (fixed (Real)) Prog.empty (x) _ y0 Prog.models_empty h0
    exact Prog.fits _ _ _ _ _ _ u1 (rep_std r0.stage (Real)))
private theorem Effective.theta (pnt:Effective) (hx:1≤x) :
    Growth.Grow (2) (θ x-x) (hsqrt x*(1+hlog x)^2):=by
  obtain ⟨C,_,h⟩ :=pnt
  have est: |θ x-x| ≤std C*hsqrt x*(1+hlog x)^2:=by
    revert hx
    refine (ask (ad start x) _).use ?_
    rintro ⟨_,x⟩ hx
    have:=h (Real.log x) (Real.log_nonneg hx)
    rw [Real.exp_half,Real.exp_log (by linarith)] at this
    exact this
  rw [mul_assoc] at est
  exact Grow.trans (Grow.of_abs_le (est.trans (le_abs_self _))) (Z37.units (grow_std C) (Grow.refl _))
private theorem lg (hx:1≤x):Growth.Grow (2) (hlog x^10) (x):=by
  have:hlog x^10≤x*std ((10:ℕ).factorial:ℝ):=by
    revert hx
    refine (ask (ad start x) _).use ?_
    rintro ⟨_,x⟩ hx
    apply (div_le_iff₀ (by positivity)).mp
    exact (Real.pow_div_factorial_le_exp _ (Real.log_nonneg hx) 10).trans
      (Real.exp_log (by linarith)).le
  have e:=(abs_of_nonneg (Even.pow_nonneg (by decide:Even 10) (hlog x))).le.trans this
  rw [mul_comm] at e
  exact Grow.trans (Grow.of_abs_le (e.trans (le_abs_self _))) (Z37.units (grow_std _) (Grow.refl _))
private theorem Effective.discrep (pnt:Effective) (hN:much37 (2) (1) (N))
    (hx:1≤x) (ux:Growth.Grow (2) (x) (N)) :
    much37 (2) (θ x-x) (N/hsqrt (hsqrt |N|)):=by
  have pos:=zero_le_one.trans hx
  refine Z37.small (r:=hsqrt x) (x:=hlog x) hN (Grow.trans (pnt.theta hx) ?_) (Grow.trans (lg hx) ux)
    (by rwa [Z37.ss pos])
  apply Grow.mul (Grow.refl _)
  apply Grow.of_abs_le
  rw [abs_pow,abs_pow,abs_of_nonneg (add_nonneg zero_le_one (abs_nonneg (hlog x)))]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ..).trans (by rw [abs_one])) _
abbrev PrimeSet:=HFinset hPrimes
private theorem repPrimeSet (j:ShelfModel.Stage) :
    Rep j (HFinset hPrimes) (fun _=>Finset Nat.Primes):=by
  have u:=Prog.models_push Unit (fun _=>Type) (fixed Type) Prog.empty hPrimes _ _
    Prog.models_empty (rep_std j Nat.Primes)
  exact Prog.rep_readType _ (fun a:Sigma (fun _:Unit=>Type)=>Finset a.2) _ _ u
def logTotal (s:PrimeSet):(Hy ℝ):=Prog.read _ (fun _:(Sigma (fun _:Unit=>Finset Nat.Primes))=>Real) (fun s:(Sigma (fun _:Unit=>Finset Nat.Primes))=> ∑ p ∈ s.2,logp p) (Prog.push _ (fun _:Unit=>Finset Nat.Primes) (HFinset hPrimes) Prog.empty (s)) (fixed Real) (by
    obtain ⟨r0,y0,h0⟩ :=(repPrimeSet ShelfModel.Stage.first).exists_rep (s)
    have u1:=Prog.models_push _ (fun _:Unit=>Finset Nat.Primes) (HFinset hPrimes) Prog.empty (s) _ y0 Prog.models_empty h0
    exact Prog.fits _ _ _ _ _ _ u1 (rep_std r0.stage (Real)))
private theorem total_nonneg (s:PrimeSet):0≤logTotal s:=by
  refine (ask (ad start s) _).use ?_
  rintro ⟨_,s⟩
  exact Finset.sum_nonneg fun _ _=>(logp_pos _).le
private theorem total_le (hx:1≤x) (hxy:x≤y) (s:PrimeSet)
    (h:Prog.readProp _ (fun s:(Sigma (fun _:(Sigma (fun _:(Sigma (fun _:Unit=>Finset Nat.Primes))=>Real))=>Real))=> ∀ p ∈ s.1.1.2,s.1.2<(p.val:ℝ)∧(p.val:ℝ)≤s.2) (Prog.push _ (fun _:(Sigma (fun _:(Sigma (fun _:Unit=>Finset Nat.Primes))=>Real))=>Real) (fixed (Real)) (Prog.push _ (fun _:(Sigma (fun _:Unit=>Finset Nat.Primes))=>Real) (fixed (Real)) (Prog.push _ (fun _:Unit=>Finset Nat.Primes) (HFinset hPrimes) Prog.empty (s)) (x)) (y))) :
    logTotal s≤θ y-θ x:=by
  revert hx hxy h
  refine (ask (ad (ad (ad start s) x) y) _).use ?_
  rintro ⟨⟨⟨_,s⟩,x⟩,y⟩ hx hxy h
  rw [← sum_primesOC (Real.log_le_log (by linarith) hxy)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _=>(logp_pos _).le
  intro p hp
  rw [mem_primesOC]
  obtain ⟨l,u⟩ :=h _ hp
  exact ⟨Real.log_lt_log (by linarith) l,Real.log_le_log (by linarith) u⟩
private theorem total_ge (hx:1≤x) (hxy:x≤y) (s bad:PrimeSet)
    (h:Prog.readProp _ (fun s:(Sigma (fun _:(Sigma (fun _:(Sigma (fun _:(Sigma (fun _:Unit=>Real))=>Real))=>Finset Nat.Primes))=>Finset Nat.Primes))=> ∀ p:Nat.Primes,s.1.1.1.2<(p.val:ℝ)→(p.val:ℝ)≤s.1.1.2→p ∉ s.1.2→p ∈ s.2) (Prog.push _ (fun _:(Sigma (fun _:(Sigma (fun _:(Sigma (fun _:Unit=>Real))=>Real))=>Finset Nat.Primes))=>Finset Nat.Primes) (HFinset hPrimes) (Prog.push _ (fun _:(Sigma (fun _:(Sigma (fun _:Unit=>Real))=>Real))=>Finset Nat.Primes) (HFinset hPrimes) (Prog.push _ (fun _:(Sigma (fun _:Unit=>Real))=>Real) (fixed (Real)) (Prog.push _ (fun _:Unit=>Real) (fixed (Real)) Prog.empty (x)) (y)) (bad)) (s))) :
    θ y-θ x≤logTotal s+(HFinset.card bad:(Hy ℝ))*hlog y:=by
  revert hx hxy h
  refine (ask (ad (ad (ad (ad start x) y) bad) s) _).use ?_
  rintro ⟨⟨⟨⟨_,x⟩,y⟩,bad⟩,s⟩ hx hxy h
  rw [← sum_primesOC (Real.log_le_log (by linarith) hxy)]
  set z:=primesOC _ _
  rw [← Finset.sum_sdiff (show z ∩ bad ⊆ z from Finset.inter_subset_left),
    show z \ (z ∩ bad)=z \ bad by ext; simp]
  apply add_le_add
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _=>(logp_pos _).le
    intro p hp
    obtain ⟨hp,b⟩ :=Finset.mem_sdiff.mp hp
    obtain ⟨l,u⟩ :=mem_primesOC.mp hp
    have pos:0<(p.val:ℝ):=by exact_mod_cast p.prop.pos
    exact h p ((Real.log_lt_log_iff (by linarith) pos).mp l) ((Real.log_le_log_iff pos (by linarith)).mp u) b
  · refine (Finset.sum_le_card_nsmul _ _ (Real.log y)
      fun p hp=>(mem_primesOC.mp (Finset.mem_inter.mp hp).1).2).trans ?_
    rw [nsmul_eq_mul]
    have:(z ∩ bad).card≤bad.card:=Finset.card_le_card Finset.inter_subset_right
    gcongr
    · exact Real.log_nonneg (hx.trans hxy)
theorem Effective.logTotal_le (pnt:Effective) (hN:0<N) (inf:much37 (2) (1) (N))
    (hx:1≤x) (hxy:x≤y) (uy:Growth.Grow (2) (y) (N))
    (s:PrimeSet) (h: ∀ p:HPrime,p ∈ s→x<p.num∧p.num≤y) :
    logTotal s≤y-x+N/hsqrt (hsqrt N):=by
  apply (total_le hx hxy s (by
    revert h
    refine (ask (ad (ad (ad start s) x) y) _).use ?_
    rintro ⟨⟨⟨_,s⟩,x⟩,y⟩ h
    exact h)).trans
  have ex:=pnt.discrep inf hx (Grow.trans (K36.rise (zero_le_one.trans hx) hxy) uy)
  have ey:=pnt.discrep inf (hx.trans hxy) uy
  rw [abs_of_pos hN] at ex ey
  linarith only [Z37.diff ey ex (div_nonneg hN.le (trop_hsqrt _).1)]
theorem Effective.logTotal_ge (pnt:Effective) (hN:0<N) (inf:much37 (2) (1) (N))
    (hx:1≤x) (uy:Growth.Grow (2) (y) (N))
    (s bad:PrimeSet) (small:Growth.Grow (2) ((HFinset.card bad:(Hy ℝ))) (hsqrt N))
    (h: ∀ p:HPrime,x<p.num→p.num≤y→p ∉ bad→p ∈ s) :
    y-x-N/hsqrt (hsqrt N)≤logTotal s:=by
  rcases le_total y x with e|e
  · exact le_trans (sub_nonpos.mpr ((sub_nonpos.mpr e).trans (div_nonneg hN.le (trop_hsqrt _).1))) (total_nonneg s)
  have lo:=total_ge hx e s bad (by
    revert h
    refine (ask (ad (ad (ad (ad start x) y) bad) s) _).use ?_
    rintro ⟨⟨⟨⟨_,x⟩,y⟩,bad⟩,s⟩ h
    exact h)
  have ex:=pnt.discrep inf hx (Grow.trans (K36.rise (zero_le_one.trans hx) e) uy)
  have ey:=pnt.discrep inf (hx.trans e) uy
  rw [abs_of_pos hN] at ex ey
  have sc:=Grow.pow small 2
  rw [Z37.ss hN.le] at sc
  have v:=Z37.small (r:=(HFinset.card bad:Hy ℝ)) (x:=hlog y) inf
    (Grow.mul (Grow.refl _) (Grow.of_abs_le (x:=hlog y) (by
      rw [abs_pow,abs_of_nonneg (add_nonneg zero_le_one (abs_nonneg (hlog y)))]
      nlinarith [abs_nonneg (hlog y)]))) (Grow.trans (lg (hx.trans e)) uy) sc
  rw [abs_of_pos hN] at v
  linarith only [lo,Z37.diff (Much.add ex v) ey (div_nonneg hN.le (trop_hsqrt _).1)]
end PNT
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.Stencil
section
noncomputable section
namespace Square
open NSA Growth
inductive HitSide
| lo
| hi
deriving DecidableEq
namespace HitSide
def pick {α:Type*} (n:HitSide) (l h:α):α:=
  @ite _ (Transfer.Use (n=lo)) (decEq n lo) l h
@[simp] theorem pick_lo {α:Type*} (l h:α):lo.pick l h=l:=rfl
@[simp] theorem pick_hi {α:Type*} (l h:α):hi.pick l h=h:=rfl
def flip:HitSide→HitSide
| lo=>hi
| hi=>lo
@[simp] theorem flip_lo:lo.flip=hi:=rfl
@[simp] theorem flip_hi:hi.flip=lo:=rfl
@[simp] theorem flip_flip (n:HitSide):n.flip.flip=n:=by cases n <;> rfl
end HitSide
end Square
section
namespace HPrime
open NSA NSA.Transfer
open NSA.Pin35
def primesIcc (x y:(Hy ℝ)):HFinset hPrimes:=
  Prog.read _ (fun _:(Sigma (fun _:(Sigma (fun _:Unit=>Real))=>Real))=>Finset Nat.Primes) (fun s:(Sigma (fun _:(Sigma (fun _:Unit=>Real))=>Real))=>((Finset.range (⌊s.1.2⌋₊+1)).filter (fun p:ℕ=>s.2≤(p:ℝ)∧p≤s.1.2)).subtype Nat.Prime) (Prog.push _ (fun _:(Sigma (fun _:Unit=>Real))=>Real) (fixed (Real)) (Prog.push _ (fun _:Unit=>Real) (fixed (Real)) Prog.empty (y)) (x)) (HFinset hPrimes) (by
    obtain ⟨r0,y0,h0⟩ :=(rep_std ShelfModel.Stage.first (Real)).exists_rep (y)
    have u1:=Prog.models_push _ (fun _:Unit=>Real) (fixed (Real)) Prog.empty (y) _ y0 Prog.models_empty h0
    obtain ⟨r1,y1,h1⟩ :=(rep_std r0.stage (Real)).exists_rep (x)
    have u2:=Prog.models_push _ (fun _:(Sigma (fun _:Unit=>Real))=>Real) (fixed (Real)) (Prog.push _ (fun _:Unit=>Real) (fixed (Real)) Prog.empty (y)) (x) _ y1 (u1.reidx r1) h1
    exact Prog.fits _ _ _ _ _ _ u2 (PNT.repPrimeSet r1.stage))
theorem mem_primesIcc {x y:(Hy ℝ)} {p:HPrime} :
    p ∈ primesIcc x y↔x≤p.num∧p.num≤y:=by
  refine (ask (ad (ad (ad start x) y) p) _).use ?_
  rintro ⟨⟨⟨_,x⟩,y⟩,p⟩
  change p ∈ ((Finset.range (⌊y⌋₊+1)).filter (fun q:ℕ=>x≤(q:ℝ)∧q≤y)).subtype Nat.Prime ↔
    x≤(p.val:ℝ)∧p.val≤y
  erw [Finset.mem_subtype,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h=>⟨Nat.lt_succ_of_le (Nat.le_floor h.2),h⟩⟩
theorem card_le {s:HFinset hPrimes} {x:(Hy ℝ)} (hx:0≤x)
    (h: ∀ p:HPrime,p ∈ s→p.num≤x):(HFinset.card s:(Hy ℝ))≤x:=by
  revert hx h
  refine (ask (ad (ad start x) s) _).use ?_
  rintro ⟨⟨_,x⟩,s⟩ hx h
  rw [← Nat.le_floor_iff hx]
  rw [← Nat.sub_zero ⌊x⌋₊, ← Nat.card_Ioc]
  exact Finset.card_le_card_of_injOn Subtype.val (fun p hp =>
    Finset.mem_Ioc.mpr ⟨p.prop.pos,Nat.le_floor (h p hp)⟩) Subtype.val_injective.injOn
end HPrime
end
namespace Square
open NSA Growth
open NSA.Pin35
theorem Slot.good37 {s:Slot} {g G:Scale} (h:s.Good g) (u:g≤G):s.Good G:=
  ⟨Slot.later35 h.1 u,h.2.1.mono u,h.2.2.mono u⟩
theorem Slot.miMu37 {s:Slot} {g:Scale} (h:s.Good g):g.Mod s.mu⁻¹:=by
  rw [Slot.mu,mul_inv]
  exact h.2.1.mul h.2.2
theorem Slot.miNu37 {s:Slot} {g:Scale} (h:s.Good g):g.Mod s.nu⁻¹:=by
  apply B35.down ((Slot.mb36 h.1).mul (Slot.miMu37 h)) (inv_pos.mpr s.nu_pos).le
  have e:=inv_anti₀ (div_pos s.mu_pos s.b_pos) s.nu_bounds.1
  rw [inv_div,div_eq_mul_inv] at e
  exact e
theorem Slot.rad37 (s:Slot):s.b*s.nu≤2*s.mu:=by
  exact (mul_le_mul s.b_le s.nu_bounds.2 s.nu_pos.le (mul_pos zero_lt_two s.a_pos).le).trans
    (le_of_eq (by field_simp [s.a_pos.ne']))
theorem Slot.de37 (s:Slot):s.b/s.a≤2:=(div_le_iff₀ s.a_pos).mpr s.b_le
def hitRatio (L H:Slot):(Hy ℝ):=H.a/L.a
def hitVolume (L H:Slot):(Hy ℝ):=L.nu*H.mu
def hitDim (s t:Slot) (p:HPrime):(Hy ℝ):=
  s.t*t.nu*p.log
def Slot.RadSub (s S:Slot):=
  S.a≤s.a∧s.b≤S.b∧s.t=S.t
namespace HitSide
variable (n:HitSide)(L H:Slot)
abbrev nar:=n.pick L H
abbrev wide:=n.flip.pick L H
def low (p:HPrime):Slot:=
  n.pick L (L.trim (H.a/p.num) (H.b/p.num))
def high (p:HPrime):Slot:=
  n.pick (H.trim (p.num*L.a) (p.num*L.b)) H
def tile (p:HPrime):Slot:=
  n.flip.pick (n.low L H p) (n.high L H p)
def dim (p:HPrime):(Hy ℝ):=
  hitDim (n.low L H p) (n.high L H p) p
def left:(Hy ℝ):=n.pick (hitRatio L H) (H.b/L.b)
def right:(Hy ℝ):=n.pick (H.b/L.b) (hitRatio L H)
def Eligible (p:HPrime):Prop:=n.left L H≤p.num∧p.num≤n.right L H
def eligible:HFinset hPrimes:=
  HPrime.primesIcc (n.left L H) (n.right L H)
variable (S:HFinset hPrimes)
def error:(Hy ℝ):=
  (n.nar L H).ell/(n.wide L H).ell +
  L.t/H.t+H.t/(hitRatio L H*L.t) +
  (hsqrt (hsqrt (hitRatio L H)))⁻¹/(n.nar L H).ell
structure Stencil:Prop where
  pnt:PNT.Effective
  small:much37 (2) (n.error L H) (1)
  hit: ∀ ⦃p:HPrime⦄,p ∈ S→n.Eligible L H p
  few:Growth.Grow (2) ((HFinset.card (n.eligible L H \ S):(Hy ℝ))) (hsqrt (hitRatio L H))
def Reads (g:Scale):=
  g.Mod L.t∧g.Mod L.t⁻¹ ∧
  g.Mod H.t∧g.Mod H.t⁻¹ ∧
  g.Mod (n.nar L H).ell⁻¹
def inside (l r:(Hy ℝ)):HFinset hPrimes:=
  HFinset.filter (opack fun p=>truthData (l≤(n.tile L H p).a∧(n.tile L H p).b≤r)) S
def across (q:(Hy ℝ)):HFinset hPrimes:=
  HFinset.filter (opack fun p=>truthData ((n.tile L H p).a≤q∧q≤(n.tile L H p).b)) S
private def cut37 (s:Stamp) (v:ℝ×ℝ):Stamp:=
  if h:s.a≤v.1∧v.1<v.2∧v.2≤s.b then
    ⟨⟨v.1,v.2,s.pos.trans_le h.1,h.2.1⟩,s.t,s.t_pos,
     h.2.2.trans (s.b_le.trans (mul_le_mul_of_nonneg_left h.1 zero_le_two))⟩
  else s
private theorem trim37 (s:Slot) (l r:Hy ℝ):
    s.trim l r=Lift.map₂ cut37 s (Lift.map₂ Prod.mk l r):=by
  apply Slot.ext
  · apply HB.ext <;> unfold Slot.trim <;> split <;> rename_i h <;>
      (try simp only [Slot.I_mk,HB.a_mk,HB.b_mk]) <;> revert h <;>
      refine (ask (ad (ad (ad start s) l) r) _).use ?_ <;>
      rintro ⟨⟨⟨_,s⟩,l⟩,r⟩ h <;> dsimp only [ask,im] at h ⊢ <;> simp [cut37,h]
  rw [Slot.trim_t]
  refine (ask (ad (ad (ad start s) l) r) _).use ?_
  rintro ⟨⟨⟨_,s⟩,l⟩,r⟩
  change s.t=(cut37 s (l,r)).t
  unfold cut37; split <;> rfl
theorem low37 (n:HitSide):Legal n.low:=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ t _ p=> ?_
  have x:=(a.r7 r).r7 t
  have y:=b.r7 t
  cases n
  · exact x
  simp only [low,pick_hi,trim37,Slot.a,Slot.b,Slot.I,HB.a,HB.b,HPrime.num,HPrime.nat,hnatCast]
  exact qPlot37 _
theorem high37 (n:HitSide):Legal n.high:=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ t _ p=> ?_
  have x:=(a.r7 r).r7 t
  have y:=b.r7 t
  cases n
  · simp only [high,pick_lo,trim37,Slot.a,Slot.b,Slot.I,HB.a,HB.b,HPrime.num,HPrime.nat,hnatCast]
    exact qPlot37 _
  exact y
theorem tile37 (n:HitSide):Legal n.tile:=by
  cases n
  · exact high37 lo
  exact low37 hi
private theorem eval37 {I:Probe} {A B:Obj.{0}} {f:I→NSA.Arr A B} {x:I→A}
    (h:Plot f) (k:Plot x):Plot (fun i=>f i (x i)):=
  (((legal_ieval.app (legal_all A)).app (legal_all B)).map h).app k
variable {n L H S} {p:HPrime}
theorem mem_eligible:p ∈ n.eligible L H↔n.Eligible L H p:=HPrime.mem_primesIcc
set_option maxHeartbeats 500000 in
private theorem inside37 (n:HitSide):
    ∃ f:NSA.Arr (fixed Stamp) (NSA.Arr (fixed Stamp) (NSA.Arr (fixed ℝ) (NSA.Arr (fixed ℝ) (NSA.Arr hPrimes (fixed Prop))))),∀ L H l r,
      opack (fun p=>truthData (l≤(n.tile L H p).a∧(n.tile L H p).b≤r))=f L H l r ∧
      ∀ p:HPrime,Truth (f L H l r p)↔l≤(n.tile L H p).a∧(n.tile L H p).b≤r:=by
  have ex:∃ f:NSA.Arr (fixed Stamp) (NSA.Arr (fixed Stamp) (NSA.Arr (fixed ℝ) (NSA.Arr (fixed ℝ) (NSA.Arr hPrimes (fixed Prop))))),∀ L H l r (p:HPrime),
      Truth (f L H l r p)↔l≤(n.tile L H p).a∧(n.tile L H p).b≤r:=by
    cases n <;> simp only [tile,flip_lo,flip_hi,pick_lo,pick_hi,low,high,trim37] <;>
      refine (ask start _).use ?_ <;> intro _
    · exact ⟨fun (L H:Stamp) (l r:ℝ) (p:Nat.Primes)=>let w:=cut37 H ((p.val:ℝ)*L.a,(p.val:ℝ)*L.b); l≤w.a∧w.b≤r,fun L H l r p=>Iff.rfl⟩
    · exact ⟨fun (L H:Stamp) (l r:ℝ) (p:Nat.Primes)=>let w:=cut37 L (H.a/(p.val:ℝ),H.b/(p.val:ℝ)); l≤w.a∧w.b≤r,fun L H l r p=>Iff.rfl⟩
  obtain ⟨f,e⟩:=ex
  refine ⟨f,fun L H l r=>⟨?_,e L H l r⟩⟩
  rw [show (fun p=>truthData (l≤(n.tile L H p).a∧(n.tile L H p).b≤r))=(fun p=>f L H l r p) from
    funext fun p=>truth_ext ((truth_std _).trans (e L H l r p).symm)]
  exact opack_arr _

set_option maxHeartbeats 500000 in
private theorem across37 (n:HitSide):
    ∃ f:NSA.Arr (fixed Stamp) (NSA.Arr (fixed Stamp) (NSA.Arr (fixed ℝ) (NSA.Arr hPrimes (fixed Prop)))),∀ L H q,
      opack (fun p=>truthData ((n.tile L H p).a≤q∧q≤(n.tile L H p).b))=f L H q ∧
      ∀ p:HPrime,Truth (f L H q p)↔(n.tile L H p).a≤q∧q≤(n.tile L H p).b:=by
  have ex:∃ f:NSA.Arr (fixed Stamp) (NSA.Arr (fixed Stamp) (NSA.Arr (fixed ℝ) (NSA.Arr hPrimes (fixed Prop)))),∀ L H q (p:HPrime),
      Truth (f L H q p)↔(n.tile L H p).a≤q∧q≤(n.tile L H p).b:=by
    cases n <;> simp only [tile,flip_lo,flip_hi,pick_lo,pick_hi,low,high,trim37] <;>
      refine (ask start _).use ?_ <;> intro _
    · exact ⟨fun (L H:Stamp) (q:ℝ) (p:Nat.Primes)=>let w:=cut37 H ((p.val:ℝ)*L.a,(p.val:ℝ)*L.b); w.a≤q∧q≤w.b,fun L H q p=>Iff.rfl⟩
    · exact ⟨fun (L H:Stamp) (q:ℝ) (p:Nat.Primes)=>let w:=cut37 L (H.a/(p.val:ℝ),H.b/(p.val:ℝ)); w.a≤q∧q≤w.b,fun L H q p=>Iff.rfl⟩
  obtain ⟨f,e⟩:=ex
  refine ⟨f,fun L H q=>⟨?_,e L H q⟩⟩
  rw [show (fun p=>truthData ((n.tile L H p).a≤q∧q≤(n.tile L H p).b))=(fun p=>f L H q p) from
    funext fun p=>truth_ext ((truth_std _).trans (e L H q p).symm)]
  exact opack_arr _
theorem mem_inside {l r} :
    p ∈ n.inside L H S l r↔p ∈ S∧l≤(n.tile L H p).a∧(n.tile L H p).b≤r:=by
  obtain ⟨f,e⟩:=inside37 n
  rw [inside,HFinset.mem_filter,(e L H l r).1]
  exact and_congr_right' ((e L H l r).2 p)



theorem mem_across {q} :
    p ∈ n.across L H S q↔p ∈ S∧(n.tile L H p).a≤q∧q≤(n.tile L H p).b:=by
  obtain ⟨f,e⟩:=across37 n
  rw [across,HFinset.mem_filter,(e L H q).1]
  exact and_congr_right' ((e L H q).2 p)



theorem legal_inside (n:HitSide):Legal (n.inside):=
  legal_fun fun _ _ L=>plot_fun fun _ r1 _ H=>plot_fun fun _ r2 _ S =>
  plot_fun fun _ r3 _ x=>plot_fun fun _ r4 _ y =>
    by
      have hL:=((((L.r7 r1).r7 r2).r7 r3).r7 r4)
      have hH:=(((H.r7 r2).r7 r3).r7 r4)
      have hS:=((S.r7 r3).r7 r4)
      have hx:=(x.r7 r4)
      have hy:=y
      obtain ⟨f,e⟩:=inside37 n
      have t:=eval37 (eval37 (eval37 ((legal_ieval_const f).map hL) hH) hx) hy
      simp only [inside,fun L H l r=>(e L H l r).1]
      unfold HFinset.filter
      exact qPlot37 _





theorem legal_across (n:HitSide):Legal (n.across):=
  legal_fun fun _ _ L=>plot_fun fun _ r1 _ H=>plot_fun fun _ r2 _ S =>
  plot_fun fun _ r3 _ x =>
    by
      have hL:=(((L.r7 r1).r7 r2).r7 r3)
      have hH:=((H.r7 r2).r7 r3)
      have hS:=(S.r7 r3)
      have hx:=x
      obtain ⟨f,e⟩:=across37 n
      have t:=(eval37 (eval37 ((legal_ieval_const f).map hL) hH) hx)
      simp only [across,fun L H q=>(e L H q).1]
      unfold HFinset.filter
      exact qPlot37 _




end HitSide
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.Tiles
section
noncomputable section
namespace Square
open NSA Growth
open NSA.Pin35
namespace Slot.RadSub
variable {s S:Slot} (h:s.RadSub S)
include h
theorem cell:S.Cell s.a s.b:=⟨h.1,s.lt.le,h.2.1⟩
theorem t:s.t=S.t:=h.2.2
theorem le:s≤S:=(le_def ..).mpr ⟨HB.subset.mpr ⟨h.1,h.2.1⟩,h.t.le⟩
theorem muOn:S.muOn s.a s.b=s.mu:=by
  rw [h.cell.muOn,← h.t,← muOn_full,s.full.muOn]
theorem nuOn:S.nuOn s.a s.b=s.nu:=by rw [h.cell.nuOn,← h.t,nu]
theorem mod {g:Scale} (hg:S.Mod g):s.Mod g:=by
  have u:=cell37 S.a_pos hg.1 hg.2.1 h.1 (s.lt.le.trans (h.2.1.trans S.b_le))
  exact ⟨u.2.1,u.2.2,h.2.2.symm ▸ hg.2.2⟩
omit h
theorem refl (s:Slot):s.RadSub s:=⟨le_rfl,le_rfl,rfl⟩
theorem trim (s:Slot) (l r:(Hy ℝ)):(s.trim l r).RadSub s:=
  have h:=HB.subset.mp ((le_def ..).mp (trim_le s l r)).1
  ⟨h.1,h.2,s.trim_t l r⟩
end Slot.RadSub
theorem Slot.rel_width (s:Slot) :
    s.a*s.ell≤s.b-s.a∧s.b-s.a≤s.b*s.ell:=by
  have h:=s.full.width
  rw [s.muOn_full,mu] at h
  have ht:=s.t_pos
  constructor <;> apply le_of_mul_le_mul_left _ ht <;> linarith only [h.1,h.2]
theorem Slot.ell_ratio (s:Slot):s.ell=hlog (s.b/s.a):=by
  apply mul_left_cancel₀ s.t_pos.ne'
  exact s.muOn_full.symm.trans s.full.muOn
def HitAlign (s t:Slot) (P:(Hy ℝ)):=
  0<P∧t.a=P*s.a∧t.b=P*s.b
namespace HitAlign
variable {s t:Slot} {P:(Hy ℝ)} (h:HitAlign s t P)
include h
theorem pos:0<P:=h.1
theorem left:t.a=P*s.a:=h.2.1
theorem right:t.b=P*s.b:=h.2.2
theorem ratio:s.b/s.a=t.b/t.a:=by
  rw [h.left,h.right,mul_div_mul_left _ _ h.pos.ne']
theorem ell:s.ell=t.ell:=by rw [s.ell_ratio,t.ell_ratio,h.ratio]
theorem dim_low (p:HPrime) :
    hitDim s t p=s.nu*t.t*(p.log/P):=by
  rw [hitDim,Slot.nu,Slot.nu,h.left,h.right]
  rw [mul_inv,mul_inv]; ring
theorem dim_wt (p:HPrime) :
    hitDim s t p=hitVolume s t/t.ell*(p.log/P):=by
  rw [h.dim_low,hitVolume,Slot.mu]
  field_simp [t.ell_pos.ne'] <;> ring
end HitAlign
namespace HitSide
variable (n:HitSide)(L H:Slot)(p:HPrime)
@[simp] theorem lo_low:lo.low L H p=L:=rfl
@[simp] theorem hi_high:hi.high L H p=H:=rfl
@[simp] theorem lo_tile:lo.tile L H p=lo.high L H p:=rfl
@[simp] theorem hi_tile:hi.tile L H p=hi.low L H p:=rfl
@[simp] theorem lo_nar:lo.nar L H=L:=rfl
@[simp] theorem hi_nar:hi.nar L H=H:=rfl
@[simp] theorem lo_wide:lo.wide L H=H:=rfl
@[simp] theorem hi_wide:hi.wide L H=L:=rfl
theorem low_sub:(n.low L H p).RadSub L:=by
  cases n
  · exact .refl L
  · exact Slot.RadSub.trim ..
theorem high_sub:(n.high L H p).RadSub H:=by
  cases n
  · exact Slot.RadSub.trim ..
  · exact .refl H
theorem tile_sub:(n.tile L H p).RadSub (n.wide L H):=by
  cases n
  · exact lo.high_sub ..
  · exact hi.low_sub ..
theorem inside_full (S:HFinset hPrimes) :
    n.inside L H S (n.wide L H).a (n.wide L H).b=S:=by
  apply HFinset.ext
  intro p
  have h:=n.tile_sub L H p
  rw [mem_inside]
  exact and_iff_left ⟨h.1,h.2.1⟩
def send (x:(Hy ℝ)):(Hy ℝ):=n.pick (p.num*x) (x/p.num)
theorem eligible_iff :
    n.Eligible L H p↔(n.wide L H).a≤n.send p (n.nar L H).a ∧
      n.send p (n.nar L H).b≤(n.wide L H).b:=by
  cases n
  · change (_/_≤_∧_≤_/_)↔H.a≤_*_∧_*_≤H.b
    rw [div_le_iff₀ L.a_pos,le_div_iff₀ L.b_pos]
    rfl
  · change (_/_≤_∧_≤_/_)↔L.a≤_/_∧_/_≤L.b
    rw [div_le_iff₀ L.b_pos,le_div_iff₀ L.a_pos,le_div_iff₀ p.num_pos,
      div_le_iff₀ p.num_pos,mul_comm _ L.a,mul_comm _ L.b,and_comm]
    rfl
namespace Eligible
variable {n L H p} (e:n.Eligible L H p)
include e
theorem tile :
    (n.tile L H p).a=n.send p (n.nar L H).a ∧
    (n.tile L H p).b=n.send p (n.nar L H).b:=by
  obtain ⟨a,b⟩ :=(n.eligible_iff ..).mp e
  have c:n.send p (n.nar L H).a<n.send p (n.nar L H).b:=by
    cases n
    · exact mul_lt_mul_of_pos_left L.lt p.num_pos
    · exact div_lt_div_of_pos_right H.lt p.num_pos
  have:=Slot.Cell.trim ⟨a,c.le,b⟩ c
  cases n <;> exact this
theorem align:HitAlign (n.low L H p) (n.high L H p) p.num:=by
  refine ⟨p.num_pos, ?_⟩
  cases n
  · exact e.tile
  · have h:=e.tile
    rw [hi_tile,hi_nar] at h
    rw [hi_high,h.1,h.2]
    simp only [send,pick_hi]
    constructor <;> field_simp [p.num_pos.ne']
theorem low_ell:(n.low L H p).ell=(n.nar L H).ell:=by
  cases n with
  | lo=>rfl
  | hi=>exact e.align.ell
theorem high_ell:(n.high L H p).ell=(n.nar L H).ell:=
  e.align.ell.symm.trans e.low_ell
theorem tile_ell:(n.tile L H p).ell=(n.nar L H).ell:=by
  cases n with
  | lo=>exact e.high_ell
  | hi=>exact e.low_ell
theorem num:hitRatio L H/2≤p.num∧p.num≤2*hitRatio L H:=by
  have p:=div_pos H.a_pos L.a_pos
  have l:H.a/L.a/2≤H.b/L.b:=by
    rw [div_le_div_iff₀ zero_lt_two (L.a_pos.trans L.lt),
      div_mul_eq_mul_div,div_le_iff₀ L.a_pos]
    linarith only [mul_le_mul_of_nonneg_left L.b_le H.a_pos.le,
      mul_le_mul_of_nonneg_right H.lt.le L.a_pos.le]
  have u:H.b/L.b≤2*(H.a/L.a):=by
    rw [← mul_div_assoc,div_le_div_iff₀ (L.a_pos.trans L.lt) L.a_pos]
    linarith only [mul_le_mul_of_nonneg_right H.b_le L.a_pos.le,
      mul_le_mul_of_nonneg_left L.lt.le H.a_pos.le]
  unfold hitRatio
  cases n <;> simp only [Eligible,left,right,pick_lo,pick_hi,hitRatio] at e
  · exact ⟨(half_le_self p.le).trans e.1,e.2.trans u⟩
  · exact ⟨l.trans e.1,e.2.trans (by linarith only [p])⟩
end Eligible
theorem card_le (S:HFinset hPrimes) (h: ∀ ⦃p:HPrime⦄,p ∈ S→n.Eligible L H p) :
    (HFinset.card S:(Hy ℝ))≤2*hitRatio L H:=
  HPrime.card_le (mul_nonneg zero_le_two (div_pos H.a_pos L.a_pos).le) fun _ hp=>(h hp).num.2
theorem dim_pos:0<n.dim L H p:=
  mul_pos (mul_pos (Slot.t_pos _) (Slot.nu_pos _)) p.log_pos
theorem error37 :
    0<n.error L H∧(n.nar L H).ell/(n.wide L H).ell≤n.error L H ∧
    (hsqrt (hsqrt (hitRatio L H)))⁻¹≤n.error L H:=by
  have a:=div_pos (n.nar L H).ell_pos (n.wide L H).ell_pos
  have b:=div_pos L.t_pos H.t_pos
  have c:0<H.t/(hitRatio L H*L.t):=div_pos H.t_pos (mul_pos (div_pos H.a_pos L.a_pos) L.t_pos)
  have d:=inv_nonneg.mpr (trop_hsqrt (hsqrt (hitRatio L H))).1
  have e:=(le_div_iff₀ (n.nar L H).ell_pos).mpr
    (mul_le_of_le_one_right d (n.nar L H).ell_lt.le)
  unfold error
  exact ⟨by linarith,by linarith,by linarith⟩
theorem error_pos:0<n.error L H:=(n.error37 L H).1
open NSA.Pin35
namespace Stencil
variable {n L H} {S:HFinset hPrimes}
theorem of_eligible (pnt:PNT.Effective) (small:much37 (2) (n.error L H) (1)) :
    n.Stencil L H (n.eligible L H) where
  pnt:=pnt
  small:=small
  hit:=fun _ h=>mem_eligible.mp h
  few:=by
    have:(HFinset.card (n.eligible L H \ n.eligible L H):(Hy ℝ))=0:=by
      generalize n.eligible L H=A
      refine (ask (ad start A) _).use ?_
      rintro ⟨_,A⟩
      simp
    rw [this]; exact Grow.zero _
theorem of_omit (pnt:PNT.Effective) (small:much37 (2) (n.error L H) (1))
    (A:HFinset hPrimes)
    (hA:Growth.Grow (2) ((HFinset.card A:(Hy ℝ))) (hsqrt (hitRatio L H))) :
    n.Stencil L H (n.eligible L H \ A) where
  pnt:=pnt
  small:=small
  hit:=fun _ h=>mem_eligible.mp (HFinset.mem_sdiff.mp h).1
  few:=by
    have:((HFinset.card (n.eligible L H \ (n.eligible L H \ A))):(Hy ℝ))≤HFinset.card A:=by
      generalize n.eligible L H=B
      refine (ask (ad (ad start B) A) _).use ?_
      rintro ⟨⟨_,B⟩,A⟩; gcongr
      intro p hp
      simp only [Finset.mem_sdiff] at hp; tauto
    exact Grow.trans (K36.rise (trop_hnatCast _) this) hA
variable (st:n.Stencil L H S)
include st
theorem card_le:(HFinset.card S:(Hy ℝ))≤2*hitRatio L H:=
  n.card_le L H S st.hit
theorem light {g:Scale} (h:g.Mod (hitRatio L H)):g.Light S:=
  ⟨B35.down ((B35.twoMod _).mul h) (trop_hnatCast _) st.card_le⟩
theorem inf:much37 (2) (1) (hitRatio L H):=by
  intro e
  let q:=hsqrt (hsqrt (hitRatio L H))
  have v:q^4=hitRatio L H:=by
    rw [show q^4=(q^2)^2 by ring,show q^2=_ from Z37.ss (trop_hsqrt _).1,Z37.ss (show 0≤hitRatio L H from (div_pos H.a_pos L.a_pos).le)]
  have u:=(trop_hsqrt (hsqrt (hitRatio L H))).1
  have r:0<hitRatio L H:=div_pos H.a_pos L.a_pos
  have m:Growth.Grow 2 q 1:=by
    rcases le_total q 1 with d|d
    · exact K36.rise u d
    exact Grow.trans (K36.rise u ((le_self_pow₀ d (by decide:(4:ℕ) ≠ 0)).trans v.le)) e
  have b:q ≠ 0:=fun h=>r.ne' (by rw [← v,h];norm_num)
  have t:=(n.error37 L H).2.2
  apply st.small
  have j:=Grow.mul (Grow.refl (g:=(2:Hy ℝ)) q⁻¹) m
  rw [inv_mul_cancel₀ b,mul_one] at j
  exact Grow.trans j (K36.rise (inv_pos.mpr (lt_of_le_of_ne u (Ne.symm b))).le t)
theorem wide_mod {g:Scale} (rd:n.Reads L H g):g.Mod (n.wide L H).ell⁻¹:=by
  have b:=st.small.abs_lt
  rw [abs_one,abs_of_pos (n.error_pos L H)] at b
  have e:=(div_lt_one (n.wide L H).ell_pos).mp ((n.error37 L H).2.1.trans_lt b)
  exact B35.down rd.2.2.2.2 (inv_pos.mpr (Slot.ell_pos _)).le (inv_anti₀ (Slot.ell_pos _) e.le)
theorem good {g:Scale} (rd:n.Reads L H g) (hl:L.Mod g) (hh:H.Mod g) :
    L.Good g∧H.Good g:=by
  have hw:=st.wide_mod rd
  unfold Reads at rd
  cases n <;> simp only [lo_wide,hi_wide,lo_nar,hi_nar] at hw rd
  · exact ⟨⟨hl,rd.2.1,rd.2.2.2.2⟩,hh,rd.2.2.2.1,hw⟩
  exact ⟨⟨hl,rd.2.1,hw⟩,hh,rd.2.2.2.1,rd.2.2.2.2⟩
end Stencil
end HitSide
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.LensCross
section
noncomputable section
namespace Square
open NSA Growth
def HitReads (s t:Slot) (g:Scale):=
  g.Mod s.t∧g.Mod s.t⁻¹ ∧
  g.Mod t.t∧g.Mod t.t⁻¹ ∧
  g.Mod s.ell⁻¹
namespace HitSide
variable {n:HitSide} {L H:Slot} {p:HPrime}
theorem Reads.hit {g:Scale} (rd:n.Reads L H g) (e:n.Eligible L H p) :
    HitReads (n.low L H p) (n.high L H p) g:=by
  rwa [HitReads,e.low_ell,(n.low_sub ..).t,(n.high_sub ..).t]
theorem reads_of_good (n:HitSide) {g:Scale} (l:L.Good g) (h:H.Good g) :
    n.Reads L H g:=by
  refine ⟨l.1.2.2,l.2.1,h.1.2.2,h.2.1,?_⟩
  cases n
  · exact l.2.2
  exact h.2.2
theorem Eligible.pairing (e:n.Eligible L H p) {z:Station}
    (l:z.Live L) (h:z.Live H) (hp:z.Has p) :
    z.Pairing (n.low L H p) (n.high L H p) p 1:=by
  refine ⟨l.mono (n.low_sub ..).le,h.mono (n.high_sub ..).le,hp,?_,?_⟩
  · exact zero_lt_one
  · rw [powOne37]
    exact e.align.2
end HitSide
namespace Params.Pairing
variable {z:Station} {s t:Slot} {p:HPrime} {k:(Hy ℕ)} (h:z.Pairing s t p k)
include h
theorem align:HitAlign s t (p.num^k):=
  ⟨pos_of_mul_pos_left (h.left ▸ t.a_pos) s.a_pos.le,h.left,h.right⟩
theorem good {g:Scale} (hg:g≤z.d) (rd:HitReads s t g) :
    s.Good z.d∧t.Good z.d:=by
  refine ⟨⟨h.low.mod,rd.2.1.mono hg,rd.2.2.2.2.mono hg⟩,h.high.mod,rd.2.2.2.1.mono hg,?_⟩
  rw [← h.align.ell]; exact rd.2.2.2.2.mono hg
theorem dim_mod:z.d.Mod (hitDim s t p):=by
  exact (h.low.mod.2.2.mul (Slot.nu35 h.high.mod)).mul ((z.log_mod p h.has).mono z.gaps_d.1.le)
theorem dim_inv_mod {g:Scale} (hg:g≤z.d) (rd:HitReads s t g) :
    z.d.Mod (hitDim s t p)⁻¹:=by
  have u:=h.good hg rd
  have b:z.d.Mod p.log⁻¹:=B35.down (B35.twoMod _) (inv_pos.mpr p.log_pos).le
    ((inv_le_comm₀ p.log_pos zero_lt_two).mpr (by simpa only [one_div] using p.log_bounds.1))
  rw [hitDim,mul_inv,mul_inv]
  exact (u.1.2.1.mul (Slot.miNu37 u.2)).mul b
end Params.Pairing
namespace Station
open Params Chassis Sheets Plates Trial Factory
structure LensCross (z:Station) (n:HitSide) (L H:Slot) (S:HFinset hPrimes) :
    Prop extends n.Stencil L H S where
  low:z.Live L
  high:z.Live H
  has: ∀ ⦃p:HPrime⦄,p ∈ S→z.Has p
  reads:n.Reads L H z.d
namespace LensCross
variable {z:Station} {n:HitSide} {L H:Slot} {S:HFinset hPrimes} {p:HPrime}
theorem of_good (st:n.Stencil L H S) (l:L.Good z.u) (h:H.Good z.u)
    (sub:S ⊆ z.primes):z.LensCross n L H S:=
  ⟨st,z.live l.1,z.live h.1,sub,n.reads_of_good (Slot.good37 l z.gaps_d.1.le) (Slot.good37 h z.gaps_d.1.le)⟩
variable (lc:z.LensCross n L H S)
include lc
theorem goodSlots:L.Good z.d∧H.Good z.d:=
  lc.toStencil.good lc.reads lc.low.mod lc.high.mod
theorem pairing (hp:p ∈ S):z.Pairing (n.low L H p) (n.high L H p) p 1:=
  (lc.hit hp).pairing lc.low lc.high (lc.has hp)
theorem light_u:z.u.Light S:=
  Scale.light_of_subset lc.has
theorem light_G:z.G.Light S:=
  Scale.light_of_subset lc.has
theorem dim_mod (hp:p ∈ S) :
    z.d.Mod (n.dim L H p)∧z.d.Mod (n.dim L H p)⁻¹:=
  ⟨(lc.pairing hp).dim_mod,(lc.pairing hp).dim_inv_mod le_rfl (lc.reads.hit (lc.hit hp))⟩
end LensCross
end Station
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.HitCost
section
noncomputable section
namespace Square
open NSA Growth
def hitDepth (s t:Slot) (p:HPrime):(Hy ℝ):=
  (t.t+s.t)*p.log/t.a
def hitDepth' (s t:Slot) (p:HPrime):(Hy ℝ):=
  (t.t-s.t)*p.log/t.b
def hitCost (s t:Slot) (p:HPrime) (k:(Hy ℕ)):(Hy ℝ):=
  (s.t+t.t/(p.num^k))*p.log
def hitCost' (s t:Slot) (p:HPrime) (k:(Hy ℕ)):(Hy ℝ):=
  (s.t-t.t/(p.num^k))*p.log
theorem one_le_num_pow (p:HPrime) (k:(Hy ℕ)):1≤p.num^k:=by
  have h:1≤p.num:=by linarith [p.num_two_le]
  exact powLe37 _ _ h
theorem hitDepth_pos (s t:Slot) (p:HPrime):0<hitDepth s t p:=div_pos (mul_pos (add_pos t.t_pos s.t_pos) p.log_pos) t.a_pos
theorem hitCost_pos (s t:Slot) (p:HPrime) (k:(Hy ℕ)):0<hitCost s t p k:=by
  exact mul_pos (add_pos s.t_pos (div_pos t.t_pos (zero_lt_one.trans_le (one_le_num_pow p k)))) p.log_pos
namespace Params.Pairing
variable {z:Station} {s t:Slot} {p:HPrime} {k:(Hy ℕ)} (h:z.Pairing s t p k)
include h
variable {g:Scale}
theorem depth_dim :
    hitDepth s t p*s.mu≤(1+s.t/t.t)*(t.b/t.a)*hitDim s t p:=by
  have b:(1+s.t/t.t)*(t.b/t.a)*(s.t*(t.mu/t.b)*p.log)=hitDepth s t p*s.mu:=by
    rw [hitDepth,Slot.mu,Slot.mu,h.align.ell]
    field_simp [t.t_pos.ne',t.b_pos.ne']
  rw [← b,hitDim]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.nu_bounds.1 s.t_pos.le) p.log_pos.le)
    (mul_pos (add_pos zero_lt_one (div_pos s.t_pos t.t_pos)) (div_pos t.b_pos t.a_pos)).le
theorem depth_ratio (rd:HitReads s t g) :
    g.Mod (hitDepth s t p/hitDim s t p):=by
  have d:0<hitDim s t p:=mul_pos (mul_pos s.t_pos t.nu_pos) p.log_pos
  have m:g.Mod s.mu⁻¹:=by rw [Slot.mu,mul_inv];exact rd.2.1.mul rd.2.2.2.2
  have r:=add_pos zero_lt_one (div_pos s.t_pos t.t_pos)
  have k:g.Mod (1+s.t/t.t):=by rw [div_eq_mul_inv]; exact g.mod_one.add (rd.1.mul rd.2.2.2.1)
  apply B35.down ((k.mul (B35.twoMod g)).mul m) (div_pos (hitDepth_pos ..) d).le
  rw [← div_eq_mul_inv,div_le_div_iff₀ d s.mu_pos]
  exact h.depth_dim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t.de37 r.le) d.le)
theorem facets :
    z.Live s∧z.Live t∧z.Has p ∧
    t.a=(p.num^k)*s.a∧t.b=(p.num^k)*s.b ∧
    s.ell=t.ell∧1≤p.num^k:=
  ⟨h.low,h.high,h.has,h.left,h.right,h.align.ell,one_le_num_pow ..⟩
theorem depth_mod:z.d.Mod (hitDepth s t p):=by
  rw [hitDepth,div_eq_mul_inv]
  exact ((h.high.mod.2.2.add h.low.mod.2.2).mul ((z.log_mod p h.has).mono z.gaps_d.1.le)).mul h.high.mod.2.1
theorem cost_mod:z.d.Mod (hitCost s t p k):=by
  exact (h.low.mod.2.2.add (VF.N36.inv (one_le_num_pow p k) h.high.mod.2.2)).mul
    ((z.log_mod p h.has).mono z.gaps_d.1.le)
theorem res_depth_ratio (gd:g≤z.d) (rd:HitReads s t g) :
    g.Mod ((z.G.res (hitDepth s t p)).val/hitDim s t p):=by
  have e:=(Scale.Tiny.mono (Scale.res_approx (h.depth_mod.mono z.dg35)) z.dg35).mul_mod (h.dim_inv_mod gd rd)
  have t:=(h.depth_ratio rd).sub (e.mono gd).mod
  rw [sub_mul,← div_eq_mul_inv,← div_eq_mul_inv,sub_sub_cancel] at t
  exact t
theorem high_depth {H:Slot} (r:t.RadSub H) {θ:(Hy ℝ)} (m:θ≤H.t*p.log) :
    (hitCost s t p k+θ)/H.a≤4*hitDepth s t p:=by
  have b:t.t/(p.num^k)≤t.t:=
    div_le_self t.t_pos.le h.facets.2.2.2.2.2.2
  have a:t.a≤2*H.a:=
    t.lt.le.trans (r.cell.2.2.trans H.b_le)
  rw [← r.t] at m
  have non:0≤(t.t+s.t)*p.log:=mul_nonneg (add_nonneg t.t_pos.le s.t_pos.le) p.log_pos.le
  have upper:hitCost s t p k+θ≤2*((t.t+s.t)*p.log):=by
    unfold hitCost
    linarith only [m,mul_le_mul_of_nonneg_right b p.log_pos.le,mul_pos s.t_pos p.log_pos]
  unfold hitDepth
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right upper H.a_pos.le).trans ?_
  rw [div_le_div_iff₀ H.a_pos t.a_pos]
  linarith only [mul_le_mul_of_nonneg_right a non]
end Params.Pairing
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.LensProjection
section
noncomputable section
namespace Square
open NSA HX Growth
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
variable {Y Z:z.H.Obj}
structure LowProjection (s t:Slot) (p:HPrime) (k:(Hy ℕ))
    (E:RadialView Y) (q:HX.Hom Y Z):Prop where
  pairing:z.Pairing s t p k
  slice:q.comp (E.slice s.a s.b)=q
  upper:Y.rollIm (z.G.res (hitDepth s t p))≤q.ker
  lower:(E.slice s.a s.b).image q.ker≤Y.rollIm (z.G.res (hitDepth' s t p))
structure HighProjection (s t:Slot) (p:HPrime) (k:(Hy ℕ))
    (E:RadialView Y) (f:(Hy ℕ)→HX.Hom Y Y) (q:HX.Hom Y Z):Prop where
  pairing:z.Pairing s t p k
  slice:q.comp (E.slice t.a t.b)=q
  upper {i:(Hy ℕ)}:leq37 (z.sharp.v) (hitCost s t p k) (z.fare p i) →
    (f i).range≤q.ker
  lower {i:(Hy ℕ)}:leq37 (z.sharp.v) (z.fare p i) (hitCost' s t p k) →
    (E.slice t.a t.b).image q.ker≤(f i).range
section
variable {z} {s t:Slot} {p:HPrime} {k:(Hy ℕ)}
variable {E:RadialView Y} {f:(Hy ℕ)→HX.Hom Y Y} {q:HX.Hom Y Z}
variable {Y' Z':z.H.Obj} {E':RadialView Y'} {f':(Hy ℕ)→HX.Hom Y' Y'} {q':HX.Hom Y' Z'}
theorem LowProjection.prod (a:z.LowProjection s t p k E q)
    (b:z.LowProjection s t p k E' q') :
    z.LowProjection s t p k (E.prod E') (q.prod q') where
  pairing:=a.pairing
  slice:=by rw [Product.slice_prod,Product.comp_prod,a.slice,b.slice]
  upper:=by rw [Product.ker_prod,Obj.rollIm_prod]; exact Product.mono a.upper b.upper
  lower:=by
    rw [Product.ker_prod,Product.slice_prod,Product.image_prod,Obj.rollIm_prod]
    exact Product.mono a.lower b.lower
theorem HighProjection.prod (a:z.HighProjection s t p k E f q)
    (b:z.HighProjection s t p k E' f' q') :
    z.HighProjection s t p k (E.prod E') (fun i=>(f i).prod (f' i)) (q.prod q') where
  pairing:=a.pairing
  slice:=by rw [Product.slice_prod,Product.comp_prod,a.slice,b.slice]
  upper ge:=by
    rw [Product.ker_prod,Product.range_prod]
    exact Product.mono (a.upper ge) (b.upper ge)
  lower le:=by
    rw [Product.ker_prod,Product.slice_prod,Product.image_prod,Product.range_prod]
    exact Product.mono (a.lower le) (b.lower le)
end
variable {s t L H:Slot} {p:HPrime} {k:(Hy ℕ)}
theorem lowProjection (h:z.Pairing s t p k) (live:z.Live L) (r:s.RadSub L) :
    z.LowProjection s t p k (z.radY L p .canon) (z.loOn s t L p) where
  pairing:=h
  slice:=z.loOn_slice h live r.le
  upper:=z.le_loOn_ker h L
  lower:=z.slice_loOn_ker_le h live r.le r.t
theorem highProjection (h:z.Pairing s t p k) (live:z.Live H) (r:t.RadSub H) :
    z.HighProjection s t p k (z.radY H p .canon) (z.powY H p .canon) (z.hiOn s t H p) where
  pairing:=h
  slice:=z.hiOn_slice h live r.le
  upper ge:=z.le_hiOn_ker h live r.le ge
  lower le:=z.slice_hiOn_ker_le h live r.le r.t le
namespace Pairing
variable {z}
end Pairing
end Station
section
open Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
variable {Y Z:z.H.Obj}
variable {s t L H:Slot} {p:HPrime} {k:(Hy ℕ)}
variable {z}
theorem Params.Pairing.loOn_self (h:z.Pairing s t p k):z.loOn s t s p=z.lo s t p:=by
  rw [loOn,z.resY_self h.low h.has z.valid_canon,Hom.comp_id]
theorem Params.Pairing.hiOn_self (h:z.Pairing s t p k):z.hiOn s t t p=z.hi s t p:=by
  rw [hiOn,z.resY_self h.high h.has z.valid_canon,Hom.comp_id]
theorem Params.Pairing.lowProjection (h:z.Pairing s t p k) :
    z.LowProjection s t p k (z.radY s p .canon) (z.lo s t p):=by
  rw [← h.loOn_self]
  exact z.lowProjection h h.low (.refl _)
theorem Params.Pairing.highProjection (h:z.Pairing s t p k) :
    z.HighProjection s t p k (z.radY t p .canon) (z.powY t p .canon) (z.hi s t p):=by
  rw [← h.hiOn_self]
  exact z.highProjection h h.high (.refl _)
end
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
variable {Y Z:z.H.Obj}
variable {s t L H:Slot} {p:HPrime} {k:(Hy ℕ)}
namespace Pairing
variable {z}
end Pairing
end Station
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.LensAt
section
noncomputable section
namespace Square
open NSA HX Growth
namespace HitSide
abbrev depth (n:HitSide) (L H:Slot) (p:HPrime):(Hy ℝ):=
  hitDepth (n.low L H p) (n.high L H p) p
theorem legal_depth (n:HitSide):Legal n.depth:=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ y=>plot_fun fun _ r2 _ p =>
    by
      have a:=((n.low37.map ((x.r7 r1).r7 r2)).app (y.r7 r2)).app p
      have b:=((n.high37.map ((x.r7 r1).r7 r2)).app (y.r7 r2)).app p
      unfold depth hitDepth Slot.t Slot.a Slot.I HB.a HPrime.log HPrime.num HPrime.nat
      dsimp only [hnatCast]
      exact qPlot37 _
end HitSide
namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z:Station)
abbrev lensObj (n:HitSide) (L H:Slot) (p:HPrime):=
  z.Lens (n.low L H p) (n.high L H p) p
abbrev lensLow (n:HitSide) (L H:Slot) (p:HPrime) :
    HX.Hom (z.Y L p .canon) (z.lensObj n L H p):=
  z.loOn (n.low L H p) (n.high L H p) L p
abbrev lensHigh (n:HitSide) (L H:Slot) (p:HPrime) :
    HX.Hom (z.Y H p .canon) (z.lensObj n L H p):=
  z.hiOn (n.low L H p) (n.high L H p) H p
theorem legal_lensObj (n:HitSide):Legal (z.lensObj n):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ y=>plot_fun fun _ r2 _ p =>
    by
      have a:=((n.low37.map ((x.r7 r1).r7 r2)).app (y.r7 r2)).app p
      have b:=((n.high37.map ((x.r7 r1).r7 r2)).app (y.r7 r2)).app p
      exact (((z.legal_Lens.map a).app b)).app p
theorem legal_lensLow (n:HitSide):Legal (z.lensLow n):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ y=>plot_fun fun _ r2 _ p =>
    by
      have a:=((n.low37.map ((x.r7 r1).r7 r2)).app (y.r7 r2)).app p
      have b:=((n.high37.map ((x.r7 r1).r7 r2)).app (y.r7 r2)).app p
      exact (((z.legal_loOn.map a).app b).app ((x.r7 r1).r7 r2)).app p
theorem legal_lensHigh (n:HitSide):Legal (z.lensHigh n):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ y=>plot_fun fun _ r2 _ p =>
    by
      have a:=((n.low37.map ((x.r7 r1).r7 r2)).app (y.r7 r2)).app p
      have b:=((n.high37.map ((x.r7 r1).r7 r2)).app (y.r7 r2)).app p
      exact (((z.legal_hiOn.map a).app b).app (y.r7 r2)).app p
abbrev lensLowAt (n:HitSide) (L H:Slot) (p:HPrime)
    (U:(z.X L).Sub):(z.lensObj n L H p).Sub:=
  (z.lensLow n L H p).image (z.paint L p .canon U)
abbrev lensHighAt (n:HitSide) (L H:Slot) (p:HPrime)
    (U:(z.X H).Sub):(z.lensObj n L H p).Sub:=
  (z.lensHigh n L H p).image (z.paint H p .canon U)
theorem legal_lensLowAt (n:HitSide):Legal (z.lensLowAt n):=by
  exact legal_fun fun _ _ x=>plot_fun fun _ r1 _ y=>plot_fun fun _ r2 _ p =>
  plot_fun fun _ r3 _ u =>
    by
      have a:=(((x.r7 r1).r7 r2).r7 r3)
      have b:=((y.r7 r2).r7 r3)
      have q:=(p.r7 r3)
      have t:=(((z.legal_lensObj n).map a).app b).app q
      have f:=(((z.legal_lensLow n).map a).app b).app q
      refine (((Hom.legal_image.map (((z.legal_Y.map a).app q).app (legal_all Mode.canon).plot)).app t).app f).app ?_
      exact (((z.legal_paint.map a).app q).app (legal_all Mode.canon).plot).app u
theorem legal_lensHighAt (n:HitSide):Legal (z.lensHighAt n):=by
  exact legal_fun fun _ _ x=>plot_fun fun _ r1 _ y=>plot_fun fun _ r2 _ p =>
  plot_fun fun _ r3 _ u =>
    by
      have a:=(((x.r7 r1).r7 r2).r7 r3)
      have b:=((y.r7 r2).r7 r3)
      have q:=(p.r7 r3)
      have t:=(((z.legal_lensObj n).map a).app b).app q
      have f:=(((z.legal_lensHigh n).map a).app b).app q
      refine (((Hom.legal_image.map (((z.legal_Y.map b).app q).app (legal_all Mode.canon).plot)).app t).app f).app ?_
      exact (((z.legal_paint.map b).app q).app (legal_all Mode.canon).plot).app u
namespace LensCross
variable {z} {n:HitSide} {L H:Slot} {S:HFinset hPrimes} {p:HPrime}
variable (lc:z.LensCross n L H S)
include lc
theorem lowProjection (hp:p ∈ S) :
    z.LowProjection (n.low L H p) (n.high L H p) p 1
      (z.radY L p .canon) (z.lensLow n L H p):=
  z.lowProjection (lc.pairing hp) lc.low (n.low_sub ..)
theorem highProjection (hp:p ∈ S) :
    z.HighProjection (n.low L H p) (n.high L H p) p 1
      (z.radY H p .canon) (z.powY H p .canon) (z.lensHigh n L H p):=
  z.highProjection (lc.pairing hp) lc.high (n.high_sub ..)
theorem low_surj (hp:p ∈ S):(z.lensLow n L H p).Surjective:=
  z.loOn_surj (lc.pairing hp) lc.low (n.low_sub ..).le
theorem high_surj (hp:p ∈ S):(z.lensHigh n L H p).Surjective:=
  z.hiOn_surj (lc.pairing hp) lc.high (n.high_sub ..).le
theorem lens_ey (hp:p ∈ S) {x} (hx:z.Width x) :
    (z.lensLow n L H p).comp (z.ey L p x) =
      (z.lensHigh n L H p).comp (z.ey H p x):=
  z.lensOn_ey (lc.pairing hp) lc.low (n.low_sub ..).le lc.high (n.high_sub ..).le hx
theorem dim_lensObj (hp:p ∈ S):(z.lensObj n L H p).dim=z.G.res (n.dim L H p):=
  z.dim_Lens (lc.pairing hp)
end LensCross
end Station
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.RadialModel
section
noncomputable section
namespace Square
open NSA HX Growth
variable {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls]
variable {X:C.Obj} {Y:H.Obj} {B:G.R} {R:X.Sub→Y.Sub}
variable {s:Slot} {P:RadialView X} {E:RadialView Y}
structure RadialModel (B:G.R) (R:X.Sub→Y.Sub)
    (s:Slot) (P:RadialView X) (E:RadialView Y):Prop extends BarModel B R where
  cold:P.On s.a s.b
  hot:E.On s.a s.b
  slice (x y:(Hy ℝ)) (U:X.Sub):(E.slice x y).image (R U)≤R ((P.slice x y).image U)
  compl (x y:(Hy ℝ)) (U:X.Sub) :
    (Hom.id Y-E.slice x y).image (R U)≤R ((Hom.id X-P.slice x y).image U)
namespace RadialModel
variable {x y:(Hy ℝ)} {U:X.Sub}
theorem slice_support (h:RadialModel B R s P E) (le:x≤y)
    (u:U≤(P.slice x y).range):R U≤(E.slice x y).range:=by
  have k:(Hom.id X-P.slice x y).image U≤ ⊥ :=by
    rw [Hom.image_le_iff]; intro z hz
    simp [(h.cold.slice_proj le).mem_range.mp (u hz)]
  have k':=(h.compl x y U).trans (h.mono k)
  rw [h.bot] at k'
  intro a z hz
  rw [(h.hot.slice_proj le).mem_range]
  symm; simpa [sub_eq_zero] using Hom.map_mem k' hz
theorem le_slice (h:RadialModel B R s P E) (le:x≤y) (U:X.Sub) :
    R (U ⊓ (P.slice x y).range)≤(E.slice x y).image (R U):=by
  apply le_trans _ ((h.hot.slice_proj le).inf_range _)
  exact le_inf (h.mono inf_le_left) (h.slice_support le inf_le_right)
theorem cut (h:RadialModel B R s P E) (x:(Hy ℝ)) (U:X.Sub) :
    (E x).image (R U)≤R ((P x).image U):=by
  simpa [h.hot.slice_left,h.cold.slice_left] using h.slice s.a x U
theorem cut_support (h:RadialModel B R s P E)
    (u:U≤(P x).range):R U≤(E x).range:=by
  rcases le_total s.a x with le|le
  · rw [← h.hot.slice_left x]
    exact h.slice_support le (by rw [h.cold.slice_left]; exact u)
  · have e:(P x).range = ⊥ :=by apply Obj.Sub.ext; intro v; simp [Hom.mem_range,h.cold.of_le le,eq_comm]
    rw [e] at u
    rw [bot_unique u,h.bot]; exact bot_le
theorem slice_range (h:RadialModel B R s P E) (le:x≤y) :
    R (P.slice x y).range=(E.slice x y).range:=by
  apply le_antisymm (h.slice_support le le_rfl)
  simpa [h.top] using h.slice x y ⊤
theorem cut_range (h:RadialModel B R s P E) (x:(Hy ℝ)):R (P x).range=(E x).range:=by
  apply le_antisymm (h.cut_support le_rfl)
  simpa [h.top] using h.cut x ⊤
end RadialModel
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.VertAction
section
noncomputable section
namespace Square
open NSA HX Growth
variable (z:Station){X:z.C.Obj}
structure VertAction (v:z.mat→HX.Hom X X):Prop where
  legal:Legal v
  one:v 1=Hom.id X
  zero:v 0=0
  mul {A B}:z.Cheap A→z.Cheap B→v (A*B)=(v A).comp (v B)
  add {A B}:z.Cheap A→z.Cheap B→v (A+B)=v A+v B
  full {A}:z.Cheap A→z.Full A→(v A).Bijective
structure RadialAction (P:RadialView X) (v:z.mat→HX.Hom X X):Prop
    extends VertAction z v where
  comm {A}:z.Cheap A→ ∀ x,(P x).comp (v A)=(v A).comp (P x)
theorem Station.action {s} (hs:z.Live s) :
    RadialAction z (z.rad s) (z.ver s) where
  legal:=z.legal_ver.app (legal_all s)
  one:=z.ver_one hs
  zero:=z.ver_zero hs
  mul:=z.ver_mul hs
  add:=z.ver_add hs
  full:=z.ver_full hs
  comm:=z.rad_ver hs
variable {z} {X₂:z.C.Obj}
variable {P:RadialView X} {v:z.mat→HX.Hom X X} {A:z.mat}
variable {Q:RadialView X₂} {w:z.mat→HX.Hom X₂ X₂}
theorem VertAction.prod (h:VertAction z v) (k:VertAction z w) :
    VertAction z (fun A=>(v A).prod (w A)) where
  legal:=legal_fun fun _ _ a =>
    (((((Hom.legal_prod.map (legal_all X).plot).app (legal_all X).plot).app
      (legal_all X₂).plot).app (legal_all X₂).plot).app (h.legal.map a)).app (k.legal.map a)
  one:=by apply Hom.ext; intro x; apply Obj.El.ext <;> simp [h.one,k.one]
  zero:=by apply Hom.ext; intro x; apply Obj.El.ext <;> simp [h.zero,k.zero]
  mul a b:=by apply Hom.ext; intro x; apply Obj.El.ext <;> simp [h.mul a b,k.mul a b]
  add a b:=by apply Hom.ext; intro x; apply Obj.El.ext <;> simp [h.add a b,k.add a b]
  full a f:=by
    obtain ⟨i,s⟩ :=h.full a f
    obtain ⟨i',s'⟩ :=k.full a f
    constructor
    · intro o x y e
      simp [Obj.El.ext_iff] at e
      exact Obj.El.ext (i e.1) (i' e.2)
    · intro o x
      obtain ⟨y,hy⟩ :=s x.fst; obtain ⟨z,hz⟩ :=s' x.snd
      exact ⟨y.pair z,by simp [hy,hz]⟩
theorem VertAction.scalar_comm (h:VertAction z v)
    (a:z.Cheap A) {c} (hc:z.Cheap (z.scalar c)) :
    (v (z.scalar c)).comp (v A)=(v A).comp (v (z.scalar c)):=by
  rw [← h.mul hc a,← h.mul a hc,z.scalar_comm]
theorem VertAction.smul (h:VertAction z v)
    (a:z.Cheap A) {c} (hc:z.Cheap (z.scalar c)) :
    v (c • A)=(v (z.scalar c)).comp (v A):=by
  rw [← h.mul hc a,z.scalar_mul_matrix]
theorem VertAction.scalar_bijective (h:VertAction z v)
    {c} (hc:z.Cheap (z.scalar c)) (p:c ≠ 0) :
    (v (z.scalar c)).Bijective:=
  h.full hc (z.full_scalar p)
open NSA.Pin35 in
theorem VertAction.pow_bijective (h:VertAction z v)
    {p:HPrime} {e:(Hy ℤ)} (hc:z.Cheap (z.powMat p e)) :
    (v (z.powMat p e)).Bijective:=by
  refine h.scalar_bijective hc ?_
  refine (ask (ad (ad (ad start z.k) p) e) _).use ?_
  rintro ⟨⟨⟨_,k⟩,p⟩,e⟩
  exact zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
namespace RadialAction
theorem apply_comm (h:RadialAction z P v) (a:z.Cheap A)
    (x:(Hy ℝ)) {o} (u:X.El o):P x (v A u)=v A (P x u):=by
  simpa using Hom.congr (h.comm a x) u
theorem slice_comm (h:RadialAction z P v) (a:z.Cheap A) (x y:(Hy ℝ)) :
    (P.slice x y).comp (v A)=(v A).comp (P.slice x y):=by
  apply Hom.ext; intro u; simp [RadialView.slice,h.apply_comm a]
theorem prod (h:RadialAction z P v) (k:RadialAction z Q w) :
    RadialAction z (P.prod Q) (fun A=>(v A).prod (w A)) where
  toVertAction:=h.toVertAction.prod k.toVertAction
  comm a x:=by apply Hom.ext; intro x; apply Obj.El.ext <;> simp [RadialView.prod,h.apply_comm a,k.apply_comm a]
end RadialAction
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.StableScalar
section
noncomputable section
namespace Square
open NSA HX Growth
variable {z:Station} {X X₂:z.C.Obj}
variable {P:RadialView X} {v:z.mat→HX.Hom X X} {U:X.Sub}
variable {g:Scale} {s:Slot}
open HX.Obj
theorem Station.part37 {z:Station} {g:Scale} {x b:z.k.K}
    (a:g.Mod (z.price (z.scalar x))) (c:NF.home b/z.n≤z.price (z.scalar x)+1/z.n) :
    g.Mod (NF.home b/z.n):=
  B35.down (a.add (VF.N36.inv ((Cash.L.HRules.hnatGap z.n).resolve_left z.on_n.1.ne') g.mod_one))
    (div_nonneg (Params.home_nonneg _) z.on_n.1.le) c
namespace VertAction
theorem leak_scalar_multiply (h:VertAction z v)
    {c:z.k.K} (hc:z.Cheap (z.scalar c)) (p:c ≠ 0)
    (A:z.mat) (a:z.Cheap A) (U V:X.Sub) :
    ((v A).image U).leak V ≤
      ((v (c • A)).image U).leak V+((v (z.scalar c)).image V).leak V:=by
  have i:=(h.scalar_bijective hc p).1
  rw [← i.leak_image _ V, ← Hom.image_comp,h.smul a hc]
  apply le_trans (Sub.leak_triangle _ V _)
  have e:V.leak ((v (z.scalar c)).image V)=((v (z.scalar c)).image V).leak V:=by
    rw [Sub.leak,Sub.leak,i.dim_image,inf_comm]
  rw [e]
theorem leak_le_whole (h:VertAction z v)
    (x:z.k.K) (a:z.Cheap (z.scalar x)) (U:X.Sub) :
    ∃ c:z.k.K,NF.Whole c ∧
      NF.home c/z.n≤z.price (z.scalar x)+1/z.n ∧
      ((v (z.scalar x)).image U).leak U≤2*((v (z.scalar c)).image U).leak U:=by
  obtain ⟨b,p,bw,bxw,bcost,bxcost⟩ :=z.clear_scalar x
  have hc:z.Cheap (z.scalar b):=
    B35.down (Station.part37 a bcost) (z.price_nonneg _) (z.price_scalar bw)
  have t:=h.leak_scalar_multiply hc p _ a U U
  rw [← z.scalar_mul_matrix,← z.scalar_mul] at t
  by_cases e:((v (z.scalar x)).image U).leak U≤2*((v (z.scalar b)).image U).leak U
  · exact ⟨b,bw,bcost,e⟩
  · exact ⟨b*x,bxw,bxcost,by linarith only [t,lt_of_not_ge e]⟩
end VertAction
namespace ScalarStableFor
theorem of_whole (h:VertAction z v) (gd:g≤z.d)
    (stable: ∀ c:z.k.K,NF.Whole c→g.Mod (NF.home c/z.n) →
      HX.LeAt (NSA.Scale.eye g _) ((v (z.scalar c)).image U) U) :
    ScalarStableFor z v g U:=by
  intro x hx
  obtain ⟨c,cw,cost,leak⟩ :=h.leak_le_whole x (hx.mono gd) U
  rw [Sub.leAt_eye]
  have k:=(stable c cw (Station.part37 hx cost)).tiny
  have n:=Scale.R.val_le.mpr (((v (z.scalar x)).image U).leak_nonneg U)
  have e:=Scale.R.val_le.mpr leak
  rw [Scale.R.val_zero] at n
  rw [Scale.R.val_mul,Scale.R.val_ofNat,mul_comm] at e
  exact Grow.trans_much (K36.rise n e) (k.mul_mod (B35.twoMod _))
theorem image_eq (s:ScalarStableFor z v g U)
    (h:VertAction z v) (gd:g≤z.d)
    {c:z.k.K} (m:g.Mod (z.price (z.scalar c))) (p:c ≠ 0) :
    HX.EqAt (NSA.Scale.eye g _) ((v (z.scalar c)).image U) U:=by
  refine (s c m).eq_of_approx_dim ?_
  rw [(h.scalar_bijective (m.mono gd) p).1.dim_image]
  exact B35.le le_rfl
theorem pow (s:ScalarStableFor z v g U)
    {p:HPrime} {e:(Hy ℤ)} (m:g.Mod (z.fare p e)) :
    HX.LeAt (NSA.Scale.eye g _) ((v (z.powMat p e)).image U) U:=by
  apply s
  change g.Mod (z.price (z.powMat p e))
  exact B35.down m.abs (z.price_nonneg _) (z.price_powMat p e)
theorem pow_eq (s:ScalarStableFor z v g U)
    (h:VertAction z v) (gd:g≤z.d)
    {p:HPrime} {e:(Hy ℤ)} (m:g.Mod (z.fare p e)) :
    HX.EqAt (NSA.Scale.eye g _) ((v (z.powMat p e)).image U) U:=by
  refine (s.pow m).eq_of_approx_dim ?_
  rw [(h.pow_bijective (z.fee35 (m.mono gd))).1.dim_image]
  exact B35.le le_rfl
theorem vert_image (s:ScalarStableFor z v g U)
    (h:VertAction z v) (gd:g≤z.d) {A} (a:z.Cheap A) :
    ScalarStableFor z v g ((v A).image U):=
  s.image fun _ m=>h.scalar_comm a (m.mono gd)
theorem vert_preimage (s:ScalarStableFor z v g U)
    (h:VertAction z v) (gd:g≤z.d) {A} (a:z.Cheap A) :
    ScalarStableFor z v g ((v A).preimage U):=
  s.preimage fun _ m=>h.scalar_comm a (m.mono gd)
theorem slice_image (s:ScalarStableFor z v g U)
    (h:RadialAction z P v) (gd:g≤z.d) (x y:(Hy ℝ)) :
    ScalarStableFor z v g ((P.slice x y).image U):=
  s.image fun _ m=>(h.slice_comm (m.mono gd) x y).symm
theorem slice_inf (s:ScalarStableFor z v g U)
    (h:RadialAction z P v) (gd:g≤z.d) (x y:(Hy ℝ)) :
    ScalarStableFor z v g (U ⊓ (P.slice x y).range):=
  s.inf (by simpa using top.slice_image h gd x y)
end ScalarStableFor
namespace StableFor
theorem vert_image (s:StableFor z P v g U)
    (h:RadialAction z P v) (gd:g≤z.d) {A} (a:z.Cheap A) :
    StableFor z P v g ((v A).image U):=
  ⟨s.split.image (h.comm a),s.scalar.vert_image h.toVertAction gd a⟩
theorem vert_preimage (s:StableFor z P v g U)
    (h:RadialAction z P v) (gd:g≤z.d) {A} (a:z.Cheap A) :
    StableFor z P v g ((v A).preimage U):=
  ⟨s.split.preimage (h.comm a),s.scalar.vert_preimage h.toVertAction gd a⟩
theorem slice_image (s:StableFor z P v g U)
    (h:RadialAction z P v) (gd:g≤z.d) {a b}
    (on:P.On a b) (x y:(Hy ℝ)) :
    StableFor z P v g ((P.slice x y).image U):=
  ⟨s.split.slice on x y,s.scalar.slice_image h gd x y⟩
theorem slice_inf (s:StableFor z P v g U)
    (h:RadialAction z P v) (gd:g≤z.d) {a b}
    (on:P.On a b) (x y:(Hy ℝ)) :
    StableFor z P v g (U ⊓ (P.slice x y).range):=
  s.inf (by simpa using top.slice_image h gd on x y)
end StableFor
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.VLStep
section
noncomputable section
namespace Square
open NSA HX Growth
variable {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls]
variable {X:C.Obj} {Y:H.Obj} {B:G.R} {R:X.Sub→Y.Sub}
variable {s:Slot} {P:RadialView X} {E:RadialView Y}
open HX.Obj
namespace VLStep
variable {V W L M:Y.Sub}
omit [H.Rolls] in
theorem increment (V:Y.Sub) (m:M≤L) :
    V.leak M-V.leak L=(V ⊓ L).leak M:=by
  rw [sub_eq_iff_eq_add,add_comm,← Sub.leak_inf,inf_eq_right.mpr m]
omit [H.Rolls] in
theorem mono (m:M≤L) (vw:V≤W) :
    V.leak M-V.leak L≤W.leak M-W.leak L:=by
  rw [increment _ m,increment _ m]
  exact Sub.leak_mono_left (inf_le_inf_right _ vw) _
theorem depth (V:Y.Sub) (m:M≤L) {d:G.R} (roll:L.roll d≤M) :
    V.leak M-V.leak L≤V.depth d:=by
  rw [increment _ m]
  apply le_trans (Sub.leak_anti_right _
    ((Sub.roll_mono d (inf_le_right (a:=V))).trans roll))
  rw [Sub.leak,inf_eq_right.mpr (Sub.roll_le_self ..),← Sub.depth]
  rw [Sub.depth_ker,Sub.depth_ker]
  exact Sub.dim_mono (inf_le_inf_right _ inf_le_left)
omit [H.Rolls] in
theorem project (m:M≤L) {e:HX.Hom Y Y}
    (drop:(Hom.id Y-e).image L≤M) (eVW:e.image V≤W) :
    V.leak M-V.leak L≤W.leak M-W.leak L:=by
  rw [increment _ m,increment _ m]
  have sub:V ⊓ L≤W ⊓ L ⊔ M:=by
    intro a x hx; obtain ⟨xv,xl⟩ :=Sub.mem_inf.mp hx
    have x':M.contains (x-e x):=by simpa using Hom.map_mem drop xl
    rw [Sub.mem_sup]
    refine ⟨e x,Sub.mem_inf.mpr ⟨Hom.map_mem eVW xv,?_⟩,_,x',add_sub_cancel ..⟩
    simpa using L.sub_mem xl (m x')
  apply le_trans (Sub.leak_mono_left sub _)
  simp [Sub.sup_leak]
end VLStep
namespace RadialModel
variable {Q:Y.Sub} {U:X.Sub} {x:(Hy ℝ)} {l r:G.R}
theorem leak_sup_eq (h:RadialModel B R s P E)
    (q:(E x).image Q≤Y.rollIm l)
    (u:U≤(P x).range) :
    (R U).leak (Q ⊔ Y.rollIm l)=(R U).leak (Y.rollIm l):=by
  unfold Sub.leak
  have k:(E x).image (Q ⊔ Y.rollIm l)≤Y.rollIm l:=by
    rw [Hom.image_sup,Hom.image_rollIm]
    exact sup_le q (Sub.roll_mono _ le_top)
  have e:R U ⊓ (Q ⊔ Y.rollIm l)=R U ⊓ Y.rollIm l:=by
    apply le_antisymm _ (inf_le_inf_left _ le_sup_right)
    intro a z hz; obtain ⟨zu,zq⟩ :=Sub.mem_inf.mp hz
    refine Sub.mem_inf.mpr ⟨zu, ?_⟩
    simpa [(h.hot.proj x).mem_range.mp (h.cut_support u zu)] using Hom.map_mem k zq
  rw [e]
theorem step_lower (h:RadialModel B R s P E)
    (l0:0≤l) (lr:l≤r) (rb:r≤B)
    (q:(E x).image Q≤Y.rollIm r) (U:X.Sub) :
    (r-l)*(U ⊓ (P x).range).dim ≤
      (R U).leak (Q ⊔ Y.rollIm r)-(R U).leak (Q ⊔ Y.rollIm l):=by
  apply le_trans _ (VLStep.mono (sup_le_sup_left (Y.rollIm_anti lr) Q)
    (h.mono (inf_le_left (b:=(P x).range))))
  rw [h.leak_sup_eq q inf_le_right,
    h.leak_sup_eq (q.trans (Y.rollIm_anti lr)) inf_le_right,h.leak,h.leak]
  rw [max_eq_left (l0.trans lr),max_eq_left l0,min_eq_left rb,
    min_eq_left (lr.trans rb),sub_mul]
theorem step_upper (h:RadialModel B R s P E)
    (l0:0≤l) (lr:l≤r)
    (stable:(E x).image Q≤Q)
    (q:(Hom.id Y-E x).image (Y.rollIm l)≤Q) (U:X.Sub) :
    (R U).leak (Q ⊔ Y.rollIm r)-(R U).leak (Q ⊔ Y.rollIm l) ≤
      (r-l)*((P x).image U).dim:=by
  have le:=sup_le_sup_left (Y.rollIm_anti lr) Q
  have drop:(Hom.id Y-E x).image (Q ⊔ Y.rollIm l)≤Q:=by
    rw [Hom.image_sup]
    refine sup_le (Hom.image_le_iff.mpr ?_) q
    intro z hz
    simpa using Q.sub_mem hz (Hom.map_mem stable hz)
  apply le_trans (VLStep.project le (drop.trans le_sup_left) (h.cut x U))
  have roll:(Q ⊔ Y.rollIm l).roll (r-l)≤Q ⊔ Y.rollIm r:=by
    rw [Sub.roll_sup]
    apply sup_le_sup (Q.roll_le_self _)
    change ((⊤ :Y.Sub).roll l).roll _≤_
    rw [Sub.roll_roll _ l0 (sub_nonneg.mpr lr),add_sub_cancel]
    exact le_rfl
  apply le_trans (VLStep.depth _ le roll)
  rw [(h.free _).depth,max_eq_left (sub_nonneg.mpr lr)]
  exact mul_le_mul_of_nonneg_right (min_le_left ..) (Sub.dim_nonneg _)
end RadialModel
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.VLWindow
section
noncomputable section
namespace Square
open NSA HX Growth
variable {g G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} [H.Rolls]
variable {X:C.Obj} {Y:H.Obj} {B:G.R} {R:X.Sub→Y.Sub}
variable {s:Slot} {P:RadialView X} {E:RadialView Y}
structure VLWindow (s:Slot) (E:RadialView Y) (Q:Y.Sub) (lo hi:G.R):Prop where
  stable (x:(Hy ℝ)):(E x).image Q≤Q
  lower {x:(Hy ℝ)}:s.a≤x→x≤s.b →
    (E x).image Q≤Y.rollIm (lo*G.res x⁻¹)
  upper {x:(Hy ℝ)}:s.a≤x→x≤s.b →
    (Hom.id Y-E x).image (Y.rollIm (hi*G.res x⁻¹))≤Q
namespace VLWindow
variable {Q:Y.Sub} {lo hi:G.R}
theorem weaken (w:VLWindow s E Q lo hi)
    (s₀:s.InRange G) {lo' hi'} (l:lo'≤lo) (h:hi≤hi') :
    VLWindow s E Q lo' hi' where
  stable:=w.stable
  lower ax xb:=(w.lower ax xb).trans (Y.rollIm_anti (mul_le_mul_of_nonneg_right l (B35.nonneg (Slot.mi36 s₀.1 ax) (inv_pos.mpr (s.a_pos.trans_le ax)).le)))
  upper ax xb:=le_trans
    (Hom.image_mono _ (Y.rollIm_anti (mul_le_mul_of_nonneg_right h (B35.nonneg (Slot.mi36 s₀.1 ax) (inv_pos.mpr (s.a_pos.trans_le ax)).le)))) (w.upper ax xb)
theorem lower_all (w:VLWindow s E Q lo hi) (hot:E.On s.a s.b) :
    Q≤Y.rollIm (lo*G.res s.b⁻¹):=by
  intro a x hx
  simpa [hot.right] using Hom.map_mem (w.lower s.lt.le le_rfl) hx
theorem upper_all (w:VLWindow s E Q lo hi) (hot:E.On s.a s.b) :
    Y.rollIm (hi*G.res s.a⁻¹)≤Q:=by
  intro a x hx
  simpa [hot.left] using Hom.map_mem (w.upper le_rfl s.lt.le) hx
theorem lower_cut (w:VLWindow s E Q lo hi)
    (s₀:s.InRange G) (p:0≤lo) {y:(Hy ℝ)} (y0:0≤y) (y1:y≤1) :
    (E (s.fcut y)).image Q≤Y.rollIm (lo*s.hrate G*G.res y):=by
  have x:=Slot.fcut_left (s:=s) y1
  apply le_trans (w.lower x (s.fcut_right y))
  rw [s₀.hrate,mul_assoc]
  apply Y.rollIm_anti
  apply mul_le_mul_of_nonneg_left _ p
  have t:s.a⁻¹*y≤(s.fcut y)⁻¹:=by
    rw [Slot.fcut,inv_div,div_eq_mul_inv,mul_comm (max _ _)]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (inv_nonneg.mpr s.a_pos.le)
  rw [← Scale.res_mul s₀.1.2.1 (B35.unit _ y0 y1)]
  exact B35.res (s₀.1.2.1.mul (B35.unit _ y0 y1)) (Slot.mi36 s₀.1 x) t
theorem upper_cut (w:VLWindow s E Q lo hi)
    (s₀:s.InRange G) (hot:E.On s.a s.b) {y:(Hy ℝ)} (y0:0≤y) (y1:y≤1) :
    (Hom.id Y-E (s.fcut y)).image (Y.rollIm (hi*s.hrate G*G.res y))≤Q:=by
  rcases le_total y (s.a/s.b) with h|h
  · rw [hot.of_ge (Slot.fcut_of_le s.lt.le le_rfl h),sub_self,Hom.image_le_iff]
    simp
  · rw [mul_assoc,s₀.hrate,← Scale.res_mul s₀.1.2.1 (B35.unit _ y0 y1),
      show s.a⁻¹*y=(s.fcut y)⁻¹ by rw [Slot.fcut,inv_div,max_eq_left h,div_eq_mul_inv,mul_comm]]
    exact w.upper (Slot.fcut_left y1) (s.fcut_right y)
end VLWindow
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Lens.VLShape
section
noncomputable section
namespace Square
open NSA HX Growth
structure VLShape (z:Station) (s:Slot) (p:HPrime) (θ:(Hy ℝ))
    {Y:z.H.Obj} (E:RadialView Y) (f:(Hy ℕ)→HX.Hom Y Y):Prop where
  live:z.Live s
  has:z.Has p
  error:0≤θ∧θ≤s.t*p.log
  legal:Legal f
  add (i j:(Hy ℕ)):f (i+j)=(f i).comp (f j)
  zero:f 0=Hom.id Y
  window {i:(Hy ℕ)}:z.d.Mod (z.fare p i) →
    VLWindow s E (f i).range (z.G.res (z.fare p i)-z.G.res θ)
      (z.G.res (z.fare p i)+z.G.res θ)
variable {z:Station} {s:Slot} {p:HPrime} {θ:(Hy ℝ)}
variable {Y:z.H.Obj} {E:RadialView Y} {f:(Hy ℕ)→HX.Hom Y Y}
namespace Params.Live
theorem warm (h:z.Live s):s.Warm z.d z.G:=
  ⟨h.mod,z.dr35.trans_lt (z.on_h.2.trans z.on_G.2.1)⟩
theorem inRange (h:z.Live s):s.InRange z.G:=h.warm.inRange
end Params.Live
namespace VLShape
theorem bounds (h:VLShape z s p θ E f) :
    s.Warm z.d z.G∧z.d.Mod p.log∧0≤θ∧θ≤s.t*p.log:=by
  exact ⟨h.live.warm,(z.log_mod p h.has).mono z.gaps_d.1.le,h.error⟩
theorem weaken (h:VLShape z s p θ E f) {θ'}
    (ge:θ≤θ') (bound:θ'≤s.t*p.log) :
    VLShape z s p θ' E f:=
  by
  have b:=h.live.mod.2.2.mul h.bounds.2.1
  have k:=B35.res ((B35.down b h.error.1 h.error.2).mono z.dg35)
    ((B35.down b (h.error.1.trans ge) bound).mono z.dg35) ge
  exact { h with
    error:=⟨h.error.1.trans ge,bound⟩
    window:=fun m=>(h.window m).weaken h.live.inRange (sub_le_sub_left k _) (add_le_add_right k _) }
theorem roll_le (h:VLShape z s p θ E f) (hot:E.On s.a s.b)
    {i:(Hy ℕ)} (m:z.d.Mod (z.fare p i)) :
    Y.rollIm ((z.G.res (z.fare p i)+z.G.res θ)*s.hrate z.G)≤(f i).range:=by
  rw [h.live.inRange.hrate]
  exact (h.window m).upper_all hot
theorem roll_half (h:VLShape z s p θ E f) (hot:E.On s.a s.b)
    {i:(Hy ℕ)} (m:z.d.Mod (z.fare p i)) :
    Y.rollIm (z.B/2)≤(f i).range:=
  by
  refine le_trans (Y.rollIm_anti ?_) (h.roll_le hot m)
  rw [h.live.inRange.hrate,le_div_iff₀ zero_lt_two]
  have a:=h.live.mod
  have t:=B35.down (a.2.2.mul h.bounds.2.1) h.error.1 h.error.2
  rw [← Scale.res_add (m.mono z.dg35) (t.mono z.dg35),
    ← Scale.res_mul ((m.add t).mono z.dg35) (a.2.1.mono z.dg35),mul_two,
    ← Scale.res_add (((m.add t).mul a.2.1).mono z.dg35) (((m.add t).mul a.2.1).mono z.dg35)]
  have d:=(m.add t).mul a.2.1
  exact B35.res ((d.add d).mono z.dg35) (z.on_r.2.mono (z.on_h.2.le.trans z.on_G.2.1.le))
    (B35.far (d.add d) z.gaps_d.2 z.gaps.2.2.1).le
end VLShape
end Square
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pool.Hits
section
noncomputable section
namespace Square.Station
open NSA Growth HX HX.Obj
variable (z:Station)
open Classical in
def hits (L H:Slot):HFinset hPrimes:=
  if z.Live L∧z.Live H then
    HitSide.lo.eligible L H ∩ z.primes else ∅
variable {L H:Slot} {p:HPrime}
open NSA.Pin35 in
theorem mem_hits :
    p ∈ z.hits L H↔z.Live L∧z.Live H∧HitSide.lo.Eligible L H p∧z.Has p:=by
  unfold hits
  split
  · rw [HFinset.mem_inter,HitSide.mem_eligible]
    exact ⟨fun h=>⟨‹_∧_›.1,‹_∧_›.2,h⟩,fun h=>h.2.2⟩
  · have no:p ∉ (∅ :HFinset hPrimes):=by
      refine (ask (ad start p) _).use ?_
      rintro ⟨_,p⟩; simp
    exact iff_of_false no (fun h=> ‹¬ (z.Live L∧z.Live H)› ⟨h.1,h.2.1⟩)
instance (g:Scale) [g.Light z.primes]:g.Light (z.hits L H):=
  Scale.light_of_subset (fun _ hp=>((z.mem_hits).mp hp).2.2.2)
abbrev hitIdx (L H:Slot):=ISub (HFinset.pred (z.hits L H))
instance (g:Scale) [g.Light z.primes]:g.Small (z.hitIdx L H):=Scale.light_small ..
theorem mem_hits_ival (i:z.hitIdx L H):ival i ∈ z.hits L H:=
  HFinset.mem_pred.mp (ival_mem i)
theorem hits_has (hp:p ∈ z.hits L H):z.Has p:=
  (z.mem_hits.mp hp).2.2.2
theorem hits_low (hp:p ∈ z.hits L H):z.Live L:=(z.mem_hits.mp hp).1
theorem hits_high (hp:p ∈ z.hits L H):z.Live H:=(z.mem_hits.mp hp).2.1
theorem hits_eligible (hp:p ∈ z.hits L H):HitSide.lo.Eligible L H p:=
  (z.mem_hits.mp hp).2.2.1
theorem hits_pairing (hp:p ∈ z.hits L H) :
    z.Pairing (HitSide.lo.low L H p) (HitSide.lo.high L H p) p 1:=
  (z.hits_eligible hp).pairing (z.hits_low hp) (z.hits_high hp) (z.hits_has hp)
abbrev PoolCross (L H:Slot):=
  z.LensCross .lo L H (z.hits L H)
theorem poolCross_of (pnt:PNT.Effective)
    (l:L.Good z.u) (h:H.Good z.u) (small:much37 (2) (HitSide.lo.error L H) (1))
    (all: ∀ p,HitSide.lo.Eligible L H p→z.Has p) :
    z.PoolCross L H:=by
  apply LensCross.of_good _ l h (fun _ hp=>z.hits_has hp)
  rw [show z.hits L H=HitSide.lo.eligible L H from ?_]
  · exact HitSide.Stencil.of_eligible pnt small
  apply HFinset.ext; intro p
  rw [z.mem_hits,HitSide.mem_eligible]
  exact ⟨fun hp=>hp.2.2.1,fun hp=>⟨z.live l.1,z.live h.1,hp,all _ hp⟩⟩
end Square.Station
end
end
-- Unit OAI.NumberTheory.RankCircuits.Pool.Flags
section
noncomputable section
namespace Square.Station
open NSA Growth HX HX.Obj
variable (z:Station)
abbrev pool (L H:Slot):=
  HX.Obj.pi (fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i))
private theorem pred37:Legal (fun L H=>HFinset.pred (z.hits L H)):=by
  refine legal_fun fun _ L a=>plot_fun fun _ r H b=> ?_
  have h:=a.r7 r
  classical
  have cmp {I:Probe} {x y:I→Hy ℝ} (v:Plot x) (w:Plot y):
      Plot (fun i=>x i≤y i):=legal_truth.map (Lift.plot_map₂ (· ≤ ·) v w)
  have c:Plot (fun i=>z.Live (L (ieval r i)) ∧ z.Live (H i)):=by
    unfold Params.Live
    simp only [Slot.a,Slot.b,Slot.t,Slot.I,HB.a,HB.b]
    repeat' first | refine (legal_and.map ?_).app ?_ | apply cmp | exact qPlot37 _
  have f:Plot (fun i=>HitSide.lo.eligible (L (ieval r i)) (H i) ∩ z.primes):=by
    unfold HitSide.eligible HitSide.left HitSide.right hitRatio HPrime.primesIcc
    simp only [HitSide.pick_lo,Slot.a,Slot.b,Slot.I,HB.a,HB.b,Inter.inter,HFinset.binary]
    apply Transfer.Prog.plot_read
    refine Transfer.Prog.plot_push _ _ ?_ (legal_all z.primes).plot
    refine Transfer.Prog.plot_push _ _ (legal_all _).plot ?_
    apply Transfer.Prog.plot_read
    exact qPlot37 _
  unfold HFinset.pred hits
  apply Transfer.Prog.plot_read
  refine Transfer.Prog.plot_push _ _ (legal_all _).plot ?_
  exact plot_ite c f (legal_all (∅:HFinset hPrimes)).plot
private theorem idx37:Legal z.hitIdx:=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=> ?_
  unfold hitIdx ISub
  apply Transfer.Prog.plot_readType
  apply Transfer.Prog.plot_push _ _ _ ((z.pred37.map (a.r7 r)).app b)
  exact (legal_all _).plot
private theorem val37:Legal (fun L H=>fun i:z.hitIdx L H=>ival i):=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ i=> ?_
  unfold ival
  apply Transfer.Prog.plot_read
  apply Transfer.Prog.plot_push _ _ _ i
  apply Transfer.Prog.plot_push _ _ _ ((z.pred37.map ((a.r7 r).r7 u)).app (b.r7 u))
  exact (legal_all _).plot
private theorem cells37:Legal (fun L H=>fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i)):=
  legal_fun fun _ _ a=>plot_fun fun _ r _ b=>plot_fun fun _ u _ i =>
    ((((z.legal_lensObj .lo).map ((a.r7 r).r7 u)).app (b.r7 u))).app ((((z.val37.map ((a.r7 r).r7 u)).app (b.r7 u))).app i)
theorem legal_pool:Legal z.pool:=
  legal_fun fun _ _ a=>plot_fun fun _ r _ b =>
    ((HX.Obj.legal_pi.map ((z.idx37.map (a.r7 r)).app b)).app (plot_proof _)).app
      ((z.cells37.map (a.r7 r)).app b)
variable {L H:Slot} {p:HPrime}
def paintCut {A:z.H.Obj} (hp:z.Has p) (f:HX.Hom (z.Y L p .canon) A)
    (h:f.Surjective):CutMap (z.X L) A where
  toFun U:=f.image (z.paint L p .canon U)
  mono:=fun _ _ e=>f.image_mono ((z.home ..).red_mono hp e)
  bot:=by rw [paint,(z.home ..).red_bot hp,f.image_bot]
  top:=by rw [paint,(z.home ..).red_top hp,f.image_top,h.range]
  legal:=legal_fun fun _ _ u =>
    (((Hom.legal_image.map (legal_all (z.Y L p .canon)).plot).app (legal_all A).plot).app (legal_all f).plot).app
      ((((z.legal_paint.map (legal_all L).plot).app (legal_all p).plot).app (legal_all Mode.canon).plot).app u)
theorem legal_paintCut:Legal (@paintCut z):=
  legal_fun fun _ _ a=>plot_fun fun _ r1 _ q=>plot_fun fun _ r2 _ b =>
  plot_fun fun _ r3 _ hp=>plot_fun fun _ r4 _ f=>plot_fun fun _ r5 _ h =>
    plot_fun fun _ r _ u=>by
      have l:=(((((a.r7 r1).r7 r2).r7 r3).r7 r4).r7 r5).r7 r
      have p:=((((q.r7 r2).r7 r3).r7 r4).r7 r5).r7 r
      have v:=((z.legal_Y.map l).app p).app (legal_all Mode.canon).plot
      exact (((Hom.legal_image.map v).app ((((b.r7 r3).r7 r4).r7 r5).r7 r)).app ((f.r7 r5).r7 r)).app
        ((((z.legal_paint.map l).app p).app (legal_all Mode.canon).plot).app u)
variable {s t:Slot} {k:(Hy ℕ)}
def loCut (hp:z.Pairing s t p k) (l:z.Live L) (a:s≤L) :
    CutMap (z.X L) (z.Lens s t p):=
  z.paintCut hp.has (z.loOn s t L p) (z.loOn_surj hp l a)
theorem legal_loCut:Legal (@loCut z):=
  legal_fun fun _ _ l=>plot_fun fun _ r1 _ p=>plot_fun fun _ r2 _ s =>
  plot_fun fun _ r3 _ t=>plot_fun fun _ r4 _ k=>plot_fun fun _ r5 _ q =>
  plot_fun fun _ r6 _ w=>plot_fun fun _ r7 _ e =>
    by
      have u:=((z.legal_Lens.map (((((s.r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app ((((t.r7 r4).r7 r5).r7 r6).r7 r7)).app ((((((p.r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)
      have f:=(((z.legal_loOn.map (((((s.r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app ((((t.r7 r4).r7 r5).r7 r6).r7 r7)).app (((((((l.r7 r1).r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app ((((((p.r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)
      exact ((((((z.legal_paintCut.map (((((((l.r7 r1).r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app ((((((p.r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app u).app (plot_proof _)).app f).app (plot_proof _))
theorem loCut_eq (hp:z.Pairing s t p k) (l:z.Live L) (a:s≤L) (U) :
    z.loCut hp l a U=(z.loOn s t L p).image (z.paint L p .canon U):=rfl
def poolLowCut (hp:p ∈ z.hits L H) :
    CutMap (z.X L) (z.lensObj .lo L H p):=
  z.loCut (z.hits_pairing hp) (z.hits_low hp) (HitSide.lo.low_sub ..).le
theorem legal_poolLowCut:Legal (@poolLowCut z):=by
  exact legal_fun fun _ _ a=>plot_fun fun _ r1 _ b=>plot_fun fun _ r2 _ p =>
  plot_fun fun _ r3 _ h =>
    plot_fun fun _ r _ u =>
      (((((z.legal_lensLowAt .lo).map ((((a.r7 r1).r7 r2).r7 r3).r7 r)).app (((b.r7 r2).r7 r3).r7 r)).app ((p.r7 r3).r7 r)).app u)
theorem poolLowCut_eq (hp:p ∈ z.hits L H) (U) :
    z.poolLowCut hp U=z.lensLowAt .lo L H p U:=rfl
def poolLow (L H:Slot):CutMap (z.X L) (z.pool L H) where
  toFun U:=Sub.pi fun i:z.hitIdx L H=>z.poolLowCut (z.mem_hits_ival i) U
  mono:=fun _ V e=>Sub.pi_mono (fun i=>(z.poolLowCut (z.mem_hits_ival i)).mono e)
    ((z.cells37.app (legal_all L)).app (legal_all H))
    (legal_fun fun _ _ i=>((((z.legal_lensLowAt .lo).app (legal_all L)).app (legal_all H)).map
      (((z.val37.app (legal_all L)).app (legal_all H)).map i)).app (legal_all V).plot)
  bot:=by simp only [CutMap.bot,Sub.pi_bot]
  top:=by simp only [CutMap.top,Sub.pi_top ((z.cells37.app (legal_all L)).app (legal_all H))]
  legal:=legal_fun fun _ _ u =>
    ((Sub.legal_pi.app (legal_all (z.hitIdx L H))).app (legal_all (inferInstance:z.G.Small (z.hitIdx L H)))).map
      ((z.cells37.app (legal_all L)).app (legal_all H)).plot |>.app
        (plot_fun fun _ r _ i=>((((z.legal_lensLowAt .lo).map (legal_all L).plot).app (legal_all H).plot).app
          (((z.val37.app (legal_all L)).app (legal_all H)).map i)).app (u.r7 r))
theorem legal_poolLow:Legal z.poolLow:=
  legal_fun fun _ _ a=>plot_fun fun _ r1 _ b =>
    plot_fun fun _ r _ u=>by
      have l:=(a.r7 r1).r7 r
      have h:=b.r7 r
      have j:=(z.idx37.map l).app h
      exact (((Sub.legal_pi.map j).app (plot_proof _)).app ((z.cells37.map l).app h)).app
        (plot_fun fun _ t _ i=>((((z.legal_lensLowAt .lo).map (l.r7 t)).app (h.r7 t)).app
          (((z.val37.map (l.r7 t)).app (h.r7 t)).app i)).app (u.r7 t))
theorem poolLow_eq (U) :
    z.poolLow L H U=Sub.pi fun i=>z.lensLowAt .lo L H (ival i) U:=rfl
def hiCut (hp:z.Pairing s t p k) (l:z.Live H) (a:t≤H) :
    CutMap (z.X H) (z.Lens s t p):=
  z.paintCut hp.has (z.hiOn s t H p) (z.hiOn_surj hp l a)
theorem legal_hiCut:Legal (@hiCut z):=
  legal_fun fun _ _ l=>plot_fun fun _ r1 _ p=>plot_fun fun _ r2 _ s =>
  plot_fun fun _ r3 _ t=>plot_fun fun _ r4 _ k=>plot_fun fun _ r5 _ q =>
  plot_fun fun _ r6 _ w=>plot_fun fun _ r7 _ e =>
    by
      have u:=((z.legal_Lens.map (((((s.r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app ((((t.r7 r4).r7 r5).r7 r6).r7 r7)).app ((((((p.r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)
      have f:=(((z.legal_hiOn.map (((((s.r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app ((((t.r7 r4).r7 r5).r7 r6).r7 r7)).app (((((((l.r7 r1).r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app ((((((p.r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)
      exact ((((((z.legal_paintCut.map (((((((l.r7 r1).r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app ((((((p.r7 r2).r7 r3).r7 r4).r7 r5).r7 r6).r7 r7)).app u).app (plot_proof _)).app f).app (plot_proof _))
theorem hiCut_eq (hp:z.Pairing s t p k) (l:z.Live H) (a:t≤H) (U) :
    z.hiCut hp l a U=(z.hiOn s t H p).image (z.paint H p .canon U):=rfl
def poolHighCut (hp:p ∈ z.hits L H) :
    CutMap (z.X H) (z.lensObj .lo L H p):=
  z.hiCut (z.hits_pairing hp) (z.hits_high hp) (HitSide.lo.high_sub ..).le
theorem legal_poolHighCut:Legal (@poolHighCut z):=by
  exact legal_fun fun _ _ a=>plot_fun fun _ r1 _ b=>plot_fun fun _ r2 _ p =>
  plot_fun fun _ r3 _ h =>
    plot_fun fun _ r _ u =>
      (((((z.legal_lensHighAt .lo).map ((((a.r7 r1).r7 r2).r7 r3).r7 r)).app (((b.r7 r2).r7 r3).r7 r)).app ((p.r7 r3).r7 r)).app u)
theorem poolHighCut_eq (hp:p ∈ z.hits L H) (U) :
    z.poolHighCut hp U=z.lensHighAt .lo L H p U:=rfl
def poolHigh (L H:Slot):CutMap (z.X H) (z.pool L H) where
  toFun U:=Sub.pi fun i:z.hitIdx L H=>z.poolHighCut (z.mem_hits_ival i) U
  mono:=fun _ V e=>Sub.pi_mono (fun i=>(z.poolHighCut (z.mem_hits_ival i)).mono e)
    ((z.cells37.app (legal_all L)).app (legal_all H))
    (legal_fun fun _ _ i=>((((z.legal_lensHighAt .lo).app (legal_all L)).app (legal_all H)).map
      (((z.val37.app (legal_all L)).app (legal_all H)).map i)).app (legal_all V).plot)
  bot:=by simp only [CutMap.bot,Sub.pi_bot]
  top:=by simp only [CutMap.top,Sub.pi_top ((z.cells37.app (legal_all L)).app (legal_all H))]
  legal:=legal_fun fun _ _ u =>
    ((Sub.legal_pi.app (legal_all (z.hitIdx L H))).app (legal_all (inferInstance:z.G.Small (z.hitIdx L H)))).map
      ((z.cells37.app (legal_all L)).app (legal_all H)).plot |>.app
        (plot_fun fun _ r _ i=>((((z.legal_lensHighAt .lo).map (legal_all L).plot).app (legal_all H).plot).app
          (((z.val37.app (legal_all L)).app (legal_all H)).map i)).app (u.r7 r))
theorem legal_poolHigh:Legal z.poolHigh:=
  legal_fun fun _ _ a=>plot_fun fun _ r1 _ b =>
    plot_fun fun _ r _ u=>by
      have l:=(a.r7 r1).r7 r
      have h:=b.r7 r
      have j:=(z.idx37.map l).app h
      exact (((Sub.legal_pi.map j).app (plot_proof _)).app ((z.cells37.map l).app h)).app
        (plot_fun fun _ t _ i=>((((z.legal_lensHighAt .lo).map (l.r7 t)).app (h.r7 t)).app
          (((z.val37.map (l.r7 t)).app (h.r7 t)).app i)).app (u.r7 t))
theorem poolHigh_eq (U) :
    z.poolHigh L H U=Sub.pi fun i=>z.lensHighAt .lo L H (ival i) U:=rfl
end Square.Station
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.AutBudget
section
noncomputable section
namespace Square.Curve.Bundle
open Growth NSA Tally HX
open scoped Classical
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj}
variable [C.Compact] [W.Graded] {σ:Scale}
    {a:W.Bundle X X'} {b:W.Bundle Y Y'}
    {f:HX.Hom X Y} {u:X.Aut} {c:(Hy ℝ)}
omit [C.Compact] in
theorem Spec.refund_inj_image {p} {g}
    (s:a.Spec b p f g) (hf:f.Injective) (U:X.Sub) :
    a.refund b f U ⊥ p≤a.refund b f ⊤ ⊥ p:=by
  rw [s.refund_eq_stop,s.refund_eq_stop]
  simp [Hom.stop,Hom.ker_eq_bot_iff.mpr hf]
  exact Sub.dim_mono (inf_le_inf_right _ (a.red_mono s.mem le_top))
namespace Budget
theorem inv_aut (h:a.Budget σ a u.hom c):a.Budget σ a (u⁻¹).hom c:=by
  have w:=h.inverse (u⁻¹).hom (by apply Hom.ext; intro x; simp) (by apply Hom.ext; intro x; simp)
  simpa using w
theorem cost_aut (h:a.Budget σ a u.hom c) (U:X.Sub) :
    leq37 (σ.v) (|(a.d (u.image U)).val-a.d U|) (c):=by
  have t:=h.inv_aut.push_inj (u⁻¹).bijective.1 (u.image U)
  rw [Iso.inv_image_image] at t
  have b:=h.push_inj u.bijective.1 U
  rcases abs_choice ((a.d (u.image U)).val-a.d U) with e|e <;> rw [e]
  · exact B35.move t (by apply le_of_eq;abel)
  exact B35.move b (by apply le_of_eq;abel)
theorem rebate_full (h:a.Budget σ b f c) (hf:f.Bijective) (hc:t.r.Mod c) :
    leq37 (σ.v) (a.rebate b f ⊤ ⊥) (c+b.vol-a.vol):=by
  have e:=a.grade_rebate b f ⊤ ⊥ (by rw [d_top]; exact a.mod_vol)
    (by rw [d_bot]; simpa only [Scale.R.val_zero] using t.r.mod_zero) (h.afford hc)
  simp [Hom.stop,Hom.pass,Hom.ker_eq_bot_iff.mpr hf.1,
    Hom.range_eq_top_iff.mpr hf.2] at e
  exact B35.combine (B35.weaken h.1 e) h.2 (by apply le_of_eq;abel)
end Budget
end Square.Curve.Bundle
namespace SQ.Correction.Carries
open Growth NSA HX Tally
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t} {q:Correction t}
variable {X Y Z:C.Obj} {X' Y' Z':HPrime→H.Obj}
variable [C.Compact] [W.Graded] {σ:Scale}
    {a:W.Bundle X X'} {b:W.Bundle Y Y'}
    {P Q:q.Port H} {n:P.Sensor X'} {m:Q.Sensor Y'}
    {f:HX.Hom X Y} {g:P.Map Q} {c:(Hy ℝ)}
set_option maxHeartbeats 520000 in
theorem delta_image (r:Carries a n b m f g)
    (h:a.Budget σ b f c) (hf:f.Bijective) (hc:t.r.Mod c)
    (U:X.Sub) :
    leq37 (σ.v) ((Q.read b m (f.image U)).delta ((Hom.block g).image (P.read a n U))) (c+b.vol-a.vol):=by
  have e:q.credit a b f U ⊥ ≤q.credit a b f ⊤ ⊥ :=by
    have:Legal X':=a.legal_hot
    have:Legal Y':=b.legal_hot
    unfold credit
    have v:Legal q.prime:=by
      refine legal_fun fun _ _ h=> ?_
      unfold Correction.prime ival
      apply Transfer.Prog.plot_read
      apply Transfer.Prog.plot_push _ _ _ h
      exact (legal_all _).plot
    have l (A:X.Sub):Legal (fun i:q.Idx=>a.refund b f A ⊥ (q.prime i)):=
      legal_fun fun _ _ i=>(a.legal_refund_p b f A ⊥).map (v.map i)
    apply Scale.sum_mono (l U) (l ⊤)
    intro i
    obtain ⟨_,s,_⟩ :=r.compat i
    exact s.refund_inj_image hf.1 U
  rw [Sub.delta,Sub.leak_eq_zero.mpr (r.image U),add_zero]
  exact B35.seq (B35.le (Scale.R.val_le.mpr (((r.leak_image U).trans e).trans (q.credit_le ..))))
    (h.rebate_full hf hc)
end SQ.Correction.Carries
end
end
-- Unit OAI.NumberTheory.RankCircuits.Weave.Tail
section
noncomputable section
namespace Arena.Pt
open NSA
variable {g:Scale} {A B:Arena g} {V:A.Obj} {U:B.Obj}
    (X Y:V.Pt) (Z W:U.Pt)
theorem tail_change_le_weights {a b c d E:g.R} (hab:a≤b)
    (hc:0≤c) (hd:0≤d)
    (h: ∀ t,a≤t→t≤b→c*X.owe Y t≤d*Z.owe W t+E) :
    c*(X.tail Y b^2-X.tail Y a^2) ≤
      d*(Z.tail W b^2-Z.tail W a^2)+2*(b-a)*E:=by
  let f t:=(c*X.tail Y t^2-d*Z.tail W t^2)-2*t*E
  suffices f b≤f a by unfold f at this; linarith only [this]
  apply Scale.mean_value_sq hab f (legal_fun fun _ _ t=>by
    have x:=(((legal_tail.app (legal_all V)).app (legal_all X)).app (legal_all Y)).map t
    have y:=(((legal_tail.app (legal_all U)).app (legal_all Z)).app (legal_all W)).map t
    have a:=(Scale.legal_mul.map (legal_all c).plot).app ((Scale.legal_pow 2).map x)
    have b:=(Scale.legal_mul.map (legal_all d).plot).app ((Scale.legal_pow 2).map y)
    exact (Scale.legal_sub.map ((Scale.legal_sub.map a).app b)).app
      ((Scale.legal_mul.map ((Scale.legal_mul.map (legal_all (2:g.R)).plot).app t)).app (legal_all E).plot)) (c*V.mass)
  intro x y hx hy hb
  unfold f
  linarith only [mul_le_mul_of_nonneg_left (X.tail_sq_upper Y x y) hc,
    mul_le_mul_of_nonneg_left (Z.tail_sq_lower W x y) hd,
    mul_le_mul_of_nonneg_left (h x hx (hy.trans hb)) (sub_nonneg.mpr hy)]
theorem exists_tail_change_le_weights {a b c d:g.R}
    (hab:a≤b) (hc:0≤c) (hd:0≤d) :
    ∃ t,a≤t∧t≤b ∧
      c*(X.tail Y b^2-X.tail Y a^2) ≤
        d*(Z.tail W b^2-Z.tail W a^2)+2*(b-a)*(c*X.owe Y t-d*Z.owe W t):=by
  obtain ⟨t,_,h⟩ :=(Scale.covered_Icc (fun _:fixed Unit=>a) (fun _=>b)
    (constPlot37 (legal_all a)) (constPlot37 (legal_all b)) (fun _=>hab)).max
      (fun _ s=>c*X.owe Y s-d*Z.owe W s) (constPlot37 (legal_fun fun _ _ t=>by
        have x:=(((legal_owe.app (legal_all V)).app (legal_all X)).app (legal_all Y)).map t
        have y:=(((legal_owe.app (legal_all U)).app (legal_all Z)).app (legal_all W)).map t
        exact (Scale.legal_sub.map ((Scale.legal_mul.map (legal_all c).plot).app x)).app
          ((Scale.legal_mul.map (legal_all d).plot).app y)))
  refine ⟨t (std ()),(t (std ())).property.1,(t (std ())).property.2,
    tail_change_le_weights X Y Z W hab hc hd (fun s hs hb=> ?_)⟩
  rw [← sub_le_iff_le_add']
  exact h (std ()) ⟨s,hs,hb⟩
theorem exists_tail_sq_le_weights {a b c d:g.R}
    (hab:a≤b) (ha:X.tail Y a=0) (hc:0≤c) (hd:0≤d) :
    ∃ t,a≤t∧t≤b ∧
      c*X.tail Y b^2 ≤
        d*Z.tail W b^2+2*(b-a)*(c*X.owe Y t-d*Z.owe W t):=by
  obtain ⟨t,l,u,e⟩ :=exists_tail_change_le_weights X Y Z W hab hc hd
  rw [ha] at e
  exact ⟨t,l,u,by linarith only [e,mul_nonneg hd (sq_nonneg (Z.tail W a))]⟩
theorem tail_sq_le_of_owe_le_mul {c:g.R} (hc:0≤c) (b:g.R)
    (h: ∀ t,t≤b→X.owe Y t≤c*Z.owe W t) :
    X.tail Y b^2≤c*Z.tail W b^2:=by
  obtain ⟨r,_,hr⟩ :=X.exists_box
  obtain ⟨s,_,hs⟩ :=Y.exists_box
  let a:=min b (-r-s)
  have le:a≤b:=min_le_left ..
  obtain ⟨t,_,ht,p⟩ :=exists_tail_sq_le_weights X Y Z W le
    (hr.tail_zero hs (by linarith only [show a≤ -r-s from min_le_right ..])) zero_le_one hc
  linarith only [p,mul_le_mul_of_nonneg_left (h t ht) (sub_nonneg.mpr le)]
theorem d_sq_le_of_owe_le_mul {c:g.R} (hc:0≤c)
    (h: ∀ t,t≤0→X.owe Y t≤c*Z.owe W t)
    (k: ∀ t,t≤0→Y.owe X t≤c*W.owe Z t) :
    X.d Y^2≤c*Z.d W^2:=by
  have l:=X.tail_sum Y 0
  have u:=Z.tail_sum W 0
  simp only [neg_zero,shift_zero] at l u
  rw [← l,← u,mul_add]
  exact add_le_add (tail_sq_le_of_owe_le_mul X Y Z W hc 0 h)
    (tail_sq_le_of_owe_le_mul Y X W Z hc 0 k)
theorem exists_d_sq_le_weights {b c d:g.R} (hb:0≤b)
    (hx:X.box b) (hy:Y.box b) (hc:0≤c) (hd:0≤d) :
    ∃ t u, -(2*b)≤t∧t≤0∧ -(2*b)≤u∧u≤0 ∧
      c*X.d Y^2≤d*Z.d W^2 +
        4*b*((c*X.owe Y t-d*Z.owe W t)+(c*Y.owe X u-d*W.owe Z u)):=by
  have ha: -(2*b)≤0:=by linarith only [hb]
  obtain ⟨t,t₁,t₂,h⟩ :=exists_tail_sq_le_weights X Y Z W ha
    (hx.tail_zero hy (by linarith)) hc hd
  obtain ⟨u,u₁,u₂,k⟩ :=exists_tail_sq_le_weights Y X W Z ha
    (hy.tail_zero hx (by linarith)) hc hd
  refine ⟨t,u,t₁,t₂,u₁,u₂,?_⟩
  have l:=X.tail_sum Y 0
  have r:=Z.tail_sum W 0
  simp only [neg_zero,shift_zero] at l r
  rw [← l,← r]
  linear_combination h+k
end Arena.Pt
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.ND
section
noncomputable section
namespace HX.Obj
open Growth NSA Arena
open scoped Classical
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
namespace Flag
variable (X Y Z W:V.Flag)
variable (a b:G.R)
theorem nnorm_nonneg:0≤X.nnorm:=
  Pt.norm_nonneg X.unitPt
theorem nd_nonneg:0≤X.nd Y:=
  Pt.d_nonneg X.unitPt Y.unitPt
theorem nd₁_nonneg:0≤X.nd₁ Y:=
  Pt.d₁_nonneg X.unitPt Y.unitPt
theorem nowe_nonneg:0≤X.nowe Y a:=
  Pt.owe_nonneg X.unitPt Y.unitPt a
theorem ntail_nonneg:0≤X.ntail Y a:=
  Pt.tail_nonneg X.unitPt Y.unitPt a
theorem nd_self:X.nd X=0:=
  Pt.d_self X.unitPt
theorem nd_comm:X.nd Y=Y.nd X:=
  Pt.d_comm X.unitPt Y.unitPt
theorem nd₁_self:X.nd₁ X=0:=
  Pt.d₁_self X.unitPt
theorem nd₁_comm:X.nd₁ Y=Y.nd₁ X:=
  Pt.d₁_comm X.unitPt Y.unitPt
theorem nd_sq_npair:X.nd Y^2=X.npair X+Y.npair Y-2*X.npair Y:=
  Pt.d_sq_pair X.unitPt Y.unitPt
theorem npair_self:X.npair X=X.nnorm^2:=
  Pt.pair_self X.unitPt
theorem npair_comm:X.npair Y=Y.npair X:=
  Pt.pair_comm X.unitPt Y.unitPt
theorem nd_le:X.nd Y≤X.nnorm+Y.nnorm:=
  Pt.d_le X.unitPt Y.unitPt
theorem nd_triangle:X.nd Z≤X.nd Y+Y.nd Z:=
  Pt.d_triangle X.unitPt Y.unitPt Z.unitPt
theorem nd₁_triangle:X.nd₁ Z≤X.nd₁ Y+Y.nd₁ Z:=
  Pt.d₁_triangle X.unitPt Y.unitPt Z.unitPt
theorem abs_nd_sub: |X.nd Z-Y.nd Z| ≤X.nd Y:=
  Pt.abs_d_sub X.unitPt Y.unitPt Z.unitPt
theorem abs_nd_sub_pair: |X.nd Z-Y.nd W| ≤X.nd Y+Z.nd W:=
  Pt.abs_d_sub_pair X.unitPt Y.unitPt Z.unitPt W.unitPt
theorem abs_nnorm_sub: |X.nnorm-Y.nnorm| ≤X.nd Y:=
  Pt.abs_norm_sub X.unitPt Y.unitPt
theorem abs_ntr_sub_le_nd₁: |X.ntr-Y.ntr| ≤X.nd₁ Y:=
  Pt.abs_tr_sub_le_d₁ X.unitPt Y.unitPt
theorem abs_npair: |X.npair Y| ≤X.nnorm*Y.nnorm:=
  Pt.abs_pair X.unitPt Y.unitPt
theorem abs_npair_sub: |X.npair Z-Y.npair Z| ≤X.nd Y*Z.nnorm:=
  Pt.abs_pair_sub X.unitPt Y.unitPt Z.unitPt
theorem abs_npair_diff: |X.npair Z+Y.npair W-X.npair W-Y.npair Z| ≤X.nd Y*Z.nd W:=
  Pt.abs_pair_diff X.unitPt Y.unitPt Z.unitPt W.unitPt
theorem abs_nowe_sub: |X.nowe Y a-Z.nowe W a| ≤X.nd₁ Z+Y.nd₁ W:=
  Pt.abs_owe_sub X.unitPt Y.unitPt Z.unitPt W.unitPt a
theorem abs_ntail_sub: |X.ntail Y a-Z.ntail W a| ≤X.nd Z+Y.nd W:=
  Pt.abs_tail_sub X.unitPt Y.unitPt Z.unitPt W.unitPt a
theorem nowe_lipschitz_one_side:X.nowe Y a≤Z.nowe W a+(X.nowe Z 0+W.nowe Y 0):=
  Pt.owe_lipschitz_one_side X.unitPt Y.unitPt Z.unitPt W.unitPt a
theorem ntail_lipschitz_one_side:X.ntail Y a≤Z.ntail W a+(X.ntail Z 0+W.ntail Y 0):=
  Pt.tail_lipschitz_one_side X.unitPt Y.unitPt Z.unitPt W.unitPt a
theorem nowe_triangle:X.nowe Z (a+b)≤X.nowe Y a+Y.nowe Z b:=
  Pt.owe_triangle X.unitPt Y.unitPt Z.unitPt a b
theorem ntail_triangle:X.ntail Z (a+b)≤X.ntail Y a+Y.ntail Z b:=
  Pt.tail_triangle X.unitPt Y.unitPt Z.unitPt a b
theorem nowe_le_nd₁:X.nowe Y 0≤X.nd₁ Y:=
  Pt.owe_le_d₁ X.unitPt Y.unitPt
theorem ntail_le_nd:X.ntail Y 0≤X.nd Y:=
  Pt.tail_le_d X.unitPt Y.unitPt
theorem nd₁_le_nd:X.nd₁ Y≤X.nd Y:=by
  apply (X.unitPt.d₁_le_d Y.unitPt).trans
  apply mul_le_of_le_one_right (X.nd_nonneg Y)
  have e:=V.unitView.mass.sqrt_props
  have h:=max_le V.mass_unitView_le (zero_le_one:(0:G.R)≤1)
  nlinarith only [e.2,h]
theorem nd₁_eq_nowe:X.nd₁ Y=X.nowe Y 0+Y.nowe X 0:=rfl
theorem nd_sq_eq_ntail:(X.nd Y)^2=(X.ntail Y 0)^2+(Y.ntail X 0)^2:=by
  simpa only [Pt.shift_zero,neg_zero] using (X.unitPt.tail_sum Y.unitPt 0).symm
theorem ntr_zero:(0:V.Flag).ntr=0:=by rw [ntr,unitPt_zero,Pt.tr_zero]
theorem abs_ntr_le: |X.ntr| ≤X.nnorm:=by
  simpa only [ntr_zero,sub_zero,nd_zero] using
    (X.abs_ntr_sub_le_nd₁ 0).trans (X.nd₁_le_nd 0)
variable {r s:(Hy ℝ)}
theorem nowe_shift (m:G.Mod r):(X.shift r m).nowe Y a=X.nowe Y (a+G.res r):=by
  rw [nowe,unitPt_shift,Pt.owe_shift]
theorem ntail_shift (m:G.Mod r):(X.shift r m).ntail Y a=X.ntail Y (a+G.res r):=by
  rw [ntail,unitPt_shift,Pt.tail_shift]
variable {X Y}
theorem box.nd_sq (hx:X.box r) (hy:Y.box s) (m:G.Mod r) (n:G.Mod s) :
    X.nd Y^2≤(G.res r+G.res s)*X.nd₁ Y:=
  (hx.unitPt m).d_sq_le (hy.unitPt n)
theorem box.nnorm (hx:X.box r) (m:G.Mod r) (hr:0≤r) :
    X.nnorm≤G.res r:=by
  have:0≤G.res r:=by
    rw [← Scale.res_zero (G:=G)]
    apply (Scale.res_le_iff G.mod_zero m).mpr
    change G.Tiny (max (0-r) 0)
    rw [max_eq_right (sub_nonpos.mpr hr)]
    exact G.tiny_zero
  unfold HX.Obj.Flag.nnorm
  have h:=mul_le_of_le_one_right (sq_nonneg (G.res r)) V.mass_unitView_le
  nlinarith only [(hx.unitPt m).norm_sq,h,this]
theorem Fits.nnorm (hx:X.Fits g):g.Mod X.nnorm.val:=by
  by_cases h:g≤G
  · obtain ⟨r,hr,m,b⟩ :=hx.bound
    have:=b.nnorm (m.mono h) hr
    exact D37.md (B35.resMod h m) X.nnorm_nonneg this
  · exact X.nnorm.mod.mono (le_of_not_ge h)
namespace Fits
theorem ntr (hx:X.Fits g):g.Mod X.ntr.val:=by
  exact D37.ma hx.nnorm X.abs_ntr_le
theorem nd (hx:X.Fits g) (hy:Y.Fits g):g.Mod (X.nd Y).val:=by
  exact D37.md (by rw [Scale.R.val_add];exact hx.nnorm.add hy.nnorm) (X.nd_nonneg Y) (X.nd_le Y)
theorem npair (hx:X.Fits g) (hy:Y.Fits g):g.Mod (X.npair Y).val:=by
  exact D37.ma (by rw [Scale.R.val_mul];exact hx.nnorm.mul hy.nnorm) (X.abs_npair Y)
theorem nd₁ (hx:X.Fits g) (hy:Y.Fits g):g.Mod (X.nd₁ Y).val:=by
  exact D37.md (hx.nd hy) (X.nd₁_nonneg Y) (X.nd₁_le_nd Y)
variable {a}
theorem nowe (hx:X.Fits g) (hy:Y.Fits g) (ma:g.Mod a.val):g.Mod (X.nowe Y a).val:=by
  let Z:=X.shift a.val a.mod
  have h:Z.Fits g:=hx.shift ma
  have e:=X.nowe_shift Y 0 a.mod
  rw [zero_add,Scale.res_val] at e
  rw [←e]
  change g.Mod (Z.nowe Y 0).val
  exact D37.md (h.nd₁ hy) (Z.nowe_nonneg Y 0) (Z.nowe_le_nd₁ Y)
theorem ntail (hx:X.Fits g) (hy:Y.Fits g) (ma:g.Mod a.val):g.Mod (X.ntail Y a).val:=by
  let Z:=X.shift a.val a.mod
  have h:Z.Fits g:=hx.shift ma
  have e:=X.ntail_shift Y 0 a.mod
  rw [zero_add,Scale.res_val] at e
  rw [←e]; change g.Mod (Z.ntail Y 0).val
  exact D37.md (h.nd hy) (Z.ntail_nonneg Y 0) (Z.ntail_le_nd Y)
theorem tiny_nd_iff (hx:X.Fits g) (hy:Y.Fits g) :
    g.Tiny (X.nd Y).val↔g.Tiny (X.nd₁ Y).val:=by
  refine ⟨fun h=>D37.td h (X.nd₁_nonneg Y) (X.nd₁_le_nd Y),fun h=> ?_⟩
  have xm:X.Fits (min g G):=by rcases min_choice g G with e|e <;> rw [e]; exact hx; exact fits_same X
  have ym:Y.Fits (min g G):=by rcases min_choice g G with e|e <;> rw [e]; exact hy; exact fits_same Y
  obtain ⟨r, -,m,bx,by'⟩ :=xm.both ym
  have n:=m.mono (min_le_right ..)
  have j:=B35.resMod (min_le_right ..) m
  have t:=Scale.Tiny.mul_mod h ((j.add j).mono (min_le_left ..))
  have e:=Scale.R.val_le.mpr (bx.nd_sq by' n n)
  rw [Scale.R.val_pow,Scale.R.val_mul,Scale.R.val_add,mul_comm] at e
  exact D37.sq (Grow.trans_much (K36.rise (sq_nonneg _) e) t)
end Fits
section
variable {κD:HX.Sig G} {D:HX G κD} {U:D.Obj} {a} {X' Y':U.Flag} {c d:G.R}
theorem ntail_sq_le_approx (hg:g≤G) (hx:X.Fits g) (hy:Y.Fits g) (ma:g.Mod a.val)
    (hc:0≤c) (hd:0≤d)
    (h: ∀ t:G.R,g.Mod t.val→t≤a →
      leq37 (G.res g.v) (c*X.nowe Y t) (d*X'.nowe Y' t)) :
    leq37 (G.res g.v) (c*(X.ntail Y a)^2) (d*(X'.ntail Y' a)^2):=by
  obtain ⟨r, -,m,bx,by'⟩ :=hx.both hy
  let b:=min a (-(2*G.res r))
  have mb:g.Mod b.val:=by
    unfold b
    rw [Scale.R.val_min,Scale.R.val_neg,Scale.R.val_mul,Scale.R.val_ofNat]
    exact ma.min ((B35.twoMod _).mul (B35.resMod hg m)).neg
  have e:X.ntail Y b=0:=
    (bx.unitPt (m.mono hg)).tail_zero (by'.unitPt (m.mono hg))
      (by linarith only [show b≤ -(2*G.res r) from min_le_right ..])
  obtain ⟨t,lo,hi,k⟩ :=X.unitPt.exists_tail_sq_le_weights Y.unitPt X'.unitPt Y'.unitPt
    (min_le_left a _) e hc hd
  change c*(X.ntail Y a)^2≤d*(X'.ntail Y' a)^2 +
    2*(a-b)*(c*X.nowe Y t-d*X'.nowe Y' t) at k
  change b≤t at lo
  have ht:=h t (D37.mid mb ma lo hi) hi
  exact D37.mul hg (z:=2*(a-b))
    (by rw [Scale.R.val_mul,Scale.R.val_ofNat,Scale.R.val_sub];exact (B35.twoMod _).mul (ma.sub mb))
    (mul_nonneg zero_le_two (sub_nonneg.mpr (lo.trans hi))) ht k
theorem unsquare_ale {x y s:G.R} (h:leq37 (s) (x^2) (y^2)) (hy:0≤y):leq37 (s) (x) (y):=by
  by_cases e:x≤y
  · exact le31 e
  have f:(x-y)^2≤x^2-y^2:=by nlinarith only [mul_le_mul_of_nonneg_left (lt_of_not_ge e).le hy]
  have u:much37 s ((x-y)^2) 1:=
    Grow.trans_much (Grow.of_abs_le (by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact f.trans ((le_max_left ..).trans (le_abs_self _)))) h
  unfold leq37
  rw [show max (x-y) 0=x-y from max_eq_left (sub_nonneg.mpr (le_of_not_ge e))]
  exact D37.sq u
theorem ntail_le_approx (hg:g≤G) (hx:X.Fits g) (hy:Y.Fits g) (ma:g.Mod a.val)
    (h: ∀ t:G.R,g.Mod t.val→t≤a →
      leq37 (G.res g.v) (X.nowe Y t) (X'.nowe Y' t)) :
    leq37 (G.res g.v) (X.ntail Y a) (X'.ntail Y' a):=by
  have k:=ntail_sq_le_approx (X':=X') (Y':=Y') hg hx hy ma zero_le_one zero_le_one
    (by simpa only [one_mul])
  simp only [one_mul] at k
  exact unsquare_ale k (X'.ntail_nonneg Y' a)
theorem nd_sq_le_approx (hg:g≤G) (hx:X.Fits g) (hy:Y.Fits g)
    (hc:0≤c) (hd:0≤d)
    (h: ∀ t:G.R,g.Mod t.val→t≤0 →
      leq37 (G.res g.v) (c*X.nowe Y t) (d*X'.nowe Y' t))
    (k: ∀ t:G.R,g.Mod t.val→t≤0 →
      leq37 (G.res g.v) (c*Y.nowe X t) (d*Y'.nowe X' t)) :
    leq37 (G.res g.v) (c*(X.nd Y)^2) (d*(X'.nd Y')^2):=by
  have mz:g.Mod (0:G.R).val:=by rw [Scale.R.val_zero];exact g.mod_zero
  rw [nd_sq_eq_ntail,nd_sq_eq_ntail,mul_add,mul_add]
  exact D37.add (ntail_sq_le_approx hg hx hy mz hc hd h) (ntail_sq_le_approx hg hy hx mz hc hd k)
theorem nd_le_approx (hg:g≤G) (hx:X.Fits g) (hy:Y.Fits g)
    (h: ∀ t:G.R,g.Mod t.val→t≤0 →
      leq37 (G.res g.v) (X.nowe Y t) (X'.nowe Y' t))
    (k: ∀ t:G.R,g.Mod t.val→t≤0 →
      leq37 (G.res g.v) (Y.nowe X t) (Y'.nowe X' t)) :
    leq37 (G.res g.v) (X.nd Y) (X'.nd Y'):=by
  refine unsquare_ale ?_ (X'.nd_nonneg Y')
  simpa only [one_mul] using nd_sq_le_approx (X':=X') (Y':=Y') hg hx hy zero_le_one zero_le_one
    (by simpa only [one_mul] using h) (by simpa only [one_mul] using k)
end
end Flag
namespace Iso
variable {W:C.Obj} (u:HX.Obj.Iso V W)(X Y:V.Flag)(a:G.R)
include u
theorem volumeUnit_eq:V.volumeUnit=W.volumeUnit:=by
  unfold volumeUnit
  rw [u.dim_eq]
theorem npair_move:(u.move X).npair (u.move Y)=X.npair Y:=by
  rw [Flag.npair_eq,Flag.npair_eq,u.volumeUnit_eq,u.pair_move]
theorem nowe_move:(u.move X).nowe (u.move Y) a=X.nowe Y a:=by
  rw [Flag.nowe_eq,Flag.nowe_eq,Flag.owe_eq_val,Flag.owe_eq_val, ← u.move_shift,
    u.over_move,u.volumeUnit_eq]
theorem nd_move:(u.move X).nd (u.move Y)=X.nd Y:=by
  apply (sq_eq_sq₀ ((u.move X).nd_nonneg _) (X.nd_nonneg _)).mp
  simp only [Flag.nd_sq_npair,u.npair_move]
theorem nd₁_move:(u.move X).nd₁ (u.move Y)=X.nd₁ Y:=by
  simp only [Flag.nd₁_eq_nowe,u.nowe_move]
theorem ntr_move:(u.move X).ntr=X.ntr:=by
  rw [Flag.ntr_eq,Flag.ntr_eq,u.tr_move,u.volumeUnit_eq]
theorem nnorm_move:(u.move X).nnorm=X.nnorm:=by
  simpa only [u.move_zero,Flag.nd_zero] using u.nd_move X 0
end Iso
end HX.Obj
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Carrier
section
noncomputable section
namespace SQ
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees
namespace Setup
variable {z:Station} (k:Setup z)
abbrev space:=z.X k.B
abbrev globalSec:=z.sec k.B.mu
abbrev sky:=z.slot k.B k.B.mu .canon
abbrev Fixed (Z:k.space.Sub):Prop:=z.ScalarStable k.B k.J Z
abbrev skin (s:Slot):=z.slot s 0 k.coat
def Paid (s:Slot) (U:(z.X s).Sub):Prop:=
  k.f.Mod ((k.body s 0).d U)
abbrev scope (s:Slot):(k.port s).Sensor (SlotHot z k.B .canon):=
  k.hi s
def scan (s:Slot) (Z:k.space.Sub):(k.screen s).Sub:=
  (k.port s).read k.sky (k.scope s) Z
structure Depicts (s:Slot) (Z:k.space.Sub) (U:(z.X s).Sub):Prop where
  fixed:k.Fixed Z
  paid:k.Paid s U
  gap:k.f.Tiny (((k.scan s Z).delta (k.read s U)).val/k.B.mu)
def command (s:Slot) (A:z.mat):HX.Hom (k.screen s) (k.screen s):=
  Hom.block (fun i=>k.act s i A)
theorem legal_skin:Legal k.skin:=
  legal_fun fun _ _ a=>((z.legal_slot.map a).app (legal_all (0:Hy ℝ)).plot).app (legal_all k.coat).plot
theorem legal_scope:Legal k.scope:=
  k.legal_hi
theorem legal_scan:Legal k.scan:=
  legal_fun fun _ _ a=>plot_fun fun _ r _ u=>by
    have i:=((Sub.legal_pi (C:=z.H)).app (legal_all k.Rix)).app (legal_all (inferInstance:z.G.Small k.Rix))
    have x:=a.r7 r
    refine ((i.map (k.legal_node.map x))).app (plot_fun fun _ t _ b=> ?_)
    have p:Legal k.prime:=by
      refine legal_fun fun _ _ hi=> ?_
      unfold prime Correction.prime ival
      apply Transfer.Prog.plot_read
      apply Transfer.Prog.plot_push _ _ _ hi
      exact (legal_all _).plot
    have y:=((z.legal_Y.map (legal_all k.B).plot).app (p.map b)).app (legal_all Mode.canon).plot
    refine (((Hom.legal_image.map y).app ((k.legal_node.map (x.r7 t)).app b)).app
      ((k.legal_hi.map (x.r7 t)).app b)).app ?_
    have e (i:k.Rix):k.sky.red (k.corr.prime i)=z.paint k.B (k.prime i) .canon:=
      z.slot_red (M:=.canon) k.live_B (k.has i) k.B.mu z.valid_canon
    simp only [e]
    exact (((z.legal_paint.map (legal_all k.B).plot).app (p.map b)).app (legal_all Mode.canon).plot).app (u.r7 t)
theorem legal_command:Legal k.command:=
  legal_fun fun _ _ a=>plot_fun fun _ r _ b=>by
    have x:=a.r7 r
    have n:=k.legal_node.map x
    have p:=((Hom.legal_block (C:=z.H)).app (legal_all k.Rix)).app (legal_all (inferInstance:z.G.Small k.Rix))
    exact ((p.map n).app n).app (plot_fun fun _ t _ i=>((k.legal_act.map (x.r7 t)).app i).app (b.r7 t))
structure Carrier (s:Slot):Prop where
  wheel: ∃ w:Correction.Wheel (k.port s), ∀ d,(w.turn d).hom=k.spin s d
  command_scalar {x:z.k.K} (h:NF.Whole x) {l:Scale} (gl:k.g≤l) (lg:l≤z.G)
    (M:(k.screen s).Sub)
    (low: ∀ d,l.Tiny (((k.spin s d).image M).leak M)) :
    l.Tiny (((k.command s (z.scalar x)).image M).leak M)
  read_top:k.read s ⊤ = ⊤
  invariant {U} (h:k.Paid s U) {x:z.k.K} (hx:k.W.Mod (z.price (z.scalar x))) :
    HX.LeAt (NSA.Scale.eye k.f _) ((z.ver s (z.scalar x)).image U) U
  read_dim {U} (h:k.Paid s U) :
    aeq37 (k.f.v) ((k.read s U).dim.val/k.B.mu) ((z.rad s).hl s U)
  cost_gap {U} (h:k.Paid s U) :
    k.f.Mod (k.cost s U-k.corr.c*(k.read s U).dim)
  scan_top:k.scan s ⊤ = ⊤
  scan_dim {Z} (h:k.Fixed Z) :
    aeq37 (k.T.v) ((k.scan s Z).dim.val) (Z.dim.val*s.nu)
  scan_spin {Z} (h:k.Fixed Z) (d) :
    HX.LeAt (NSA.Scale.eye k.T _) ((k.spin s d).image (k.scan s Z)) (k.scan s Z)
  density {Z U} (hu:k.Depicts s Z U) {x y} (c:s.Cell x y) :
    (aeq37 (k.f.v) (((z.rad s).dimMass U x y).val) ((Z.dim.val/k.B.mu)*s.muOn x y)) ∧
    (aeq37 (k.f.v) (((z.rad s).hlMass s U x y).val) ((Z.dim.val/k.B.mu)*s.nuOn x y))
end Setup
class Soundness:Prop extends Passage where
  carrier {z:Station} (k:Setup z) {s:Slot} (hs:s.Good k.f):k.Carrier s
end SQ
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Wide
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
variable {z:Station} (k:Setup z)
open scoped Square.CastFees
abbrev len:=k.B.mu
theorem len_bounds:k.T.v≤k.len∧k.len≤k.T.v+ k.W.v:=by
  rw [len,k.B_mu]; exact k.span_bounds
theorem len_eq:k.len=k.m*k.W.v:=k.B_mu
theorem ft37:k.f≤k.T:=k.gaps_f.2.2.1.le
theorem tj37:k.T≤k.J:=k.gaps_J.2.2.1.le
theorem ju37:k.J≤z.u:=(k.gaps_J.2.2.2.1.trans k.gaps_J.2.2.2.2).le
theorem tr37:k.T≤z.r:=k.gaps_T.2.2.le.trans z.ur35
theorem tg37:k.T≤z.G:=k.gaps_T.2.2.le.trans z.ug35
theorem fu37:k.f≤z.u:=k.ft37.trans k.gaps_T.2.2.le
theorem fp37:0<k.len:=(zero_lt_two.trans_le k.T.two_le).trans_le k.len_bounds.1
theorem fl37:k.f.Tiny k.len⁻¹:=
  B35.bigInv (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.trans_grow
    (Scale.lt_def.mp k.gaps_f.2.2.1) (K36.rise (zero_le_two.trans k.T.two_le) k.len_bounds.1))
theorem lm37:k.T.Mod k.len:=
  B35.down ((Scale.le_def.mp (le_refl k.T)).add (Scale.le_def.mp k.gaps_W.2.2.2.1.le))
    k.fp37.le k.len_bounds.2
theorem size_B:k.B.Mod z.u:=Slot.later35 k.good_B.1 k.gaps_R.2.2.2.le
theorem tiny_B_nu:k.J.Tiny k.B.nu:=
  by
  have a:=(B35.bigInv (Scale.lt_def.mp k.gaps_J.2.2.2.1)).mul_mod (k.lm37.mono k.tj37)
  exact Grow.trans_much (K36.rise k.B.nu_pos.le
    (k.B.nu_bounds.2.trans (by rw [Slot.a,k.B_a,div_eq_mul_inv,mul_comm]))) a
set_option maxHeartbeats 950000 in
theorem tiny_B_tax:k.J.Tiny (z.tax k.B):=by
  have j:k.J.Mod k.J.v:=Scale.le_def.mp le_rfl
  have a:k.J.Mod k.band.ell⁻¹:=B35.down ((B35.twoMod _).mul j)
    (inv_pos.mpr k.band.ell_pos).le ((inv_le_comm₀ k.band.ell_pos
      (mul_pos zero_lt_two (zero_lt_two.trans_le k.J.two_le))).mpr (by simpa only [one_div] using k.band_ell.1))
  have b:k.J.Mod k.B.t:=by rw [k.B_t,← k.B_mu,div_eq_mul_inv];exact (k.lm37.mono k.tj37).mul a
  have d:=(B35.bigInv (Scale.lt_def.mp k.gaps_J.2.2.2.1)).mul_mod (b.mul (b.mul (B35.twoMod _)))
  apply Grow.trans_much (Grow.weaken (z.tax_std k.B))
  apply Grow.trans_much (K36.rise k.B.self_pos.le k.B.self_bounds.2)
  rw [Slot.a,k.B_a,div_eq_mul_inv,← mul_assoc,mul_comm]
  exact d
theorem dim_space:k.space.dim=z.G.res k.len:=
  z.dim_X k.live_B
theorem globalSec_vol:k.globalSec.vol=0:=z.sec_vol _
theorem globalSec_upper (Z):k.globalSec.d Z≤0:=z.sec_upper _
theorem globalSec_sky:k.globalSec.Budget k.J k.sky (Hom.id _) 0:=by
  have t:=z.slot_ev k.size_B k.live_B.mu (y:=k.B.mu) (Slot.mu35 k.size_B) (B35.le le_rfl)
  rw [z.ev_self k.live_B] at t
  exact t.coarsen k.ju37
theorem sky_globalSec:k.sky.Budget k.J k.globalSec (Hom.id _) 0:=
  ((z.slot_critical k.size_B).coarsen k.ju37).relax (B35.bound k.tiny_B_tax (sub_zero _).le)
theorem sky_d (Z:k.space.Sub):aeq37 (k.J.v) (k.sky.d Z) (k.globalSec.d Z):=by
  exact B36.anti (by simpa using k.sky_globalSec.change Z) (by simpa using k.globalSec_sky.change Z)
theorem sky_upper (Z):leq37 (k.J.v) (k.sky.d Z) (0):=by
  exact B35.seq (B35.left le_rfl (k.sky_d Z)) (B35.le (by simpa using Scale.R.val_le.mpr (k.globalSec_upper Z)))
theorem sky_vol:k.J.Tiny k.sky.vol:=by
  have t:=k.sky_d ⊤
  rw [Bundle.d_top,Bundle.d_top,k.globalSec_vol] at t
  simpa only [Scale.R.val_zero,sub_zero] using (show k.J.Tiny (_-_) from t)
end SQ.Setup
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Optics
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees HX.Sizes
variable {z:Station} (k:Setup z){s:Slot}
variable {U V:(z.X s).Sub} {X Y:k.space.Sub}
theorem scan_mono (s):Monotone (k.scan s):=(k.port s).read_mono k.sky (k.scope s) (k.legal_scope.app (legal_all s))
@[simp] theorem scan_bot (s):k.scan s ⊥ = ⊥ :=
  (k.port s).read_bot k.sky (k.scope s)
theorem read_mono (hs:z.Live s):Monotone (k.read s):=by
  intro A B h
  rw [← k.read_slot hs 0 k.ready_coat, ← k.read_slot hs 0 k.ready_coat]
  exact (k.port s).read_mono _ (k.eye s k.coat) ((k.legal_eye.app (legal_all s)).app (legal_all k.coat)) h
theorem read_bot (hs:z.Live s):k.read s ⊥ = ⊥ :=by
  rw [← k.read_slot hs 0 k.ready_coat,Correction.Port.read_bot]
theorem paid_bot (s):k.Paid s ⊥ :=by rw [Paid,Bundle.d_bot];simpa using k.f.mod_zero
theorem depict_bot (hs:z.Live s):k.Depicts s ⊥ ⊥ :=
  ⟨ScalarStableFor.bot,k.paid_bot s,by rw [scan_bot,read_bot _ hs];simpa [Sub.delta] using k.f.tiny_zero⟩
theorem Depicts.gap_len {k:Setup z} {Z} (h:k.Depicts s Z U) :
    k.f.Tiny (((k.scan s Z).delta (k.read s U)).val/k.len):=
  h.gap
variable [Soundness]
theorem car (hs:s.Good k.f):k.Carrier s:=Soundness.carrier k hs
variable (hs:s.Good k.f)
include hs
theorem mod_body_pos (A):k.f.Mod (max 0 ((k.body s 0).d A:(Hy ℝ))):=by
  have t:=k.body_upper hs k.f.mod_zero A
  simp only [max_self,zero_mul,add_zero] at t
  apply B35.bounded k.f.mod_zero ((k.modTax35 hs.1).max k.f.mod_zero) (B35.le (le_max_left ..))
  rcases max_choice 0 ((k.body s 0).d A:Hy ℝ) with u|u <;> rw [u]
  · exact B35.le (le_max_right ..)
  exact B35.seq t (B35.le (le_max_left ..))
theorem paid_top:k.Paid s ⊤ :=by
  rw [Paid,Bundle.d_top]
  exact B35.approx (k.body_vol hs k.f.mod_zero) (k.mod_base_vol hs k.f.mod_zero)
theorem scan_top:k.scan s ⊤ = ⊤ :=(k.car hs).scan_top
theorem read_top:k.read s ⊤ = ⊤ :=(k.car hs).read_top
theorem depict_top:k.Depicts s ⊤ ⊤ :=
  ⟨ScalarStableFor.top,k.paid_top hs,by rw [scan_top _ hs,read_top _ hs];simpa [Sub.delta] using k.f.tiny_zero⟩
theorem scan_dim (hx:k.Fixed X) :
    aeq37 (k.T.v) ((k.scan s X).dim.val) (X.dim.val*s.nu):=
  (k.car hs).scan_dim hx
theorem dim_screen:aeq37 (k.T.v) ((k.screen s).dim.val) (k.len*s.nu):=by
  have t:=k.scan_dim hs ScalarStableFor.top
  rw [scan_top _ hs,Sub.dim_top,Sub.dim_top] at t
  rw [k.dim_space] at t
  have v:=(Scale.Tiny.mono (Scale.res_approx (k.lm37.mono k.tg37)) k.tg37).mul_mod
    ((Slot.nu35 hs.1).mono k.ft37)
  rw [sub_mul] at v
  exact B35.addBudget t (D37.flip v)
theorem mod_screen:k.T.Mod (k.screen s).dim:=by
  exact B35.approx (k.dim_screen hs) (k.lm37.mul ((Slot.nu35 hs.1).mono k.ft37))
theorem scan_leak (hx:k.Fixed X) (hy:k.Fixed Y) :
    leq37 (k.T.v) ((k.scan s X).leak (k.scan s Y)) ((X.leak Y).val*s.nu):=by
  have h:(k.scan s X).leak (k.scan s Y) ≤
      (k.scan s (X ⊔ Y)).dim-(k.scan s Y).dim:=
    (k.port s).leak_upper k.sky (k.scope s) X Y (k.legal_scope.app (legal_all s))
  have e:=Scale.R.val_le.mpr h
  rw [Scale.R.val_sub] at e
  rw [X.leak_eq,Scale.R.val_sub,sub_mul]
  exact B35.seq (B35.le e) (B35.left le_rfl (D37.minus (k.scan_dim hs (hx.sup hy)) (k.scan_dim hs hy)))
theorem scan_leak_back (hx:k.Fixed X) (hy:k.Fixed Y) :
    leq37 (k.T.v) ((X.leak Y).val*s.nu) (((k.scan s X).leak (k.scan s Y)).val-k.globalSec.d X-k.globalSec.d Y):=by
  by_cases h:k.T.Mod (k.sky.d X)∧k.T.Mod (k.sky.d Y)
  · have h:=(k.port s).leak_lower k.sky (k.scope s) X Y (h.1.mono k.tr37) (h.2.mono k.tr37) (k.legal_scope.app (legal_all s))
    unfold scan
    have d:=k.scan_dim hs (hx.sup hy)
    have e:=k.scan_dim hs hy
    unfold scan at d e
    rw [X.leak_eq,Scale.R.val_sub,sub_mul]
    have i:=B35.weaken k.tj37 (B35.plus (k.sky_upper (X ⊓ Y)) (k.sky_upper (X ⊔ Y)))
    have b:=B35.weaken k.tj37 (B35.plus (B35.right le_rfl (k.sky_d X)) (B35.right le_rfl (k.sky_d Y)))
    apply B35.seq (B35.right le_rfl (D37.minus d e))
    exact B35.seq (B35.weaken k.tr37 h) (B35.combine i b (by apply le_of_eq;abel))
  · apply B35.le
    by_contra! w
    have m:k.T.Mod X.dim.val:=D37.md (by rw [k.dim_space];exact B35.resMod k.tg37 k.lm37) X.dim_nonneg X.dim_le
    have n:=(D37.md m (X.leak_nonneg Y) (X.leak_le_dim Y)).mul ((Slot.nu35 hs.1).mono k.ft37)
    have u:=D37.lo ((k.scan s X).leak_nonneg (k.scan s Y))
    have p:=Scale.R.val_le.mpr (k.globalSec_upper X)
    have q:=Scale.R.val_le.mpr (k.globalSec_upper Y)
    rw [Scale.R.val_zero] at p q
    apply h
    constructor <;> apply B35.approx (B36.anti (B35.left k.tj37 (k.sky_d _)) (B35.right k.tj37 (k.sky_d _))) <;>
      exact B35.bounded n.neg k.T.mod_zero (B35.le (by linarith only [w,u,p,q])) (B35.le (by assumption))
variable {k}
theorem Paid.base (hu:k.Paid s U):k.f.Mod ((z.slot s 0 k.base).d U):=
  k.mod_of_body hs k.f.mod_zero hu
theorem Paid.stable (hu:k.Paid s U):z.Stable s k.f U:=
  k.body_stable hs k.f.mod_zero hu
theorem Paid.invariant (hu:k.Paid s U) {x:z.k.K}
    (hx:k.W.Mod (z.price (z.scalar x))) :
    HX.LeAt (NSA.Scale.eye k.f _) ((z.ver s (z.scalar x)).image U) U:=
  (k.car hs).invariant hu hx
theorem Paid.read_dim (hu:k.Paid s U) :
    aeq37 (k.f.v) ((k.read s U).dim.val/k.len) ((z.rad s).hl s U):=
  (k.car hs).read_dim hu
theorem Paid.sort (hu:k.Paid s U) (hv:k.Paid s V) :
    k.Paid s (U ⊓ V)∧k.Paid s (U ⊔ V):=by
  have e:=B35.weaken (k.ft37.trans (k.tr37.trans z.on_h.2.le)) ((k.body s 0).super U V)
  have m:=Scale.Mod.add hu hv
  constructor
  · have u:=k.mod_body_pos hs (U ⊔ V)
    exact B35.bounded (m.sub u) (k.mod_body_pos hs (U ⊓ V))
      (B35.move e (by linarith only [le_max_right (0:Hy ℝ) ((k.body s 0).d (U ⊔ V))])) (B35.le (le_max_right ..))
  have u:=k.mod_body_pos hs (U ⊓ V)
  exact B35.bounded (m.sub u) (k.mod_body_pos hs (U ⊔ V))
    (B35.move e (by linarith only [le_max_right (0:Hy ℝ) ((k.body s 0).d (U ⊓ V))])) (B35.le (le_max_right ..))
theorem Paid.inf (hu:k.Paid s U) (hv:k.Paid s V):k.Paid s (U ⊓ V):=
  (hu.sort hs hv).1
theorem Paid.sup (hu:k.Paid s U) (hv:k.Paid s V):k.Paid s (U ⊔ V):=
  (hu.sort hs hv).2
theorem Paid.read_leak (hu:k.Paid s U) (hv:k.Paid s V) :
    aeq37 (k.f.v) (((k.read s U).leak (k.read s V)).val/k.len) (((z.rad s).hl s (U ⊔ V)).val-(z.rad s).hl s V):=by
  have u:=(k.port s).leak_upper (z.slot s 0 k.base) (k.eye s k.base) U V ((k.legal_eye.app (legal_all s)).app (legal_all k.base))
  have l:=(k.port s).leak_lower (z.slot s 0 k.base) (k.eye s k.base) U V
    ((hu.base hs).mono (k.ft37.trans k.tr37)) ((hv.base hs).mono (k.ft37.trans k.tr37)) ((k.legal_eye.app (legal_all s)).app (legal_all k.base))
  have live:z.Live s:=z.live (Slot.later35 hs.1 k.fu37)
  simp only [k.read_slot live 0 k.ready_base] at u l
  have d:=hu.sup hs hv
  have v:=D37.minus (d.read_dim hs) (hv.read_dim hs)
  have r:=k.fl37.mul_mod ((((hu.inf hs hv).base hs).add (d.base hs)).sub (hu.base hs) |>.sub (hv.base hs))
  have w:=B36.scale (B35.weaken (k.ft37.trans k.tr37) l) (inv_pos.mpr k.fp37).le k.fl37.mod
  have j:=Scale.R.val_le.mpr u
  rw [Scale.R.val_sub] at j
  apply B35.addBudget _ v
  simp only [div_eq_mul_inv]
  apply B36.anti
  · apply B35.le
    linarith only [mul_le_mul_of_nonneg_right j (inv_pos.mpr k.fp37).le]
  exact B35.combine w (B35.bound r (b:=0) (sub_zero _).le) (by apply le_of_eq;ring)
end SQ.Setup
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.Portrait
section
noncomputable section
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees HX.Sizes
variable {z:Station} {k:Setup z} {s:Slot}
variable [Soundness]
variable {U V:(z.X s).Sub} {X Y:k.space.Sub}
namespace Depicts
variable (hs:s.Good k.f)
include hs
theorem density (hu:k.Depicts s X U) {x y} (c:s.Cell x y) :
    (aeq37 (k.f.v) (((z.rad s).dimMass U x y).val) ((X.dim.val/k.len)*s.muOn x y)) ∧
    (aeq37 (k.f.v) (((z.rad s).hlMass s U x y).val) ((X.dim.val/k.len)*s.nuOn x y)):=
  (k.car hs).density hu c
theorem dim (hu:k.Depicts s X U) :
    aeq37 (k.f.v) (U.dim.val/s.mu) (X.dim.val/k.len):=by
  have live:z.Live s:=z.live (Slot.later35 hs.1 k.fu37)
  have h:=(hu.density hs s.full).1
  rw [(z.rad_sized live).dimMass_full,s.muOn_full] at h
  exact D37.div h (Slot.miMu37 hs) s.mu_pos
theorem hl (hu:k.Depicts s X U) :
    aeq37 (k.f.v) (((z.rad s).hl s U).val/s.nu) (X.dim.val/k.len):=by
  have live:z.Live s:=z.live (Slot.later35 hs.1 k.fu37)
  have h:=(hu.density hs s.full).2
  rw [(z.rad_sized live).hlMass_full,s.nuOn_full] at h
  exact D37.div h (Slot.miNu37 hs) s.nu_pos
omit [Soundness] hs in
theorem scan_leak_gap (hu:k.Depicts s X U) (hv:k.Depicts s Y V) :
    aeq37 (k.f.v) (((k.scan s X).leak (k.scan s Y)).val/k.len) (((k.read s U).leak (k.read s V)).val/k.len):=by
  have u:=hu.gap_len
  have v:=hv.gap_len
  unfold Sub.delta at u v
  generalize k.scan s X=a,k.scan s Y=b,k.read s U=c,k.read s V=d at *
  rw [Scale.R.val_add] at u v
  have p:=a.leak_triangle c b
  have q:=c.leak_triangle d b
  have r:=c.leak_triangle a d
  have t:=a.leak_triangle b d
  simp only [← Scale.R.val_le,Scale.R.val_add] at p q r t
  have i:=D37.lo (a.leak_nonneg c)
  have j:=D37.lo (c.leak_nonneg a)
  have l:=D37.lo (b.leak_nonneg d)
  have m:=D37.lo (d.leak_nonneg b)
  apply B36.anti <;> apply B35.bound (u.add v) <;> rw [← sub_div,← add_div] <;>
    apply div_le_div_of_nonneg_right _ k.fp37.le <;> linarith only [p,q,r,t,i,j,l,m]
theorem hl_leak_eq (hu:k.Depicts s X U) (hv:k.Depicts s Y V) :
    aeq37 (k.f.v) ((((z.rad s).hl s (U ⊔ V)).val-(z.rad s).hl s V)) (((k.scan s X).leak (k.scan s Y)).val/k.len):=by
  exact D37.flip (B35.addBudget (hu.scan_leak_gap hv) (hu.paid.read_leak hs hv.paid))
theorem hl_leak (hu:k.Depicts s X U) (hv:k.Depicts s Y V) :
    leq37 (k.f.v) ((((z.rad s).hl s (U ⊔ V)).val-(z.rad s).hl s V)/s.nu) ((X.leak Y).val/k.len):=by
  have h:=D37.frac (B35.weaken k.ft37 (k.scan_leak hs hu.fixed hv.fixed)) k.fl37.mod k.fp37
  refine B35.seq (D37.frac (B35.seq (B35.left le_rfl (hu.hl_leak_eq hs hv)) h) (Slot.miNu37 hs) s.nu_pos) ?_
  exact B35.le (le_of_eq (by field_simp [s.nu_pos.ne',k.fp37.ne']))
set_option maxHeartbeats 950000 in
theorem hl_leak_back (hu:k.Depicts s X U) (hv:k.Depicts s Y V) :
    leq37 (k.f.v) ((X.leak Y).val/k.len*s.nu) ((((z.rad s).hl s (U ⊔ V)).val-(z.rad s).hl s V)
      - (k.globalSec.d X).val/k.len-(k.globalSec.d Y).val/k.len):=by
  have h:=D37.frac (B35.weaken k.ft37 (k.scan_leak_back hs hu.fixed hv.fixed)) k.fl37.mod k.fp37
  exact B35.combine h (B35.right le_rfl (hu.hl_leak_eq hs hv)) (by apply le_of_eq;ring)
set_option maxHeartbeats 950000 in
theorem leak (hu:k.Depicts s X U) (hv:k.Depicts s Y V) :
    leq37 (k.f.v) ((U.leak V).val/s.mu) (2*((X.leak Y).val/k.len)):=by
  have live:z.Live s:=z.live (Slot.later35 hs.1 k.fu37)
  have d:=(z.rad_sized live).hl_slope_lower live.inRange (le_sup_right (a:=U) (b:=V))
  rw [← Sub.leak_eq] at d
  have r:leq37 (k.f.v) ((U.leak V).val/s.b) ((((z.rad s).hl s (U ⊔ V)).val-(z.rad s).hl s V)):=by
    have u:=k.fu37.trans z.ug35
    have m:=Slot.mi36 hs.1 s.lt.le
    have a:=D37.md (x:=U.dim) (by rw [z.dim_X live];exact B35.resMod u (Slot.mu35 hs.1))
      U.dim_nonneg U.dim_le
    have e:=Scale.R.val_le.mpr d
    rw [Scale.R.val_mul,Scale.R.val_sub] at e
    have v:=D37.md a (U.leak_nonneg V) (U.leak_le_dim V)
    exact B35.bound ((Scale.Tiny.mono (Scale.res_approx (m.mono u)) u).mul_mod v)
      (by rw [div_eq_mul_inv];linarith only [e])
  have b:=s.rad37
  let x:=(X.leak Y).val/k.len
  have p:=div_nonneg (D37.lo (X.leak_nonneg Y)) k.fp37.le
  have h:=hu.hl_leak hs hv
  change leq37 (_) (_) (x) at h
  change leq37 (_) (_) (2*x)
  have v:leq37 (k.f.v) ((U.leak V).val) (s.b*(s.nu*x)):=D37.lift (B35.seq r (D37.lift h (Slot.nu35 hs.1) s.nu_pos)) (Slot.mb36 hs.1) s.b_pos
  exact B35.seq (D37.frac v (Slot.miMu37 hs) s.mu_pos) (B35.le
    ((div_le_iff₀ s.mu_pos).mpr (by
      rw [← mul_assoc,mul_right_comm 2]
      exact mul_le_mul_of_nonneg_right b p)))
theorem unique (hu:k.Depicts s X U) (hv:k.Depicts s X V) :
    HX.EqAt (NSA.Scale.eye k.f _) U V:=by
  have u:=hu.leak hs hv
  have v:=hv.leak hs hu
  rw [Sub.leak_self] at u v
  rw [EqAt,Sub.leAt_eye,Sub.leAt_eye]
  rw [Scale.R.val_zero,zero_div,mul_zero] at u v
  exact ⟨D37.tiny u (Slot.mu35 hs.1) s.mu_pos (D37.lo (U.leak_nonneg V)),
    D37.tiny v (Slot.mu35 hs.1) s.mu_pos (D37.lo (V.leak_nonneg U))⟩
end Depicts
end SQ.Setup
end
end
-- Unit OAI.NumberTheory.RankCircuits.SQ.VerBill
section
noncomputable section
namespace Square.Station
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical
open scoped Square.CastFees
variable (z:Station){s:Slot} {g:Scale}
structure ReadyVer (g:Scale) (A:z.mat):Prop where
  ok:z.OK A
  bound:g.Mod (z.ht A)
variable {z} {A:z.mat}
theorem ReadyVer.mod (h:z.ReadyVer g A):g.Mod (z.price A):=by
  exact B35.down h.bound (z.price_nonneg _) (z.price_le h.ok)
theorem ReadyVer.up (h:z.ReadyVer g A) {t:Scale} (le:g≤t) :
    z.ReadyVer t A:=⟨h.ok,h.bound.mono le⟩
variable (z) in
theorem clear_ver (h:g.Mod (z.price A)) (le:g≤z.u) :
    ∃ D N,z.ReadyVer g D∧z.ReadyVer g N ∧
      (leq37 (z.u.v) (z.ht D) (z.price A)∧leq37 (z.u.v) (z.ht N) (z.price A)) ∧
      ∀ {s},z.Live s→ ∃ w:(z.X s).Aut,
        w.hom=z.ver s D∧w.hom.comp (z.ver s A)=z.ver s N:=by
  obtain ⟨b,ne,hb,ok,p,q⟩ :=z.clear A
  have r:=(z.ht_scalar b).trans p
  have t:=(B35.nLarge z.bounds.1 z.bounds.2 (trop_hnatCast _)).mono (z.ug35.trans z.sharp_ge)
  rw [one_div] at r q
  have m:=h.add (t.mono le).mod
  refine ⟨_,_,⟨z.ok_scalar hb,B35.down m (z.ht_nonneg _) r⟩,⟨ok,B35.down m (z.ht_nonneg _) q⟩,
    ⟨B35.bound t (by linarith only [r]),B35.bound t (by linarith only [q])⟩,?_⟩
  have cheap:z.Cheap (z.scalar b):=B35.down (m.mono (le.trans z.gaps_d.1.le)) (z.price_nonneg _) ((z.price_le (z.ok_scalar hb)).trans r)
  intro s live
  exact ⟨⟨_,z.ver_scalar_bijective live cheap ne⟩,rfl,(z.ver_smul live cheap (h.mono (le.trans z.gaps_d.1.le))).symm⟩
theorem budget_ver_general {r:Roof z.G} {W:Curve z.C z.H r}
    [W.Graded] {hot} {a:W.Bundle (z.X s) hot} (hs:s.Mod z.u)
    (budget: ∀ M,z.ReadyVer z.u M→a.Budget z.u a (z.ver s M) (z.ht M*s.nu))
    (h:z.u.Mod (z.price A)) :
    a.Budget z.u a (z.ver s A) (2*z.price A*s.nu):=by
  obtain ⟨D,N,d,n,b,f⟩ :=z.clear_ver h le_rfl
  obtain ⟨w,e,l⟩ :=f (s:=s) (z.live hs)
  have den:=budget D d
  rw [← e] at den
  have p:=den.inv_aut.comp (budget N n)
  have eq:(w⁻¹).hom.comp (z.ver s N)=z.ver s A:=by rw [← l]; apply Hom.ext; intro x; simp
  rw [eq] at p
  exact p.relax (B35.move (B36.scale (B35.plus b.1 b.2) s.nu_pos.le (Slot.nu35 hs)) (by apply le_of_eq;ring))
variable (z){x:(Hy ℝ)} {M:Swatch} (hs:s.Mod z.u)(hx:z.u.Mod x)(hm:z.Worn M)
include hs hx hm
theorem slot_ver_ht (h:z.ReadyVer z.u A) :
    (z.slot s x M).Budget z.u (z.slot s x M) (z.ver s A) (z.ht A*s.nu):=by
  have y:z.u.Mod (x+z.ht A):=hx.add h.bound
  have p:=(z.slot_price_width (s:=s) (z.live hs) y hx hm).comp
    (z.slot_ver hs hx y hm hm h.ok (B35.le le_rfl) fun p _=>h.ok.flies ..)
  rwa [Hom.id_comp,zero_add,add_sub_cancel_left,
    max_eq_right (z.ht_nonneg A)] at p
theorem slot_ver_price (h:z.u.Mod (z.price A)) :
    (z.slot s x M).Budget z.u (z.slot s x M) (z.ver s A) (2*z.price A*s.nu):=
  budget_ver_general hs (fun _=>z.slot_ver_ht hs hx hm) h
end Square.Station
namespace SQ.Setup
open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Square.CastFees
variable {z:Station} (k:Setup z)
variable {s:Slot} {x:(Hy ℝ)} {M:Swatch} {A:z.mat}
    (hs:s.Mod z.u) (hx:z.u.Mod x) (hm:k.Ready M)
include hs hx hm
theorem slot_ver_ht (h:z.ReadyVer z.u A) :
    (k.slot s x M).Budget z.u (k.slot s x M) (z.ver s A) (z.ht A*s.nu):=
  k.copy_bill
    (k.compatible_ver (z.live hs) _ _ hm hm (h.mod.mono z.gaps_d.1.le) (fun _ _=>h.ok.flies ..))
    (z.slot_ver_ht hs hx hm.worn h)
    ((h.bound.mul (Slot.nu35 hs)).mono z.ur35)
theorem slot_ver_price (h:z.u.Mod (z.price A)) :
    (k.slot s x M).Budget z.u (k.slot s x M) (z.ver s A) (2*z.price A*s.nu):=
  Station.budget_ver_general hs (fun _=>k.slot_ver_ht hs hx hm) h
end SQ.Setup
end
end
end OAI.NumberTheory.RankCircuits
