import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P080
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
open NumberField
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
lemma through_lit {s} {K L:z.soil p}
  (target:z.ghost s<=L) (on:∀ c:z.Cell p,c.Lit s->(OAI.NumberTheory.RankCircuits.Square.Params.pointLe c K L)):K<=L:=by
 rw [pointwise];intro c;by_cases h:c.Lit s
 · exact on c h
 · rw [point_mem];exact λ _ _=>(z.ghost_all h _).mono target
lemma ghost_wind_berth (s a) (u:z.Wind p):z.ghost s<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow u (z.berth s a)):=by
 rw [←z.ghost_wind s u];exact u.mono (z.ghost_le ..)
variable {s:Slot} {a:Mode} {d:z.Pulse p} {x:(fixed ℤ)}
private abbrev FtScoreballastvsgust0:=(a:BerthAxis)×Rod.InkCell a.1
private abbrev FtScoreballastvsgust1:=(_:FtScoreballastvsgust0)×Stamp
private abbrev FtScoreballastvsgust2:=(_:FtScoreballastvsgust1)×Gauge
private abbrev FtScoreballastvsgust3:=(a:FtScoreballastvsgust2)×(Rod.InkCell a.1.1.1.1->ℕ)
private abbrev FtScoreballastvsgust4:=(_:FtScoreballastvsgust3)×ℤ
set_option maxHeartbeats 500000 in
lemma ballast_vs_gust (h:∀ c:z.Cell p,c.Lit s →
  z.ask p s*a.flag+c.height (d c)*c.pitch s<=z.fare p x) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast x) (z.berth s a))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.berth s a)):=by
 refine z.through_lit (z.ghost_wind_berth ..) (λc k => ?_)
 specialize h c k
 rw [←k.score_tax,←c.score_nat,←c.score_add,←c.score_tempo s,c.score_le] at h
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreballastvsgust0:=adLand C0 c
 let C2:Context FtScoreballastvsgust1:=adLand C1 s
 let C3:Context FtScoreballastvsgust2:=adLand C2 a
 let C4:Context FtScoreballastvsgust3:=adLand C3 d
 let D:Context FtScoreballastvsgust4:=adLand C4 x
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have ha:Val D a (a:=λ _=>Gauge) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hd:Val D d (a:=λt=>(Rod.InkCell t.1.1.1.1.1.1->ℕ)) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hx:Val D x (a:=λ _=>ℤ) (λt=>t.2):=⟨λw=>w.2⟩
 have hT:=z.taxVal hg hc hs ha
 have hD:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPulseVal hg hc hd)
 have hX:=mapV₂ (u:=λx y:ℤ=>x*y) (z.tempoVal hg hc hs) hx
 have hL:=z.berthVal hg hi hs ha
 have hP:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.ballastVal hg hx)) (hL)
 have hU:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.gustVal hg hd)) (hL)
 have hZ:=mapV₂ (u:=λx y:ℤ=>x+y) hT hD
 revert h
 refine Claim.use (C:=D) ⟨_,impV (leAt hZ hX)
  (pointLeVal hg hi hc hP hU)⟩ ?_
 rintro ⟨⟨⟨⟨⟨_,c⟩,s⟩,a⟩,d⟩,x⟩ h
 simp only [Atlas.pointLe,Atlas.joint,Atlas.slit,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero]
 apply lanes_mono
 exact (c.room s).transfer_P a _ _ h
private abbrev FtScoregustvsballast0:=(a:BerthAxis)×Rod.InkCell a.1
private abbrev FtScoregustvsballast1:=(_:FtScoregustvsballast0)×Stamp
private abbrev FtScoregustvsballast2:=(_:FtScoregustvsballast1)×Gauge
private abbrev FtScoregustvsballast3:=(a:FtScoregustvsballast2)×(Rod.InkCell a.1.1.1.1->ℕ)
private abbrev FtScoregustvsballast4:=(_:FtScoregustvsballast3)×ℤ
set_option maxHeartbeats 500000 in
lemma gust_vs_ballast (h:∀ c:z.Cell p,c.Lit s →
  z.ask p s*a.flag+z.fare p x<=c.height (d c)*c.pitch s) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.berth s a))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast x) (z.berth s a)):=by
 refine z.through_lit (z.ghost_wind_berth ..) (λc k => ?_)
 specialize h c k
 rw [←k.score_tax,←c.score_nat,←c.score_tempo s,←c.score_add,c.score_le] at h
 let C0:=z.landAxis p z.L
 let C1:Context FtScoregustvsballast0:=adLand C0 c
 let C2:Context FtScoregustvsballast1:=adLand C1 s
 let C3:Context FtScoregustvsballast2:=adLand C2 a
 let C4:Context FtScoregustvsballast3:=adLand C3 d
 let D:Context FtScoregustvsballast4:=adLand C4 x
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have ha:Val D a (a:=λ _=>Gauge) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hd:Val D d (a:=λt=>(Rod.InkCell t.1.1.1.1.1.1->ℕ)) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hx:Val D x (a:=λ _=>ℤ) (λt=>t.2):=⟨λw=>w.2⟩
 have hT:=z.taxVal hg hc hs ha
 have hD:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPulseVal hg hc hd)
 have hX:=mapV₂ (u:=λx y:ℤ=>x*y) (z.tempoVal hg hc hs) hx
 have hL:=z.berthVal hg hi hs ha
 have hP:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.ballastVal hg hx)) (hL)
 have hU:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.gustVal hg hd)) (hL)
 have hZ:=mapV₂ (u:=λx y:ℤ=>x+y) hT hX
 revert h
 refine Claim.use (C:=D) ⟨_,impV (leAt hZ hD)
  (pointLeVal hg hi hc hU hP)⟩ ?_
 rintro ⟨⟨⟨⟨⟨_,c⟩,s⟩,a⟩,d⟩,x⟩ h
 simp only [Atlas.pointLe,Atlas.joint,Atlas.slit,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero]
 apply lanes_mono
 exact (c.room s).transfer_U a _ _ h
end Params
lemma flag_canon:Mode.canon.flag=1:=by
 rw [Mode.flag,if_neg]
 refine (askMass start _).use ?_
 intro t
 change ¬ (0:Fin 3)=2
 decide
lemma flag_le (a:Mode):0<=a.flag/\a.flag<=1:=by
 rw [Mode.flag];split <;> norm_num
end Square
namespace Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A} {s t:Stamp} {k:ℕ}
lemma LensMatch.len (h:A.LensMatch s t k) (c:A.Chip) :
   c.P.len ((c.room s).lock (c.room t)) ((c.room s).lat⊓(c.room t).lat) =
    c.P.len ((OAI.NumberTheory.RankCircuits.WPrism.move (c.P.pp^(s.m n)) ((c.room t).lat))) (c.room t).lat:=by
 by_cases l:c.Lit t
 · unfold WPrism.len
   rw [Cabin.lock_vol (h.lt l),(h.on l).2.1]
 · obtain ⟨x,y⟩:=h.off l
   have b:(c.room t).lat=(c.room t).ghost:=by
    rw [Cabin.lat_off y,(c.room t).ghost_off y]
   rw [Cabin.lock_off x y,b,Cabin.ghost_shift,c.P.len_zero le_top,c.P.len_zero le_rfl]
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {z} {s t:Slot} {k:(fixed ℕ)}
lemma scoreMatchVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub}
   {s t:Slot} {S T:Γ->Stamp} {k:fixed ℕ} {K:Γ->ℕ}
   (hg:Model D (z.landSpace p).e g)
   (hs:Val D s (a:=λ _=>Stamp) S)
   (ht:Val D t (a:=λ _=>Stamp) T)
   (hk:Val D k (a:=λ _=>ℕ) K) :
   Pin21.Rel D (z.LensMatch s t p k) (λr=>(Rod.InkChart (g r)).LensMatch (S r) (T r) (K r)):=by
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hs
     · exact ht
   · exact hk
 all_goals rfl
namespace Pairing
variable (h:z.Pairing s t p k)
include h
private abbrev FtScoreVol0:=(_:BerthAxis)×Stamp
private abbrev FtScoreVol1:=(_:FtScoreVol0)×Stamp
private abbrev FtScoreVol2:=(_:FtScoreVol1)×ℕ
private abbrev FtScoreVol3:=(a:FtScoreVol2)×Rod.InkCell a.1.1.1.1
set_option maxHeartbeats 440000 in
lemma vol_joint_exact :
  z.vol (z.joint (p:=p) s t) (z.freejoint s t) =
   z.vol ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast (s.m z.n)) (z.plain (p:=p) t))) (z.plain t):=by
 unfold vol
 apply congrArg
 funext c
 unfold density
 apply congrArg (λa=>a/c.freq/z.area)
 have f:=h.fit
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreVol0:=adLand C0 s
 let C2:Context FtScoreVol1:=adLand C1 t
 let C3:Context FtScoreVol2:=adLand C2 k
 let D:Context FtScoreVol3:=adLand C3 c
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have ht:Val D t (a:=λ _=>Stamp) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hk:Val D k (a:=λ _=>ℕ) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 have hLens:=z.scoreMatchVal hg hs ht hk
 have hN:Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.2⟩
 have hP:Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hX:=z.jointVal hg hi hs ht
 have hT:=z.berthVal hg hi ht (constV (x:=(⟨0,0⟩:Gauge)))
 have hY:=z.landInfVal hg hi (z.berthVal hg hi hs (constV (x:=(⟨0,0⟩:Gauge)))) hT
 have hM:=mapV (u:=λm:ℕ=>(m:ℤ)) (mapV₂ (u:=Stamp.m) hs hN)
 have hW:=z.ballastVal hg hM
 have hZ:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hW) hT
 have fi:=z.finite.out
 have ne:=z.nonempty
 revert ne
 revert fi
 revert f
 refine Claim.use (C:=D) ⟨_,impV (hLens) (impV (finiteAt hi) (impV (inhabitedV hi) (eqV (chipLenVal hg hi hX hY hc) (chipLenVal hg hi hZ hT hc))))⟩ ?_
 rintro ⟨⟨⟨⟨⟨_,L⟩,s⟩,t⟩,k⟩,c⟩ f fi ne
 letI:=fi
 letI:=Fintype.ofFinite L
 letI:=ne
 simp only [Atlas.len,Atlas.pointLe,Atlas.joint,Atlas.slit,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,zpow_natCast,c.P.len_lanes]
 exact congrArg (_ * ·) (f.len c)
lemma vol_joint :
  (AlmostEq z.G.v (z.vol (z.joint (p:=p) s t) (z.freejoint s t)) (s.t*t.nu*p.log)):=by
 have hs:=h.low;have ht:=h.high;have hp:=h.has
 have m:z.G.Mod (z.load (s.m z.n)):=by
  unfold load;rw [hintCast_hnatCast]
  exact show z.G.Mod (z.runs _) from z.runsSlotMod hs
 rw [h.vol_joint_exact,← z.debt_eq (z.ballast_le_nat ..),mul_right_comm]
 exact (z.debt_ballast hp ht m _).trans ((z.ask_approx hp s).mul_right ((z.nu29 ht).mono z.dLeG))
end Pairing
end Params
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
section
omit [PrismAPI]
lemma slab_count (hp:z.Has p) (k:(fixed ℕ)) (t:Slot) :
    ∃ n:(fixed ℕ),t.m z.n<=p.nat^k*n ∧
      (AlmostEq z.G.v (z.fare p n) (t.t/p.num^k*p.log)):=by
  have g:1<=p.num^k:=by
    (refine (askMass (adLand (adLand start p) k) _).use ?_;rintro ⟨⟨_,p⟩,k⟩);exact one_le_pow₀ (by exact_mod_cast p.property.one_lt.le)
  refine ⟨z.step p (z.ask p t/p.num^k), ?_,?_⟩
  · generalize h:z.step _ _=n
    rw [← show ((t.m z.n:(fixed ℤ))<=((p.nat^k*n:(fixed ℕ)):(fixed ℤ))) ↔
        t.m z.n<=p.nat^k*n from by
      (refine (askMass (adLand (adLand (adLand (adLand (adLand start t) z.n) p) k) n) _).use ?_;rintro ⟨⟨⟨⟨⟨_,t⟩,cap1⟩,p⟩,k⟩,n⟩);exact_mod_cast Iff.rfl,← z.fare_mono p]
    calc
      _<=p.num^k*z.fare p n:=(div_le_iff₀' (by (positivity))).mp
        (by rw [← h];exact (z.fare_step ..).1)
      _=_:=by (refine (askMass (adLand (adLand (adLand (adLand start p) k) n) z.n) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,k⟩,n⟩,cap3⟩);push_cast;ring
  · rw [div_mul_eq_mul_div]
    refine (z.step_approx hp (div_nonneg (z.ask_nonneg t p) (zero_le_one.trans g))).trans ?_
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (z.ask_approx hp t).mul_right (B35.unit z.G (inv_nonneg.mpr (zero_le_one.trans g)) (inv_le_one_of_one_le₀ g))
lemma fare_add_nat (p) (a b:(fixed ℕ)) :
  z.fare p (a+b:(fixed ℕ))=z.fare p a+z.fare p b:=by
 rw [← z.fare_add];(refine (askMass (adLand (adLand (adLand (adLand start a) b) p) z.n) _).use ?_;rintro ⟨⟨⟨⟨_,a⟩,b⟩,p⟩,cap3⟩);simp
lemma sub_le_fare_nat (p) (a b:(fixed ℕ)) :
  z.fare p a - z.fare p b<=z.fare p (a - b:(fixed ℕ)):=by
 rw [sub_le_iff_le_add,← z.fare_add_nat,z.fare_mono]
 (refine (askMass (adLand (adLand start a) b) _).use ?_;rintro ⟨⟨_,a⟩,b⟩);omega
end
variable {z} {s t:Slot} {k:(fixed ℕ)}
namespace Pairing
variable (h:z.Pairing s t p k)
include h
private abbrev FtScoreslithighabove0:=(_:BerthAxis)×Stamp
private abbrev FtScoreslithighabove1:=(_:FtScoreslithighabove0)×Stamp
private abbrev FtScoreslithighabove2:=(_:FtScoreslithighabove1)×ℕ
private abbrev FtScoreslithighabove3:=(a:FtScoreslithighabove2)×Rod.InkCell a.1.1.1.1
private abbrev FtScoreslithighabove4:=(_:FtScoreslithighabove3)×ℕ
set_option maxHeartbeats 475000 in
lemma slit_high_above :
  ∃ g:(fixed ℕ),(AlmostEq z.G.v (z.fare p g) ((s.t+t.t/p.num^k)*p.log)) ∧
   (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast g) (z.plain (p:=p) t))<=z.slit t s:=by
 obtain ⟨n,a,b⟩:=z.slab_count h.has k t
 refine ⟨s.m z.n+n,?_,?_⟩
 · rw [add_mul,z.fare_add_nat];exact (z.ask_approx h.has s).add b
 refine z.through_lit (z.ghost_slit ..) (λc y => ?_)
 have f:=h.fit
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreslithighabove0:=adLand C0 s
 let C2:Context FtScoreslithighabove1:=adLand C1 t
 let C3:Context FtScoreslithighabove2:=adLand C2 k
 let C4:Context FtScoreslithighabove3:=adLand C3 c
 let D:Context FtScoreslithighabove4:=adLand C4 n
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have ht:Val D t (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hk:Val D k (a:=λ _=>ℕ) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hn:Val D n (a:=λ _=>ℕ) (λt=>t.2):=⟨λw=>w.2⟩
 have hLens:=z.scoreMatchVal hg hs ht hk
 have hN:Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hP:Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hst:=z.slitVal hg hi ht hs
 have hT:=z.berthVal hg hi ht (constV (x:=(⟨0,0⟩:Gauge)))
 have hC:=mapV₂ (u:=Stamp.m) ht hN
 have hpN:=mapV (u:=λp:Nat.Primes=>p.val) hP
 have hpow:=mapV₂ (u:=λx n:ℕ=>x^n) hpN hk
 have hD:=mapV₂ (u:=λx n:ℕ=>x*n) hpow hn
 have hG:=mapV₂ (u:=λx y:ℕ=>x+y) (mapV₂ (u:=Stamp.m) hs hN) hn
 have hM:=mapV (u:=λm:ℕ=>(m:ℤ)) hG
 have hZ:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.ballastVal hg hM)) hT
 have fi:=z.finite.out
 have ne:=z.nonempty
 revert ne
 revert fi
 revert a
 revert y
 revert f
 refine Claim.use (C:=D) ⟨_,impV (hLens) (impV (z.litVal hg hc ht) (impV (leAt hC hD) (impV (finiteAt hi) (impV (inhabitedV hi) (pointLeVal hg hi hc hZ hst)))))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨_,L⟩,s⟩,t⟩,k⟩,c⟩,n⟩ f y a fi ne
 letI:=fi
 letI:=Fintype.ofFinite L
 letI:=ne
 simp only [Atlas.pointLe,Atlas.joint,Atlas.slit,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,zpow_natCast,← (f.on y).2.1,lanes_le]
 exact Cabin.slit_upper (f.lt y) (c.P.e_scale k (f.step y)).ge (by rwa [(f.on y).2.2])
private abbrev FtScoreslithighbelow0:=(_:BerthAxis)×Stamp
private abbrev FtScoreslithighbelow1:=(_:FtScoreslithighbelow0)×Stamp
private abbrev FtScoreslithighbelow2:=(_:FtScoreslithighbelow1)×ℕ
private abbrev FtScoreslithighbelow3:=(a:FtScoreslithighbelow2)×Rod.InkCell a.1.1.1.1
private abbrev FtScoreslithighbelow4:=(_:FtScoreslithighbelow3)×ℕ
set_option maxHeartbeats 475000 in
lemma slit_high_below :
   ∃ g:(fixed ℕ),(AlmostLE z.G.v ((s.t - t.t/p.num^k)*p.log) (z.fare p g)) ∧
    z.slit t s<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast g) (z.plain (p:=p) t)):=by
 obtain ⟨n,a,b⟩:=z.slab_count h.has k t
 refine ⟨s.m z.n - n,?_,?_⟩
 · have l:z.ask p s - z.fare p n<=z.fare p (s.m z.n - n:(fixed ℕ)) :=
    z.sub_le_fare_nat ..
   rw [sub_mul];(apply AlmostLE.absorb (AlmostEq.le b) (AlmostEq.le (AlmostEq.symm (ask_approx z (has h) s)));linarith only [l])
 refine z.through_lit (z.ghost_wind_berth ..) (λc y => ?_)
 have f:=h.fit
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreslithighbelow0:=adLand C0 s
 let C2:Context FtScoreslithighbelow1:=adLand C1 t
 let C3:Context FtScoreslithighbelow2:=adLand C2 k
 let C4:Context FtScoreslithighbelow3:=adLand C3 c
 let D:Context FtScoreslithighbelow4:=adLand C4 n
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have ht:Val D t (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hk:Val D k (a:=λ _=>ℕ) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hn:Val D n (a:=λ _=>ℕ) (λt=>t.2):=⟨λw=>w.2⟩
 have hLens:=z.scoreMatchVal hg hs ht hk
 have hN:Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hP:Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hst:=z.slitVal hg hi ht hs
 have hT:=z.berthVal hg hi ht (constV (x:=(⟨0,0⟩:Gauge)))
 have hC:=mapV₂ (u:=Stamp.m) ht hN
 have hpN:=mapV (u:=λp:Nat.Primes=>p.val) hP
 have hpow:=mapV₂ (u:=λx n:ℕ=>x^n) hpN hk
 have hD:=mapV₂ (u:=λx n:ℕ=>x*n) hpow hn
 have hG:=mapV₂ (u:=λx y:ℕ=>x - y) (mapV₂ (u:=Stamp.m) hs hN) hn
 have hM:=mapV (u:=λm:ℕ=>(m:ℤ)) hG
 have hZ:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.ballastVal hg hM)) hT
 have fi:=z.finite.out
 have ne:=z.nonempty
 revert ne
 revert fi
 revert a
 revert y
 revert f
 refine Claim.use (C:=D) ⟨_,impV (hLens) (impV (z.litVal hg hc ht) (impV (leAt hC hD) (impV (finiteAt hi) (impV (inhabitedV hi) (pointLeVal hg hi hc hst hZ)))))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨_,L⟩,s⟩,t⟩,k⟩,c⟩,n⟩ f y a fi ne
 letI:=fi
 letI:=Fintype.ofFinite L
 letI:=ne
 simp only [Atlas.pointLe,Atlas.joint,Atlas.slit,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,zpow_natCast,← (f.on y).2.1,lanes_le]
 exact Cabin.slit_lower (f.lt y) (c.P.e_scale k (f.step y)).ge (by rwa [(f.on y).2.2])
end Pairing
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {z} {s t:Slot} {k:(fixed ℕ)}
namespace Cell
lemma Lit.score_cross {c:z.Cell p} (l:c.Lit s) (t) :
 c.score t (c.tempo t*c.panes s)=z.ask p s:=by rw [score_tempo,l.panes,ask]
end Cell
private abbrev FtScoreLit0:=(_:BerthAxis)×Stamp
private abbrev FtScoreLit1:=(_:FtScoreLit0)×Stamp
private abbrev FtScoreLit2:=(a:FtScoreLit1)×Rod.InkCell a.1.1.1
private lemma scoreLit {c:z.Cell p} {w:Slot} (x:c.Lit s) (e:w.I=s.I):c.Lit w:=by
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreLit0:=adLand C0 s
 let C2:Context FtScoreLit1:=adLand C1 w
 let D:Context FtScoreLit2:=adLand C2 c
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hw:Val D w (a:=λ _=>Stamp) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 revert x e
 refine Claim.use (C:=D) ⟨_,impV (z.litVal hg hc hs)
  (impV (eqV (mapV (u:=Stamp.toBand) hw) (mapV (u:=Stamp.toBand) hs)) (z.litVal hg hc hw))⟩ ?_
 rintro ⟨⟨⟨_,s⟩,w⟩,c⟩ x e
 change c.Lit w
 rw [Atlas.Chip.Lit,e]
 exact x
namespace Pairing
variable (h:z.Pairing s t p k) {d:z.Pulse p}
include h
lemma off_joint {c:z.Cell p} (l:¬ c.Lit t) (u:z.Wind p) (x:z.yarn c) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow u (z.joint s t))) x) :=
 (Land.holds_inf.mpr ⟨z.ghost_all ((h.fit.lit c).not.mpr l) x,z.ghost_all l x⟩).mono
  (h.split.ghost_joint u)
private abbrev FtScorejointvs0:=(_:BerthAxis)×Stamp
private abbrev FtScorejointvs1:=(_:FtScorejointvs0)×Stamp
private abbrev FtScorejointvs2:=(_:FtScorejointvs1)×ℕ
private abbrev FtScorejointvs3:=(a:FtScorejointvs2)×Rod.InkCell a.1.1.1.1
private abbrev FtScorejointvs4:=(a:FtScorejointvs3)×(Rod.InkCell a.1.1.1.1.1->ℕ)
private abbrev FtScorejointvs5:=(_:FtScorejointvs4)×ℕ
set_option maxHeartbeats 465000 in
lemma joint_vs {g:(fixed ℕ)} (l:∀ c:z.Cell p,c.Lit t →
  c.height (d c)*c.pitch t<=z.fare p g - (z.ask p s+z.ask p t)) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast g) (z.joint (p:=p) s t))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.joint s t)):=by
 rw [pointwise];intro c
 by_cases y:c.Lit t
 case neg=>rw [point_mem];exact λ _ _=>h.off_joint y _ _
 have f:=h.fit
 have x:=(f.lit c).mpr y
 specialize l c y
 rw [le_sub_iff_add_le,← c.score_nat,← x.score_cross t,← y.score_m,
   <- c.score_tempo t,← c.score_add,← c.score_add,c.score_le,← mul_add] at l
 let C0:=z.landAxis p z.L
 let C1:Context FtScorejointvs0:=adLand C0 s
 let C2:Context FtScorejointvs1:=adLand C1 t
 let C3:Context FtScorejointvs2:=adLand C2 k
 let C4:Context FtScorejointvs3:=adLand C3 c
 let C5:Context FtScorejointvs4:=adLand C4 d
 let D:Context FtScorejointvs5:=adLand C5 g
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have ht:Val D t (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hk:Val D k (a:=λ _=>ℕ) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1.1) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hd:Val D d (a:=λt=>(Rod.InkCell t.1.1.1.1.1.1.1->ℕ)) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hgCount:Val D g (a:=λ _=>ℕ) (λt=>t.2):=⟨λw=>w.2⟩
 have hLens:=z.scoreMatchVal hg hs ht hk
 have hN:Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hP:Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.1.2⟩
 have hS:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hc hs)
 have hT:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hc ht)
 have hD:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPulseVal hg hc hd)
 have hE:=z.tempoVal hg hc ht
 have hU:=z.gustVal hg hd
 have hST:=mapV₂ (u:=λx y:ℤ=>x*y) hE (mapV₂ (u:=λx y:ℤ=>x+y) hS hT)
 have hG:=mapV (u:=λn:ℕ=>(n:ℤ)) hgCount
 have hLo:=mapV₂ (u:=λx y:ℤ=>x+y) hD hST
 have hHi:=mapV₂ (u:=λx y:ℤ=>x*y) hE hG
 have hJ:=z.jointVal hg hi hs ht
 have hX:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.ballastVal hg hG)) hJ
 have hY:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hU) hJ
 have fi:=z.finite.out
 have ne:=z.nonempty
 revert ne
 revert fi
 revert l
 revert y
 revert f
 refine Claim.use (C:=D) ⟨_,impV (hLens) (impV (z.litVal hg hc ht) (impV (leAt hLo hHi) (impV (finiteAt hi) (impV (inhabitedV hi) (pointLeVal hg hi hc hX hY)))))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,L⟩,s⟩,t⟩,k⟩,c⟩,d⟩,g⟩ f y l fi ne
 letI:=fi
 letI:=Fintype.ofFinite L
 letI:=ne
 simp only [Atlas.pointLe,Atlas.joint,Atlas.slit,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,lanes_le,zpow_natCast]
 exact Cabin.lock_coat (f.lt y) (by exact_mod_cast l)
private abbrev FtScoreslitsu0:=(_:BerthAxis)×Stamp
private abbrev FtScoreslitsu1:=(_:FtScoreslitsu0)×Stamp
private abbrev FtScoreslitsu2:=(_:FtScoreslitsu1)×ℕ
private abbrev FtScoreslitsu3:=(a:FtScoreslitsu2)×Rod.InkCell a.1.1.1.1
private abbrev FtScoreslitsu4:=(a:FtScoreslitsu3)×(Rod.InkCell a.1.1.1.1.1->ℕ)
set_option maxHeartbeats 465000 in
lemma slits_u (l:∀ c:z.Cell p,c.Lit t →
  z.ask p s+z.ask p t<=c.height (d c)*c.pitch t) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.plain s))<=z.slit s t/\(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.plain t))<=z.slit t s:=by
 have f:=h.fit
 rw [pointwise,pointwise,← forall_and]
 intro c
 by_cases y:c.Lit t
 case neg =>
  rw [point_mem,point_mem]
  exact ⟨λ _ _=>(z.ghost_all ((f.lit c).not.mpr y) _).mono (z.ghost_slit ..),
   λ _ _=>(z.ghost_all y _).mono (z.ghost_slit ..)⟩
 have x:=(f.lit c).mpr y
 specialize l c y
 rw [← c.score_nat,← x.score_cross t,← y.score_m,← c.score_add,c.score_le,← mul_add] at l
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreslitsu0:=adLand C0 s
 let C2:Context FtScoreslitsu1:=adLand C1 t
 let C3:Context FtScoreslitsu2:=adLand C2 k
 let C4:Context FtScoreslitsu3:=adLand C3 c
 let D:Context FtScoreslitsu4:=adLand C4 d
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have ht:Val D t (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hk:Val D k (a:=λ _=>ℕ) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hd:Val D d (a:=λt=>(Rod.InkCell t.1.1.1.1.1.1->ℕ)) (λt=>t.2):=⟨λw=>w.2⟩
 have hLens:=z.scoreMatchVal hg hs ht hk
 have hN:Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hP:Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hS:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hc hs)
 have hT:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hc ht)
 have hD:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPulseVal hg hc hd)
 have hE:=z.tempoVal hg hc ht
 have hU:=z.gustVal hg hd
 have hST:=mapV₂ (u:=λx y:ℤ=>x*y) hE (mapV₂ (u:=λx y:ℤ=>x+y) hS hT)
 have hPS:=z.berthVal hg hi hs (constV (x:=(⟨0,0⟩:Gauge)))
 have hX:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hU) hPS
 have hB:=z.slitVal hg hi hs ht
 have hPT:=z.berthVal hg hi ht (constV (x:=(⟨0,0⟩:Gauge)))
 have hY:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hU) hPT
 have hC:=z.slitVal hg hi ht hs
 have fi:=z.finite.out
 have ne:=z.nonempty
 revert ne
 revert fi
 revert l
 revert y
 revert f
 refine Claim.use (C:=D) ⟨_,impV (hLens) (impV (z.litVal hg hc ht) (impV (leAt hST hD) (impV (finiteAt hi) (impV (inhabitedV hi) (andV (pointLeVal hg hi hc hX hB) (pointLeVal hg hi hc hY hC))))))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨_,L⟩,s⟩,t⟩,k⟩,c⟩,d⟩ f y l fi ne
 letI:=fi
 letI:=Fintype.ofFinite L
 letI:=ne
 simp only [Atlas.pointLe,Atlas.joint,Atlas.slit,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,lanes_le,zpow_natCast]
 exact Cabin.slits_u (f.lt y) (by exact_mod_cast l)
private abbrev FtScoreslitu0:=(_:BerthAxis)×Stamp
private abbrev FtScoreslitu1:=(_:FtScoreslitu0)×Stamp
private abbrev FtScoreslitu2:=(_:FtScoreslitu1)×ℕ
private abbrev FtScoreslitu3:=(a:FtScoreslitu2)×Rod.InkCell a.1.1.1.1
private abbrev FtScoreslitu4:=(a:FtScoreslitu3)×(Rod.InkCell a.1.1.1.1.1->ℕ)
set_option maxHeartbeats 465000 in
lemma slit_u (l:∀ c:z.Cell p,c.Lit t →
  c.height (d c)*c.pitch t<=z.ask p t - z.ask p s) :
  z.slit s t<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.plain s)):=by
 refine z.through_lit (z.ghost_wind_berth ..) (λc x => ?_)
 have f:=h.fit
 have y:=(f.lit c).mp x
 specialize l c y
 rw [le_sub_iff_add_le,← c.score_nat,← x.score_cross t,← y.score_m,
  <- c.score_add,c.score_le] at l
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreslitu0:=adLand C0 s
 let C2:Context FtScoreslitu1:=adLand C1 t
 let C3:Context FtScoreslitu2:=adLand C2 k
 let C4:Context FtScoreslitu3:=adLand C3 c
 let D:Context FtScoreslitu4:=adLand C4 d
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have ht:Val D t (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hk:Val D k (a:=λ _=>ℕ) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hd:Val D d (a:=λt=>(Rod.InkCell t.1.1.1.1.1.1->ℕ)) (λt=>t.2):=⟨λw=>w.2⟩
 have hLens:=z.scoreMatchVal hg hs ht hk
 have hN:Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hP:Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hS:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hc hs)
 have hT:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hc ht)
 have hD:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPulseVal hg hc hd)
 have hE:=z.tempoVal hg hc ht
 have hU:=z.gustVal hg hd
 have hES:=mapV₂ (u:=λx y:ℤ=>x*y) hE hS
 have hET:=mapV₂ (u:=λx y:ℤ=>x*y) hE hT
 have hLo:=mapV₂ (u:=λx y:ℤ=>x+y) hD hES
 have hPS:=z.berthVal hg hi hs (constV (x:=(⟨0,0⟩:Gauge)))
 have hX:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hU) hPS
 have hB:=z.slitVal hg hi hs ht
 have fi:=z.finite.out
 have ne:=z.nonempty
 revert ne
 revert fi
 revert l
 revert y
 revert f
 refine Claim.use (C:=D) ⟨_,impV (hLens) (impV (z.litVal hg hc ht) (impV (leAt hLo hET) (impV (finiteAt hi) (impV (inhabitedV hi) (pointLeVal hg hi hc hB hX)))))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨_,L⟩,s⟩,t⟩,k⟩,c⟩,d⟩ f y l fi ne
 letI:=fi
 letI:=Fintype.ofFinite L
 letI:=ne
 simp only [Atlas.pointLe,Atlas.joint,Atlas.slit,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,lanes_le,zpow_natCast]
 exact Cabin.slit_lo (f.lt y) (by exact_mod_cast l)
private abbrev FtScoreslitlayer0:=(_:BerthAxis)×Stamp
private abbrev FtScoreslitlayer1:=(_:FtScoreslitlayer0)×Stamp
private abbrev FtScoreslitlayer2:=(_:FtScoreslitlayer1)×ℕ
private abbrev FtScoreslitlayer3:=(a:FtScoreslitlayer2)×Rod.InkCell a.1.1.1.1
private abbrev FtScoreslitlayer4:=(a:FtScoreslitlayer3)×(Rod.InkCell a.1.1.1.1.1->ℕ)
private abbrev FtScoreslitlayer5:=(_:FtScoreslitlayer4)×Stamp
set_option maxHeartbeats 465000 in
lemma slit_layer {w:Slot} (ws:w <= s) (e:w.I=s.I)
  (l:∀ c:z.Cell p,c.Lit t →
   c.height (d c)*c.pitch t<=z.ask p t+z.ask p w - z.ask p s) :
  z.slit s t⊓z.ghost w<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.plain s)):=by
 refine z.through_lit (z.ghost_wind_berth ..) (λc x => ?_)
 have f:=h.fit
 have y:=(f.lit c).mp x
 have j:c.Lit w:=scoreLit x e
 specialize l c y
 rw [le_sub_iff_add_le,← c.score_nat,← x.score_cross t,← y.score_m,
  <- j.score_cross t,← c.score_add,← c.score_add,c.score_le] at l
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreslitlayer0:=adLand C0 s
 let C2:Context FtScoreslitlayer1:=adLand C1 t
 let C3:Context FtScoreslitlayer2:=adLand C2 k
 let C4:Context FtScoreslitlayer3:=adLand C3 c
 let C5:Context FtScoreslitlayer4:=adLand C4 d
 let D:Context FtScoreslitlayer5:=adLand C5 w
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.2⟩
 have hs:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have ht:Val D t (a:=λ _=>Stamp) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hk:Val D k (a:=λ _=>ℕ) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1.1) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hd:Val D d (a:=λt=>(Rod.InkCell t.1.1.1.1.1.1.1->ℕ)) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hw:Val D w (a:=λ _=>Stamp) (λt=>t.2):=⟨λw=>w.2⟩
 have hLens:=z.scoreMatchVal hg hs ht hk
 have hN:Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hP:Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.1.1.1.2⟩
 have hS:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hc hs)
 have hT:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hc ht)
 have hD:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPulseVal hg hc hd)
 have hE:=z.tempoVal hg hc ht
 have hU:=z.gustVal hg hd
 have hES:=mapV₂ (u:=λx y:ℤ=>x*y) hE hS
 have hET:=mapV₂ (u:=λx y:ℤ=>x*y) hE hT
 have hLo:=mapV₂ (u:=λx y:ℤ=>x+y) hD hES
 have hPS:=z.berthVal hg hi hs (constV (x:=(⟨0,0⟩:Gauge)))
 have hX:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hU) hPS
 have hB:=z.slitVal hg hi hs ht
 have hW:=mapV (u:=λn:ℕ=>(n:ℤ)) (z.cellPanesVal hg hc hw)
 have hEW:=mapV₂ (u:=λx y:ℤ=>x*y) hE hW
 have hHi:=mapV₂ (u:=λx y:ℤ=>x+y) hET hEW
 have hZ:=z.landInfVal hg hi hB (z.ghostVal hg hi hw)
 have fi:=z.finite.out
 have ne:=z.nonempty
 revert ne
 revert fi
 revert ws
 revert e
 revert x
 revert l
 revert y
 revert f
 refine Claim.use (C:=D) ⟨_,impV (hLens) (impV (z.litVal hg hc ht) (impV (leAt hLo hHi) (impV (z.litVal hg hc hs) (impV (eqV (mapV (u:=Stamp.toBand) hw) (mapV (u:=Stamp.toBand) hs)) (impV (leAt hw hs) (impV (finiteAt hi) (impV (inhabitedV hi) (pointLeVal hg hi hc hZ hX))))))))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,L⟩,s⟩,t⟩,k⟩,c⟩,d⟩,w⟩ f y l x e ws fi ne
 letI:=fi
 letI:=Fintype.ofFinite L
 letI:=ne
 simp only [Atlas.pointLe,Atlas.joint,Atlas.slit,Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,lanes_le,zpow_natCast]
 have i:(c.room w).m<=(c.room s).m:=(c.room_part ws).elim
  (λh=>h ▸ Nat.zero_le _) (·.2)
 apply Cabin.slit_layer (f.lt y) (Atlas.Chip.same x e).1 i
 zify [i]
 rwa [mul_sub,← add_sub_assoc,sub_le_iff_le_add]
end Pairing
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
instance:Finite A.Chip:=Finite.of_surjective
 (λc:FinEmb k₀.K p×A.g.Tile=>Chip.mk c.1 c.2)
 (λc=>⟨⟨c.v,c.i⟩,rfl⟩)
instance:Nonempty A.Chip :=
 ⟨⟨Classical.ofNonempty,⟨0,A.g.pos⟩⟩⟩
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {d:z.Pulse p} {t:z.G.R}
def Plays (d:z.Pulse p) (t:z.G.R) :=
 z.Beats d t.val
lemma plays_of_beats {h:(fixed ℝ)} (k:z.Beats d h) (m:z.G.Mod h) :
 z.Plays d (z.G.res h):=λc=>(k c).trans (Scale.res_approx m)
variable {z}
private lemma basinHeight (d:z.Pulse p):Native (λc:z.Cell p=>c.height (d c)):=by
 let D:=adLand (z.landSpace p) d
 let F:=imLand D (Arr (z.chip p) (fixed ℝ))
 refine ⟨F.pick (λt c=>((t.2 c:ℕ):ℝ)*c.P.μ/c.cell.b/t.1.1.1.2), ?_⟩
 intro c
 refine (askLand (adLand D c) _).use ?_
 exact λ _=>rfl
private lemma basinMin {f:z.Cell p->fixed ℝ} (hf:Native f) :
  ∃ w, ∀ c,f w<=f c:=by
 obtain ⟨F,rfl⟩:=hf.unpack
 refine (askMass (adLand (z.landSpace p) F) _).use ?_
 intro t
 exact Finite.exists_min t.2
private lemma basinMax {f:z.Cell p->fixed ℝ} (hf:Native f) :
  ∃ w, ∀ c,f c<=f w:=by
 obtain ⟨F,rfl⟩:=hf.unpack
 refine (askMass (adLand (z.landSpace p) F) _).use ?_
 intro t
 exact Finite.exists_max t.2
lemma Plays.low (h:z.Plays d t) :
  ∃ a,0<=a/\z.G.Mod a/\z.G.res a=t ∧
   ∀ c:z.Cell p,a*z.n*c.freq<=d c*c.tick:=by
 obtain ⟨w,l⟩:∃ w:z.Cell p, ∀ c,w.height (d w)<=Cell.height c (d c):=by
  exact basinMin (basinHeight d)
 have:=h w
 refine ⟨w.height (d w),by (exact Cell.height_nonneg w (ieval d w)),by (exact AlmostEq.grow (AlmostEq.symm this) (Scale.R.mod t)),Scale.res_eq this,λc => ?_⟩
 rw [← le_div_iff₀ (by (linarith only [(Cell.frequencies c).left,(Cell.frequencies c).right.left])), <- le_div_iff₀ (by (exact (Settings.on_n z.toSettings).left))]
 exact l c
lemma coastTiny (z:Params) (p:HPrime):z.G.Tiny (z.dust p):=by
 have pT:0<(z.T:Hy ℝ):=lt_of_le_of_ne (trop_hnatCast _) z.bounds.1.nonzero.symm
 have m:Much z.G.v 1 (z.n:Hy ℝ) :=
  ((Grow.notSmall (one_le_pow₀ (z.bounds.1.le_one pT))).trans_much z.bounds.2).shrink z.sharp_ge
 exact m.invTiny.of_bound (z.dust_fine p).1.le
  ((z.dust_fine p).2.1.trans (z.dust_fine p).2.2)
lemma Plays.high (h:z.Plays d t) :
   ∃ a,0<=a/\z.G.Mod a/\z.G.res a=t ∧
    ∀ c:z.Cell p,d c*c.tick<=a*z.n*c.lo:=by
 obtain ⟨w,l⟩:∃ w:z.Cell p, ∀ c,Cell.height c (d c)<=w.height (d w):=by
   exact basinMax (basinHeight d)
 have:=h w
 have md:z.G.Mod (w.height (d w)):=this.bounded t.mod
 have u:=coastTiny z p
 refine ⟨w.height (d w)*(1+z.dust p),by (nlinarith only [(dust_fine z p).left,Cell.height_nonneg w (ieval d w)]),md.mul (z.G.mod_one.add u.mod), ?_,λc => ?_⟩
 · have a:=(AlmostEq.refl (w.height (d w))).add
    (AlmostEq.ofTiny (Much.tiny_by u md))
   rw [add_zero] at a
   rw [mul_add,mul_one]
   exact Scale.res_eq (a.trans this)
 rw [mul_right_comm _ (1+_) _,mul_assoc _ (1+_) _, <- c.frequencies.2.2,
   <- div_le_iff₀ (by (linarith only [(Cell.frequencies c).left,(Cell.frequencies c).right.left])), <- div_le_iff₀ (by (exact (Settings.on_n z.toSettings).left))]
 exact l c
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A} {I:Type}
open Classical in
def prune (f:A.Chip->Prop):A.Rod I I :=
 λc=>if f c then .id else 0
lemma prune_on {f:A.Chip->Prop} {c:A.Chip} (h:f c) (x:c.Vec I) :
 Rod.hit (prune f) x=x:=by simp [Rod.hit,prune,h]
lemma prune_off {f:A.Chip->Prop} {c:A.Chip} (h:¬ f c) (x:c.Vec I) :
 Rod.hit (prune f) x=0:=by simp [Rod.hit,prune,h]
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def prune (f:z.Flag p):z.Pen p:=(by refine (imLand (adLand (z.landAxis p z.L) f) _).pick ?_;exact (λρ=>Atlas.prune ρ.2))
variable {c:z.Cell p} {f:z.Flag p}
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {k:∀ t,Rod.InkCell (g t)} {F:∀ t,Rod.InkCell (g t)->Prop}
lemma basinChip (hg:Model D (z.landSpace p).e g) :
  Val D (z.chip p) (a:=λ _=>Type) (λt=>Rod.InkCell (g t)):=by
 apply Rod.inkTypeD
 · exact hg
 rfl
lemma basinFlagTy (hg:Model D (z.landSpace p).e g) :
  Val D (IPred (z.chip p)) (a:=λ _=>Type) (λt=>Rod.InkCell (g t)->Prop) :=
 ⟨λw=>rep_arr ((z.basinChip hg).get w) (rep_std _ Prop)⟩
lemma basinFlag (hg:Model D (z.landSpace p).e g)
  (hf:Val D f (a:=λt=>Rod.InkCell (g t)->Prop) F)
  (hc:Val D c (a:=λt=>Rod.InkCell (g t)) k) :
  Pin21.Rel D (c∈f) (λt=>F t (k t)):=by
 have ht:Val D (z.chip p) (a:=λ _=>Type) (λt=>Rod.InkCell (g t)):=by
  apply Rod.inkTypeD
  · exact hg
  rfl
 exact ⟨λw=>rep_truth (rep_ieval (ht.get w) (rep_std _ Prop) (hf.get w) (hc.get w))⟩
lemma basinPrune (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hf:Val D f (a:=λt=>Rod.InkCell (g t)->Prop) F) :
   Val D (z.prune f) (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t))
     (λt=>Atlas.prune (F t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hi
   · exact hf
 all_goals rfl
end
private abbrev FlagAxis:=(a:BerthAxis)×(Rod.InkCell a.1->Prop)
private abbrev FlagInput:=(a:FlagAxis)×Rod.InkCell a.1.1
private abbrev FlagYarn:=(a:FlagInput)×a.2.Vec a.1.1.2
lemma prune_on (h:c∈f) (x:z.yarn c):(z.prune f).hit x=x:=by
 let C0:=z.landAxis p z.L
 have g0:Model C0 (z.landSpace p).e (λt=>t.1):=modelStepLand selfModelLand
 let C1:Context FlagAxis:=Pin21.extend C0 f (z.basinFlagTy g0)
 have g1:Model C1 (z.landSpace p).e (λt=>t.1.1):=modelStepLand g0
 let C2:Context FlagInput:=Pin21.extend C1 c (z.basinChip g1)
 have g2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=modelStepLand g1
 have i2:Val C2 z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have c2:Val C2 c (a:=λt=>Rod.InkCell t.1.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 let D:Context FlagYarn:=Pin21.extend C2 x (Rod.inkVecTy g2 i2 c2)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hf:Val D f (a:=λt=>Rod.InkCell t.1.1.1.1->Prop) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hx:Val D x (a:=λt=>t.1.2.Vec t.1.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have hy:=Rod.inkValHit hg hi hi (z.basinPrune hg hi hf) hc hx
 revert h
 refine Claim.use (C:=D) ⟨_,impV ((z.basinFlag hg hf hc)) (eqV hy hx)⟩ ?_
 rintro ⟨⟨⟨_,f⟩,c⟩,x⟩ h;exact Atlas.prune_on (f:=f) (c:=c) h x
lemma prune_off (h:¬ c∈f) (x:z.yarn c):(z.prune f).hit x=0:=by
 let C0:=z.landAxis p z.L
 have g0:Model C0 (z.landSpace p).e (λt=>t.1):=modelStepLand selfModelLand
 let C1:Context FlagAxis:=Pin21.extend C0 f (z.basinFlagTy g0)
 have g1:Model C1 (z.landSpace p).e (λt=>t.1.1):=modelStepLand g0
 let C2:Context FlagInput:=Pin21.extend C1 c (z.basinChip g1)
 have g2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=modelStepLand g1
 have i2:Val C2 z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have c2:Val C2 c (a:=λt=>Rod.InkCell t.1.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 let D:Context FlagYarn:=Pin21.extend C2 x (Rod.inkVecTy g2 i2 c2)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hf:Val D f (a:=λt=>Rod.InkCell t.1.1.1.1->Prop) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hx:Val D x (a:=λt=>t.1.2.Vec t.1.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have hy:=Rod.inkValHit hg hi hi (z.basinPrune hg hi hf) hc hx
 revert h
 refine Claim.use (C:=D) ⟨_,impV (negV (z.basinFlag hg hf hc)) (eqV hy (Rod.inkValZero hg hi hc))⟩ ?_
 rintro ⟨⟨⟨_,f⟩,c⟩,x⟩ h;exact Atlas.prune_off (f:=f) (c:=c) h x
lemma prune_sends (f:z.Flag p) (L:z.soil p):(z.prune f).Sends L L:=by
 intro c _ m
 by_cases h:c∈f
 · rwa [prune_on _ h]
 · rw [prune_off _ h];simp
def placeFlag (f:IPred (z.k.fin p)):z.Flag p:=(by refine (imLand (adLand (z.landSpace p) f) _).pick ?_;exact (λρ c=>ρ.2 c.v))
end Params
namespace Atlas
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
variable {A:Atlas k₀ p n b} {I:Type} {c:A.Chip}
def zip (x y:c.Vec I):c.Vec (I ⊕ I):=Sum.elim x y
end Atlas
namespace Params
variable (z:Params)
def Strip (x:(fixed ℝ)):=0<=x/\x<=z.bar
lemma Width.strip {z:Params} {x} (h:z.Width x):z.Strip x:=⟨h.1,(z.gaps_d.2.lt_of_mod h.2 z.gaps.2.2.1.le).le⟩
def twin:=(by refine (obj (adLand start z.L) ?_);exact (λρ=>ρ.2 ⊕ ρ.2))
instance:HFinite z.twin:=by
 constructor
 have fin:=z.finite.out
 revert fin
 refine (askMass (adLand start z.L) _).use ?_
 rintro ⟨_,L⟩ f
 letI:Finite L:=f
 infer_instance
lemma multiple_twin:z.multiple z.twin=2:=by
 unfold multiple
 rw [div_eq_iff (by (linarith only [Settings.lge z.toSettings]))]
 have fin:=z.finite.out
 revert fin
 refine (askMass (adLand start z.L) _).use ?_
 rintro ⟨_,L⟩ f
 letI:Finite L:=f
 rw [Nat.card_sum];push_cast;ring
lemma modL:z.G.Mod (z.multiple z.L):=by rw [multiple_L];exact z.G.mod_one
lemma modTwin:z.G.Mod (z.multiple z.twin):=by rw [multiple_twin];exact Grow.twoBound _
variable [PrismAPI] {p:HPrime} {c:z.Cell p}
abbrev ground (p):=z.Land p z.twin
abbrev bigYarn (c:z.Cell p):=z.vec c z.twin
def zip (u v:z.yarn c):z.bigYarn c:=(by refine (imLand (adLand (adLand (adLand (z.landAxis p z.L) c) u) v) _).pick ?_;exact (λρ=>Atlas.zip ρ.1.2 ρ.2))
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {k:∀ t,Rod.InkCell (g t)} {X Y:∀ t,(k t).Vec (i t)}
lemma earthAxisB {I:NSA.Obj.{0}} {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   (hg:Model D (z.landSpace p).e g)
   (hI:Val D I (a:=λ _=>Type) i)
   : Val D (z.earth (p:=p) (I:=I)) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
    (λt=>Atlas.earth (Rod.InkChart (g t)) (i t)):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hI
 all_goals rfl
lemma seaAxisB {I:NSA.Obj.{0}} {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   (hg:Model D (z.landSpace p).e g)
   (hI:Val D I (a:=λ _=>Type) i)
   : Val D (z.sea (p:=p) (I:=I)) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
    (λt=>Atlas.sea (Rod.InkChart (g t)) (i t)):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hI
 all_goals rfl
lemma infAxisB {I:NSA.Obj.{0}} {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {X:z.Land p I} {F:∀ t:Γ,(Rod.InkChart (g t)).Land (i t)}
   {Y:z.Land p I} {G:∀ t:Γ,(Rod.InkChart (g t)).Land (i t)}
   (hg:Model D (z.landSpace p).e g)
   (hI:Val D I (a:=λ _=>Type) i)
   (hX:Val D X (a:=λt=>(Rod.InkChart (g t)).Land (i t)) F)
   (hY:Val D Y (a:=λt=>(Rod.InkChart (g t)).Land (i t)) G)
   : Val D (X⊓Y) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
       (λt=>F t⊓G t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hI
     · exact hX
   · exact hY
 all_goals rfl
lemma twinAxis (hi:Val D z.L (a:=λ _=>Type) i) :
   Val D z.twin (a:=λ _=>Type) (λt=>i t ⊕ i t):=by
 apply Rod.inkTypeD
 · apply pushV
   · exact emptyV
   · exact hi
 rfl
lemma zipAxis {x y:z.yarn c} (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hc:Val D c (a:=λt=>Rod.InkCell (g t)) k)
   (hx:Val D x (a:=λt=>(k t).Vec (i t)) X)
   (hy:Val D y (a:=λt=>(k t).Vec (i t)) Y) :
   Val D (z.zip x y) (a:=λt=>(k t).Vec (i t ⊕ i t)) (λt=>Atlas.zip (X t) (Y t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hc
     · exact hx
   · exact hy
 all_goals rfl
end
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX Filter
variable [PrismAPI]
abbrev Chassis.Bit (z:Chassis) (o:Obs z.G):=z.H.Pin o z.w
structure Pixel (z:Chassis) (p:HPrime) (o:Obs z.G) where
 cell:z.Cell p
 color:z.Bit o->z.yarn cell
 earth (x):(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.earth (color x))
structure Buoyant (z:Chassis) where
 master (p:HPrime):z.H.Zone z.w
 hot {p} (X:z.soil p):z.H.Zone z.w
 hotPair {p} (X:z.ground p):z.H.Zone (Knobs.prod z.w z.w)
 legal_master:Legal master
 legal_hot:Legal (@hot)
 legal_hotPair:Legal (@hotPair)
 germ (p o):Filter (Pixel z p o)
structure Boat extends Plates true where
 keelData:Buoyant toChassis
namespace Boat
variable (z:Boat)
abbrev master:=z.keelData.master
abbrev hot {p} := @Buoyant.hot _ _ z.keelData p
abbrev hotPair {p} := @Buoyant.hotPair _ _ z.keelData p
lemma legal_master:Legal z.master:=z.keelData.legal_master
lemma legal_hot:Legal (@hot _ z):=z.keelData.legal_hot
lemma legal_hotPair:Legal (@hotPair _ z):=z.keelData.legal_hotPair
def Sample (p o):=Pixel z.toChassis p o
abbrev Sample.cell {z:Boat} {p o} (ω:z.Sample p o):=Pixel.cell ω
abbrev Sample.color {z:Boat} {p o} (ω:z.Sample p o) :
 z.Bit o->z.yarn ω.cell:=Pixel.color ω
abbrev germ (p o):Filter (z.Sample p o):=z.keelData.germ p o
lemma color_earth {p o} (ω:z.Sample p o) (x):(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.earth (ω.color x)) :=
 Pixel.earth ω x
end Boat
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open NSA Params
variable [PrismAPI] {z:Params} {p:HPrime} {c:z.Cell p} {I J:NSA.Obj.{0}}
def Same (X:z.Land p I) (x y:z.vec c I):Prop :=
 (OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds X (x - y))
namespace Same
variable {X Y:z.Land p I} {x y x' y':z.vec c I}
lemma diff (h:Same X x y):(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds X (x - y)):=h
lemma symm (h:Same X x y):Same X y x:=by
 simpa [Same] using Land.holds_zero.sub h.diff
lemma trans (h:Same X x y) (k:Same X y y'):Same X x y':=by
 simpa [Same] using h.diff.add k.diff
lemma mono (h:Same X x y) (l:X<=Y):Same Y x y:=h.diff.mono l
lemma sub (h:Same X x y) (k:Same X x' y'):Same X (x-x') (y-y'):=by
 rw [Same,sub_sub_sub_comm]
 exact h.diff.sub k.diff
lemma hit {r:z.Rod p I J} {V:z.Land p J}
  (h:Same X x y) (l:r.Sends X V):Same V (r.hit x) (r.hit y):=by
 rw [Same,← Rod.hit_sub]
 exact l h.diff
lemma holds (h:Same X x y):(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds X x)↔(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds X y) :=
 ⟨λm=>by simpa using h.symm.diff.add m,
  λm=>by simpa using h.diff.add m⟩
private lemma twinTransfer {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
  {C:∀ t,Rod.InkCell (g t)} {X Y U V:∀ t,(C t).Vec (i t)}
  {x y u v:z.yarn c}
  (hg:Model D (z.landSpace p).e g)
  (hi:Val D z.L (a:=λ _=>Type) i)
  (hc:Val D c (a:=λt=>Rod.InkCell (g t)) C)
  (hx:Val D x (a:=λt=>(C t).Vec (i t)) X)
  (hy:Val D y (a:=λt=>(C t).Vec (i t)) Y)
  (hu:Val D u (a:=λt=>(C t).Vec (i t)) U)
  (hv:Val D v (a:=λt=>(C t).Vec (i t)) V) :
  Pin21.Rel D (Same z.sea x y->Same z.sea u v->Same z.sea (z.zip x u) (z.zip y v))
   (λt =>
    Atlas.landHas (Atlas.sea (Rod.InkChart (g t)) (i t)) (X t - Y t) →
    Atlas.landHas (Atlas.sea (Rod.InkChart (g t)) (i t)) (U t - V t) →
    Atlas.landHas (Atlas.sea (Rod.InkChart (g t)) (i t ⊕ i t))
     (Atlas.zip (X t) (U t) - Atlas.zip (Y t) (V t))):=by
 have ht:=z.twinAxis hi
 have hX:=z.seaVal hg hi
 have hY:=z.seaAxisB hg ht
 have hA:=Rod.inkValSub hg hi hc hx hy
 have hB:=Rod.inkValSub hg hi hc hu hv
 have hC:=Rod.inkValSub hg ht hc (z.zipAxis hg hi hc hx hu) (z.zipAxis hg hi hc hy hv)
 exact impV (Rod.inkHolds hg hi hc hX hA)
  (impV (Rod.inkHolds hg hi hc hX hB) (Rod.inkHolds hg ht hc hY hC))
private lemma twinRel {g:Rod.InkHub} {I:Type} {C:Rod.InkCell g}
  (x y u v:C.Vec I) :
  Atlas.landHas (Atlas.sea (Rod.InkChart g) I) (x - y) →
  Atlas.landHas (Atlas.sea (Rod.InkChart g) I) (u - v) →
  Atlas.landHas (Atlas.sea (Rod.InkChart g) (I ⊕ I)) (Atlas.zip x u - Atlas.zip y v):=by
 intro h k
 rw [Atlas.landHas,Atlas.sea,WPrism.mem_lanes] at h k ⊢
 rintro (i|i)
 · exact h i
 · exact k i
private abbrev FtScoreSameZip0:=(a:BerthAxis)×Rod.InkCell a.1
private abbrev FtScoreSameZip1:=(a:FtScoreSameZip0)×a.2.Vec a.1.2
private abbrev FtScoreSameZip2:=(a:FtScoreSameZip1)×a.1.2.Vec a.1.1.2
private abbrev FtScoreSameZip3:=(a:FtScoreSameZip2)×a.1.1.2.Vec a.1.1.1.2
private abbrev FtScoreSameZip4:=(a:FtScoreSameZip3)×a.1.1.1.2.Vec a.1.1.1.1.2
set_option maxHeartbeats 500000 in
lemma zip {x y u v:z.yarn c} (h:Same z.sea x y) (k:Same z.sea u v) :
  Same z.sea (z.zip x u) (z.zip y v):=by
 let C0:=z.landAxis p z.L
 have gm0:Model C0 (z.landSpace p).e (λt=>t.1):=⟨λw=>(z.landSpace p).sound w.1⟩
 let C1:Context FtScoreSameZip0:=Pin21.extend C0 c (z.basinChip gm0)
 have gm1:Model C1 (z.landSpace p).e (λt=>t.1.1):=⟨λw=>(z.landSpace p).sound w.1.1⟩
 have i1:Val C1 z.L (a:=λ _=>Type) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have c1:Val C1 c (a:=λt=>Rod.InkCell t.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 let C2:Context FtScoreSameZip1:=Pin21.extend C1 x (Rod.inkVecTy gm1 i1 c1)
 have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 have i2:Val C2 z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have c2:Val C2 c (a:=λt=>Rod.InkCell t.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 let C3:Context FtScoreSameZip2:=Pin21.extend C2 y (Rod.inkVecTy gm2 i2 c2)
 have gm3:Model C3 (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have i3:Val C3 z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have c3:Val C3 c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 let C4:Context FtScoreSameZip3:=Pin21.extend C3 u (Rod.inkVecTy gm3 i3 c3)
 have gm4:Model C4 (z.landSpace p).e (λt=>t.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
 have i4:Val C4 z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have c4:Val C4 c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 let D:Context FtScoreSameZip4:=Pin21.extend C4 v (Rod.inkVecTy gm4 i4 c4)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hx:Val D x (a:=λt=>t.1.1.1.1.2.Vec t.1.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hy:Val D y (a:=λt=>t.1.1.1.1.2.Vec t.1.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hu:Val D u (a:=λt=>t.1.1.1.1.2.Vec t.1.1.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hv:Val D v (a:=λt=>t.1.1.1.1.2.Vec t.1.1.1.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 revert h k
 refine Claim.use (C:=D) ⟨_,twinTransfer hg hi hc hx hy hu hv⟩ ?_
 intro t
 exact twinRel (g:=t.1.1.1.1.1.1) (I:=t.1.1.1.1.1.2) (C:=t.1.1.1.1.2)
  t.1.1.1.2 t.1.1.2 t.1.2 t.2
end Same
end OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
open HMeasure Filter Classical
variable [PrismAPI] (z:Params) {p:HPrime}
def Dry (f:z.Flag p):Prop :=
 (AlmostLE z.G.v (heval (z.cloud p) (z.shade f)) 0)
private lemma basinAdd {U:NSA.Obj.{0}} {f g:U->fixed ℝ}
  (a:Native f) (b:Native g):Native (λc=>f c+g c):=by
 obtain ⟨F,rfl⟩:=a.unpack
 obtain ⟨G,rfl⟩:=b.unpack
 refine (askMass (adLand (adLand (adLand start U) F) G) _).use ?_
 intro t
 exact ⟨λc=>t.1.2 c+t.2 c,λ _=>rfl⟩
private lemma basinEmpty (U:NSA.Obj.{0}):∃ f:IPred U, ∀ c,c∉f:=by
 refine (askMass (adLand start U) _).use ?_
 intro t
 exact ⟨λ _=>False,λ _=>id⟩
private lemma basinUnion {U:NSA.Obj.{0}} (f g:IPred U) :
  ∃ u:IPred U, ∀ c,c∈u↔c∈f\/c∈g:=by
 refine (askMass (adLand (adLand (adLand start U) f) g) _).use ?_
 intro t
 exact ⟨λc=>t.1.2 c\/t.2 c,λ _=>Iff.rfl⟩
lemma dry_empty:∃ f:z.Flag p,z.Dry f:=by
 obtain ⟨f,hf⟩:=basinEmpty (z.chip p)
 refine ⟨f, ?_⟩
 have h:z.shade f=λ _=>0:=funext λc=>if_neg (hf c)
 rw [Dry,h,heval_zero]
 exact AlmostLE.of_le le_rfl
variable {z}
lemma Dry.union {f g:z.Flag p} (h:z.Dry f) (k:z.Dry g) :
  ∃ u:z.Flag p,z.Dry u /\ ∀ c,c∈u↔c∈f\/c∈g:=by
 obtain ⟨u,hu⟩:=basinUnion f g
 refine ⟨u,?_,hu⟩
 have b:heval (z.cloud p) (z.shade u) ≤
   heval (z.cloud p) (z.shade f)+heval (z.cloud p) (z.shade g):=by
  rw [←eval_addNative (z.cloud p) (z.shade_native f) (z.shade_native g)]
  refine eval_monoNative _ (z.shade_native u) (basinAdd (z.shade_native f) (z.shade_native g)) ?_
  intro c
  simp only [shade,hu]
  split_ifs <;> norm_num <;> grind
 unfold Dry at *
 (apply AlmostLE.absorb k h;linarith only [b])
variable (z) {I:NSA.Obj.{0}}
def widen (X:z.Land p I) (f:z.Flag p):z.Land p I :=
 (by refine (imLand (adLand (adLand (z.landAxis p I) f) X) _).pick ?_;exact (λρ c=>if ρ.1.2 c then ⊤ else ρ.2 c))
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {X Y:z.Land p I} {K L:∀ t,(Rod.InkChart (g t)).Land (i t)}
 {f:z.Flag p} {F:∀ t,Rod.InkCell (g t)->Prop}
 {c:z.Cell p} {k:∀ t,Rod.InkCell (g t)}
lemma widenAxisB (hg:Model D (z.landSpace p).e g)
   (hi:Val D I (a:=λ _=>Type) i)
   (hf:Val D f (a:=λt=>Rod.InkCell (g t)->Prop) F)
   (hX:Val D X (a:=λt=>(Rod.InkChart (g t)).Land (i t)) K) :
   Val D (z.widen X f) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
     (λt c=>if F t c then ⊤ else K t c):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hi
     · exact hf
   · exact hX
 all_goals rfl
lemma densityAxisB {a:Γ->ℝ} (hg:Model D (z.landSpace p).e g)
  (hi:Val D I (a:=λ _=>Type) i)
  (hX:Val D X (a:=λt=>(Rod.InkChart (g t)).Land (i t)) K)
  (hY:Val D Y (a:=λt=>(Rod.InkChart (g t)).Land (i t)) L)
  (hc:Val D c (a:=λt=>Rod.InkCell (g t)) k)
  (ha:Val D z.area (a:=λ _=>ℝ) a) :
  Val D (z.density X Y c) (a:=λ _=>ℝ)
    (λt=>Atlas.len (K t) (L t) (k t)/(k t).cell.b/a t):=by
 let r:fixed ℝ :=
  (by refine (imLand (adLand (adLand (adLand (z.landAxis p I) X) Y) c) (fixed ℝ)).pick ?_
      exact λt=>Atlas.len t.1.1.2 t.1.2 t.2)
 have h:Val D r (a:=λ _=>ℝ) (λt=>Atlas.len (K t) (L t) (k t)):=by
  apply dataD
  · apply pushV
    · apply pushV
      · apply pushV
        · apply pushV
          · exact hg
          · exact hi
        · exact hX
      · exact hY
    · exact hc
  all_goals rfl
 exact mapV₂ (u:=λx y:ℝ=>x/y)
  (mapV₂ (u:=λx y:ℝ=>x/y) h (z.cellFreqVal hg hc)) ha
end
private abbrev FtScoreWidenLow0:=(a:BerthAxis)×(Rod.InkChart a.1).Land a.2
private abbrev FtScoreWidenLow1:=(a:FtScoreWidenLow0)×(Rod.InkCell a.1.1->Prop)
lemma le_widen (X:z.Land p I) (f:z.Flag p):X<=z.widen X f:=by
 let C0:=z.landAxis p I
 let C1:Context FtScoreWidenLow0:=adLand C0 X
 have gm1:Model C1 (z.landSpace p).e (λt=>t.1.1):=⟨λw=>(z.landSpace p).sound w.1.1⟩
 let D:Context FtScoreWidenLow1:=Pin21.extend C1 f (z.basinFlagTy gm1)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 have hi:Val D I (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hX:Val D X (a:=λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hf:Val D f (a:=λt=>(Rod.InkCell t.1.1.1->Prop)) (λt=>t.2):=⟨λw=>w.2⟩
 have hw:=z.widenAxisB hg hi hf hX
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi hX hw⟩ ?_
 exact λ _ c=>by dsimp;split <;> simp
private abbrev FtScoreWidenHold0:=(a:BerthAxis)×(Rod.InkChart a.1).Land a.2
private abbrev FtScoreWidenHold1:=(a:FtScoreWidenHold0)×(Rod.InkCell a.1.1->Prop)
private abbrev FtScoreWidenHold2:=(a:FtScoreWidenHold1)×Rod.InkCell a.1.1.1
private abbrev FtScoreWidenHold3:=(a:FtScoreWidenHold2)×a.2.Vec a.1.1.1.2
lemma holds_widen {X:z.Land p I} {f:z.Flag p} {c:z.Cell p} {u:z.vec c I}
  (h:c∉f->(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds X u)) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds (z.widen X f) u):=by
 let C0:=z.landAxis p I
 let C1:Context FtScoreWidenHold0:=adLand C0 X
 have gm1:Model C1 (z.landSpace p).e (λt=>t.1.1):=⟨λw=>(z.landSpace p).sound w.1.1⟩
 let C2:Context FtScoreWidenHold1:=Pin21.extend C1 f (z.basinFlagTy gm1)
 have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 let C3:Context FtScoreWidenHold2:=Pin21.extend C2 c (z.basinChip gm2)
 have gm3:Model C3 (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have i3:Val C3 I (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have c3:Val C3 c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 let D:Context FtScoreWidenHold3:=Pin21.extend C3 u (Rod.inkVecTy gm3 i3 c3)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
 have hi:Val D I (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hX:Val D X (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hf:Val D f (a:=λt=>(Rod.InkCell t.1.1.1.1.1->Prop)) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hu:Val D u (a:=λt=>t.1.2.Vec t.1.1.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have hw:=z.widenAxisB hg hi hf hX
 revert h
 refine Claim.use (C:=D) ⟨_,impV (impV (negV (z.basinFlag hg hf hc))
  (Rod.inkHolds hg hi hc hX hu)) (Rod.inkHolds hg hi hc hw hu)⟩ ?_
 rintro ⟨⟨⟨⟨_,X⟩,f⟩,c⟩,u⟩ h
 unfold Atlas.landHas
 dsimp
 split
 · exact Submodule.mem_top
 · exact h ‹_›
private abbrev FtScoreWidenHigh0:=(a:BerthAxis)×(Rod.InkChart a.1).Land a.2
private abbrev FtScoreWidenHigh1:=(a:FtScoreWidenHigh0)×(Rod.InkCell a.1.1->Prop)
private abbrev FtScoreWidenHigh2:=(a:FtScoreWidenHigh1)×Rod.InkCell a.1.1.1
private abbrev FtScoreWidenHigh3:=(_:FtScoreWidenHigh2)×ℝ
private lemma widenOrdinary {g:Rod.InkHub} {J:Type}
  (X:(Rod.InkChart g).Land J) (f:Rod.InkCell g->Prop) (c:Rod.InkCell g)
  (a:ℝ) :
  let A:=Rod.InkChart g
  let R:=λY=>Atlas.len (Atlas.sea A J) Y c/c.cell.b/a
  let Y:A.Land J:=λd=>if f d then ⊤ else X d
  (f c->R (Y⊓Atlas.earth A J)=R (Atlas.earth A J)) ∧
  (¬ f c->R (Y⊓Atlas.earth A J)=R (X⊓Atlas.earth A J)):=by
 dsimp only [Atlas.len,Pi.inf_apply]
 split_ifs with h
 · simp [h]
 · simp [h]
set_option maxHeartbeats 460000 in
private lemma wider_bound (X:z.Land p I) (f:z.Flag p)
   (c:z.Cell p) :
   z.density z.sea (z.widen X f⊓z.earth) c ≤
    z.density z.sea (X⊓z.earth) c +
     z.density (I:=I) z.sea z.earth c*z.shade f c:=by
 have hcases :
    (c∈f->z.density z.sea (z.widen X f⊓z.earth) c =
     z.density (I:=I) z.sea z.earth c) ∧
    (c∉f->z.density z.sea (z.widen X f⊓z.earth) c =
     z.density z.sea (X⊓z.earth) c):=by
   let C0:=z.landAxis p I
   let C1:Context FtScoreWidenHigh0:=adLand C0 X
   have gm1:Model C1 (z.landSpace p).e (λt=>t.1.1):=⟨λw=>(z.landSpace p).sound w.1.1⟩
   let C2:Context FtScoreWidenHigh1:=Pin21.extend C1 f (z.basinFlagTy gm1)
   have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
   let C3:Context FtScoreWidenHigh2:=Pin21.extend C2 c (z.basinChip gm2)
   let D:Context FtScoreWidenHigh3:=adLand C3 z.area
   have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
   have hi:Val D I (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
   have hX:Val D X (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
   have hf:Val D f (a:=λt=>(Rod.InkCell t.1.1.1.1.1->Prop)) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
   have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
   have ha:Val D z.area (a:=λ _=>ℝ) (λt=>t.2):=⟨λw=>w.2⟩
   have hw:=z.widenAxisB hg hi hf hX
   have hb:=z.basinFlag hg hf hc
   have he:=z.earthAxisB hg hi
   have hs:=z.seaAxisB hg hi
   have hD:=z.densityAxisB hg hi hs (z.infAxisB hg hi hw he) hc ha
   have hE:=z.densityAxisB hg hi hs he hc ha
   have hF:=z.densityAxisB hg hi hs (z.infAxisB hg hi hX he) hc ha
   refine Claim.use (C:=D) ⟨_,andV (impV hb (eqV hD hE)) (impV (negV hb) (eqV hD hF))⟩ ?_
   intro t
   exact widenOrdinary (g:=t.1.1.1.1.1) (J:=t.1.1.1.1.2) t.1.1.1.2 t.1.1.2 t.1.2 t.2
 by_cases h:c∈f
 · rw [hcases.1 h,shade,if_pos h,mul_one]
   exact le_add_of_nonneg_left (z.density_nonneg ..)
 rw [hcases.2 h,shade,if_neg h,mul_zero,add_zero]
lemma dry_widen [HFinite I] (_hp:z.Has p) (mi:z.G.Mod (z.multiple I))
  {f:z.Flag p} (h:z.Dry f) (X:z.Land p I) :
  (AlmostLE z.G.v (z.vol z.sea (z.widen X f⊓z.earth)) (z.vol z.sea (X⊓z.earth))):=by
 obtain ⟨w,k⟩:∃ w:z.Cell p, ∀ c:z.Cell p,z.density (I:=I) z.sea z.earth c ≤
   z.density (I:=I) z.sea z.earth w:=by
  exact basinMax (z.native_density z.sea z.earth)
 let M:=z.density (I:=I) z.sea z.earth w
 have m:z.G.Mod M:=by
  unfold M;rw [density_all]
  have b:z.G.Mod z.bar:=z.gaps.2.2.2.1.mono z.rG.le
  have c:z.G.Mod p.log⁻¹:=Scale.Mod.of_between (show z.G.Mod 2 from Grow.twoBound _)
   (inv_pos.mpr p.log_pos).le
   ((inv_le_comm₀ p.log_pos zero_lt_two).mpr (by simpa only [one_div] using p.log_bounds.1))
  have m:z.G.Mod (z.wideMaster/p.log):=by
   rw [wideMaster,div_eq_mul_inv]
   exact (b.pow 2).mul c
  exact (mi.mul ((z.run_master p).2.bounded m)).mul
   ((z.beats_full p w).bounded ((Grow.twoBound _).mulOne b))
 have l:z.vol z.sea (z.widen X f⊓z.earth) ≤
   z.vol z.sea (X⊓z.earth)+M*heval (z.cloud p) (z.shade f):=by
  have b (c):z.density z.sea (z.widen X f⊓z.earth) c ≤
    z.density z.sea (X⊓z.earth) c+M*z.shade f c :=
   (z.wider_bound X f c).trans (by
    gcongr
    · unfold shade;split <;> norm_num
    · exact k c)
  unfold vol
  rw [←eval_mulNative (z.cloud p) M (z.shade_native f),
   <-eval_addNative (z.cloud p) (z.native_density _ _) (native_mul_const M (z.shade_native f))]
  exact eval_monoNative _ (z.native_density _ _)
   (basinAdd (z.native_density _ _) (native_mul_const M (z.shade_native f))) b
 have pos:0<=M:=z.density_nonneg ..
 unfold Dry at h
 have v:=h.mul_left_nonneg pos m
 rw [mul_zero] at v
 exact v.balance (by linarith only [l])
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX Filter Params
variable [PrismAPI]
class Fair (z:Boat):Prop extends
  SectionPage z.toPlates,ColdPage z.toPlates,PlusPage z.toPlates where
 sharp_eq:z.sharp=z.G
 space:z.roomy=true
 unit_pos:0<z.unit
 dim_strip {x}:z.Strip x->(z.v x).dim=z.unit*z.G.res x
 under {x}:z.Strip x -> ∀ {p},z.red₂ p (z.v x)<=z.master p
 hot_le {p} (X:z.soil p):z.hot X<=z.master p
 hotPair_le {p} (X:z.ground p) :
  z.hotPair X<=(z.master p).prod (z.master p)
 dim_hot {p}:z.Has p -> ∀ {X:z.soil p},z.sea<=X →
  (AlmostEq z.G.v (((z.hot X).dim/z.unit).val) (z.vol z.sea (X⊓z.earth)))
 dim_hotPair {p}:z.Has p -> ∀ {X:z.ground p},z.sea<=X →
  (AlmostEq z.G.v (((z.hotPair X).dim/z.unit).val) (z.vol z.sea (X⊓z.earth)))
 hot_sea {p}:z.Has p->z.hot (p:=p) z.sea = ⊥
 hot_earth {p}:z.Has p->z.hot (p:=p) z.earth=z.master p
 color_iff {p o} {x:z.Bit o}:z.Has p -> ∀ {X:z.soil p},z.sea<=X →
  ((z.master p).contains x) →
  (((z.hot X).contains x) ↔ ∀ᶠ ω in z.germ p o,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds X (ω.color x)))
 pair_color_iff {p o} {x y:z.Bit o}:z.Has p -> ∀ {X:z.ground p},z.sea<=X →
  (z.master p).contains x->(z.master p).contains y →
  ((z.hotPair X).contains (x.pair y) ↔
   ∀ᶠ ω in z.germ p o,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds X (z.zip (ω.color x) (ω.color y))))
 color_add {p o} {x y:z.Bit o}:z.Has p →
  (z.master p).contains x->(z.master p).contains y →
  ∀ᶠ ω in z.germ p o,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.sea (ω.color (x+y) - (ω.color x+ω.color y)))
 hot_roll {p o} {x:z.Bit o} {d:z.Pulse p} {t} :
  z.Has p->z.Plays d t -> ∀ {X:z.soil p},
  z.sea<=X->(z.master p).contains x →
  ((z.hot X).contains (x.roll t)↔(z.hot ((z.time d).pull X)).contains x)
 clears {p x} {j:(fixed ℕ)} :
  z.Has p->z.Strip x->j<=z.countMaster p->(AlmostLE z.G.v x (z.fare p j)) →
  z.red₂ p (z.v x)⊓z.hot (p:=p) (z.crates j) = ⊥
 color_track {p x y A o} {i:z.Bit o} :
  z.Has p->z.Pass x y A →
  (z.master p).contains i->(z.master p).contains (z.H.act (z.track A) i) →
  ∀ᶠ ω in z.germ p o,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.sea ((z.nib A).hit (ω.color i) -
   ω.color (z.H.act (z.track A) i)))
 color_prune {p o} {U:z.H.Zone z.w} {i:z.Bit o} :
  z.Has p->U<=z.master p->U.contains i →
  ∀ f:IPred (z.k.fin p), ∃ j,U.contains j ∧
   ∀ᶠ ω in z.germ p o,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.sea ((z.prune (z.placeFlag f)).hit (ω.color i) - ω.color j))
 monochrome {p s x} :
  z.Has p->(z.Live s\/z.Extra s)->z.Width x →
  z.red₂ p (z.ev s x).ker.zone<=z.hot (p:=p) (z.ghost s⊔z.sea)
 duplex {p s x y A o} {i j:z.Bit o} :
  z.Has p->z.Live s->z.Width x->z.Width y->z.CheapB A →
  (z.red₂ p (z.MM s x y A)).contains (i.pair j) →
  ∀ {r:z.Pen p} {e},z.Note s r (z.atPrime p A) →
   ((z.stroke e).pen*r).Sends (z.plain s) (z.plain s) →
   ∀ᶠ ω in z.germ p o,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds ((z.stroke e).pen.pull ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) (z.plain s)))) (r.hit (ω.color i) - ω.color j))
namespace Boat
export Fair (sharp_eq space unit_pos dim_strip under hot_le hotPair_le dim_hot dim_hotPair
 hot_sea hot_earth color_iff pair_color_iff color_add hot_roll clears color_track color_prune
 monochrome duplex)
variable (z:Boat) [Fair z]
example:SectionPage z.toPlates:=inferInstance
example:z.roomy=true:=z.space
variable {p:HPrime}
lemma color_zero {o} (hp:z.Has p) :
  ∀ᶠ ω in z.germ p o,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.sea (ω.color 0)) :=
 (z.color_iff hp le_rfl (Zone.zero_mem _)).mp (Zone.zero_mem _)
lemma color_sub {o} {x y:z.Bit o} (hp:z.Has p)
  (m:((z.master p).contains x)) (n:((z.master p).contains y)) :
  ∀ᶠ ω in z.germ p o,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.sea (ω.color (x-y) - (ω.color x - ω.color y))):=by
 filter_upwards [z.color_add hp (Zone.sub_mem _ m n) n] with ω h
 rw [sub_add_cancel] at h
 rw [sub_sub_eq_add_sub]
 simpa using z.sea.holds_zero.sub h
lemma hot_mono (hp:z.Has p) {X Y:z.soil p} (h:z.sea<=X) (l:X<=Y) :
  z.hot X<=z.hot Y:=by
 intro _ x hx
 have m:=z.hot_le _ hx
 exact (z.color_iff hp (h.trans l) m).mpr
  (((z.color_iff hp h m).mp hx).mono (λ _ hm=>hm.mono l))
lemma hot_inf (hp:z.Has p) {X Y:z.soil p} (h:z.sea<=X) (k:z.sea<=Y) :
  z.hot (X⊓Y)=z.hot X⊓z.hot Y:=by
 have l:=le_inf h k
 refine le_antisymm (le_inf (z.hot_mono hp l inf_le_left) (z.hot_mono hp l inf_le_right)) ?_
 intro _ x hx
 rw [Zone.mem_inf] at hx
 have m:=z.hot_le _ hx.1
 simpa [z.color_iff hp l m,z.color_iff hp h m,z.color_iff hp k m,eventually_and] using hx
lemma gap_hot (hp:z.Has p) {X Y:z.soil p}
  (h:z.sea<=X) (l:X<=Y) (k:Y<=X⊔z.earth) :
  (AlmostEq z.G.v ((((z.hot Y).dim - (z.hot X).dim)/z.unit).val) (z.vol X Y)):=by
 rw [sub_div]
 have t:=z.dim_hot hp (h.trans l)
 rw [← z.vol_add (link_ground le_rfl (le_inf (h.trans l) Land.sea_earth)
   (inf_le_right.trans le_sup_right)) (le_inf h Land.sea_earth) (inf_le_inf_right _ l),
   vol_trim l k] at t
 rw [Scale.R.val_sub]
 exact (t.sub (z.dim_hot hp h)).trans (AlmostEq.fromEq (by ring))
end Boat
end RankCircuits.Square
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {s:Slot} (hp:z.Has p) (hs:z.Live s)
lemma beats_one (p):z.Beats (p:=p) (z.rhythm 1) (z.bar/4):=by
 convert z.beats_rhythm (p:=p) 1 (by norm_num;(exact Scale.mod_std _ _))
 simp
lemma buoyLeG:z.buoy<=z.G :=
 (B35.gap z.gaps_buoy.2 z.on_r.2).trans (z.on_h.2.le.trans z.on_G.2.1.le)
lemma fullBillMod (hp:z.Has p) (hs:z.Live s):z.d.Mod (z.load (z.fullBill s p)):=by
 rw [fullBill,load_add]
 exact (z.sep29 hs hp).add (z.ratio29 hs)
lemma askModD (hp:z.Has p) (hs:z.Live s):z.d.Mod (z.ask p s) :=
 AlmostEq.grow (Scale.Tiny.mono (z.ask_approx hp s).symm z.dLeG)
  ((z.t29 hs).mul (z.log29 hp))
lemma pitchModD (hs:z.Live s) {c:z.Cell p} (k:c.Lit s):z.d.Mod (c.pitch s) :=
 B35.down ((B35.twoMod z.d).mul hs.mod.1) (s.a_pos.trans (k.pitch hs).1).le
  ((k.pitch hs).2.le.trans s.b_le)
include hp hs
lemma stroke_one_ballast (a) {x} (m:z.buoy.Mod (z.load x)) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 1) (z.berth (p:=p) s a))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast x) (z.berth s a)):=by
 refine z.gust_vs_ballast (λc k => ?_)
 let y:=z.ask p s*a.flag+z.fare p x
 have fee:z.buoy.Mod (z.fare p x):=by
  rw [fare_eq]
  exact m.mul ((z.log29 hp).mono z.gaps_buoy.1.le)
 have my:z.buoy.Mod y :=
  (((z.askModD hp hs).mono z.gaps_buoy.1.le).mul
   (B35.unit z.buoy (flag_le a).1 (flag_le a).2)).add fee
 have pos:=s.a_pos.trans (k.pitch hs).1
 have mi:z.buoy.Mod ((c.pitch s)⁻¹) :=
  B35.down (hs.mod.2.1.mono z.gaps_buoy.1.le) (inv_nonneg.mpr pos.le)
   (inv_anti₀ s.a_pos (k.pitch hs).1.le)
 have m4:z.buoy.Mod 4:=by
  convert (B35.twoMod z.buoy).add (B35.twoMod z.buoy) using 1
  norm_num
 have e:z.buoy.Tiny (c.height (z.rhythm 1 c) - z.bar/4) :=
  Scale.Tiny.mono (z.beats_one p c) z.buoyLeG
 have bound:=B35.far (m4.mul ((my.mul mi).sub e.mod)) z.gaps_buoy.2 z.gaps.2.2.1
 change y<=c.height (z.rhythm 1 c)*c.pitch s
 rw [← div_le_iff₀ pos,div_eq_mul_inv]
 linarith only [bound]
lemma one_inward {a b} (ha:z.Light a) (hb:z.Light b) :
    (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 1) (z.berth (p:=p) s a))<=z.berth s b:=by
  refine ((z.stroke 1).mono (z.berth_high s a)).trans (le_trans ?_ (z.berth_low s b))
  rw [Wind.swap,Wind.le_left,←Wind.mul,←z.ballast_neg,←z.ballast_add]
  exact z.stroke_one_ballast hp hs _ (by
    rw [z.load_add]
    have sub:z.buoy.Mod (z.load (-(a.shift - z.fullBill s p))):=by
      unfold load
      rw [neg_sub,load_sub_cast,sub_div]
      exact ((z.fullBillMod hp hs).mono z.gaps_buoy.1.le).sub ha
    first | exact sub.add hb | exact Scale.Mod.add hb sub)
lemma stroke_inward {a b} (ha:z.Light a) (hb:z.Light b)
  {i j} (g:i<j) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke j) (z.berth (p:=p) s a))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke i) (z.berth s b)):=by
 refine (z.stroke_anti (show i+1<=j by (revert g;refine (askMass (adLand (adLand start i) j) _).use ?_;rintro ⟨⟨_,i⟩,j⟩ g);omega) _).trans ?_
 rw [stroke_add,Wind.mul]
 exact (z.stroke i).mono (z.one_inward hp hs ha hb)
lemma stroke_le {a b} (ha:z.Light a) (hb:z.Light b) {i} (g:1 <= i) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke i) (z.berth (p:=p) s a))<=z.berth s b :=
 (z.stroke_anti g _).trans (z.one_inward hp hs ha hb)
lemma master_plain :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast (z.countMaster p)) (z.plain (p:=p) s))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) (z.plain s)):=by
 refine z.ballast_vs_gust (λc k => ?_)
 have l:z.wideMaster<=z.fare p (z.countMaster p):=(z.fare_step ..).1
 rw [flag_canon,mul_one]
 have pitch:=z.pitchModD hs k
 have e:z.d.Tiny (c.height (z.rhythm 8 c) - 2*z.bar) :=
  Scale.Tiny.mono (z.beats_full p c) z.dLeG
 have small:=(B35.far ((z.askModD hp hs).add (e.mod.mul pitch)) z.gaps_d.2 z.gaps.2.2.1).le
 have cap:=(B35.far (((B35.twoMod z.d).mul pitch).add z.d.mod_one) z.gaps_d.2 z.gaps.2.2.1).le
 apply le_trans _ l
 unfold wideMaster
 linarith only [small,mul_le_mul_of_nonneg_left cap z.gaps.2.2.1.le]
lemma sea_plain:z.sea<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) (z.plain (p:=p) s)):=by
 have e:z.earth<=z.plain (p:=p) s:=by rw [plain_eq];exact le_sup_left
 rw [sea_formula]
 exact sup_le ((Wind.mono _ e).trans (z.master_plain hp hs)) (Wind.mono _ e)
lemma sea_berth {a} (ha:z.Light a) {i} (l:i<8) :
  z.sea<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke i) (z.berth (p:=p) s a)) :=
 (z.sea_plain hp hs).trans (z.stroke_inward hp hs (Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le) ha l)
omit hp hs in
lemma plain_roof {K:z.soil p} (h:z.ghost s<=K) :
 z.plain s<=K⊔z.earth:=by rw [plain_eq,sup_comm];exact sup_le_sup h le_rfl
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open DeskTheory
namespace Params
variable (z:Params) {p:HPrime} {s:Slot}
variable [PrismAPI]
def lint (s p) :=
 z.load (z.sepBill s p)*(p.log*(2*z.bar)+1/z.n)*(z.k.dg*hexp (-z.n))
lemma lint_tiny (hp:z.Has p) (hs:z.Live s):(AlmostEq z.G.v (z.lint s p) 0):=by
 have x:z.k.dg*hexp (-z.n)=hexp (-(z.n - hlog z.k.dg)):=by
  have l:0<z.k.dg:=by (linarith only [NF.dg_ge z.k])
  (revert l;refine (askMass (adLand (adLand start z.k) z.n) _).use ?_;rintro ⟨⟨_,k⟩,n⟩ l);rw [neg_sub,Real.exp_sub,Real.exp_log l,Real.exp_neg,div_eq_mul_inv]
 unfold lint;rw [x]
 have r:=z.fits.log_dg
 have pT:0<(z.T:Hy ℝ):=lt_of_le_of_ne (trop_hnatCast _) z.bounds.1.nonzero.symm
 have big:Much z.G.v 1 (z.n:Hy ℝ) :=
  ((Grow.notSmall (one_le_pow₀ (z.bounds.1.le_one pT))).trans_much z.bounds.2).shrink z.sharp_ge
 have sm:=r.mono (z.ur.le.trans z.rG.le)
 have u:Much z.G.v 1 ((z.n:Hy ℝ) - hlog z.k.dg):=by
  intro h
  exact big (by simpa only [sub_add_cancel] using Grow.add h sm)
 have e:=inv_large _ (sub_pos.mpr (big.lt_of_mod sm z.on_n.1.le))
 have b:=(z.sep29 hs hp).mono z.dLeG
 have c:=(z.log_mod p hp).mono (z.ur.le.trans z.rG.le)
 have d:=(show z.G.Mod 2 from Grow.twoBound _).mul (z.on_r.2.mono z.rG.le)
 exact AlmostEq.ofTiny (Much.tiny_by (u.invTiny.of_bound e.1.le e.2)
  (b.mul ((c.mul d).add (z.n29.mono z.dLeG))))
private lemma lint_scale_at (p:HPrime) (j:fixed ℕ) :
  z.load j*(p.log*(2*z.bar)+1/z.n)*(z.k.dg*hexp (-z.n))*z.area=(by refine (imLand (adLand (z.landAxis p z.L) j) _).pick ?_;exact (λρ=>(ρ.1.1.2 ρ.1.1.1.1.1.2).lint ρ.1.2 ρ.2)):=by
 have hn:=z.n_pos
 revert hn
 refine (askMass (adLand (z.landAxis p z.L) j) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,L⟩,j⟩ hn
 have pos:(0:ℝ)<n:=by positivity
 rw [Atlas.lint,Atlas.lanesSale]
 simp only [show WPrism.ell p=Real.log (p.val:ℝ) by rfl]
 push_cast
 field_simp
 <;> ring
set_option maxHeartbeats 460000 in
lemma lint_scale (s p) :
  z.lint s p*z.area=(by refine (imLand (adLand (z.landAxis p z.L) (z.sepBill s p)) _).pick ?_;exact (λρ=>(ρ.1.1.2 ρ.1.1.1.1.1.2).lint ρ.1.2 ρ.2)):=by
 exact z.lint_scale_at p (z.sepBill s p)
def dusk:z.Pulse p:=(by refine (imLand (z.landSpace p) _).pick ?_;exact (λρ=>Atlas.dusk (ρ.2 ρ.1.1.1.2)))
lemma dusk_long (c:z.Cell p):z.rhythm 1 c<=z.dusk c:=by
 have pos:0<=z.bar:=by (exact le_of_lt z.gaps.right.right.left)
 revert pos
 refine (askMass (adLand (z.landSpace p) c) _).use ?_
 intro t pos
 simpa using (Rod.InkChart t.1).dusk_long pos t.2
def voucher (s:Slot) (p:HPrime) :=
 z.vol (z.plain (p:=p) s) (z.berth s .sep) - z.lint s p
lemma voucher_est (hp:z.Has p) (hs:z.Live s) :
  (AlmostEq z.G.v (z.voucher s p) (s.t*s.nu*z.k.diff p/2)):=by
 have lo:z.plain (p:=p) s<=z.berth s .sep :=
  z.berth_shape Mode.sep.shape_min (by simp) s
 rw [voucher, <- z.debt_eq lo]
 (apply AlmostEq.absorb (debt_sep z hp hs) (AlmostEq.symm (lint_tiny z hp hs));linarith only [])
private abbrev CreditA:=(t:BerthAxis)×Kit (FieldAt t.1).K
private abbrev CreditB:=(_:(_:(_:CreditA)×Stamp)×ℕ)×ℝ
private abbrev CreditStep:={t:CreditB // Finite t.1.1.1.1.2}
private lemma credit_fee_total {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ} {I:Type}
  (A:Atlas k₀ p n b) (X Y:A.Land I) (a:ℝ) :
  (∑ v,DeskTheory.wt k₀.K*A.fee X Y v)/a=Atlas.volume X Y a:=by
 unfold Atlas.volume
 rw [Atlas.measure_eval,Finset.sum_div]
 refine Finset.sum_congr rfl (λv _ => ?_)
 rw [Atlas.fee,mul_div_assoc,Finset.sum_div]
 congr 1
 refine Finset.sum_congr rfl (λi _ => ?_)
 rw [← mul_div_assoc,mul_comm (A.g.cell i).b,mul_assoc _ (A.g.cell i).b,
  mul_div_cancel₀ _ (A.g.cell i).pos'.ne']
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {F H:∀ t,(Rod.InkChart (g t)).Land (i t)} {b:Γ->ℝ}
 {X Z:z.Land p z.L}
private lemma creditMeasure (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λt=>Type) i)
   (hX:Val D X (a:=λt=>(Rod.InkChart (g t)).Land (i t)) F)
   (hZ:Val D Z (a:=λt=>(Rod.InkChart (g t)).Land (i t)) H)
   (ha:Val D z.area (a:=λt=>ℝ) b)
   : Val D (z.inkVol X Z) (a:=λt=>ℝ) (λt=>Atlas.volume (F t) (H t) (b t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hX
     · exact hZ
   · exact ha
 all_goals rfl
private lemma creditDusk (hg:Model D (z.landSpace p).e g) :
  Val D (z.dusk (p:=p)) (a:=λt=>Rod.InkCell (g t)->ℕ)
   (λt=>(Rod.InkChart (g t)).dusk):=by
 apply dataD
 · exact hg
 all_goals rfl
private lemma creditLint {j:fixed ℕ} {J:Γ->ℕ}
   (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hj:Val D j (a:=λ _=>ℕ) J) :
   Val D ((by refine (imLand (adLand (z.landAxis p z.L) j) _).pick ?_;exact (λt=>(t.1.1.2 t.1.1.1.1.1.2).lint t.1.2 t.2)):fixed ℝ)
     (a:=λ _=>ℝ) (λt=>(Rod.InkChart (g t)).lint (i t) (J t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hi
   · exact hj
 all_goals rfl
end
set_option maxHeartbeats 535000 in
abbrev CreditUnit:=(x:(_:Unit)×StationField)×Kit x.2.K
abbrev CreditLs:=(_:(_:(_:CreditUnit)×Type)×ℕ)×ℝ
abbrev CreditRow:=(_:(_:(_:(_:CreditLs)×Stamp)×Nat.Primes)×ℕ)×ℝ
abbrev CreditF (t:CreditRow):=Finite t.1.1.1.1.1.1.2
def creditBase (s:Slot) (p:HPrime) (j:fixed ℕ) (r:fixed ℝ):Context CreditRow :=
 adLand (adLand (adLand (adLand (adLand (adLand (adLand (adLand (adLand start z.k) z.kit) z.L) z.n) z.bar) s) p) j) r
lemma creditFin (s:Slot) (p:HPrime) (j:fixed ℕ) (r:fixed ℝ) :
  Pin21.Rel (z.creditBase s p j r) (HFinite z.L) CreditF :=
 factV (finiteAt (a:=λt:CreditRow=>t.1.1.1.1.1.1.2) ⟨λw=>w.1.1.1.1.1.1.2⟩)
def creditTest (t:{t:CreditRow // CreditF t}):Prop :=
 letI := @Fintype.ofFinite _ t.2
 ∀ (S:Scene) (g:Setup t.1.1.1.1.1.1.1.1.1.2.K S),Laws g →
  Sale.Discount g t.1.1.1.1.1.1.1.1.2 t.1.1.1.1.2.toBand
   (t.1.1.1.1.2.m t.1.1.1.1.1.1.2) t.1.1.1.2 (L:=t.1.1.1.1.1.1.1.2) 0
    (2*t.1.1.1.1.1.2*t.1.1.1.1.1.1.2) t.1.1.2 t.1.2
def creditTarget (s:Slot) (p:HPrime) (j:fixed ℕ) (r:fixed ℝ) :=
 pred (hold (z.creditBase s p j r) z.finite ⟨CreditF,z.creditFin s p j r⟩) creditTest
private abbrev creditLine (t:CreditStep):CreditRow :=
 let x:=t.1.1.1.1.1.1
 ⟨⟨⟨⟨⟨⟨⟨⟨⟨(),FieldAt x⟩,t.1.1.1.1.2⟩,t.1.1.1.1.1.2⟩,x.1.1.2⟩,x.1.2⟩,
  t.1.1.1.2⟩,PrimeAt x⟩,t.1.1.2⟩,t.1.2⟩
set_option maxHeartbeats 525000 in
lemma sale_voucher (hp:z.Has p) (hs:z.Live s) :
   z.creditTarget s p (z.sepBill s p) (z.voucher s p*z.area):=by
 have pos:0<=z.bar:=by (exact le_of_lt z.gaps.right.right.left)
 have l:s.b<=z.bar:=by
   have x:=z.gaps_slotCap.2.2.scale_le (zero_lt_one.trans z.gaps_floorWide.1)
   exact hs.1.trans (x.trans (z.gaps_d.2.leftDrop
    (Grow.of_not_flip z.gaps_floorWide.2.2) z.gaps.2.2.1))
 have pk:z.berth s .sep<=(z.ballast (z.sepBill s p)).pen.pull (z.plain (p:=p) s):=by
   rw [← Rod.adjoint,Wind.send,← berth_twist]
   exact z.berth_sep s
 have ud:z.berth s .sep<=(z.gust z.dusk).pen.pull (z.plain (p:=p) s) :=
   (Rod.adjoint ..).mp ((z.gust_anti z.dusk_long _).trans
    (z.one_inward hp hs (Scale.Mod.mono z.valid_sep z.gaps_buoy.1.le) (Scale.Mod.mono z.valid_canon z.gaps_buoy.1.le)))
 have e:z.voucher s p*z.area =
    z.tab (z.req (z.plain (p:=p) s) (z.berth s .sep))*z.area -
    (by refine (imLand (adLand (z.landAxis p z.L) (z.sepBill s p)) _).pick ?_;exact (λρ=>(ρ.1.1.2 ρ.1.1.1.1.1.2).lint ρ.1.2 ρ.2)):=by
   rw [voucher,total_req,sub_mul,z.lint_scale]
 have ar:z.area≠0 :=
   (mul_pos (mul_pos (mul_pos (zero_lt_one.trans_le z.k.dg_ge)
    (zero_lt_one.trans_le z.lge)) z.on_n.1) z.on_n.1).ne'
 rw [z.total_req,z.inkVol_eq] at e
 let A:Context CreditA:=adLand (z.landAxis p z.L) z.kit
 let B:Context CreditB:=adLand (adLand (adLand A s) (z.sepBill s p)) (z.voucher s p*z.area)
 have hL:Val B z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 let D:Context CreditStep:=hold B z.finite ⟨_,factV (finiteAt hL)⟩
 let G:=λt:CreditStep=>t.1.1.1.1.1.1
 have hg:Model D (z.landSpace p).e G:=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have ht:Val D z.kit (a:=λt=>Kit (FieldAt (G t)).K) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hs₀:Val D s (a:=λ _=>Stamp) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.2⟩
 have hj:Val D (z.sepBill s p) (a:=λ _=>ℕ) (λt=>t.1.1.2):=⟨λw=>w.1.2⟩
 have hw:Val D (z.voucher s p*z.area) (a:=λ _=>ℝ) (λt=>t.1.2):=⟨λw=>w.2⟩
 have hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (G t)):=⟨λw=>w.1.1.1.1.1.1.1.1.1.2⟩
 have hp₀:Val D p (a:=λ _=>Nat.Primes) (λt=>PrimeAt (G t)):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hn:Val D z.n (a:=λ _=>ℕ) (λt=>(G t).1.1.2):=⟨λw=>w.1.1.1.1.1.1.1.2⟩
 have hb:Val D z.bar (a:=λ _=>ℝ) (λt=>(G t).1.2):=⟨λw=>w.1.1.1.1.1.1.2⟩
 have ha:=z.axisAreaVal (g:=G) hk hn hi
 have hf:Held D (HFinite z.L) (λt=>Finite t.1.1.1.1.1.2):=⟨λt=>t.2⟩
 have he:Model D (z.creditBase s p (z.sepBill s p) (z.voucher s p*z.area)).e creditLine :=
   pushV (pushV (pushV (pushV (pushV (pushV (pushV (pushV (pushV emptyV hk) ht) hi) hn) hb) hs₀) hp₀) hj) hw
 have htgt:=propV (p:=creditTest) (heldModel (P:=CreditF) (x:=z.finite) he hf)
 have hX:=z.berthVal hg hi hs₀ (constV (x:=(⟨0,0⟩:Gauge)))
 have hY:=z.berthVal hg hi hs₀ (constV (x:=(⟨1,0⟩:Gauge)))
 have hB:=z.ballastVal hg (mapV (u:=λj:ℕ=>(j:ℤ)) hj)
 have hU:=z.gustVal hg (z.creditDusk hg)
 have hP:=Rod.inkLE hg hi hY (Rod.inkValPull hg hi hi (Wind.inkPen hg hi hB) hX)
 have hQ:=Rod.inkLE hg hi hY (Rod.inkValPull hg hi hi (Wind.inkPen hg hi hU) hX)
 have hV:=z.creditMeasure hg hi hX hY ha
 have hE:=eqV hw (mapV₂ (u:=λx y:ℝ=>x-y)
    (mapV₂ (u:=λx y:ℝ=>x*y) hV ha) (z.creditLint hg hi hj))
 revert pos l pk ud e ar
 refine Claim.use (C:=D) ⟨_,impV (leAt (constV (x:=(0:ℝ))) hb)
   (impV (leAt (mapV (u:=Band.b) (mapV (u:=Stamp.toBand) hs₀)) hb)
   (impV hP (impV hQ (impV hE (impV (negV (eqV ha (constV (x:=(0:ℝ)))))
    htgt)))))⟩ ?_
 intro t pos l pk ud e ar
 letI:=t.2
 letI:=Fintype.ofFinite t.1.1.1.1.1.2
 let a₀:=Rod.InkChart (G t)
 rw [← credit_fee_total,div_mul_cancel₀ _ ar] at e
 intro S g laws
 refine a₀.discount (X:=a₀.berth (I:=t.1.1.1.1.1.2) t.1.1.1.2 ⟨0,0⟩)
   (r:=Atlas.Rod.zero) pos l t.1.1.1.1.2 ?_ ?_ le_rfl ?_ pk ud e.le
 · exact λ _ _ _=>isIntegral_zero
 · intro c;exact Cabin.letter_zero _
 · intro c x hx
   exact Submodule.zero_mem (a₀.berth (I:=t.1.1.1.1.1.2) t.1.1.1.2 ⟨0,0⟩ c)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Build
open IntegralOrbit
variable {K:Type} [Field K] [NumberField K] {a:K} {l:A}
 {M:IntermediateField K (L K)} [NumberField M] {μ:M} {T:Ops} {m:ℕ}
lemma small_exists (T:Ops) (ha:valid a l) (b c d e f:A)
  [(elliptic a b c d e f).IsElliptic] (hm:2 <= m) :
  ∃ w:Data,small T (l,b,c,d,e,f) m w=true ∧
   ∃ M:IntermediateField K (L K), ∃ (_:NumberField M) (μ:M),valid μ w.g:=by
 let E:=elliptic a b c d e f
 let U:=tors E m
 have:Finite U:=(Conjectures.CenterManuscripts.FieldDivisionGeometry K E m hm 0).1
 obtain ⟨R,hR⟩:=auxiliary E m hm
 obtain ⟨M,hM,he,hR',hf⟩:=split_field (m:=m) U.subtype R (by omega)
 have:NumberField M:=NumberField.of_module_finite K M
 have:IsAlgClosure M (L K):=closure M
 obtain ⟨μ,g,hg,hi⟩:=presentation M
 obtain ⟨x,hx⟩:=(show Function.Surjective (val μ) from FieldRect.val_onto μ hg.2)
  (algebraMap K M a)
 obtain ⟨D,hD⟩:=disc_exists T hg
 obtain ⟨xs,hxs⟩:=table_exists T hg (monic_unity hm) ((holds_unity hm).mpr (by
  intro y hy
  obtain ⟨z,hz⟩:=fixed_scalar (λσ=>hf σ y hy)
  exact hz ▸ z.property))
 let t:=translate g x (l,b,c,d,e,f)
 have hw:curve (readH μ) t=E.toAffine.baseChange (L K):=read_curve hx g b c d e f
 have h:T.Models t.1 (readH μ):=(T.models μ hg).map M.val.toRingHom
 obtain ⟨ps,hps⟩:=points_exist h hw hm (λQ=>lift_point hg (he Q))
 obtain ⟨r,hr⟩:=lift_point hg hR'
 obtain ⟨s,hs⟩:=denom_exists T hg (needed T t r ps)
 refine ⟨((g,x),(D,s),r,ps,xs),?_,M,inferInstance,μ,hg⟩
 simp only [small,Bool.and_eq_true]
 exact ⟨⟨⟨⟨⟨base_complete T ha hg hi hx,hD⟩,hxs⟩,
  (auxiliary_iff h hw).mpr ⟨R,hr,hR⟩⟩,hps⟩,hs⟩
def target (T:Ops) (w:Data) (m:ℕ) :=
 coeffBound (T.deg w.g) m w.s (w.d^T.deg w.g)
variable {H:IntermediateField K (L K)} {w:Data}
lemma small_base {t:Input} (hs:small T t m w=true) :
  baseCheck T t.1 w.g w.a=true:=by
 simp only [small,Bool.and_eq_true] at hs
 exact hs.1.1.1.1.1
lemma small_sound {b c d e f:A} [(elliptic a b c d e f).IsElliptic] (hm:2 <= m)
  (hs:small T (l,b,c,d,e,f) m w=true) (hg:valid μ w.g)
  (hx:val μ w.a=algebraMap K M a) (hMH:M<=H)
  (hroot:Roots H m (T.deg w.g) (target T w m)) :
  Nonempty (SplitData (elliptic a b c d e f) m M H) ∧
  covered (elliptic a b c d e f) m (readH μ) w.ps:=by
 let t:=translate w.g w.a (l,b,c,d,e,f)
 let E:=elliptic a b c d e f
 have hw:curve (readH μ) t=E.toAffine.baseChange (L K):=read_curve hx _ b c d e f
 have hw':curve (val μ) t=E.toAffine.baseChange M:=val_curve hx _ b c d e f
 have h:T.Models t.1 (readH μ):=(T.models μ hg).map M.val.toRingHom
 simp only [small,Bool.and_eq_true] at hs
 obtain ⟨⟨⟨⟨⟨hbase,hD⟩,hxs⟩,hr⟩,hps⟩,hs⟩:=hs
 obtain ⟨R,hr,hR⟩:=(auxiliary_iff h hw).mp hr
 have hpt:=cover_points h hw hm hps
 refine ⟨⟨⟨hm,hMH,R,T.deg w.g,w.d^T.deg w.g,w.s,((denom_iff hg).mp hs).1,?_,
  discr_bound hg (base_sound hg hbase).1 hD,?_,fix_point hr,
  (holds_unity hm).mp (holds_of_table hg (monic_unity hm) hxs),
  regular hg hw' hw hpt hr hR hs,hroot⟩⟩,hpt⟩
 · rw [T.deg_eq];exact (RankPlane.dim_eq hg).le
 intro Q hQ
 obtain ⟨P,_,hP⟩:=hpt.code hQ
 exact fix_point hP
end Build
end
end PRank
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable (z:Params) {p:HPrime} {x y:(fixed ℝ)} {j k:(fixed ℕ)}
structure Digits (p) (j:(fixed ℕ)) (x):Prop where
 hp:z.Has p
 strip:z.Strip x
 approx:(AlmostEq z.G.v (z.fare p j) x)
lemma step_digits (hp:z.Has p) (hx:z.Strip x):z.Digits p (z.step p x) x :=
 ⟨hp,hx,z.step_approx hp hx.1⟩
lemma fare_nat_le:z.fare p j<=z.fare p k↔j<=k:=by
 rw [z.fare_mono];(refine (askMass (adLand (adLand start j) k) _).use ?_;rintro ⟨⟨_,j⟩,k⟩);exact_mod_cast Iff.rfl
variable {z}
namespace Digits
variable (h:z.Digits p j x)
include h
lemma bound:j<=z.countMaster p:=by
 rw [← z.fare_nat_le (p:=p)]
 apply le_trans _ (z.fare_step ..).1
 have v:=h.strip
 have d:=Much.abs_lt h.approx
 rw [abs_one] at d
 have small:=(abs_lt.mp d).2
 have hb:=z.gaps.2.1.le_two z.gaps.2.2.1
 unfold wideMaster
 nlinarith only [small,v.2,hb]
lemma runs:(AlmostEq z.G.v (z.runs j) (x/p.log)):=by
 have a:z.runs j=z.fare p j/p.log:=by
  have n:=z.n_pos;have g:=p.log_pos
  (revert n g;refine (askMass (adLand (adLand (adLand start z.n) p) j) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,p⟩,j⟩ n g);push_cast;field_simp
 rw [a,div_eq_mul_inv,div_eq_mul_inv]
 exact h.approx.mul_right (show z.G.Mod p.log⁻¹ by apply B35.fareUndo p.log_bounds.1;rw [inv_mul_cancel₀ p.log_pos.ne'];exact z.G.mod_one)
lemma min (hy:z.Digits p k y) (l:(AlmostLE z.G.v x y)) :
  z.Digits p (min j k) x:=by
 rcases le_total j k with a|a
 · rwa [min_eq_left a]
 rw [min_eq_right a]
 refine ⟨h.hp,h.strip, ?_⟩
 have:=(z.fare_nat_le (p:=p)).mpr a
 exact AlmostLE.antisymm ((AlmostLE.of_le this).trans h.approx.le)
  (l.trans hy.approx.symm.le)
end Digits
variable [PrismAPI] (z)
private abbrev FtScoreWall0:=(_:BerthAxis)×ℕ
private abbrev FtScoreWall1:=(_:FtScoreWall0)×ℕ
private abbrev FtScoreWall2:=(a:FtScoreWall1)×Rod.InkCell a.1.1.1
set_option maxHeartbeats 500000 in
lemma wall_density (j r) (c:z.Cell p) :
  z.density (z.wall j r) z.earth c=z.runs j*c.height (z.rhythm r c):=by
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreWall0:=adLand C0 j
 let C2:Context FtScoreWall1:=adLand C1 r
 let D:Context FtScoreWall2:=adLand C2 c
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hj:Val D j (a:=λ _=>ℕ) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hr:Val D r (a:=λ _=>ℕ) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 have hX:=z.earthVal hg hi
 have hb:=z.ballastVal hg (mapV (u:=λn:ℕ=>(n:ℤ)) hj)
 have hB:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hb) hX
 have hd:=z.rhythmVal hg hr
 have hJ:=Wind.inkPen hg hi (z.gustVal hg hd)
 have hA:=z.landSupVal hg hi hB (Rod.inkValSend hg hi hi hJ hX)
 have hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt t.1.1.1.1):=⟨λw=>w.1.1.1.1.1.1.1.1.2⟩
 have hn:Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.1.2⟩
 have hArea:=z.axisAreaVal (g:=λt=>t.1.1.1.1) hk hn hi
 have hf:=z.cellFreqVal hg hc
 have hnr:=mapV (u:=λn:ℕ=>(n:ℝ)) hn
 have hjr:=mapV (u:=λn:ℕ=>(n:ℝ)) hj
 have hruns:=mapV₂ (u:=λx y:ℝ=>x/y) hjr hnr
 have hdc:=mapV (u:=λn:ℕ=>(n:ℝ)) (z.cellPulseVal hg hc hd)
 have hu:=mapV₂ (u:=λx y:ℝ=>x*y) hdc (z.cellTickVal hg hc)
 have hh:=mapV₂ (u:=λx y:ℝ=>x/y) (mapV₂ (u:=λx y:ℝ=>x/y) hu hf) hnr
 have hR:=mapV₂ (u:=λx y:ℝ=>x*y) hruns hh
 have hLen:=chipLenVal hg hi hA hX hc
 have hZ:=mapV₂ (u:=λx y:ℝ=>x/y) (mapV₂ (u:=λx y:ℝ=>x/y) hLen hf) hArea
 have hfin:=z.finite.out
 have he:=z.nonempty
 have hz:=z.n_pos
 revert hfin he hz
 refine Claim.use (C:=D) ⟨_,impV (finiteAt hi) (impV (inhabitedV hi)
  (impV (ltAt (constV (x:=(0:ℕ))) hn) (eqV hZ hR)))⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,L⟩,j⟩,r⟩,c⟩ hfin he hz
 letI:=hfin
 letI:=he
 simp only [FieldAt]
 rw [Atlas.len]
 simp only [Atlas.earth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.ballast,
  Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,zpow_natCast]
 rw [c.P.len_lanes,← crate,length_crate]
 have hd:(Module.finrank ℚ fld.K:ℝ)≠0:=by exact_mod_cast Module.finrank_pos.ne'
 have cardnz:(Nat.card L:ℝ)≠0:=by exact_mod_cast (Nat.card_pos (α:=L)).ne'
 field_simp [cardnz]
lemma wall_vol (h:z.Digits p j x) :
  (AlmostEq z.G.v (z.vol (z.wall (p:=p) j 8) z.earth) ((2*z.bar)*x)):=by
 rw [show (2*z.bar)*x=p.log*(x/p.log*(2*z.bar)) by
  have:=p.log_pos.ne';field_simp]
 have hp:=h.hp;have hx:=h.strip
 have mb:=z.gaps.2.2.2.1.mono z.rG.le
 have ux:z.G.Mod (x/p.log):=by
  apply B35.fareUndo p.log_bounds.1
  rw [div_mul_cancel₀ _ p.log_pos.ne']
  exact B35.down mb hx.1 hx.2
 have m2:=(B35.twoMod z.G).mul mb
 refine z.vol_constant hp (ux.mul m2) (λc => ?_)
 rw [wall_density]
 exact h.runs.mul (z.beats_full p c) (h.runs.symm.grow ux) ((z.beats_full p c).symm.grow m2)
end Params
end OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
lemma no_later (p) {h x:(fixed ℝ)} (mh:z.G.Mod h) (pos:0<z.G.res h)
  (l:(AlmostLE z.G.v h x)) :
  ∃ d:z.Pulse p,z.Plays d (z.G.res h) /\ ∀ c:z.Cell p,c.height (d c)<=x:=by
 let b:=min h (x-1/z.n)
 have e:AlmostEq z.G.v b h:=by
  refine AlmostLE.antisymm (AlmostLE.of_le (min_le_left ..)) ?_
  unfold b
  rcases le_total h (x-1/z.n) with a|a
  · rw [min_eq_left a];exact AlmostLE.refl _
  rw [min_eq_right a]
  have t:AlmostLE z.G.v (1/z.n) 0 :=
   B35.bound ((z.tinyRatio z.u.mod_one).mono z.sharp_ge) (by rw [sub_zero])
  exact B35.combine l t (by linarith only [])
 have bp:0<=b:=by
  by_contra! hb
  have r:=(Scale.res_le_iff (B35.approx e mh) z.G.mod_zero).mpr (AlmostLE.of_le hb.le)
  rw [Scale.res_zero,(Scale.res_eq_iff (B35.approx e mh) mh).mpr e] at r
  exact pos.not_ge r
 exact ⟨z.pulse p b,z.plays_of_beats (λc=>(z.beats_pulse bp p c).trans e) mh,
  λc=>(z.pulse_est bp c).2.trans (add_le_of_le_sub_left (by
   have k:c.tick/c.freq/z.n<=1/z.n:=by
    have nn:(1:Hy ℕ)<=z.n:=by simpa using hnat_lt.mp z.n_pos
    have hh:1<=(z.n:Hy ℝ):=by simpa using (hnatCast_le (α:=ℝ)).mpr nn
    have hf:=c.frequencies.1.trans c.frequencies.2.1
    have ht:=c.tick_bounds.2.trans (inv_le_one_of_one_le₀ hh)
    exact div_le_div_of_nonneg_right ((div_le_one (zero_lt_one.trans_le hf)).mpr (ht.trans hf)) z.on_n.1.le
   unfold b;linear_combination k+min_le_right h (x-1/z.n)))⟩
lemma no_earlier (p) {h x:(fixed ℝ)} (mh:z.G.Mod h) (pos:(AlmostLE z.G.v 0 h))
  (l:(AlmostLE z.G.v x h)) :
  ∃ d:z.Pulse p,z.Plays d (z.G.res h) /\ ∀ c:z.Cell p,x<=c.height (d c):=by
 let b:=max (max h 0) x
 have e:AlmostEq z.G.v b h :=
  AlmostLE.antisymm (((AlmostLE.refl _).max_lub pos).max_lub l)
   (AlmostLE.of_le ((le_max_left ..).trans (le_max_left ..)))
 have bp:0<=b:=(le_max_right ..).trans (le_max_left ..)
 exact ⟨_,z.plays_of_beats (λc=>(z.beats_pulse bp p c).trans e) mh,
  λc=>(le_max_right ..).trans (z.pulse_est bp c).1⟩
variable {s:Slot} (hp:z.Has p) (hs:z.Live s)
include hs
variable {h x:(fixed ℝ)} (mh:z.G.Mod h)
include mh
lemma pulse_low (pos:0<z.G.res h) (l:(AlmostLE z.G.v (h*s.b) x)) :
  ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧
    ∀ c:z.Cell p,c.Lit s->c.height (d c)*c.pitch s<=x:=by
 have r:=l.mul_right_nonneg (inv_nonneg.mpr s.b_pos.le) (B35.down (hs.mod.2.1.mono z.dLeG) (inv_nonneg.mpr s.b_pos.le) (inv_anti₀ s.a_pos s.lt.le))
 rw [mul_inv_cancel_right₀ s.b_pos.ne',← div_eq_mul_inv] at r
 obtain ⟨d,u,q⟩:=z.no_later p mh pos r
 exact ⟨d,u,λc k =>
  (mul_le_mul_of_nonneg_left (k.pitch hs).2.le (by (exact Cell.height_nonneg c (ieval d c)))).trans
    ((le_div_iff₀ s.b_pos).mp (q c))⟩
lemma pulse_high (pos:(AlmostLE z.G.v 0 h)) (l:(AlmostLE z.G.v x (h*s.a))) :
  ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧
   ∀ c:z.Cell p,c.Lit s->x<=c.height (d c)*c.pitch s:=by
 have r:=l.mul_right_nonneg (inv_nonneg.mpr s.a_pos.le) (hs.mod.2.1.mono z.dLeG)
 rw [mul_inv_cancel_right₀ s.a_pos.ne',← div_eq_mul_inv] at r
 obtain ⟨d,u,q⟩:=z.no_earlier p mh pos r
 exact ⟨d,u,λc k =>
  ((div_le_iff₀ s.a_pos).mp (q c)).trans
   (mul_le_mul_of_nonneg_left (k.pitch hs).1.le (by (exact Cell.height_nonneg c (ieval d c))))⟩
include hp
lemma ballast_le_roll {a:Mode} {e} (pos:0<z.G.res h)
  (l:(AlmostLE z.G.v (h*s.b) (z.fare p e - s.t*p.log*a.flag))) :
  ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧
   (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast e) (z.berth s a))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.berth s a)):=by
 have k:=(z.ask_approx hp s).mul_right (show z.G.Mod a.flag by (exact Grow.of_nonneg_le ((flag_le a).1) ((flag_le a).2)))
 obtain ⟨d,u,q⟩:=z.pulse_low (p:=p) hs mh pos
  (show (AlmostLE z.G.v (h*s.b) ((z.fare p e - z.ask p s*a.flag))) by (apply AlmostLE.absorb l (AlmostEq.le k);linarith only []))
 exact ⟨d,u,z.ballast_vs_gust (λc g=>le_sub_iff_add_le'.mp (q c g))⟩
lemma roll_le_ballast {a:Mode} {e:(fixed ℕ)}
  (l:(AlmostLE z.G.v (z.fare p e+s.t*p.log*a.flag) (h*s.a))) :
  ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧
   (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.berth s a))<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast e) (z.berth s a)):=by
 have pos:(AlmostLE z.G.v 0 h):=by
  have n:=add_nonneg (z.fare_nonneg p e)
   (mul_nonneg (mul_nonneg s.t_pos.le p.log_pos.le) (flag_le a).1)
  have t:=(AlmostLE.trans (AlmostLE.of_le n) l).mul_right_nonneg (inv_nonneg.mpr s.a_pos.le) (hs.mod.2.1.mono z.dLeG)
  rwa [zero_mul,mul_inv_cancel_right₀ s.a_pos.ne'] at t
 have k:=(z.ask_approx hp s).mul_right (show z.G.Mod a.flag by (exact Grow.of_nonneg_le ((flag_le a).1) ((flag_le a).2)))
 obtain ⟨d,u,q⟩:=z.pulse_high (p:=p) hs mh pos
  (show (AlmostLE z.G.v (z.ask p s*a.flag+z.fare p e) (h*s.a)) by (apply AlmostLE.absorb l (AlmostEq.le k);linarith only []))
 exact ⟨d,u,z.gust_vs_ballast q⟩
end Params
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
variable [PrismAPI] (z:Boat) {p:HPrime}
open Filter
variable {o:Obs z.G} {x y:z.Bit o}
abbrev Dye (p) (o):=∀ ω:z.Sample p o,z.yarn ω.cell
def dyeHot (p) (x:z.Bit o):z.Dye p o:=λω=>ω.color x
variable {z} {K L:z.soil p} {a b c:z.Dye p o}
end Boat
section
open Params Boat
variable [PrismAPI] (z:Boat) {p:HPrime}
open Filter
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {K L:z.soil p} {a b c:z.Dye p o}
def Params.Rod.paint (r:z.Pen p) (a:z.Dye p o):z.Dye p o :=
 λω=>r.hit (a ω)
end
namespace Boat
open Params Boat
variable [PrismAPI] (z:Boat) {p:HPrime}
open Filter
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {K L:z.soil p} {a b c:z.Dye p o}
def Hue (a:z.Dye p o) (L:z.soil p):=∀ᶠ ω in z.germ p o,(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds L (a ω))
lemma Hue.mono (h:Hue a K) (l:K<=L):Hue a L :=
 Filter.Eventually.mono h (λ _ m=>m.mono l)
lemma Hue.add (h:Hue a K) (k:Hue b K):Hue (a+b) K :=
 Filter.Eventually.mono (Filter.Eventually.and h k) (λ _ m=>m.1.add m.2)
lemma Hue.sub (h:Hue a K) (k:Hue b K):Hue (a-b) K :=
 Filter.Eventually.mono (Filter.Eventually.and h k) (λ _ m=>m.1.sub m.2)
lemma hue_zero:Hue (0:z.Dye p o) K:=Eventually.of_forall (λ _=>Land.holds_zero)
lemma hue_inf:Hue a (K⊓L)↔Hue a K/\Hue a L:=by simp [Hue,eventually_and]
lemma hue_pull (r:z.Pen p):Hue a (r.pull L)↔Hue (r.paint a) L:=by
 simp [Hue,Rod.paint]
def Tint (K:z.soil p) (a b:z.Dye p o):=Hue (a-b) K
lemma Tint.mono (h:Tint K a b) (l:K<=L):Tint L a b:=Hue.mono h l
lemma tint_zero:Tint K a 0↔Hue a K:=by rw [Tint,sub_zero]
lemma Tint.symm (h:Tint K a b):Tint K b a:=by
 simpa [Tint] using hue_zero.sub h
lemma Tint.trans (h:Tint K a b) (g:Tint K b c):Tint K a c:=by
 simpa [Tint] using Hue.add h g
lemma Tint.iff (h:Tint K a b):Hue a K↔Hue b K :=
 tint_zero.symm.trans ((Iff.intro h.symm.trans h.trans).trans tint_zero)
lemma Tint.add {d} (h:Tint K a b) (g:Tint K c d):Tint K (a+c) (b+d):=by
 rw [Tint,add_sub_add_comm];exact Hue.add h g
lemma Tint.sub {d} (h:Tint K a b) (g:Tint K c d):Tint K (a-c) (b-d):=by
 rw [Tint,sub_sub_sub_comm];exact Hue.sub h g
end Boat
section
open Params Boat
variable [PrismAPI] (z:Boat) {p:HPrime}
open Filter
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {K L:z.soil p} {a b c:z.Dye p o}
section
open Rod
variable (r t:z.Pen p)
section
lemma Params.Rod.paint_zero:r.paint (0:z.Dye p o)=0:=funext (λ _=>r.hit_zero)
variable (a b)
lemma Params.Rod.paint_sub:r.paint (a-b)=r.paint a - r.paint b :=
 funext (λ _=>r.hit_sub ..)
lemma Params.Rod.comp_paint:(t.comp r).paint a=t.paint (r.paint a) :=
 funext (λ _=>r.comp_hit ..)
lemma Params.Rod.id_paint:id.paint a=a:=funext (λ _=>id_hit ..)
lemma Params.Rod.zero_paint:(0:z.Pen p).paint a=0:=funext (λ _=>zero_hit ..)
lemma Params.Rod.add_paint:(r+t).paint a=r.paint a+t.paint a:=funext (λ _=>r.add_hit ..)
lemma Params.Rod.sub_paint:(r-t).paint a=r.paint a - t.paint a:=funext (λ _=>r.sub_hit ..)
end
variable {r}
lemma Params.Rod.Sends.hue (h:r.Sends K L) (m:Hue a K):Hue (r.paint a) L :=
 (hue_pull _).mp (m.mono h.pull)
lemma Params.Rod.Sends.tint (h:r.Sends K L) (e:Tint K a b):Tint L (r.paint a) (r.paint b):=by
 rw [Tint, <- paint_sub];exact h.hue e
end
end
namespace Boat
open Params Boat
variable [PrismAPI] (z:Boat) {p:HPrime}
open Filter
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {K L:z.soil p} {a b c:z.Dye p o}
variable (z) [Fair z]
lemma dyeHot_truth (hp:z.Has p) (h:z.sea<=L) (m:((z.master p).contains x)) :
 ((z.hot L).contains x)↔Hue (z.dyeHot p x) L:=z.color_iff hp h m
lemma dyeHot_member (hp:z.Has p) (h:z.sea<=L) (m:((z.hot L).contains x)) :
 Hue (z.dyeHot p x) L:=(z.dyeHot_truth hp h (z.hot_le _ m)).mp m
lemma dyeHot_zero (hp:z.Has p):Tint z.sea (z.dyeHot p (0:z.Bit o)) 0 :=
 tint_zero.mpr (z.color_zero hp)
lemma dyeHot_sub (hp:z.Has p) (m:((z.master p).contains x)) (n:((z.master p).contains y)) :
 Tint z.sea (z.dyeHot p (x-y)) (z.dyeHot p x - z.dyeHot p y):=z.color_sub hp m n
lemma dyeHot_add (hp:z.Has p) (m:((z.master p).contains x)) (n:((z.master p).contains y)) :
 Tint z.sea (z.dyeHot p (x+y)) (z.dyeHot p x+z.dyeHot p y):=z.color_add hp m n
lemma dyeHot_tint (hp:z.Has p) (h:z.sea<=L) (m:((z.master p).contains x)) (n:((z.master p).contains y)) :
  Tint L (z.dyeHot p x) (z.dyeHot p y)↔((z.hot L).contains (x-y)) :=
 (((z.dyeHot_sub hp m n).mono h).iff.symm).trans (z.dyeHot_truth hp h (Zone.sub_mem _ m n)).symm
end Boat
end Square
namespace Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def bow (a b:(fixed ℝ)):z.Pen p:=z.prune (z.fog a b)
lemma bow_sends (a b) (K:z.soil p):(z.bow a b).Sends K K:=z.prune_sends _ _
lemma prune_comm (f:z.Flag p) (r:z.Pen p) :
  z.prune f*r=r*z.prune f:=by
 apply Rod.ext;intro c x
 by_cases h:c∈f
 · simp [z.prune_on h]
 · simp [z.prune_off h]
lemma bow_comm (a b) (r:z.Pen p):z.bow a b*r=r*z.bow a b:=z.prune_comm _ _
lemma bow_zero (a):z.bow (p:=p) a a=0:=by
 apply Rod.ext;intro c x
 rw [bow,z.prune_off (λh=>lt_irrefl _ (z.fog_lt h)),Rod.zero_hit]
lemma bow_mono {a b c d} (l:a<=c) (u:d<=b) :
  z.bow a b*z.bow c d=z.bow (p:=p) c d:=by
 apply Rod.ext;intro i x
 by_cases h:i∈z.fog c d
 · rw [Rod.mul_hit,bow,z.prune_on (z.fog_mono l u h)]
 · simp [bow,z.prune_off h]
lemma bow_min (a b c) :
  z.bow a b*z.bow a c=z.bow (p:=p) a (min b c):=by
 rcases le_total b c with h|h
 · rw [min_eq_left h,bow_comm,z.bow_mono le_rfl h]
 · rw [min_eq_right h,z.bow_mono le_rfl h]
lemma bow_sep {a b c} (ha:0<a) (l:a<=b) (u:c<=a*p.num) :
  z.bow (p:=p) a b*z.bow b c=0:=by
 apply Rod.ext;intro i x
 by_cases h:i∈z.fog b c
 · rw [Rod.mul_hit,bow,z.prune_off (z.fog_sep ha l u h),Rod.zero_hit]
 · simp [bow,z.prune_off h]
lemma bow_shift (a b) (k:(fixed ℤ)) :
  z.bow (a*p.num^k) (b*p.num^k)=z.bow (p:=p) a b:=by
 unfold bow;rw [fog_shift]
variable {K L:z.soil p} {c:z.Cell p} {f:z.Flag p}
private abbrev FtScoreBow00:=(a:BerthAxis)×(Rod.InkChart a.1).Land a.2
private abbrev FtScoreBow01:=(a:FtScoreBow00)×(Rod.InkChart a.1.1).Land a.1.2
private abbrev FtScoreBow02:=(a:FtScoreBow01)×Rod.InkCell a.1.1.1
private abbrev FtScoreBow03:=(_:FtScoreBow02)×ℝ
private abbrev FtScoreBow10:=(a:BerthAxis)×(Rod.InkChart a.1).Land a.2
private abbrev FtScoreBow11:=(a:FtScoreBow10)×(Rod.InkChart a.1.1).Land a.1.2
private abbrev FtScoreBow12:=(a:FtScoreBow11)×(Rod.InkCell a.1.1.1->Prop)
private abbrev FtScoreBow13:=(a:FtScoreBow12)×Rod.InkCell a.1.1.1.1
private abbrev FtScoreBow14:=(_:FtScoreBow13)×ℝ
lemma density_sup (K L:z.soil p) (c) :
  z.density K (K⊔L) c=z.density K L c:=by
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreBow00:=adLand C0 K
 let C2:Context FtScoreBow01:=adLand C1 L
 have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 let C3:Context FtScoreBow02:=Pin21.extend C2 c (z.basinChip gm2)
 let D:Context FtScoreBow03:=adLand C3 z.area
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have ha:Val D z.area (a:=λ _=>ℝ) (λt=>t.2):=⟨λw=>w.2⟩
 have hA:=z.densityAxisB hg hi hK (z.landSupVal hg hi hK hL) hc ha
 have hB:=z.densityAxisB hg hi hK hL hc ha
 refine Claim.use (C:=D) ⟨_,eqV hA hB⟩ ?_
 rintro ⟨⟨⟨⟨_,K⟩,L⟩,c⟩,a⟩
 simp [Atlas.len,len,rix_sup]
private lemma pruneOnBow {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  {A:Atlas k₀ p n b} {I:Type} (K L:A.Land I) (f:A.Chip->Prop)
  (c:A.Chip) (a:ℝ) (h:f c) :
  Atlas.len K (Atlas.Rod.send (Atlas.prune f) L) c/c.cell.b/a =
   Atlas.len K L c/c.cell.b/a:=by
 simp only [Atlas.len,Atlas.send_apply,Atlas.prune]
 split_ifs with v
 · simp
private lemma pruneOffBow {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  {A:Atlas k₀ p n b} {I:Type} (K L:A.Land I) (f:A.Chip->Prop)
  (c:A.Chip) (a:ℝ) (h:¬ f c) :
  Atlas.len K (Atlas.Rod.send (Atlas.prune f) L) c/c.cell.b/a=0:=by
 rw [Atlas.len,c.P.len_zero,zero_div,zero_div]
 simp only [Atlas.send_apply,Atlas.prune]
 split_ifs with v
 · simp
set_option maxHeartbeats 420000 in
lemma density_prune_on (K L) (h:c∈f) :
  z.density K ((z.prune f).send L) c=z.density K L c:=by
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreBow10:=adLand C0 K
 let C2:Context FtScoreBow11:=adLand C1 L
 have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 let C3:Context FtScoreBow12:=Pin21.extend C2 f (z.basinFlagTy gm2)
 have gm3:Model C3 (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 let C4:Context FtScoreBow13:=Pin21.extend C3 c (z.basinChip gm3)
 let D:Context FtScoreBow14:=adLand C4 z.area
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.1.2) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hf:Val D f (a:=λt=>(Rod.InkCell t.1.1.1.1.1.1->Prop)) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have ha:Val D z.area (a:=λ _=>ℝ) (λt=>t.2):=⟨λw=>w.2⟩
 have hw:=Rod.inkValSend hg hi hi (z.basinPrune hg hi hf) hL
 have hA:=z.densityAxisB hg hi hK hw hc ha
 have hB:=z.densityAxisB hg hi hK hL hc ha
 revert h
 refine Claim.use (C:=D) ⟨_,impV ((z.basinFlag hg hf hc)) (eqV hA hB)⟩ ?_
 intro t h
 exact pruneOnBow (A:=Rod.InkChart t.1.1.1.1.1.1) (I:=t.1.1.1.1.1.2)
  t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.1.2 t.2 h
set_option maxHeartbeats 420000 in
lemma density_prune_off (K L) (h:c∉f):z.density K ((z.prune f).send L) c=0:=by
 let C0:=z.landAxis p z.L
 let C1:Context FtScoreBow10:=adLand C0 K
 let C2:Context FtScoreBow11:=adLand C1 L
 have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 let C3:Context FtScoreBow12:=Pin21.extend C2 f (z.basinFlagTy gm2)
 have gm3:Model C3 (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 let C4:Context FtScoreBow13:=Pin21.extend C3 c (z.basinChip gm3)
 let D:Context FtScoreBow14:=adLand C4 z.area
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.1.2):=⟨λw=>w.1.1.1.1.1.2⟩
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.1.2) (λt=>t.1.1.1.1.2):=⟨λw=>w.1.1.1.1.2⟩
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1.1.1.1).Land t.1.1.1.1.1.2) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hf:Val D f (a:=λt=>(Rod.InkCell t.1.1.1.1.1.1->Prop)) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have ha:Val D z.area (a:=λ _=>ℝ) (λt=>t.2):=⟨λw=>w.2⟩
 have hw:=Rod.inkValSend hg hi hi (z.basinPrune hg hi hf) hL
 have hA:=z.densityAxisB hg hi hK hw hc ha
 have hB:=constV (C:=D) (x:=(0:ℝ))
 revert h
 refine Claim.use (C:=D) ⟨_,impV (negV (z.basinFlag hg hf hc)) (eqV hA hB)⟩ ?_
 intro t h
 exact pruneOffBow (A:=Rod.InkChart t.1.1.1.1.1.1) (I:=t.1.1.1.1.1.2)
  t.1.1.1.1.2 t.1.1.1.2 t.1.1.2 t.1.2 t.2 h
abbrev stock:z.soil p:=z.raise z.earth
abbrev tailstock:z.soil p:=z.raise ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) z.earth))
abbrev rim (j:(fixed ℕ)):z.soil p:=z.raise (z.wall j 4)
lemma raise_send {r:z.Pen p} {K L}
  (h:r.Sends z.sea z.sea) (k:r.Sends K L):r.Sends (z.raise K) (z.raise L) :=
 (h.to le_sup_left).sup (((z.stroke 2).sends _ _ _ |>.mpr k).to le_sup_right)
end Params
open HX DeskTheory
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A} {I:Type}
def left:A.Rod (I ⊕ I) I:=λ _=>{
 toFun:=λx=>x ∘ Sum.inl
 map_add':=λ _ _=>rfl
 map_smul':=λ _ _=>rfl
}
def right:A.Rod (I ⊕ I) I:=λ _=>{
 toFun:=λx=>x ∘ Sum.inr
 map_add':=λ _ _=>rfl
 map_smul':=λ _ _=>rfl
}
end Atlas
end
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {c:z.Cell p}
private abbrev FtScoreBoatTwin0:=(a:BerthAxis)×Rod.InkCell a.1
private abbrev FtScoreBoatTwin1:=(a:FtScoreBoatTwin0)×a.2.Vec a.1.2
private abbrev FtScoreBoatTwin2:=(a:FtScoreBoatTwin1)×a.1.2.Vec a.1.1.2
def left:z.Rod p z.twin z.L:=(by refine (imLand (z.landAxis p z.L) _).pick ?_;exact (λρ=>Atlas.left))
private lemma leftBasinVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i) :
   Val D (z.left (p:=p)) (a:=λt=>(Rod.InkChart (g t)).Rod (i t ⊕ i t) (i t))
    (λ _=>Atlas.left):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hi
 all_goals rfl
@[simp] lemma left_zip (x y:z.yarn c):z.left.hit (z.zip x y)=x:=by
 let C0:=z.landAxis p z.L
 have gm0:Model C0 (z.landSpace p).e (λt=>t.1):=⟨λw=>(z.landSpace p).sound w.1⟩
 let C1:Context FtScoreBoatTwin0:=Pin21.extend C0 c (z.basinChip gm0)
 have gm1:Model C1 (z.landSpace p).e (λt=>t.1.1):=⟨λw=>(z.landSpace p).sound w.1.1⟩
 have i1:Val C1 z.L (a:=λ _=>Type) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have c1:Val C1 c (a:=λt=>Rod.InkCell t.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 let C2:Context FtScoreBoatTwin1:=Pin21.extend C1 x (Rod.inkVecTy gm1 i1 c1)
 have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 have i2:Val C2 z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have c2:Val C2 c (a:=λt=>Rod.InkCell t.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 let D:Context FtScoreBoatTwin2:=Pin21.extend C2 y (Rod.inkVecTy gm2 i2 c2)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hx:Val D x (a:=λt=>t.1.1.2.Vec t.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hy:Val D y (a:=λt=>t.1.1.2.Vec t.1.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have ht:=z.twinAxis hi
 have hZ:=z.zipAxis hg hi hc hx hy
 have hP:=Rod.inkValHit hg ht hi (z.leftBasinVal hg hi) hc hZ
 exact Claim.use (C:=D) ⟨_,eqV hP hx⟩ (λ _=>rfl)
lemma left_sea:(z.left (p:=p)).Sends z.sea z.sea:=by
 rw [← Rod.pull_iff]
 let D:=z.landAxis p z.L
 have hg:Model D (z.landSpace p).e (λt=>t.1):=modelStepLand selfModelLand
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.2):=here
 have ht:=z.twinAxis hi
 have hK:=z.seaAxisB hg ht
 have hL:=Rod.inkValPull hg ht hi (z.leftBasinVal hg hi) (z.seaVal hg hi)
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg ht hK hL⟩ ?_
 intro t c x h
 exact mem_lanes.mpr (λi=>mem_lanes.mp h (.inl i))
lemma left_earth:(z.left (p:=p)).Sends z.earth z.earth:=by
 rw [← Rod.pull_iff]
 let D:=z.landAxis p z.L
 have hg:Model D (z.landSpace p).e (λt=>t.1):=modelStepLand selfModelLand
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.2):=here
 have ht:=z.twinAxis hi
 have hK:=z.earthAxisB hg ht
 have hL:=Rod.inkValPull hg ht hi (z.leftBasinVal hg hi) (z.earthVal hg hi)
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg ht hK hL⟩ ?_
 intro t c x h
 exact mem_lanes.mpr (λi=>mem_lanes.mp h (.inl i))
def right:z.Rod p z.twin z.L:=(by refine (imLand (z.landAxis p z.L) _).pick ?_;exact (λρ=>Atlas.right))
private lemma rightBasinVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i) :
   Val D (z.right (p:=p)) (a:=λt=>(Rod.InkChart (g t)).Rod (i t ⊕ i t) (i t))
    (λ _=>Atlas.right):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hi
 all_goals rfl
@[simp] lemma right_zip (x y:z.yarn c):z.right.hit (z.zip x y)=y:=by
 let C0:=z.landAxis p z.L
 have gm0:Model C0 (z.landSpace p).e (λt=>t.1):=⟨λw=>(z.landSpace p).sound w.1⟩
 let C1:Context FtScoreBoatTwin0:=Pin21.extend C0 c (z.basinChip gm0)
 have gm1:Model C1 (z.landSpace p).e (λt=>t.1.1):=⟨λw=>(z.landSpace p).sound w.1.1⟩
 have i1:Val C1 z.L (a:=λ _=>Type) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have c1:Val C1 c (a:=λt=>Rod.InkCell t.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 let C2:Context FtScoreBoatTwin1:=Pin21.extend C1 x (Rod.inkVecTy gm1 i1 c1)
 have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 have i2:Val C2 z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have c2:Val C2 c (a:=λt=>Rod.InkCell t.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 let D:Context FtScoreBoatTwin2:=Pin21.extend C2 y (Rod.inkVecTy gm2 i2 c2)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hx:Val D x (a:=λt=>t.1.1.2.Vec t.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hy:Val D y (a:=λt=>t.1.1.2.Vec t.1.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have ht:=z.twinAxis hi
 have hZ:=z.zipAxis hg hi hc hx hy
 have hP:=Rod.inkValHit hg ht hi (z.rightBasinVal hg hi) hc hZ
 exact Claim.use (C:=D) ⟨_,eqV hP hy⟩ (λ _=>rfl)
lemma right_sea:(z.right (p:=p)).Sends z.sea z.sea:=by
 rw [← Rod.pull_iff]
 let D:=z.landAxis p z.L
 have hg:Model D (z.landSpace p).e (λt=>t.1):=modelStepLand selfModelLand
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.2):=here
 have ht:=z.twinAxis hi
 have hK:=z.seaAxisB hg ht
 have hL:=Rod.inkValPull hg ht hi (z.rightBasinVal hg hi) (z.seaVal hg hi)
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg ht hK hL⟩ ?_
 intro t c x h
 exact mem_lanes.mpr (λi=>mem_lanes.mp h (.inr i))
lemma zip_earth {x y:z.yarn c} (h:(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.earth x)) (k:(OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.earth y)) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Land.Holds z.earth (z.zip x y)):=by
 let C0:=z.landAxis p z.L
 have gm0:Model C0 (z.landSpace p).e (λt=>t.1):=⟨λw=>(z.landSpace p).sound w.1⟩
 let C1:Context FtScoreBoatTwin0:=Pin21.extend C0 c (z.basinChip gm0)
 have gm1:Model C1 (z.landSpace p).e (λt=>t.1.1):=⟨λw=>(z.landSpace p).sound w.1.1⟩
 have i1:Val C1 z.L (a:=λ _=>Type) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have c1:Val C1 c (a:=λt=>Rod.InkCell t.1.1) (λt=>t.2):=⟨λw=>w.2⟩
 let C2:Context FtScoreBoatTwin1:=Pin21.extend C1 x (Rod.inkVecTy gm1 i1 c1)
 have gm2:Model C2 (z.landSpace p).e (λt=>t.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1⟩
 have i2:Val C2 z.L (a:=λ _=>Type) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have c2:Val C2 c (a:=λt=>Rod.InkCell t.1.1.1) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 let D:Context FtScoreBoatTwin2:=Pin21.extend C2 y (Rod.inkVecTy gm2 i2 c2)
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1):=⟨λw=>(z.landSpace p).sound w.1.1.1.1⟩
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=⟨λw=>w.1.1.1.2⟩
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.1.1.2):=⟨λw=>w.1.1.2⟩
 have hx:Val D x (a:=λt=>t.1.1.2.Vec t.1.1.1.2) (λt=>t.1.2):=⟨λw=>w.1.2⟩
 have hy:Val D y (a:=λt=>t.1.1.2.Vec t.1.1.1.2) (λt=>t.2):=⟨λw=>w.2⟩
 have ht:=z.twinAxis hi
 have he:=z.earthVal hg hi
 have hz:=z.zipAxis hg hi hc hx hy
 revert h k
 refine Claim.use (C:=D) ⟨_,impV (Rod.inkHolds hg hi hc he hx)
  (impV (Rod.inkHolds hg hi hc he hy) (Rod.inkHolds hg ht hc (z.earthAxisB hg ht) hz))⟩ ?_
 rintro ⟨⟨⟨_,c⟩,x⟩,y⟩ h k
 rw [Atlas.landHas,Atlas.earth,mem_lanes]
 rintro (i|j)
 · exact mem_lanes.mp h i
 · exact mem_lanes.mp k j
variable {X:z.ground p}
open Filter
lemma proj_ker (hp:z.Has p) (low:z.sea<=X) :
  (z.hotPair X).ker (Knobs.fst ..)<=z.hotPair (z.left.pull z.sea⊓X):=by
 intro o u hu
 obtain ⟨h,e⟩:=Zone.mem_ker.mp hu
 obtain ⟨m,n⟩:=Zone.mem_prod.mp (z.hotPair_le _ h)
 rw [← Pin.eta (z:=u)] at h ⊢
 rw [z.pair_color_iff hp low m n] at h
 rw [z.pair_color_iff hp (le_inf z.left_sea.pull low) m n]
 filter_upwards [h,z.color_zero (o:=o) hp] with ω hx zero
 simp [hx]
 rwa [show u.fst=0 from e]
lemma project (hp:z.Has p) (low:z.sea<=X)
   {L:z.soil p} (l:z.sea<=L)
   (full:z.left.send (X⊓z.earth)=L⊓z.earth) :
   (z.hotPair X).image (Knobs.fst ..)=z.hot L:=by
 apply Zone.eq_of_le_of_dim_ge
 · intro o x hx
   obtain ⟨u,h,rfl⟩:=Zone.mem_image.mp hx
   obtain ⟨m,n⟩:=Zone.mem_prod.mp (z.hotPair_le _ h)
   rw [act_fst,z.color_iff hp l m]
   rw [← Pin.eta (z:=u),z.pair_color_iff hp low m n] at h
   filter_upwards [h] with ω h
   have t:=z.left.into _ (Land.holds_inf.mpr
    ⟨h,z.zip_earth (z.color_earth ..) (z.color_earth ..)⟩)
   rw [full,left_zip,Land.holds_inf] at t;exact t.1
 · have h:=le_inf low Land.sea_earth
   have k:=(z.proj_ker hp low)
   have d:=z.dim_hotPair hp (le_inf z.left_sea.pull low)
   rw [inf_assoc] at d
   have t:=z.dim_hotPair hp low
   rw [← z.vol_add (link_ground le_rfl h (inf_le_right.trans le_sup_right))
    (le_inf z.left_sea.pull h) inf_le_right,z.vol_inf,z.left.vol,full] at t
   have e:=congrArg (· / z.unit) (Zone.dim_ker_add_image (z.hotPair X) (Knobs.fst ..))
   rw [add_div] at e
   have b:=(div_le_div_iff_of_pos_right z.unit_pos).mpr (Zone.dim_mono k)
   apply (div_le_div_iff_of_pos_right z.unit_pos).mp
   apply Scale.R.le_iff.mpr
   have u:=(t.sub d).trans (AlmostEq.fromEq (add_sub_cancel_left _ _))
   refine ((z.dim_hot hp l).trans u.symm).le.trans (AlmostLE.of_le ?_)
   rw [← Scale.R.val_sub]
   exact Scale.R.val_le.mpr (by linarith only [b,e])
end Boat
namespace Boat
open Params
variable [PrismAPI] (z:Boat)
structure Stage where
 num:z.H.Zone z.w
 den:z.H.Zone z.w
 le:den<=num
namespace Stage
variable {z}
instance:Law z.Stage (z.H.zoneSpace.prod z.H.zoneSpace) :=
 Law.pull (λX=>(X.num,X.den))
instance:AllLegal z.Stage:=⟨λX I=>⟨legal_all X.num I,legal_all X.den I⟩⟩
lemma legal_mk:Legal (mk (z:=z)):=by
 refine legal_fun λI x hx=>plot_fun λJ r y hy=>plot_fun λK t l hl => ?_
 exact ⟨(hx.reindex r).reindex t,hy.reindex t⟩
lemma legal_num:Legal (num (z:=z)):=legal_fun (λ _ _ h=>h.1)
lemma legal_den:Legal (den (z:=z)):=legal_fun (λ _ _ h=>h.2)
def obj (X:z.Stage):z.H.Obj:=⟨z.w,X.num,X.den,X.le⟩
abbrev Sub (X:z.Stage):=X.obj.Sub
abbrev El (X:z.Stage):=X.obj.El
abbrev view (X:z.Stage) {o}:=X.obj.view (s:=o)
abbrev dim (X:z.Stage):=X.obj.dim
lemma legal_obj:Legal (obj (z:=z)):=by
 refine legal_fun λI W hw => ?_
 exact ((((HX.Obj.legal_mk I).app (legal_auto z.w I)).app
  (legal_num.map hw)).app (legal_den.map hw)).app (plot_proof (λi=>(W i).le))
def sub (X:z.Stage) (U:X.Sub):z.Stage :=
 ⟨U.zone,X.den,U.lo⟩
def quo (X:z.Stage) (U:X.Sub):z.Stage :=
 ⟨X.num,U.zone,U.hi⟩
lemma legal_sub:Legal (sub (z:=z)):=by
 refine legal_fun λI W hw=>plot_fun λJ r U hu => ?_
 have hv:=hw.reindex r
 exact ⟨(HX.Obj.Sub.legal_zone.map (legal_obj.map hv)).app hu,hv.2⟩
lemma legal_quo:Legal (quo (z:=z)):=by
 refine legal_fun λI W hw=>plot_fun λJ r U hu => ?_
 have hv:=hw.reindex r
 exact ⟨hv.1,(HX.Obj.Sub.legal_zone.map (legal_obj.map hv)).app hu⟩
end Stage
variable {z} [Fair z] {p:HPrime}
structure Fits (X:z.Stage) (K L:z.soil p):Prop where
 hp:z.Has p
 low:z.sea<=K
 le:K<=L
 cover:L<=K⊔z.earth
 num:X.num<=z.hot L
 den:X.num⊓z.hot K=X.den
structure Model (X:z.Stage) (K L:z.soil p):Prop extends Fits X K L where
 fills:X.num⊔z.hot K=z.hot L
variable (z)
def theater (K L:z.soil p):z.Stage :=
 ⟨z.hot L,z.hot L⊓z.hot K,inf_le_left⟩
lemma legal_theater:Legal (λp=>z.theater (p:=p)):=by
 refine legal_fun λI q hq=>plot_fun λJ r K hk=>plot_fun λN u L hl => ?_
 have hHot:=z.legal_hot.map ((hq.reindex r).reindex u)
 have hL:=hHot.app hl
 have hK:=hHot.app (hk.reindex u)
 exact ⟨hL,((HX.Zone.legal_inf.map (legal_auto z.w N)).app hL).app hK⟩
variable {K L:z.soil p}
lemma theater_model (hp:z.Has p) (low:z.sea<=K) (le:K<=L) (cover:L<=K⊔z.earth) :
  Model (z.theater K L) K L where
 hp:=hp
 low:=low
 le:=le
 cover:=cover
 num:=le_rfl
 den:=rfl
 fills:=sup_of_le_left (z.hot_mono hp low le)
variable {z} {X:z.Stage}
namespace Fits
variable (h:Fits X K L)
include h
lemma high:z.sea<=L:=h.low.trans h.le
lemma master:X.num<=z.master p:=h.num.trans (z.hot_le _)
lemma hue {o} {x:z.Bit o} (hx:((X.num).contains x)):Hue (z.dyeHot p x) L :=
 z.dyeHot_member h.hp h.high (h.num hx)
end Fits
end Boat
end Square
end RankCircuits
end NumberTheory
end OAI
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
namespace Params
open FlightRep NF NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog Filter
variable (z:Params)
open Classical
lemma OkB.mul {z:Params} {A B} (h:z.OkB A) (k:z.OkB B):z.OkB (A*B):=by
 intro σ
 suffices e:(A*B) σ=A σ*B σ by rw [e];exact (h σ).mul (k σ)
 obtain ⟨j,_,_,_,_,g,l,u,v,d⟩:=getB z A B
 obtain ⟨r,_,s⟩:=(rep_Gal g).exists_rep σ
 have a:=g.reidx r
 have b:=l.reidx r
 have f:=rep_Gal a
 have p:=rep_mat a b b
 let w:=λi=>d (r i)
 exact (rep_ieval f p (mulB a b (u.reidx r) (v.reidx r) z.finite.out w) s).unique
  (rep_mmul a b b b (rep_ieval f p (u.reidx r) s) (rep_ieval f p (v.reidx r) s) z.finite.out w)
lemma OkB.booked {z:Params} {A} (h:z.OkB A):z.OkB (z.booked A) :=
 OkB.mul ((okB_vert ..).mpr (ok_natMat ..)) h
lemma qIu (A B):z.htB (A*B)<=z.htB A+z.htB B:=by
 rw [htB,htB,htB,← add_div]
 apply div_le_div_of_nonneg_right _ (by (exact le_of_lt (Settings.on_n z.toSettings).left))
 obtain ⟨j,_,L,a,b,g,l,u,v,d⟩:=getB z A B
 apply (ple (rep_heightAll g l (mulB g l u v z.finite.out d))
  (pa (rep_heightAll g l u) (rep_heightAll g l v))).mpr
 refine Eventually.of_forall λi => ?_
 letI:=d i
 letI:=Fintype.ofFinite (L i)
 apply ciSup_le
 intro σ
 change rowHt (a i σ*b i σ)<=_
 exact (rowHt_mul ..).trans (add_le_add
  (le_ciSup (Set.finite_range (λr=>rowHt (a i r))).bddAbove σ)
  (le_ciSup (Set.finite_range (λr=>rowHt (b i r))).bddAbove σ))
lemma qjp (A) :
  z.htB (z.booked A)<=z.logSize z.bookingNum+z.htB A:=by
 refine (z.qIu ..).trans ?_
 rw [z.htB_vert]
 gcongr
 exact z.ht_natMat _
lemma qNn :
  (1<z.ledge) ∧
  ((Much z.floorWide 1 z.basic.v)) ∧
  ((Much z.basic.v 1 z.ledge)) ∧
  ((Much z.ledge 1 z.loft)):=by
 have k:=(Scale.mid_gap z.gaps_bigger.1).1
 have e:=Scale.mid_gap k
 exact ⟨one_lt_two.trans_le (Scale.two_le _),(Scale.mid_gap z.gaps_basic.1).2,e.1,e.2⟩
lemma qTw :
  1<z.loft/\((Much z.basic.v 1 z.loft))/\((Much z.loft 1 z.bigger.v)):=by
 exact ⟨one_lt_two.trans_le (Scale.two_le _),(Scale.mid_gap z.gaps_bigger.1).1,(Scale.mid_gap z.gaps_bigger.1).2⟩
lemma qrG (r:z.roomy=true):z.d=z.bigger:=by rw [d,r];rfl
lemma d_small (r:z.roomy=false):z.d=z.basic:=by rw [d,r];rfl
variable {z} {c:Quote} {A:z.branch}
lemma Client.live (h:z.Client c):z.Live c.s:=h.1
lemma Client.wide (h:z.Client c) (r:z.roomy=true):z.Wide c.x/\z.Wide c.y:=by
 have hl:z.bigger.Mod z.loft:=Grow.of_not_flip z.qTw.2.2
 have hd:z.bigger.Mod z.ledge:=(Grow.of_not_flip z.qNn.2.2.2).expand hl
 have e:z.d.Mod z.ledge:=by rw [z.qrG r];exact hd
 have bound (x:fixed ℝ) (a:z.floorWide<=x) (b:x<=z.ledge):z.Wide x:=by
  have xp:=(zero_lt_one.trans z.gaps_floorWide.1).le.trans a
  exact ⟨⟨xp,e.of_between xp b⟩,a⟩
 exact ⟨bound c.x h.2.2.1 h.2.2.2.1,bound c.y h.2.2.2.2.1 h.2.2.2.2.2⟩
lemma Buys.ok (a:z.Buys c A):z.OkB A:=by
  rcases a with rfl | ⟨_,rfl,_,h,_⟩
  · exact z.vert_zero ▸ (okB_vert ..).mpr z.ok_zero
  · exact h.booked
lemma Buys.ht (a:z.Buys c A) (h:z.Client c):z.htB A<=c.y:=by
  rcases a with rfl | ⟨B,rfl,_,_,_⟩
  · rw [z.htB_zero];(linarith only [HB.ell_pos c.s.I,h.right.right.right.right.left,Slot.ell_lt c.s,(gaps_floorWide z).left])
  · linarith [z.qjp B,show 0<=c.x by (linarith only [HB.ell_pos c.s.I,h.right.right.left,Slot.ell_lt c.s,(gaps_floorWide z).left]),show 0<(Ej 0)⁻¹ by rw [inv_pos,(Ej_trigger 0).2.1];exact (Q_large _).1]
lemma Buys.cheap (a:z.Buys c A) (h:z.Client c) (w:z.Wide c.y) :
  z.CheapB A:=by
 exact w.1.2.of_between (z.priceB_nonneg A) ((z.priceB_le a.ok).trans (a.ht h))
end Params
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth ScaleSeq HX
open OAI.NumberTheory.EllipticRank
def History (y:Trial true) :=
 ∃ (z:Plates true) (_:Rooted z) (r:Rolling z) (b:Span z)
  (s:Low.Scope (r.trial b).toParams)
  (parts:Low.KitParts s.drop)
  (_:Low.Render (r.trial b).toPlates s parts),
  ∃ pages:Pages parts.out,
   y=⟨parts.out,pages⟩ ∧
   Gauges z/\r.SoundScan ∧
   s.L.Mod (hlog (hcard z.L))/\Testable z.L
end Square
end OAI.NumberTheory.RankCircuits
end
