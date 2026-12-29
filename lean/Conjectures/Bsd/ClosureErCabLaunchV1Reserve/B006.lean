import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B004
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B005
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lT, legal_fun → lF, HFinite → fT, Legal → lG
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private lemma wdGet.{u}{I:Obj.{u}}(x:I) (j:Stage) (a:Sample→ Type u)
   (h:Rep j I a:=by solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read,Rep.reidx]) :
   ∃r:Reidx j,∃y:∀i,a (r i),Rep r.stage x y:=h.exists_rep x
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private lemma wdHave {q:Prop}(h:q) (j:Stage) (a:Sample→ Prop)
   (t:Tr j q a:=by solve_by_elim (maxDepth:=32) [tr_readProp,tr_nonempty,rep_readType,models_push,models_empty,rep_read,rep_std,Rep.reidx]) :
   ∃r:Reidx j,∀i,a (r i):=by
 obtain ⟨r,_,g⟩:=reindex_of_eventually (t.mp h)
 exact ⟨r,g⟩
noncomputable section
namespace OAI.NumberTheory.RankCircuits
section
section
namespace VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
abbrev brisk:=QS 1100000
inductive Flank
| low
| high
structure Region (z:Archive) (a:Flank) where
 s:Slot
 low:Low s
namespace Region
variable {a:Flank}{z:Archive}
instance:Law (Region z a) (Output.fiber Slot):=Law.pull s
instance:AllLegal (Region z a):=⟨fun r=> by exact legal_all r.s⟩
lemma legal_s:lG (@s z a):=by
 (apply lF;intro I r hr)
 exact hr
lemma legal_mk:lG (@mk z a):=by
 refine lF fun _ _ h=> plot_fun fun _ r _ _=> h.reindex r
variable (r:Region z a)
def slot:Slot :=
 match a,r with
 | .low,r=> r.s
 | .high,_=> hiSlot
lemma legal_slot:lG (slot (z:=z) (a:=a)):=by
 cases a
 · exact legal_s
 · exact lF fun I _ _=> lT hiSlot I
def unit:(fixed ℝ) :=
 match a,r with
 | .low,r=> wickRatio*r.s.nu
 | .high,_=> hiSlot.mu
set_option maxHeartbeats 600000 in
lemma legal_unit:lG (unit (z:=z) (a:=a)):=by
 cases a
 · refine lF fun I _ h=>?_
   have s:=legal_s.map h
   have b:=Lift.plot_map Stamp.toBand s
   exact PV.mul (lT wickRatio I) (PV.mul (Lift.plot_map Stamp.t s)
     (PV.sub (PV.inv (Lift.plot_map Band.a b)) (PV.inv (Lift.plot_map Band.b b))))
 · exact lF fun I _ _=> lT hiSlot.mu I
lemma slot_good:r.slot.Good pin:=by
 cases a
 · exact Slot.good37 r.low.good (QS_strictMono.monotone (by decide:20000000≤30000000))
 · exact Slot.good37 good_hi (QS_strictMono.monotone (by decide:10000000≤30000000))
set_option maxHeartbeats 600000 in
lemma unit_ok:0< r.unit∧pin.Mod r.unit∧pin.Mod r.unit⁻¹:=by
 cases a
 · have m:pin.Mod wickRatio:=pin.mod_one.of_between (inv_pos.mpr (Q_pos _)).le
     (inv_le_one_of_one_le₀ (N36.one _))
   have k:=r.slot_good
   refine ⟨mul_pos (inv_pos.mpr (Q_pos _)) r.s.nu_pos,m.mul (Slot.nu35 k.1),?_⟩
   change pin.Mod (wickRatio*r.s.nu)⁻¹
   rw [wickRatio,mul_inv,inv_inv]
   exact (N36.mq (by decide:10000000≤30000000)).mul (Slot.miNu37 k)
 · exact ⟨hiSlot.mu_pos,Slot.mu35 r.slot_good.1,Slot.miMu37 r.slot_good⟩
private lemma upG (z:Archive):pin≤ z.main.G:=(QS_strictMono.monotone
 (by decide:30000000≤200000000)).trans N36.camp
def base:=z.main.G.res' r.unit (r.unit_ok.2.1.mono (upG z))
lemma legal_base:lG (base (z:=z) (a:=a)):=by
 (apply lF;intro I x hx)
 unfold base
 exact (z.main.G.legal_res'.map (legal_unit.map hx)).app (plot_proof _)
set_option maxHeartbeats 600000 in
lemma base_pos:0< r.base:=by
 have k:=r.unit_ok
 have m:=k.2.1.mono (upG z)
 apply lt_of_le_of_ne (B35.nonneg m k.1.le)
 intro e
 have j:=Scale.res_mul m (k.2.2.mono (upG z))
 change 0=z.main.G.res r.unit at e
 rw [mul_inv_cancel₀ k.1.ne',Scale.res_one,← e,zero_mul] at j
 exact one_ne_zero j
def send:CutMap (z.main.X r.slot) (z.main.pool r.s hiSlot) :=
 match a,r with
 | .low,r=> z.main.poolLow r.s hiSlot
 | .high,r=> z.main.poolHigh r.s hiSlot
lemma legal_send:lG (fun r:Region z a=> r.send):=by
 cases a
 · exact lF fun I _ h=>(z.main.legal_poolLow.map (legal_s.map h)).app (lT hiSlot I)
 · exact lF fun I _ h=>(z.main.legal_poolHigh.map (legal_s.map h)).app (lT hiSlot I)
variable [PlaceAPI]
abbrev body:=z.vf.body r.slot 0
set_option maxHeartbeats 600000 in
lemma legal_body:lG (fun r:Region z a=> r.body):=by exact lF fun I _ h=>(z.vf.legal_body.map (legal_slot.map h)).app (lT (0:Hy ℝ) I)
def expense (U):=-r.body.d U/r.base
def charge (X):=-r.body.dg X/r.base
set_option maxHeartbeats 600000 in
lemma legal_expense:lG (fun r:Region z a=> r.expense):=by
 unfold expense
 simp only [div_eq_mul_inv]
 change lG (fun r:Region z a=> fun X=>-r.body.d X*Scale.invNZ r.base r.base_pos.ne')
 refine lF fun _ _ h=> plot_fun fun I u _ v=>?_
 have a:=h.reindex u
 have s:=legal_slot.map a
 have hot:=((SQ.Setup.legal_SlotHot z.main).map s).app (lT z.vf.coat I)
 have f:=(((Curve.Bundle.legal_d (W:=z.vf.curve)).map (z.main.legal_X.map s)).app hot).app (legal_body.map a)
 exact (Scale.legal_mul.map (Scale.legal_neg.map ((f.app v).app (lT z.vf.roof.fast I)))).app
   ((Scale.legal_invNZ.map (legal_base.map a)).app (plot_proof _))
set_option maxHeartbeats 600000 in
lemma legal_charge:lG (fun r:Region z a=> r.charge):=by
 unfold charge
 simp only [div_eq_mul_inv]
 change lG (fun r:Region z a=> fun X=>-r.body.dg X*Scale.invNZ r.base r.base_pos.ne')
 refine lF fun _ _ h=> plot_fun fun I u _ v=>?_
 have a:=h.reindex u
 have s:=legal_slot.map a
 have hot:=((SQ.Setup.legal_SlotHot z.main).map s).app (lT z.vf.coat I)
 have f:=(((Curve.Bundle.legal_dg (W:=z.vf.curve)).map (z.main.legal_X.map s)).app hot).app (legal_body.map a)
 exact (Scale.legal_mul.map (Scale.legal_neg.map ((f.app v).app (lT z.vf.roof.fast I)))).app
   ((Scale.legal_invNZ.map (legal_base.map a)).app (plot_proof _))
lemma charge_eq (X):r.charge X=X.lift r.expense:=by
 unfold charge expense
 have h:lG (fun U=> r.body.d U):=by
   refine lF fun I _ v=>?_
   have s:=legal_slot.map (lT r I)
   have hot:=((SQ.Setup.legal_SlotHot z.main).map s).app (lT z.vf.coat I)
   have f:=((Curve.Bundle.legal_d (W:=z.vf.curve)).map (z.main.legal_X.map s)).app hot
   exact ((f.app (legal_body.map (lT r I))).app v).app (lT z.vf.roof.fast I)
 have l:lG (fun U=>-r.body.d U):=lF fun _ _ p=> Scale.legal_neg.map (h.map p)
 rw [Flag.lift_div _ _ _ l,Flag.lift_neg _ _ h]
 rfl
def Brisk (U):=brisk.Mod (r.expense U).val
end Region
end VF
namespace Archive
open NSA VF Square Igneous
variable (z:Archive){s:Slot}
abbrev lReg (l:Low s):Region z .low:=⟨s,l⟩
abbrev hReg (l:Low s):Region z .high:=⟨s,l⟩
lemma legal_lReg:NSA.Legal (@lReg z):=by exact Region.legal_mk
lemma legal_hReg:NSA.Legal (@hReg z):=by exact Region.legal_mk
end Archive
end
end
section
section
namespace VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
lemma gS_brisk:gS< brisk:=by exact QS_strictMono (by decide:1000000<1100000)
lemma brisk_pin:brisk< pin:=by exact QS_strictMono (by decide:1100000<30000000)
lemma mist_gS:mist< gS:=by exact QS_strictMono (by decide:3300<1000000)
variable (z:Archive)
lemma pin_d:pin≤ z.main.d:=by exact (QS_strictMono.monotone (by decide:30000000≤200000000)).trans z.main.gaps_d.1.le
lemma pin_G:pin≤ z.main.G:=by exact Region.upG z
lemma brisk_G:brisk≤ z.main.G:=brisk_pin.le.trans (pin_G z)
lemma gS_G:gS≤ z.main.G:=gS_brisk.le.trans (brisk_G z)
private lemma compVal {g:Scale}{x:Hy ℝ}(p:0< x) (m:g.Mod x) (u:g.Mod x⁻¹) :
   Grow 2 x (g.res x).val∧Grow 2 (g.res x).val x:=by
 have k:=(Scale.Tiny.mul_mod (Scale.res_approx m) u).mul_mod (B35.twoMod g)
 have a:=Much.abs_lt k
 rw [abs_one] at a
 obtain ⟨l,r⟩:=abs_lt.mp a
 rw [mul_right_comm,← div_eq_mul_inv,lt_div_iff₀ p] at l
 rw [mul_right_comm,← div_eq_mul_inv,div_lt_iff₀ p] at r
 have j:0≤(g.res x).val:=B36.pos m p.le
 have twice (y:Hy ℝ):Grow 2 (2*y) y:=by simpa only [one_mul] using Grow.mul B35.twice (Grow.refl y)
 exact ⟨Grow.trans (K36.rise p.le (by linarith only [r])) (twice _),
   Grow.trans (K36.rise j (by linarith only [l,p])) (twice _)⟩
set_option maxHeartbeats 420000 in
lemma edge_v {G g:Scale}(h:g≤ G) :
   Grow 2 g.v (G.res g.v).val∧Grow 2 (G.res g.v).val g.v:=by
 apply compVal g.v_pos (Scale.le_def.mp h)
 exact G.mod_one.of_between (inv_pos.mpr g.v_pos).le (inv_le_one_of_one_le₀ (one_le_two.trans g.two_le))
section
variable [PlaceAPI]
lemma pin_f:pin≤ z.vf.f :=
 QS_strictMono.monotone (by decide:30000000≤40000001)
lemma f_r:z.vf.f≤ z.main.r :=
 QS_strictMono.monotone (by decide:40000001≤300000000)
lemma f_h:z.vf.f≤ z.main.h :=
 QS_strictMono.monotone (by decide:40000001≤400000000)
lemma f_u:z.vf.f≤ z.main.u :=
 QS_strictMono.monotone (by decide:40000001≤200000000)
lemma f_G:z.vf.f≤ z.main.G :=
 (f_r z).trans z.main.rG.le
end
namespace Region
variable {z}{a:Flank}(r:Region z a)
set_option maxHeartbeats 420000 in
lemma base_pin:pin.Mod r.base.val∧pin.Mod r.base.val⁻¹∧
   Grow 2 r.unit r.base.val∧Grow 2 r.base.val r.unit:=by
 have e:=Scale.res_approx (r.unit_ok.2.1.mono (pin_G z))
 change AlmostEq z.main.G.v r.unit r.base.val at e
 obtain ⟨p,m,i⟩:=r.unit_ok
 have l:=pin_G z
 refine ⟨B35.resMod l m,?_,compVal p (m.mono l) (i.mono l)⟩
 change pin.Mod (z.main.G.res r.unit).val⁻¹
 have u:=B35.resMod l i
 rw [Scale.res_inv (m.mono l) (fun h=> by
   have k:=h.mul_mod (i.mono l)
   rw [mul_inv_cancel₀ p.ne'] at k
   exact k (Grow.refl _)),Scale.R.val_inv] at u
 exact u
lemma slot_f [PlaceAPI]:r.slot.Good z.vf.f:=by
 exact Slot.good37 r.slot_good (pin_f z)
section
variable {x y w g:Hy ℝ}
private lemma wp:0< wickRatio:=inv_pos.mpr (Q_pos _)
private lemma wt:brisk.Tiny wickRatio:=
 K36.inv (fun h=> Q_gap (by decide:1100000<10000000) (Grow.change h (QS_cmp _).1))
private lemma small2 (h:Much g x y):Much 2 x y:=fun u=> h (Grow.weaken u)
private lemma strict6 (h:Much g x y) (p:0< y):x≤ y:=
 (le_abs_self _).trans (h.abs_lt.le.trans (abs_of_pos p).le)
private lemma times6 (h:Much g x y) (p:0< w):Much g (x*w) (y*w):=by
 intro a
 have u:=Grow.mul a (Grow.refl w⁻¹)
 rw [mul_inv_cancel_right₀ p.ne',mul_inv_cancel_right₀ p.ne'] at u
 exact h u
private lemma tms6 (h:Much g x y) (p:0< w):Much g (w*x) (w*y):=by
 rw [mul_comm w,mul_comm w];exact times6 h p
private lemma erase6 (h:Much g (x*w) (y*w)):Much g x y:=
 fun a=> h (Grow.mul a (Grow.refl _))
private lemma mult6 (h:Grow g x 1) (k:Grow g y w):Grow g (x*y) w:=by
 simpa only [one_mul] using Grow.mul h k
private lemma twice6 (x:Hy ℝ):Grow g (2*x) x:=mult6 (Grow.weaken B35.twice) (Grow.refl _)
private lemma double6 (p:0< x) (h:x/2≤ y):Grow g x y:=
 Grow.trans (K36.rise p.le ((div_le_iff₀' zero_lt_two).mp h)) (twice6 _)
private lemma powDown6 {n:ℕ}(h:Much g (x^n) 1):Much g x 1:=by
 intro k;apply h;simpa only [one_pow] using Grow.pow k n
private lemma lowTiny:brisk.Tiny lowWidth:=
 powDown6 (n:=10) (by rw [lowWidth_rule.2];exact wt)
private lemma lowCmp:Much brisk.v wickRatio lowWidth:=by
 have k:=times6 (Much.mul_bounded lowTiny (K36.pow lowTiny.mod 8)) lowWidth_rule.1
 rw [mul_comm lowWidth,← pow_succ,← pow_succ,one_mul] at k
 rwa [lowWidth_rule.2] at k
private lemma above (s:Slot) (h:Low s):Much brisk.v 1 s.nu:=by
 have u:=Grow.mul (double6 (pow_pos wp 2) h.2.2.2.1)
   (Grow.trans (Much.grow lowCmp) (double6 lowWidth_rule.1 h.2.1))
 have l:Grow brisk.v s.b (wickRatio^8):=Grow.trans (K36.rise s.b_pos.le s.b_le) (Grow.trans (twice6 _) (K36.rise s.a_pos.le h.1.2))
 have k:=times6 (Much.mul_bounded wt (K36.pow wt.mod 4)) (pow_pos wp 3)
 rw [one_mul, mul_comm wickRatio,← pow_succ,← pow_add] at k
 rw [← pow_succ] at u
 have d:Much brisk.v s.b s.mu:=Grow.trans_much l (Much.trans_grow k u)
 apply erase6 (w:=s.b)
 rw [one_mul]
 exact Much.trans_grow d (K36.rise s.mu_pos.le ((div_le_iff₀ s.b_pos).mp s.nu_bounds.1))
private lemma posSelf6 (s:Slot):0≤ s.self:=
 (half_pos (mul_pos s.t_pos s.nu_pos)).le.trans s.self_bounds.1
private lemma lowSelf (s:Slot) (h:Low s):Much brisk.v s.self (wickRatio*s.nu):=by
 have k:=Grow.trans_much (Grow.trans (K36.rise s.t_pos.le h.2.2.2.2) (twice6 _))
   (show Much brisk.v (wickRatio^2) (wickRatio*s.ell) by
     rw [sq];exact tms6 (Much.trans_grow lowCmp (double6 lowWidth_rule.1 h.2.1)) wp)
 have a:=times6 k s.nu_pos
 have c:s.self*s.ell≤2*(2*(s.t*s.nu)):=by
   refine (mul_le_mul_of_nonneg_right s.self_bounds.2 s.ell_pos.le).trans ?_
   have j:s.t*s.ell≤ s.nu*(2*s.a):=
     ((div_le_iff₀ s.b_pos).mp s.nu_bounds.1).trans (mul_le_mul_of_nonneg_left s.b_le s.nu_pos.le)
   field_simp [s.a_pos]
   nlinarith only [mul_le_mul_of_nonneg_left j s.t_pos.le]
 apply erase6 (w:=s.ell)
 rw [mul_right_comm wickRatio] at a
 exact Grow.trans_much (Grow.trans (K36.rise (mul_nonneg (posSelf6 s) s.ell_pos.le) c)
   (Grow.trans (twice6 _) (twice6 _))) a
private lemma hiFacts:Much brisk.v wickRatio hiSlot.mu∧brisk.Tiny hiSlot.nu∧
   Much brisk.v hiSlot.self hiSlot.mu:=by
 have w:hiSlot.t^2=wickRatio:=by
   rw [hiSlot_eq.2.2,(trop_hsqrt _).2,max_eq_left wp.le]
 have tiny:(QS 3000000).Tiny hiSlot.t:=by
   apply powDown6 (n:=2)
   rw [w]
   exact K36.inv (fun h=> Q_gap (by decide:3000000<10000000) (Grow.change h (QS_cmp _).1))
 have b:brisk.Tiny hiSlot.t:=tiny.mono (QS_strictMono.monotone (by decide:1100000≤3000000))
 have x:Much brisk.v hiSlot.t hiSlot.ell:=by
   intro h
   have m:=(tiny.mul_mod (QS_cmp 3000000).2).mono (QS_strictMono.monotone (by decide:1100000≤3000000))
   have a:=Grow.mul h (Grow.refl (Q 3000000))
   rw [Slot.ell,hiSlot_eq.2.1,inv_mul_cancel₀ (Q_pos _).ne'] at a
   exact m a
 have y:Much brisk.v wickRatio hiSlot.mu:=by
   rw [← w,sq];exact tms6 x hiSlot.t_pos
 have e:1≤ hiSlot.a:=by rw [Slot.a,hiSlot_eq.1];exact N36.one _
 have n:=hiSlot.nu_bounds.2.trans (div_le_self hiSlot.mu_pos.le e)
 have j:=mul_le_of_le_one_right hiSlot.t_pos.le hiSlot.ell_lt.le
 refine ⟨y,Grow.trans_much (K36.rise hiSlot.nu_pos.le (n.trans j)) b,?_⟩
 have s:=hiSlot.self_bounds.2.trans (mul_le_mul_of_nonneg_left
   (div_le_self (mul_nonneg hiSlot.t_pos.le zero_le_two) e) hiSlot.t_pos.le)
 rw [← mul_assoc,← sq,w,mul_comm] at s
 exact Grow.trans_much (Grow.trans (K36.rise (posSelf6 _) s) (twice6 _)) y
private lemma charge6 {s:Slot}{u:Hy ℝ}(p:0< u) (h:Much brisk.v s.self u)
   (k:Grow 2 ((1+s.nu)*(s.mu+wickRatio)) u):Much 2 (allowance s) (Q 4300*u):=by
 have d:=Grow.add k (Much.grow (small2 h))
 have q:=small2 (Grow.trans_much (K36.same _) (Q_gap (by decide:4200<4300)))
 exact Grow.trans_much (Grow.mul (Grow.refl _) d) (times6 q p)
end
set_option maxHeartbeats 700000 in
lemma geometry :
   Much brisk.v (r.slot.self) (r.unit)∧
   Much brisk.v (r.slot.mu*r.slot.nu) (r.unit)∧
   Much 2 (allowance r.slot) (Q 4300*r.unit)∧
   Much brisk.v (r.unit) (r.s.nu*hiSlot.mu)∧
   wickRatio*r.slot.nu≤ r.unit:=by
 cases a
 · simp only [slot,unit]
   have n:=above r.s r.low
   have u:=lowSelf r.s r.low
   have t:=times6 wt wp
   rw [one_mul,← sq] at t
   have m:=Grow.trans_much (Grow.trans (K36.rise r.s.mu_pos.le
     ((mul_le_of_le_one_right r.s.t_pos.le r.s.ell_lt.le).trans r.low.2.2.2.2)) (twice6 _)) t
   refine ⟨u,times6 m r.s.nu_pos,charge6 (mul_pos wp r.s.nu_pos) u ?_,?_,le_rfl⟩
   · rw [mul_comm wickRatio]
     exact Grow.mul (Grow.add (Much.grow (small2 n)) (Grow.refl _))
       (Grow.add (Much.grow (small2 m)) (Grow.refl _))
   rw [mul_comm wickRatio]
   exact tms6 hiFacts.1 r.s.nu_pos
 · simp only [slot,unit]
   obtain ⟨w,n,u⟩:=hiFacts
   have k:=tms6 n hiSlot.mu_pos
   rw [mul_one] at k
   have t:=times6 (above r.s r.low) hiSlot.mu_pos
   rw [one_mul] at t
   refine ⟨u,k,charge6 hiSlot.mu_pos u ?_,t,?_⟩
   · exact mult6 (Grow.add (Grow.refl _) (Much.grow (small2 n)))
       (Grow.add (Grow.refl _) (Much.grow (small2 w)))
   exact (mul_le_of_le_one_right wp.le (strict6 n one_pos)).trans (strict6 w hiSlot.mu_pos)
lemma tax_small [PlaceAPI]:Much brisk.v (z.vf.tax r.slot) (r.unit):=by
 rw [z.vf.tax_eq]
 exact Grow.trans_much (mult6 (Grow.weaken z.vf.K_bounds.2) (Grow.refl _)) r.geometry.1
end Region
end VF
end
end
section
section
namespace VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous Region NSA.Pin35
structure Arrival (z:Archive) (L T H:Slot) (p:HPrime) (k:(fixed ℕ)):Prop where
 low:Low L
 main:H.Good gS
 sub:T.RadSub H
 pair:z.main.Pairing L T p k
variable {z:Archive}{L T H:Slot}{p:HPrime}{k:(fixed ℕ)}
namespace Arrival
variable (a:Arrival z L T H p k)
include a
lemma good_low:L.Good pin:=by exact Slot.good37 a.low.good (QS_strictMono.monotone (by decide:20000000≤30000000))
lemma good_high:H.Good pin:=by exact Slot.good37 a.main (gS_brisk.le.trans brisk_pin.le)
private lemma mod6:T.Mod gS:=by
 obtain ⟨l,u,t⟩:=a.sub
 refine ⟨B35.down (Slot.mb36 a.main.1) T.a_pos.le (T.lt.le.trans u),
   B35.down a.main.1.2.1 (inv_pos.mpr T.a_pos).le (inv_anti₀ H.a_pos l),?_⟩
 rw [t];exact a.main.1.2.2
private lemma inv6:gS.Mod T.t⁻¹:=by rw [a.sub.2.2];exact a.main.2.1
lemma good_tile:T.Good pin:=by
 refine ⟨Slot.later35 a.mod6 (gS_brisk.le.trans brisk_pin.le),
   a.inv6.mono (gS_brisk.le.trans brisk_pin.le),?_⟩
 rw [← a.pair.align.ell]
 exact a.good_low.2.2
lemma live:z.main.Live H:=z.main.live (Slot.later35 a.good_high.1 (QS_strictMono.monotone (by decide:30000000≤200000000)))
lemma p_mod:pin.Mod p.num:=by
 have:p.num≤ p.num^k:=by
   have o:=a.pair.pos
   have r:1≤ p.num:=one_le_two.trans p.num_two_le
   revert o r;refine (ask (ad (ad start p) k) _).use ?_;rintro ⟨⟨_,p⟩,k⟩ o r
   exact le_self_pow₀ r o.ne'
 exact B35.down (a.good_tile.1.1.mul a.good_low.1.2.1) p.num_pos.le (by
   rw [a.pair.left,mul_inv_cancel_right₀ L.a_pos.ne'];exact this)
lemma log:pin.Mod p.log:=by exact B35.down a.p_mod p.log_pos.le p.log_bounds.2
set_option maxHeartbeats 850000 in
lemma volume :
   pin.Mod (hitDim L T p)∧Much 2 (wickRatio^3) (hitDim L T p):=by
 refine ⟨(a.good_low.1.2.2.mul (Slot.nu35 a.good_tile.1)).mul a.log,?_⟩
 have n:gS.Mod (T.b*T.t⁻¹):=(Slot.mb36 a.mod6).mul a.inv6
 have m:Grow gS.v T.ell T.nu:=by
   apply Grow.trans _ (mult6 n (Grow.refl T.nu))
   exact K36.rise T.ell_pos.le (by
     have h:=(div_le_iff₀ T.b_pos).mp T.nu_bounds.1
     rw [Slot.mu] at h
     rw [mul_right_comm,← div_eq_mul_inv,le_div_iff₀ T.t_pos,mul_comm]
     exact h.trans_eq (mul_comm ..))
 rw [← a.pair.align.ell] at m
 have c:Much gS.v wickRatio T.nu:=fun t=> lowCmp
   (Grow.change (Grow.trans (Grow.trans (double6 lowWidth_rule.1 a.low.2.1) m) t) gS_brisk.le)
 have q:=tms6 c (pow_pos wp 2)
 have d:=Grow.mul (double6 (pow_pos wp 2) a.low.2.2.2.1) (Grow.refl (g:=gS.v) T.nu)
 have j:=Grow.mul (Grow.refl (g:=gS.v) (L.t*T.nu)) (double6 one_pos p.log_bounds.1)
 rw [mul_one] at j
 rw [← pow_succ] at q
 exact small2 (Much.trans_grow q (Grow.trans d j))
lemma sized:Sized (hitDim L T p):=by
 have p:=mul_pos (mul_pos L.t_pos T.nu_pos) p.log_pos
 refine ⟨p,a.volume.1,B35.down ((N36.mq (by decide:10000000≤30000000)).pow 3)
   (inv_pos.mpr p).le ?_⟩
 have h:=inv_anti₀ (pow_pos wp 3) (strict6 a.volume.2 p)
 rwa [wickRatio,inv_pow,inv_inv] at h
private lemma short6:gS.Tiny L.ell:=
 Grow.trans_much (Grow.trans (K36.rise L.ell_pos.le a.low.2.2.1) (twice6 _))
   (lowTiny.mono gS_brisk.le)
lemma error_low:gS.Tiny (L.ell+L.t/T.t):=by
 apply a.short6.add
 rw [div_eq_mul_inv]
 have w:=wt.mono gS_brisk.le
 apply Scale.Tiny.mul_mod _ a.inv6
 exact Grow.trans_much (Grow.trans (K36.rise L.t_pos.le a.low.2.2.2.2) (twice6 _))
   (by rw [sq];exact w.mul_mod w.mod)
set_option maxHeartbeats 850000 in
lemma error_high :
   gS.Tiny (T.ell+T.t/((p.num^k)*L.t)):=by
 apply Scale.Tiny.add (by rw [← a.pair.align.ell];exact a.short6)
 have w:=wt.mono gS_brisk.le
 have c:=times6 (w.mul_mod (K36.pow w.mod 5)) (pow_pos wp 2)
 rw [mul_comm wickRatio,← pow_succ,← pow_add,one_mul] at c
 have h:=times6 (Grow.trans_much (K36.rise L.a_pos.le a.low.1.2)
   (Much.trans_grow c (double6 (pow_pos wp 2) a.low.2.2.2.1))) (inv_pos.mpr L.t_pos)
 rw [mul_inv_cancel₀ L.t_pos.ne'] at h
 have e:=Much.mul_bounded h (a.mod6.2.2.mul a.mod6.2.1)
 rw [show T.t/(p.num^k*L.t)=L.a*L.t⁻¹*(T.t*T.a⁻¹) from by
   rw [a.pair.left,div_eq_mul_inv,mul_inv,mul_inv]
   calc
     _=T.t*(p.num^k)⁻¹*L.t⁻¹*(L.a*L.a⁻¹):=by rw [mul_inv_cancel₀ L.a_pos.ne',mul_one,mul_assoc]
     _=_:=by ring]
 exact e
lemma reads:HitReads L T pin:=by exact ⟨a.good_low.1.2.2,a.good_low.2.1,a.good_tile.1.2.2,a.good_tile.2.1,a.good_low.2.2⟩
lemma dim_lens:(z.main.Lens L T p).dim=z.main.G.res (hitDim L T p) :=
 z.main.dim_Lens a.pair
set_option maxHeartbeats 850000 in
lemma unit_lens:(z.main.Lens L T p).volumeUnit=(z.main.Lens L T p).dim:=by
 rw [volumeUnit_eq,a.dim_lens]
 rw [a.dim_lens]
 have l:pin≤ z.main.G:=pin_G z
 have k:=B35.down z.main.G.mod_one (inv_pos.mpr z.main.G.v_pos).le
   (inv_le_one_of_one_le₀ (one_le_two.trans z.main.G.two_le))
 apply (Scale.res_le_iff k (a.sized.2.1.mono l)).mpr
 apply B35.le
 rw [inv_le_comm₀ z.main.G.v_pos a.sized.1]
 exact (B35.far (a.sized.2.2.mono (pin_d z))
   (Scale.lt_def.mp (lt_of_lt_of_le (show z.main.d< z.main.r by
     by_contra! u;exact z.main.gaps_d.2 (z.main.on_r.2.mono u)) z.main.rG.le)) z.main.G.v_pos).le
abbrev lo:=z.main.loCut a.pair a.pair.low le_rfl
abbrev hi:=z.main.hiCut a.pair a.live a.sub.le
lemma lo_apply (U) :
   a.lo U=(z.main.lo L T p).image (z.main.paint L p .canon U):=by
 rw [lo,z.main.loCut_eq,Plates.loOn,
   z.main.resY_self a.pair.low a.pair.has z.main.valid_canon]
 simp
lemma hi_apply (U) :
   a.hi U=(z.main.hiOn L T H p).image (z.main.paint H p .canon U):=rfl
end Arrival
end VF
end
end
section
section
namespace VF
open NSA Growth ScaleSeq Square HX HX.Obj Igneous
namespace Region
variable [PlaceAPI]
variable {z:Archive}{a:Flank}(r:Region z a)
@[simp] lemma expense_bot:r.expense ⊥=0:=by
 rw [expense,r.body.d_bot]
 simp
lemma base_div {x y:(fixed ℝ)}(h:AlmostLE z.vf.f.v x y) :
   AlmostLE z.vf.f.v (x/r.base.val) (y/r.base.val):=by
 rw [div_eq_mul_inv,div_eq_mul_inv]
 exact AlmostLE.mul_right_nonneg h
   (inv_pos.mpr (D37.positive38 r.base_pos)).le
   (r.base_pin.2.1.mono (pin_f z))
set_option maxHeartbeats 500000 in
lemma expense_submod_f (U V) :
   AlmostLE (z.main.G.res z.vf.f.v) (r.expense (U⊓V)+r.expense (U⊔V)) (r.expense U+r.expense V):=by
 simp only [expense,← add_div]
 suffices h:AlmostLE z.vf.f.v ((- (r.body.d (U⊓V)).val+- (r.body.d (U⊔V)).val)/r.base.val)
     ((- (r.body.d U).val+- (r.body.d V).val)/r.base.val) from by
   exact (C38.pass (f_G z)).mpr h
 apply r.base_div
 have t:=B35.weaken (f_h z) (r.body.super U V)
 exact B35.move t (by simp only [Scale.R.val_add];exact le_of_eq (by abel))
lemma expense_submod (U V) :
   AlmostLE (z.main.G.res brisk.v) (r.expense (U⊓V)+r.expense (U⊔V)) (r.expense U+r.expense V):=by
 exact (C38.pass (brisk_G z)).mpr (B35.weaken (brisk_pin.le.trans (pin_f z))
   ((C38.pass (f_G z)).mp (r.expense_submod_f U V)))
lemma Brisk.mod {r:Region z a}{U}(h:r.Brisk U) :
   z.vf.f.Mod (r.body.d U).val:=by
 unfold Brisk expense at h
 rw [Scale.R.val_div,Scale.R.val_neg] at h
 have u:=((h.mono (brisk_pin.le.trans (pin_f z))).mul (r.base_pin.1.mono (pin_f z))).neg
 rwa [div_mul_cancel₀ _ (D37.positive38 r.base_pos).ne',neg_neg] at u
variable [SQ.Passage]
private lemma norm6 {x:Hy ℝ}(h:Much brisk.v x r.unit):brisk.Tiny (x/r.base.val):=by
 have a:=times6 (Much.trans_grow h (Grow.weaken r.base_pin.2.2.1))
   (inv_pos.mpr (D37.positive38 r.base_pos))
 rw [mul_inv_cancel₀ (D37.positive38 r.base_pos).ne',← div_eq_mul_inv] at a
 exact a
set_option maxHeartbeats 500000 in
lemma expense_nonneg (U) :
   AlmostLE (z.main.G.res brisk.v) 0 (r.expense U):=by
 unfold expense body
 have h:=z.vf.body_upper r.slot_f (x:=0) z.vf.f.mod_zero U
 rw [max_self,zero_mul,add_zero] at h
 apply (C38.pass (brisk_G z)).mpr
 have k:=B35.weaken (brisk_pin.le.trans (pin_f z)) (r.base_div h)
 have u:=B35.bound (r.norm6 r.tax_small) (sub_zero _).le
 apply B35.move (B35.seq k u)
 rw [Scale.R.val_zero,Scale.R.val_div,Scale.R.val_neg,neg_div,zero_sub,neg_neg,sub_zero]
set_option maxHeartbeats 500000 in
lemma expense_top :
   AlmostEq (z.main.G.res brisk.v) (r.expense ⊤) 0:=by
 refine AlmostLE.antisymm ?_ (r.expense_nonneg _)
 unfold expense body
 rw [Curve.Bundle.d_top]
 have h:=z.vf.body_vol_lower r.slot_f (x:=0) z.vf.f.mod_zero
 rw [zero_mul,add_zero] at h
 apply (C38.pass (brisk_G z)).mpr
 have k:=B35.weaken (brisk_pin.le.trans (pin_f z)) (r.base_div h)
 have u:AlmostLE brisk.v 0 (-(r.slot.mu*r.slot.nu)/r.base.val):=
   B35.bound (r.norm6 r.geometry.2.1) (by rw [neg_div,zero_sub,neg_neg])
 apply B35.move (B35.seq u k)
 rw [Scale.R.val_zero,Scale.R.val_div,Scale.R.val_neg,neg_div,zero_sub,sub_zero]
private lemma two6 {x y u v:Hy ℝ}(a:brisk.Mod u) (b:brisk.Mod v)
   (p:AlmostLE brisk.v 0 x) (q:AlmostLE brisk.v 0 y) (k:AlmostLE brisk.v (x+y) (u+v)):
   brisk.Mod x∧brisk.Mod y:=
 ⟨B35.bounded brisk.mod_zero (a.add b) p (B35.combine k q (le_of_eq (by abel))),
   B35.bounded brisk.mod_zero (a.add b) q (B35.combine k p (le_of_eq (by abel)))⟩
set_option maxHeartbeats 650000 in
private lemma pair6 {r:Region z a}{U V}(u:r.Brisk U) (v:r.Brisk V):
   r.Brisk (U⊓V)∧r.Brisk (U⊔V):=by
 have l:=brisk_G z
 have h:=((C38.pass l).mp (r.expense_nonneg (U⊓V)))
 have k:=((C38.pass l).mp (r.expense_nonneg (U⊔V)))
 have j:=((C38.pass l).mp (r.expense_submod U V))
 rw [Scale.R.val_zero] at h k
 rw [Scale.R.val_add,Scale.R.val_add] at j
 exact two6 (x:=(r.expense (U⊓V)).val) (y:=(r.expense (U⊔V)).val)
   (u:=(r.expense U).val) (v:=(r.expense V).val) u v h k j
set_option maxHeartbeats 500000 in
lemma Brisk.sup {r:Region z a}{U V}(u:r.Brisk U) (v:r.Brisk V) :
   r.Brisk (U⊔V):=by
 exact (pair6 u v).2
set_option maxHeartbeats 500000 in
lemma Brisk.inf {r:Region z a}{U V}(u:r.Brisk U) (v:r.Brisk V) :
   r.Brisk (U⊓V):=by
 exact (pair6 u v).1
lemma Brisk.stable {r:Region z a}{U}(u:r.Brisk U) :
   z.main.Stable r.slot z.vf.f U :=
 z.vf.body_stable r.slot_f (x:=0) z.vf.f.mod_zero u.mod
end Region
end VF
end
end
end OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.EllipticRank
section
section
namespace ANG
open Wind Set Filter
open scoped Topology
variable {ι:Type}[Fintype ι]
variable {x y z:Sector ι}
private def bad (x y z:Sector ι) (a b c:Face ι):Set (Mom ι × ℝ) :=
 {s | ∃p∈ x.cone,∃q∈ y.cone,p+q-s.1∈ z.cone∧
   a p+b q-c (p+q-s.1)≤ s.2}
private lemma bad_poly (a b c:Face ι):PolyCone (bad x y z a b c):=by
 let l:=ContinuousLinearMap.fst ℝ (Mom ι × ℝ) (Mom ι × Mom ι)
 let r:=ContinuousLinearMap.snd ℝ (Mom ι × ℝ) (Mom ι × Mom ι)
 let p:=(ContinuousLinearMap.fst ℝ _ _).comp r
 let q:=(ContinuousLinearMap.snd ℝ _ _).comp r
 let t:=p+q-(ContinuousLinearMap.fst ℝ _ _).comp l
 let h:=(ContinuousLinearMap.snd ℝ _ _).comp l
 convert ((((PolyCone.sector x).preimage p).inter
   (((PolyCone.sector y).preimage q).inter
     (((PolyCone.sector z).preimage t).inter (.half (a.comp p+b.comp q-c.comp t-h))))).proj) using 1
 ext
 simp [bad,l,r,p,q,t,h,exists_and_left]
lemma balance {a b c:Face ι}
   (h:∀p∈ x.cone,∀q∈ y.cone,p+q∈ z.cone→(p+q) none=1→
     c (p+q)≤ a p+b q) :
   ∃f:Face ι,(∀s∈ x,f (dir s)≤ a (dir s))∧
     (∀s∈ y,f (dir s)≤ b (dir s))∧
     (∀s∈ z,c (dir s)≤ f (dir s)):=by
 have out:((0:Mom ι),-1) ∉ bad x y z a b c:=by
   rintro ⟨p,hp,q,hq,r,e⟩
   simp only [sub_zero] at r e
   have p0:=Sector.nonneg hp
   have q0:=Sector.nonneg hq
   rcases eq_or_lt_of_le (add_nonneg p0 q0) with w|w
   · obtain rfl:=Sector.eq_zero hp (by linarith)
     obtain rfl:=Sector.eq_zero hq (by linarith)
     norm_num at e
   · have v:=inv_pos.mpr w
     have g:=h _ (Sector.smul v.le hp) _ (Sector.smul v.le hq)
       (by rw [← smul_add];exact Sector.smul v.le r)
       (by rw [← smul_add];simpa using inv_mul_cancel₀ w.ne')
     rw [← smul_add,map_smul,map_smul,map_smul,← smul_add] at g
     have:=le_of_mul_le_mul_left g v
     linarith only [this,e]
 obtain ⟨T,m⟩:=bad_poly (x:=x) (y:=y) (z:=z) a b c
 rw [m] at out
 push Not at out
 obtain ⟨g,hg,pos⟩:=out
 let f:=(g (0,-1))⁻¹•g.comp (ContinuousLinearMap.inl ℝ (Mom ι) ℝ)
 have low (t:Mom ι) (r) (w:(t,r)∈ bad x y z a b c):f t≤ r:=by
   have j:=(m _).mp w _ hg
   rw [show (t,r)=(t,0)-r • ((0:Mom ι),-1) by ext <;> simp,
     map_sub,map_smul,smul_eq_mul,mul_comm] at j
   exact (inv_mul_le_iff₀ pos).mpr (sub_nonpos.mp j)
 refine ⟨f,fun s m=> low _ _ ⟨_,(Sector.dir_mem_cone _).mpr m,
   0,y.zero_mem_cone,by simp,by simp⟩,
   fun s m=> low _ _ ⟨0,x.zero_mem_cone,_,(Sector.dir_mem_cone _).mpr m,by simp,by simp⟩,
   fun s m=>?_⟩
 simpa using low (-(dir s)) (-(c (dir s)))
   ⟨0,x.zero_mem_cone,0,y.zero_mem_cone,by simpa,by simp⟩
lemma across (dis:Disjoint (x:Set (Slope ι)) (y:Set (Slope ι))) (a b:Face ι) :
   ∃f:Face ι,(∀s∈ x,f (dir s)≤ a (dir s))∧(∀s∈ y,b (dir s)≤ f (dir s)):=by
 obtain ⟨f,h,_,j⟩:=balance (a:=a) (b:=a) (c:=b) (x:=x) (y:=x) (z:=y)
   (fun p hp q hq r e=> by
     have pos:=e.symm ▸ zero_lt_one (α:=ℝ)
     exact (Set.disjoint_left.mp dis
       ((Sector.cone_iff pos).mp (Sector.add hp hq))
       ((Sector.cone_iff pos).mp r)).elim)
 exact ⟨_,h,j⟩
end ANG
end
end
section
section
namespace ANG
open Wind Set Filter
open scoped Topology
variable {ι:Type}[Fintype ι]
def hullSet (k l:Sector ι):Set (Slope ι) :=
 {x | ∃p∈ k.cone,dir x-p∈ l.cone}
lemma hullSet_left (k l:Sector ι):k.carrier⊆ hullSet k l :=
 fun x m=>⟨dir x,(Sector.dir_mem_cone x).mpr m,by simp⟩
lemma hullSet_poly (k l:Sector ι):Wind.Poly (hullSet k l):=by
 let r:=ContinuousLinearMap.fst ℝ (Mom ι) (Mom ι)
 let p:=ContinuousLinearMap.snd ℝ (Mom ι) (Mom ι)
 obtain ⟨F,h⟩:=(((PolyCone.sector k).preimage p).inter
   ((PolyCone.sector l).preimage (r-p))).proj
 exact ⟨F,fun x=> h (dir x)⟩
lemma hullSet_compact (k l:Sector ι):IsCompact (hullSet k l):=by
 let g (z:Mom ι × Mom ι) (i:ι):=(z.1+z.2) (some i)
 apply (((k.cone_slice_compact 1).prod (l.cone_slice_compact 1)).image
   (show Continuous g by unfold g;fun_prop)).of_isClosed_subset (hullSet_poly k l).isClosed
 rintro x ⟨p,m,n⟩
 refine ⟨(p,dir x-p),⟨⟨m,?_⟩,⟨n,?_⟩⟩,?_⟩
 · simpa using Sector.nonneg n
 · simpa using Sector.nonneg m
 · ext;simp [g]
def hull (k l:Sector ι):Sector ι :=
 ⟨hullSet k l,hullSet_poly k l,hullSet_compact k l,k.solid.mono (interior_mono (hullSet_left k l))⟩
lemma hull_left (k l:Sector ι):k≤ hull k l:=hullSet_left k l
lemma hull_right (k l:Sector ι):l≤ hull k l:=fun x m=>
 ⟨0,k.zero_mem_cone,by simpa using (Sector.dir_mem_cone x).mpr m⟩
variable {k l:Sector ι}
lemma hull_split {r:Mom ι}(m:r∈(hull k l).cone) :
   ∃p∈ k.cone,∃q∈ l.cone,p+q=r:=by
 obtain ⟨t,t0,x,⟨p,p0,q0⟩,rfl⟩:=m
 exact ⟨_,Sector.smul t0 p0,_,Sector.smul t0 q0,by rw [←smul_add,add_sub_cancel]⟩
lemma hull_le {n:Sector ι}(m:k≤ n) (j:l≤ n) :
   hull k l≤ n:=by
 intro x mx
 obtain ⟨p,h,q,g,e⟩:=hull_split ((Sector.dir_mem_cone x).mpr mx)
 exact (Sector.dir_mem_cone _).mp (e ▸ Sector.add (Sector.cone_mono m h) (Sector.cone_mono j g))
lemma side_cone {f:Face ι}(m:k.carrier⊆ side f){p:Mom ι}(hp:p∈ k.cone) :
   f p≤0:=by
 obtain ⟨t,t0,x,h,rfl⟩:=hp
 rw [map_smul]
 exact mul_nonpos_of_nonneg_of_nonpos t0 (m h)
lemma hull_side {f:Face ι}(m:k.carrier⊆ side f) (j:l.carrier⊆ side f) :
   (hull k l).carrier⊆ side f:=by
 intro x hx
 obtain ⟨p,h,q,g,e⟩:=hull_split ((Sector.dir_mem_cone x).mpr hx)
 change f (dir x)≤0
 rw [← e,map_add]
 exact add_nonpos (side_cone m h) (side_cone j g)
lemma hull_interior {r:Mom ι}(m:r∈ interior (hull k l).cone) :
   ∃p∈ interior k.cone,∃q∈ interior l.cone,p+q=r:=by
 obtain ⟨x,hx⟩:=k.solid
 obtain ⟨y,hy⟩:=l.solid
 have t:Tendsto (fun t:ℝ=> r-t • (dir x+dir y)) (𝓝[>] 0) (𝓝 r):=by
   simpa using ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
     nhdsWithin_le_nhds).smul_const (dir x+dir y)).const_sub r
 obtain ⟨t,t0,g⟩:=((eventually_mem_nhdsWithin).and (t.eventually
   (mem_interior_iff_mem_nhds.mp m))).exists
 obtain ⟨p,h,q,j,e⟩:=hull_split g
 exact ⟨_,Sector.interior_add
     (Sector.smul_interior t0 ((Sector.dir_mem_interior_cone _).mpr hx)) h,
   _,Sector.interior_add
     (Sector.smul_interior t0 ((Sector.dir_mem_interior_cone _).mpr hy)) j,
   by rw [add_add_add_comm,← smul_add,e,add_sub_cancel]⟩
end ANG
end
end
section
section
namespace Casting
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq
open NSA.Pin35
namespace Drum
open Geo (N0)
def J:=N0^6
def M:=(2:(fixed ℕ))^J
def H:=(M:(fixed ℝ))^(J^4)
abbrev G:=EjN 55
abbrev l:=EjN 15
abbrev L:=Ej 16
abbrev B:=Ej 1
private lemma ng:Much (Q 0) 1 (Geo.n:Hy ℝ):=by
 intro h;apply Q_gap (by decide:0<510000000)
 rw [← Geo.n_trigger.2];exact K36.pow h _
private lemma nn:1≤(Geo.n:Hy ℝ):=
 VF.Region.strict6 ng Geo.n_trigger.1
private lemma np:0<(N0:Hy ℝ):=by rw [Geo.N0_trigger];exact pow_pos Geo.n_trigger.1 _
private lemma nq:Much (Q 0) 1 (N0:Hy ℝ):=by
 intro h;apply ng
 rw [Geo.N0_trigger] at h
 exact Grow.trans (K36.rise Geo.n_trigger.1.le (le_self_pow₀ nn (by decide:128≠0))) h
private lemma huge:1000000≤(N0:Hy ℝ):=
 (K36.cap (Grow.weaken (show Grow 2 (1000000:Hy ℝ) 1 from grow_std 1000000)) nq np).le
private lemma big:1≤(N0:Hy ℝ):=VF.Region.strict6 nq np
private lemma expPow (x:Hy ℝ) (n:ℕ) (p:0< x):
   hexp ((std (n:ℝ))*hlog x)=x^n:=by
 revert p;refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩ p
 rw [Real.exp_nat_mul,Real.exp_log p]
private lemma expMono {x y:Hy ℝ}(h:x≤ y):hexp x≤ hexp y:=by
 revert h;refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩ h;exact Real.exp_le_exp.mpr h
private lemma lcmp {x y:Hy ℝ}(p:0< x) (q:0< y) (h:hlog x≤ hlog y):x≤ y:=by
 revert p q h;refine (ask (ad (ad start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩ p q h;exact (Real.log_le_log_iff p q).mp h
private lemma lp (x:Hy ℝ) (n:Hy ℕ) (h:0< x):
   0< x^n∧hlog (x^n)=(n:Hy ℝ)*hlog x:=by
 revert h;refine (ask (ad (ad start x) n) _).use ?_;rintro ⟨⟨_,x⟩,n⟩ h;exact ⟨pow_pos h _,Real.log_pow ..⟩
lemma core :
   1≤ logHorizonCore∧logHorizonCore≤(N0:(fixed ℝ))^5:=by
 refine ⟨VF.Region.strict6 (toLogHorizonCore (i:=0) (by decide)) logHorizonCore_pos,?_⟩
 unfold logHorizonCore
 rw [← expPow _ _ np]
 apply expMono
 rw [Geo.hlog_N0_trigger,← Geo.hlog_n_trigger]
 have u:0< hlog (Geo.n:Hy ℝ):=by
   have h:=(logQ_large 510000000).1
   rw [← Geo.hlog_n_trigger] at h
   linarith only [h]
 change (57/100000:Hy ℝ)*(hlog (Geo.n:Hy ℝ)*1048576)≤5*(128*hlog (Geo.n:Hy ℝ))
 linarith only [u]
lemma jtr:(J:(fixed ℝ))=(N0:(fixed ℝ))^6:=hnatCast_pow _ _
lemma age:1≤ logHorizonCore∧(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 logHorizonCore ((J:(fixed ℝ)))):=by
 rw [jtr]
 refine ⟨core.1,Grow.trans_much (K36.rise logHorizonCore_pos.le core.2) ?_⟩
 have h:=VF.Region.times6 (VF.Region.small2 nq) (pow_pos np 5)
 rw [one_mul,mul_comm,← pow_succ] at h
 exact h
set_option maxHeartbeats 850000 in
private lemma cmpWidth (n x y:Hy ℝ) (hn:1000000≤ n) (hx:1≤ x) (u:x≤ n^5)
   (l:hexp x≤ y) (v:y≤ hexp x+1):
   hexp (17/16*hlog (hlog y))≤ n^6/2:=by
 revert hn hx u l v;refine (ask (ad (ad (ad start n) x) y) _).use ?_;rintro ⟨⟨⟨_,n⟩,x⟩,y⟩ hn hx u l v
 change Real.exp (17/16*Real.log (Real.log y))≤ n^6/2
 have hn1:(1000000:ℝ)≤ n:=by simpa using hn
 have a:0< n:=by linarith
 have b:0< y:=(Real.exp_pos _).trans_le l
 have m:1≤ Real.exp x:=Real.one_le_exp_iff.mpr (by linarith)
 have c:=Real.log_le_log (Real.exp_pos x) l
 rw [Real.log_exp] at c
 have t:=Real.log_le_log b (show y≤2*Real.exp x by linarith)
 rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at t
 have e:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
 have d:=Real.log_le_log (show 0< Real.log y by linarith)
   (show Real.log y≤2*n^5 by linarith)
 rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at d
 have k:=Real.log_le_log (show (0:ℝ)<2^4 by norm_num) (show (2:ℝ)^4≤ n by linarith)
 rw [Real.log_pow] at k
 rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,
   Real.log_div (by positivity) (by norm_num),Real.log_pow]
 norm_num at k d ⊢
 linarith only [d,k,Real.log_pos (show (1:ℝ)<2 by norm_num)]
lemma logM:0<(M:Hy ℝ)∧hlog M=(J:Hy ℝ)*hlog 2:=by
 have d:=lp 2 J zero_lt_two
 have e:((M:Hy ℝ))=(2:Hy ℝ)^J:=by
   unfold M
   generalize J=j
   refine (ask (ad start j) _).use ?_;rintro ⟨_,j⟩;norm_num
 rw [e];exact d
lemma width:Oracle.width≤(M:(fixed ℝ)):=by
 have h:=cmpWidth _ _ _ huge core.1 core.2 horizonH_bounds.1 horizonH_bounds.2
 have u:=mul_le_mul_of_nonneg_left hlog_two.1 (pow_pos np 6).le
 unfold Oracle.width
 apply lcmp (by
   generalize hexp (_*_)=x
   refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩;exact Real.exp_pos _) logM.1
 rw [logM.2,jtr]
 have f (x:Hy ℝ):hlog (hexp x)=x:=by
   refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩;exact Real.log_exp _
 rw [f]
 exact h.trans (by rwa [← mul_one_div])
lemma logH:0< H∧hlog H=(J:(fixed ℝ))^4*hlog M:=by
 have h:=lp M (J^4) logM.1
 rw [hnatCast_pow] at h
 exact h
lemma large:Q 2000000000≤(M:(fixed ℝ))∧(M:(fixed ℝ))≤ H:=by
 constructor
 · apply lcmp (Q_pos _) logM.1
   rw [logM.2,jtr]
   have h:=Grow.trans_much (VF.Region.mult6 (Grow.weaken B35.twice)
     (K36.same (hlog (Q 2000000000)))) (logQ_large 2000000000).2.2
   have t:=VF.Region.strict6 h (Q_pos 0)
   have j:=K36.cap (K36.same _) nq np
   have u:=(t.trans j.le).trans (le_self_pow₀ big (by decide:(6:ℕ)≠0))
   linarith only [u,mul_le_mul_of_nonneg_left hlog_two.1 (pow_pos np 6).le]
 · apply lcmp logM.1 logH.1
   rw [logH.2,logM.2,jtr]
   exact le_mul_of_one_le_left (mul_nonneg (pow_pos np _).le ((show (0:Hy ℝ)≤1/2 by norm_num).trans hlog_two.1))
     (one_le_pow₀ (one_le_pow₀ big))
lemma gap:H^10000≤ hexp ((N0:(fixed ℝ))^40):=by
 have t:10000*hlog H≤(N0:Hy ℝ)^40:=by
   rw [logH.2,logM.2,jtr,← mul_assoc _ _ (hlog 2),← pow_succ,← pow_mul]
   have d:10000≤(N0:Hy ℝ)^10:=le_trans (by linarith only [huge]) (le_self_pow₀ big (by decide))
   apply le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_pos np _).le hlog_two.2) (by norm_num))
   exact (mul_le_mul_of_nonneg_right d (pow_pos np _).le).trans_eq (pow_add (N0:Hy ℝ) 10 30).symm
 rw [← expPow _ _ logH.1]
 exact expMono t
def On (I:Hy Inv.Scale):Prop :=
 (Lift.map (fun (I:Inv.Scale)=> I.J) I)=J∧(Lift.map (fun (I:Inv.Scale)=> I.l) I)=l∧(Lift.map (fun (I:Inv.Scale)=> I.G) I)=G∧(Lift.map (fun (I:Inv.Scale)=> I.M) I)=M∧(Lift.map (fun (I:Inv.Scale)=> I.B) I)=B∧(Lift.map (fun (I:Inv.Scale)=> I.L) I)=L
lemma On.h {I}(h:On I):(Lift.map (fun (I:Inv.Scale)=> I.H) I)=H:=by
 unfold H
 rw [←h.1,←h.2.2.2.1]
 refine (ask (ad start I) _).use ?_;rintro ⟨_,I⟩;rfl
set_option maxHeartbeats 950000 in
lemma start:∃I,On I:=by
 have a:10^6≤ J:=by
   apply (hnatCast_le (α:=ℝ)).mp
   rw [hnatCast_pow,hnatCast_ofNat,jtr]
   exact pow_le_pow_left₀ (by norm_num) (by linarith only [huge]) _
 have b:J≤ l:=by
   apply (hnatCast_le (α:=ℝ)).mp
   rw [jtr,Geo.N0_trigger,← pow_mul,EjN_cast]
   apply le_trans _ (Ej_trigger 15).1
   rw [Ej_zero,← Geo.n_trigger.2];exact pow_le_pow_right₀ nn (by decide)
 have c:(l:Hy ℝ)^32≤ L:=(K36.cap (K36.pow (K36.same _) 32) (Ej_gap (by decide:15<16)) (zero_lt_two.trans_le (Ej_two_le _))).le
 have d:L^32≤ G:=(K36.cap (K36.pow (K36.same _) 32) (Ej_gap (by decide:16<55)) (zero_lt_two.trans_le (Ej_two_le _))).le
 have e:(G:Hy ℝ)^64≤ M:=((K36.cap (K36.pow (K36.same _) 64) (Ej_trigger 55).2.2 (Q_pos _)).le.trans
   (Q_strictMono.monotone (by decide:510000001≤2000000000))).trans large.1
 have f:M≤2^J:=le_refl _
 have g:B≤ l:=(K36.cap (K36.same _) (Ej_gap (by decide:1<15)) (zero_lt_two.trans_le (Ej_two_le _))).le
 have h:1≤ B:=one_le_two.trans (Ej_two_le _)
 unfold On
 revert a b c d e f g h;refine (ask (ad (ad (ad (ad (ad NSA.Pin35.start J) l) G) B) L) _).use ?_;rintro ⟨⟨⟨⟨⟨_,J⟩,l⟩,G⟩,B⟩,L⟩ a b c d e f g h
 exact ⟨⟨_,_,_,_,_,_,a,b,c,d,e,f,g,h⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Drum
end Casting
end
end
section
section
open scoped Classical
namespace Apex
namespace Hop
open Wind
variable {ι:Type}[Fintype ι]
structure Cert (A:Problem ι) where
 q:ℝ
 δ:ℝ
 I:Type
 [finite:Finite I]
 x:I→ A.X
 y:I→ A.Y
 z:I→ A.Z
 K:I→ Sector ι
instance cabLaunchInst0237x1:(fun {t:Sort _}(_:t)=> t) (@Cert.finite):=@Cert.finite
variable {A:Problem ι}
def Cert.claim (C:Cert A):ℝ :=
 (1-10^4*C.q)*Real.log 2*∑ᶠ i,(C.K i).mass
structure Cert.Valid (C:Cert A) (M:ℝ):Prop where
 δ_pos:0< C.δ
 δ_le:C.δ≤ C.q
 q_le:C.q≤1/10^6
 range:A.Range ((1-C.q)*C.δ) ((1+C.q)*C.δ)
 match_edge (i):A.edge (C.x i) (C.y i) (C.z i)
 diagonal (i j y):A.edge (C.x i) y (C.z j)→ i=j∧C.y i=y
 subset (i):C.K i≤ A.sx (C.x i)
 mix (i):∀u∈ C.K i,∀v∈ A.sy (C.y i),
   (1-C.δ) • u+C.δ•v∈ interior (A.sz (C.z i):Set (Slope ι))
 load (y):M*(∑ᶠ i:{i // C.y i=y},(C.K i.1).mass)≤ C.q*(A.sy y).mass/C.δ
def Activates (A:Problem ι) (M claim:ℝ):Prop :=
 ∃C:Cert A,C.Valid M∧claim≤ C.claim
end Hop
end Apex
end
end
section
section
open scoped Classical
namespace Apex
def knot (w:ℝ){n:ℕ}(i:Fin n):ℝ :=
 (i.val+1/2:ℝ)*(w/n)-w/2
variable {w:ℝ}(hw:0< w){n:ℕ}
include hw
lemma abs_knot_add (i:Fin n) :
   |knot w i|+w/n/2≤ w/2:=by
 have hn:0<(n:ℝ):=by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
 have b:(i.val:ℝ)+1≤ n:=by exact_mod_cast i.isLt
 have hw':=div_pos hw hn
 unfold knot
 rw [← le_sub_iff_add_le,abs_le]
 constructor <;> linarith only [mul_le_mul_of_nonneg_right b hw'.le,
   mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hw'.le,mul_div_cancel₀ w hn.ne']
omit hw
lemma knot_separate {i j:Fin n}(h:i≠j) :
   w/n≤|knot w i-knot w j|:=by
 have:i.val≠j.val:=fun e=> h (Fin.ext e)
 unfold knot
 by_cases hpos:0< w/(n:ℝ)
 · rcases lt_or_gt_of_ne this with hij | hji
   · have h:(i.val:ℝ)+1≤ j.val:=by exact_mod_cast hij
     apply le_trans _ (neg_le_abs _)
     linarith only [mul_le_mul_of_nonneg_right h hpos.le]
   · have h:(j.val:ℝ)+1≤ i.val:=by exact_mod_cast hji
     apply le_trans _ (le_abs_self _)
     linarith only [mul_le_mul_of_nonneg_right h hpos.le]
 · exact (le_of_not_gt hpos).trans (abs_nonneg _)
lemma knot_unique {i j:Fin n}{x:ℝ}(hi:|x-knot w i| < w/n/2)
   (hj:|x-knot w j|≤ w/n/2):i=j:=by
 by_contra h
 have hab:=abs_sub_le (knot w i) x (knot w j)
 rw [abs_sub_comm (knot w i) x] at hab
 linarith only [hab,hi,hj,knot_separate (w:=w) h]
include hw in
lemma knot_cover (hn:0< n){x:ℝ}(hx:|x|≤ w/2) :
   ∃i:Fin n,|x-knot w i|≤ w/n/2:=by
 let i:=min ⌊(x+w/2)/(w/n)⌋₊ (n-1)
 have:i< n:=lt_of_le_of_lt (min_le_right ..) (by omega)
 refine ⟨⟨i,this⟩,?_⟩
 unfold knot
 change |x-((i+1/2:ℝ)*_-w/2)|≤_
 let r:=w/(n:ℝ)
 have pn:(0:ℝ)< n:=by exact_mod_cast hn
 have pr:0< r:=div_pos hw pn
 have en:(n:ℝ)*r=w:=mul_div_cancel₀ w pn.ne'
 have h0:0≤ x+w/2:=by linarith only [(abs_le.mp hx).1]
 have lo:(i:ℝ)*r≤ x+w/2 :=
   (le_div_iff₀ pr).mp ((Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (div_nonneg h0 pr.le)))
 have hi:x+w/2≤(i+1:ℝ)*r:=by
   by_cases c:⌊(x+w/2)/r⌋₊≤ n-1
   · have ei:i=⌊(x+w/2)/r⌋₊:=min_eq_left c
     rw [ei]
     exact ((div_lt_iff₀ pr).mp (Nat.lt_floor_add_one _)).le
   · have ei:i=n-1:=min_eq_right (le_of_not_ge c)
     have h:(i:ℝ)+1=n:=by exact_mod_cast (show i+1=n by omega)
     rw [h,en]
     linarith only [(abs_le.mp hx).2]
 change |x-((i+1/2:ℝ)*r-w/2)|≤ r/2
 rw [abs_le]
 constructor <;> linarith only [lo,hi]
def tangent (a x:ℝ):=2*a*x-a^2
lemma tangent_lt {x a b:ℝ}(h:2*|x-a| < |a-b|) :
   tangent b x< tangent a x:=by
 have:|x-a| < |x-b|:=by
   have d:=abs_sub_le a x b
   rw [abs_sub_comm a x] at d
   linarith only [d,h]
 unfold tangent
 nlinarith only [sq_lt_sq.mpr this]
lemma tangent_knot {i:Fin n}{x:ℝ}(h:|x-knot w i| < w/n/2)
   (j:Fin n):tangent (knot w j) x≤ tangent (knot w i) x∧
     (tangent (knot w j) x=tangent (knot w i) x→ i=j):=by
 by_cases e:i=j
 · simp [e]
 · have ne:=tangent_lt (lt_of_lt_of_le (by linarith:2*|x-knot w i| < w/n)
     (knot_separate e))
   exact ⟨ne.le,fun h=>(ne.ne h).elim⟩
end Apex
end
end
section
section
open scoped Classical
namespace Apex
structure Fuel (A:Type) [CommRing A] where
 ok:ℝ→ A→ Prop
 zero a:ok a 0
 one:ok 0 1
 neg {a x}:ok a x→ ok a (-x)
 add {a x y}:ok a x→ ok a y→ ok a (x+y)
 mul {a b x y}:ok a x→ ok b y→ ok (a+b) (x*y)
namespace Fuel
variable {A ι:Type}[CommRing A] (f:Fuel A)
lemma sum {a}(s:Finset ι){x:ι→ A}(h:∀i∈ s,f.ok a (x i)) :
   f.ok a (∑ i∈ s,x i) :=
 Finset.sum_induction _ _ (fun _ _=> f.add) (f.zero _) h
lemma prod (s:Finset ι){a:ι→ℝ}{x:ι→ A}(h:∀i∈ s,f.ok (a i) (x i)) :
   f.ok (∑ i∈ s,a i) (∏ i∈ s,x i):=by
 induction s using Finset.cons_induction with
 | empty=> rw [Finset.sum_empty,Finset.prod_empty];exact f.one
 | cons i s _ ih=>
   rw [Finset.sum_cons,Finset.prod_cons]
   exact f.mul (h i (by simp)) (ih (fun _ hj=> h _ (by simp [hj])))
lemma pow {a}{x:A}(h:f.ok a x) (n:ℕ):f.ok (a*n) (x^n):=by
 induction n with
 | zero=> simpa using f.one
 | succ n ih=> rw [pow_succ,Nat.cast_succ,mul_add,mul_one];exact f.mul ih h
lemma det [Fintype ι] [DecidableEq ι] (B:Matrix ι ι A){a:ι→ℝ}
   (h:∀j i,f.ok (a i) (B j i)):f.ok (∑ i,a i) B.det:=by
 rw [Matrix.det_apply]
 refine f.sum _ fun p _=>?_
 have term:=f.prod Finset.univ (fun i _=> h (p i) i)
 rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
 · simpa [e]
 · simpa [e] using f.neg term
end Fuel
variable {σ:Type}[Fintype σ]
variable {K:Type}[CommRing K]
def linear (s:σ→ℝ):(σ→₀ ℕ)→+ ℝ where
 toFun a:=∑ i,s i*a i
 map_zero':=by simp
 map_add':=by intros;simp [mul_add,Finset.sum_add_distrib]
lemma linear_one (s:σ→ℝ) (i:σ):linear s (Finsupp.single i 1)=s i:=by
 simp [linear,Finsupp.single_apply]
open MvPolynomial
lemma Fuel.mon (f:Fuel (MvPolynomial σ K)){s}
   (h:∀i,f.ok (s i) (X i)) (a:σ→₀ ℕ) :
   f.ok (linear s a) (monomial a 1):=by
 rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
 exact f.prod Finset.univ (fun i _=> f.pow (h i) _)
namespace Flag
open Burke Route
variable {F:Fleet}(k:F.I) (r:Route (F.c k).l (F.c k).m (F.c k).n)
lemma path_at_y (i:(F.c k).Col) (j:(F.c k).Row) :
   path k r (F.y k j i)=if r.y i j then 1 else 0:=by
 rw [path,tracks,Finsupp.finsetSum_apply]
 have miss (a:r.Node):xw k r a a (F.y k j i)=0:=by
   rw [xw]
   split <;> simp [Fleet.x,Fleet.y,Chunk.x,Chunk.y]
 simp only [Finsupp.add_apply,miss,zero_add]
 simp only [Equiv.Perm.one_apply,yw,
   Finsupp.single_apply,Fleet.y,Chunk.y,Sigma.mk.injEq,heq_eq_eq,true_and,
   Sum.inr.injEq,Prod.mk.injEq]
 by_cases h:r.y i j
 · let a:r.Node:=⟨i,j,h⟩
   rw [ite_eq_left h,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
   · rw [ite_eq_left (And.intro ((r.row_eq a j).mp h) (show a.val=i from rfl))]
   · exact fun b _ ne=> ite_eq_right fun e=> ne (Subtype.ext e.2)
 · rw [ite_eq_right h]
   exact Finset.sum_eq_zero fun b _=> ite_eq_right (by
     rintro ⟨rfl,rfl⟩;exact h (r.row_mem b))
lemma path_at_x (i:(F.c k).Col) (j:(F.c k).Lane) :
   path k r (F.x k i j)=if r.x i j then 1 else 0:=by
 rw [path,tracks,Finsupp.finsetSum_apply]
 have miss (a:r.Node):yw k r a a (F.x k i j)=0:=by
   simp [yw,Fleet.x,Fleet.y,Chunk.x,Chunk.y]
 simp only [Finsupp.add_apply,Equiv.Perm.one_apply,miss,add_zero]
 by_cases h:r.x i j
 · let a:r.Node:=⟨i,r.link h⟩
   have mark:r.Mark a:=⟨j,h⟩
   rw [ite_eq_left h,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
   · rw [xw,dite_eq_left mark,(lane_eq mark j).mp h,Finsupp.single_eq_same]
   · intro b _ ne
     have:b.val≠i:=fun e=> ne (Subtype.ext e)
     rw [xw];split <;> simp [Fleet.x,Chunk.x,this]
 · rw [ite_eq_right h]
   refine Finset.sum_eq_zero fun b _=>?_
   rw [xw];split
   · rename_i hb
     rw [Finsupp.single_apply,ite_eq_right]
     simp only [Fleet.x,Chunk.x,Sigma.mk.injEq,heq_eq_eq,true_and,
       Sum.inl.injEq,Prod.mk.injEq]
     rintro ⟨rfl,rfl⟩;exact h (lane_mem hb)
   · rfl
lemma path_out (k':F.I) (ne:k≠k') (s:(F.c k').Slot) :
   path k r ⟨k',s⟩=0:=by
 rw [path,tracks,Finsupp.finsetSum_apply]
 refine Finset.sum_eq_zero fun i _=>?_
 rw [Finsupp.add_apply,xw,yw]
 split <;> simp [Fleet.x,Fleet.y,ne]
lemma marks :
   r.marks=∑ i,if r.Mark i then 1 else 0:=by
 unfold Route.marks
 have sub :
     (∑ i:r.Node,∑ j,if r.x i j then 1 else 0) =
       ∑ i,∑ j,if r.x i j then 1 else 0:=by
   refine (Finset.sum_subtype (Finset.univ.filter fun i=>∃j,r.y i j)
     (fun _=> by simp)
     (fun i=>∑ j,if r.x i j then 1 else 0)).symm.trans ?_
   exact Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hn=>
     Finset.sum_eq_zero fun _ _=> ite_eq_right fun hx=>
       hn (Finset.mem_filter.mpr ⟨hi,r.link hx⟩))
 rw [←sub]
 refine Finset.sum_congr rfl fun i _=>?_
 split
 · rename_i h
   simp [lane_eq h]
 · rename_i h
   exact Finset.sum_eq_zero fun j _=> ite_eq_right fun e=> h ⟨j,e⟩
lemma coupon (f:Fuel (MvPolynomial F.Slot K)) (s:ℝ) (e:F.I→ℝ)
   (var:∀i,f.ok s (X i))
   (out:∀j,f.ok (2*s+e j.1) (F.quad K j)) :
   f.ok (linear (fun _=> s) (path k r)+e k*r.marks) (mat k r K).det:=by
 rw [path,tracks,map_sum,marks,Nat.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
 apply f.det
 intro j i
 simp only [mat,Matrix.of_apply,map_add,yw,linear_one,xw]
 by_cases h:r.Mark i
 · rw [dite_eq_left h,ite_eq_left h,dite_eq_left h,linear_one,Nat.cast_one,mul_one,←two_mul]
   exact out ⟨k,_⟩
 · simpa [h] using var (F.y k (r.row j) i)
end Flag
end Apex
end
end
section
section
open scoped Classical
namespace Apex
namespace Burke
variable {I X:Type}{m:ℕ}
def run (f:Fin m→ X→ X) (x:X) (k:Fin (m+1)):X :=
 Fin.induction x f k
@[simp] lemma run_zero (f:Fin m→ X→ X) (x):run f x 0=x:=rfl
lemma run_succ (f:Fin m→ X→ X) (x) (k:Fin m) :
   run f x k.succ=f k (run f x k.castSucc):=by simp [run]
lemma stable_run [Fintype I] {A:I→ℝ}{f:Fin m→ State I→ State I}
   (h:∀k,Stable A (f k)) (i:Fin (m+1)) :
   Stable A (fun z=> run f z i):=by
 induction i using Fin.induction with
 | zero=> exact Stable.id _
 | succ k ih=>
   simp_rw [run_succ]
   exact (h k).comp ih
variable {f:Fin m→ State I→ State I}{i:I}
lemma run_same (z){a b:Fin (m+1)}(le:a≤ b)
   (keep:∀k,a≤ k.castSucc→ k.succ≤ b→∀z,f k z i=z i) :
   run f z b i=run f z a i:=by
 induction b using Fin.induction with
 | zero=> rw [le.antisymm (Fin.zero_le _)]
 | succ k ih=>
   rcases le.eq_or_lt with rfl | h
   · rfl
   have le':a≤ k.castSucc:=Nat.lt_succ_iff.mp h
   rw [run_succ,keep k le' le_rfl]
   exact ih le' fun j a b=> keep j a (b.trans (Nat.le_succ _))
lemma run_before (z) (k:Fin m)
   (keep:∀j,k≠j→∀z,f j z i=z i) :
   run f z k.castSucc i=z i :=
 run_same z (Fin.zero_le _) (fun j _ h=> keep j (show j< k from h).ne')
lemma run_after (z) (k:Fin m)
   (keep:∀j,k≠j→∀z,f j z i=z i) :
   run f z (Fin.last m) i=run f z k.succ i :=
 run_same z (Fin.le_last _) (fun j h _=> keep j (show k< j from h).ne)
lemma run_fixed (z) (keep:∀j z,f j z i=z i) (k:Fin (m+1)) :
   run f z k i=z i :=
 run_same z (Fin.zero_le _) (fun j _ _=> keep j)
lemma tel (F:Fin (m+1)→ℤ) (d:Fin m→ℤ)
   (h:∀k:Fin m,F k.succ=F k.castSucc+d k) :
   F (Fin.last m)=F 0+∑ k,d k:=by
 have e:=(Fin.sum_univ_castSucc F).symm.trans (Fin.sum_univ_succ F)
 simp_rw [h,Finset.sum_add_distrib] at e
 omega
end Burke
end Apex
end
end
section
section
open scoped Classical
namespace Apex
open Wind Set
variable {ι:Type}[Fintype ι] {A:Problem ι}
structure Tint where
 q:ℝ
 h:ℝ
 δ:ℝ
 w:ℝ
structure Tint.Good (T:Tint):Prop where
 h_pos:0< T.h
 h_le:T.h≤ T.q
 δ_pos:0< T.δ
 δ_le:T.δ≤ T.q
 q_le:T.q≤1/10^6
 w_nonneg:0≤ T.w
 rig:T.w=0→ T.δ≤ T.q*T.h
structure Spot (ι γ:Type) where
 D:Set (Mom ι)
 tag:γ
 s:Mom ι→ℝ
 t:Mom ι→ℝ
open OAI.NumberTheory.RankCircuits.Momentum OAI.NumberTheory.RankCircuits.Spectrum
structure Spot.Good {γ:Type}(X:Spot ι γ):Prop where
 compact:IsCompact X.D
 cell:IsCell (mom ι ⁻¹' interior X.D)
 cs:Continuous X.s
 ct:Continuous X.t
def Spot.Offers {γ:Type}(X:Spot ι γ) (r:ℝ):Prop :=
 ENNReal.ofReal r<Λ (Space ι) (mom ι ⁻¹' interior X.D)
structure Facet (G:Grouping A) where
 c:Chunk
 r:c.Slot→ℝ
 χ:Face ι
 x:c.Col→ c.Lane→ Spot ι G.X
 y:c.Row→ c.Col→ Spot ι G.Y
 z:c.Row→ c.Lane→ Spot ι G.Z
namespace Facet
variable (G:Grouping A)
structure GoodX (T:Tint) (χ:Face ι) (r:ℝ) (X:Spot ι G.X):Prop extends X.Good where
 money:X.Offers r
 cover:∀p∈ X.D,G.CoverX X.tag p
 shell:∀p∈ X.D,|p none-1|≤2*T.q
 aim:0< T.w→∀p∈ X.D,|χ p-T.w|≤ T.w*T.h/2
 rig:T.w=0→∀p∈ X.D,|p none-1|≤ T.h/2
structure GoodY (T:Tint) (χ:Face ι) (r:ℝ) (Y:Spot ι G.Y):Prop extends Y.Good where
 money:Y.Offers r
 cover:∀p∈ Y.D,G.CoverY Y.tag p
 shell:∀p∈ Y.D,|p none-T.δ|≤ T.q*T.δ
 aim:∀p∈ Y.D,|χ p-1|≤ T.h/2
structure GoodZ (T:Tint) (Z:Spot ι G.Z):Prop extends Z.Good where
 cover:Z.D⊆ interior {p | G.CoverZ Z.tag p}
 shell:∀p∈ Z.D,|p none-1|≤2*T.q
 rig:T.w=0→∀p∈ Z.D,|p none-(1+T.δ)|≤ T.h/2
variable {G}(F:Facet G)
structure Good (T:Tint):Prop where
 wet:F.c.Wet F.r T.q
 gx:∀i j,GoodX G T F.χ (F.r (F.c.x i j)) (F.x i j)
 gy:∀r i,GoodY G T F.χ (F.r (F.c.y r i)) (F.y r i)
 gz:∀r j,GoodZ G T (F.z r j)
 edge:∀r i j,G.E (F.x i j).tag (F.y r i).tag (F.z r j).tag
 exact_match:∀r i j,∀p∈(F.x i j).D,∀q∈(F.y r i).D,
   p+q∈(F.z r j).D∧
   (F.x i j).s p+(F.y r i).s q=(F.z r j).s (p+q)∧
   (F.x i j).t p+(F.y r i).t q=(F.z r j).t (p+q)
def fuel:ℝ:=∑ i,∑ j,F.r (F.c.x i j)
end Facet
structure Prism (A:Problem ι) where
 G:Grouping A
 T:Tint
 K:Type
 [finite:Finite K]
 F:K→ Facet G
instance cabLaunchInst1025x1:(fun {t:Sort _}(_:t)=> t) (@Prism.finite):=@Prism.finite
structure Prism.Valid (P:Prism A) (claim:ℝ):Prop where
 tint:P.T.Good
 range:A.Range ((1-P.T.q)*P.T.δ) ((1+P.T.q)*P.T.δ)
 grouping:P.G.Valid
 facet:∀k,(P.F k).Good P.T
 chi:∀a b c i j r i' r' j',
   P.G.E ((P.F a).x i j).tag ((P.F b).y r i').tag ((P.F c).z r' j').tag→
   (P.F a).χ=(P.F c).χ∧(P.F b).χ=(P.F c).χ
 select:∀a b c i j r i' r' j',
   let X:=(P.F a).x i j
   let Y:=(P.F b).y r i'
   let Z:=(P.F c).z r' j'
   P.G.E X.tag Y.tag Z.tag→
   ∀p∈ X.D,∀q∈ Y.D,p+q∈ Z.D→
     X.s p+Y.s q≤ Z.s (p+q)→
     X.s p+Y.s q=Z.s (p+q)∧
      (X.t p+Y.t q≤ Z.t (p+q)→
        a=c∧b=c∧HEq i i'∧HEq r r'∧HEq j j')
 payoff:claim*P.T.h≤
   (1-1000*P.T.q)*Real.log 2*∑ᶠ k,(P.F k).fuel
def Light (A:Problem ι) (claim:ℝ):=∃P:Prism A,P.Valid claim
end Apex
end
end
section
section
open scoped Classical
namespace Apex
open Wind Set OAI.NumberTheory.RankCircuits.Spectrum
variable {ι:Type}[Fintype ι] {S U V:Set (Mom ι)}
def Cell (U:Set (Mom ι)):=IsCell (mom ι ⁻¹' U)
lemma Cell.univ:Cell (ι:=ι) univ:=IsCell.univ
lemma Cell.cut (h:Cell S) (f:Face ι) (a:ℝ) (ha:0∈ S→ a≠0) :
   Cell (S∩{p | f p< a}):=by
 unfold Cell
 have:mom ι ⁻¹' {p | f p< a}=half (dual ι f) a:=by ext;rw [mem_preimage,mem_ofPred_eq,mem_half,dual_inner]
 rw [preimage_inter,this]
 exact IsCell.inter_half h _ _ (by simpa)
lemma Cell.away {a:ℝ}(ha:0< a):Cell (ι:=ι) {p | a< p none}:=by
 simpa using Cell.univ.cut (ι:=ι) (-coord none) (-a)
   (fun _=> neg_ne_zero.mpr ha.ne')
lemma Cell.iInter (h:Cell S){J:Type}[Finite J] {W:J→ Set (Mom ι)}
   (cut:∀j,Cell (S∩W j)) :
   Cell (S∩⋂ j,W j):=by
 let:=Fintype.ofFinite J
 suffices ∀s:Finset J,Cell (S∩⋂ j∈ s,W j) by simpa using this Finset.univ
 intro s
 induction s using Finset.induction_on with
 | empty=> simpa
 | @insert j s _ ih=>
   rw [Finset.set_biInter_insert,inter_inter_distrib_left]
   exact IsCell.inter (cut j) ih
lemma Cell.ribbon (h:Cell S) (f:Face ι) (c r:ℝ) (ha:0 ∉ S) :
   Cell (S∩{p | |f p-c| < r}):=by
 rw [show {p:Mom ι | |f p-c| < r} =
   {p | (-f) p< r-c}∩{p | f p< c+r} by
     ext;simp [abs_lt];constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith]
 rw [← inter_assoc]
 exact (h.cut _ _ (by simp [ha])).cut _ _ (by simp [ha])
lemma Cell.inside (h:Cell S) (K:Sector ι) (v:Mom ι)
   (ha:0∈ S→-v∈ interior K.cone) :
   Cell (S∩{p | p-v∈ interior K.cone}):=by
 rw [show {p | p-v∈ interior K.cone} =
   ⋂ f:K.faces,{p | f.val p< f.val v} by
     ext;simp [Sector.interior_cone_faces]]
 refine h.iInter fun f=> h.cut _ _ fun h0=>?_
 have:=Sector.interior_cone_faces.mp (ha h0) f.1 f.2
 rw [map_neg,neg_lt_zero] at this
 exact this.ne'
end Apex
end
end
section
section
open scoped Classical
namespace Wind
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
variable {ι:Type}[Fintype ι]
def fog (n:ℕ) (r:ℝ):=(rootTau⁻¹)^n*Real.exp (-(r^2/2))
lemma continuous_fog (n):Continuous (fog n):=by unfold fog;fun_prop
lemma fog_pos (n r):0< fog n r:=by have:=rootTau_pos;unfold fog;positivity
lemma gaussian_mom :
   Measure.map (mom ι) (stdGaussian (Space ι)) =
     volume.withDensity (fun p=> ENNReal.ofReal (fog (dim ι) (radius p))):=by
 have fac (p:Mom ι):fog (dim ι) (radius p)=∏ k,gaussianPDFReal 0 1 (p k):=by
   simp [fog,dim,rootTau,gaussianPDFReal,Finset.prod_mul_distrib,
     ← Real.exp_sum,radius_sq,← Finset.sum_div]
   left;ring
 have step:Measure.map (mom ι) (stdGaussian (Space ι)) =
     Measure.pi (fun _=> gaussianReal 0 1):=by
   let i:Space ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Option ι) :=
     ⟨(mom ι).toLinearEquiv.trans (WithLp.linearEquiv ..).symm,radius_mom⟩
   have:(mom ι:Space ι→ Mom ι)=WithLp.ofLp ∘ i:=rfl
   rw [this,← Measure.map_map (by fun_prop) (by fun_prop),stdGaussian_map,
       ← map_pi_eq_stdGaussian,Measure.map_map (by fun_prop) (by fun_prop)]
   exact Measure.map_id
 rw [step]
 apply Measure.pi_eq
 intro s hs
 have integrable k:Integrable (gaussianPDFReal 0 1) (volume.restrict (s k)) :=
   (integrable_gaussianPDFReal ..).restrict
 rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
 simp_rw [fac]
 rw [volume_pi,Measure.restrict_pi_pi,
   ← ofReal_integral_eq_lintegral_ofReal (.fintype_prod integrable)
     (.of_forall fun _=> Finset.prod_nonneg fun _ _=> gaussianPDFReal_nonneg ..),
   integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg
     (fun _ _=> integral_nonneg (fun _=> gaussianPDFReal_nonneg ..))]
 apply Finset.prod_congr rfl
 intro i _
 rw [gaussianReal_apply _ one_ne_zero]
 exact ofReal_integral_eq_lintegral_ofReal (integrable i)
   (.of_forall fun _=> gaussianPDFReal_nonneg ..)
end Wind
end
end
section
section
namespace Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale}{kx:HX.Sig G}{C:HX G kx}{V:C.Obj}
open OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
private abbrev houseEnvPack (e:fixed Env) :=
 push _ (fun _=> Env) _ empty e
private abbrev houseStock (e:fixed Env) :=
 readType _ (fun p=> Stock p.2.d) (houseEnvPack e)
private abbrev housePair (e:fixed Env) (S:houseStock e) :=
 push _ (fun p=> Stock p.2.d) _ (houseEnvPack e) S
private abbrev houseFiber (e:fixed Env) (S:houseStock e) (F:∀{d:ℕ},Stock d→ Type) :=
 readType _ (fun p=> F p.2) (housePair e S)
variable {e:(fixed Env)}{S:(houseStock e)}{U:C.Obj}
abbrev Key (e:(fixed Env)) (S:(houseStock e)):=((houseFiber e S (@Stock.Scalar))) ⊕ ((houseFiber e S (@Stock.Table)))
def atKey (a:Action e S V):Key e S→(HX.Hom V V):=Sum.elim a.scalar a.gate
def Stable (a:Action e S V) (X:V.Sub):=∀k,(a.atKey k).image X≤ X
variable (a:Action e S V) (i:HX.Hom U V) (hi:i.Injective) (ha:a.Stable i.range)
set_option maxHeartbeats 1500000 in
def pullback (hi:i.Injective) (ha:a.Stable i.range):Action e S U:={
 scalar t:=i.monoLift ((a.scalar t).comp i) hi (by
   unfold Hom.range
   rw [Hom.image_comp];exact ha (.inl t))
 gate t:=i.monoLift ((a.gate t).comp i) hi (by
   unfold Hom.range
   rw [Hom.image_comp];exact ha (.inr t))
 legal_scalar:=by
   refine lF fun J _ h=>?_
   have u:=lT U J
   have v:=lT V J
   have p:=lT i J
   have k:=((((Hom.legal_comp.map u).app v).app v).app (a.legal_scalar.map h)).app p
   exact ((((((Hom.legal_monoLift.map u).app v).app u).app p).app k).app (plot_proof _)).app (plot_proof _)
 legal_gate:=by
   refine lF fun J _ h=>?_
   have u:=lT U J
   have v:=lT V J
   have p:=lT i J
   have k:=((((Hom.legal_comp.map u).app v).app v).app (a.legal_gate.map h)).app p
   exact ((((((Hom.legal_monoLift.map u).app v).app u).app p).app k).app (plot_proof _)).app (plot_proof _)
 identity:=by apply Hom.ext;intro x;apply hi;simp [a.identity]
 mul h0 h1:=by
   apply Hom.ext;intro x
   apply hi
   simpa using Hom.congr (a.mul h0 h1) (i x)
  , add_scalar h0 h1 h2:=by
   apply Hom.ext;intro x
   apply hi
   simpa using Hom.congr (a.add_scalar h0 h1 h2) (i x)
  , add_gate h0 h1 h2:=by
   apply Hom.ext;intro x
   apply hi
   simpa using Hom.congr (a.add_gate h0 h1 h2) (i x)
 post h0 h1:=by
   apply Hom.ext;intro x
   apply hi
   simpa using Hom.congr (a.post h0 h1) (i x)
 pre h0 h1:=by
   apply Hom.ext;intro x
   apply hi
   simpa using Hom.congr (a.pre h0 h1) (i x)
 missing h0 h1:=by
   apply Hom.ext;intro x
   apply hi
   simpa using Hom.congr (a.missing h0 h1) (i x)
 square h0 h1 h2 h3 h4:=by
   apply Hom.ext;intro x
   apply hi
   simpa using Hom.congr (a.square h0 h1 h2 h3 h4) (i x) }
lemma apply_pullback {s:Obs G}(k) (x:U.El s) :
   i ((a.pullback i hi ha).atKey k x)=a.atKey k (i x):=by
 cases k <;> simp [pullback,atKey]
lemma ker_pullback_le (k) :
   ((a.pullback i hi ha).atKey k).ker.dim≤(a.atKey k).ker.dim:=by
 rw [← hi.dim_image]
 apply Sub.dim_mono
 rw [Hom.image_le_iff]
 intro x hx
 rw [Hom.mem_ker,← a.apply_pullback i hi ha,Hom.mem_ker.mp hx,Hom.apply_zero]
end Housing.Action
end
end
section
section
namespace Gate
open Housing
namespace Dial
variable (d:Dial)
def v:=d.eps^2
private lemma ll6:1000000≤ d.I.L:=by
 have m:(1000000:ℕ)≤ d.I.l:=d.I.large.trans d.I.J_le
 have t:(1000000:ℝ)≤ d.I.l:=by exact_mod_cast m
 exact t.trans ((le_self_pow₀ ((by norm_num:(1:ℝ)≤1000000).trans t) (by decide:32≠0)).trans d.I.l_le)
lemma M_H:(d.I.M:ℝ)^100000≤ d.I.H:=by
 apply pow_le_pow_right₀
 · have h:1≤ d.I.L:=(by norm_num:(1:ℝ)≤1000000).trans d.ll6
   exact (one_le_pow₀ ((one_le_pow₀ h).trans d.I.L_le)).trans d.I.G_le
 · exact (by decide:100000≤1000000).trans (d.I.large.trans (Nat.le_self_pow (by decide) _))
lemma geo :
   1000000≤(d.d:ℝ)∧
   0< d.s∧
   (d.d:ℝ)^100000≤ d.s⁻¹∧
   d.s⁻¹^1000≤ d.zmin∧
   d.zmin≤ d.M∧
   d.M^10000≤ d.eps⁻¹∧
   0< d.eps :=
 ⟨d.d_large,d.s_pos,by
   have p:1≤(d.d:ℝ):=(by norm_num:(1:ℝ)≤1000000).trans d.d_large
   have h:1≤ d.I.H:=(by norm_num:(1:ℝ)≤1000000).trans d.H_large
   refine le_trans (pow_le_pow_right₀ p (by decide:100000≤10000*10000)) ?_
   rw [pow_mul]
   exact (pow_le_pow_left₀ (by positivity) d.d_N _).trans (d.N_n.trans
     (d.n_H.trans ((le_self_pow₀ h (by decide:10000≠0)).trans d.H_s))),
   d.s_z,d.z_M,d.M_eps',d.eps_pos⟩
lemma pay :
   1000000≤ d.I.L∧
   d.I.L^32≤ d.I.G∧(d.I.G:ℝ)^64≤ d.I.M∧
   (d.I.G:ℝ)^10000≤ d.N∧
   (d.N:ℝ)^10000≤ d.n∧
   (d.n:ℝ)≤ d.I.H∧
   (d.I.M:ℝ)^100000≤ d.I.H∧
   d.I.H^10000≤ d.s⁻¹∧d.s>0 :=
 ⟨by exact d.ll6,d.I.L_le,d.I.G_le,d.G_N,d.N_n,
   d.n_H,d.M_H,d.H_s,d.s_pos⟩
set_option maxRecDepth 4096 in
example:d.v≤ d.s*d.half:=by
 have p:=d.s_small.trans (by norm_num:(1:ℝ)/1000000≤1)
 rw [v,sq]
 exact mul_le_mul (d.eps_s.trans (pow_le_of_le_one d.s_pos.le p (by decide)))
   ((le_div_iff₀ (pow_pos d.s_pos 100)).mpr (mul_le_of_le_one_right d.eps_pos.le (pow_le_one₀ d.s_pos.le p)))
   d.eps_pos.le d.s_pos.le
end Dial
end Gate
end
end
section
section
namespace Housing
open OAI.NumberTheory.EllipticRank Wind Apex
variable (e:Env) (S:Stock e.d)
def activation (G:S.Table){D:Type}[Finite D] (h:D→ℝ) :
   Problem (Axis e.d) where
 X:=S.slot × D
 Y:=S.Y
 Z:=S.slot × D
 sx x:=cellSector e ((S.place x.1).withH (h x.2))
 sy y:=brickSector e (S.brick y)
 sz z:=cellSector e ((S.place z.1).withH (h z.2))
 edge x y z:=x.2=z.2∧G z.1 x.1 y≠0
def Env.repeatCap:ℝ:=1/e.s^10
def activationMass {D:Type}[Finite D] (h:D→ℝ):ℝ :=
 ∑ᶠ x:S.slot × D,(cellSector e ((S.place x.1).withH (h x.2))).mass
structure Ready (tol:ℝ) (G:S.Table):Prop where
 gate:Gate S G
 nonneg (z x y):0≤ G z x y
 activates {D:Type}[Finite D] (h:D→ℝ) (N:ℝ) :
   (∀i,|h i|≤1)→1≤ N→ Nat.card D*N≤ e.repeatCap→
     ACT.Activates (activation e S G h) N
       ((1-tol)*Real.log 2*activationMass e S h)
end Housing
end
end
end OAI.NumberTheory.EllipticRank
namespace OAI.NumberTheory.RankCircuits
section
section
open scoped Classical
namespace Leaf
variable {P A B:Type}
def partition (c:A→ℝ):ℝ :=
 ∑ᶠ x,Real.exp (-c x)
lemma le_partition [Finite A] (c:A→ℝ) (x:A) :
   Real.exp (-c x)≤ partition c:=by
 let:=Fintype.ofFinite A
 rw [partition,finsum_eq_sum_of_fintype]
 apply Finset.single_le_sum _ (Finset.mem_univ x)
 exact fun _ _=> Real.exp_nonneg _
section
variable [Finite A] [Nonempty A]
lemma partition_pos (c:A→ℝ):0< partition c :=
 (Real.exp_pos _).trans_le (le_partition c (Classical.ofNonempty))
def gibbs (c:A→ℝ):Prob A :=
 Prob.ofMass (fun x=> Real.exp (-c x)/partition c)
   (fun _=> div_nonneg (Real.exp_nonneg _) (partition_pos c).le) (by
     let:=Fintype.ofFinite A
     simp only [div_eq_mul_inv]
     rw [finsum_eq_sum_of_fintype,← Finset.sum_mul,← finsum_eq_sum_of_fintype,
       ← div_eq_mul_inv]
     exact div_self (partition_pos c).ne')
lemma mass_gibbs (c:A→ℝ) (x:A) :
   (gibbs c).mass x=Real.exp (-c x)/partition c :=
 Prob.mass_ofMass ..
lemma gibbs_tail {c:A→ℝ}{u:A}(hu:c u≤0) (T:ℝ) :
   (gibbs c).event (fun x=> T≤ c x)≤ Nat.card A*Real.exp (-T):=by
 have hp:1≤ partition c:=(Real.one_le_exp (neg_nonneg.mpr hu)).trans (le_partition c u)
 let:=Fintype.ofFinite A
 rw [Prob.event,Prob.avg_eq_sum]
 calc _≤∑ _x:A,Real.exp (-T):=by
       apply Finset.sum_le_sum
       intro x _
       rw [mass_gibbs]
       split
       · rename_i hx
         rw [mul_one]
         exact (div_le_self (Real.exp_nonneg _) hp).trans
           (Real.exp_le_exp.mpr (neg_le_neg hx))
       · rw [mul_zero]
         exact Real.exp_nonneg _
      _=_:=by simp [Nat.card_eq_fintype_card]
lemma gibbs_tv_mono [Finite B] [Nonempty B]
   {c:A→ℝ}{d:B→ℝ}(hle:partition d≤ partition c)
   (e:A ≃ B){ε:ℝ}(hε:0≤ε)
   (bad:A→ Prop) (hg:∀x,¬bad x→ d (e x)≤ c x+ε) :
   (gibbs c).tv ((gibbs d).map e.symm)≤ε+(gibbs c).event bad:=by
 apply Prob.tv_le_bad _ _ bad hε
 intro x hx
 have hmap:=(gibbs d).mass_map_inj e.symm.injective (e x)
 rw [e.symm_apply_apply] at hmap
 rw [hmap,mass_gibbs,mass_gibbs,← mul_div_assoc]
 apply le_trans _ (div_le_div_of_nonneg_left (Real.exp_nonneg _) (partition_pos d) hle)
 apply div_le_div_of_nonneg_right _ (partition_pos c).le
 calc _≤ Real.exp (-ε)*Real.exp (-c x) :=
       mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-ε)]) (Real.exp_nonneg _)
      _≤_:=by rw [← Real.exp_add,Real.exp_le_exp];linarith [hg x hx]
lemma tv_gibbs [Finite B] [Nonempty B]
   (c:A→ℝ) (d:B→ℝ) (e:A ≃ B){ε:ℝ}(hε:0≤ε)
   (bad:A→ Prop) (bad':B→ Prop)
   (hg:∀x,¬bad x→ d (e x)≤ c x+ε)
   (hg':∀y,¬bad' y→ c (e.symm y)≤ d y+ε) :
   ((gibbs c).map e).tv (gibbs d)≤
     ε+max ((gibbs c).event bad) ((gibbs d).event bad'):=by
 rcases le_total (partition c) (partition d) with h | h
 · rw [Prob.tv_comm]
   exact (gibbs_tv_mono h e.symm hε bad' hg').trans (by gcongr;exact le_max_right ..)
 · rw [← Prob.tv_equiv _ _ e.symm]
   simp only [Prob.map_map,Equiv.symm_apply_apply,Prob.map_id]
   exact (gibbs_tv_mono h e hε bad hg).trans (by gcongr;exact le_max_left ..)
lemma map_gibbs [Finite B] [Nonempty B] (c:A→ℝ) (e:A ≃ B) :
   (gibbs c).map e=gibbs (fun y=> c (e.symm y)):=by
 have hp:partition (fun y=> c (e.symm y))=partition c:=by
   let:=Fintype.ofFinite A
   let:=Fintype.ofFinite B
   rw [partition,partition,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
   exact Equiv.sum_comp e.symm (fun x=> Real.exp (-c x))
 apply Prob.mass_ext
 intro y
 obtain ⟨x,rfl⟩:=e.surjective y
 rw [Prob.mass_map_inj _ e.injective,mass_gibbs,mass_gibbs,hp,e.symm_apply_apply]
lemma prod_gibbs [Finite B] [Nonempty B] (c:A→ℝ) (d:B→ℝ) :
   (gibbs c).prod (gibbs d)=gibbs (fun z=> c z.1+d z.2):=by
 let:=Fintype.ofFinite A
 let:=Fintype.ofFinite B
 have hp:partition (fun z:A × B=> c z.1+d z.2)=partition c*partition d:=by
   simp only [partition,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,neg_add,
     Real.exp_add,← Finset.mul_sum,← Finset.sum_mul]
 apply Prob.mass_ext
 intro z
 rw [Prob.mass_prod,mass_gibbs,mass_gibbs,mass_gibbs,hp,
   neg_add,Real.exp_add,div_mul_div_comm]
end
def noise [Add A] (q:Prob A) (x:A):Prob A:=q.map (x+·)
def Channel.noisy [Finite A] [Add A] (q:Prob A) (X:P→ A):Channel P :=
 ⟨A,fun p=> noise q (X p)⟩
lemma noise_prod [Add A] [Add B] (q:Prob A) (r:Prob B) (z:A × B) :
   noise (q.prod r) z=(noise q z.1).prod (noise r z.2):=rfl
lemma noise_gibbs [AddCommGroup A] [Finite A] (c:A→ℝ) (x:A) :
   noise (gibbs c) x=gibbs (fun y=> c (y-x)):=by
 simpa [noise,sub_eq_add_neg,add_comm] using map_gibbs c (Equiv.addLeft x)
def torLift {n:ℕ}(z:ZMod n):ℝ :=
 z.valMinAbs
def gaussian (n:ℕ) [NeZero n] {ι:Type}[Finite ι]
   (q:(ι→ℝ)→ℝ):Prob (ι→ ZMod n) :=
 gibbs (fun z=> q (fun i=> torLift (z i)))
def gaussian1 (n:ℕ) [NeZero n] (σ:ℝ):Prob (ZMod n) :=
 gibbs (fun z=>(torLift z/σ)^2)
end Leaf
end
end
section
section
namespace Leaf
open NSA Growth ScaleSeq Igneous NSA.Pin21
open scoped Rack
open NSA.Transfer.Prog renaming models_push → pH, models_assumeProof → pT
variable {E:EC.Env}{B C P:Obj.{0}}
section
variable [f:fT P] [n:Nonempty P]
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private def readR {Γ:Type 1}(c:Context Γ) (v:Γ→ℝ):Hy ℝ:=(holdIm c _ ⟨_,constV⟩).pick v
private lemma viaR {Γ:Type 1}{c:Context Γ}{v:Γ→ℝ}{j:Stage}{q:Sample→ℝ}(s:Sample→Γ)
   (w:c.valid j s) (e:q=fun i=> v (s i)):Rep j (readR c v) q:=by
 subst q;exact rep_read _ _ _ _ _ _ _ (c.sound w)
private lemma viaP {Γ:Type 1}{c:Context Γ}{v:Γ→ Prop}{j:Stage}{q:Sample→ Prop}(s:Sample→Γ)
   (w:c.valid j s) (e:q=fun i=> v (s i)):Tr j (pred c v) q:=by
 subst q;exact tr_readProp _ _ _ _ (c.sound w)
def hH (X:Arr P B):fixed ℝ:=by
 refine readR ((liftC ((ask (ad (ad (ad start P) B) X) (fT P)).keep f) (Nonempty P)).keep n) ?_
 exact fun t=> letI:=t.1.2;letI:=t.2;H t.1.1.2
private lemma rh {j:Stage}{p b:Sample→ Type}{x:∀i,p i→ b i}{X:Arr P B}
   [u:∀i,Finite (p i)] [d:∀i,Nonempty (p i)] (a:Rep j P p) (e:Rep j B b) (t:Rep j X x):
   Rep j (hH X) (fun i=> H (x i)):=by
 refine viaR ?_ ?_ ?_
 · exact fun i=>⟨⟨⟨⟨⟨(),p i⟩,b i⟩,x i⟩,u i⟩,d i⟩
 · exact ⟨⟨⟨rfl,a⟩,e⟩,t⟩
 · rfl
private lemma ri {j:Stage}{A:Obj.{0}}{a:Sample→ Type}(h:Rep j A a):
   Rep j (Ramp.info A) (fun i=> Real.log (Nat.card (a i):ℝ)):=
 Lift.rep_map Real.log (Lift.rep_map (Nat.cast:ℕ→ℝ) (rep_hcard h))
lemma hH_bounds (X:Arr P B) :
   0≤ hH X∧hH X≤ Ramp.info P:=by
 obtain ⟨j,p,b,a,e⟩:=pair_rep_hy P B
 obtain ⟨r,x,t⟩:=(rep_arr a e).exists_rep X
 obtain ⟨s,_,w⟩:=reindex_of_eventually (((rep_finite (a.reidx r)).mp f.out).and ((tr_nonempty _ _ (a.reidx r)).mp n))
 letI:∀i,Finite (p (r (s i))):=fun i=>(w i).1
 letI:∀i,Nonempty (p (r (s i))):=fun i=>(w i).2
 have A:=(a.reidx r).reidx s
 have h:=rh A ((e.reidx r).reidx s) (t.reidx s)
 refine ⟨(ple (rep_std _ (0:ℝ)) h).mpr (Filter.Eventually.of_forall fun i=> H_nonneg _),
   (ple h (ri A)).mpr (Filter.Eventually.of_forall ?_)⟩
 intro i
 refine le_trans (b:=H (@id (p (r (s i))))) ?_ (H_le_log_card _)
 exact Factors.H_le (fun _ _=> congrArg (x (s i)))
lemma hH_le_info (X:Arr P B) [u:fT B]:hH X≤ Ramp.info B:=by
 obtain ⟨j,p,b,a,e⟩:=pair_rep_hy P B
 obtain ⟨r,x,t⟩:=(rep_arr a e).exists_rep X
 obtain ⟨s,_,w⟩:=reindex_of_eventually (((rep_finite (a.reidx r)).mp f.out).and
   (((tr_nonempty _ _ (a.reidx r)).mp n).and ((rep_finite (e.reidx r)).mp u.out)))
 letI:∀i,Finite (p (r (s i))):=fun i=>(w i).1
 letI:∀i,Nonempty (p (r (s i))):=fun i=>(w i).2.1
 letI:∀i,Finite (b (r (s i))):=fun i=>(w i).2.2
 have B₀:=(e.reidx r).reidx s
 have h:=rh ((a.reidx r).reidx s) B₀ (t.reidx s)
 exact (ple h (ri B₀)).mpr (Filter.Eventually.of_forall fun i=> H_le_log_card _)
end
lemma info_packet (E:EC.Env) :
   0≤ Ramp.info (Packet E)∧Much 2 (Ramp.info (Packet E)) (Q 891) :=
 ⟨Ramp.info_nonneg _,Ramp.info_packet_bound E⟩
def joint (X:Arr P B) (Y:Arr P C):Arr P (ProdObj B C):=by
 refine (im (ad (ad (ad (ad (ad start P) B) C) X) Y) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,P⟩,B⟩,C⟩,X⟩,Y⟩;exact fun p=>(X p,Y p)
def nilRead (P:Obj.{0}):Arr P (fixed Unit):=iconst P (std ())
variable {I:Obj.{0}}
def hFactors (X:Arr P B) (Y:Arr P C):=pred (ad (ad (ad (ad (ad start P) B) C) X) Y) (by rintro ⟨⟨⟨⟨⟨_,P⟩,B⟩,C⟩,X⟩,Y⟩;exact Factors X Y)
def hSame (X:Arr P B) (Y:Arr P C):=pred (ad (ad (ad (ad (ad start P) B) C) X) Y) (by rintro ⟨⟨⟨⟨⟨_,P⟩,B⟩,C⟩,X⟩,Y⟩;exact Same X Y)
section
variable [f:fT P] [n:Nonempty P]
def hIndep (X:Arr P B) (Y:Arr P C) :=
 pred ((liftC ((ask (ad (ad (ad (ad (ad start P) B) C) X) Y) (fT P)).keep f) (Nonempty P)).keep n) (by rintro ⟨⟨⟨⟨⟨⟨⟨_,P⟩,B⟩,C⟩,X⟩,Y⟩,f⟩,n⟩;letI:=f;letI:=n;exact Indep X Y)
def hUniform [g:fT B] [q:Nonempty B] (X:Arr P B) :=
 pred ((liftC ((liftC ((liftC ((ask (ad (ad (ad start P) B) X) (fT P)).keep f) (Nonempty P)).keep n) (fT B)).keep g) (Nonempty B)).keep q) (by rintro ⟨⟨⟨⟨⟨⟨⟨_,P⟩,B⟩,X⟩,f⟩,n⟩,g⟩,q⟩;letI:=f;letI:=n;letI:=g;letI:=q;exact Uniform X)
def hMutual (X:Arr P (Arr I B)) :=
 pred ((liftC ((ask (ad (ad (ad (ad start P) I) B) X) (fT P)).keep f) (Nonempty P)).keep n) (by rintro ⟨⟨⟨⟨⟨⟨_,P⟩,I⟩,B⟩,X⟩,f⟩,n⟩;letI:=f;letI:=n;exact Mutual (fun i p=> X p i))
end
def coord (X:Arr P (Arr I B)) (i:I):Arr P B:=by
 refine (im (ad (ad (ad (ad (ad start P) I) B) X) i) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,P⟩,I⟩,B⟩,X⟩,i⟩;exact fun p=> X p i
def face (X:Arr P (Arr I B)) (s:IPred I) :
   Arr P (Arr (ISub s) B):=by
 refine (im (ad (ad (ad (ad (ad start P) I) B) X) s) _).pick ?_;rintro ⟨⟨⟨⟨⟨_,P⟩,I⟩,B⟩,X⟩,s⟩;exact fun p i=> X p i.val
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
lemma hFactors.refl (X:Arr P B):hFactors X X:=by
 refine (ask (ad (ad (ad start P) B) X) _).use ?_;rintro ⟨⟨⟨_,P⟩,B⟩,X⟩;exact Factors.refl _
lemma hFactors_iff (X:Arr P B) (Y:Arr P C) :
   hFactors X Y↔∀x y,Y x=Y y→ X x=X y:=by
 let d:=(ad (ad (ad (ad (ad start P) B) C) X) Y)
 obtain ⟨j,s,w⟩:=d.ok
 let p:=fun i=>(s i).1.1.1.1.2
 let x:=fun i=>(s i).1.2
 let y:=fun i=>(s i).2
 have z:Tr j (hFactors X Y) (fun i=> Factors (x i) (y i)):=tr_readProp _ _ _ _ (d.sound w)
 refine z.trans (tr_all P p _ (fun i a=>∀b,y i a=y i b→ x i a=x i b) w.1.1.1.1.2 ?_).symm
 intro a r u h
 refine tr_all P _ _ (fun i b=> y (r i) (u i)=y (r i) b→ x (r i) (u i)=x (r i) b) (w.1.1.1.1.2.reidx r) ?_
 intro b t v g
 have k:=(w.1.1.1.1.2.reidx r).reidx t
 have l:=(w.1.1.1.2.reidx r).reidx t
 have m:=(w.1.1.2.reidx r).reidx t
 have i:=(w.1.2.reidx r).reidx t
 have o:=(w.2.reidx r).reidx t
 exact tr_arrow _ _ _ _
   ((rep_ieval k m o (h.reidx t)).eq_iff (rep_ieval k m o g))
   ((rep_ieval k l i (h.reidx t)).eq_iff (rep_ieval k l i g))
lemma hFactors.trans {X:Arr P B}{Y:Arr P C}{Z:Arr P I}
   (h:hFactors X Y) (g:hFactors Y Z):hFactors X Z:=by
 rw [hFactors_iff] at *
 exact fun x y e=> h x y (g x y e)
lemma hSame_iff (X:Arr P B) (Y:Arr P C) :
   hSame X Y↔hFactors X Y∧hFactors Y X:=by refine (ask (ad (ad (ad (ad (ad start P) B) C) X) Y) _).use ?_;rintro ⟨⟨⟨⟨⟨_,P⟩,B⟩,C⟩,X⟩,Y⟩;rfl
lemma hSame.refl (X:Arr P B):hSame X X :=
 (hSame_iff ..).mpr ⟨.refl _,.refl _⟩
lemma hSame.symm {X:Arr P B}{Y:Arr P C}(h:hSame X Y):hSame Y X :=
 (hSame_iff ..).mpr ((hSame_iff ..).mp h).symm
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable [f:fT P] [n:Nonempty P]
private lemma rin {j:Stage}{p b:Sample→ Type}{x:∀i,p i→ b i}{X:Arr P B}{c:Sample→ Type}{y:∀i,p i→ c i}{Y:Arr P C}[u:∀i,Finite (p i)] [d:∀i,Nonempty (p i)]
   (a:Rep j P p) (e:Rep j B b) (c₁:Rep j C c) (t:Rep j X x) (v:Rep j Y y):
   Tr j (hIndep X Y) (fun i=> Indep (x i) (y i)):=by
 refine viaP ?_ ?_ ?_
 · exact fun i=>⟨⟨⟨⟨⟨⟨⟨(),p i⟩,b i⟩,c i⟩,x i⟩,y i⟩,u i⟩,d i⟩
 · exact ⟨⟨⟨⟨⟨rfl,a⟩,e⟩,c₁⟩,t⟩,v⟩
 · rfl
private lemma rfac {j:Stage}{p b:Sample→ Type}{x:∀i,p i→ b i}{X:Arr P B}{c:Sample→ Type}{y:∀i,p i→ c i}{Y:Arr P C}
   (a:Rep j P p) (e:Rep j B b) (c₁:Rep j C c) (t:Rep j X x) (v:Rep j Y y):
   Tr j (hFactors X Y) (fun i=> Factors (x i) (y i)):=
 tr_readProp _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ models_empty a) e) c₁) t) v)
private lemma rjo {j:Stage}{p b:Sample→ Type}{x:∀i,p i→ b i}{X:Arr P B}{c:Sample→ Type}{y:∀i,p i→ c i}{Y:Arr P C}
   (a:Rep j P p) (e:Rep j B b) (c₁:Rep j C c) (t:Rep j X x) (v:Rep j Y y):
   Rep j (joint X Y) (fun i=> fun z=>(x i z,y i z)):=
 rep_read _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ models_empty a) e) c₁) t) v)
private lemma runi [g₀:fT B] [g₁:Nonempty B] {j:Stage}{p b:Sample→ Type}{x:∀i,p i→ b i}{X:Arr P B}[u:∀i,Finite (p i)] [d:∀i,Nonempty (p i)] [g:∀i,Finite (b i)] [q:∀i,Nonempty (b i)]
   (a:Rep j P p) (e:Rep j B b) (t:Rep j X x):
   Tr j (hUniform X) (fun i=> Uniform (x i)):=by
 refine viaP ?_ ?_ ?_
 · exact fun i=>⟨⟨⟨⟨⟨⟨⟨(),p i⟩,b i⟩,x i⟩,u i⟩,d i⟩,g i⟩,q i⟩
 · exact ⟨⟨⟨rfl,a⟩,e⟩,t⟩
 · rfl
private lemma rmut {j:Stage}{p b:Sample→ Type}{k:Sample→ Type}{x:∀i,p i→ k i→ b i}{X:Arr P (Arr I B)}[u:∀i,Finite (p i)] [d:∀i,Nonempty (p i)]
   (a:Rep j P p) (e:Rep j B b) (l:Rep j I k) (t:Rep j X x):
   Tr j (hMutual X) (fun i=> Mutual (fun l z=> x i z l)):=by
 refine viaP ?_ ?_ ?_
 · exact fun i=>⟨⟨⟨⟨⟨⟨(),p i⟩,k i⟩,b i⟩,x i⟩,u i⟩,d i⟩
 · exact ⟨⟨⟨⟨rfl,a⟩,l⟩,e⟩,t⟩
 · rfl
private lemma rco {j:Stage}{p b:Sample→ Type}{k:Sample→ Type}{x:∀i,p i→ k i→ b i}{X:Arr P (Arr I B)}{y:∀i,k i}{z:I}
   (a:Rep j P p) (e:Rep j B b) (l:Rep j I k) (t:Rep j X x) (v:Rep j z y):
   Rep j (coord X z) (fun i=> fun p=> x i p (y i)):=
 rep_read _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ (pH _ _ _ _ _ _ _ models_empty a) l) e) t) v)
end
section
variable [f:fT P] [n:Nonempty P]
lemma hIndep.symm {X:Arr P B}{Y:Arr P C}
   (h:hIndep X Y):hIndep Y X:=by
 obtain ⟨J,Z,⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,x⟩,y⟩⟩:=((liftC ((ask (ad (ad (ad (ad (ad start P) B) C) X) Y) (fT P)).keep f) (Nonempty P)).keep n).ok
 letI:∀i,Finite (Z i).1.1.1.1.1.1.2:=fun i=>(Z i).1.2
 letI:∀i,Nonempty (Z i).1.1.1.1.1.1.2:=fun i=>(Z i).2
 apply (rin a c b y x).mpr
 filter_upwards [(rin a b c x y).mp h] with i h
 exact h.symm
private lemma indepLeft {X:Arr P B}{Y:Arr P C}{U:Arr P I}(h:hIndep X Y) (u:hFactors U X):
   hIndep U Y:=by
 obtain ⟨J,Z,⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,x⟩,y⟩⟩:=((liftC ((ask (ad (ad (ad (ad (ad start P) B) C) X) Y) (fT P)).keep f) (Nonempty P)).keep n).ok
 obtain ⟨r,i,l⟩:=(rep_std J Type).exists_rep I
 obtain ⟨t,_,g⟩:=(rep_arr (a.reidx r) l).exists_rep U
 letI:∀k,Finite (Z (r (t k))).1.1.1.1.1.1.2:=fun k=>(Z (r (t k))).1.2
 letI:∀k,Nonempty (Z (r (t k))).1.1.1.1.1.1.2:=fun k=>(Z (r (t k))).2
 have a:=(a.reidx r).reidx t
 have b:=(b.reidx r).reidx t
 have c:=(c.reidx r).reidx t
 have x:=(x.reidx r).reidx t
 apply (rin a (l.reidx t) c g ((y.reidx r).reidx t)).mpr
 filter_upwards [(rin a b c x ((y.reidx r).reidx t)).mp h,(rfac a (l.reidx t) b g x).mp u] with k h u
 exact h.of u (.refl _)
lemma hIndep.of {D:Obj.{0}}{X:Arr P B}{Y:Arr P C}(h:hIndep X Y)
   {U:Arr P I}{W:Arr P D}(u:hFactors U X) (w:hFactors W Y) :
   hIndep U W:=by exact (indepLeft (indepLeft h u).symm w).symm
lemma hIndep.of_uniform [g:fT B] [u:fT C] [r:Nonempty B] [s:Nonempty C]
   {X:Arr P B}{Y:Arr P C}(h:hUniform (joint X Y)):hIndep X Y:=by
 obtain ⟨J,Z,⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,x⟩,y⟩⟩:=(ad (ad (ad (ad (ad start P) B) C) X) Y).ok
 obtain ⟨o,_,m⟩:=reindex_of_eventually (((rep_finite a).mp f.out).and (((tr_nonempty _ _ a).mp n).and (((rep_finite b).mp g.out).and (((rep_finite c).mp u.out).and (((tr_nonempty _ _ b).mp r).and ((tr_nonempty _ _ c).mp s))))))
 letI:∀i,Finite (Z (o i)).1.1.1.1.2:=fun i=>(m i).1
 letI:∀i,Nonempty (Z (o i)).1.1.1.1.2:=fun i=>(m i).2.1
 letI:∀i,Finite (Z (o i)).1.1.1.2:=fun i=>(m i).2.2.1
 letI:∀i,Finite (Z (o i)).1.1.2:=fun i=>(m i).2.2.2.1
 letI:∀i,Nonempty (Z (o i)).1.1.1.2:=fun i=>(m i).2.2.2.2.1
 letI:∀i,Nonempty (Z (o i)).1.1.2:=fun i=>(m i).2.2.2.2.2
 have a:=a.reidx o
 have b:=b.reidx o
 have c:=c.reidx o
 have x:=x.reidx o
 have y:=y.reidx o
 apply (rin a b c x y).mpr
 filter_upwards [(runi a (rep_prod b c) (rjo a b c x y)).mp h] with i h
 exact Indep.of_uniform h
lemma hUniform.H_eq [g:fT B] [r:Nonempty B] {X:Arr P B}
   (h:hUniform X):hH X=Ramp.info B:=by
 obtain ⟨J,Z,⟨⟨⟨_,a⟩,b⟩,x⟩⟩:=(ad (ad (ad start P) B) X).ok
 obtain ⟨o,_,m⟩:=reindex_of_eventually (((rep_finite a).mp f.out).and (((tr_nonempty _ _ a).mp n).and (((rep_finite b).mp g.out).and ((tr_nonempty _ _ b).mp r))))
 letI:∀i,Finite (Z (o i)).1.1.2:=fun i=>(m i).1
 letI:∀i,Nonempty (Z (o i)).1.1.2:=fun i=>(m i).2.1
 letI:∀i,Finite (Z (o i)).1.2:=fun i=>(m i).2.2.1
 letI:∀i,Nonempty (Z (o i)).1.2:=fun i=>(m i).2.2.2
 have a:=a.reidx o
 have b:=b.reidx o
 have x:=x.reidx o
 apply ((rh a b x).eq_iff (ri b)).mpr
 filter_upwards [(runi a b x).mp h] with i h
 exact h.H_eq
lemma hUniform.mutual [g:fT B] [r:Nonempty B] [u:fT I]
   {X:Arr P (Arr I B)}(h:hUniform X):hMutual X:=by
 obtain ⟨J,Z,⟨⟨⟨⟨_,a⟩,l⟩,b⟩,x⟩⟩:=(ad (ad (ad (ad start P) I) B) X).ok
 obtain ⟨o,_,m⟩:=reindex_of_eventually (((rep_finite a).mp f.out).and (((tr_nonempty _ _ a).mp n).and (((rep_finite b).mp g.out).and (((tr_nonempty _ _ b).mp r).and ((rep_finite l).mp u.out)))))
 letI:∀i,Finite (Z (o i)).1.1.1.2:=fun i=>(m i).1
 letI:∀i,Nonempty (Z (o i)).1.1.1.2:=fun i=>(m i).2.1
 letI:∀i,Finite (Z (o i)).1.2:=fun i=>(m i).2.2.1
 letI:∀i,Nonempty (Z (o i)).1.2:=fun i=>(m i).2.2.2.1
 letI:∀i,Finite (Z (o i)).1.1.2:=fun i=>(m i).2.2.2.2
 have a:=a.reidx o
 have l:=l.reidx o
 have b:=b.reidx o
 have x:=x.reidx o
 apply (rmut a b l x).mpr
 filter_upwards [(runi a (rep_arr l b) x).mp h] with i h
 exact Mutual.of_uniform h
lemma hUniform.coord [g:fT B] [r:Nonempty B] [u:fT I]
   {X:Arr P (Arr I B)}(h:hUniform X) (j:I):hUniform (Leaf.coord X j):=by
 obtain ⟨J,Z,⟨⟨⟨⟨⟨_,a⟩,l⟩,b⟩,x⟩,v⟩⟩:=(ad (ad (ad (ad (ad start P) I) B) X) j).ok
 obtain ⟨o,_,m⟩:=reindex_of_eventually (((rep_finite a).mp f.out).and (((tr_nonempty _ _ a).mp n).and (((rep_finite b).mp g.out).and (((tr_nonempty _ _ b).mp r).and ((rep_finite l).mp u.out)))))
 letI:∀i,Finite (Z (o i)).1.1.1.1.2:=fun i=>(m i).1
 letI:∀i,Nonempty (Z (o i)).1.1.1.1.2:=fun i=>(m i).2.1
 letI:∀i,Finite (Z (o i)).1.1.2:=fun i=>(m i).2.2.1
 letI:∀i,Nonempty (Z (o i)).1.1.2:=fun i=>(m i).2.2.2.1
 letI:∀i,Finite (Z (o i)).1.1.1.2:=fun i=>(m i).2.2.2.2
 have a:=a.reidx o
 have l:=l.reidx o
 have b:=b.reidx o
 have x:=x.reidx o
 have v:=v.reidx o
 apply (runi a b (rco a b l x v)).mpr
 filter_upwards [(runi a (rep_arr l b) x).mp h] with i h
 exact h.comp (uniform_coordinate (T:=fun _=>(Z (o i)).1.1.2) (Z (o i)).2)
end
def hSeparate (X:Arr (Packet E) B) (Y:Arr (Packet E) C) :=
 pred (ad (ad (ad (ad (ad start (Packet E)) B) C) X) Y) (by rintro ⟨⟨⟨⟨⟨_,P⟩,B⟩,C⟩,X⟩,Y⟩;exact Function.Injective (fun p=>(X p,Y p)))
end Leaf
end
end
section
section
namespace Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
private lemma ac_pi {μ ρ:Measure ℝ}[SigmaFinite μ] [SigmaFinite ρ] (h:μ ≪ ρ) (n:ℕ) :
   Measure.pi (fun _:Fin n=>μ) ≪ Measure.pi (fun _:Fin n=>ρ):=by
 induction n with
 | zero=>
   rw [show (fun _:Fin 0=>μ)=fun _=>ρ from funext fun i=> Fin.elim0 i]
 | succ n ih=>
   rw [← ((measurePreserving_piFinSuccAbove (fun _=>μ) (0:Fin (n+1))).symm _).map_eq,
     ← ((measurePreserving_piFinSuccAbove (fun _=>ρ) (0:Fin (n+1))).symm _).map_eq]
   exact (h.prod ih).map (MeasurableEquiv.measurable _)
variable (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma ac_stdGaussian:stdGaussian E ≪ volume:=by
 let e:=(stdOrthonormalBasis ℝ E).repr.symm
 rw [← e.measurePreserving.map_eq,← stdGaussian_map e]
 apply Measure.AbsolutelyContinuous.map _ e.measurePreserving.measurable
 rw [← map_pi_eq_stdGaussian,← (PiLp.volume_preserving_toLp _).map_eq]
 exact (ac_pi (gaussianReal_absolutelyContinuous 0 one_ne_zero) _).map
   (PiLp.volume_preserving_toLp _).measurable
lemma ac_Λ:Λ E ≪ volume:=by
 rw [Λ_eq_blend,blend]
 refine (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
   (Measure.AbsolutelyContinuous.mk fun s hs h=>?_)
 rw [Measure.map_apply (by fun_prop) hs,Measure.prod_apply_symm (hs.preimage (by fun_prop))]
 refine (lintegral_congr_ae ?_).trans lintegral_zero
 filter_upwards [ae_pos_homogeneousLaw] with r hr
 change stdGaussian E ((r • ·) ⁻¹' s)=0
 apply ac_stdGaussian
 rw [Measure.addHaar_preimage_smul _ hr.ne',h,mul_zero]
lemma ac_ν (t):ν E t ≪ volume :=
 (Measure.absolutelyContinuous_of_le (ν_le_Λ E t)).trans (ac_Λ E)
end Momentum
end
end
section
section
namespace Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
def logLaw (b:ℝ):Measure ℝ :=
 intervalLaw.map (fun u=> b*log u)
instance (b):IsProbabilityMeasure (logLaw b) :=
 (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
def laplace (b:ℝ):Measure ℝ :=
 ENNReal.ofReal (1/2) • (logLaw b+logLaw (-b))
instance (b):IsFiniteMeasure (laplace b):=by
 constructor
 simp only [laplace,Measure.smul_apply,Measure.add_apply,measure_univ,smul_eq_mul]
 exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
open Complex (I)
private lemma integral_exp_log {z:ℂ}(h:-1< z.re) :
   (∫ u,Complex.exp (z*(log u:ℂ)) ∂intervalLaw)=1/(z+1):=by
 have hz:z+1≠0:=by
   intro he
   rw [eq_neg_of_add_eq_zero_left he] at h
   simp at h
 calc _=∫ u:ℝ,(u:ℂ)^z ∂intervalLaw:=by
             apply integral_congr_ae
             filter_upwards [intervalLaw_ae] with u hu
             rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.1.ne'),
               Complex.ofReal_log hu.1.le,mul_comm]
   _=_:=by
     rw [intervalLaw,← intervalIntegral.integral_of_le (by norm_num),integral_cpow (.inl h)]
     simp [hz]
lemma charFun_logLaw (b t:ℝ):charFun (logLaw b) t=1/(b*t*I+1):=by
 rw [logLaw,charFun_apply_real,integral_map (by fun_prop) (by fun_prop),
   ← integral_exp_log (by simp)]
 congr 1
 ext u:1
 congr 1
 push_cast;ring
lemma charFun_laplace (b t:ℝ):charFun (laplace b) t=1/(↑(b*t)^2+(1:ℂ)):=by
 have hi (a):Integrable (fun x:ℝ=> Complex.exp ((t:ℂ)*x*I)) (logLaw a):=by
   refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun x=>?_))
   rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
 rw [laplace,charFun_apply_real,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),
   integral_add_measure (hi b) (hi (-b)),← charFun_apply_real,← charFun_apply_real,
   charFun_logLaw,charFun_logLaw,Complex.real_smul]
 have hp:(↑(b*t):ℂ)^2+1≠0:=by
   exact_mod_cast (show (b*t)^2+1≠0 by positivity)
 push_cast at *
 have hf:((b:ℂ)*t*I+1)*(-b*t*I+1)=((b:ℂ)*t)^2+1:=by
   linear_combination -(b*t)^2*Complex.I_sq
 rw [← hf] at hp ⊢
 obtain ⟨h₁,h₂⟩:=mul_ne_zero_iff.mp hp
 rw [div_add_div _ _ h₁ h₂]
 ring
lemma laplace_tail {a b:ℝ}(ha:0< a) (hb:0< b) :
   laplace b (Ioi a)=ENNReal.ofReal (1/2*exp (-(a/b))):=by
 have tail (c):logLaw c (Ioi a) =
     volume ({u | a< c*log u}∩Ioo 0 1):=by
   rw [logLaw,Measure.map_apply (by fun_prop) measurableSet_Ioi,intervalLaw_eq,
     Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop))]
   rfl
 have p:{u | a< b*log u}∩Ioo 0 1=∅:=by
   refine eq_empty_iff_forall_notMem.mpr ?_
   rintro u ⟨hu,hu0,hu1⟩
   exact not_lt.mpr ((mul_neg_of_pos_of_neg hb (log_neg hu0 hu1)).trans ha).le hu
 have n:{u | a < -b*log u}∩Ioo 0 1=Ioo 0 (exp (-(a/b))):=by
   ext u
   simp only [mem_inter_iff,mem_ofPred_eq,mem_Ioo]
   rw [neg_mul,← mul_neg,← div_lt_iff₀' hb,
     show a/b < -log u↔log u < -(a/b) by constructor <;> intro <;> linarith]
   constructor
   · exact fun ⟨h,hu,_⟩=>⟨hu,(log_lt_iff_lt_exp hu).mp h⟩
   · exact fun ⟨hu,h⟩=>⟨(log_lt_iff_lt_exp hu).mpr h,hu,
       h.trans (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ha hb)))⟩
 rw [laplace,Measure.smul_apply,Measure.add_apply,tail,tail,p,n,measure_empty,
   zero_add,volume_Ioo,sub_zero,smul_eq_mul,ENNReal.ofReal_mul (by norm_num)]
variable {E:Type*}[NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma rayleigh_laplace (x:E) (c:ℝ) :
   ((stdGaussian E).prod intervalLaw).map
     (fun p=>⟪x,(c*rayleigh p.2) • p.1⟫)=laplace (c*‖x‖):=by
 apply Measure.ext_of_charFun
 ext t:1
 rw [charFun_laplace,charFun_apply_real,integral_map (by unfold rayleigh;fun_prop) (by fun_prop),
   integral_prod_symm]
 · rw [← integral_exp_log]
   · apply integral_congr_ae
     filter_upwards [intervalLaw_ae] with u hu
     calc _=charFun (stdGaussian E) ((t*(c*rayleigh u)) • x):=by
               rw [charFun_apply]
               congr 1
               ext g:1
               rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm x g]
               push_cast;ring_nf
       _=_:=by
         rw [charFun_stdGaussian,norm_smul]
         congr 1
         norm_cast
         rw [mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,rayleigh,
           sq_sqrt (by linarith [log_neg hu.1 hu.2])]
         ring
   · rw [← Complex.ofReal_pow,Complex.ofReal_re]
     exact (by norm_num:(-1:ℝ)<0).trans_le (sq_nonneg _)
 · refine Integrable.of_bound (by unfold rayleigh;fun_prop) 1 (ae_of_all _ (fun p=>?_))
   rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
end Momentum
end
end
section
section
namespace Pas
open NSA Growth ScaleSeq Square Igneous VF NSA.Pin35 NSA.Transfer.Prog
variable {H T:Slot}
def Barlet (T H:Slot) :=
 T.RadSub H∧lowWidth/2≤ T.ell∧T.ell≤2*lowWidth
def spanFrac (T H:Slot):=T.nu/H.nu
variable {G:Scale}
set_option maxHeartbeats 550000 in
private lemma stride {f:(fixed ℝ)→ G.R}(lf:lG f)
   {a b w:(fixed ℝ)}(w0:0< w) (aw:a+w≤ b) (ab:f a≤ f b)
   {n:(fixed ℕ)}[Testable (HFin n)] (n0:0< n) (far:b-a≤ n*w) :
   ∃l r:(fixed ℝ),a≤ l∧r≤ b∧w≤ r-l∧r-l≤2*w∧f l≤ f r:=by
 let g (i:HFin n):=max (a+w) (b-hval i*w)
 obtain ⟨i0,e0⟩:∃i,g i=b:=by
   unfold g;revert aw n0;refine (ask (ad (ad (ad (ad start n) a) b) w) _).use ?_;rintro ⟨⟨⟨⟨_,n⟩,a⟩,b⟩,w⟩ aw n0
   change a+w≤ b at aw
   exact ⟨⟨0,n0⟩,by simpa using aw⟩
 have:Nonempty (HFin n):=⟨i0⟩
 have l:lG (fun i=> f (g i)):=by
   refine lF fun I x h=>?_
   have q:Plot (fun i=> hval (x i)):=by
     exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_all _).plot (lT n I)) h)
   exact lf.map (PV.hi (lT (a+w) I) (PV.sub (lT b I) (PV.mul (PV.castN q) (lT w I))))
 obtain ⟨i,m⟩:=l.exists_max
 have ar:a+w≤ g i:=le_max_left ..
 have rb:g i≤ b:=by
   exact max_le aw (sub_le_self _ (mul_nonneg (trop_hnatCast _) w0.le))
 by_cases c:g i≤ a+2*w
 · exact ⟨a,g i,le_rfl,rb,by linarith,by linarith,ab.trans (e0 ▸ m i0)⟩
 obtain ⟨j,e⟩:∃j,g j=g i-w:=by
   push Not at c;unfold g at c ⊢
   revert w0 far c;refine (ask (ad (ad (ad (ad (ad start n) a) b) w) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,n⟩,a⟩,b⟩,w⟩,i⟩ w0 far c
   change 0< w at w0
   change b-a≤(n:ℝ)*w at far
   change a+2*w< max (a+w) (b-(i.val:ℝ)*w) at c
   change ∃j:Fin n,max (a+w) (b-(j.val:ℝ)*w)=max (a+w) (b-(i.val:ℝ)*w)-w
   rcases lt_max_iff.mp c with h|h;· linarith
   rw [max_eq_right (by linarith:a+w≤ b-↑i.val*w)]
   have ll:i.val+1< n:=by
     have:(i.val:ℝ)+1< n:=lt_of_mul_lt_mul_right (by linarith) w0.le
     exact_mod_cast this
   exact ⟨⟨_,ll⟩,by simp;rw [max_eq_right (by linarith)];ring⟩
 exact ⟨g j,g i,by linarith,rb,by linarith,by linarith,m j⟩
set_option maxHeartbeats 550000 in
private lemma strideBar {f:(fixed ℝ)→ G.R}(lf:lG f)
   (hs:H.Good gS) (ab:f H.a≤ f H.b) :
   ∃T,Barlet T H∧f T.a≤ f T.b:=by
 have bw:=H.rel_width
 have wp:0< H.a*lowWidth:=mul_pos H.a_pos lowWidth_rule.1
 have t:gS.Tiny lowWidth:=Region.lowTiny.mono gS_brisk.le
 have d:lowWidth≤ H.ell:=by
   have u:=Region.strict6 (t.mul_mod hs.2.2) one_pos
   rwa [← div_eq_mul_inv,div_le_one H.ell_pos] at u
 have k:H.a+H.a*lowWidth≤ H.b:=by linarith only [(mul_le_mul_of_nonneg_left d H.a_pos.le).trans bw.1]
 have m:H.b-H.a≤ horizonH*(H.a*lowWidth):=by
   have u:Q 10000000≤ horizonH:=(K36.cap (K36.same _) (Q_below _) horizon_inf.1).le
   have j:=Region.strict6 Region.lowCmp lowWidth_rule.1
   have i:1≤ horizonH*lowWidth:=by
     rw [← div_le_iff₀' horizon_inf.1,one_div]
     exact (inv_anti₀ (Q_pos _) u).trans j
   rw [mul_left_comm];exact (show H.b-H.a≤ H.a by linarith only [H.b_le]).trans
     (le_mul_of_one_le_right H.a_pos.le i)
 obtain ⟨l,r,al,rb,x,y,m⟩:=stride lf wp k ab (show 0< horizonN from horizonN_gt 0) m
 have lt:l< r:=sub_pos.mp (wp.trans_le x)
 have c:H.Cell l r:=⟨al,lt.le,rb⟩
 refine ⟨_,⟨Slot.RadSub.trim H l r,?_⟩,by rwa [(c.trim lt).1,(c.trim lt).2]⟩
 have h:=(H.trim l r).rel_width
 rw [(c.trim lt).1,(c.trim lt).2] at h
 constructor
 · apply le_of_mul_le_mul_right _ (H.a_pos.trans_le (al.trans lt.le))
   calc
     _≤ lowWidth/2*(2*H.a):=mul_le_mul_of_nonneg_left (rb.trans H.b_le) (half_pos lowWidth_rule.1).le
     _=H.a*lowWidth:=by ring
     _≤_:=(x.trans h.2).trans (mul_comm ..).le
 · exact le_of_mul_le_mul_left
     (((mul_le_mul_of_nonneg_right al (Slot.ell_pos _).le).trans h.1).trans
     (y.trans (mul_left_comm ..).le)) H.a_pos
set_option maxHeartbeats 550000 in
lemma seek_bar {f:(fixed ℝ)→ G.R}(lf:lG f) (hs:H.Good gS) :
   ∃T,Barlet T H∧G.res (spanFrac T H)*(f H.b-f H.a)≤ f T.b-f T.a:=by
 have n:=H.nu_pos
 have m x:G.Mod (H.nuOn H.a x/H.nu):=by
   have h:=H.clip_bounds x
   have v:H.nuOn H.a x=H.nuOn H.a (H.clip x):=by
     rw [Slot.nuOn,Slot.nuOn,Slot.clip_fix h.1 h.2]
   rw [v]
   apply G.mod_one.of_between (div_nonneg (H.nuOn_nonneg h.1) n.le)
   apply (div_le_one n).mpr
   exact (le_add_of_nonneg_right (H.nuOn_nonneg h.2)).trans_eq
     ((H.nuOn_add ..).trans H.nuOn_full)
 let g x:=f x-G.res' _ (m x)*(f H.b-f H.a)
 have p:lG g:=by
   refine lF fun I x l=>?_
   have u:=PV.lo (lT H.b I) (PV.hi (lT H.a I) l)
   have t:=PV.mul (lT H.t I) (PV.sub (lT (H.clip H.a)⁻¹ I) (PV.inv u))
   have k:Plot (fun i=> H.nuOn H.a (x i)/H.nu):=Lift.plot_map₂ (·/·) t (lT H.nu I)
   exact (Scale.legal_sub.map (lf.map l)).app ((Scale.legal_mul.map
     ((G.legal_res'.map k).app (plot_proof _))).app (lT (f H.b-f H.a) I))
 obtain ⟨T,b,h⟩:=strideBar (f:=g) p hs (by
   unfold g Scale.res'
   rw [H.nuOn_self,zero_div,H.nuOn_full,div_self n.ne',Scale.res_zero,Scale.res_one]
   exact le_of_eq (by ring))
 refine ⟨T,b,?_⟩
 unfold g Scale.res' at h
 have e:spanFrac T H=H.nuOn H.a T.b/H.nu-H.nuOn H.a T.a/H.nu:=by
   rw [spanFrac,← b.1.nuOn,← H.nuOn_add H.a T.a T.b]
   ring
 rw [e,Scale.res_sub (m _) (m _)]
 linarith only [h]
lemma Barlet.reprint {H':Slot}(b:Barlet T H) (i:H.I=H'.I) :
   ∃T',Barlet T' H'∧T.I=T'.I:=by
 have le:=((Slot.le_def ..).mp b.1.le).1
 rw [i] at le
 let K:=Slot.mk T.I H'.t H'.t_pos T.b_le
 have j:K.I=T.I:=Slot.I_mk ..
 have t:K.t=H'.t:=Slot.t_mk ..
 rw [← j,HB.subset] at le
 exact ⟨K,⟨⟨le.1,le.2,t⟩,
   (show K.ell=T.ell from congrArg HB.ell j) ▸ b.2⟩,j.symm⟩
lemma spanFrac_eq {T' H':Slot}(b:T.RadSub H) (b':T'.RadSub H')
   (i:H.I=H'.I) (t:T.I=T'.I) :
   spanFrac T H=spanFrac T' H':=by
 simp only [spanFrac,Slot.nu,Slot.a,Slot.b,i,t,b.t,b'.t]
 rw [mul_div_mul_left _ _ H.t_pos.ne',mul_div_mul_left _ _ H'.t_pos.ne']
end Pas
end
end
section
section
namespace Leaf
open NSA NSA.Pin21
def HProb (P:Obj):Obj:=obj (ad start P) (by rintro ⟨_,P⟩;exact Prob P)
def HChannel (P:Obj.{0}):Obj:=obj (ad start P) (by rintro ⟨_,P⟩;exact Channel P)
namespace HChannel
variable {P Q:Obj.{0}}
def out (K:HChannel P):Obj:=obj (ad (ad start P) K) (by rintro ⟨⟨_,P⟩,K⟩;exact K.Out)
instance (K:HChannel P):fT (out K):=by refine (ask (ad (ad start P) K) _).use ?_;rintro ⟨⟨_,P⟩,K⟩;infer_instance
def k (K:HChannel P) (p:P):HProb (out K):=by
 refine (im (ad (ad (ad start P) K) p) _).pick ?_;rintro ⟨⟨⟨_,P⟩,K⟩,p⟩;exact K.k p
def delta [f:fT Q] (x:Arr P Q):HChannel P :=
 by
 refine (holdIm ((ask (ad (ad (ad start P) Q) x) (fT Q)).keep f) _).pick ?_;rintro ⟨⟨⟨⟨_,P⟩,Q⟩,x⟩,f⟩;letI:=f;exact Channel.delta x
def pull (K:HChannel P) (f:Arr Q P):HChannel Q:=by
 refine (im (ad (ad (ad (ad start P) Q) K) f) _).pick ?_;rintro ⟨⟨⟨⟨_,P⟩,Q⟩,K⟩,f⟩;exact K.pull f
def prod (K L:HChannel P):HChannel P:=by
 refine (im (ad (ad (ad start P) K) L) _).pick ?_;rintro ⟨⟨⟨_,P⟩,K⟩,L⟩;exact K.prod L
end HChannel
end Leaf
end
end
section
section
namespace WPrism
open NumberField
variable {K:Type}[Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p}{J:ℤ}(P:WPrism v J)
variable {R:Type}[CommRing R] {M N:Type}
 [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
 {X Y Z:Submodule R M}
def Linked (X Y:Submodule R M):Prop:=rix X Y≠0∧rix Y X≠0
lemma Linked.refl (X:Submodule R M):Linked X X:=by
 simp [Linked,rix_of_le]
lemma Linked.symm (h:Linked X Y):Linked Y X:=⟨h.2,h.1⟩
lemma Linked.trans (h:Linked X Y) (k:Linked Y Z):Linked X Z :=
 ⟨rix_ne_zero_trans h.1 k.1,rix_ne_zero_trans k.2 h.2⟩
lemma linked_of_le (h:X≤ Y) (k:rix X Y≠0):Linked X Y :=
 ⟨k,rix_of_le h ▸ one_ne_zero⟩
lemma Linked.sub {A B:Submodule R M}(h:Linked X Y) (xa:X≤ A) (ay:A≤ Y)
   (xb:X≤ B) (by':B≤ Y):Linked A B :=
 ⟨rix_ne_zero h.1 xa by',rix_ne_zero h.1 xb ay⟩
lemma Linked.map (h:Linked X Y) (f:M→ₗ[R] N) (hf:Function.Injective f) :
   Linked (X.map f) (Y.map f):=by
 simpa only [Linked,rix_map f hf]
lemma Linked.sup (h:Linked X Y):Linked X (X⊔Y):=by
 apply linked_of_le le_sup_left
 rw [rix_sup]
 exact h.1
def factor:ℝ:=P.μ/Real.log P.q
lemma log_q_pos:0< Real.log P.q:=Real.log_pos (by exact_mod_cast P.q_gt)
lemma factor_pos:0< P.factor:=div_pos P.μ_pos P.log_q_pos
def len (X Y:Submodule R M):=Real.log (rix X Y)*P.factor
lemma len_nonneg (X Y:Submodule R M):0≤ P.len X Y:=by
 refine mul_nonneg ?_ P.factor_pos.le
 rcases Nat.eq_zero_or_pos (rix X Y) with h|h
 · simp [h]
 · exact Real.log_nonneg (by exact_mod_cast h)
lemma len_zero (h:Y≤ X):P.len X Y=0:=by simp [len,rix_of_le h]
lemma len_pow {n:ℕ}(h:rix X Y=P.q^n):P.len X Y=n*P.μ:=by
 rw [len,h,Nat.cast_pow,Real.log_pow,factor,mul_assoc,mul_div_cancel₀ _ P.log_q_pos.ne']
lemma len_add (k:rix X Z≠0) (h:X≤ Y) (i:Y≤ Z) :
   P.len X Y+P.len Y Z=P.len X Z:=by
 rw [← rix_mul h i,mul_ne_zero_iff] at k
 unfold len
 rw [← rix_mul h i,Nat.cast_mul,Real.log_mul (by exact_mod_cast k.1)
   (by exact_mod_cast k.2),add_mul]
lemma len_le {A B:Submodule R M}(k:rix X Y≠0) (a:X≤ A) (b:B≤ Y) :
   P.len A B≤ P.len X Y :=
 mul_le_mul_of_nonneg_right (Real.log_le_log
   (by exact_mod_cast Nat.pos_of_ne_zero (rix_ne_zero k a b))
   (by exact_mod_cast rix_le k a b)) P.factor_pos.le
lemma len_lanes (ι:Type) [Finite ι] (X Y:Submodule R M) :
   P.len (lanes ι X) (lanes ι Y)=Nat.card ι*P.len X Y:=by
 rw [len,rix_lanes,Nat.cast_pow,Real.log_pow,mul_assoc,len]
def gap (X Y:Submodule R M):=P.len X Y-P.len Y X
lemma gap_eq (h:X≤ Y):P.gap X Y=P.len X Y:=by
 simp [gap,P.len_zero h]
lemma gap_symm (X Y:Submodule R M):P.gap X Y=-P.gap Y X:=by simp [gap]
lemma gap_self (X:Submodule R M):P.gap X X=0:=sub_self _
lemma gap_map (f:M→ₗ[R] N) (hf:Function.Injective f) (X Y:Submodule R M) :
   P.gap (X.map f) (Y.map f)=P.gap X Y:=by simp [gap,len,rix_map f hf]
lemma gap_common (h:rix X Z≠0) (k:rix Y Z≠0) (xz:X≤ Z) (yz:Y≤ Z) :
   P.gap X Y=P.len X Z-P.len Y Z:=by
 have e:X⊔Y≤ Z:=sup_le xz yz
 rw [gap,← P.len_add h le_sup_left e,← P.len_add k le_sup_right e,add_sub_add_right_eq_sub]
 simp only [len,rix_sup]
 rw [sup_comm,rix_sup]
lemma gap_add (h:Linked X Y) (k:Linked Y Z) :
   P.gap X Y+P.gap Y Z=P.gap X Z:=by
 let U:=X⊔Y⊔Z
 have x:X≤ U:=le_sup_of_le_left le_sup_left
 have y:Y≤ U:=le_sup_of_le_left le_sup_right
 have z:Z≤ U:=le_sup_right
 have l:Linked X U:=h.sup.trans ((h.sup.symm.trans h).trans k).sup
 have m:Linked Y U:=h.symm.trans l
 have n:Linked Z U:=k.symm.trans m
 rw [P.gap_common l.1 m.1 x y,P.gap_common m.1 n.1 y z,P.gap_common l.1 n.1 x z]
 ring
end WPrism
end
end
section
section
namespace Sharp
open Spectrum Set Scene
open scoped RealInnerProductSpace
variable {S:Scene}{F G:Frame S}{K:Type}{A:Type*}[CommRing K] [CommRing A] [Algebra K A]
structure Normal (S:Scene) where
 f:Frame S
 v:f.M
 ne:v≠0
namespace Normal
instance:Neg (Normal S):=⟨fun n=>⟨_,-n.v,neg_ne_zero.mpr n.ne⟩⟩
lemma neg_def (n:Normal S):-n=⟨_,-n.v,neg_ne_zero.mpr n.ne⟩:=rfl
instance:InvolutiveNeg (Normal S) where
 neg_neg n:=by simp [neg_def]
def site (n:Normal S):=n.f.site n.v
def Same (n m:Normal S):=n.site=m.site∧(-n).site=(-m).site
lemma Same.symm {n m:Normal S}(h:Same n m):Same m n :=
 ⟨h.1.symm,h.2.symm⟩
lemma Same.neg {n m:Normal S}(h:Same n m):Same (-n) (-m) :=
 ⟨h.2,by simpa only [neg_neg] using h.1⟩
def horiz (F:Frame S):Normal S :=
 ⟨F,F.H,fun e=> one_ne_zero (α:=ℝ) (congrArg (·.fst) e)⟩
lemma horiz_same (F G:Frame S):Same (horiz F) (horiz G):=by
 constructor <;>
   simp [neg_def,site,horiz,Frame.site,Apt.site,Frame.H,Scene.up]
lemma inner_xy (r:ℝ) (x:F.E) (k:F.M) :
   ⟪xy r x,k⟫=r*k.fst+⟪x,k.snd⟫:=by
 rw [WithLp.prod_inner_apply]
 simp [mul_comm]
lemma inner_horiz (k:F.M):⟪F.H,k⟫=k.fst:=by
 simpa only [one_mul,inner_zero_left,add_zero] using! inner_xy 1 0 k
variable (p:Action S K A)
def cut (n:Normal S) (p:Action S K A) (c:ℝ):=p.e n.f (half n.v c)
lemma valid (n:Normal S){c:ℝ}(hc:c≠0) :
   IsCut univ n.v c :=
 ⟨.univ,n.ne,fun _=> hc⟩
lemma split (n:Normal S){c:ℝ}(hc:c≠0) (x:A) :
   n.cut p c x+(-n).cut p (-c) x=x:=by
 simpa only [univ_inter,p.univ] using! p.cut _ (n.valid hc) x
lemma Same.cut_eq {n m:Normal S}(h:Same n m){c:ℝ}(hc:c≠0) :
   n.cut p c=m.cut p c:=by
 apply LinearMap.ext
 intro x
 simpa only [univ_inter] using!
   p.cross_eq (.cut .univ (n.valid hc) (m.valid hc) h.1 (fun _=> h.2)) x
lemma comm (n m:Normal S) (e:n.f=m.f){c d:ℝ}(hc:c≠0) (hd:d≠0) :
   Function.Commute (n.cut p c) (m.cut p d):=by
 cases n;cases m;cases e
 intro x
 unfold cut
 rw [p.inter _ (isCell_half _ hc) (isCell_half _ hd),
   p.inter _ (isCell_half _ hd) (isCell_half _ hc),inter_comm]
end Normal
structure Below (n:Normal S) (p:Action S K A) (c:ℝ) (x:A):Prop where
 ne:c≠0
 eq:n.cut p c x=x
variable {p:Action S K A}{n m:Normal S}{c d:ℝ}{x y:A}
lemma Normal.below (n:Normal S) (p:Action S K A) (hc:c≠0) (x:A) :
   Below n p c (n.cut p c x) :=
 ⟨hc,p.idempotent _ (isCell_half _ hc) x⟩
namespace Below
lemma map (h:Below n p c x) (f:A→ A) (hf:Function.Commute (n.cut p c) f) :
   Below n p c (f x) :=
 ⟨h.ne,by rw [hf x,h.eq]⟩
lemma cross (h:Below n p c x) (e:n.site=m.site):Below m p c x:=by
 have t:=Tandem.cut (both:=false) .univ (n.valid h.ne) (m.valid h.ne) e (by simp)
 simp only [univ_inter] at t
 exact ⟨h.ne,p.cross t h.eq⟩
lemma mono (h:Below n p c x) (hc:c≤ d) (hd:d≠0):Below n p d x:=by
 refine ⟨hd,?_⟩
 rw [← h.eq]
 unfold Normal.cut
 rw [p.inter _ (isCell_half _ hd) (isCell_half _ h.ne),
   inter_eq_right.mpr ?_]
 exact fun _ a=> lt_of_lt_of_le a hc
lemma zero_cut (h:Below n p c x):(-n).cut p (-c) x=0:=by
 simpa only [h.eq,add_eq_left] using n.split p h.ne x
lemma zero (h:Below n p c x) (h':Below (-n) p d x) (e:c+d≤0):x=0 :=
 (h'.mono (show d≤-c by linarith only [e]) (neg_ne_zero.mpr h.ne)).eq.symm.trans h.zero_cut
lemma mul (h:Below n p c x) (g:Below n p d y){b:ℝ}(hb:c+d≤ b) (h0:b≠0) :
   Below n p b (x*y):=by
 refine ⟨h0,p.mul _ (isCell_half _ h.ne) (isCell_half _ g.ne) (isCell_half _ h0) ?_ h.eq g.eq⟩
 rintro _ ⟨k,hk,j,hj,rfl⟩
 simp only [mem_half,inner_add_right] at hk hj ⊢
 exact (add_lt_add hk hj).trans_le hb
lemma mix {v w z:F.M}{hv:v≠0}{hw:w≠0}{hz:z≠0}
   (h:Below ⟨F,v,hv⟩ p c x) (g:Below ⟨F,w,hw⟩ p d x){b:ℝ}(hb:b≠0)
   (hm:∀k,⟪v,k⟫ < c→⟪w,k⟫ < d→⟪z,k⟫ < b) :
   Below ⟨F,z,hz⟩ p b x:=by
 have h₁:=isCell_half v h.ne
 have h₂:=isCell_half w g.ne
 have e:p.e F (half v c∩half w d) x=x :=
   (p.inter F h₁ h₂ x).symm.trans ((congrArg _ g.eq).trans h.eq)
 refine ⟨hb,?_⟩
 change p.e F (half z b) x=x
 rw [← e,p.inter F (isCell_half _ hb) (h₁.inter h₂),inter_eq_right.mpr ?_]
 exact fun k hk=> hm k hk.1 hk.2
end Below
def Ceiling (n:Normal S) (p:Action S K A) (c:ℝ) (x:A) :=
 ∀⦃d:ℝ⦄,c< d→ d≠0→ Below n p d x
lemma Below.closure (h:Below n p c x):Ceiling n p c x :=
 fun _ hd=> h.mono hd.le
lemma nonzero_between (h:c< d):∃t,c< t∧t< d∧t≠0:=by
 obtain ⟨t,ht,h'⟩:=exists_between h
 by_cases e:t=0
 · obtain ⟨s,hs,hs'⟩:=exists_between h'
   exact ⟨s,ht.trans hs,hs',ne_of_gt (e ▸ hs:0< s)⟩
 exact ⟨t,ht,h',e⟩
namespace Ceiling
lemma mono (h:Ceiling n p c x) (hc:c≤ d):Ceiling n p d x :=
 fun _ h'=> h (hc.trans_lt h')
lemma zero (h:Ceiling n p c x) (g:Ceiling (-n) p d x) (e:c+d<0):x=0:=by
 obtain ⟨t,h₁,h₂,ht⟩:=nonzero_between (show c < -d by linarith only [e])
 exact (h h₁ ht).zero (g (show d < -t by linarith only [h₂]) (neg_ne_zero.mpr ht)) (le_of_eq (add_neg_cancel t))
lemma one:Ceiling n p 0 1 :=
 fun _ hd hd0=>⟨hd0,p.one _ (isCell_half _ hd0) (by rw [mem_half,inner_zero_right];exact hd)⟩
lemma cross (h:Ceiling n p c x) (e:n.site=m.site):Ceiling m p c x :=
 fun _ h' h0=>(h h' h0).cross e
lemma mul (h:Ceiling n p c x) (g:Ceiling n p d y):Ceiling n p (c+d) (x*y):=by
 intro b hb hb'
 obtain ⟨t,ht,ht',h0⟩:=nonzero_between (show c< b-d from lt_sub_iff_add_lt.mpr hb)
 obtain ⟨s,hs,hs',h0'⟩:=nonzero_between (show d< b-t by linarith only [ht'])
 exact (h ht h0).mul (g hs h0') (by linarith only [hs']) hb'
lemma mix {v w z:F.M}{hv:v≠0}{hw:w≠0}{hz:z≠0}
   (h:Ceiling ⟨F,v,hv⟩ p c x) (g:Ceiling ⟨F,w,hw⟩ p d x)
   {t:ℝ}(ht:0≤ t) (m:∀k,⟪z,k⟫=⟪v,k⟫+t*⟪w,k⟫) :
   Ceiling ⟨F,z,hz⟩ p (c+t*d) x:=by
 intro b hb hb'
 obtain ⟨a,ha,ha',ha0⟩:=nonzero_between (show c< b-t*d from lt_sub_iff_add_lt.mpr hb)
 obtain ⟨s,hs,hs',hs0⟩ :=
   nonzero_between (show d<(b-a+d)/(t+1) by
     apply (lt_div_iff₀ (by linarith only [ht]:0< t+1)).mpr
     linarith only [ha'])
 exact (h ha ha0).mix (g hs hs0) hb' (by
   intro k hv hw
   rw [m]
   have hst:=(lt_div_iff₀ (by linarith only [ht]:0< t+1)).mp hs'
   linarith only [hv,hs,hst,mul_le_mul_of_nonneg_left hw.le ht])
end Ceiling
def hdir (S:Scene):Normal S:=.horiz Classical.ofNonempty
lemma hdir_same (F:Frame S):(hdir S).Same (.horiz F):=Normal.horiz_same _ _
namespace Normal
lemma comm_cell (n:Normal S) (e:n.f=F){U:Set F.M}(hu:IsCell U) (hc:c≠0) :
   Function.Commute (n.cut p c) (p.e F U):=by
 subst F
 intro x
 unfold cut
 rw [p.inter _ (isCell_half _ hc) hu,p.inter _ hu (isCell_half _ hc),inter_comm]
lemma Same.refl (n:Normal S):Same n n:=⟨rfl,rfl⟩
def Compatible (n m:Normal S):Prop :=
 ∃a b,n.Same a∧m.Same b∧a.f=b.f
lemma Compatible.comm (h:Compatible n m) (hc:c≠0) (hd:d≠0) :
   Function.Commute (n.cut p c) (m.cut p d):=by
 obtain ⟨a,b,e,g,eq⟩:=h
 rw [e.cut_eq _ hc,g.cut_eq _ hd]
 exact a.comm _ b eq hc hd
lemma Compatible.symm (h:Compatible n m):Compatible m n:=by
 obtain ⟨a,b,e,g,eq⟩:=h
 exact ⟨b,a,g,e,eq.symm⟩
def Horizontal (n:Normal S):=n=hdir S∨n=- hdir S
lemma Horizontal.same (h:Horizontal n) (F:Frame S):∃a,n.Same a∧a.f=F:=by
 rcases h with rfl|rfl
 · exact ⟨_,hdir_same F,rfl⟩
 · exact ⟨_,(hdir_same F).neg,rfl⟩
lemma Horizontal.compat (h:Horizontal n) (m:Normal S):Compatible n m:=by
 obtain ⟨a,e,eq⟩:=h.same m.f
 exact ⟨a,m,e,.refl m,eq⟩
lemma Horizontal.comm (h:Horizontal n){U:Set F.M}(hu:IsCell U) (hc:c≠0) :
   Function.Commute (n.cut p c) (p.e F U):=by
 obtain ⟨a,e,eq⟩:=h.same F
 rw [e.cut_eq _ hc]
 exact a.comm_cell eq hu hc
lemma horiz_pos:(hdir S).Horizontal:=Or.inl rfl
lemma horiz_neg:(-hdir S).Horizontal:=Or.inr rfl
end Normal
structure Line where
 axis:Axis
 fst:Fin 3
 snd:Fin 3
 ne:fst≠snd
deriving DecidableEq
namespace Line
instance:Finite Line :=
 Finite.of_injective (fun l=>(l.axis,l.fst,l.snd))
   (by rintro ⟨i,r,s,h⟩ ⟨j,t,u,g⟩ e;cases e;rfl)
instance:InvolutiveNeg Line where
 neg l:=⟨l.axis,l.snd,l.fst,l.ne.symm⟩
 neg_neg _:=rfl
variable (l:Line)
@[simp] lemma neg_axis:(-l).axis=l.axis:=rfl
@[simp] lemma neg_fst:(-l).fst=l.snd:=rfl
@[simp] lemma neg_snd:(-l).snd=l.fst:=rfl
def base (i:Axis):Line:=⟨i,0,1,by decide⟩
@[simp] lemma axis_base (i:Axis):(base i).axis=i:=rfl
def Fork (l m:Line):=l.axis=m.axis∧l.fst=m.fst
def Compatible (l m:Line):=l=m∨l=-m∨l.axis≠m.axis
namespace Compatible
variable {l m:Line}
lemma symm (h:l.Compatible m):m.Compatible l:=by
 rcases h with rfl|rfl|h
 · exact Or.inl rfl
 · exact Or.inr (Or.inl (neg_neg _).symm)
 · exact Or.inr (Or.inr h.symm)
lemma neg (h:l.Compatible m):(-l).Compatible m:=by
 rcases h with rfl|rfl|h
 · exact Or.inr (Or.inl rfl)
 · exact Or.inl (neg_neg _)
 · exact Or.inr (Or.inr h)
lemma refl (l:Line):l.Compatible l:=Or.inl rfl
lemma diff (h:l.axis≠m.axis):l.Compatible m:=Or.inr (Or.inr h)
end Compatible
variable (T:Tripods S)
def apt:=(T.line l.axis _ _ l.ne).choose
def frame:=Frame.ofApt (l.apt T)
def wrap (F:Frame S) (x:F.E) (hx:x≠0) (c:ℝ):Normal S :=
 ⟨F,xy c x,fun e=> hx (congrArg (·.snd) e)⟩
def tilt:=wrap (l.frame T) (1:ℝ) (show (1:ℝ)≠0 from one_ne_zero)
lemma site_wrap (x:F.E) (hx:x≠0) :
   (wrap F x hx c).site=(c,F.apt.y x):=rfl
lemma site_neg_wrap (x:F.E) (hx:x≠0) :
   (-wrap F x hx c).site=(-c,F.apt.y (-x)):=rfl
lemma site:(l.tilt T c).site=(c,T.ray l.axis l.fst) :=
 Prod.ext rfl (T.line l.axis _ _ l.ne).choose_spec.1
lemma site_neg:(-(l.tilt T c)).site=(-c,T.ray l.axis l.snd) :=
 Prod.ext rfl (T.line l.axis _ _ l.ne).choose_spec.2
lemma tilt_flip (c:ℝ):((-l).tilt T c).Same (-l.tilt T (-c)):=by
 simp [Normal.Same,site_neg,site]
lemma flip (c:ℝ):((-l).tilt T (-c)).Same (-l.tilt T c):=by
 simpa using tilt_flip l T (-c)
variable {l r:Line}
lemma Fork.site (h:l.Fork r) (c:ℝ):(l.tilt T c).site=(r.tilt T c).site:=by
 rw [Line.site,Line.site,h.1,h.2]
lemma staffed (x:F.E) (hx:x≠0) (h:F.apt.y x=T.ray l.axis l.fst)
   (g:F.apt.y (-x)=T.ray l.axis l.snd) (c:ℝ) :
   (l.tilt T c).Same (wrap F x hx c):=by
 simp [Normal.Same,site,site_neg,site_wrap,site_neg_wrap,h,g]
lemma Compatible.tilt (e:l.Compatible r) (c d:ℝ) :
   (l.tilt T c).Compatible (r.tilt T d):=by
 rcases e with rfl|rfl|h
 · exact ⟨_,_,.refl _,.refl _,rfl⟩
 · exact ⟨_,_,r.tilt_flip T c,.refl _,rfl⟩
 obtain ⟨F,x,y,hx,hy,x1,x2,y1,y2⟩:=T.pair _ _ h _ _ _ _ l.ne r.ne
 exact ⟨_,_,staffed T x hx x1 x2 _,staffed T y hy y1 y2 _,rfl⟩
end Line
lemma Ceiling.tilt {T:Tripods S}{l:Line}{b t:ℝ}
   (h:Ceiling (l.tilt T c) p b x)
   (up:Ceiling (hdir S) p t x) (lo:Ceiling (-hdir S) p (-t) x) (d:ℝ) :
   Ceiling (l.tilt T d) p (b+(d-c)*t) x:=by
 let F:=l.frame T
 let u:F.E:=(1:ℝ)
 let w:ℝ→ F.M:=fun a=> xy a u
 have ne (a:ℝ):w a≠0:=(l.tilt T a).ne
 have hh:Ceiling ⟨F,w c,ne c⟩ p b x:=h
 rcases le_total c d with e|e
 · exact hh.mix (up.cross (hdir_same F).1) (sub_nonneg.mpr e) (by
     intro k
     change ⟪xy d u,k⟫=⟪xy c u,k⟫+_*⟪F.H,k⟫
     rw [Normal.inner_xy,Normal.inner_xy,Normal.inner_horiz]
     ring)
 rw [show (d-c)*t=(c-d)*(-t) by ring]
 exact hh.mix (lo.cross (hdir_same F).2) (sub_nonneg.mpr e) (by
   intro k
   change ⟪xy d u,k⟫=⟪xy c u,k⟫+_*⟪-F.H,k⟫
   rw [Normal.inner_xy,Normal.inner_xy,inner_neg_left,Normal.inner_horiz]
   ring)
end Sharp
end
end
section
section
section
open NumberField Set
open scoped RealInnerProductSpace
variable {S:Scene}{K α:Type}[Field K]
namespace Sensor
def tent (z:Sensor K α) (h r:ℝ):ℝ :=
 min ((z.plus-h)*r-z.band.a*z.size)
     ((z.minus-h)*r+z.band.b*z.size)
def lo (z:Sensor K α) (h:ℝ):=z.band.a*z.size/(z.plus-h)
def hi (z:Sensor K α) (h:ℝ):=z.band.b*z.size/(h-z.minus)
end Sensor
namespace Spectrum
namespace Frame
variable (F:Frame S)
def slab (b:Band):Set F.M:={k | k.fst∈ Ioo b.a b.b}
@[simp] lemma mem_slab (b:Band) (k:F.M) :
   k∈ F.slab b↔k.fst∈ Ioo b.a b.b:=Iff.rfl
@[simp] lemma inner_H (x:F.M):⟪F.H,x⟫=x.fst:=by
 simp [WithLp.prod_inner_apply,H,Scene.up]
lemma slab_eq (b:Band):F.slab b=half (-F.H) (-b.a)∩half F.H b.b:=by
 ext k;rw [mem_slab,mem_Ioo,mem_inter_iff,mem_half,mem_half,
   inner_neg_left,inner_H,neg_lt_neg_iff]
lemma H_ne_zero:F.H≠0 :=
 fun h=>(show (1:ℝ)≠0 from one_ne_zero) (congr_arg WithLp.fst h)
lemma site_H:F.site F.H=S.core 1:=F.apt.site_xy_zero 1
lemma site_neg_H:F.site (-F.H)=S.core (-1):=by
 convert F.apt.site_xy_zero (-1) using 2
 simp [H,Scene.up,Scene.xy,← WithLp.toLp_neg]
lemma slab_tandem (G:Frame S) (b:Band):Tandem true F G (F.slab b) (G.slab b):=by
 have c (F:Frame S):IsCut univ (-F.H) (-b.a) :=
   ⟨.univ,neg_ne_zero.mpr F.H_ne_zero,fun _=> neg_ne_zero.mpr b.pos.ne'⟩
 have d (F:Frame S):IsCut (univ∩half (-F.H) (-b.a)) F.H b.b :=
   ⟨(c F).left,F.H_ne_zero,fun _=> b.pos'.ne'⟩
 simpa only [slab_eq,univ_inter] using
   ((Tandem.univ (both:=true)).cut (c F) (c G) (by rw [site_neg_H,site_neg_H])
     (by intro;rw [neg_neg,neg_neg,site_H,site_H])).cut (d F) (d G)
       (by rw [site_H,site_H]) (by intro;rw [site_neg_H,site_neg_H])
lemma slab_cell (b:Band):IsCell (F.slab b) :=
 (slab_tandem F F b).cell
structure Window (U:Set F.M):Prop where
 cell:IsCell U
 bounded:∃b,U⊆ F.slab b
lemma slab_window (b:Band):F.Window (F.slab b) :=
 ⟨F.slab_cell b,b,subset_rfl⟩
open Momentum MeasureTheory
def mass (U:Set F.M):=(Λ F.M).real U
def moment (U:Set F.M):=∫ k in U,k.fst ∂(Λ F.M)
end Frame
variable {L:Type}
structure ATest (S:Scene) (L:Type) (α:Type) where
 F:Frame S
 U:Set F.M
 window:F.Window U
 center:ℝ
 word:Word S L α
 h:ℝ
 d:ℝ
def Meets
   (N:Word S L α→ℝ) (w:Word S L α) (F:Frame S)
   (U:Set F.M) (g:ℝ→ℝ):Prop :=
 ∀(V:Set F.M),V⊆ U→∀(h:IsCell V) (b:ℝ),(∀k∈ V,b≤ g k.fst)→
   N (w.cut F V h)≤ Real.exp (-b)
namespace ATest
def Held (t:ATest S L α) (c:Config S K α) :=
 t.word.All (c.Holds (S.core t.center))
def shift (a:ℝ) (t:ATest S L α):ATest S L α :=
 { t with center:=t.center+a }
def pull {β:Type}(f:β→α) (t:ATest S L α):ATest S L β :=
 { t with word:=t.word.map f }
inductive Mix (t:ℝ):Multiset (ATest S L α)→ Multiset (ATest S L α)→
   Multiset (ATest S L α)→ Prop where
 | refl (x):Mix t x x x
 | add {x y z x' y' z'}:Mix t x y z→ Mix t x' y' z'→
     Mix t (x+x') (y+y') (z+z')
 | test {F U W c w h₀ h₁ d₀ d₁} :
     Mix t {⟨F,U,W,c,w,h₀,d₀⟩} {⟨F,U,W,c,w,h₁,d₁⟩}
       {⟨F,U,W,c,w,(1-t)*h₀+t*h₁,(1-t)*d₀+t*d₁⟩}
end ATest
structure Valid (c:Config S K α) (ts:Multiset (ATest S L α)):Prop where
 config:c.Valid
 held:∀t∈ ts,t.Held c
end Spectrum
end
end
end
section
section
namespace W
open Filter Topology Real
variable {p:Nat.Primes}{A:Type*}[NormedCommRing A] [WBase A]
 [NormedAlgebra (Cp p) A]
lemma head_congr {x y:W p A}(h:((p.val:W p A)) ∣ x-y):head x=head y :=
 head_eq (head_teich y) ((sub_add_sub_cancel x y (head y)) ▸ dvd_add h (head_dvd y))
lemma head_scalar (t:Ainf p):head (scalar A t)=scalar A (head t) :=
 head_eq (head_teich t).scalar (by simpa using map_dvd (scalar A) (head_dvd t))
lemma ghost_head_unit (t:Ainf p) (i) :
   ‖ghost i t‖=1↔‖ghost i (head t)‖=1:=by
 have d:=lt_of_le_of_lt (ghost_head_le t i) (inv_lt_one_of_one_lt₀ (q_gt p))
 constructor
 · intro h
   by_contra! h'
   have:=IsUltrametricDist.norm_add_le_max (ghost i t-ghost i (head t)) (ghost i (head t))
   rw [sub_add_cancel,h] at this
   exact lt_irrefl _ (this.trans_lt (max_lt d ((norm_ghost_le ..).lt_of_ne h')))
 · intro h
   by_contra! h'
   rw [norm_sub_rev] at d
   have:=IsUltrametricDist.norm_add_le_max (ghost i (head t)-ghost i t) (ghost i t)
   rw [sub_add_cancel,h] at this
   exact lt_irrefl _ (this.trans_lt (max_lt d ((norm_ghost_le ..).lt_of_ne h')))
private lemma unit_ghost_zero (t:Ainf p) (h:‖ghost 0 t‖=1):IsUnit t:=by
 rw [ghost_head_unit] at h
 obtain ⟨y,_,e⟩:=teich_div (head_teich t) (x:=(1:Ainf p)) .one (by simp [h])
 rw [scalar_self] at e
 have u:IsUnit (t*y):=by
   have h':t*y=1+(t-head t)*y:=by rw [e];ring
   rw [h']
   exact unit_one_add (dvd_mul_of_dvd_left (head_dvd _) _)
 exact isUnit_of_mul_isUnit_left u
lemma unit_ghost (t:Ainf p) (i):IsUnit t↔‖ghost i t‖=1:=by
 constructor
 · intro h
   obtain ⟨y,e⟩:=isUnit_iff_exists_inv.mp h
   refine le_antisymm (norm_ghost_le _ _) ?_
   calc
     _=‖ghost i t‖*‖ghost i y‖:=by rw [← norm_mul,← map_mul,e,map_one,norm_one]
     _≤_:=mul_le_of_le_one_right (norm_nonneg _) (norm_ghost_le ..)
 · intro h
   simpa using (unit_ghost_zero (phi i t) (by simpa)).map (phi i).symm
lemma scalar_cancel_p (t:Ainf p) (ht:head t≠0) (x:W p A)
   (n:ℕ) (h:((p.val:W p A))^n ∣ scalar A t*x):((p.val:W p A))^n ∣ x:=by
 induction n generalizing x with
 | zero=> simp
 | succ n ih=>
   have hx:=head_eq_zero.mpr ((dvd_pow_self _ n.succ_ne_zero).trans h)
   rw [head_mul,head_scalar] at hx
   have hxg:=congrArg (ghost 0) hx
   rw [map_mul,ghost_scalar,map_zero] at hxg
   have hu:IsUnit (ghost 0 (head t)) :=
     isUnit_iff_ne_zero.mpr (fun h=> ht ((head_teich _).eq_zero_of_ghost 0 h))
   obtain ⟨y,rfl⟩:=head_eq_zero.mp ((head_teich x).eq_zero_of_ghost 0
     ((hu.map (algebraMap _ A)).mul_right_inj.mp (by rw [hxg,mul_zero])))
   obtain ⟨z,e⟩:=h
   rw [mul_left_comm,pow_succ',mul_assoc] at e
   rw [pow_succ']
   exact mul_dvd_mul_left _ (ih y ⟨z,regular.left e⟩)
lemma scalar_regular_head (t:Ainf p) (ht:head t≠0):IsRegular (scalar A t):=by
 rw [Commute.isRegular_iff (Commute.all _)]
 intro x y h
 apply sub_eq_zero.mp
 beta_reduce at h
 exact separated _ fun n=> scalar_cancel_p t ht _ _ (by simp [mul_sub,h])
private lemma peel (t:Ainf p) (ht:ghost 0 t=0)
   (hne:((p.val:ℝ))⁻¹≤‖ghost 0 (head t)‖)
   (x:W p A) (hx:ghost 0 x=0) :
   ∃y z,ghost 0 z=0∧x=scalar A t*y+((p.val:W p A))*z:=by
 have h:‖ghost 0 (head x)‖≤((p.val:ℝ))⁻¹:=by simpa [hx] using ghost_head_le x 0
 obtain ⟨y,_,he⟩:=teich_div (head_teich t) (head_teich x) (h.trans hne)
 have d:((p.val:W p A)) ∣ scalar A (head t)-scalar A t:=by
   rw [← map_sub,← map_natCast (scalar A)]
   exact map_dvd _ (dvd_sub_comm.mpr (head_dvd _))
 obtain ⟨z,hz⟩:((p.val:W p A)) ∣ x-scalar A t*y:=by
   rw [← sub_add_sub_cancel _ (head x)]
   apply dvd_add (head_dvd _)
   rw [he,← sub_mul]
   exact dvd_mul_of_dvd_left d _
 refine ⟨y,z,?_,sub_eq_iff_eq_add'.mp hz⟩
 apply (p_unit_alg p A).mul_right_inj.mp
 simpa [hx,ht] using congrArg (ghost 0) hz.symm
lemma generator_zero (t:Ainf p) (ht:ghost 0 t=0)
   (hne:((p.val:ℝ))⁻¹≤‖ghost 0 (head t)‖)
   (x:W p A) :
   scalar A t ∣ x↔ghost 0 x=0:=by
 constructor
 · rintro ⟨y,rfl⟩;simp [ht]
 intro hx
 have hn:head t≠0:=by
   intro e
   simp [e] at hne
   exact p.prop.ne_zero hne
 have approx (n:ℕ):∃y,((p.val:W p A))^n ∣ x-scalar A t*y:=by
   induction n generalizing x with
   | zero=> exact ⟨0,by simp⟩
   | succ n ih=>
     obtain ⟨y,z,hz,rfl⟩:=peel t ht hne x hx
     obtain ⟨w,a,ha⟩:=ih z hz
     exact ⟨y+((p.val:W p A))*w,a,by rw [pow_succ];linear_combination ((p.val:W p A))*ha⟩
 choose f hf using approx
 obtain ⟨y,hy⟩:=complete f (by
   intro n
   apply scalar_cancel_p t hn
   rw [mul_sub]
   simpa using dvd_sub (hf n) ((pow_dvd_pow ((p.val:W p A)) n.le_succ).trans (hf (n+1))))
 refine ⟨y,sub_eq_zero.mp (separated _ fun n=>?_)⟩
 rw [← sub_add_sub_cancel _ (scalar A t*f n)]
 refine dvd_add (hf n) ?_
 rw [← mul_sub]
 exact dvd_mul_of_dvd_right (dvd_sub_comm.mpr (hy n)) _
lemma generator (j:ℤ) (t:Ainf p) (ht:ghost j t=0)
   (hne:((p.val:ℝ))⁻¹≤‖ghost j (head t)‖)
   (x:W p A) :
   scalar A t ∣ x↔ghost j x=0:=by
 have h:=generator_zero (phi j t) (by simpa) (by simpa) (phi j x)
 rw [← phi_scalar,ghost_phi,zero_add] at h
 rw [← h]
 exact ⟨map_dvd _,fun h'=> by simpa using map_dvd (phi j).symm h'⟩
lemma xi_ghost_zero (p:Nat.Primes):ghost 0 (xi p)=0:=by
 simp [xi,(pflat_spec p).2]
lemma head_neg_xi (p:Nat.Primes):head (-xi p)=pflat p :=
 head_eq (pflat_spec p).1 (by simp [xi])
lemma xi_regular:IsRegular (scalar A (xi p)):=by
 apply scalar_regular_head
 intro h
 have:pflat p=0:=by rwa [← head_neg_xi,head_eq_zero,dvd_neg,← head_eq_zero]
 have h':=(pflat_spec p).2
 rw [this,map_zero] at h'
 exact (p_unit p).ne_zero h'.symm
lemma xi_dvd (x:W p A):scalar A (xi p) ∣ x↔ghost 0 x=0:=by
 rw [← neg_dvd,← map_neg]
 exact generator_zero _ (by simp [xi_ghost_zero])
   (by rw [head_neg_xi,(pflat_spec p).2,cp_norm_p]) x
lemma xi_ghost_ne {j:ℤ}(hj:j≠0):ghost j (xi p)≠0:=by
 obtain ⟨ht,h⟩:=pflat_spec p
 have hh:‖ghost 0 (pflat p)‖=exp (-log ((p.val:ℝ))):=by
   rw [h,cp_norm_p,exp_neg,exp_log (q_pos p)]
 intro he
 rw [xi,map_sub,map_natCast,sub_eq_zero] at he
 have hhj:=ht.ghost_norm hh j
 rw [h,he,hhj,exp_eq_exp,neg_inj] at hh
 have e:((p.val:ℝ))^j=((p.val:ℝ))^(0:ℤ) :=
   mul_right_cancel₀ (log_pos p).ne' (by simpa)
 exact hj ((zpow_right_strictMono₀ (q_gt p)).injective e)
end W
end
end
section
section
namespace Spectrum
open Set
open scoped Pointwise
variable {S:Scene}{p:Nat.Primes}
instance (M:Model S (Cp p)):WBase M.A where
 one_le:=M.unit
 norm_pow x n h:=M.power x n (Nat.pos_of_ne_zero h)
lemma Action.pow_support {K A:Type*}[CommRing K] [CommRing A] [Algebra K A]
   (e:Action S K A) (F:Frame S){U:Set F.M}(h:IsCell U)
   {x}(hx:e.e F U x=x) (n:ℕ) (hn:n≠0) :
   e.e F ((n:ℝ) • U) (x^n)=x^n:=by
 replace hn:1≤ n:=Nat.pos_of_ne_zero hn
 induction n,hn using Nat.le_induction with
 | base=> simpa using hx
 | succ n hn ih=>
   rw [pow_succ,Nat.cast_add,Nat.cast_one]
   have hn':0<(n:ℝ):=by exact_mod_cast hn
   apply e.mul F (h.smul hn') h (h.smul (by positivity)) _ ih hx
   rw [h.convex.add_smul hn'.le zero_le_one,one_smul]
namespace Model
variable (M:Model S (Cp p))
lemma scale_pos (p:Nat.Primes) (j:ℤ):0<(p.val:ℝ)^j :=
 zpow_pos (by exact_mod_cast p.property.pos) _
private def seqAct:Action S (Cp p) (ℤ→ M.A) where
 e F U :=
   { toFun:=fun x j=> M.act.e F (((p.val:ℝ)^j) • U) (x j)
     map_add':=fun _ _=> funext fun _=> map_add _ _ _
     map_smul':=fun _ _=> funext fun _=> map_smul _ _ _ }
 univ F x:=by ext j;simp [smul_set_univ₀ (scale_pos p j).ne',M.act.univ]
 empty F x:=by ext j;simp [M.act.empty]
 cut F _ _ _ h x:=by
   ext j
   have t:=scale_pos p j
   simpa [smul_set_inter₀ t.ne',half_smul _ _ t] using M.act.cut F (h.smul t) (x j)
 inter F _ _ h g x:=by
   ext j
   have t:=scale_pos p j
   simpa [smul_set_inter₀ t.ne'] using M.act.inter F (h.smul t) (g.smul t) (x j)
 one F _ h h₀:=by
   ext j
   have t:=scale_pos p j
   apply M.act.one F (h.smul t)
   rwa [zero_mem_smul_set_iff t.ne']
 one_zero F _ h h₀:=by
   ext j
   have t:=scale_pos p j
   apply M.act.one_zero F (h.smul t)
   rwa [zero_mem_smul_set_iff t.ne']
 mul F _ _ _ h₁ h₂ h₃ h a b ha hb:=by
   ext j
   have t:=scale_pos p j
   apply M.act.mul F (h₁.smul t) (h₂.smul t) (h₃.smul t)
     _ (congrFun ha j) (congrFun hb j)
   rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
   exact ⟨x+y,h ⟨_,hx,_,hy,rfl⟩,smul_add _ _ _⟩
 cross h _ ha:=by
   ext j
   exact M.act.cross (h.smul (scale_pos p j)) (congrFun ha j)
open W
private lemma delta_support (F:Frame S){U:Set F.M}(h:IsCell U)
   {x}(hx:M.seqAct.e F U x=x) :
   M.seqAct.e F U (delta p x)=delta p x:=by
 rw [delta,map_smul,map_sub,hx]
 congr 2
 ext j
 have t:=scale_pos p (j+-1)
 have g:=M.act.pow_support F (h.smul t)
   (show M.act.e F _ (x (j+-1))=_ from congrFun hx (j+-1)) p.val p.property.ne_zero
 have pp:(p.val:ℝ)≠0:=by exact_mod_cast p.property.ne_zero
 have eq:(p.val:ℝ)*(p.val:ℝ)^(j+-1)=(p.val:ℝ)^j:=by
   rw [mul_comm,← zpow_add_one₀ pp]
   simp
 rw [smul_smul,eq] at g
 exact g
private lemma seq_valid (F:Frame S){n}{U:Set F.M}(h:IsCell U)
   {x}(hx:W.Valid p n x):W.Valid p n (M.seqAct.e F U x):=by
 induction n generalizing U x with
 | zero=> simp [W.Valid]
 | succ n ih=>
   have old:W.Valid p n x:=fun i hi=> hx i (Nat.lt_succ_of_lt hi)
   induction h with
   | univ=> rwa [M.seqAct.univ]
   | empty=>
     rw [M.seqAct.empty]
     exact (mem_finiteRing p).mp (finiteRing p _).zero_mem
   | @cut U h u b hu hb cutIH=>
     have H:IsCut U u b:=⟨h,hu,hb⟩
     rw [valid_succ]
     refine ⟨fun j=>(M.contraction F (H.left.smul (scale_pos p j)) (x j)).trans
       (((valid_succ p).mp hx).1 j),?_⟩
     let y:=M.seqAct.e F (U∩half u b) x
     let z:=M.seqAct.e F (U∩half (-u) (-b)) x
     have hv:W.Valid p n (delta p (y+z)):=by
       rw [show y+z=M.seqAct.e F U x from M.seqAct.cut F H x]
       exact ((valid_succ p).mp cutIH).2
     let R:Subring (ℤ→ M.A):=finiteRing p n
     have hy:y∈ R:=(mem_finiteRing p).mpr (ih H.left old)
     have hz:z∈ R:=(mem_finiteRing p).mpr (ih H.flip.left old)
     have v:W.Valid p n (delta p y+delta p z):=by
       rw [← mem_finiteRing]
       rw [← mem_finiteRing,delta_add] at hv
       have c {x y}(h:x-y∈ R) (h':y∈ R):x∈ R:=by
         simpa using R.add_mem h h'
       exact c hv <| (mem_finiteRing p).mpr <| W.Valid.shift p _ <| (mem_finiteRing p).mp <|
         R.sum_mem fun _ _=> R.mul_mem (R.mul_mem (R.pow_mem hy _) (R.pow_mem hz _))
           (natCast_mem _ _)
     have dy:=M.delta_support F H.left (M.seqAct.idempotent F H.left x)
     have dz:=M.delta_support F H.flip.left (M.seqAct.idempotent F H.flip.left x)
     have disj:Disjoint (U∩half u b) (U∩half (-u) (-b)) :=
       disjoint_left.mpr (by simp;exact fun _ _ ht _=> ht.le)
     have g:=ih H.left v
     rw [map_add,dy,M.seqAct.disjoint_range F H.left H.flip.left disj dz,add_zero] at g
     exact g
instance instWA:Algebra (Ainf p) (W p M.A):=(scalar M.A).toAlgebra
lemma algebraMap_apply (r:Ainf p):algebraMap (Ainf p) (W p M.A) r=scalar M.A r:=rfl
open Classical in
private def lift (F:Frame S) (U:Set F.M) :
   W p M.A→ₗ[Ainf p] W p M.A :=
 if h:IsCell U then
 { toFun:=fun x=> W.mk _ fun n=> M.seq_valid F h (valid x n)
   map_add':=by intros;apply seq_inj;simp
   map_smul':=by
     intro r x
     apply seq_inj
     simp only [RingHom.id_apply,Algebra.smul_def,M.algebraMap_apply,seq_mk,map_mul]
     ext j
     change M.act.e F _ (seq (scalar M.A r) j*seq x j)=seq (scalar M.A r) j*_
     rw [← ghost_eq,ghost_scalar,← Algebra.smul_def,← Algebra.smul_def]
     exact map_smul _ _ _ }
 else 0
private lemma seq_lift (F:Frame S){U:Set F.M}(h:IsCell U) (x) :
   seq (M.lift F U x)=M.seqAct.e F U (seq x):=by
 simp [lift,h]
def wact:Action S (Ainf p) (W p M.A) where
 e:=M.lift
 univ F x:=seq_inj (by rw [M.seq_lift F .univ,M.seqAct.univ])
 empty F x:=seq_inj (by rw [M.seq_lift F .empty,M.seqAct.empty,map_zero])
 cut F _ _ _ h x:=seq_inj (by
   rw [map_add,M.seq_lift F h.left,M.seq_lift F h.flip.left,M.seq_lift F h.cell]
   exact M.seqAct.cut F h _)
 inter F _ _ h g x:=seq_inj (by
   rw [M.seq_lift F h,M.seq_lift F g,M.seq_lift F (h.inter g),M.seqAct.inter F h g])
 one F _ h g:=seq_inj (by rw [M.seq_lift F h,map_one,M.seqAct.one F h g])
 one_zero F _ h g:=seq_inj (by rw [M.seq_lift F h,map_one,map_zero,M.seqAct.one_zero F h g])
 mul F _ _ _ h₁ h₂ h₃ h a b ha hb:=seq_inj (by
   rw [M.seq_lift F h₃,map_mul]
   apply M.seqAct.mul F h₁ h₂ h₃ h
   · rw [← M.seq_lift F h₁,ha]
   · rw [← M.seq_lift F h₂,hb])
 cross h _ hx:=seq_inj (by
   rw [M.seq_lift _ h.symm.cell]
   apply M.seqAct.cross h
   rw [← M.seq_lift _ h.cell,hx])
lemma ghost_e (F:Frame S){U:Set F.M}(h:IsCell U) (x:W p M.A) (j:ℤ) :
   ghost j (M.wact.e F U x)=M.act.e F (((p.val:ℝ)^j) • U) (ghost j x):=by
 rw [ghost_eq,ghost_eq]
 exact congrFun (M.seq_lift F h x) j
lemma D_support (F:Frame S){U:Set F.M}(h:IsCell U)
   {x:W p M.A}(hx:M.wact.e F U x=x) :
   M.wact.e F U (D x)=D x:=by
 change M.lift F U x=x at hx
 apply seq_inj
 change seq (M.lift _ _ _)=_
 rw [M.seq_lift F h,seq_D]
 apply M.delta_support F h
 rw [← M.seq_lift F h,hx]
lemma phi_e (F:Frame S){U:Set F.M}(h:IsCell U) (x:W p M.A) (i:ℤ) :
   phi i (M.wact.e F U x)=M.wact.e F (((p.val:ℝ)^i) • U) (phi i x):=by
 apply W.ext;intro j
 rw [ghost_phi,M.ghost_e F h,M.ghost_e F (h.smul (scale_pos p i)),ghost_phi,
   smul_smul,zpow_add₀ (by exact_mod_cast p.property.ne_zero)]
namespace Symbol
variable {M}{α β:Type}(x:M.Symbol α)
def wval:(α→ Ainf p)→ₐ[Ainf p] W p M.A where
 __:=W.eval x.val.toRingHom (fun _ h=> x.bound _ zero_le_one h)
 commutes' r:=by
   apply W.ext;intro i
   change ghost i (W.eval _ _ _)=_
   rw [ghost_eval,algebraMap_apply,ghost_scalar]
   exact x.val.commutes (ghost i r)
lemma ghost_wval (f) (j:ℤ) :
   ghost j (x.wval f)=x.val (fun a=> ghost j (f a)):=by
 simp [wval]
lemma wval_map (f:α→β) (g) :
   (x.map f).wval g=x.wval (g ∘ f):=by
 apply W.ext;intro i
 rw [ghost_wval,ghost_wval,val_map]
 rfl
lemma phi_wval (f) (i:ℤ) :
   phi i (x.wval f)=x.wval (fun a=> phi i (f a)):=by
 apply W.ext;intro j
 rw [ghost_phi,ghost_wval,ghost_wval]
 simp
end Symbol
end Model
end Spectrum
end
end
end OAI.NumberTheory.RankCircuits
end
