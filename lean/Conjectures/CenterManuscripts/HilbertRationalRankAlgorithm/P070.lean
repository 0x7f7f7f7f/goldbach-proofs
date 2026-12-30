import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P069
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.Board.Eye
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage Obj
variable {D:Script} {W:WC D.wt} [W.Sound] {s:Stamp}
variable {P:Board D W s} (e:P.Eye) {A:D.Bop}
lemma trace_bot:e.trace ⊥ = ⊥ := by
  refine (eq_of_len_eq bot_le ?_).symm
  simp [e.len_trace]
omit [W.Sound] in
lemma trace_mono:Monotone e.trace :=
  fun _ _ h=>Tower.Sub.cut_mono (P.red_mono e.v h) ..
lemma map_trace_projector (a:e.Valid A) (p:A*A=A)
    {X} (hx:(P.act A).Stable X) :
    (e.see A).map (e.trace X)=e.trace ((P.act A).map X):=by
  apply (e.map_trace_le a le_rfl).antisymm
  have b:e.Valid (1-A) := .sub .one a
  have hz:(P.act (1-A)).map ((P.act A).map X) ≤ ⊥ := by
    rw [← Hom.mul_map, ← P.act_mul b.rat a.rat,sub_mul,p]
    simp
  have h:=e.map_trace_le b hz
  rw [e.trace_bot,e.see_sub .one a,e.see_one] at h
  intro y hy
  have:(1-e.see A) y=0:=h (Hom.mem_map.mpr ⟨_,hy,rfl⟩)
  rw [Hom.sub_apply,Hom.one_apply,sub_eq_zero] at this
  exact Hom.mem_map.mpr ⟨y,e.trace_mono hx hy,this.symm⟩
lemma range_projector (a:e.Valid A) (p:A*A=A) :
    (e.see A).range=e.trace (P.act A).range:=by
  have h:=e.map_trace_projector a p (X:=⊤) le_top
  rwa [e.trace_top] at h
omit [W.Sound] in
lemma see_bijective_of_left_inverse {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom e.bar e.bar)}
    (h:f*e.see A=1):Function.Bijective (e.see A):=by
  have hi:Function.LeftInverse f (e.see A) :=
    fun x=>by rw [← Hom.mul_apply,h,Hom.one_apply]
  exact ⟨hi.injective,Hom.range_eq_top.mp
    (eq_of_len_eq le_top (Hom.len_map_of_injective hi.injective ⊤))⟩
lemma see_bijective (a:e.Valid A) {B:D.Bop} (b:B.Local e.v.2)
    (s:B.Safe e.safe) (h:B*A=1):Function.Bijective (e.see A):=by
  obtain ⟨C,c,hc,_⟩:=b.approx s e.precision_nn
  apply e.see_bijective_of_left_inverse (f:=e.see C)
  rw [← e.see_mul c a, ← e.see_one]
  symm
  apply e.see_congr .one (c.mul a)
  rw [← h, ← sub_mul]
  exact hc.mul_right a.integral
end OAI.NumberTheory.RFS.Board.Eye
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
namespace BAction
variable {C:Stage} {V:C.Obj} (P:BAction D V)
lemma vert_pow_left (q x) :
    Function.LeftInverse (P.vert (D.pow q (-x))) (P.vert (D.pow q x)):=by
  intro y
  rw [← Stage.Obj.Hom.mul_apply, ← P.vert_mul (D.rat_pow ..) (D.rat_pow ..), ← D.pow_add,
      neg_add_cancel,D.pow_zero,vert_one,Stage.Obj.Hom.one_apply]
lemma vert_pow_right (q x) :
    Function.RightInverse (P.vert (D.pow q (-x))) (P.vert (D.pow q x)):=by
  simpa [Function.RightInverse] using P.vert_pow_left q (-x)
end BAction
namespace Plate
variable (P:Plate D W s)
def capacity:ℝ:=s.rate*P.obj.vol
lemma integral_id {w w'} (h:w≤w') :
    (P.can w).Integral (P.can w') P.obj.id:=by
  simpa only [max_eq_right (sub_nonpos.mpr h),zero_mul] using P.fee_id w w'
lemma rational_id (w w') :
    (P.can w).Rational (P.can w') P.obj.id :=
  (P.fee_id w w').rational
def Good (X:P.obj.Cut):Prop:=(P.can 0).Good X
variable {X Y:P.obj.Cut}
lemma good_can (w):(P.can w).Good X↔P.Good X:=by
  constructor <;> intro h
  · rw [← Stage.Obj.Hom.id_map X];exact (P.rational_id w 0).map h
  · rw [← Stage.Obj.Hom.id_map X];exact (P.rational_id 0 w).map h
lemma good_sep (w):(P.sep w).Good X↔P.Good X :=
  (Bundle.good_modify _).trans (P.good_can _)
@[simp] theorem good_top:P.Good ⊤ := (P.can 0).good_top
@[simp] theorem good_bot:P.Good ⊥ := (P.can 0).good_bot
namespace Good
variable {P}
lemma can (h:P.Good X) (w):(P.can w).Good X:=(P.good_can w).mpr h
lemma sep (h:P.Good X) (w):(P.sep w).Good X:=(P.good_sep w).mpr h
lemma inf (h:P.Good X) (k:P.Good Y):P.Good (X⊓Y):=(h.can 0).inf (k.can 0)
lemma sup (h:P.Good X) (k:P.Good Y):P.Good (X⊔Y):=(h.can 0).sup (k.can 0)
end Good
abbrev twist (q:Nat.Primes) (x w:ℝ):=P.tilt w (D.fiber q) x
lemma deg_twist (h:P.Cal X) (q x w) :
    (P.twist q x w).deg X =
      (P.can w).deg X + ↑(-x*(s.rate*len X)):=by
  rw [P.deg_tilt_stable _ _ _ h.stable]
  simp [h.eq, ← Finset.sum_mul]
lemma mass_twist (q x w) :
    (P.twist q x w).mass=(P.can w).mass + -x*P.capacity:=by
  apply Bundle.price_eq
  rw [P.deg_twist P.calibrated,WithBot.coe_add,Bundle.deg_top]
  rfl
lemma sends_twist (q x u) :
    (P.hot u (D.lift (D.pow q x))).Sends (P.base u) (P.tiltBases (D.fiber q) x u):=by
  by_cases hu:u∈D.fiber q
  · rw [Board.tiltBases,ite_eq_left hu]
    obtain rfl:=(D.mem_fiber _ _).mp hu
    exact P.sends_shift u x _
  · rw [Board.tiltBases,ite_eq_right hu]
    exact P.pow_other u (Ne.symm ((D.mem_fiber _ _).not.mp hu)) x
private lemma forward (q) {x} (hx:0≤x) (w) :
    (P.can w).Integral (P.twist q x (w+x)) (P.vert (D.pow q x)):=by
  have h:(P.can w).Integral (P.can (w+x)) (P.vert (D.pow q x)) :=
    P.fee_pow q _ _ _ hx le_rfl
  refine Bundle.Integral.modify_right (A:=P.can w) (B:=P.can (w+x))
    (P.tiltBases (D.fiber q) x) (P.tiltBases_fin (D.fiber q) x) h ?_
  intro u
  have g:(P.can w).Sync (P.can (w+x)) (P.vert (D.pow q x)) u _ :=
    P.sync (D.rat_lift (D.rat_pow ..)) w (w+x) u
  rw [g.hot]
  exact P.sends_twist q x u
private lemma mass_forward {x:ℝ} (hx:0≤x) (w) :
    (P.can (w+x)).mass=(P.can w).mass+x*P.capacity:=by
  apply le_antisymm
  · have e:=((P.fee_id (w+x) w).inverse (g:=P.obj.id)
      (fun _=>rfl) (fun _=>rfl)).nonneg
    rw [add_sub_cancel_left,max_eq_left hx] at e
    unfold capacity;linarith
  · let q:Nat.Primes:=⟨2,Nat.prime_two⟩
    have e:=(Bundle.Fee.inverse (P.forward q hx w)
      (P.vert_pow_left q x) (P.vert_pow_right q x)).nonneg
    rw [P.mass_twist] at e
    linarith
lemma mass_width (w w') :
    (P.can w').mass=(P.can w).mass+(w'-w)*P.capacity:=by
  rcases le_total w w' with h|h
  · simpa using P.mass_forward (sub_nonneg.mpr h) w
  · have e:=P.mass_forward (sub_nonneg.mpr h) w'
    rw [add_sub_cancel] at e
    rw [e]
    ring
lemma mass_twist_add (q x w):(P.twist q x (w+x)).mass=(P.can w).mass:=by
  rw [P.mass_twist,P.mass_width w]
  ring
lemma integral_twist (q x w) :
    (P.can w).Integral (P.twist q x (w+x)) (P.vert (D.pow q x)):=by
  rcases le_total 0 x with hx | hx
  · exact P.forward q hx w
  have i:(P.can (w+x)).Integral (P.can w) (P.vert (D.pow q (-x))) :=
    P.fee_pow q _ _ _ (neg_nonneg.mpr hx) (by linarith)
  have j:(P.twist q x (w+x)).Integral (P.can w) (P.vert (D.pow q (-x))):=by
    refine Bundle.Integral.modify_left (A:=P.can (w+x)) (B:=P.can w)
      (P.tiltBases (D.fiber q) x) (P.tiltBases_fin (D.fiber q) x) i ?_
    intro u
    by_cases hu:u∈D.fiber q
    · rw [Board.tiltBases,ite_eq_left hu]
      obtain rfl:=(D.mem_fiber _ _).mp hu
      rw [(P.sync_power u (w+x) w (-x)).hot]
      exact fun _ h=>h
    · rw [Board.tiltBases,ite_eq_right hu];exact (i.specialize u).sends
  exact j.inverse (P.vert_pow_right q x) (P.vert_pow_left q x) (P.mass_twist_add ..).ge
lemma inverse_twist (q x w) :
    (P.twist q x (w+x)).Integral (P.can w) (P.vert (D.pow q (-x))) :=
  (P.integral_twist q x w).inverse (P.vert_pow_left q x) (P.vert_pow_right q x)
    (P.mass_twist_add ..).le
lemma deg_twist_map (q x w) (X:P.obj.Cut) :
    (P.twist q x (w+x)).deg ((P.vert (D.pow q x)).map X)=(P.can w).deg X :=
  (P.integral_twist q x w).map_iso (P.inverse_twist q x w)
    (P.vert_pow_left q x) (P.vert_pow_right q x) X
lemma deg_width (hx:P.Cal X) (w w') :
    (P.can w').deg X=(P.can w).deg X + ↑((w'-w)*(s.rate*len X)):=by
  let q:Nat.Primes:=⟨2,Nat.prime_two⟩
  rw [← P.deg_twist_map q (w'-w) w,add_sub_cancel,
    hx.stable.pow,P.deg_twist hx,add_assoc, ← WithBot.coe_add,neg_mul,neg_add_cancel,WithBot.coe_zero,add_zero]
lemma deg_width_modify (hx:P.Cal X) (w w') (L:P.Bases)
    (h:∀ᶠ u in Filter.cofinite,L u=P.base u) :
    ((P.can w').modify L h).deg X =
      ((P.can w).modify L h).deg X + ↑((w'-w)*(s.rate*len X)):=by
  rw [Bundle.deg_modify,Bundle.deg_modify,P.deg_width hx w w',add_right_comm]
lemma price_width (hx:P.Cal X) (hg:P.Good X) (w w') :
    (P.can w').price X=(P.can w).price X+(w'-w)*(s.rate*len X):=by
  apply Bundle.price_eq
  rw [P.deg_width hx w w',(hg.can w).price,WithBot.coe_add]
lemma price_width_modify (hx:P.Cal X) (hg:P.Good X) (w w') (L:P.Bases)
    (h:∀ᶠ u in Filter.cofinite,L u=P.base u) :
    ((P.can w').modify L h).price X =
      ((P.can w).modify L h).price X+(w'-w)*(s.rate*len X):=by
  have g:((P.can w).modify L h).Good X:=(Bundle.good_modify _).mpr (hg.can w)
  apply Bundle.price_eq
  rw [P.deg_width_modify hx w w',g.price,WithBot.coe_add]
lemma rational_pow (q x w) :
    (P.can w).Rational (P.can w) (P.vert (D.pow q x)):=by
  have h:(P.can w).Rational (P.can (w+x)) (P.vert (D.pow q x)) :=
    (Bundle.rational_modify_iff (P.can w) (P.can (w+x))
      (h:=Filter.Eventually.of_forall fun _=>rfl)
      (i:=P.tiltBases_fin (D.fiber q) x)).mp (P.integral_twist q x w).rational
  exact (P.rational_id (w+x) w).comp h
lemma Good.map_pow {P:Plate D W s} {X} (hx:P.Good X) (q x) :
    P.Good ((P.vert (D.pow q x)).map X) :=
  (P.rational_pow q x 0).map hx
end Plate
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle.Quote
open Filter
lemma gain {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
    {A B:W.Bundle} {X:A.obj.Cut} {c e:ℝ}
    (h:A.Quote X c e) {f} (hf:A.Integral B f)
    (F:Finset V) (d:V→ℝ)
    (hg:∀ v∈F,(A.hot B f v).Sends (A.base v) ((B.base v).down (d v))) :
    B.Quote (f.map X) (c + ∑ v∈F,wt v*d v) e:=by
  classical
  let L:B.Bases:=fun v=>if v∈F then (B.base v).down (d v) else B.base v
  have hL:∀ᶠ v in cofinite,L v=B.base v:=by
    filter_upwards [show ∀ᶠ v in cofinite,v∉F by simp] with v hv using ite_eq_right hv
  refine (h.map (hf.modify_right L hL ?_)).restore F (fun v hv=>ite_eq_right hv)
    d (fun v hv=>by rw [show L v=_ from ite_eq_left hv])
  intro v
  unfold L
  split
  · exact hg v ‹_›
  · exact (hf.specialize v).sends
open OAI.NumberTheory.RankCircuits
lemma gain_primes {D:Script} {W:WC D.wt} [W.Sound]
    {A B:W.Bundle} {X:A.obj.Cut} {c e:ℝ}
    (h:A.Quote X c e) {f} (hf:A.Integral B f)
    (F:Finset Nat.Primes) (d:Nat.Primes→ℝ)
    (hg:∀ v:FinPlace D.K,v.1∈F →
      (A.hot B f v).Sends (A.base v) ((B.base v).down (d v.1))) :
    B.Quote (f.map X) (c + ∑ q∈F,d q) e:=by
  classical
  have hs : ∑ q∈F,d q = ∑ v∈F.biUnion D.fiber,D.wt v*d v.1:=by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      have he:d q = ∑ v∈D.fiber q,D.wt v*d q:=by
        rw [← Finset.sum_mul,D.sum_fiber_wt,one_mul]
      exact he.trans (Finset.sum_congr rfl fun v hv=>by rw [(D.mem_fiber _ _).mp hv])
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr (fun v hi hj=>hij ?_)
      rw [← (D.mem_fiber _ _).mp hi, ← (D.mem_fiber _ _).mp hj]
  rw [hs]
  exact h.gain hf _ (fun v=>d v.1) (fun v hv=>hg v (by simpa using hv))
end OAI.NumberTheory.RFS.WC.Bundle.Quote
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
namespace Board
variable (P:Board D W s) (Q:Board D W t) (u:FinPlace D.K)
variable {P Q u}
lemma rate_pair {r:Stamp} {R:Board D W r}
    {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj Q.obj)} {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj R.obj)}
    {F G}
    {X:P.obj.Cut} {Y:Q.obj.Cut} {Z:R.obj.Cut}
    (kf:P.Inter Q f) (kg:P.Inter R g)
    (hf:(P.can 0).Spec (Q.can 0) f u F)
    (hg:(P.can 0).Spec (R.can 0) g u G)
    (surj:∀ y∈Q.base u, ∀ z∈R.base u, ∃ x∈P.base u,F x=y∧G x=z)
    (vol:P.obj.vol=Q.obj.vol+R.obj.vol)
    (mn:f.map X≤Y) (mo:g.map X≤Z)
    (mass:len X=len Y+len Z)
    (x:P.Stable X) (y:Q.Stable Y) (z:R.Stable Z) :
    P.rate u X=Q.rate u Y+R.rate u Z:=by
  refine (P.flow u).response_pair (P.stable_red u x) (Q.stable_red u y) (R.stable_red u z)
    (P.pow_pos u zero_le_one) (Q.pow_pos u zero_le_one) (R.pow_pos u zero_le_one)
    hf.sends hg.sends (hf.sync.carries mn) (hg.sync.carries mo)
    (kf.hot_comm hf.sync 1) (kg.hot_comm hg.sync 1) ?_ (by simpa)
  have h:(F.prod G).Onto (P.base u) ((Q.base u).prod (R.base u)):=by
    constructor
    · exact fun _ a=>Lat.mem_prod.mpr ⟨hf.sends a,hg.sends a⟩
    · rintro ⟨_,_⟩ k
      obtain ⟨i,j⟩:=Lat.mem_prod.mp k
      obtain ⟨a,ha,p,q⟩:=surj _ i _ j
      exact ⟨a,ha,Prod.ext p q⟩
  have b:(P.loc u).rank=((OAI.NumberTheory.RFS.Tower.prod (Q.loc u) (R.loc u))).rank:=by
    calc
      _=P.obj.vol:=(P.can 0).rank_loc u
      _=((OAI.NumberTheory.RFS.Stage.Obj.prod Q.obj R.obj)).vol:=by rw [vol_prod,vol]
      _=_:=(((Q.can 0).prod (R.can 0)).rank_loc u).symm
  obtain ⟨e,l,k⟩:=h.iso b
  intro d _ a _ i j
  rw [← e.apply_mem_lat,e.lat_down,k,← e.hom_apply,l]
  obtain ⟨b,i,eb⟩:=Lat.mem_down.mp i
  obtain ⟨c,j,ec⟩:=Lat.mem_down.mp j
  exact Lat.mem_down.mpr ⟨(b,c),Lat.mem_prod.mpr ⟨i,j⟩,Prod.ext eb ec⟩
end OAI.NumberTheory.RFS.Board
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open OAI.NumberTheory.RankCircuits WC
variable {D:Script} (C:Cabinet D)
abbrev hotEv (s w u):(OAI.NumberTheory.RFS.Tower.Hom ((C.V w).loc u) ((C.slot s).loc u)) :=
  (C.V w).hot ((C.slot s).can w) (C.ev s w) u
abbrev hotSend (T:D.R) (w w' u):(OAI.NumberTheory.RFS.Tower.Hom ((C.V w).loc u) ((C.V w').loc u)) :=
  (C.V w).hot (C.V w') (C.send T w w') u
lemma integral_ev (s w):(C.V w).Integral ((C.slot s).can w) (C.ev s w) :=
  C.ev_integral ..
lemma ev_spec (s w u) :
    (C.V w).Spec ((C.slot s).can w) (C.ev s w) u (C.hotEv s w u) :=
  (C.integral_ev s w).specialize u
variable {w w':ℝ} {T:D.R}
lemma integral_send (ht:T.Good D.n) (hw:w+T.cost D.n≤w') :
    (C.V w).Integral (C.V w') (C.send T w w') :=
  C.send_integral ht hw
lemma send_spec (ht:T.Good D.n) (hw:w+T.cost D.n≤w') (u) :
    (C.V w).Spec (C.V w') (C.send T w w') u (C.hotSend T w w' u) :=
  (C.integral_send ht hw).specialize u
lemma hotEv_send (s) (ht:T.Good D.n) (hw:w+T.cost D.n≤w') (u) :
    (C.hotEv s w' u).comp (C.hotSend T w w' u) =
      ((C.slot s).hot u (D.lift T)).comp (C.hotEv s w u):=by
  apply ((C.ev_spec s w' u).comp (C.send_spec ht hw u)).sync.unique
  rw [C.ev_send s ht hw]
  exact ((C.slot s).sync (D.rat_lift ht.rat) w w' u).comp (C.ev_spec s w u).sync
lemma hotEv_send_one (s) (hw:w≤w') (u) :
    (C.hotEv s w' u).comp (C.hotSend 1 w w' u)=C.hotEv s w u:=by
  rw [C.hotEv_send s Op.good_one (D.wc_one hw),map_one,(C.slot s).hot_one]
  rfl
end OAI.NumberTheory.RFS.Cabinet
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Stage.Obj
variable {D:Script} (C:Cabinet D)
lemma send_gate_one (w):C.send (Op.gate 1) w w=1:=by simp
lemma send_gate_mul (w g h) :
    C.send (Op.gate (g*h)) w w=C.send (Op.gate g) w w*C.send (Op.gate h) w w:=by
  rw [Op.gate_mul]
  exact C.send_mul (Op.good_gate _) (Op.good_gate _) (D.wc_gate _ le_rfl) (D.wc_gate _ le_rfl)
lemma send_gate_bijective (w g):Function.Bijective (C.send (Op.gate g) w w) :=
  Hom.bijective_action (fun g=>C.send (Op.gate g) w w) (C.send_gate_one w) (C.send_gate_mul w) g
lemma send_gate_integral (w g) :
    (C.V w).Integral (C.V w) (C.send (Op.gate g) w w) :=
  C.send_integral (Op.good_gate g) (D.wc_gate _ le_rfl)
def sendMotion (w):GateAction (C.V w).obj.Cut :=
  Hom.actCuts (fun g=>C.send (Op.gate g) w w) (C.send_gate_one w) (C.send_gate_mul w)
lemma sendMotion_apply (w g U) :
    C.sendMotion w g U=(C.send (Op.gate g) w w).map U:=rfl
end OAI.NumberTheory.RFS.Cabinet
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Function WC.Bundle
variable {D:Script} (S:Square D) (q:Nat.Primes) {d v w:ℝ}
private lemma split_two (hd:0≤d) (hw:d≤w) (x:(S.V w).obj) :
    ∃ a b,S.send 1 d w a+S.send (D.pow q d) (w-d) w b=x:=by
  have e:=S.radix_sup q hd (sub_nonneg.mpr hw) (add_sub_cancel d w).symm
  have hx:x∈(⊤ : (S.V w).obj.Cut):=Cut.mem_top
  rw [← e] at hx
  obtain ⟨_,ha,_,hb,h⟩:=Cut.mem_sup.mp hx
  obtain ⟨a,rfl⟩:=Hom.mem_range.mp ha
  obtain ⟨b,rfl⟩:=Hom.mem_range.mp hb
  exact ⟨a,b,h⟩
lemma split_radix (hd:0≤d) (x:(S.V w).obj) :
    ∃ v≤d,v≤w ∧ ∃ a b,S.send 1 v w a+S.send (D.pow q d) (w-d) w b=x:=by
  rcases le_total d w with h|h
  · exact ⟨_,le_rfl,h,S.split_two q hd h x⟩
  · exact ⟨w,h,le_rfl,x,0,by simp⟩
lemma eq_radix (hd:0≤d) {Z:S.W.C.Obj} {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V w).obj) Z)}
    (l:∀ v,v≤d→v≤w→f.comp (S.send 1 v w)=g.comp (S.send 1 v w))
    (r:∀ v,v+d≤w →
      f.comp (S.send (D.pow q d) v w)=g.comp (S.send (D.pow q d) v w)) :
    f=g:=by
  apply Hom.ext
  intro x
  obtain ⟨v,hv,hw,a,b,rfl⟩:=S.split_radix q hd x
  rw [map_add,map_add,← Hom.comp_apply,l v hv hw, ← Hom.comp_apply f,
    r _ (sub_add_cancel _ _).le]
  rfl
private lemma low_long (hd:0≤d) (hw:d≤w) :
    ∃ p,(S.V w).Integral (S.V d) p ∧
      p.comp (S.send 1 d w)=1∧p.comp (S.send (D.pow q d) (w-d) w)=0:=by
  let F:=(S.send 1 d w).comp (fst _ (S.V (w-d)).obj) +
    (S.send (D.pow q d) (w-d) w).comp (snd ..)
  have hi:((S.V d).prod (S.V (w-d))).Integral (S.V w) F :=
    (Integral.comp (S.send_integral Op.good_one (D.wc_one hw)) (integral_fst ..)).add
      (Integral.comp (S.send_integral (D.good_pow _ hd)
        (D.wc_pow _ hd (sub_add_cancel _ _).le)) (integral_snd ..))
  have hs:Surjective F:=by
    intro x
    obtain ⟨a,b,h⟩:=S.split_two q hd hw x
    exact ⟨(a,b),h⟩
  have hj:Injective F:=by
    have h:=F.rank ⊤
    rw [Hom.map_top,Hom.range_eq_top.mpr hs,top_inf_eq,len_top,len_top,vol_prod,
      S.V_vol_eq hd,S.V_vol_eq (sub_nonneg.mpr hw),S.V_vol_eq (hd.trans hw)] at h
    exact Hom.ker_eq_bot.mp (len_eq_zero.mp (by linarith))
  let e:(OAI.NumberTheory.RFS.Stage.Obj.Iso ((OAI.NumberTheory.RFS.Stage.Obj.prod ((S.V d).obj) ((S.V (w-d)).obj))) ((S.V w).obj)):=⟨F,hj,hs⟩
  refine ⟨(fst ..).comp e.symm.hom,(integral_fst ..).comp (hi.inverse e.symm_apply_apply
    e.apply_symm_apply ?_), ?_, ?_⟩
  · rw [((S.neutral d).prod (S.neutral (w-d))).mass,(S.neutral w).mass]
  · exact Hom.ext fun a=>by
      have h:e (a,0)=S.send 1 d w a:=by
        change F _=_
        change (S.send 1 d w) a+(S.send (D.pow q d) (w-d) w) 0=_
        rw [map_zero,add_zero]
      rw [Hom.comp_apply,← h]
      exact congrArg Prod.fst (e.symm_apply_apply _)
  · exact Hom.ext fun b=>by
      have h:e (0,b)=S.send (D.pow q d) (w-d) w b:=by
        change F _=_
        change (S.send 1 d w) 0+(S.send (D.pow q d) (w-d) w) b=_
        rw [map_zero,zero_add]
      rw [Hom.comp_apply,← h]
      exact congrArg Prod.fst (e.symm_apply_apply _)
lemma exists_low (d w:ℝ):∃ p,(S.V w).Integral (S.V d) p ∧
    (∀ v,v≤d→v≤w→p.comp (S.send 1 v w)=S.send 1 v d) ∧
    (∀ v,v+d≤w→p.comp (S.send (D.pow q d) v w)=0):=by
  rcases le_total d 0 with h | hd
  · have:=S.subsingleton_V h
    exact ⟨0,integral_zero .., fun _ _ _=>Hom.ext fun _=>Subsingleton.elim ..,
      fun _ _=>Hom.ext fun _=>Subsingleton.elim ..⟩
  rcases le_total w d with h|h
  · refine ⟨_,S.send_integral Op.good_one (D.wc_one h),
      fun _ _ hv=>S.send_one_trans hv h,fun v hv=>Hom.ext fun x => ?_⟩
    rw [(S.subsingleton_V (show v≤0 by linarith)).elim x 0,map_zero,map_zero]
  obtain ⟨p,hp,l,r⟩:=S.low_long q hd h
  refine ⟨p,hp,fun v hv _ => ?_,fun v hv => ?_⟩
  · rw [← S.send_one_trans hv h, ← Hom.assoc,l]
    rfl
  · rw [← S.send_comp_one (D.good_pow q hd) (D.wc_pow _ hd (sub_add_cancel w d).le)
      (show v≤w-d by linarith),← Hom.assoc,r,Hom.zero_comp]
def low (d w):=(S.exists_low q d w).choose
lemma low_integral (d w):(S.V w).Integral (S.V d) (S.low q d w) :=
  (S.exists_low q d w).choose_spec.1
lemma low_left (hv:v≤d) (hw:v≤w) :
    (S.low q d w).comp (S.send 1 v w)=S.send 1 v d :=
  (S.exists_low q d w).choose_spec.2.1 _ hv hw
lemma low_right (hw:v+d≤w) :
    (S.low q d w).comp (S.send (D.pow q d) v w)=0 :=
  (S.exists_low q d w).choose_spec.2.2 _ hw
lemma low_short (hw:w≤d):S.low q d w=S.send 1 w d:=by
  rw [← S.low_left q hw le_rfl,S.send_one_self]
  rfl
@[simp] theorem low_self (d):S.low q d d=1:=by
  rw [S.low_short q le_rfl,S.send_one_self]
lemma low_surjective (hw:d≤w):Surjective (S.low q d w):=by
  have h:=S.low_left q le_rfl hw
  rw [S.send_one_self] at h
  exact fun x=>⟨_,DFunLike.congr_fun h x⟩
lemma low_prefix (d) (hw:v≤w) :
    (S.low q d w).comp (S.send 1 v w)=S.low q d v:=by
  rcases le_total d 0 with h|hd
  · exact Hom.ext fun _=>(S.subsingleton_V h).elim ..
  refine S.eq_radix q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [Hom.assoc,S.send_one_trans hv hw,S.low_left q hu (hv.trans hw),S.low_left q hu hv]
  · rw [Hom.assoc,S.one_comp_send (D.good_pow q hd) hw (D.wc_pow _ hd hu),
      S.low_right q (hu.trans hw),S.low_right q hu]
lemma low_ker (hd:0≤d) (w) :
    (S.low q d w).ker=(S.send (D.pow q d) (w-d) w).range:=by
  apply le_antisymm
  · intro x hx
    obtain ⟨v,hv,hw,a,b,rfl⟩:=S.split_radix q hd x
    rw [Hom.mem_ker,map_add, ← Hom.comp_apply,S.low_left q hv hw,
      ← Hom.comp_apply (S.low q d w),S.low_right q (sub_add_cancel _ _).le,
      Hom.zero_apply,add_zero] at hx
    have:a=0:=S.send_one_inj hv (hx.trans (map_zero _).symm)
    rw [this,map_zero,zero_add]
    exact Hom.mem_range.mpr ⟨_,rfl⟩
  · intro x hx
    obtain ⟨b,rfl⟩:=Hom.mem_range.mp hx
    exact Hom.mem_ker.mpr (DFunLike.congr_fun (S.low_right q (sub_add_cancel _ _).le) b)
end OAI.NumberTheory.RFS.Square
end
section
section
section
namespace OAI.NumberTheory.RFS.Tape
open Function Filter
variable {D:Script} {S:Square D} (t:Tape S)
lemma step_eq_move (v X d L) :
    t.step v X d L=(t.red v X).move d L:=rfl
lemma lat_cons (m:Move D.K t.Cut) (B) (v) [Decidable (m.v=v)] :
    t.lat (m :: B) v =
      if m.v=v then (t.red v m.X).move m.d (t.lat B v) else t.lat B v:=by
  by_cases h:m.v=v <;> simp [lat,h,step_eq_move]
@[simp]
lemma lat_cons_self (m:Move D.K t.Cut) (B) :
    t.lat (m :: B) m.v=(t.red m.v m.X).move m.d (t.lat B m.v):=by
  classical
  rw [lat_cons,ite_eq_left rfl]
lemma lat_cons_of_ne {m:Move D.K t.Cut} {v} (h:m.v≠v) (B) :
    t.lat (m :: B) v=t.lat B v:=by
  classical
  rw [lat_cons,ite_eq_right h]
lemma lat_append (B) {A:t.Hist} {v} (h:A.At (· ≠ v)) :
    t.lat (A ++ B) v=t.lat B v:=by
  induction A with
  | nil=>rfl
  | cons m A ih=>rw [List.cons_append,lat_cons_of_ne _ h.head,ih h.tail]
lemma lat_eq_zero {A:t.Hist} {v} (h:A.At (· ≠ v)) :
    t.lat A v=0:=by
  rw [← List.append_nil A,lat_append _ _ h]
  rfl
lemma lat_cons_le (m:Move D.K t.Cut) (B v) :
    t.lat (m :: B) v≤t.lat B v:=by
  classical
  rw [lat_cons]
  split
  · exact Tower.Sub.move_le _ m.nonneg _
  · exact le_rfl
lemma lat_append_le (A B v):t.lat (A ++ B) v≤t.lat B v:=by
  induction A with
  | nil=>exact le_rfl
  | cons m A ih=>exact (t.lat_cons_le m _ _).trans ih
lemma lat_nonpos (B v):t.lat B v≤0:=by
  rw [← List.append_nil B]
  exact t.lat_append_le B [] v
lemma lat_eventually (B):∀ᶠ v in cofinite,t.lat B v=0:=by
  induction B with
  | nil=>exact .of_forall fun _=>rfl
  | cons m B ih =>
    filter_upwards [ih,eventually_cofinite_ne m.v] with v hv hne
    rw [lat_cons_of_ne _ hne.symm,hv]
lemma wloss_support_finite (B X) :
    HasFiniteSupport (fun v=>v.2.weight*t.loss B v X) :=
  (eventually_cofinite (p:=fun v:AllVPlace D.K=>v.2.weight*t.loss B v X=0)).mp (by
    filter_upwards [t.lat_eventually B] with v hv
    rw [loss,hv,Tower.Sub.idx_self,mul_zero])
lemma loss_nonneg (B v X):0≤t.loss B v X :=
  Tower.Sub.idx_nonneg _ (t.lat_nonpos ..)
lemma idx_support_finite (A B X) :
    HasFiniteSupport (fun v=>v.2.weight*(t.red v X).idx (t.lat A v) (t.lat B v)):=by
  apply (eventually_cofinite (p:=fun v:AllVPlace D.K =>
    v.2.weight*(t.red v X).idx (t.lat A v) (t.lat B v)=0)).mp
  filter_upwards [t.lat_eventually A,t.lat_eventually B] with v h k
  rw [h,k,Tower.Sub.idx_self,mul_zero]
lemma deg_sub (A B X) :
    t.deg A X - t.deg B X =
      ∑ᶠ v,v.2.weight*(t.red v X).idx (t.lat A v) (t.lat B v):=by
  rw [deg,deg,sub_sub_sub_cancel_left,
    ← finsum_sub_distrib (t.wloss_support_finite ..) (t.wloss_support_finite ..)]
  refine finsum_congr fun v => ?_
  rw [← mul_sub,loss,loss, ← (t.red v X).idx_add _ (t.lat A v) (t.lat B v),add_sub_cancel_left]
lemma deg_mono {A B} (h:∀ v,t.lat A v≤t.lat B v) (X) :
    t.deg A X≤t.deg B X:=by
  rw [← sub_nonneg,deg_sub]
  exact finsum_nonneg fun v=>mul_nonneg v.2.weight_pos.le (Tower.Sub.idx_nonneg _ (h v))
lemma deg_cons (m:Move D.K t.Cut) (B X) :
    t.deg (m :: B) X=t.deg B X -
      m.v.2.weight*(t.red m.v X).idx (t.lat B m.v)
        ((t.red m.v m.X).move m.d (t.lat B m.v)):=by
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq,deg_sub,finsum_eq_single _ m.v,
    lat_cons_self]
  intro v hv
  rw [lat_cons_of_ne _ hv.symm,Tower.Sub.idx_self,mul_zero]
@[simp]
lemma deg_cons_self (m B):t.deg (m :: B) m.X=t.deg B m.X:=by
  rw [deg_cons,Tower.Sub.idx_move le_rfl m.nonneg,sub_self,zero_mul,mul_zero,sub_zero]
lemma deg_cons_le (m B X):t.deg (m :: B) X≤t.deg B X :=
  t.deg_mono (t.lat_cons_le _ _) X
lemma deg_append_le (A B X):t.deg (A ++ B) X≤t.deg B X :=
  t.deg_mono (t.lat_append_le _ _) X
end OAI.NumberTheory.RFS.Tape
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script}
namespace Square
variable (S:Square D)
def Neutral (T:S.Sections):Prop:=∀ w,(S.V w).Neutral (T w)
@[simp] theorem module_top:S.Module ⊤ := fun _ _ _ _ _ _=>le_top
@[simp] theorem module_bot:S.Module ⊥ :=
  fun _ _ _ _ _ _=>(Hom.map_bot _).le
@[simp] theorem neutral_top:S.Neutral ⊤ := fun w=>(S.neutral w).top
@[simp] theorem neutral_bot:S.Neutral ⊥ := fun w=>(S.V w).neutral_bot
@[simp] theorem prefixClosed_top:S.PrefixClosed ⊤ :=
  fun _ _ _=>Hom.comap_top _
@[simp] theorem prefixClosed_bot:S.PrefixClosed ⊥ :=
  fun _ _ hw=>Hom.ker_eq_bot.mpr (S.send_one_inj hw)
variable {S} {T U:S.Sections}
lemma Module.inf (h:S.Module T) (k:S.Module U):S.Module (T⊓U):=by
  intro f hf hsc v w hw
  rw [Pi.inf_apply,Pi.inf_apply]
  exact le_inf ((Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
    ((Hom.map_mono _ inf_le_right).trans (k hf hsc hw))
lemma Module.sup (h:S.Module T) (k:S.Module U):S.Module (T⊔U):=by
  intro f hf hsc v w hw
  rw [Pi.sup_apply,Pi.sup_apply,Hom.map_sup]
  exact sup_le_sup (h hf hsc hw) (k hf hsc hw)
lemma Neutral.inf (h:S.Neutral T) (k:S.Neutral U):S.Neutral (T⊓U) :=
  fun w=>(S.neutral w).inf (h w) (k w)
lemma Neutral.sup (h:S.Neutral T) (k:S.Neutral U):S.Neutral (T⊔U) :=
  fun w=>(S.neutral w).sup (h w) (k w)
lemma PrefixClosed.inf (h:S.PrefixClosed T) (k:S.PrefixClosed U) :
    S.PrefixClosed (T⊓U):=by
  intro v w hw
  rw [Pi.inf_apply,Hom.comap_inf,h hw,k hw]
  rfl
variable {ι:Sort*} {F:ι→S.Sections}
lemma Module.iSup (h:∀ i,S.Module (F i)):S.Module (⨆ i,F i):=by
  intro f hf hsc v w hw
  rw [iSup_apply,iSup_apply,Hom.map_iSup]
  exact iSup_mono fun i=>h i hf hsc hw
lemma Module.iInf (h:∀ i,S.Module (F i)):S.Module (⨅ i,F i):=by
  intro f hf hsc v w hw
  rw [iInf_apply,iInf_apply]
  exact le_iInf fun i=>((S.send f v w).map_mono (iInf_le _ i)).trans (h i hf hsc hw)
lemma Neutral.iSup (h:∀ i,S.Neutral (F i)):S.Neutral (⨆ i,F i):=by
  intro w
  rw [iSup_apply]
  exact (S.neutral w).iSup fun i=>h i w
lemma Neutral.iInf (h:∀ i,S.Neutral (F i)):S.Neutral (⨅ i,F i):=by
  intro w
  rw [iInf_apply]
  exact (S.neutral w).iInf fun i=>h i w
lemma PrefixClosed.iInf (h:∀ i,S.PrefixClosed (F i)):S.PrefixClosed (⨅ i,F i):=by
  intro v w hw
  rw [iInf_apply,iInf_apply,(S.send 1 v w).gc.u_iInf]
  exact iInf_congr (fun i=>h i hw)
variable {v w:ℝ}
lemma Module.one (h:S.Module T) (hw:v≤w) :
    (S.send 1 v w).map (T v)≤T w :=
  h Op.good_one Op.scalar_one' (D.wc_one hw)
lemma Module.pow (h:S.Module T) (q) {d} (hd:0≤d) (hw:v+d≤w) :
    (S.send (D.pow q d) v w).map (T v)≤T w :=
  h (D.good_pow _ hd) (D.scalar_pow ..) (D.wc_pow _ hd hw)
lemma Module.len_mono (h:S.Module T):Monotone (fun w=>len (T w)) :=
  fun _ _ hw =>
    (Hom.len_map_of_injective (S.send_one_inj hw) _).symm.trans_le (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len_mono (h.one hw))
lemma PrefixClosed.one (h:S.PrefixClosed T) (hw:v≤w) :
    (S.send 1 v w).map (T v)=(S.send 1 v w).range⊓T w:=by
  rw [← Hom.map_comap,h hw]
lemma PrefixClosed.comap_inf (h:S.PrefixClosed T) (hw:v≤w) (U) :
    (S.send 1 v w).comap (U⊓T w)=(S.send 1 v w).comap U⊓T v:=by
  rw [Hom.comap_inf,h hw]
variable (S)
lemma map_le_gen (T) {f:D.R} (hf:f.Good D.n) (hsc:f.Scalar)
    (hw:v+f.cost D.n≤w) :
    (S.send f v w).map (T v)≤S.gen T v w :=
  le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hsc (le_iSup_of_le hw le_rfl)))
lemma le_gen (T s):T s≤S.gen T s s:=by
  simpa using S.map_le_gen T Op.good_one Op.scalar_one' (D.wc_one (le_refl s))
lemma gen_le_iff (T s w V) :
    S.gen T s w≤V ↔ ∀ f:D.R,f.Good D.n→f.Scalar→s+f.cost D.n≤w →
      (S.send f s w).map (T s)≤V:=by
  simp [gen]
lemma module_gen (T s):S.Module (S.gen T s):=by
  intro f hf hsc v w hw
  rw [(S.send f v w).gc,S.gen_le_iff]
  intro g hg hgs hv
  rw [← (S.send f v w).gc, ← Hom.comp_map, ← S.send_mul hf hg hw hv]
  exact S.map_le_gen _ (hf.mul hg) (hsc.mul hgs) (D.wc_mul hf hg hw hv)
lemma neutral_gen {T s} (h:(S.V s).Neutral (T s)):S.Neutral (S.gen T s):=by
  intro w
  unfold gen
  refine (S.neutral w).iSup (fun f=>(S.neutral w).iSup (fun hf =>
    (S.neutral w).iSup (fun _=>(S.neutral w).iSup (fun hw => ?_))))
  exact (S.neutral s).map (S.neutral w) (S.send_integral hf hw) h
variable {S}
lemma Module.gen_le_iff (h:S.Module U) (T s) :
    S.gen T s≤U↔T s≤U s:=by
  refine ⟨fun k=>(S.le_gen T s).trans (k s),fun k w=>(S.gen_le_iff ..).mpr ?_⟩
  exact fun f hf hsc hw=>((S.send f s w).map_mono k).trans (h hf hsc hw)
lemma Module.gen_le (h:S.Module T) (s):S.gen T s≤T :=
  (h.gen_le_iff ..).mpr le_rfl
lemma Module.gen_self (h:S.Module T) (s):S.gen T s s=T s :=
  (h.gen_le s s).antisymm (S.le_gen T s)
end Square
namespace Tape
variable {S:Square D} (t:Tape S)
lemma le_sat_of_neutral {X:t.Cut} {T} (h:S.Module T) (hn:S.Neutral T)
    (k:t.generic T≤X):T≤t.sat X :=
  le_iSup_of_le T (le_iSup_of_le h (le_iSup_of_le hn (le_iSup_of_le k le_rfl)))
lemma sat_mono:Monotone t.sat :=
  fun _ _ h=>iSup_le fun _=>iSup_le fun hT=>iSup_le fun hn =>
    iSup_le fun k=>t.le_sat_of_neutral hT hn (k.trans h)
@[simp] theorem sat_top:t.sat ⊤ = ⊤ :=
  top_unique (t.le_sat_of_neutral S.module_top S.neutral_top le_top)
lemma neutral_sat (X):S.Neutral (t.sat X) :=
  .iSup fun _ => .iSup fun _ => .iSup fun hn => .iSup fun _=>hn
lemma sat_module (X):S.Module (t.sat X) :=
  .iSup fun _ => .iSup fun h => .iSup fun _ => .iSup fun _=>h
lemma sec_le_sat (B X):t.sec B X≤t.sat X:=fun _=>inf_le_right
lemma sec_le_sol (B X):t.sec B X≤t.sol B:=fun _=>inf_le_left
lemma sec_mono (B):Monotone (t.sec B) :=
  fun _ _ h w=>inf_le_inf le_rfl (t.sat_mono h w)
@[simp] theorem sec_top (B):t.sec B ⊤ = t.sol B:=by
  funext w
  rw [sec,t.sat_top]
  exact inf_top_eq _
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D:Script}
namespace Tape
variable {S:Square D} (t:Tape S)
structure Color (q:Nat.Primes) (w:ℝ) (m:ℕ) where
  proj:Fin m→((OAI.NumberTheory.RFS.Stage.Obj.Hom t.Reg t.Reg))
  ortho (i j):proj i*proj j=if i=j then proj i else 0
  sum : ∑ i,proj i=1
  rank (i):len (proj i).range=1/(m:ℝ)
  cheap (i) {X}:t.Cheap X→(proj i).map X≤X
  commute (i) {f:D.R}:f.Good D.n→f.cost D.n≤0 →
    t.act f*proj i=proj i*t.act f
  shift (i j):j.val=(i.val+1) % m →
    t.act (D.pow q w)*proj i=proj j*t.act (D.pow q w)
  speed {f:D.R} {k:ℕ}:f.Good D.n→f.cost D.n≤k*w → ∀ i j:Fin m,
    (∀ a:ℕ,a≤k→j.val≠(i.val+a) % m)→proj j*t.act f*proj i=0
class Colors:Prop where
  exists_color (q:Nat.Primes) {w:ℝ} {m:ℕ}:0<w→0 < m→Nonempty (t.Color q w m)
class Register:Prop where
  total_cut:total t.Cut=1
  act_one:t.act 1=1
  act_add {f g:D.R}:f.Rat D.n → g.Rat D.n→t.act (f+g)=t.act f+t.act g
  act_mul {f g:D.R}:f.Rat D.n → g.Rat D.n→t.act (f*g)=t.act f*t.act g
  len_act_range {f:D.R}:f.Rat D.n→f.Pure→len (t.act f).range=f.rank
  take_bot:t.take ⊥ = ⊥
  take_top:t.take ⊤ = ⊤
  take_inf (X Y):t.take (X⊓Y)=t.take X⊓t.take Y
  take_sup (X Y):t.take (X⊔Y)=t.take X⊔t.take Y
  len_take (X:S.LongSeq) {r:ℝ} :
    Tendsto (fun n=>len (X n)/(n+1:ℝ)) atTop (𝓝 r)→len (t.take X)=r
  take_act {f:D.R} (hf:f.Rat D.n) (X:S.LongSeq) :
    t.take (fun n=>((S.slot _).vert f).map (X n))=(t.act f).map (t.take X)
class Saturation:Prop where
  generic_inf (T U):t.generic (T⊓U)=t.generic T⊓t.generic U
  generic_sup (T U):t.generic (T⊔U)=t.generic T⊔t.generic U
  len_le_generic {T} (hT:S.Module T) {w:ℝ} (hw:0≤w) :
    len (T w)≤w*len (t.generic T)
  tendsto_generic {T} (hT:S.Module T) :
    Tendsto (fun w=>len (T w)/w) atTop (𝓝 (len (t.generic T)))
  module_sat (X):S.Module (t.sat X)
  deg_sat (X w):(S.V w).deg (t.sat X w)=0
  sat_inf (X Y):t.sat (X⊓Y)=t.sat X⊓t.sat Y
  generic_sat_le (X):t.generic (t.sat X)≤X
  generic_sat {X} (hX:t.Small X):t.generic (t.sat X)=X
  le_sat {X} {T} (hT:S.Module T) (hneut:∀ w,(S.V w).deg (T w)=0)
      (hle:t.generic T≤X):T≤t.sat X
  le_sat_of_small {X} {T} (hT:S.Module T) (hX:t.Small X) (hle:t.generic T≤X) :
    T≤t.sat X
  sat_act {f:D.R} (hf:f.Good D.n) {w w'} (hw:w+f.cost D.n≤w') (Y) :
    t.sat ((t.act f).comap Y) w=(S.send f w w').comap (t.sat Y w')
  comap_sat_scalar {f:D.R} (hf:f.Good D.n) (hsc:f.Scalar) (hne:f≠0)
      {w w'} (hw:w+f.cost D.n≤w') (Y) :
    (S.send f w w').comap (t.sat Y w')=t.sat Y w
  stable_scalar {f:D.R} (hf:f.Rat D.n) (hsc:f.Scalar) {X} (hX:t.Adm X) :
    t.Stable f X
  generic_map_le {f:D.R} (hf:f.Good D.n) {T U} (hT:S.Module T) {c}
      (hc:f.cost D.n≤c)
      (h:∀ w,(S.send f w (w+c)).map (T w)≤U (w+c)) :
    (t.act f).map (t.generic T)≤t.generic U
class Generation:Prop where
  module_gen (T s):S.Module (S.gen T s)
  gen_le {T} (hT:S.Module T) (s):S.gen T s≤T
  gen_self {T} (hT:S.Module T) (s):S.gen T s s=T s
  len_gen {T} (hT:S.Module T) (hpr:S.PrefixClosed T) {s w:ℝ} (hs:s≤w) :
    len (S.gen T s w)=len (T s)+(w - s)*len (t.span T s)
  len_support {T} (hT:S.Module T) (hpr:S.PrefixClosed T) (s w:ℝ) :
    len (T s)+(w - s)*len (t.span T s)≤len (T w)
  span_mono {T} (hT:S.Module T):Monotone (t.span T)
  gen_cover {T} (hT:S.Module T) {q r:Nat.Primes} (hqr:q≠r)
      {s w δ:ℝ} (hδ:0≤δ) (n:ℕ) (hw:w=s+(n+1:ℝ)*δ) :
    S.gen T s w ≤ ⨆ i:Fin (n+1),
      (S.send (D.pow q (i.val*δ)*D.pow r ((n - (i.val:ℝ))*δ)) (s+δ) w).map (T (s+δ))
class Digits:Prop where
  digit_self (q d):t.digit q d d=(S.V d).obj.id
  digit_ker (q) {d} (hd:0≤d) (w) :
    (t.digit q d w).ker=(S.send (D.pow q d) (w-d) w).range
  digit_prefix (q d) {w w'} (hw:w≤w') :
    (t.digit q d w').comp (S.send 1 w w')=t.digit q d w
  digit_integral (q d w) :
    (S.V w).Fee (S.V d) (t.digit q d w) 0
  digAct_integral (q d) {f:D.R} (hf:f.Good D.n) :
    (S.V d).Fee (S.V d) (t.digAct q d f) 0
  digit_act (q d) {f:D.R} (hf:f.Good D.n) {w w'} (hw:w+f.cost D.n≤w') :
    (t.digit q d w').comp (S.send f w w') =
      (t.digAct q d f).comp (t.digit q d w)
  read_sat (q d) {X} (hX:t.Small X) :
    t.read q d X = ⨆ w,(t.digit q d w).map (t.sat X w)
  len_read (q) {d} (hd:0≤d) {X} (hX:t.Adm X) :
    len (t.read q d X)=d*len X
  deg_read (q d) {X} (hX:t.Adm X) :
    (S.V d).deg (t.read q d X)=0
  read_mono (q d) {X Y} (hX:t.Adm X) (hY:t.Adm Y) (h:X≤Y) :
    t.read q d X≤t.read q d Y
  read_map (q d) {f:D.R} (hf:f.Good D.n) {X Y}
      (hX:t.Adm X) (hY:t.Adm Y) (h:(t.act f).map X≤Y) :
    (t.digAct q d f).map (t.read q d X)≤t.read q d Y
  len_digAct_map_read_crt {X} (hX:t.Small X)
      {p} {v:FinEmb D.K p} {d:ℝ} (hd:0≤d)
      {f:D.R} (hf:f.Good D.n) (hsc:f.Scalar)
      (h:(1-f).DivAt D.n v d)
      (he:∀ w:FinEmb D.K p,VPlace.mk w≠VPlace.mk v→f.DivAt D.n w d) :
    len ((t.digAct p d f).map (t.read p d X))=(VPlace.mk v).weight*d*len X
  read_cheap (q d) {X} (hX:t.Cheap X):t.read q d X=t.sat X d
  read_rebate (s:Finset Nat.Primes) {f:D.R} (hf:f.Good D.n) {X Y}
      (hX:t.Small X) (hY:t.Small Y) (d:Nat.Primes→ℝ) :
    let I:=(t.act f).map X⊔Y
    (∑ q∈s,gap (t.read q (d q) I)
        ((t.digAct q (d q) f).map (t.read q (d q) X)⊔t.read q (d q) Y))
      ≤ t.ht X+t.ht Y+f.cost D.n
class Vertical:Prop where
  vert_rank (v):(t.vert v).rank=1
  rank_red (v) {X} (hX:t.Adm X):(t.red v X).rank=len X
  red_mono (v) {X Y} (hX:t.Adm X) (hY:t.Adm Y) (h:X≤Y) :
    t.red v X≤t.red v Y
  red_cheap (v) {X Y} (hX:t.Cheap X) (hY:t.Cheap Y) :
    let L:(t.vert v).Lat:=0
    L.sg⊓(t.red v (X⊔Y)).sg =
      L.sg⊓(t.red v X).sg⊔L.sg⊓(t.red v Y).sg
class Solutions:Prop where
  sol_nil:t.sol [] = ⊤
  deg_sol (B w):(S.V w).deg (t.sol B w)=0
  module_sol (B):S.Module (t.sol B)
  prefixClosed_sol (B):S.PrefixClosed (t.sol B)
  sol_act {f:D.R} (hf:f.Good D.n) {B:t.Hist} (hB:B.On (t.Stable f))
      {w w'} (hw:w+f.cost D.n≤w') :
    (S.send f w w').map (t.sol B w)≤t.sol B w'
  sol_gate (g:Gate) (B:t.Hist) (w) :
    t.sol (B.instCut (t.act (Op.gate g)).map) w =
      (S.send (Op.gate g) w w).map (t.sol B w)
  comap_sol_block {q} {B:t.Hist} (hq:B.At (fun v=>v.1≠q)) {d w w'}
      (hd:0≤d) (hw:w+d≤w') :
    (S.send (D.pow q d) w w').comap (t.sol B w')=t.sol B w
  sol_anti (m B):t.sol (m :: B)≤t.sol B
  sol_cons {m:Move D.K t.Cut} (h:t.Small m.X) (B) :
    t.sec B m.X≤t.sol (m :: B)
  sol_shift (m:Move D.K t.Cut) (B) {f:D.R} (hf:f.Good D.n) (hsc:f.Scalar)
      (hdiv:f.DivAt D.n m.v.2.rep m.d) {w w'} (hw:w+f.cost D.n≤w') :
    (S.send f w w').map (t.sol B w)≤t.sol (m :: B) w'
class Profiles:Prop where
  len_sec_le (B) {X} (hX:t.Small X) {a b} (hab:a≤b) :
    len (t.sec B X b)≤len (t.sec B X a)+(b - a)*len X
  sec_growth (B) {X} (hX:t.Small X) :
    Tendsto (fun w=>len (t.sec B X w) - w*len X) atTop (𝓝 (t.deg B X))
  cheap_top:t.Cheap ⊤
  cheap_bot:t.Cheap ⊥
  small_map {f:D.R} (hf:f.Good D.n) {X} (hX:t.Small X) :
    t.Small ((t.act f).map X)
  small_comap {f:D.R} (hf:f.Good D.n) {Y} (hY:t.Small Y) :
    t.Small ((t.act f).comap Y)
  deg_grade {f:D.R} (hf:f.Good D.n) {B:t.Hist} (hB:B.On (t.Stable f))
      {X Y} (hX:t.Small X) (hY:t.Small Y) :
    let K:=X⊓(t.act f).comap Y
    let I:=(t.act f).map X⊔Y
    t.deg B X+t.deg B Y≤t.deg B K+t.deg B I+f.cost D.n*(len I - len Y)
class HN:Prop where
  delay_good (B):(t.delay B).Good
  opt_span (B s):t.Opt B s (t.span (t.sol B) s)
  sp_hn {B:t.Hist} (hB:B.On t.Sp) (s):t.Sp (t.hn B s)
  stable_hn {f:D.R} (hf:f.Good D.n) (hz:f.cost D.n≤0)
      {B:t.Hist} (hB:B.On (t.Stable f)) (s) :
    t.Stable f (t.hn B s)
  close_history {B:t.Hist} (hB:B.On t.Adm) {ε:ℝ} (hε:0<ε) :
    ∃ δ>0, ∀ f:t.Cut→t.Cut,
      B.On (fun X=>t.Adm (f X)∧dist (f X) X<δ) →
        (∀ w,dist (t.sol (B.instCut f) w) (t.sol B w)<ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)
class Valid:Prop extends Register t,Saturation t,Generation t,Digits t,Vertical t,
  Solutions t,Profiles t,HN t,Colors t
export Colors (exists_color)
export Register (total_cut act_one act_add act_mul len_act_range take_bot take_top take_inf
  take_sup len_take take_act)
export Saturation (generic_inf generic_sup len_le_generic tendsto_generic module_sat deg_sat
  sat_inf generic_sat_le generic_sat le_sat le_sat_of_small sat_act comap_sat_scalar stable_scalar
  generic_map_le)
export Generation (module_gen gen_le gen_self len_gen len_support span_mono gen_cover)
export Digits (digit_self digit_ker digit_prefix digit_integral digAct_integral digit_act read_sat
  len_read deg_read read_mono read_map len_digAct_map_read_crt read_cheap read_rebate)
export Vertical (vert_rank rank_red red_mono red_cheap)
export Solutions (sol_nil deg_sol module_sol prefixClosed_sol sol_act sol_gate comap_sol_block
  sol_anti sol_cons sol_shift)
export Profiles (len_sec_le sec_growth cheap_top cheap_bot small_map small_comap deg_grade)
export HN (delay_good opt_span sp_hn stable_hn close_history)
end Tape
class TapeTheory:Prop where
  exists_valid {D:Script} (S:Square D):∃ t:Tape S,t.Valid
namespace Square
variable [TapeTheory] (S:Square D)
def tape:=(TapeTheory.exists_valid S).choose
instance:S.tape.Valid:=(TapeTheory.exists_valid S).choose_spec
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj OAI.NumberTheory.RankCircuits NSA
open WC.Bundle
namespace Cabinet
variable {D:Script} (C:Cabinet D)
lemma deg_le_mass (s) (w) (h:Function.Surjective (C.ev s w)) (X) :
    ((C.slot s).can w).deg X ≤ ↑((C.slot s).can w).mass:=by
  have h₁:=(C.ev_integral s w).rebate ⊤ X ∅ 0 (by simp)
  rw [Finset.sum_empty,WithBot.coe_zero,add_zero,add_zero,
    (C.neutral w).top,zero_add,Hom.map_top,Hom.range_eq_top.mpr h,top_sup_eq,
    deg_top] at h₁
  exact h₁.trans (add_le_of_nonpos_left ((C.neutral w).le _))
lemma deg_shrunk_le (s p w X) :
    (C.shrunk s p w).deg X≤((C.slot s).can w).deg X:=by
  have i:=((C.slot s).can w).integral_shrink _ (C.shrink_fin s p) (C.shrink_le s p)
  exact (i.map_inj (fun _ _ h=>h) X).trans_eq
    (congrArg ((C.slot s).can w).deg (Hom.id_map X))
lemma ordinary_lb (s:C.menu) {c:ℝ}
    (h:∀ X,((C.slot s).can s.val.width).deg X ≤ ↑(C.ordinary s+c)) :
    -c≤C.ordinary s:=by
  rw [neg_le_iff_add_nonneg, ← WithBot.coe_le_coe]
  exact ((C.slot s).can s.val.width).deg_bot.symm.le.trans (h ⊥)
lemma extra_lb (s:C.menu) (p) {c:ℝ}
    (h:∀ X,((C.slot s).can s.val.width).deg X ≤ ↑(C.ordinary s+c)) :
    -c≤C.extra s p:=by
  rw [extra,le_sub_comm,sub_neg_eq_add,price]
  have hle:=(C.deg_shrunk_le s p _ (C.probe s p)).trans (h _)
  revert hle
  cases (C.shrunk s p s.val.width).deg (C.probe s p) with
  | bot=>intro;exact neg_le_iff_add_nonneg.mp (C.ordinary_lb s h)
  | coe _=>exact WithBot.coe_le_coe.mp
end Cabinet
namespace Square
variable {D:Script} (S:Square D)
lemma deg_le_ordinary (s:S.menu) (X) :
    ((S.slot s).can s.val.width).deg X ≤ ↑(S.ordinary s) :=
  S.deg_le_mass s _ (S.ev_bijective s).2 X
lemma ordinary_nonneg (s):0≤S.ordinary s:=by
  apply WithBot.coe_le_coe.mp
  rw [WithBot.coe_zero]
  exact ((S.slot s).can s.val.width).deg_bot.symm.le.trans (S.deg_le_ordinary s ⊥)
lemma extra_nonneg (s p):0≤S.extra s p:=by
  rw [← neg_zero]
  exact S.extra_lb s p (by simpa using S.deg_le_ordinary s)
lemma fee_nonneg (f):0≤S.fee f :=
  S.all_fee (P:=(0 ≤ ·)) le_rfl S.ordinary_nonneg S.extra_nonneg f
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj OAI.NumberTheory.RankCircuits NSA
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} (C:Cabinet D) (s:C.menu)
variable {ι:Type} (b:(Arr D.S (fixed ι))) (t:ι→Option Stamp)
lemma suffix_cases (t:Option Stamp) :
    C.suffix s t = ⊤ ∨ ∃ v:C.menu,v.val.Thin s.val∧C.suffix s t=(C.res s v).ker:=by
  rw [suffix]
  cases h:Fee.request C.menu s.val t with
  | none=>exact .inl rfl
  | some v=>exact .inr ⟨_,(Fee.request_spec h).2,rfl⟩
lemma act_suffix (t) {A:D.Bop} (h:A.Rat) :
    ((C.slot s).act A).Stable (C.suffix s t):=by
  rcases C.suffix_cases s t with e | ⟨v,hv,e⟩
  · exact e.symm ▸ Hom.Stable.top
  · rw [e, ← Hom.comap_bot]
    exact Hom.Stable.bot.comap (C.res_act hv h).symm
lemma block_suffix (i:ι) (v) :
    ((C.slot s).block b i).Stable (C.suffix s v) :=
  C.act_suffix s v (D.rat_lift (Op.rat_block ..))
lemma split_suffix (t):(C.slot s).Split (C.suffix s t) :=
  fun _=>C.act_suffix s t (D.rat_proj _)
lemma row_le_web (i) :
    ((C.slot s).block b i).map (C.suffix s (t i))≤C.web s b t :=
  le_iSup (fun i=>((C.slot s).block b i).map (C.suffix s (t i))) i
lemma map_web (i) :
    ((C.slot s).block b i).map (C.web s b t) =
      ((C.slot s).block b i).map (C.suffix s (t i)) :=
  ((C.slot s).block_ortho b).map_iSup_map _ i
lemma block_web (i) :
    ((C.slot s).block b i).Stable (C.web s b t):=by
  rw [Hom.Stable,C.map_web]
  exact C.row_le_web ..
lemma mem_web [Finite ι] (x) :
    x∈C.web s b t ↔ ∀ i,(C.slot s).block b i x∈C.suffix s (t i):=by
  constructor
  · intro hx i
    have hi:=C.block_suffix s b i (t i)
    rw [Hom.Stable, ← C.map_web] at hi
    exact Hom.map_le.mp hi hx
  · intro h
    let:=Fintype.ofFinite ι
    rw [← Hom.one_apply x, ← (C.slot s).sum_block b,Hom.sum_apply]
    apply (C.web s b t).sg.sum_mem
    intro i _
    refine C.row_le_web s b t i (Hom.mem_map.mpr ⟨_,h i,?_⟩)
    rw [← Hom.mul_apply,((C.slot s).block_ortho b).sq]
lemma web_mono {t t':ι→Option Stamp} (h:∀ i,C.suffix s (t i)≤C.suffix s (t' i)) :
    C.web s b t≤C.web s b t' :=
  iSup_mono fun i=>Hom.map_mono _ (h i)
variable (p:Fee.Probe D)
lemma probe_eq_comap :
    C.probe s p=((C.slot s).act p.B).comap (C.web s p.block p.thinner):=by
  apply Cut.ext;intro x
  rw [probe,Hom.mem_map,Hom.mem_comap]
  exact ⟨by
    rintro ⟨y,h,rfl⟩
    rwa [← Hom.mul_apply,p.comp_BA,Hom.one_apply],
    fun h=>⟨_,h,by rw [← Hom.mul_apply,p.comp_AB,Hom.one_apply]⟩⟩
end OAI.NumberTheory.RFS.Cabinet
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {I:Type} {D:Script}
abbrev requestAt {A:I→Cabinet D} {M:Menu}
    (h:∀ i,M≤(A i).menu) (t:M) (i:I):(A i).menu :=
  ⟨_,h i t.prop⟩
structure ScoreScale.FitsCabinet (s:ScoreScale I) (A:I→Cabinet D) (M:Menu):Prop where
  sub:∀ i,M≤(A i).menu
  reads_V (w):s.Reads (fun i=>((A i).V w).obj.vol) (max w 0)
  reads_slot (t:M) :
    s.Reads (fun i=>((A i).slot (requestAt sub t i)).obj.vol) t.val.width
  fee_bound (t:M):s.Bound (fun i=>(A i).ordinary (requestAt sub t i))
  surj (t:M):∃ w, ∀ᶠ i in s.filter,Function.Surjective ((A i).ev (requestAt sub t i) w)
structure CabinetPortal (s:ScoreScale I) (A:I→Cabinet D) (S:Square D) where
  sub:∀ i,S.menu≤(A i).menu
  cold:StagePortal s (fun i=>(A i).W.C) S.W.C
  vLink (w):cold.Link (fun i=>((A i).V w).obj) (S.V w).obj
  sLink (t):cold.Link (fun i=>((A i).slot (requestAt sub t i)).obj) (S.slot t).obj
  map_ev (t w):(vLink w).map (sLink t) (fun i=>(A i).ev (requestAt sub t i) w)=S.ev t w
  map_send (T w w') :
    (vLink w).map (vLink w') (fun i=>(A i).send T w w')=S.send T w w'
  map_act (t T) :
    (sLink t).map (sLink t) (fun i=>((A i).slot (requestAt sub t i)).act T) =
      (S.slot t).act T
  map_res (t r) :
    (sLink t).map (sLink r) (fun i=>(A i).res (requestAt sub t i) (requestAt sub r i)) =
      S.res t r
  neutral (w X) :
    (∀ᶠ i in s.filter,((A i).V w).Neutral (X i))→(S.V w).Neutral ((vLink w).cut X)
  cal (t X) :
    (∀ᶠ i in s.filter,((A i).slot (requestAt sub t i)).Cal (X i)) →
      (S.slot t).Cal ((sLink t).cut X)
  fee_le {f:Fee D} {b}:f.Valid S.menu→s.Reads (fun i=>(A i).fee f) b→S.fee f≤b
class CabinetPortalTheory:Prop where
  create {I:Type} {D:Script} {s:ScoreScale I} {A:I→Cabinet D} {M:Menu} :
    s.Free→ScoreScale.FitsCabinet s A M →
    ∃ S:Square D,S.menu=M∧Nonempty (CabinetPortal s A S)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Function
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} {s:Stamp}
namespace Script
variable (D)
lemma safe_gates {H:Subgroup Gate} {g} (h:∀ σ,g σ∈H) :
    (D.gates g).Safe H :=
  fun _=>(Op.supported_gate _).mono (Set.singleton_subset_iff.mpr (h _))
lemma valid_gates {p} (u:FinEmb D.K p) {H:Subgroup Gate} {g}
    (h:∀ σ,g σ∈H):(D.gates g).Valid u H :=
  (D.good_gates g).valid (D.safe_gates h) u
end Script
namespace Board.Eye
variable {P:Board D W s} (e:P.Eye) {g:D.Br→Gate}
lemma valid_gates (h:∀ σ,g σ∈e.safe):e.Valid (D.gates g) :=
  D.valid_gates _ h
variable [W.Sound]
lemma sees_gates (h:∀ σ,g σ∈e.safe):Bijective (e.see (D.gates g)):=by
  apply e.see_bijective_of_left_inverse (f:=e.see (D.gates g⁻¹))
  rw [← e.see_mul (e.valid_gates (g:=g⁻¹) (fun σ=>e.safe.inv_mem (h σ))) (e.valid_gates h),
    ← map_mul,inv_mul_cancel,map_one,e.see_one]
lemma grade:Grade e.depth e.trace where
  nonneg:=e.depth_nn
  mono:=e.trace_mono
  top:=e.trace_top
  len_eq:=e.len_trace
variable [FlagTheory.{1}]
abbrev iris (x:F P.obj.Cut):=pushF e.trace x
lemma cut_iris (x t):cut (e.iris x) t=e.trace (cut x t) :=
  e.grade.toPush.cut_push ..
lemma dist_sq (x y):dist (e.iris x) (e.iris y)^2≤e.depth*dist x y^2 :=
  e.grade.toPush.dist_push_sq_le ..
lemma iris_warp {T} (h:e.Valid T) (hb:Bijective (P.act T)) (hs:Bijective (e.see T)) (x) :
    e.iris (warp (P.act T) x)=warp (e.see T) (e.iris x):=by
  apply cut_ext
  intro t
  rw [e.cut_iris,cut_warp hb,cut_warp hs,e.cut_iris,e.map_trace h hs]
lemma iris_unwarp {T} (h:e.Valid T) (hb:Bijective (P.act T)) (hs:Bijective (e.see T)) (x) :
    e.iris (unwarp (P.act T) x)=unwarp (e.see T) (e.iris x):=by
  apply (isometry_warp (e.see T)).injective
  rw [← e.iris_warp h hb hs,warp_unwarp,warp_unwarp]
lemma iris_route (h:∀ σ,g σ∈e.safe) (x) :
    e.iris (P.route g x)=warp (e.see (D.gates g)) (e.iris x) :=
  e.iris_warp (e.valid_gates h) (P.gates_bijective g) (e.sees_gates h) x
end Board.Eye
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj
lemma Tower.Sub.idx_gap {H:Stage} {M:H.Motion} {T:Tower M}
    (U:T.Sub) {L K P:T.Lat} (h:K≤P) (h':P≤L) :
    U.idx L P=gap (U.cut L K) (P.cut L K)/M.unit:=by
  let f:=Lat.trim (le_refl L) h
  have he:f.ker=P.cut L K:=Lat.ker_trim le_rfl h
  have hg:f.map (U.cut L K)=U.cut L P:=U.rigid.cut_right h
  rw [U.idx_of_le h', ← hg,Hom.len_map,he]
namespace Board.Eye
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} {s:Stamp} {P:Board D W s}
variable (e:P.Eye)
abbrev film (L:(P.loc e.v).Lat):e.bar.Cut:=L.cut e.lat e.tail
abbrev gain (L:(P.loc e.v).Lat) (X:P.obj.Cut):=(P.red e.v X).idx e.lat L
variable {L K:(P.loc e.v).Lat}
lemma gain_eq (hl:e.tail≤L) (hh:L≤e.lat) (X) :
    e.gain L X=gap (e.trace X) (e.film L):=by
  rw [gain,Tower.Sub.idx_gap _ hl hh,W.unit,div_one]
  rfl
lemma map_film_le {A:D.Bop} (a:e.Valid A) (h:(P.hot e.v A).Sends L K) :
    (e.see A).map (e.film L)≤e.film K:=by
  intro _ hx₀
  obtain ⟨_,hy,rfl⟩:=Hom.mem_map.mp hx₀
  obtain ⟨x,hx,rfl⟩:=Tower.Lat.mem_cut.mp hy
  exact Tower.Lat.mem_cut.mpr ⟨_,h hx,(e.see_cls a x).symm⟩
variable [W.Sound]
lemma gap_trace (X Y):gap (e.trace X) (e.trace Y)≤e.depth*gap X Y:=by
  rw [gap,e.len_trace,gap,mul_sub, ← e.len_trace (X⊓Y)]
  exact sub_le_sub_left (len_mono
    (le_inf (e.trace_mono inf_le_left) (e.trace_mono inf_le_right))) _
lemma gain_le (hl:e.tail≤L) (hh:L≤e.lat) (X) :
    e.gain L X≤e.depth*len X:=by
  rw [e.gain_eq hl hh, ← e.len_trace]
  exact sub_le_self _ (Cut.len_nonneg _)
lemma gain_transfer {A:D.Bop} (a:e.Valid A)
    (hl:e.tail≤L) (hm:L≤K) (hh:K≤e.lat)
    {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom e.bar e.bar)}
    (hf:f*e.see A=1) (hmaps:f.map (e.film L)≤e.film K)
    {X Z} (h:(P.act A).map Z≤X) (Y) :
    e.gain K Y - e.gain L X≤e.depth*gap Y Z:=by
  rw [sub_le_iff_le_add,e.gain_eq (hl.trans hm) hh,e.gain_eq hl (hm.trans hh)]
  refine (gap_triangle _ (e.trace Z) _).trans (add_le_add (e.gap_trace Y Z) ?_)
  have le:=f.map_mono (e.map_trace_le a h)
  rw [← Hom.mul_map,hf,Hom.one_map] at le
  exact (gap_mono_left le _).trans ((gap_anti_right _ hmaps).trans (f.gap_map_le_map ..))
end Board.Eye
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Stamp
lemma ram_nonneg (s:Stamp) (D:OAI.NumberTheory.RFS.Script) (q):0 ≤ s.ram D q:=by
  unfold ram
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) s.t_pos.le) (diffLog_nonneg ..)) s.pos.le
lemma ram_eq_zero (s:Stamp) {D:OAI.NumberTheory.RFS.Script} {q} (h:Unram D.K q) :
    s.ram D q=0:=by simp [ram,h.diffLog_eq]
end OAI.NumberTheory.RankCircuits.Square.Stamp
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
namespace Plate
variable (P:Plate D W s)
lemma enf_eq {u:FinPlace D.K} (hu:Unram D.K u.1):P.enf u=P.base u :=
  le_antisymm (by simpa [s.ram_eq_zero hu] using P.ram u) (P.le_enf u)
lemma fee_sep_id (w w') :
    (P.sep w).Fee (P.sep w') P.obj.id (max (w-w') 0*P.capacity):=by
  unfold Board.sep
  rw [Bundle.fee_modify_iff]
  · exact P.fee_id ..
  · exact fun u => .inr ⟨_,⟨P.sync_id u w w',fun _ h=>h⟩,fun _ h=>h⟩
namespace Full
variable {P} (H:P.Full)
include H
lemma sends_base_unram {T:D.Bop} (ht:T.Rat) {u:FinPlace D.K} (hu:Unram D.K u.1)
    (hi:T.IntegralAt u.2) :
    (P.hot u T).Sends (P.base u) (P.base u):=by
  rw [← P.enf_eq hu]
  exact H.enf_maps ht u hi
variable {u:FinPlace D.K}
lemma sends_enf_good {T:D.Bop} (ht:T.Good) (u) :
    (P.hot u T).Sends (P.enf u) (P.enf u) :=
  H.enf_maps ht.rat u (ht.integralAt _)
lemma sends_proj (A) (hu:Unram D.K u.1) :
    (P.hot u (D.proj A)).Sends (P.base u) (P.base u):=by
  rw [← P.enf_eq hu]
  exact H.sends_enf_good (D.good_proj A) u
lemma sends_shift_enf {T:D.Bop} (ht:T.Rat) {d} (hi:T.DivAt u.2 d) :
    (P.hot u T).Sends (P.enf u) (P.shift u d (P.enf u)):=by
  intro x hx
  rw [P.mem_shift, ← Hom.mul_apply,Board.power, ← P.hot_mul (D.rat_lift (D.rat_pow ..)) ht]
  exact H.enf_maps ((D.rat_lift (D.rat_pow ..)).mul ht) u hi hx
lemma sends_lo {T:D.Bop} (ht:T.Rat) {d} (hi:T.DivAt u.2 d) :
    (P.hot u T).Sends (P.base u) ((P.base u).down (s.lo u.1 d - s.ram D u.1)):=by
  have h:P.shift u d (P.enf u)≤(P.base u).down (s.lo u.1 d - s.ram D u.1):=by
    have k:=(P.shift_mono u d (P.ram u)).trans (P.shift_lo u d)
    rw [P.shift_down] at k
    simpa [Lat.down_down,sub_eq_add_neg] using Lat.down_mono (-s.ram D u.1) k
  exact fun _ hx=>h (H.sends_shift_enf ht hi (P.le_enf _ hx))
lemma sends_lo_unram {T:D.Bop} (ht:T.Rat) {d} (hu:Unram D.K u.1)
    (hi:T.DivAt u.2 d) :
    (P.hot u T).Sends (P.base u) ((P.base u).down (s.lo u.1 d)):=by
  simpa [s.ram_eq_zero hu] using H.sends_lo ht hi
lemma integral_sep_vert {T:D.R} (ht:T.Good D.n) {w w'} (hw:w+T.cost D.n≤w') :
    (P.sep w).Integral (P.sep w') (P.vert T):=by
  have h:(P.can w).Integral (P.can w') (P.vert T):=H.integral ht _ _ hw
  unfold Board.sep
  refine Bundle.Integral.modify (A:=P.can w) (B:=P.can w')
    P.enf P.enf P.enf_fin P.enf_fin h ?_
  intro u
  have s:(P.can w).Sync (P.can w') (P.vert T) u _ :=
    P.sync (D.rat_lift ht.rat) w w' u
  rw [s.hot]
  exact H.sends_enf_good (D.good_lift ht) u
lemma integral_sep {T:D.Bop} (ht:T.Good) {c} (hc:T.Costs c)
    {w w'} (hw:w+c≤w') :
    (P.sep w).Integral (P.sep w') (P.act T):=by
  rw [← D.sum_single T,P.act_sum _ (fun σ _=>D.rat_single σ (ht.rat σ))]
  refine Bundle.Integral.sum (A:=P.sep w) (B:=P.sep w') ?_
  intro σ _
  rw [P.act_single _ (ht.rat σ)]
  have h:(P.sep w').Integral (P.sep w') (P.pr {σ}):=H.integral_pr σ w'
  exact h.comp (H.integral_sep_vert (ht σ) ((add_le_add_right (hc σ) w).trans hw))
lemma fee_sep {T:D.Bop} (ht:T.Good) {c} (hc:T.Costs c) (w w') :
    (P.sep w).Fee (P.sep w') (P.act T) (max (w+c-w') 0*P.capacity) :=
  (P.fee_sep_id (w+c) w').comp_integral (H.integral_sep ht hc le_rfl)
lemma fee_vert {T:D.R} (ht:T.Good D.n) (w w') :
    (P.can w).Fee (P.can w') (P.vert T) (max (w+T.cost D.n - w') 0*P.capacity) :=
  (P.fee_id (w+T.cost D.n) w').comp_integral (H.integral ht w _ le_rfl)
private lemma rational_good {T:D.Bop} (ht:T.Good) (w w') :
    (P.can w).Rational (P.can w') (P.act T):=by
  obtain ⟨c,hc⟩:=(Set.finite_range (fun σ=>(T σ).cost D.n)).bddAbove
  have hk:T.Costs c:=fun σ=>hc (Set.mem_range_self σ)
  exact (Bundle.rational_modify_iff (P.can w) (P.can w') (h:=P.enf_fin) (i:=P.enf_fin)).mp
    (H.fee_sep ht hk w w').rational
lemma rational {T:D.Bop} (ht:T.Rat) (w w') :
    (P.can w).Rational (P.can w') (P.act T):=by
  obtain ⟨x,hx,hg,h⟩:=Op.rat_common (s:=Finset.univ) (fun σ _=>ht σ)
  have h':(D.lift (Op.scalar x)*T).Good:=fun σ=>h σ (Finset.mem_univ _)
  have r:=H.rational_good h' w w'
  have s:=H.rational_good (D.good_lift hg) w' w'
  have l:P.vert (Op.scalar x⁻¹)*P.vert (Op.scalar x)=1:=by
    rw [← P.vert_mul hg.rat.inv hg.rat, ← Op.scalar_mul,inv_mul_cancel₀ hx,
      Op.scalar_one,BAction.vert_one]
  have k:P.vert (Op.scalar x)*P.vert (Op.scalar x⁻¹)=1:=by
    rw [← P.vert_mul hg.rat hg.rat.inv, ← Op.scalar_mul,mul_inv_cancel₀ hx,
      Op.scalar_one,BAction.vert_one]
  have v:(P.can w').Rational (P.can w') (P.vert (Op.scalar x⁻¹)) :=
    s.inverse (DFunLike.congr_fun l) (DFunLike.congr_fun k)
  rw [P.act_mul (D.rat_lift hg.rat) ht] at r
  have e:(P.can w).Rational (P.can w') (P.vert (Op.scalar x⁻¹) *
      (P.vert (Op.scalar x)*P.act T)) :=
    v.comp r
  rwa [← mul_assoc,l,one_mul] at e
lemma rational_pr (A) (w w') :
    (P.can w).Rational (P.can w') (P.pr A) :=
  H.rational (D.rat_proj A) w w'
lemma specRank:SpecRank D.n P.vert where
  add:=P.vert_add
  mul:=P.vert_mul
  one:=P.vert_one
  range ht hp:=H.rank_vert hp ht
end Full
namespace Good
variable {P} {X:P.obj.Cut}
lemma map (hx:P.Good X) (H:P.Full) {T:D.Bop} (h:T.Rat) :
    P.Good ((P.act T).map X) :=
  (H.rational h 0 0).map hx
lemma comap (hx:P.Good X) (H:P.Full) {T:D.Bop} (h:T.Rat) :
    P.Good ((P.act T).comap X) :=
  (H.rational h 0 0).comap hx
lemma branch (hx:P.Good X) (H:P.Full) (σ):P.Good (P.branch σ X) :=
  hx.map H (D.rat_proj _)
end Good
end Plate
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
namespace Plate
variable (P:Plate D W s)
lemma quote_pow {w c e} {X:P.obj.Cut} (h:(P.can w).Quote X c e) (q x) :
    (P.can (w+x)).Quote ((P.vert (D.pow q x)).map X) (c+s.lo q x) e:=by
  have k:=h.map (P.integral_twist q x w)
  have k':=Bundle.Quote.restore (A:=P.can (w+x))
    (L:=P.tiltBases (D.fiber q) x) (hl:=P.tiltBases_fin (D.fiber q) x) k
    (D.fiber q) (fun u hu=>ite_eq_right hu) (fun _=>s.lo q x)
    (fun u hu=>by
      rw [Board.tiltBases,ite_eq_left hu, ← (D.mem_fiber _ _).mp hu]
      exact P.shift_lo ..)
  rwa [← Finset.sum_mul,D.sum_fiber_wt,one_mul] at k'
end Plate
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Filter OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open WC.Bundle
variable {D:Script} (C:Cabinet D) {s t:C.menu}
lemma res_fee (h:t.val.Thin s.val) (w:ℝ)
    (hw:Function.Surjective (C.ev s w)) :
    ((C.slot s).can w).Fee ((C.slot t).can w) (C.res s t)
      ((C.slot s).can w).mass:=by
  have a:=Integral.prod (C.ev_integral s w) (C.ev_integral t w)
  have d:=a.map ⊤
  have e:((C.ev s w).prod (C.ev t w)).range=(C.res s t).graph:=by
    apply Cut.ext;rintro ⟨x,y⟩
    rw [Hom.mem_range]
    change _↔C.res s t x=y
    rw [←C.res_ev h]
    constructor
    · rintro ⟨z,e⟩;cases e;rfl
    · rintro rfl
      obtain ⟨z,rfl⟩:=hw x
      exact ⟨z,rfl⟩
  rw [(C.neutral w).top,Hom.map_top,e] at d
  rw [WC.Bundle.Fee,deg_top]
  exact le_add_of_nonneg_left (d.trans (add_le_of_nonpos_left ((C.neutral w).le _)))
lemma res_rational (h:t.val.Thin s.val) (w w':ℝ) :
    ((C.slot s).can w).Rational ((C.slot t).can w') (C.res s t):=by
  obtain ⟨x,hx⟩:=C.surj s
  exact (((C.slot t).fee_id x w').rational.comp (C.res_fee h x hx).rational).comp
    ((C.slot s).fee_id w x).rational
lemma spec_res (h:t.val.Thin s.val) (w w') (u) :
    ((C.slot s).can w).Spec ((C.slot t).can w') (C.res s t) u (C.rhot s t u) :=
  ⟨C.rsync h w w' u,C.rhot_base h u⟩
lemma inter_res (h:t.val.Thin s.val) :
    (C.slot s).Inter (C.slot t).toBoard (C.res s t) :=
  fun _ _=>C.res_act h (D.rat_lift (D.rat_pow ..))
end OAI.NumberTheory.RFS.Cabinet
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
structure Board.Olden (P:Board D W s):Prop where
  rank_vert {T:D.R}:T.Pure→T.Rat D.n →
    len (P.vert T).range=P.obj.vol*T.rank
  integral {T:D.R} (h:T.Good D.n) (w w':ℝ) (hc:w+T.cost D.n≤w') :
    (P.can w).Integral (P.can w') (P.vert T)
  enf_maps {T:D.Bop}:T.Rat → ∀ u,T.IntegralAt u.2 →
    (P.hot u T).Sends (P.enf u) (P.enf u)
  base_maps {T:D.Bop}:T.Rat → ∀ u,T.IntegralAt u.2→T.BlockConst u.2 →
    (P.hot u T).Sends (P.base u) (P.base u)
namespace Board.Olden
variable {P:Board D W s} (h:P.Olden)
include h
omit [W.Sound]
lemma sep_spec {T:D.Bop} (k:T.Good) (w w' u) :
    (P.sep w).Spec (P.sep w') (P.act T) u (P.hot u T) :=
  ⟨P.sync k.rat w w' u,h.enf_maps k.rat u (k.integralAt _)⟩
lemma pow_other (u:FinPlace D.K) {q} (hq:q≠u.1) (d) :
    (P.hot u (D.lift (D.pow q d))).Sends (P.base u) (P.base u) :=
  h.base_maps (D.rat_lift (D.rat_pow ..)) u
    (fun _=>Op.integralAt_qpow_other _ _ _ _ hq) (D.blockConst_lift _ _)
lemma power (q w w' d) (hd:0≤d) (hw:w+d≤w') :
    (P.can w).Integral (P.can w') (P.vert (D.pow q d)) :=
  h.integral (D.good_pow q hd) w w' (by rwa [D.cost_pow q hd])
end Board.Olden
lemma Board.Olden.integral_sep {P:Board D W s} (h:P.Olden)
    {T:D.R} (k:T.Good D.n) (w w':ℝ) (hc:w+T.cost D.n≤w') :
    (P.sep w).Integral (P.sep w') (P.vert T) :=
  Bundle.Fee.modify _ _ _ _ (h.integral k w w' hc)
    (fun u=>⟨_,⟨P.sync (D.rat_lift k.rat) w w' u,h.base_maps (D.rat_lift k.rat) u
      ((D.good_lift k).integralAt _) (D.blockConst_lift _ _)⟩,
      (h.sep_spec (D.good_lift k) w w' u).sends⟩)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Terminal Stage
namespace WC.Bundle
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
lemma loss_rebate {A:W.Bundle} {X Y} (hx:A.Good X) (hy:A.Good Y)
    (s:Finset V) (d:ℝ) :
    A.price X+A.price Y + ∑ v∈s,wt v*loss (A.trace v d) X Y ≤
      A.price (X⊓Y)+A.price (X⊔Y):=by
  have h:=Sound.rebate A.integral_id X Y s (fun v=>loss (A.trace v d) X Y)
    (fun v _=>⟨_,d,A.spec_id v,by simp [Spec.defect,loss,A.bar_id]⟩)
  rw [Obj.Hom.id_comap,Obj.Hom.id_map,WithBot.coe_zero,add_zero,hx.price,hy.price,
    (hx.inf hy).price,(hx.sup hy).price] at h
  simpa only [← WithBot.coe_add,WithBot.coe_le_coe] using h
lemma lattice_good (A:W.Bundle):IsSublattice {x | A.Good x} :=
  ⟨fun _ h _=>Good.sup h,fun _ h _=>Good.inf h⟩
end WC.Bundle
namespace Assembly
structure Event (u:Param) (D:Script) (p:Nat.Primes) where
  ev:Finset (FinEmb D.K p)
  gate:FinEmb D.K p→Gate
  mass:D.g≤ev.card*(2*u.X^40)
namespace Event
variable {u:Param} {D:Script} {p:Nat.Primes} (E:Event u D p)
variable (S:Cabinet D) (d:ℝ)
lemma card_pos:0<(E.ev.card:ℝ):=by
  have:=u.X_pos
  exact pos_of_mul_pos_left (D.g_pos.trans_le E.mass) (by positivity)
lemma ne:E.ev.Nonempty:=Finset.card_pos.mp (by exact_mod_cast E.card_pos)
lemma rebate {x y} (hx:(S.V d).Good x) (hy:(S.V d).Good y) :
    let ht:=fun z => - (S.V d).price z
    ∑ i∈E.ev,loss ((S.V d).trace ⟨p,i⟩ u.P) x y ≤
      D.g*((ht x+ht y) - (ht (x⊓y)+ht (x⊔y))):=by
  let v:FinEmb D.K p ↪ FinPlace D.K:=⟨fun i=>⟨p,i⟩,by intro;simp⟩
  have h:=WC.Bundle.loss_rebate hx hy (E.ev.map v) u.P
  simp only [Finset.sum_map,Script.wt, ← Finset.mul_sum] at h
  dsimp only
  rw [← inv_mul_le_iff₀ D.g_pos]
  linarith! only [h]
set_option maxRecDepth 4200 in
set_option maxHeartbeats 850000 in
def probe:Probe.{1,1} {z | (S.V d).Good z} E.ev where
  lattice:=(S.V d).lattice_good
  bot_mem:=(S.V d).good_bot
  top_mem:=(S.V d).good_top
  ne:=E.ne
  g:=D.g
  hn:=D.g_pos.le
  ht x := - (S.V d).price x
  nn {x} hx:=by
    have h:=(S.neutral d).le x
    rw [WC.Bundle.Good.price hx] at h
    exact neg_nonneg.mpr (WithBot.coe_le_coe.mp h)
  ht_bot:=by rw [(S.V d).price_bot,neg_zero]
  ht_top:=by rw [(S.V d).price_top,(S.neutral d).mass,neg_zero]
  M i:=((S.V d).bar ⟨p,i⟩ u.P).Cut
  q i:=(S.V d).trace ⟨p,i⟩ u.P ∘ S.sendMotion d (E.gate i)
  r i:=(S.V d).trace ⟨p,i⟩ u.P
  p:=u.P
  pos:=u.P_pos
  gradeR i:=(S.V d).grade_trace _ u.P_pos.le
  gradeQ i:=by
    simpa only [mul_one] using ((S.V d).grade_trace ⟨p,i⟩ u.P_pos.le).comp
      (S.sendMotion d (E.gate i)).embed.toGrade
  inv i _ _ _ _:=by
    refine (S.send_gate_integral d (E.gate i)).dist_trace_map
      (S.send_gate_integral d (E.gate i)⁻¹) (fun x => ?_) _ u.P_pos.le _ _
    change (S.send (Op.gate ((E.gate i)⁻¹)) d d*S.send (Op.gate (E.gate i)) d d) x=_
    rw [← S.send_gate_mul,inv_mul_cancel,S.send_gate_one]
    rfl
  rebate:=E.rebate S d
lemma free {x y} (hx:(S.V d).Neutral x) (hy:(S.V d).Neutral y)
    (h:∀ i∈E.ev,S.sendMotion d (E.gate i) x=y) :
    (E.probe S d).link.Free x y :=
  (E.probe S d).free hx.good hy.good
    (neg_eq_zero.mpr hx.price) (neg_eq_zero.mpr hy.price)
    (fun i hi=>congrArg ((S.V d).trace _ _) (h i hi))
end Event
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Stage.Obj
variable {D:Script} (S:Square D) (q:Nat.Primes) {f g:D.R} {v w:ℝ}
def emit (d) (f:D.R) (w) :=
  (S.low q d _).comp (S.send f w (w+f.cost D.n))
lemma low_emit (d) (hf:f.Good D.n) (hw:v+f.cost D.n≤w) :
    (S.low q d w).comp (S.send f v w)=S.emit q d f v:=by
  rw [emit, ← S.low_prefix q d hw,Hom.assoc,S.one_comp_send hf hw le_rfl]
lemma emit_prefix (d) (hf:f.Good D.n) (hw:v≤w) :
    (S.emit q d f w).comp (S.send 1 v w)=S.emit q d f v:=by
  rw [emit,Hom.assoc,S.send_comp_one hf le_rfl hw,S.low_emit q d hf (add_le_add_left hw _)]
def lowAct (d) (f:D.R):=S.emit q d f d
lemma lowAct_integral (d) (hf:f.Good D.n) :
    (S.V d).Integral (S.V d) (S.lowAct q d f) :=
  (S.low_integral q _ _).comp (S.send_integral hf le_rfl)
lemma low_send (d) (hf:f.Good D.n) (hw:v+f.cost D.n≤w) :
    (S.low q d w).comp (S.send f v w)=(S.lowAct q d f).comp (S.low q d v):=by
  rcases le_total d 0 with h|hd
  · exact Hom.ext fun _=>(S.subsingleton_V h).elim ..
  refine S.eq_radix q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [S.low_emit q d hf hw,S.emit_prefix q d hf hv,Hom.assoc,S.low_left q hu hv,
      lowAct,S.emit_prefix q d hf hu]
  · have hs:u+f.cost D.n+d≤w:=by linarith
    rw [Hom.assoc (S.lowAct ..),S.low_right q hu,Hom.comp_zero,Hom.assoc,
      S.send_comm hf (D.good_pow q hd) ((D.scalar_pow ..).commute f).symm hw
        (D.wc_pow q hd hu) (D.wc_pow q hd hs) le_rfl,
      ← Hom.assoc,S.low_right q hs,Hom.zero_comp]
section Ring
variable (d:ℝ)
lemma lowAct_eq (hf:f.Good D.n) (hw:d+f.cost D.n≤w) :
    S.lowAct q d f=(S.low q d w).comp (S.send f d w) :=
  (S.low_emit q d hf hw).symm
lemma lowAct_one:S.lowAct q d 1=1:=by
  rw [S.lowAct_eq q d Op.good_one (D.wc_one le_rfl),S.low_self,S.send_one_self]
  rfl
lemma lowAct_add (hf:f.Good D.n) (hg:g.Good D.n) :
    S.lowAct q d (f+g)=S.lowAct q d f+S.lowAct q d g:=by
  let w:=max (d+f.cost D.n) (d+g.cost D.n)
  rw [S.lowAct_eq q d (hf.add hg) (show _≤w from
      D.wc_add hf hg (le_max_left ..) (le_max_right ..)),
    S.send_add hf hg (le_max_left ..) (le_max_right ..),Hom.comp_add,
    ← S.lowAct_eq q d hf (le_max_left ..),← S.lowAct_eq q d hg (le_max_right ..)]
lemma lowAct_mul (hf:f.Good D.n) (hg:g.Good D.n) :
    S.lowAct q d (f*g)=S.lowAct q d f*S.lowAct q d g:=by
  rw [S.lowAct_eq q d (hf.mul hg) (D.wc_mul hf hg le_rfl le_rfl),
    S.send_mul hf hg le_rfl le_rfl,← Hom.assoc,S.low_send q d hf le_rfl,Hom.assoc]
  rfl
lemma lowAct_zero:S.lowAct q d 0=0:=by
  simpa using (S.lowAct_add q d Op.good_zero Op.good_zero).symm
lemma lowAct_sub (hf:f.Good D.n) (hg:g.Good D.n) :
    S.lowAct q d (f-g)=S.lowAct q d f - S.lowAct q d g:=by
  rw [eq_sub_iff_add_eq, ← S.lowAct_add q d (hf.sub hg) hg,sub_add_cancel]
lemma lowAct_commute (hf:f.Good D.n) (hg:g.Good D.n) (h:Commute f g) :
    Commute (S.lowAct q d f) (S.lowAct q d g):=by
  rw [Commute,SemiconjBy,← S.lowAct_mul q d hf hg,h.eq,S.lowAct_mul q d hg hf]
end Ring
variable {d a b:ℝ}
lemma lowAct_pow_zero (hd:0≤d):S.lowAct q d (D.pow q d)=0:=by
  rw [S.lowAct_eq q d (D.good_pow q hd) (D.wc_pow q hd le_rfl),S.low_right q le_rfl]
lemma lowAct_pow_long (hd:0≤d) (ha:d≤a):S.lowAct q d (D.pow q a)=0:=by
  have hp:D.pow q a=D.pow q (a-d)*D.pow q d:=by rw [← D.pow_add,sub_add_cancel]
  rw [hp,S.lowAct_mul q d (D.good_pow q (sub_nonneg.mpr ha)) (D.good_pow q hd),
    S.lowAct_pow_zero q hd,mul_zero]
lemma low_low (ha:d≤a) (w) :
    (S.low q d a).comp (S.low q a w)=S.low q d w:=by
  rcases le_total d 0 with h|hd
  · exact Hom.ext fun _=>(S.subsingleton_V h).elim ..
  have hp:=hd.trans ha
  refine S.eq_radix q hp (fun u hu hw => ?_) (fun u hu => ?_)
  · rw [Hom.assoc,S.low_left q hu hw,S.low_prefix q d hu,S.low_prefix q d hw]
  · rw [Hom.assoc,S.low_right q hu,Hom.comp_zero,
      S.low_send q d (D.good_pow q hp) (D.wc_pow q hp hu),S.lowAct_pow_long q hd ha,
      Hom.zero_comp]
lemma low_lowAct (ha:d≤a) (hf:f.Good D.n) :
    (S.low q d a).comp (S.lowAct q a f)=(S.lowAct q d f).comp (S.low q d a):=by
  rw [S.lowAct_eq q a hf le_rfl,← Hom.assoc,S.low_low q ha,S.low_send q d hf le_rfl]
lemma lowAct_pow (ha:0≤a) (hd:0≤d) (hb:a+d=b) :
    S.lowAct q b (D.pow q d)=(S.send (D.pow q d) a b).comp (S.low q a b):=by
  refine S.eq_radix q ha (fun u hu hw => ?_) (fun u hu => ?_)
  · have hv:u+d≤b:=by linarith
    rw [Hom.assoc,S.low_left q hu hw,S.send_comp_one (D.good_pow q hd)
      (D.wc_pow q hd hb.le) hu,← S.low_short q hw,
      ← S.low_send q b (D.good_pow q hd) (D.wc_pow q hd hv),S.low_self]
    rfl
  · have e:S.send (D.pow q a) u b =
        (S.lowAct q b (D.pow q a)).comp (S.low q b u):=by
      rw [← S.low_send q b (D.good_pow q ha) (D.wc_pow q ha hu),S.low_self]
      rfl
    rw [Hom.assoc,S.low_right q hu,Hom.comp_zero,e,← Hom.assoc]
    change (_*_:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V b).obj) ((S.V b).obj))).comp _=_
    rw [← S.lowAct_mul q b (D.good_pow q hd) (D.good_pow q ha),
      ← D.pow_add,add_comm d,hb,S.lowAct_pow_zero q (by linarith),Hom.zero_comp]
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj Tower
variable {D:Script} {S:Square D} (t:Tape S)
variable {X Y:t.Cut}
lemma deg_diff_mono {A B} (h:∀ v,t.lat A v≤t.lat B v)
    (k:∀ v,t.red v X≤t.red v Y) :
    t.deg B X - t.deg A X≤t.deg B Y - t.deg A Y:=by
  rw [deg_sub,deg_sub, ← sub_nonneg, ← finsum_sub_distrib
    (t.idx_support_finite ..) (t.idx_support_finite ..)]
  exact finsum_nonneg fun v=>sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Sub.idx_mono (k v) (h v)) v.2.weight_pos.le)
lemma deg_cons_rank {m:Move D.K t.Cut}
    (h:t.red m.v m.X≤t.red m.v X) (B) :
    t.deg (m :: B) X=t.deg B X -
      m.cost*((t.red m.v X).rank - (t.red m.v m.X).rank):=by
  rw [deg_cons,Sub.idx_move h m.nonneg,Move.cost]
  ring
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Stage.Obj
variable {D:Script} (S:Square D) {s w d e:ℝ}
private lemma gen_pair (T) {p q:D.R}
    (hp:p.Good D.n) (hq:q.Good D.n) (sp:p.Scalar) (sq:q.Scalar)
    (wp:(s+d)+p.cost D.n≤w) (wq:(s+e)+q.cost D.n≤w)
    (hl:w ≤ s+d+e)
    (h:∀ f:D.R,f.Good D.n→f.cost D.n≤d+e →
      ∃ g r:D.R,f=p*g+q*r∧g.Good D.n∧r.Good D.n ∧
        g.cost D.n≤d∧r.cost D.n≤e∧g.Like f∧r.Like f) :
    S.gen T s w =
      (S.send p (s+d) w).map (S.gen T s (s+d))⊔(S.send q (s+e) w).map (S.gen T s (s+e)):=by
  refine le_antisymm ((S.gen_le_iff ..).mpr ?_)
    (sup_le (S.module_gen T s hp sp wp) (S.module_gen T s hq sq wq))
  intro f hf sc hw
  obtain ⟨g,r,hf',hg,hr,wg,wr,lg,lr⟩:=h f hf (by linarith)
  have sg:=add_le_add_right wg s
  have sr:=add_le_add_right wr s
  rw [hf',S.send_add (hp.mul hg) (hq.mul hr) (D.wc_mul hp hg wp sg) (D.wc_mul hq hr wq sr),
    S.send_mul hp hg wp sg,S.send_mul hq hr wq sr]
  apply Hom.add_map_le
  · rw [Hom.comp_map]
    exact le_sup_of_le_left (Hom.map_mono _ (S.map_le_gen T hg (lg.scalar sc) sg))
  · rw [Hom.comp_map]
    exact le_sup_of_le_right (Hom.map_mono _ (S.map_le_gen T hr (lr.scalar sc) sr))
lemma gen_radix (T q) (hd:0≤d) (he:0≤e) (hw:w=s+d+e) :
    S.gen T s w =
      (S.send 1 (s+d) w).map (S.gen T s (s+d)) ⊔
      (S.send (D.pow q d) (s+e) w).map (S.gen T s (s+e)) :=
  S.gen_pair T Op.good_one (D.good_pow q hd) Op.scalar_one' (D.scalar_pow ..)
    (D.wc_one (by linarith)) (D.wc_pow q hd (by linarith)) hw.le fun f hf hc=>by
      simp only [one_mul]
      exact hf.radix q hd he hc
lemma gen_pair_pow (T) {p q:Nat.Primes} (hp:p≠q)
    (hd:0≤d) (he:0≤e) (hw:w=s+d+e) :
    S.gen T s w =
      (S.send (D.pow q e) (s+d) w).map (S.gen T s (s+d)) ⊔
      (S.send (D.pow p d) (s+e) w).map (S.gen T s (s+e)) :=
  S.gen_pair T (D.good_pow q he) (D.good_pow p hd) (D.scalar_pow ..) (D.scalar_pow ..)
    (D.wc_pow q he hw.ge) (D.wc_pow p hd (by linarith)) hw.le fun _ hf=>hf.split hp hd he
lemma gen_cover {T} (hT:S.Module T) {p q:Nat.Primes} (hp:p≠q)
    {δ:ℝ} (hδ:0≤δ) (n:ℕ) (hw:w=s+(n+1:ℝ)*δ) :
    S.gen T s w ≤ ⨆ i:Fin (n+1),
      (S.send (D.pow p (i.val*δ)*D.pow q ((n - (i.val:ℝ))*δ)) (s+δ) w).map (T (s+δ)):=by
  induction n generalizing w with
  | zero =>
    have:w=s+δ:=by simpa using hw
    rw [this]
    refine le_iSup_of_le 0 ?_
    simpa using hT.gen_le s (s+δ)
  | succ n ih =>
    have ww:w=s+δ+(n+1:ℝ)*δ:=by rw [hw,Nat.cast_succ];ring
    rw [S.gen_pair_pow T hp hδ (by positivity) ww]
    apply sup_le
    · refine le_iSup_of_le 0 ?_
      simp only [Fin.val_zero,Nat.cast_zero,zero_mul,D.pow_zero,one_mul,
        Nat.cast_succ,sub_zero]
      exact Hom.map_mono _ (hT.gen_le ..)
    · refine (Hom.map_mono _ (ih rfl)).trans ?_
      rw [Hom.map_iSup]
      refine iSup_le fun i=>le_iSup_of_le i.succ ?_
      let a:=i.val*δ
      let b:=((n:ℝ) - i.val)*δ
      have ha:0≤a:=by unfold a;positivity
      have hb:0≤b:=mul_nonneg (sub_nonneg.mpr
        (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)) hδ
      have hre:s+δ+(D.pow p a*D.pow q b).cost D.n ≤ s+(n+1:ℝ)*δ:=by
        have hh:=(D.good_pow p ha).cost_mul_le (D.good_pow q hb)
        rw [D.cost_pow p ha,D.cost_pow q hb] at hh
        rw [show _+(n+1:ℝ)*δ=s+δ+(a+b) by unfold a b;ring]
        exact add_le_add_right hh _
      rw [← Hom.comp_map, ← S.send_mul (D.good_pow p hδ)
        ((D.good_pow p ha).mul (D.good_pow q hb)) (D.wc_pow p hδ (by linarith)) hre,
        ← mul_assoc, ← D.pow_add,
        show δ+a=(i.succ.val:ℝ)*δ by simp [a,add_mul,add_comm],
        show ((n+1:ℕ) - (i.succ.val:ℝ))*δ=b by simp [b]]
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} (S:Square D)
structure Observe where
  obj:S.W.C.Obj
  e (w):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V w).obj) obj)
  pre {v w} (h:v≤w):(e w).comp (S.send 1 v w)=e v
  mod:S.Module (fun w=>(e w).ker)
namespace Observe
variable {S}
variable (A B:S.Observe)
def image (T:S.Sections) := ⨆ w,(A.e w).map (T w)
def test (X:A.obj.Cut):S.Sections:=fun w=>(A.e w).comap X
lemma image_mono:Monotone A.image :=
  fun _ _ h=>iSup_mono fun w=>Hom.map_mono _ (h w)
lemma le_image (T w):(A.e w).map (T w)≤A.image T :=
  le_iSup (fun w=>(A.e w).map (T w)) w
lemma test_mono:Monotone A.test:=fun _ _ h _=>Hom.comap_mono _ h
def Separates:Prop :=
  ∀ T,S.Module T→A.image (T⊓B.test ⊥)=A.image T
lemma separates_scalar {f:D.R} (hf:f.Good D.n) (hsc:f.Scalar)
    (ha:∀ v w,v+f.cost D.n≤w→(A.e w).comp (S.send f v w)=A.e v)
    (hb:∀ v w,v+f.cost D.n≤w→(B.e w).comp (S.send f v w)=0) :
    A.Separates B:=by
  intro T hT
  refine le_antisymm (A.image_mono inf_le_left) (iSup_le fun v => ?_)
  rw [← ha v _ le_rfl,Hom.comp_map]
  refine (Hom.map_mono _ ?_).trans (A.le_image _ _)
  refine le_inf (hT hf hsc le_rfl) ((Hom.gc ..).mp ?_)
  rw [← Hom.comp_map,hb _ _ le_rfl]
  simp
variable {ι:Type*} (P:ι→S.Observe)
def tests (X:∀ i,(P i).obj.Cut) (s:Finset ι):S.Sections :=
  ⨅ i∈s,(P i).test (X i)
lemma module_tests_bot (s):S.Module (tests P ⊥ s) :=
  .iInf fun i => .iInf fun _=>(P i).mod
lemma tests_mono (s) {X Y} (h:X≤Y):tests P X s≤tests P Y s :=
  iInf_mono fun i=>iInf_mono fun _=>(P i).test_mono (h i)
lemma tests_empty (X):tests P X ∅ = ⊤ := by simp [tests]
lemma tests_insert [DecidableEq ι] (X i s) :
    tests P X (insert i s)=(P i).test (X i)⊓tests P X s:=by
  apply eq_of_forall_le_iff
  intro Y
  simp [tests,or_imp,forall_and]
lemma le_tests (X s w Y) :
    Y≤tests P X s w ↔ ∀ i∈s,((P i).e w).map Y≤X i:=by
  simp only [tests,iInf_apply,le_iInf_iff]
  exact forall_congr' fun _=>forall_congr' fun _=>(Hom.gc ..).symm
variable {T:S.Sections}
lemma tendsto_image (h:S.Module T) :
    Tendsto (fun w=>(A.e w).map (T w)) atTop (𝓝 (A.image T)):=by
  refine tendsto_atTop_iSup ?_
  intro v w hw
  dsimp only
  rw [← A.pre hw,Hom.comp_map]
  exact Hom.map_mono _ (h.one hw)
lemma image_tests_bot (h:S.Module T) (s) (ha:∀ i∈s,A.Separates (P i)) :
    A.image (T⊓tests P ⊥ s)=A.image T:=by
  classical
  induction s using Finset.induction_on with
  | empty=>rw [tests_empty,inf_top_eq]
  | insert i s _ ih =>
    rw [tests_insert,Pi.bot_apply,inf_comm ((P i).test _), ← inf_assoc,
      (ha i (by simp)) _ (h.inf (module_tests_bot P s))]
    exact ih (fun j hj=>ha _ (Finset.mem_insert_of_mem hj))
private lemma tendsto_step (h:S.Module T) (s) (ha:∀ i∈s,A.Separates (P i)) (X Y) :
    Tendsto (fun w=>gap ((A.e w).map (T w⊓tests P X s w)) Y)
      atTop (𝓝 (gap (A.image T) Y)):=by
  have l:=A.tendsto_image (h.inf (module_tests_bot P s))
  rw [A.image_tests_bot P h s ha] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (l.gap tendsto_const_nhds) ((A.tendsto_image h).gap tendsto_const_nhds)
    (fun w=>gap_mono_left (Hom.map_mono _
      (inf_le_inf le_rfl (tests_mono P s bot_le w))) Y)
    (fun w=>gap_mono_left (Hom.map_mono _ inf_le_left) Y)
lemma tendsto_tests (h:S.Module T) (s)
    (hp:∀ i∈s, ∀ j∈s,i≠j→(P i).Separates (P j)) (X) :
    Tendsto (fun w=>gap (T w) (tests P X s w)) atTop
      (𝓝 (∑ i∈s,gap ((P i).image T) (X i))):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [tests_empty,gap_eq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,tests_insert]
    have e:=ih fun _ h₁ _ h₂ =>
      hp _ (Finset.mem_insert_of_mem h₁) _ (Finset.mem_insert_of_mem h₂)
    have l:=(P i).tendsto_step P h s (fun j hj =>
      hp _ (by simp) _ (Finset.mem_insert_of_mem hj) (by rintro rfl;exact hi hj)) X (X i)
    refine (l.add e).congr fun w => ?_
    rw [Hom.gap_map,Pi.inf_apply,test,gap_eq,gap_eq,gap_eq,inf_assoc,
      inf_comm (tests P X s w)]
    ring
end Observe
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script}
variable [TapeTheory]
end OAI.NumberTheory.RFS
namespace OAI.NumberTheory.ShaFiniteness.History
open OAI.NumberTheory.RFS OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
abbrev Active {K:Type} [Field K] [NumberField K] {L:Type*}
    (B:History K L):Prop :=
  B.At fun v=>Unram K v.1
end OAI.NumberTheory.ShaFiniteness.History
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} [TapeTheory]
namespace Square
structure Core (S:Square D) (Good:S.tape.Cut→Prop)
    (view:∀ s,S.tape.Cut→(S.slot s).obj.Cut):Prop where
  adm {X}:Good X→S.tape.Adm X
  bot:Good ⊥
  top:Good ⊤
  grade {X Y} (hx:Good X) (hy:Good Y) {T:D.R} (h:T.Good D.n) :
    Good (X⊓(S.tape.act T).comap Y)∧Good ((S.tape.act T).map X⊔Y)
  show_grade (s) {X Y} (hx:Good X) (hy:Good Y) {T:D.R} (h:T.Good D.n) :
    view s (X⊓(S.tape.act T).comap Y) =
      view s X⊓((S.slot s).vert T).comap (view s Y) ∧
    view s ((S.tape.act T).map X⊔Y) =
      ((S.slot s).vert T).map (view s X)⊔view s Y
  split (s) {X}:Good X→(S.slot s).Split (view s X)
  len_branch (s σ) {X}:Good X →
    len ((S.slot s).branch σ (view s X))=s.val.width/D.g*len X
  cal_branch (s σ) {X}:Good X →
    (S.slot s).Cal ((S.slot s).branch σ (view s X))
structure Kernel (S:Square D) (Good:S.tape.Cut→Prop):Prop where
  ev_kernel {B:S.tape.Hist} (ha:B.Active) (hb:B.On Good) (s w) :
    len (S.tape.sol B w⊓(S.ev s w).ker) =
      len (S.tape.sol B (w - s.val.width))
structure Dense (S:Square D) (Good:S.tape.Cut→Prop)
    (view:∀ s,S.tape.Cut→(S.slot s).obj.Cut):Prop
    extends S.Core Good view,S.Kernel Good where
  small {X}:Good X→S.tape.Small X
  hits {B:S.tape.Hist} (ha:B.Active) (hb:B.On Good)
    (w:ℝ) (hw:0≤w) :
    ∃ X,Good X∧S.tape.Opt B w X ∧ ∀ s,(S.ev s w).map (S.tape.sol B w)≤view s X
structure Tie (S:Square D) (Good:S.tape.Cut→Prop)
    (view:∀ s,S.tape.Cut→(S.slot s).obj.Cut):Prop
    extends S.Core Good view,S.Kernel Good where
  closed:IsClosed {X | Good X}
  dense {X}:Good X→X∈closure {Y | Good Y∧S.tape.Small Y}
  good_hn {B:S.tape.Hist} (ha:B.Active) (hb:B.On Good) (w) :
    Good (S.tape.hn B w)
  ev_le {B:S.tape.Hist} (ha:B.Active) (hb:B.On Good) (s w) :
    (S.ev s w).map (S.tape.sol B w)≤view s (S.tape.hn B w)
end Square
structure FinSum (D:Script) [TapeTheory] extends Square D where
  Good:toSquare.tape.Cut→Prop
  view:∀ s,toSquare.tape.Cut→(slot s).obj.Cut
  tie:toSquare.Tie Good view
namespace FinSum
variable (S:FinSum D)
structure Fine (X:S.tape.Cut):Prop where
  good:S.Good X
  small:S.tape.Small X
structure Valid (B:S.tape.Hist):Prop where
  active:B.Active
  fine:B.On S.Fine
end FinSum
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} (S:Square D)
abbrev hotEval (u:FinPlace D.K) (s:S.menu) (w:ℝ) :=
  (S.V w).hot ((S.slot s).can w) (S.ev s w) u
abbrev hotDigit (T:Tape S) (u:FinPlace D.K) (d w:ℝ) :=
  (S.V w).hot (S.V d) (T.digit u.1 d w) u
def scene (X:S.Sections) (s:S.menu):(S.slot s).obj.Cut :=
  ⨆ w,(S.ev s w).map (X w)
structure Show:Prop where
  all (s:Stamp):s∈S.menu
  shell (T:Tape S) [T.Valid] (u:FinPlace D.K)
      {l:List S.menu} {a t:ℝ} (ha:0<a)
      (hl:Stamp.Tiles t a (a*u.1.val) (l.map Subtype.val))
      {d:ℝ} (hd:0<d) (h:d<t*Real.log u.1.val) :
    ∃ r:ℝ,0<r ∧ ∀ w:ℝ,d≤w → ∀ x∈(S.V w).base u,
      (∀ s∈l,S.hotEval u s w x∈((S.slot s).base u).down r) →
      S.hotDigit T u d w x∈((S.V d).base u).down r
  radial (X:S.Sections) (σ:D.Br) {r:ℝ}
      (hl:∀ s,len ((S.slot s).branch σ (S.scene X s))=s.val.width*r)
      (hs:∀ s,(S.slot s).Stable ((S.slot s).branch σ (S.scene X s))) :
    ∀ s,(S.slot s).Cal ((S.slot s).branch σ (S.scene X s))
  upper:∃ C:ℝ,0<C ∧ ∀ (s:S.menu) (w:ℝ),
    ((S.slot s).can w).mass≤w*s.val.nu+C*s.val.t^2/s.val.a
  lens (u:FinPlace D.K) (s t:S.menu)
      (ha:s.val.a≤u.1.val*t.val.a)
      (hb:u.1.val*t.val.b ≤ s.val.b)
      (ht:t.val.t ≤ s.val.t) {w:ℝ} (hw:0≤w) :
    ∀ x∈(S.V w).base u,S.hotEval u s w x=0 →
      S.hotEval u t w x∈((S.slot t).base u).down
        ((s.val.t - t.val.t)*Real.log u.1.val/(u.1.val*t.val.b))
  joint {n:ℕ} (s:Fin n→S.menu)
      (h:Pairwise (fun i j=>(s i).val.Apart (s j).val))
      {w:ℝ} (hw:w = ∑ i,(s i).val.width) :
    ∀ x,(∀ i,S.ev (s i) w x=0)→x=0
def Frugal (T:Tape S) (X:T.Cut):Prop :=
  T.Small X ∧ ∀ s:S.menu,len (S.scene (T.sat X) s) ≤ s.val.width*len X
end OAI.NumberTheory.RFS.Square
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Stage.Obj
variable {D:Script} {S:Square D} (t:Tape S) [t.Register]
lemma act_gate_one:t.act (Op.gate 1)=1:=by rw [Op.gate_one,t.act_one]
lemma act_gate_mul (g h) :
    t.act (Op.gate (g*h))=t.act (Op.gate g)*t.act (Op.gate h):=by
  rw [Op.gate_mul,t.act_mul (Op.rat_gate _) (Op.rat_gate _)]
lemma act_gate_bijective (g):Function.Bijective (t.act (Op.gate g)) :=
  Hom.bijective_action (fun g=>t.act (Op.gate g)) t.act_gate_one t.act_gate_mul g
def motion:GateAction t.Cut :=
  Hom.actCuts (fun g=>t.act (Op.gate g)) t.act_gate_one t.act_gate_mul
lemma motion_apply (g X):t.motion g X=(t.act (Op.gate g)).map X:=rfl
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.Tape
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D} (t:Tape S) [t.Register]
lemma specRank:SpecRank D.n t.act where
  add:=t.act_add
  mul:=t.act_mul
  one:=t.act_one
  range hr hp:=by
    rw [t.len_act_range hr hp,show t.Reg.vol=1 from t.total_cut,one_mul]
lemma specAction:SpecAction D.n t.act:=t.specRank.1
end OAI.NumberTheory.RFS.Tape
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj OAI.NumberTheory.RankCircuits NSA
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} (C:Cabinet D) (s:C.menu)
def Resizes (X:(C.slot s).obj.Cut):Prop :=
  ∀ (v:C.menu),v.val.Thin s.val →
    len ((C.res s v).map X)=len X*(v.val.width/s.val.width)
lemma len_suffix_inf (t) (X:(C.slot s).obj.Cut) (h:C.Resizes s X) :
    len (C.suffix s t⊓X)=len X*Fee.keep C.menu s.val t:=by
  rw [suffix,Fee.keep]
  cases hr:Fee.request C.menu s.val t with
  | none=>simp
  | some v =>
    dsimp only [Option.elim]
    rw [inf_comm,mul_sub,mul_one,← h v (Fee.request_spec hr).2]
    rw [eq_sub_iff_add_eq,add_comm,Hom.rank]
variable {ι:Type} (b:(Arr D.S (fixed ι))) (t:ι→Option Stamp)
lemma map_web_inf (i) (X) (hi:((C.slot s).block b i).Stable X) :
    ((C.slot s).block b i).map (C.web s b t⊓X) =
      ((C.slot s).block b i).map (C.suffix s (t i)⊓X):=by
  have he:=((C.slot s).block_ortho b).sq i
  rw [Hom.map_inf he (C.block_web ..) hi,Hom.map_inf he (C.block_suffix ..) hi,
    C.map_web]
lemma len_map_web_inf (i) (X) (h:SpecAction.Stable D.n (C.slot s).vert X) :
    len (((C.slot s).block b i).map (C.web s b t⊓X)) =
      len (C.suffix s (t i)⊓X)*(Op.block b i:D.R).rank:=by
  rw [C.map_web_inf s b t i X (h (Op.rat_block ..) (Op.pure_block ..))]
  have hs:SpecAction D.n (C.slot s).vert :=
    ⟨(C.slot s).vert_add,(C.slot s).vert_mul,(C.slot s).vert_one⟩
  refine hs.mask_formula ?_ _
  intro A r p
  exact (C.act_suffix s _ (D.rat_lift r)).inf (h r p)
lemma len_web_inf [Fintype ι] (X) (h:SpecAction.Stable D.n (C.slot s).vert X) :
    len (C.web s b t⊓X) =
      ∑ i,len (C.suffix s (t i)⊓X)*(Op.block b i:D.R).rank:=by
  rw [((C.slot s).block_ortho b).len_eq_sum ((C.slot s).sum_block b) (U:=C.web s b t⊓X)
    (fun i=>(C.block_web s b t i).inf (h (Op.rat_block ..) (Op.pure_block ..)))]
  simp_rw [C.len_map_web_inf s b t _ X h]
lemma probe_inf (p:Fee.Probe D) (X)
    (h:((C.slot s).act p.A).Stable X) :
    C.probe s p⊓X =
      ((C.slot s).act p.A).map (C.web s p.block p.thinner⊓X):=by
  rw [Hom.map_inf_of_injective (p.bijective_A _).1,h.map_eq (p.bijective_A _).1]
  rfl
lemma len_probe_inf (p:Fee.Probe D) (X)
    (h:∀ ⦃T:D.Bop⦄, T.Rat→T.Pure→((C.slot s).act T).Stable X)
    (hr:C.Resizes s X) :
    len (C.probe s p⊓X)=len X*p.keep C.menu s.val:=by
  rw [C.probe_inf s p X (h p.okA.rat p.okA.pure),
    Hom.len_map_of_injective (p.bijective_A _).1,
    C.len_web_inf s _ _ X (fun _ r p=>h (D.rat_lift r) (fun _=>p)),
    Fee.Probe.keep,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [C.len_suffix_inf s _ X hr]
  ring
lemma len_web [Fintype ι] :
    len (C.web s b t) = ∑ i,len (C.suffix s (t i))*(Op.block b i:D.R).rank:=by
  simpa using C.len_web_inf s b t ⊤ (fun _ _ _=>le_top)
lemma len_probe_eq (hr:C.Resizes s ⊤) (p:Fee.Probe D) :
    len (C.probe s p)=(C.slot s).obj.vol*p.keep C.menu s.val:=by
  simpa using C.len_probe_inf s p ⊤ (fun _ _ _=>le_top) hr
end OAI.NumberTheory.RFS.Cabinet
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {I:Type} {s:ScoreScale I}
variable {A:I→Cabinet D} {M:Menu}
lemma Plate.deg_mono_width
    {W:WC D.wt} [W.Sound] {t:Stamp} (B:Plate D W t)
    {w w'} (h:w≤w') (X):(B.can w).deg X≤(B.can w').deg X :=
  ((B.integral_id h).map_inj (fun _ _ h=>h) X).trans_eq
    (congrArg _ (Obj.Hom.id_map X))
namespace ScoreScale.FitsCabinet
variable (f:ScoreScale.FitsCabinet s A M)
abbrev atI (t:M) (i:I):=requestAt f.sub t i
abbrev slot (t:M) (i:I):Plate D (A i).W t.val:=(A i).slot (f.atI t i)
include f
lemma surj_ge (t:M) (w) :
    ∃ w'≥w, ∀ᶠ i in s.filter,Function.Surjective ((A i).ev (f.atI t i) w'):=by
  obtain ⟨u,hu⟩:=f.surj t
  exact ⟨max w u,le_max_left ..,
    hu.mono fun i=>(A i).ev_surjective_mono _ (le_max_right ..)⟩
lemma reads_mass (t:M) {r} (h:s.Reads (fun i=>(A i).ordinary (f.atI t i)) r) (w) :
    s.Reads (fun i=>((f.slot t i).can w).mass)
      (r+(w - t.val.width)*(t.val.rate*t.val.width)) :=
  (h.add (((f.reads_slot t).const_mul _).const_mul _)).congr fun i =>
    ((f.slot t i).mass_width ..).symm
lemma fits_slot (t:M) (w):ScoreScale.FitsBundle s (fun i=>(f.slot t i).can w) where
  vol:=(f.reads_slot t).bound
  mass:=(f.reads_mass t (f.fee_bound t).reads w).bound
  upper:=by
    obtain ⟨w',hw',surj⟩:=f.surj_ge t w
    exact ⟨_,(f.reads_mass t (f.fee_bound t).reads w').bound,surj.mono fun i hi X =>
      ((f.slot t i).deg_mono_width hw' X).trans ((A i).deg_le_mass _ w' hi X)⟩
lemma fits_V (w):ScoreScale.FitsBundle s (fun i=>(A i).V w) where
  vol:=(f.reads_V w).bound
  mass:=s.bound_zero.congr fun i=>((A i).neutral w).mass.symm
  upper:=⟨_,s.bound_zero, .of_forall fun i X=>((A i).neutral w).le X⟩
end ScoreScale.FitsCabinet
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Plate
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage Obj
variable {D:Script} {W:WC D.wt} [W.Sound] {s:Stamp}
variable (P:Plate D W s) (v:FinPlace D.K)
lemma enf_deep {d k} (hk:d+s.ram D v.1 ≤ s.lo v.1 k) :
    (P.power v k).Sends (P.enf v) ((P.enf v).down d):=by
  have h:=(P.shift_mono v k (P.ram v)).trans <|
    (P.shift_lo v k).trans <|
    ((P.base v).down_anti hk).trans (Tower.Lat.down_mono _ (P.le_enf v))
  rw [P.shift_down] at h
  rw [← P.shift_le]
  simpa [Tower.Lat.down_down] using Tower.Lat.down_mono (-s.ram D v.1) h
def night (full:P.Full) {d:ℝ} (hd:0≤d):P.Eye :=
  let k:=(d+max (s.ram D v.1) 0+s.err v.1)*s.b
  have hk:0≤k:=mul_nonneg (add_nonneg (add_nonneg hd (le_max_right _ _))
    (s.err_nonneg _)) s.pos'.le
  { family:=P.enf
    v:=v
    depth:=d
    precision:=k
    safe:=⊤
    depth_nn:=hd
    precision_nn:=hk
    power:=P.enf_deep v (by
      rw [s.lo_pos _ hk,le_sub_iff_add_le,le_div_iff₀ s.pos']
      exact mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add_right
        (le_max_left _ _) _) _) s.pos'.le)
    sends a:=full.enf_maps a.rat v a.integral }
end OAI.NumberTheory.RFS.Plate
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
namespace Board
variable (P:Board D W s) (u:FinPlace D.K)
abbrev bp (σ:D.Br):=P.hot u (D.proj {σ})
lemma bp_sq (σ):P.bp u σ*P.bp u σ=P.bp u σ:=by
  rw [bp, ← P.hot_mul (D.rat_proj _) (D.rat_proj _),D.proj_sq]
lemma bp_ortho {σ τ} (h:σ≠τ):P.bp u σ*P.bp u τ=0:=by
  rw [bp,bp, ← P.hot_mul (D.rat_proj _) (D.rat_proj _),D.proj_mul_singleton]
  simp [Ne.symm h]
lemma sum_bp : ∑ σ,P.bp u σ=1:=by
  unfold bp
  rw [← P.hot_sum u _ (fun _ _=>D.rat_proj _),D.sum_proj,P.hot_one]
lemma sum_bp_apply (x) : ∑ σ,P.bp u σ x=x:=by
  rw [← Hom.sum_apply,sum_bp,Hom.one_apply]
lemma bp_carries (σ X) :
    (P.bp u σ).Carries (P.red u X) (P.red u (P.branch σ X)) :=
  P.carries u (D.rat_proj _) le_rfl
lemma bp_red_self (σ X) {x} (hx:x∈P.red u (P.branch σ X)) :
    P.bp u σ x=x:=by
  nth_rw 2 [← P.sum_bp_apply u x]
  symm;refine Finset.sum_eq_single σ ?_ (by simp)
  intro τ _ h
  have k:=P.bp_carries u τ _ hx
  rw [P.branch_branch_ne h,P.red_bot] at k
  exact k
def SplitLat (L:(P.loc u).Lat):Prop :=
  ∀ σ,(P.bp u σ).Sends L L
omit [W.Sound] in
lemma SplitLat.down {P:Board D W s} {u L}
    (h:P.SplitLat u L) (d):P.SplitLat u (L.down d) :=
  fun σ=>(h σ).down d
lemma SplitLat.shift {P:Board D W s} {u L}
    (h:P.SplitLat u L) (d):P.SplitLat u (P.shift u d L):=by
  intro σ x hx
  rw [P.mem_shift, ← Hom.mul_apply,bp, ← (P.hot_commute_power u (D.rat_proj _) _).eq,
      Hom.mul_apply]
  exact h σ hx
variable {L K:(P.loc u).Lat}
  (hL:P.SplitLat u L) (hK:P.SplitLat u K)
def bpWin (σ:D.Br):(OAI.NumberTheory.RFS.Stage.Obj.Hom (L.window K) (L.window K)) :=
  (P.bp u σ).win (hL σ) (hK σ)
lemma bpWin_ortho:Ortho (P.bpWin u hL hK) where
  sq σ:=by
    apply DFunLike.ext;intro y
    obtain ⟨x,rfl⟩:=L.cls_surj K y
    rw [Stage.Obj.Hom.mul_apply,bpWin,Hom.win_cls,Hom.win_cls]
    exact congrArg _ (Subtype.ext (DFunLike.congr_fun (P.bp_sq u σ) x.val))
  mul {σ τ} h:=by
    apply DFunLike.ext;intro y
    obtain ⟨x,rfl⟩:=L.cls_surj K y
    rw [Stage.Obj.Hom.mul_apply,bpWin,bpWin,Hom.win_cls,Hom.win_cls,
        Stage.Obj.Hom.zero_apply, ← map_zero (L.cls K)]
    exact congrArg _ (Subtype.ext (DFunLike.congr_fun (P.bp_ortho u h) x.val))
lemma sum_bpWin : ∑ σ,P.bpWin u hL hK σ=1:=by
  apply DFunLike.ext;intro y
  obtain ⟨x,rfl⟩:=L.cls_surj K y
  simp only [Stage.Obj.Hom.sum_apply,Stage.Obj.Hom.one_apply,bpWin,Hom.win_cls,
    ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  simpa using P.sum_bp_apply u x.val
lemma bpWin_map {X} (h:P.Split X) (σ) :
    (P.bpWin u hL hK σ).map ((P.red u X).cut L K) =
      (P.red u (P.branch σ X)).cut L K:=by
  apply Stage.Obj.Cut.ext;intro y
  simp only [Stage.Obj.Hom.mem_map,bpWin,Sub.mem_cut]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [Hom.win_cls];exact ⟨_,P.bp_carries u σ _ hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,⟨x,P.red_mono u (h σ) hx,rfl⟩,?_⟩
    rw [Hom.win_cls]
    exact congrArg _ (Subtype.ext (P.bp_red_self u σ X hx))
include hL hK
lemma len_cut_split {X} (h:P.Split X) :
    len ((P.red u X).cut L K) = ∑ σ,len ((P.red u (P.branch σ X)).cut L K):=by
  rw [(P.bpWin_ortho u hL hK).len_eq_sum (P.sum_bpWin u hL hK)]
  · simp only [P.bpWin_map u hL hK h]
  · intro σ
    rw [Stage.Obj.Hom.Stable,P.bpWin_map u hL hK h]
    exact Sub.cut_mono (P.red_mono u (h σ)) ..
lemma idx_split {X} (h:P.Split X) :
    (P.red u X).idx L K = ∑ σ,(P.red u (P.branch σ X)).idx L K:=by
  simp only [Sub.idx, ← Finset.sum_div,Finset.sum_sub_distrib]
  rw [P.len_cut_split u hL hK h,P.len_cut_split u hK hL h]
omit hK
lemma rate_split {X} (h:P.Split X) (hx:P.Stable X) :
    P.rate u X = ∑ σ,P.rate u (P.branch σ X):=by
  rw [← P.idx_shift_one u hx L,P.idx_split u hL (hL.shift 1) h]
  exact Finset.sum_congr rfl fun σ _=>P.idx_shift_one u (hx.branch σ) L
end Board
namespace Plate.Full
variable {P:Plate D W s} (H:P.Full)
include H
lemma splitLat_enf (u):P.SplitLat u (P.enf u) :=
  fun _=>H.sends_enf_good (D.good_proj _) u
lemma rate_split (u) {X} (h:P.Split X) (hx:P.Stable X) :
    P.rate u X = ∑ σ,P.rate u (P.branch σ X) :=
  P.rate_split u (H.splitLat_enf u) h hx
lemma cal_split {X} (h:P.Split X) (hx:∀ σ,P.Cal (P.branch σ X)):P.Cal X:=by
  have hs:P.Stable X:=by
    rw [← h.iSup_branch]
    exact .iSup (fun σ=>(hx σ).stable)
  refine ⟨hs,fun u => ?_⟩
  rw [H.rate_split u h hs,h.len,Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _=>(hx σ).eq u
end Plate.Full
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter OAI.NumberTheory.RankCircuits NSA Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open WC.Bundle
variable {D:Script}
namespace Cabinet
variable (C:Cabinet D) {s t:C.menu}
lemma good_suffix (s:C.menu) (v:Option Stamp) :
    (C.slot s).Good (C.suffix s v):=by
  rcases C.suffix_cases s v with e | ⟨t,h,e⟩ <;> rw [e]
  · exact (C.slot s).good_top
  · exact (C.res_rational h 0 0).ker
lemma suffix_self (s:C.menu):C.suffix s (some s.val) = ⊥ := by
  rw [C.suffix_some s (.refl s.val),C.res_self]
  exact Hom.ker_eq_bot.mpr (fun _ _ h=>h)
lemma suffix_anti {u:C.menu} (h:u.val.Thin t.val) (k:t.val.Thin s.val) :
    C.suffix s (some t.val)≤C.suffix s (some u.val):=by
  rw [C.suffix_some s k,C.suffix_some s (h.trans k), ←C.res_comp h k]
  intro x hx
  rw [Hom.mem_ker] at *
  rw [Hom.comp_apply,hx,map_zero]
lemma suffix_lb (h:t.val.Thin s.val) {w:ℝ}
    (hw:Function.Surjective (C.ev s w)) :
    -((C.slot t).can w).mass≤((C.slot s).can w).price (C.suffix s (some t.val)):=by
  have b:=(C.res_fee h w hw).map ⊤
  rw [top_inf_eq,Hom.map_top,Hom.range_eq_top.mpr (C.res_surjective h),
    deg_top,deg_top, ← C.suffix_some s h,((C.good_suffix _ _).can _).price,
    ← WithBot.coe_add, ← WithBot.coe_add,WithBot.coe_le_coe] at b
  linarith
end Cabinet
namespace Square
variable (S:Square D) {s t:S.menu}
lemma price_suffix (h:t.val.Thin s.val) :
    -(S.ordinary t+s.val.width*t.val.nu) ≤
      ((S.slot s).can s.val.width).price (S.suffix s (some t.val)):=by
  refine le_trans (neg_le_neg ?_)
    (S.suffix_lb h (S.ev_bijective s).2)
  rw [(S.slot t).mass_width t.val.width,Plate.capacity,S.slot_vol,t.val.rate_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (sub_le_self _ t.val.width_pos.le) t.val.nu_pos.le) _
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
lemma WC.Bundle.Sync.recoat {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
    {A B:W.Bundle} {a:W.Coat A.face} {b:W.Coat B.face} {f v g}
    (s:A.Sync B f v g)
    (i:a.bundle.Sync A A.obj.id v (A.loc v).id)
    (j:B.Sync b.bundle B.obj.id v (B.loc v).id) :
    a.bundle.Sync b.bundle f v g:=by
  have e:=j.comp (s.comp i)
  exact e
namespace Plate
variable (P:Plate D W s) (Q:Plate D W t)
structure Cloth (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj Q.obj)):Prop where
  src:P.Olden
  tgt:Q.Olden
  surj:Function.Surjective f
  act {T:D.Bop}:T.Rat→f.comp (P.act T)=(Q.act T).comp f
  spec (w:ℝ) (u):∃ g,(P.sep w).Spec (Q.sep w) f u g ∧
    g.Sends (P.base u) (Q.base u) ∧
    ∀ y∈Q.base u, ∃ x∈P.base u,g x=y
def branches:(OAI.NumberTheory.RFS.Stage.Obj.Hom (W.C.pi (fun _:D.Br=>P.obj)) P.obj) :=
  ∑ σ:D.Br,(P.pr {σ}).comp (Obj.eval _ σ)
lemma branches_apply (x):P.branches x = ∑ σ:D.Br,P.pr {σ} (x σ):=by
  rw [branches,Obj.Hom.sum_apply];rfl
lemma branches_single [DecidableEq D.Br] (σ) :
    P.branches.comp (Obj.single _ σ)=P.pr {σ}:=by
  apply DFunLike.ext;intro x
  rw [Obj.Hom.comp_apply,branches_apply,Finset.sum_eq_single σ]
  · rw [Obj.single_apply_same]
  · intros;rw [Obj.single_apply_of_ne (by assumption),map_zero]
  · simp
lemma branches_diag (x):P.branches (fun _=>x)=x:=by
  rw [branches_apply,← Obj.Hom.sum_apply,P.sum_pr,Obj.Hom.one_apply]
abbrev copies (w):=Bundle.pi fun _:D.Br=>P.sep w
lemma branches_spec (h:P.Olden) (w u) :
    ∃ g,(P.copies w).Spec (P.sep w) P.branches u g ∧ ∀ x,g (fun _=>x)=x:=by
  refine ⟨_,Spec.sum (fun σ _ =>
    (h.sep_spec (D.good_proj {σ}) w w u).comp (spec_eval _ σ u)), ?_⟩
  intro x
  rw [Tower.Hom.sum_apply]
  change (∑ σ,P.hot u (D.proj {σ}) x)=x
  rw [← Tower.Hom.sum_apply, ← P.hot_sum u _ (fun _ _=>D.rat_proj _),D.sum_proj,P.hot_one]
  rfl
structure Dress (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj Q.obj)) where
  cloth:P.Cloth Q f
  coat (w:ℝ):W.Coat Q.toFace
  bind (w):(P.copies w).Rebind (Q.sep w) (f.comp P.branches)
    (((coat w).bundle).modify Q.enf Q.enf_fin).coat
variable {P Q} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj Q.obj)}
lemma Cloth.dress (h:P.Cloth Q f)
    (hr:∀ w,(P.copies w).Rational (Q.sep w) (f.comp P.branches)) :
    Nonempty (P.Dress Q f):=by
  have ex (w):∃ c,(P.copies w).Rebind (Q.sep w) (f.comp P.branches) c:=by
    refine rebind (h.surj.comp (fun _=>⟨_,P.branches_diag _⟩))
      Q.base (Q.enf_fin.mono fun _=>Eq.symm) (fun u => ?_) (hr w)
    obtain ⟨g,hg,-,ho⟩:=h.spec w u
    obtain ⟨b,hb,hd⟩:=P.branches_spec h.src w u
    refine ⟨_,hg.comp hb, ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩:=ho y hy
    exact ⟨fun _=>x,Lat.mem_pi.mpr (fun _=>P.le_enf u hx),
      by rw [Tower.Hom.comp_apply,hd]⟩
  choose c hc using ex
  exact ⟨⟨h,fun w=>((c w).bundle.modify Q.base
    (Q.enf_fin.mono fun _=>Eq.symm)).coat,hc⟩⟩
namespace Dress
variable (d:P.Dress Q f)
abbrev board:Board D W t where
  __:=Q.toBoard
  coat:=d.coat
  sync hT w w' u :=
    (Q.sync hT w w' u).recoat (A:=Q.can w) (B:=Q.can w') (a:=d.coat w) (b:=d.coat w')
      ((d.bind w).sync u) ((d.bind w').inv u).sync
lemma spec (w u):(d.board.can w).Spec (Q.can w) Q.obj.id u (Q.loc u).id :=
  ⟨(d.bind w).sync u,fun _ hx=>hx⟩
lemma inv (w u):(Q.can w).Spec (d.board.can w) Q.obj.id u (Q.loc u).id :=
  ⟨((d.bind w).inv u).sync,fun _ hx=>hx⟩
lemma fee {w k} (h:(P.copies w).Fee (Q.sep w) (f.comp P.branches) k) :
    (d.board.can w).Fee (Q.can w) Q.obj.id k :=
  (fee_modify_iff (A:=d.board.can w) (B:=Q.can w) Q.enf Q.enf Q.enf_fin Q.enf_fin
    (fun u => .inr ⟨_,d.spec w u,fun _ hx=>hx⟩)).mp ((d.bind w).fee h)
lemma mass {w k} (h:(P.copies w).Fee (Q.sep w) (f.comp P.branches) k) :
    (d.board.can w).mass≤(Q.can w).mass+k:=by
  have:=((d.fee h).inverse (g:=Q.obj.id) (fun _=>rfl) (fun _=>rfl)).nonneg
  linarith
lemma column (w σ) :
    (P.sep w).Integral (d.board.sep w) (f.comp (P.pr {σ})):=by
  classical
  rw [← P.branches_single]
  exact (d.bind w).integral.comp (integral_single (fun _=>P.sep w) σ)
lemma integral (w) :
    (P.can w).Integral (d.board.can w) f:=by
  have step:(P.sep w).Integral (d.board.sep w) f:=by
    have eq:(∑ σ,f.comp (P.pr {σ}))=f:=by
      apply DFunLike.ext;intro x
      rw [Obj.Hom.sum_apply]
      simp only [Obj.Hom.comp_apply, ← map_sum, ← Obj.Hom.sum_apply,P.sum_pr,Obj.Hom.one_apply]
    refine Eq.mp (congrArg ((P.sep w).Integral (d.board.sep w)) eq) ?_
    exact Integral.sum (fun _ _=>d.column _ _)
  apply (fee_modify_iff P.enf Q.enf P.enf_fin d.board.enf_fin ?_).mp
  · exact step
  intro u
  obtain ⟨g,hg,hb,-⟩:=d.cloth.spec w u
  exact .inr ⟨g,(d.inv w u).comp ⟨hg.sync,hb⟩,hg.sends⟩
lemma test {X:W.Bundle} {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Q.obj X.obj)} {w}
    (hs:∀ u, ∃ l,(d.board.sep w).Spec X g u l)
    (h:∀ σ,(P.sep w).Integral X (g.comp (f.comp (P.pr {σ})))) :
    (d.board.sep w).Integral X g:=by
  classical
  apply (d.bind w).test (g:=g) hs
  apply Integral.of_single (D:=fun _=>P.sep w)
  intro σ
  rw [Obj.Hom.assoc,Obj.Hom.assoc]
  have i:P.branches.comp (Obj.single (fun _=>(P.sep w).obj) σ)=P.pr {σ} :=
    P.branches_single σ
  rw [i]
  exact h σ
end OAI.NumberTheory.RFS.Plate.Dress
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq
def bit:(fixed ℕ):=Qbits 510000000/1048576
def n:(fixed ℕ):=2^bit
def N0:(fixed ℕ):=n^128
def ballast:(fixed ℕ):=N0^200
open Filter NSA.Lift
set_option maxRecDepth 4096 in
lemma geoBitsEq (i:ℕ):Qbits i=2^(idx^(i+1)):=rfl
set_option maxRecDepth 4096 in
lemma idxLarge (n:ℕ):(n:Hy ℝ) < idx :=
  idx_growth.2.1.lt_of_mod (show Grow 2 (n:Hy ℝ) 1 from grow_std (n:ℝ)) idx_growth.1.le
set_option maxRecDepth 4096 in
lemma bit_split:bit*1048576=Qbits 510000000:=by
  have hi:(20:Hy ℕ) ≤ idx:=by
    apply (hnatCast_le (α:=ℝ)).mp
    rw [hnatCast_ofNat]
    simpa using (idxLarge 20).le
  unfold bit
  generalize 510000000=i
  rw [geoBitsEq]
  obtain ⟨j,a,h⟩:=exists_rep_hy idx
  have u:=ppow (rep_std j (2:ℕ)) (pnp (i+1) h)
  have v:=rep_std j (1048576:ℕ)
  apply ((pm (pd u v) v).eq_iff u).mpr
  filter_upwards [(ple (rep_std j (20:ℕ)) h).mp hi] with k hk
  exact Nat.div_mul_cancel (pow_dvd_pow 2 (show 20≤a k^(i+1) from
    hk.trans (le_self_pow₀ ((by decide:1≤20).trans hk) (by omega))))
set_option maxRecDepth 4096 in
lemma bit_trigger:(bit:Hy ℝ)*1048576=Qbits 510000000:=by rw [←bit_split,hnatCast_mul,hnatCast_ofNat]
set_option maxRecDepth 4096 in
lemma n_split:n^1048576=QN 510000000:=by
  rw [n,QN,←bit_split]
  obtain ⟨j,a,h⟩:=exists_rep_hy bit
  apply ((pnp 1048576 (ppow (rep_std j (2:ℕ)) h)).eq_iff
    (ppow (rep_std j (2:ℕ)) (pm h (rep_std j (1048576:ℕ))))).mpr
  exact Eventually.of_forall fun _=>(pow_mul _ _ _).symm
set_option maxRecDepth 4096 in
lemma n_trigger:0<(n:Hy ℝ)∧(n:Hy ℝ)^1048576=Q 510000000:=by
  constructor
  · obtain ⟨j,a,h⟩:=exists_rep_hy bit
    exact (plt (pz j) (phnat (α:=ℝ) (ppow (rep_std j (2:ℕ)) h))).mpr
      (Eventually.of_forall fun i=>Nat.cast_pos.mpr (pow_pos (by decide:(0:ℕ)<2) (a i)))
  · rw [←hnatCast_pow,n_split];rfl
set_option maxRecDepth 4096 in
lemma geoLogPow (x:Hy ℝ) (m:ℕ):hlog (x^m)=m*hlog x:=by
  obtain ⟨j,a,h⟩:=exists_rep_hy x
  apply ((rep_map Real.log (pnp m h)).eq_iff (pm (rep_std j (m:ℝ)) (rep_map Real.log h))).mpr
  exact Eventually.of_forall fun i=>Real.log_pow _ _
set_option maxRecDepth 4096 in
lemma hlog_n_trigger:hlog (n:Hy ℝ)*1048576=hlog (Q 510000000):=by
  rw [←n_trigger.2,geoLogPow,mul_comm]
  norm_num
set_option maxRecDepth 4096 in
lemma N0_trigger:(N0:Hy ℝ)=(n:Hy ℝ)^128:=hnatCast_pow _ _
set_option maxRecDepth 4096 in
lemma hlog_N0_trigger:hlog (N0:Hy ℝ)=128*hlog (n:Hy ℝ):=by
  rw [N0_trigger,geoLogPow]
  norm_num
set_option maxRecDepth 4096 in
lemma ballast_trigger:(ballast:Hy ℝ)=(N0:Hy ℝ)^200:=hnatCast_pow _ _
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq
def phase:(fixed ℕ):=2^(bit*idx^3)
open Filter NSA.Lift
set_option maxRecDepth 4096 in
lemma idx3:(idx:Hy ℝ)^3≤Qbits 510000000:=by
  have a:=idx_growth.2.2.lt_of_mod ((Grow.selfBound _).powOne 3) (logQ_large 0).1.le
  exact a.le.trans ((Qbits_cmp 0).1.trans (hnatCast_le.mpr
    (Qbits_strictMono.monotone (by decide:0≤510000000))))
set_option maxRecDepth 4096 in
lemma idx1:(1:Hy ℝ) ≤ idx :=
  (idx_growth.2.1.lt_of_mod (Grow.refl _) idx_growth.1.le).le
set_option maxRecDepth 4096 in
lemma idxBit:(idx:Hy ℝ)≤bit:=by
  have a:(1048576:Hy ℝ) ≤ idx :=
    (idx_growth.2.1.lt_of_mod (grow_std (1048576:ℝ)) idx_growth.1.le).le
  apply le_of_mul_le_mul_right _ (by norm_num:(0:Hy ℝ)<1048576)
  rw [bit_trigger]
  apply le_trans _ idx3
  rw [show (3:ℕ)=2+1 from rfl,pow_succ']
  exact mul_le_mul_of_nonneg_left (a.trans (le_self_pow₀ idx1 (by decide))) idx_growth.1.le
set_option maxRecDepth 4096 in
lemma bitQ:(bit:Hy ℝ)≤Qbits 510000000:=by
  rw [←bit_trigger]
  exact le_mul_of_one_le_right (idx_growth.1.le.trans idxBit) (by norm_num)
set_option maxRecDepth 4096 in
lemma bitInf:Much 2 1 (bit:Hy ℝ) :=
  idx_growth.2.1.trans_grow (Grow.of_nonneg_le idx_growth.1.le idxBit)
set_option maxRecDepth 4096 in
lemma nFast:Much (bit:Hy ℝ) 1 (n:Hy ℝ):=SAM.two_fast bit bitInf
set_option maxRecDepth 4096 in
lemma n1:(1:Hy ℝ)≤n:=(nFast.lt_of_mod (Grow.refl _) n_trigger.1.le).le
set_option maxRecDepth 4096 in
lemma idx2:(idx:Hy ℝ)^2≤Qbits 510000000 :=
  (pow_le_pow_right₀ idx1 (by decide:2≤3)).trans idx3
set_option maxRecDepth 4096 in
lemma phaseRoom:(bit:Hy ℝ)*(idx:Hy ℝ)^3≤Ejbits 1:=by
  rw [Ejbits_def,hnatCast_pow,show (1:ℕ)+1=2 by decide,pow_two]
  exact mul_le_mul bitQ idx3 (pow_pos idx_growth.1 _).le ((idx_growth.1.le.trans idxBit).trans bitQ)
set_option maxRecDepth 4096 in
lemma gossipRoom:((bit:Hy ℝ)*(idx:Hy ℝ))^2≤Ejbits 2:=by
  rw [mul_pow,Ejbits_def,hnatCast_pow,show (2:ℕ)+1=3 by decide,pow_succ (Qbits 510000000:Hy ℝ) 2]
  exact mul_le_mul (pow_le_pow_left₀ (idx_growth.1.le.trans idxBit) bitQ 2) idx2
    (pow_pos idx_growth.1 _).le (sq_nonneg _)
set_option maxRecDepth 4096 in
lemma phaseMono {x y:Hy ℕ} (h:x≤y):(2:Hy ℕ)^x≤2^y:=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy x y
  have t:=rep_std j (2:ℕ)
  exact (ple (ppow t u) (ppow t v)).mpr (((ple u v).mp h).mono fun _ g=>pow_le_pow_right₀ (by decide) g)
set_option maxRecDepth 4096 in
lemma phase_bound:phase≤EjN 1:=by
  apply phaseMono
  apply (hnatCast_le (α:=ℝ)).mp
  rw [hnatCast_mul,hnatCast_pow]
  exact phaseRoom
set_option maxRecDepth 4096 in
private lemma gossip_bound:(2:Hy ℕ)^((bit*idx)^2)≤EjN 2:=by
  apply phaseMono
  apply (hnatCast_le (α:=ℝ)).mp
  rw [hnatCast_pow,hnatCast_mul]
  exact gossipRoom
set_option maxRecDepth 4096 in
lemma logToExp {x y:Hy ℝ} (hx:0<x) (h:hlog x≤y):x≤hexp y:=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy x y
  apply (ple u (rep_map Real.exp v)).mpr
  filter_upwards [(plt (pz j) u).mp hx,(ple (rep_map Real.log u) v).mp h] with i hi he
  exact (Real.log_le_iff_le_exp hi).mp he
set_option maxRecDepth 4096 in
private lemma spare:(n:Hy ℝ)^11≤logHorizonCore:=by
  apply logToExp (pow_pos n_trigger.1 _)
  rw [geoLogPow]
  norm_num
  linarith only [hlog_n_trigger,(logQ_large 510000000).1]
set_option maxRecDepth 4096 in
lemma hexpUpper {x:Hy ℕ} {y:Hy ℝ} (h:(x:Hy ℝ)≤y) :
    ((2^x:Hy ℕ):Hy ℝ)≤hexp y:=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy x y
  apply (ple (phnat (ppow (rep_std j (2:ℕ)) u)) (rep_map Real.exp v)).mpr
  filter_upwards [(ple (phnat u) v).mp h] with i hi
  push_cast
  exact (pow_le_pow_left₀ zero_le_two (show 2≤Real.exp 1 by
    linarith [Real.add_one_le_exp (1:ℝ)]) _).trans (by rw [←Real.exp_nat_mul,Real.exp_le_exp,mul_one];exact hi)
set_option maxRecDepth 4096 in
lemma room:(2:Hy ℕ)^(n^10)≤horizonN:=by
  apply (hnatCast_le (α:=ℝ)).mp
  apply le_trans _ horizonH_bounds.1
  apply hexpUpper
  rw [hnatCast_pow]
  exact (pow_le_pow_right₀ n1 (by decide:10≤11)).trans spare
variable {G:Scale}
set_option maxRecDepth 4096 in
lemma modBelow (h:EjS 2≤G) {x:Hy ℕ} (e:x≤EjN 2):G.Mod (x:Hy ℝ) :=
  Scale.Mod.mono (Grow.trans (Grow.of_nonneg_le (trop_hnatCast x) (hnatCast_le.mpr e))
    (EjS_cmp 2).2) h
def clock (h:EjS 2≤G):SAM.Clock G where
  L:=bit
  g:=idx
  g_inf:=idx_growth.2.1
  g_le:=(hnatCast_le (α:=ℝ)).mp idxBit
  N_mod:=by
    apply modBelow h
    exact phase_bound.trans ((hnatCast_le (α:=ℝ)).mp
      ((Ej_gap (by decide:1<2)).lt_of_mod (Grow.selfBound _) (zero_le_two.trans (Ej_two_le 2))).le)
  room:=room
set_option maxRecDepth 4096 in
instance (h:EjS 2≤G):(clock h).Fast:=⟨modBelow h gossip_bound⟩
set_option maxRecDepth 4096 in
lemma q_clock (h:EjS 2≤G):(clock h).q=n:=rfl
set_option maxRecDepth 4096 in
lemma N_clock (h:EjS 2≤G):(clock h).N=phase:=rfl
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq
set_option maxRecDepth 4096 in
def Large (L:(fixed ℝ)):Prop:=0<L∧(Much (Ej 4) 1 L)∧(Much 2 (hlog L) ((n:(fixed ℝ))))
open NSA.Lift
set_option maxRecDepth 4096 in
lemma large_Ej (j:ℕ) (h:4<j):Large (Ej j):=by
  refine ⟨zero_lt_two.trans_le (Ej_two_le j),Ej_gap h,?_⟩
  have c:Grow (bit:Hy ℝ) (1048576:Hy ℝ) 1:=Grow.weaken (grow_std (1048576:ℝ))
  have b:Grow (bit:Hy ℝ) (Qbits 510000000:Hy ℝ) 1:=by
    rw [←bit_trigger];exact (Grow.selfBound _).mulOne c
  have u:0≤hlog (Ej j):=by
    rw [hlog_Ej]
    exact mul_nonneg (trop_hnatCast _) ((by norm_num:(0:Hy ℝ)≤1/2).trans hlog_two.1)
  exact (nFast.lower ((Grow.of_nonneg_le u (log_Ej_trigger j).1).trans
     ((Ejbits_trigger j).2.2.change b))).toWeaker
set_option maxRecDepth 4096 in
def env (L:(fixed ℝ)):(fixed Housing.Env):=(Prog.read ((_:(_:PUnit.{1})×ℕ)×ℝ) (fun ρ=>Housing.Env) (fun ρ=>envelope ρ.1.2 ρ.2) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (N0)) (L)) _ (zc (fun w0=>(zx (N0) (zs (ℕ)) (fun w1 w2=>(zx (L) (zs (ℝ)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (Housing.Env)))))))))))
set_option maxRecDepth 4096 in
lemma env_ballast (L:(fixed ℝ)):(Prog.read ((_:(_:PUnit.{1})×ℕ)×ℝ) (fun ρ=>ℕ) (fun ρ=>(envelope ρ.1.2 ρ.2).d) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (N0)) (L)) _ (zc (fun w0=>(zx (N0) (zs (ℕ)) (fun w1 w2=>(zx (L) (zs (ℝ)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (ℕ)))))))))))=ballast:=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy N0 L
  apply ((rep_read _ _ _ _ _ _ (fun i=>⟨⟨(),a i⟩,b i⟩) (zm (zm zk u) v)).eq_iff (pnp 200 u)).mpr
  exact Filter.Eventually.of_forall fun _=>rfl
set_option maxRecDepth 4096 in
lemma env_s (L:(fixed ℝ)):(Prog.read ((_:(_:PUnit.{1})×ℕ)×ℝ) (fun ρ=>ℝ) (fun ρ=>(envelope ρ.1.2 ρ.2).s) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (N0)) (L)) _ (zc (fun w0=>(zx (N0) (zs (ℕ)) (fun w1 w2=>(zx (L) (zs (ℝ)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (ℝ)))))))))))=hexp (- (N0:(fixed ℝ))^40):=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy N0 L
  apply ((rep_read _ _ _ _ _ _ (fun i=>⟨⟨(),a i⟩,b i⟩) (zm (zm zk u) v)).eq_iff (rep_map Real.exp (pn (pnp 40 (phnat (α:=ℝ) u))))).mpr
  exact Filter.Eventually.of_forall fun _=>rfl
set_option maxRecDepth 4096 in
lemma env_zmin (L:(fixed ℝ)):(Prog.read ((_:(_:PUnit.{1})×ℕ)×ℝ) (fun ρ=>ℝ) (fun ρ=>(envelope ρ.1.2 ρ.2).zmin) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (N0)) (L)) _ (zc (fun w0=>(zx (N0) (zs (ℕ)) (fun w1 w2=>(zx (L) (zs (ℝ)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (ℝ)))))))))))=hexp L:=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy N0 L
  apply ((rep_read _ _ _ _ _ _ (fun i=>⟨⟨(),a i⟩,b i⟩) (zm (zm zk u) v)).eq_iff (rep_map Real.exp v)).mpr
  exact Filter.Eventually.of_forall fun _=>rfl
set_option maxRecDepth 4096 in
lemma env_M (L:(fixed ℝ)):(Prog.read ((_:(_:PUnit.{1})×ℕ)×ℝ) (fun ρ=>ℝ) (fun ρ=>(envelope ρ.1.2 ρ.2).M) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (N0)) (L)) _ (zc (fun w0=>(zx (N0) (zs (ℕ)) (fun w1 w2=>(zx (L) (zs (ℝ)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (ℝ)))))))))))=hexp (L^20):=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy N0 L
  apply ((rep_read _ _ _ _ _ _ (fun i=>⟨⟨(),a i⟩,b i⟩) (zm (zm zk u) v)).eq_iff (rep_map Real.exp (pnp 20 v))).mpr
  exact Filter.Eventually.of_forall fun _=>rfl
set_option maxRecDepth 4096 in
lemma env_eps (L:(fixed ℝ)):(Prog.read ((_:(_:PUnit.{1})×ℕ)×ℝ) (fun ρ=>ℝ) (fun ρ=>(envelope ρ.1.2 ρ.2).eps) (push _ (fun ρ=>ℝ) _ (push _ (fun ρ=>ℕ) _ Prog.empty (N0)) (L)) _ (zc (fun w0=>(zx (N0) (zs (ℕ)) (fun w1 w2=>(zx (L) (zs (ℝ)) (fun w3 w4=>(zb (zg (zm (zm zk w2) w4) (zs (ℝ)))))))))))=hexp (-L^30):=by
  obtain ⟨j,a,b,u,v⟩:=pair_rep_hy N0 L
  apply ((rep_read _ _ _ _ _ _ (fun i=>⟨⟨(),a i⟩,b i⟩) (zm (zm zk u) v)).eq_iff (rep_map Real.exp (pn (pnp 30 v)))).mpr
  exact Filter.Eventually.of_forall fun _=>rfl
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq
structure Live (p:(fixed Stage)):Prop where
  size:(Prog.read ((_:PUnit.{1})×Stage) (fun ρ=>ℕ) (fun ρ=>ρ.2.n) (push _ (fun ρ=>Stage) _ Prog.empty (p)) _ (zc (fun w0=>(zx (p) (zs (Stage)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℕ)))))))))=N0
  turn:(Prog.read ((_:PUnit.{1})×Stage) (fun ρ=>ℕ) (fun ρ=>2*ρ.2.half) (push _ (fun ρ=>Stage) _ Prog.empty (p)) _ (zc (fun w0=>(zx (p) (zs (Stage)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℕ)))))))))=phase
open Filter NSA.Lift
set_option maxRecDepth 4096 in
lemma nNzero:(n:Hy ℝ)≤N0:=by
  rw [N0_trigger]
  exact le_self_pow₀ n1 (by decide)
set_option maxRecDepth 4096 in
lemma geoLower:(2:Hy ℝ)^40≤N0:=by
  have h:=nFast.lt_of_mod ((Grow.twoBound _).powOne 40) n_trigger.1.le
  exact h.le.trans nNzero
set_option maxRecDepth 4096 in
lemma geoGap {L:Hy ℝ} (h:Large L):((N0:Hy ℝ)^500)^10000≤L:=by
  have a:(n:Hy ℝ)≤Ej 4:=by
    have t:=le_self_pow₀ n1 (by decide:(1048576:ℕ)≠0)
    rw [n_trigger.2] at t
    exact t.trans (Ej_zero.symm.le.trans (Ej_trigger 4).1)
  have b:Grow (Ej 4) (n:Hy ℝ) 1:=(Grow.of_nonneg_le n_trigger.1.le a).trans (Grow.selfBound _)
  rw [N0_trigger]
  exact (h.2.1.lt_of_mod (((b.powOne 128).powOne 500).powOne 10000) h.1.le).le
set_option maxRecDepth 4096 in
lemma geoCompact {L:Hy ℝ} (h:Large L):L≤hexp N0 :=
  logToExp h.1 ((h.2.2.lt_of_mod (Grow.refl _) n_trigger.1.le).le.trans nNzero)
set_option maxRecDepth 4096 in
lemma geoTurn {L:Hy ℝ} (h:Large L):(phase:Hy ℝ)≤L:=by
  have a:Ej 1≤Ej 4:=((Ej_gap (by decide:1<4)).lt_of_mod (Grow.selfBound _)
    (zero_le_two.trans (Ej_two_le _))).le
  exact (hnatCast_le.mpr phase_bound).trans (a.trans (h.2.1.lt_of_mod (Grow.selfBound _) h.1.le).le)
set_option maxRecDepth 4096 in
private lemma geoFiniteMake {a b:ℕ} {L:ℝ} (ha:1≤a) (hb:1≤b)
    (lo:2^40≤((((2:ℕ)^a)^128:ℕ):ℝ))
    (gap:((((((2:ℕ)^a)^128:ℕ):ℝ)^500)^10000)≤L)
    (hi:L≤Real.exp ((((2:ℕ)^a)^128:ℕ):ℝ))
    (turn:(((2:ℕ)^(a*b^3):ℕ):ℝ)≤L) :
    ∃ p:Stage,p.n=(2^a)^128∧2*p.half=2^(a*b^3)∧p.L=L:=by
  have j:1≤a*b^3:=Nat.mul_pos ha (pow_pos hb _)
  let m:=2^(a*b^3-1)
  have t:2*m=2^(a*b^3):=by unfold m;rw [←pow_succ',Nat.sub_add_cancel j]
  have h:1≤(m:ℝ):=Nat.one_le_cast.mpr (pow_pos (by decide:(0:ℕ)<2) _)
  have u:(m:ℝ)≤L:=by rw [←t,Nat.cast_mul,Nat.cast_ofNat] at turn;linarith
  exact ⟨⟨(2^a)^128,L,m,lo,⟨a*128,(pow_mul ..).symm⟩,gap,hi,h,u⟩,rfl,t,rfl⟩
set_option maxRecDepth 4096 in
lemma realize {L:(fixed ℝ)} (h:Large L) :
    ∃ p:(fixed Stage),Live p∧(Prog.read ((_:PUnit.{1})×Stage) (fun ρ=>ℝ) (fun ρ=>ρ.2.L) (push _ (fun ρ=>Stage) _ Prog.empty (p)) _ (zc (fun w0=>(zx (p) (zs (Stage)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (ℝ)))))))))=L∧(Prog.read ((_:PUnit.{1})×Stage) (fun ρ=>Housing.Env) (fun ρ=>ρ.2.e) (push _ (fun ρ=>Stage) _ Prog.empty (p)) _ (zc (fun w0=>(zx (p) (zs (Stage)) (fun w1 w2=>(zb (zg (zm zk w2) (zs (Housing.Env)))))))))=env L:=by
  obtain ⟨j,A,B,ha,hb⟩:=pair_rep_hy bit idx
  obtain ⟨r,D,hd⟩:=(rep_std j ℝ).exists_rep L
  have a:=ha.reidx r
  have b:=hb.reidx r
  have c:=pnp 128 (ppow (rep_std r.stage (2:ℕ)) a)
  have t:=ppow (rep_std r.stage (2:ℕ)) (pm a (pnp 3 b))
  have nr:=phnat (α:=ℝ) c
  have tr:=phnat (α:=ℝ) t
  have ha1:(1:Hy ℕ)≤bit:=by
    apply (hnatCast_le (α:=ℝ)).mp
    rw [hnatCast_one];exact idx1.trans idxBit
  have hb1:(1:Hy ℕ) ≤ idx:=by
    apply (hnatCast_le (α:=ℝ)).mp
    rw [hnatCast_one];exact idx1
  have l:=(ple (pnp 40 (rep_std r.stage (2:ℝ))) nr).mp geoLower
  have g:=(ple (pnp 10000 (pnp 500 nr)) hd).mp (geoGap h)
  have u:=(ple hd (rep_map Real.exp nr)).mp (geoCompact h)
  have v:=(ple tr hd).mp (geoTurn h)
  let Good:=fun (i:Sample) (p:Stage) =>
    p.n=(2^(A (r i)))^128∧2*p.half=2^(A (r i)*(B (r i))^3)∧p.L=D i
  have ev:∀ᶠ i in base r.stage, ∃ p,Good i p:=by
    filter_upwards [l,g,u,v,(ple (rep_std r.stage (1:ℕ)) a).mp ha1,
      (ple (rep_std r.stage (1:ℕ)) b).mp hb1] with i li gi ui vi ai bi
    exact geoFiniteMake ai bi li gi ui vi
  classical
  obtain ⟨_,p0,_⟩:=ev.exists
  let W:=fun i=>if q:∃ p,Good i p then q.choose else p0
  have ew:∀ᶠ i in base r.stage,Good i (W i) :=
    ev.mono fun i q=>by simp only [W,dite_eq_left q];exact q.choose_spec
  let p:Hy Stage:=germ r.stage W
  have tp:=zm (Γ:=PUnit.{1}) (α:=fun _=>Stage) zk (rep_germ r.stage W)
  refine ⟨p,⟨?_,?_⟩,?_,?_⟩
  · apply ((rep_read _ _ _ _ _ _ _ tp).eq_iff c).mpr
    exact ew.mono fun _ e=>e.1
  · apply ((rep_read _ _ _ _ _ _ _ tp).eq_iff t).mpr
    exact ew.mono fun _ e=>e.2.1
  · apply ((rep_read _ _ _ _ _ _ _ tp).eq_iff hd).mpr
    exact ew.mono fun _ e=>e.2.2
  · have tn:=zm (Γ:=PUnit.{1}) (α:=fun _=>ℕ) zk c
    have tl:=zm (Γ:=(_:PUnit.{1})×ℕ) (α:=fun _=>ℝ) tn hd
    apply ((rep_read _ (fun _=>Housing.Env) _ _ _ _ _ tp).eq_iff (rep_read _ (fun _=>Housing.Env) _ _ _ _ _ tl)).mpr
    exact ew.mono fun i e=>by
      change envelope (W i).n (W i).L=_
      rw [e.1,e.2.2]
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
open scoped Classical
variable {p:Stage}
open Finset
namespace Stage
variable (p:Stage)
set_option maxRecDepth 4096 in
lemma NScale {c:ℝ} {m n:ℕ} (hc:c≤2^40) (h:m<n) :
    c*(1/p.N^n)≤1/p.N^m:=by
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos p.N_pos _) (pow_pos p.N_pos _),one_mul]
  exact p.powPay hc h
set_option maxRecDepth 4096 in
lemma sN {m n:ℕ} (hm:m≤500) (hn:0<n):p.e.s^n≤1/p.N^m:=by
  have h:=p.sA (by decide:1≤10000) hn
  rw [pow_one,p.cast_A] at h
  exact h.trans (one_div_le_one_div_of_le (pow_pos p.N_pos m) (pow_le_pow_right₀ p.N1 hm))
set_option maxRecDepth 4096 in
lemma nInv (p:Stage) (m:ℕ):1/p.N^m≤1:=(div_le_one (pow_pos p.N_pos _)).mpr (one_le_pow₀ p.N1)
set_option maxRecDepth 4096 in
lemma dScale {m n:ℕ} (h:m<n) :
    (p.e.d:ℝ)*p.e.s^n+p.e.s^n≤p.e.s^m:=by
  have e:(p.e.d:ℝ)+1≤p.A:=by linarith only [p.d1000,p.A_d]
  have b:=p.sA (by decide:1≤10000) (by decide:0<1)
  rw [pow_one,pow_one,le_div_iff₀ p.A_pos'] at b
  have c:=pow_le_pow_of_le_one p.s_rule.1.le p.s1 h
  rw [pow_succ] at c
  linarith only [mul_le_mul_of_nonneg_left c p.A_pos'.le,mul_le_mul_of_nonneg_left b (pow_pos p.s_rule.1 m).le,
    mul_le_mul_of_nonneg_right e (pow_pos p.s_rule.1 n).le]
def scale:=(p.half*(p.copies:ℝ))/p.mesh^p.e.d/(2*Fintype.card (Share p))
def coin:=p.scale*p.unit
def streak:=p.coin*p.signal
set_option maxRecDepth 4096 in
lemma shares_pos:(0:ℝ)<Fintype.card (Share p):=by positivity
set_option maxRecDepth 4096 in
lemma scale_pos:0<p.scale:=by
  exact div_pos (div_pos (mul_pos (zero_lt_one.trans_le p.half_pos) (p.zPos.trans_le p.copies_rule.1))
    (pow_pos p.meshPos _)) (mul_pos zero_lt_two p.shares_pos)
set_option maxRecDepth 4096 in
lemma coin_pos:0<p.coin:=mul_pos p.scale_pos p.unit_pos
set_option maxRecDepth 4096 in
lemma streak_eq:p.streak=p.coin*p.signal:=rfl
set_option maxRecDepth 4096 in
lemma signal_eq:p.signal=(Real.log 2)^3/(2*p.N^40):=rfl
end Stage
def stake (X:Mask p):ℝ:=shareCount X/(2*Fintype.card (Share p))
set_option maxRecDepth 4096 in
lemma stake_all:stake (fun _:Node p=>True)=1/2:=by
  unfold stake shareCount
  rw [Fintype.card_subtype,filter_true,card_univ]
  field_simp [p.shares_pos.ne']
set_option maxRecDepth 4096 in
lemma stake_nonneg (X:Mask p):0 ≤ stake X :=
  div_nonneg (shareCount_nonneg _) (by positivity)
set_option maxRecDepth 4096 in
lemma stake_mono {X Y:Mask p} (h:∀ x,X x→Y x) :
    stake X ≤ stake Y:=by
  rw [stake,stake,shareCount_sum,shareCount_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_right (yn_mono (h x)) (Nat.cast_nonneg _)))
    (by positivity)
namespace Stage
set_option maxRecDepth 4096 in
lemma stake_rule (X:Mask p):0 ≤ stake X∧stake X≤1/2 :=
  ⟨stake_nonneg X,by rw [←stake_all (p:=p)];exact stake_mono (by simp)⟩
end Stage
variable (s:Board p)
def scene:Mask p:=fun x=>x.s=s
set_option maxRecDepth 4096 in
lemma sum_stake : ∑ s:Board p,stake (scene s)=1/2:=by
  rw [←stake_all (p:=p)]
  simp only [stake,shareCount_sum,yn_true,←sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x.s]
  · simp [scene]
  · intro t _ ne;simp [scene,Ne.symm ne]
  · simp
set_option maxRecDepth 4096 in
lemma stake_slice {X:Mask p} (h:∀ x,X x→x.s=s) :
    stake X=(∑ w:FloorPop s,yn (X ⟨s,w⟩))*s.shares/(2*Fintype.card (Share p)):=by
  rw [stake,shareCount_sum,Fintype.sum_sigma,sum_eq_single s]
  · rw [sum_mul]
  · intro t _ ne
    exact sum_eq_zero fun w _=>by rw [yn_eq_zero (fun hx=>ne (h _ hx)),zero_mul]
  · simp
set_option maxRecDepth 4096 in
lemma stake_scene :
    stake (scene s)=Fintype.card (FloorPop s)*(s.shares:ℝ) /
      (2*Fintype.card (Share p)):=by
  rw [stake_slice s (X:=scene s) (fun _ h=>h)]
  simp [scene,Node.s]
set_option maxRecDepth 4096 in
lemma stake_freq {X:Mask p} (h:∀ x,X x→x.s=s) :
    stake X=stake (scene s)*freq (fun w:FloorPop s=>X ⟨s,w⟩):=by
  rw [stake_slice s h,stake_scene, ←Fintype.card_mul_expect,freq]
  ring
set_option maxRecDepth 4096 in
lemma valuation :
    Close (p.e.s^450) (stake (scene s)) (p.scale*s.price):=by
  rw [stake_scene,Fintype.card_prod,Fintype.card_prod,card_lane,Fintype.card_fin,
    card_pad,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have e:p.scale*s.price=s.lanes*(p.half*(s.B/(p.mesh*s.P))^p.e.d) *
      (p.copies/s.P^8)/(2*Fintype.card (Share p)):=by
    rw [Stage.scale,Shape.price,div_pow,mul_pow,pow_add]
    ring
  rw [e]
  apply Close.div_right _ (by positivity)
  exact ((((s.grid_close.pow _).mul_left (by positivity)).mul_left (by positivity)).mul
    s.shares_close).widen (p.dScale (by decide))
set_option maxRecDepth 4096 in
lemma value_near:Close (10^7/p.N^40) (stake (scene s)) p.coin :=
  ((valuation s).trans (s.near_unit.mul_left p.scale_pos.le)).widen (by
    have h:=p.sN (by decide:40≤500) (by decide:0<450)
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h,inv_pos.mpr (pow_pos p.N_pos 40)])
set_option maxRecDepth 4096 in
lemma coin_comp:factor2 (stake (scene s)) p.coin :=
  (value_near s).coarse (by
    rw [div_le_iff₀ (pow_pos p.N_pos _)]
    linarith only [p.Nbig,le_self_pow₀ p.N1 (by decide:40≠0)])
namespace Stage
set_option maxRecDepth 4096 in
lemma coin_rule (p:Stage):1/(p.A:ℝ)^3≤p.coin∧p.coin≤1:=by
  have h:=sum_le_sum (s:=univ) (fun (s:Board p) _=>(coin_comp s).2)
  rw [sum_stake,sum_const,card_univ,nsmul_eq_mul] at h
  constructor
  · rw [div_le_iff₀ (pow_pos p.A_pos' _),pow_succ]
    have a:=mul_le_mul_of_nonneg_right p.card_board.2 p.coin_pos.le
    have b:=mul_le_mul_of_nonneg_left (show (4:ℝ)≤p.A by linarith only [p.A_big])
      (mul_pos p.coin_pos (pow_pos p.A_pos' 2)).le
    linarith only [h,a,b]
  linarith [(coin_comp p.blank).1,p.stake_rule (scene p.blank)]
end Stage
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v w
variable {Γ:Type u}
lemma laterValMass {C:Context Γ} {I:Obj.{v}} {x:I} {a:Γ->Type v}
 {f g:∀ t,a t} (h:Val C x f) (e:f=g):Val C x g:=e ▸ h
abbrev askMass (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (solve | repeat' first | apply selfModelLand | apply modelStepLand | rfl)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply evalAt | apply typeV | apply dataD | apply mapV | apply mapV₂
       | apply finiteAt | apply truthAt
       | apply ltAt | apply leAt
       | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV) | (intro;apply laterValMass)
       | (dsimp +instances only [imLand,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try (solve | exact here1 | exact here2 | exact prev here | exact prev (prev here))
     all_goals try rfl):=d
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
