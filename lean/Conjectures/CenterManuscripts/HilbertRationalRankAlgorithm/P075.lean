import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P074
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
namespace Zig
namespace Std
def Window (U:Type):ℕ→Type
  | 0=>Unit
  | i+1=>U×Window U i×Window U i
variable {U J:Type} {k:ℕ}
instance [Nonempty U] (i:ℕ):Nonempty (Window U i):=by
  induction i <;> rw [Window] <;> infer_instance
instance [Finite U] (i:ℕ):Finite (Window U i):=by
  induction i <;> rw [Window] <;> infer_instance
lemma card (i:ℕ):Nat.card (Window U i)=Nat.card U^(2^i-1):=by
  induction i with
  | zero=>simp [Window]
  | succ i ih =>
    have:0<2^i:=by positivity
    rw [Window,Nat.card_prod,Nat.card_prod,ih,←pow_add,←pow_succ',pow_succ 2]
    congr 1;omega
abbrev Key (J:Type):=J×Bool×Bool
abbrev Ticket (k:ℕ) (J:Type):=Fin k×(Fin k→Key J×Bool)
def net (c:J→Equiv.Perm U) (g:U→Ticket k J) :
    (i:ℕ)→U→Equiv.Perm (Window U i)
  | 0,_ => .refl _
  | i+1,u=>Path.follow (Path.stepK (move (net c g i) c)) (g u).2 (g u).1.val
abbrev Dice (U J:Type) (k h:ℕ):=Key J×(Fin k×U×Window U h)
abbrev State (U:Type):=Σ i:ℕ,ℕ×Window U i
variable {h:ℕ}
open OAI.NumberTheory.EllipticRank.SAM.Std Classical
def select (i:ℕ):Dice U J k h→Fin k×U×Window U i :=
  if g:∃ f:Dice U J k h→Fin k×U×Window U i,OAI.NumberTheory.EllipticRank.SAM.Std.Balanced f then g.choose
  else fun d =>
    have:Nonempty U:=⟨d.2.2.1⟩
    (d.2.1,d.2.2.1,Classical.ofNonempty)
lemma select_balanced [Finite U] {i:ℕ} (l:i≤h) :
    OAI.NumberTheory.EllipticRank.SAM.Std.Balanced (select (U:=U) (J:=J) (k:=k) (h:=h) i):=by
  have e:∃ f:Dice U J k h→Fin k×U×Window U i,OAI.NumberTheory.EllipticRank.SAM.Std.Balanced f:=by
    have d:Nat.card (Window U i) ∣ Nat.card (Window U h):=by
      rw [card,card];apply pow_dvd_pow;gcongr
    obtain ⟨p,b⟩:=OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.of_dvd d
    exact ⟨_,(OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.id.prod (OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.id.prod b)).comp OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.snd⟩
  rw [select,dite_eq_left e]
  exact e.choose_spec
def link (c:J→Equiv.Perm U) (g:U→Ticket k J) (b:Bool)
    (s:State U) (d:Dice U J k h):State U :=
  match s with
  | ⟨i,0,w⟩ =>
    let a:=select i d
    ⟨i+1,a.1.val,a.2.1,a.2.2,w⟩
  | ⟨0,_,_⟩=>s
  | ⟨i+1,t+1,w⟩ =>
    ⟨i+1,t,if b then move (net c g i) c d.1 w else w⟩
def project (w:Window U h) (s:State U):Window U h :=
  if p:s.1=h then p ▸ s.2.2 else w
end Std
def Window (U:NSA.Obj.{0}) (i:(fixed ℕ)):NSA.Obj.{0}:=(obj (ad (ad start U) i) (fun ρ=>Std.Window ρ.1.2 ρ.2))
def State (U:NSA.Obj.{0}):NSA.Obj.{0}:=(obj (ad start U) (fun ρ=>Std.State ρ.2))
abbrev Ticket (k:(fixed ℕ)) (J:NSA.Obj.{0}):=TimeTrail k (Key J)
abbrev Dice (U J:NSA.Obj.{0}) (k h:(fixed ℕ)) :=
  (ProdObj (Key J) (Seat k U (Window U h)))
variable {U J:NSA.Obj.{0}} {k h:(fixed ℕ)}
instance [f:HFinite U] (i:fixed ℕ):HFinite (Window U i):=by
  suffices hyp:HFinite U→HFinite (Window U i) from hyp f
  refine (ask (ad (ad start U) i) _).use ?_
  rintro ⟨⟨_,U⟩,i⟩ h
  exact (inferInstanceAs (Finite (Std.Window U i)))
instance [f:Nonempty U] (i:fixed ℕ):Nonempty (Window U i):=by
  suffices hyp:Nonempty U→Nonempty (Window U i) from hyp f
  refine (ask (ad (ad start U) i) _).use ?_
  rintro ⟨⟨_,U⟩,i⟩ h
  exact (inferInstanceAs (Nonempty (Std.Window U i)))
lemma card (i:(fixed ℕ)):hcard (Window U i)=hcard U^((2:(fixed ℕ))^i - 1):=by
  (refine (ask (ad (ad start U) i) _).use ?_;rintro ⟨⟨_,U⟩,i⟩);exact Std.card _
def cell (i t:(fixed ℕ)) (w:Window U i):State U:=(by refine (im (ad (ad (ad (ad start U) i) t) w) _).pick ?_;exact (fun ρ=>⟨ρ.1.1.2,(ρ.1.2,ρ.2)⟩))
def priority (U:NSA.Obj.{0}) (k h:(fixed ℕ)):(Arr (State U) (fixed ℕ)) :=
  (by refine (im (ad (ad (ad start U) h) k) _).pick ?_;exact (fun ρ s=>(ρ.1.2 - s.fst)*(ρ.2+1)+(s.snd.1)))
def tile (U:NSA.Obj.{0}) (i:(fixed ℕ)) :
    HEquiv (Tile U (Window U i)) (Window U (i+1)):=(by refine (im (ad (ad start U) i) _).pick ?_;exact (fun ρ=>Equiv.refl (ρ.1.2×Std.Window ρ.1.2 ρ.2×Std.Window ρ.1.2 ρ.2)))
def project (w:Window U h):(Arr (State U) (Window U h)) :=
  (by refine (im (ad (ad (ad start U) h) w) _).pick ?_;exact (fun ρ=>Std.project ρ.2))
def select (i:(fixed ℕ)):(Arr (Dice U J k h) (Seat k U (Window U i))) :=
  (by refine (im (ad (ad (ad (ad (ad start U) J) k) h) i) _).pick ?_;exact (fun ρ=>Std.select ρ.2))
def key:(Arr (Dice U J k h) (Key J)):=(by refine (im (ad (ad (ad (ad start J) k) U) h) _).pick ?_;exact (fun ρ=>Prod.fst))
variable (c:Net U J) (g:(Arr U (Ticket k J)))
def link (h:(fixed ℕ)) (b:Bit):Op (State U) (Dice U J k h) :=
  (by refine (im (ad (ad (ad (ad (ad (ad (ad start U) J) k) h) c) g) b) _).pick ?_;exact (fun ρ=>Std.link ρ.1.1.2 ρ.1.2 ρ.2))
def net (i:(fixed ℕ)):Net (Window U i) U:=(by refine (im (ad (ad (ad (ad (ad (ad start U) J) k) c) g) i) _).pick ?_;exact (fun ρ=>Std.net ρ.1.1.2 ρ.1.2 ρ.2))
open NSA.Tiny NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma repZW {S:NSA.ShelfModel.Stage} {aU:Sample→Type}
    {i:fixed ℕ} {ai:Sample→ℕ} (vU:Rep S U aU) (vi:Rep S i ai) :
    Rep S (Window U i) (fun r=>Std.Window (aU r) (ai r)):=by
  dsimp only [Window,obj,ad,extend,start]
  exact rep_readType _ _ _ _ (zm (zm zk vU) vi)
private lemma repZS {S:NSA.ShelfModel.Stage} {aU:Sample→Type} (vU:Rep S U aU) :
    Rep S (State U) (fun r=>Std.State (aU r)):=by
  dsimp only [State,obj,ad,extend,start]
  exact rep_readType _ _ _ _ (zm zk vU)
private lemma repZmove {S:NSA.ShelfModel.Stage}
    {U:NSA.Obj.{0}} {aU:Sample→Type}
    {I:NSA.Obj.{0}} {aI:Sample→Type}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {p:Net I U} {ap:∀ r,aU r→Equiv.Perm (aI r)}
    {c:Net U J} {ac:∀ r,aJ r→Equiv.Perm (aU r)}
    (vU:Rep S U aU) (vI:Rep S I aI) (vJ:Rep S J aJ) (vp:Rep S p ap) (vc:Rep S c ac) :
    Rep S (move p c) (fun r=>Std.move (ap r) (ac r)):=by
  dsimp only [move,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm zk vU) vI) vJ) vp) vc)
private lemma repZtile {S:NSA.ShelfModel.Stage}
    {U:NSA.Obj.{0}} {aU:Sample→Type}
    {i:fixed ℕ} {ai:Sample→ℕ}
    (vU:Rep S U aU) (vi:Rep S i ai) :
    Rep S (tile U i) (fun r=>Equiv.refl (aU r×Std.Window (aU r) (ai r)×Std.Window (aU r) (ai r))):=by
  dsimp only [tile,Image.pick,ad,extend,start,im]
  exact zr (zm (zm zk vU) vi)
private lemma repZcell {S:NSA.ShelfModel.Stage}
    {U:NSA.Obj.{0}} {aU:Sample→Type}
    {i:fixed ℕ} {ai:Sample→ℕ}
    {t:fixed ℕ} {act:Sample→ℕ}
    {w:Window U i} {aw:∀ r,Std.Window (aU r) (ai r)}
    (vU:Rep S U aU) (vi:Rep S i ai) (vt:Rep S t act) (vw:Rep S w aw) :
    Rep S (cell i t w) (fun r=>(⟨ai r,act r,aw r⟩:Std.State (aU r))):=by
  dsimp only [cell,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm zk vU) vi) vt) vw)
private lemma repZnet {S:NSA.ShelfModel.Stage}
    {U:NSA.Obj.{0}} {aU:Sample→Type}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {k:fixed ℕ} {ak:Sample→ℕ}
    {c:Net U J} {ac:∀ r,aJ r→Equiv.Perm (aU r)}
    {g:Arr U (Ticket k J)} {ag:∀ r,aU r→Std.Ticket (ak r) (aJ r)}
    {i:fixed ℕ} {ai:Sample→ℕ}
    (vU:Rep S U aU) (vJ:Rep S J aJ) (vk:Rep S k ak) (vc:Rep S c ac) (vg:Rep S g ag) (vi:Rep S i ai) :
    Rep S (net c g i) (fun r=>Std.net (ac r) (ag r) (ai r)):=by
  dsimp only [net,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm (zm zk vU) vJ) vk) vc) vg) vi)
private lemma repZstroll {S:NSA.ShelfModel.Stage}
    {k:fixed ℕ} {ak:Sample→ℕ}
    {U:NSA.Obj.{0}} {aU:Sample→Type}
    {I:NSA.Obj.{0}} {aI:Sample→Type}
    {p:Net I U} {ap:∀ r,aU r→Equiv.Perm (aI r)}
    (vk:Rep S k ak) (vU:Rep S U aU) (vI:Rep S I aI) (vp:Rep S p ap) :
    Rep S (stroll k p) (fun r=>fun z:Fin (ak r)×(Fin (ak r)→aU r×Bool)=>Path.follow (Path.stepK (ap r)) z.2 z.1.val):=by
  dsimp only [stroll,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm zk vk) vU) vI) vp)
private lemma repZlink {S:NSA.ShelfModel.Stage}
    {U:NSA.Obj.{0}} {aU:Sample→Type}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {k:fixed ℕ} {ak:Sample→ℕ}
    {h:fixed ℕ} {ah:Sample→ℕ}
    {c:Net U J} {ac:∀ r,aJ r→Equiv.Perm (aU r)}
    {g:Arr U (Ticket k J)} {ag:∀ r,aU r→Std.Ticket (ak r) (aJ r)}
    {b:Bit} {ab:Sample→Bool}
    (vU:Rep S U aU) (vJ:Rep S J aJ) (vk:Rep S k ak) (vh:Rep S h ah) (vc:Rep S c ac) (vg:Rep S g ag) (vb:Rep S b ab) :
    Rep S (link c g h b) (fun r=>Std.link (h:=ah r) (ac r) (ag r) (ab r)):=by
  dsimp only [link,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm (zm (zm zk vU) vJ) vk) vh) vc) vg) vb)
private lemma repZkey {S:NSA.ShelfModel.Stage}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {k:fixed ℕ} {ak:Sample→ℕ}
    {U:NSA.Obj.{0}} {aU:Sample→Type}
    {h:fixed ℕ} {ah:Sample→ℕ}
    (vJ:Rep S J aJ) (vk:Rep S k ak) (vU:Rep S U aU) (vh:Rep S h ah) :
    Rep S (key (U:=U) (J:=J) (k:=k) (h:=h)) (fun r=>(fun d:Std.Dice (aU r) (aJ r) (ak r) (ah r)=>d.1)):=by
  dsimp only [key,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm zk vJ) vk) vU) vh)
private lemma repZselect {S:NSA.ShelfModel.Stage}
    {U:NSA.Obj.{0}} {aU:Sample→Type}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {k:fixed ℕ} {ak:Sample→ℕ}
    {h:fixed ℕ} {ah:Sample→ℕ}
    {i:fixed ℕ} {ai:Sample→ℕ}
    (vU:Rep S U aU) (vJ:Rep S J aJ) (vk:Rep S k ak) (vh:Rep S h ah) (vi:Rep S i ai) :
    Rep S (select (U:=U) (J:=J) (k:=k) (h:=h) i) (fun r=>Std.select (U:=aU r) (J:=aJ r) (k:=ak r) (h:=ah r) (ai r)):=by
  dsimp only [select,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm zk vU) vJ) vk) vh) vi)
lemma net_step (i:(fixed ℕ)) (w:Tile U (Window U i)) (u:U) :
    net c g (i+1) u (tile U i w) =
      tile U i (stroll k (move (net c g i) c) (g u) w):=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ i) _ k) _ J) _ U)) fun _ => ?_
  refine zx U (zs Type) fun _ hU => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx k (zs ℕ) fun _ hk => ?_
  refine zx i (zs ℕ) fun _ hi => ?_
  refine zd c (rep_arr hJ (rep_equiv hU hU)) fun r0 _ hc => ?_
  refine zd g (rep_arr (hU.reidx r0) (rep_prod (rep_hfin (hk.reidx r0)) (rep_arr (rep_hfin (hk.reidx r0)) (rep_prod (rep_prod (hJ.reidx r0) (rep_prod (zs Bool) (zs Bool))) (zs Bool))))) fun r1 _ hg => ?_
  refine zd u ((hU.reidx r0).reidx r1) fun r2 _ hu => ?_
  refine zd w (rep_prod (((hU.reidx r0).reidx r1).reidx r2) (rep_prod (repZW (((hU.reidx r0).reidx r1).reidx r2) (((hi.reidx r0).reidx r1).reidx r2)) (repZW (((hU.reidx r0).reidx r1).reidx r2) (((hi.reidx r0).reidx r1).reidx r2)))) fun r3 _ hw => ?_
  have vU:=((((hU.reidx r0).reidx r1).reidx r2).reidx r3)
  have vJ:=((((hJ.reidx r0).reidx r1).reidx r2).reidx r3)
  have vk:=((((hk.reidx r0).reidx r1).reidx r2).reidx r3)
  have vi:=((((hi.reidx r0).reidx r1).reidx r2).reidx r3)
  have vc:=(((hc.reidx r1).reidx r2).reidx r3)
  have vg:=((hg.reidx r2).reidx r3)
  have vu:=(hu.reidx r3)
  have vw:=hw
  have wR:=repZW vU vi
  have tileR:=rep_prod vU (rep_prod wR wR)
  have ii:=pa vi (po _)
  have wR':=repZW vU ii
  have kR:=rep_prod vJ (rep_prod (zs Bool) (zs Bool))
  have tR:=rep_prod (rep_hfin vk) (rep_arr (rep_hfin vk) (rep_prod kR (zs Bool)))
  have z:=rep_hevalEq tileR wR' (repZtile vU vi) vw
  have n₀:=repZnet vU vJ vk vc vg vi
  have n₁:=repZnet vU vJ vk vc vg ii
  have l:=rep_hevalEq wR' wR' (rep_ieval vU (rep_equiv wR' wR') n₁ vu) z
  have m:=repZmove vU wR vJ n₀ vc
  have y:=repZstroll vk kR tileR m
  have f:=rep_ieval tR (rep_equiv tileR tileR) y (rep_ieval vU tR vg vu)
  have r:=rep_hevalEq tileR wR' (repZtile vU vi) (rep_hevalEq tileR tileR f vw)
  exact zb (zf (ze l r) (fun _=>rfl))
@[simp] theorem project_cell (w:Window U h) t v :
    project w (cell h t v)=v:=by (refine (ask (ad (ad (ad (ad (ad start U) h) w) t) v) _).use ?_;rintro ⟨⟨⟨⟨⟨_,U⟩,h⟩,w⟩,t⟩,v⟩);simp [Std.project]
@[simp] theorem priority_cell (k h i t:(fixed ℕ)) w :
    priority U k h (cell i t w)=(h-i)*(k+1)+t:=by (refine (ask (ad (ad (ad (ad (ad (ad start U) h) k) i) t) w) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,U⟩,h⟩,k⟩,i⟩,t⟩,w⟩);rfl
lemma select_balanced [f:HFinite U] {i:(fixed ℕ)} (l:i≤h) :
    Balanced (select (U:=U) (J:=J) (k:=k) (h:=h) i):=by
  suffices hh:HFinite U→i≤h→Balanced (select (U:=U) (J:=J) (k:=k) (h:=h) i) from hh f l
  refine (ask (ad (ad (ad (ad (ad start U) i) h) J) k) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,U⟩,i⟩,h⟩,J⟩,k⟩ f l
  exact Std.select_balanced l
lemma key_balanced:Balanced (key (U:=U) (J:=J) (k:=k) (h:=h)):=by
  (refine (ask (ad (ad (ad (ad start J) k) U) h) _).use ?_;rintro ⟨⟨⟨⟨_,J⟩,k⟩,U⟩,h⟩);exact OAI.NumberTheory.EllipticRank.SAM.Std.Balanced.fst
abbrev slot (i t:(fixed ℕ)) (w:Tile U (Window U i)):=cell (i+1) t (tile U i w)
private lemma kicks (i t:fixed ℕ) (w:Tile U (Window U i)) (d:Dice U J k h) :
    link c g h (std false) (slot i (t+1) w) d=slot i t w ∧
    link c g h (std true) (slot i (t+1) w) d=slot i t (move (net c g i) c (key d) w):=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ t) _ h) _ i) _ k) _ J) _ U)) fun _ => ?_
  refine zx U (zs Type) fun _ hU => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx k (zs ℕ) fun _ hk => ?_
  refine zx i (zs ℕ) fun _ hi => ?_
  refine zx h (zs ℕ) fun _ hh => ?_
  refine zx t (zs ℕ) fun _ ht => ?_
  refine zd c (rep_arr hJ (rep_equiv hU hU)) fun r0 _ hc => ?_
  refine zd g (rep_arr (hU.reidx r0) (rep_prod (rep_hfin (hk.reidx r0)) (rep_arr (rep_hfin (hk.reidx r0)) (rep_prod (rep_prod (hJ.reidx r0) (rep_prod (zs Bool) (zs Bool))) (zs Bool))))) fun r1 _ hg => ?_
  refine zd w (rep_prod ((hU.reidx r0).reidx r1) (rep_prod (repZW ((hU.reidx r0).reidx r1) ((hi.reidx r0).reidx r1)) (repZW ((hU.reidx r0).reidx r1) ((hi.reidx r0).reidx r1)))) fun r2 _ hw => ?_
  refine zd d (rep_prod (rep_prod (((hJ.reidx r0).reidx r1).reidx r2) (rep_prod (zs Bool) (zs Bool))) (rep_prod (rep_hfin (((hk.reidx r0).reidx r1).reidx r2)) (rep_prod (((hU.reidx r0).reidx r1).reidx r2) (repZW (((hU.reidx r0).reidx r1).reidx r2) (((hh.reidx r0).reidx r1).reidx r2))))) fun r3 _ hd => ?_
  have vU:=((((hU.reidx r0).reidx r1).reidx r2).reidx r3)
  have vJ:=((((hJ.reidx r0).reidx r1).reidx r2).reidx r3)
  have vk:=((((hk.reidx r0).reidx r1).reidx r2).reidx r3)
  have vi:=((((hi.reidx r0).reidx r1).reidx r2).reidx r3)
  have vh:=((((hh.reidx r0).reidx r1).reidx r2).reidx r3)
  have vt:=((((ht.reidx r0).reidx r1).reidx r2).reidx r3)
  have vc:=(((hc.reidx r1).reidx r2).reidx r3)
  have vg:=((hg.reidx r2).reidx r3)
  have vw:=(hw.reidx r3)
  have vd:=hd
  have wR:=repZW vU vi
  have tileR:=rep_prod vU (rep_prod wR wR)
  have ii:=pa vi (po _)
  have wR':=repZW vU ii
  have kR:=rep_prod vJ (rep_prod (zs Bool) (zs Bool))
  have tR:=rep_prod (rep_hfin vk) (rep_arr (rep_hfin vk) (rep_prod kR (zs Bool)))
  have dR:=rep_prod kR (rep_prod (rep_hfin vk) (rep_prod vU (repZW vU vh)))
  have sR:=repZS vU
  have z:=rep_hevalEq tileR wR' (repZtile vU vi) vw
  have x:=repZcell vU ii (pa vt (po _)) z
  have f:=repZlink vU vJ vk vh vc vg (zs false)
  have t₁:=repZlink vU vJ vk vh vc vg (zs true)
  have a:=rep_ieval dR sR (rep_ieval sR (rep_arr dR sR) f x) vd
  have b:=rep_ieval dR sR (rep_ieval sR (rep_arr dR sR) t₁ x) vd
  have m:=repZmove vU wR vJ (repZnet vU vJ vk vc vg vi) vc
  have y:=rep_ieval dR kR (repZkey vJ vk vU vh) vd
  have e:=rep_hevalEq tileR tileR (rep_ieval kR (rep_equiv tileR tileR) m y) vw
  have r:=rep_hevalEq tileR wR' (repZtile vU vi) e
  exact zb ⟨zf (ze a (repZcell vU ii vt z)) (fun _=>rfl),
    zf (ze b (repZcell vU ii vt r)) (fun _=>rfl)⟩
lemma kick_left (i t:(fixed ℕ)) (w:Tile U (Window U i)) (d:Dice U J k h) :
    link c g h (std false) (slot i (t+1) w) d=slot i t w:=by
  exact (kicks c g i t w d).1
lemma kick_right (i t:(fixed ℕ)) (w:Tile U (Window U i)) (d:Dice U J k h) :
    link c g h (std true) (slot i (t+1) w) d=slot i t (move (net c g i) c (key d) w):=by
  exact (kicks c g i t w d).2
lemma pick (i:(fixed ℕ)) (w:Window U i) (d:Dice U J k h) (b:Bit) :
    link c g h b (cell i 0 w) d =
      let s:=select i d
      slot i (hval (ifst s)) (point (ifst (isnd s)) (isnd (isnd s)) w):=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ b) _ h) _ i) _ k) _ J) _ U)) fun _ => ?_
  refine zx U (zs Type) fun _ hU => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx k (zs ℕ) fun _ hk => ?_
  refine zx i (zs ℕ) fun _ hi => ?_
  refine zx h (zs ℕ) fun _ hh => ?_
  refine zx b (zs Bool) fun _ hb => ?_
  refine zd c (rep_arr hJ (rep_equiv hU hU)) fun r0 _ hc => ?_
  refine zd g (rep_arr (hU.reidx r0) (rep_prod (rep_hfin (hk.reidx r0)) (rep_arr (rep_hfin (hk.reidx r0)) (rep_prod (rep_prod (hJ.reidx r0) (rep_prod (zs Bool) (zs Bool))) (zs Bool))))) fun r1 _ hg => ?_
  refine zd w (repZW ((hU.reidx r0).reidx r1) ((hi.reidx r0).reidx r1)) fun r2 _ hw => ?_
  refine zd d (rep_prod (rep_prod (((hJ.reidx r0).reidx r1).reidx r2) (rep_prod (zs Bool) (zs Bool))) (rep_prod (rep_hfin (((hk.reidx r0).reidx r1).reidx r2)) (rep_prod (((hU.reidx r0).reidx r1).reidx r2) (repZW (((hU.reidx r0).reidx r1).reidx r2) (((hh.reidx r0).reidx r1).reidx r2))))) fun r3 _ hd => ?_
  have vU:=((((hU.reidx r0).reidx r1).reidx r2).reidx r3)
  have vJ:=((((hJ.reidx r0).reidx r1).reidx r2).reidx r3)
  have vk:=((((hk.reidx r0).reidx r1).reidx r2).reidx r3)
  have vi:=((((hi.reidx r0).reidx r1).reidx r2).reidx r3)
  have vh:=((((hh.reidx r0).reidx r1).reidx r2).reidx r3)
  have vb:=((((hb.reidx r0).reidx r1).reidx r2).reidx r3)
  have vc:=(((hc.reidx r1).reidx r2).reidx r3)
  have vg:=((hg.reidx r2).reidx r3)
  have vw:=(hw.reidx r3)
  have vd:=hd
  have wR:=repZW vU vi
  have tileR:=rep_prod vU (rep_prod wR wR)
  have ii:=pa vi (po _)
  have wR':=repZW vU ii
  have kR:=rep_prod vJ (rep_prod (zs Bool) (zs Bool))
  have tR:=rep_prod (rep_hfin vk) (rep_arr (rep_hfin vk) (rep_prod kR (zs Bool)))
  have dR:=rep_prod kR (rep_prod (rep_hfin vk) (rep_prod vU (repZW vU vh)))
  have sR:=repZS vU
  have l:=repZlink vU vJ vk vh vc vg vb
  have x:=repZcell vU vi (pz _) vw
  have y:=rep_ieval dR sR (rep_ieval sR (rep_arr dR sR) l x) vd
  have f:=rep_hfin vk
  have z:=rep_prod vU wR
  have s:=rep_ieval dR (rep_prod f z) (repZselect vU vJ vk vh vi) vd
  have a:=rep_hval vk (rep_ifst f z s)
  have b':=rep_isnd f z s
  have b₁:=rep_ifst vU wR b'
  have b₂:=rep_isnd vU wR b'
  have b:=rep_ipair vU (rep_prod wR wR) b₁ (rep_ipair wR wR b₂ vw)
  have e:=rep_hevalEq tileR wR' (repZtile vU vi) b
  exact zb (zf (ze y (repZcell vU ii a e)) (fun _=>rfl))
end Zig
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
lemma Clock.hmod (a:Clock G) {h:fixed ℕ} (m:Grow 2 (h:fixed ℝ) (a.L:fixed ℝ)) :
    Grow (a.q:fixed ℝ) (h:fixed ℝ) 1 :=
  (m.expand (Grow.twoBound _)).trans (Grow.of_not_flip a.L_trigger.2)
lemma Clock.hbound (a:Clock G) {h k:fixed ℕ} (m:Grow 2 (h:fixed ℝ) (a.L:fixed ℝ))
    (b:Grow 2 (k:fixed ℝ) 1):Grow 2 ((h*(k+1):fixed ℕ):fixed ℝ) (a.t:fixed ℝ):=by
  rw [hnatCast_mul,hnatCast_add,hnatCast_one,a.t_trigger]
  have p:=(a.g_trigger.1.lt_of_mod (Grow.refl _) (trop_hnatCast _)).le
  exact (((b.add (Grow.refl _)).rightOne (h:fixed ℝ)).trans m).trans
    (Grow.of_nonneg_le (trop_hnatCast _) (le_mul_of_one_le_right (trop_hnatCast _) p))
lemma tinyStep48:Grow (2:fixed ℝ) 1 (1/48):=by
  refine ⟨6,?_⟩;norm_num [max_def]
lemma residue48 (G:Scale):G.res (1/48)=1/48:=by
  have m:G.Mod 48:=(Grow.of_nonneg_le (by norm_num)
    (show (48:fixed ℝ)≤2^6 by norm_num)).trans ((Grow.twoBound _).powOne _)
  rw [Scale.res_div G.mod_one m (not_not.mpr
    (Grow.of_nonneg_le zero_le_one (by norm_num))),Scale.res_one,Scale.res_ofNat]
namespace Zig
variable {U J:NSA.Obj.{0}} {k h:(fixed ℕ)}
variable {c:Net U J} {g:(Arr U (Ticket k J))}
abbrev Book (U J:NSA.Obj.{0}) (k h:(fixed ℕ)):=Deck (h*(k+1)) (Dice U J k h)
abbrev Gates (a:Clock G) (c:Net U J) (g:(Arr U (Ticket k J)))
    (X:State U→V.Flag) (Y:Book U J k h→State U→V.Flag) :=
  DAG a (priority U k h) (link c g h (std false)) (link c g h (std true)) X Y
variable {a:Clock G} {X:State U→V.Flag} {Y:Book U J k h→State U→V.Flag}
private lemma indexStd {i h k:ℕ} (ih:i<h) :
    (h-(i+1))*(k+1)+k+1=(h-i)*(k+1) ∧
    (h-(i+1))*(k+1)+k<h*(k+1):=by
  have r:h-(i+1)+1=h-i:=by omega
  have s:(h-i)*(k+1)≤h*(k+1):=by gcongr;omega
  rw [←r,add_mul,one_mul] at s ⊢
  omega
private lemma index {i:(fixed ℕ)} (ih:i<h) :
    (h-(i+1))*(k+1)+k+1=(h-i)*(k+1) ∧
    (h-(i+1))*(k+1)+k<h*(k+1):=by
  (revert ih;refine (ask (ad (ad (ad start i) h) k) _).use ?_;rintro ⟨⟨⟨_,i⟩,h⟩,k⟩ ih)
  exact indexStd (k:=k) ih
lemma block [HFinite U] (q:Gates a c g X Y) {i} (ih:i<h) :
    Block (net c g i) c k
      (fun t x w=>Y x (slot i t w))
      (fun x w=>Y x (cell i 0 w)):=by
  have lY:Legal Y:=q.lic
  obtain ⟨e,b⟩:=index (k:=k) ih
  have lslot:Legal (fun t w=>slot (U:=U) i t w):=by
    dsimp only [slot,cell,Image.pick,ad,extend,start,im,HEquiv.eval]
    exact legal_fun fun _ _ ht=>plot_fun fun P r _ hw=>plot_read _ _ _
      (plot_push _ _ (plot_push _ _ (legal_auto _ P) (ht.reindex r))
        (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hw)))
  have lcell:Legal (cell (U:=U) i 0) :=
    legal_fun fun P _ hw=>plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hw)
  refine ⟨legal_fun fun _ _ ht=>plot_fun fun _ r _ hx=>plot_fun fun P s _ hw =>
    (lY.map (hx.reindex s)).app ((lslot.map ((ht.reindex r).reindex s)).app hw),
    legal_fun fun _ _ hx=>plot_fun fun _ r _ hw=>(lY.map (hx.reindex r)).app (lcell.map hw),
    fun _ _ _=>q.within .., ?_, ?_⟩
  · intro t tk
    refine ⟨(h-(i+1))*(k+1)+t,key,key_balanced,?_⟩
    have b':=lt_trans (add_lt_add_right tk _) b
    intro x d;constructor
    · funext w;apply q.fresh _ _ _ _ b'
      unfold slot;rw [priority_cell]
      (refine (ask (ad (ad (ad (ad start h) i) k) t) _).use ?_;rintro ⟨⟨⟨⟨_,h⟩,i⟩,k⟩,t⟩);omega
    funext w
    have s:=q.step x _ d (slot i (t+1) w) b'
    rw [kick_left,kick_right] at s
    apply s
    all_goals unfold slot;rw [priority_cell]
    rw [add_assoc]
  · refine ⟨(h-(i+1))*(k+1)+k,select i,select_balanced ih.le,?_⟩
    intro x d;funext w
    have s:=q.step x _ d (cell i 0 w) b (by rw [priority_cell,e,add_zero])
    rw [pick,pick,mid_self] at s
    apply s
    all_goals
      unfold slot;rw [priority_cell]
      apply add_le_add le_rfl
      generalize ifst _=z;(refine (ask (ad (ad start k) z) _).use ?_;rintro ⟨⟨_,k⟩,z⟩);exact z.isLt.le
variable [Testable U] [Nonempty U] [Testable J] [Nonempty J]
variable [G.Small (HFin k)] [Nonempty (HFin k)] [Testable (Trail k (Key J))] [Testable (HFin k)]
omit [Testable J] in
lemma price_tile (bal:Balanced g) (i:(fixed ℕ))
    [Testable (Window U i)] [Testable (Window U (i+1))]
    (F:Window U (i+1)→V.Flag) (l:Legal F) :
    price (net c g (i+1)) F =
      price (stroll k (move (net c g i) c)) (fun w=>F (tile U i w)):=by
  unfold price;rw [variance_equiv (tile U i) F]
  congr 2
  have l':Legal (fun w=>F (tile U i w)):=legal_fun fun P _ hw =>
    l.map (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hw))
  unfold edge;symm;rw [←bal.reindex _ (lavg (lEdgeD _ l'))]
  apply congrArg ravg;funext u;symm;rw [←ravg_equiv (tile U i) _
    ((lEdgeD (net c g (i+1)) l).app (legal_auto u))]
  simp only [net_step]
variable [Testable (Window U h)] [Testable (Book U J k h)]
def alarm (c:Net U J) (g:(Arr U (Ticket k J)))
    (Y:Book U J k h→State U→V.Flag)
    (i:(fixed ℕ)) [Testable (Window U i)] :=
  ravg fun x=>price (net c g i) (fun w=>Y x (cell i 0 w))
private lemma lcells (i:fixed ℕ) (l:Legal Y) :
    Legal (fun x w=>Y x (cell i 0 w)) :=
  legal_fun fun _ _ hx=>plot_fun fun P r _ hw =>
    ((l P).app (hx.reindex r)).app (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hw))
private lemma lalarm (i:fixed ℕ) [Testable (Window U i)] (l:Legal Y) :
    Legal (fun x=>price (net c g i) (fun w=>Y x (cell i 0 w))) :=
  legal_fun fun _ _ hx=>(lPrice _).map ((lcells i l).map hx)
lemma decline (bal:Balanced g) (q:Gates a c g X Y) (ex:Expands a.d V c)
    (large:32000000≤G.res k)
    {i} (ih:i<h) [Testable (Window U i)] [Testable (Window U (i+1))] :
    (AlmostLE a.d ((1/48)*alarm c g Y (i+1)) (alarm c g Y i)):=by
  have ly:Legal Y:=q.lic
  have eq x:=price_tile (c:=c) bal i (fun w=>Y x (cell (i+1) 0 w))
    ((lcells (i+1) ly).app (legal_auto x))
  unfold alarm;simp_rw [eq]
  have bd:=block_discount ex large (block q ih)
  exact bd
set_option synthInstance.maxSize 2048 in
lemma silent (bal:Balanced g) (q:Gates a c g X Y) (ex:Expands a.d V c)
    (large:32000000≤G.res k)
    (small:(Grow 2 ((h:(fixed ℝ))) a.L))
    (test:∀ i≤h,Testable (Window U i)) :
    (AlmostLE a.d (alarm c g Y h) 0):=by
  have ly:Legal Y:=q.lic
  have sub t:h-t≤h:=by (refine (ask (ad (ad start h) t) _).use ?_;rintro ⟨⟨_,h⟩,t⟩);omega
  let:∀ t,Testable (Window U (h-t)):=fun t=>test _ (sub t)
  let f t:=alarm c g Y (h-t)
  have lf:Legal f:=by
    unfold f alarm
    refine lavg (legal_fun fun _ _ ht=>plot_fun fun P r _ hx => ?_)
    have hi:=Lift.plot_map₂ (fun a b:ℕ=>a-b) (legal_auto h P) (ht.reindex r)
    dsimp only [Window,obj,cell,net,Image.pick,ad,extend,start,im]
    refine (((((((((legal_price P).app (legal_auto V P)).app
      (plot_readType _ _ (plot_push _ _ (legal_auto _ P) hi))).app (legal_auto U P)).app
      (plot_proof _)).app (plot_proof _)).app (plot_proof _)).app (plot_proof _)).app
      (plot_read _ _ _ (plot_push _ _ (legal_auto _ P) hi))).app (plot_fun fun Q s _ hw => ?_)
    exact (ly.map (hx.reindex s)).app (plot_read _ _ _ (plot_push _ _
      (plot_push _ _ (plot_push _ _ (legal_auto _ Q) (hi.reindex s)) (legal_auto _ Q)) hw))
  have fe (t j) (e:j=h-t) [Testable (Window U j)]:f t=alarm c g Y j:=by subst j;rfl
  have step t (th:t<h):(AlmostLE a.d (G.res (1/48)*f t) (f (t+1))):=by
    have u:(h-(t+1))+1=h-t:=by (revert th;refine (ask (ad (ad start t) h) _).use ?_;rintro ⟨⟨_,t⟩,h⟩ th);omega
    have:=test _ (u.trans_le (sub t))
    rw [fe _ _ u,residue48 G]
    exact decline bal q ex large (by (revert th;refine (ask (ad (ad start t) h) _).use ?_;rintro ⟨⟨_,t⟩,h⟩ th);omega)
  have d:=ascend_decay a f (1/48) (by norm_num) (by norm_num) (a.hmod small) step
  have:=test 0 (by (refine (ask (ad start h) _).use ?_;rintro ⟨_,h⟩);omega)
  rw [fe 0 h (by (refine (ask (ad start h) _).use ?_;rintro ⟨_,h⟩);simp),fe h 0 (by (refine (ask (ad start h) _).use ?_;rintro ⟨_,h⟩);simp)] at d
  have zero:alarm c g Y 0≤0:=by
    unfold alarm
    have lx:=lalarm (c:=c) (g:=g) 0 ly
    rw [← ravg_const (I:=Book U J k h) (0:G.R)]
    refine ravg_mono lx (legalK _) ?_
    intro x
    let F w:=Y x (cell 0 0 w)
    have v:variance F=0:=by
      have h0 (i j:Window U 0):(F i).d (F j)^2=0:=by
        have:i=j:=by (refine (ask (ad (ad (ad start U) i) j) _).use ?_;rintro ⟨⟨⟨_,U⟩,i⟩,j⟩);exact Unit.ext _ _
        simp [this]
      simp only [variance,h0,ravg_const]
    have ee:=edge_nonneg (net c g 0) F ((lcells 0 ly).app (legal_auto x))
    change variance F - 100*edge _ F≤0
    linarith only [ee,v]
  have gap:=decay_mod a (a:=1/48) (by norm_num) tinyStep48 (by norm_num)
    (by refine ⟨1,?_⟩;norm_num [max_def]) small
  have m:=d.trans (AlmostLE.of_le zero)
  have e:=m.mul_left_nonneg (inv_nonneg.mpr gap.1.le) gap.2.2.invBound
  rwa [←mul_assoc,inv_mul_cancel₀ gap.1.ne',one_mul,mul_zero] at e
lemma expands [a.Fast] (bal:Balanced g) (ex:Expands a.d V c)
    (vol:(Grow a.d V.dim 1))
    (large:32000000≤G.res k)
    (kb:(Grow 2 ((k:(fixed ℝ))) 1))
    (small:(Grow 2 ((h:(fixed ℝ))) a.L))
    (test:∀ i≤h,Testable (Window U i)) :
    Expands a.d V (net c g h):=by
  intro F lF vF
  let z:Window U h:=Classical.ofNonempty
  obtain ⟨Y,q⟩:=DAG.run a (n:=h*(k+1)) (a.hbound small kb)
    (priority U k h) (link c g h (std false)) (link c g h (std true))
    (fun i=>F (project z i)) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (lF w1) (Plot.app (legal_ieval_const _ w1) w4)))))) (fun _=>vF _) vol
  have ly:Legal Y:=q.lic
  have eq:(AlmostEq a.d (alarm c g Y h) (price (net c g h) F)):=by
    unfold alarm
    have lx:=lalarm (c:=c) (g:=g) h ly
    rw [← ravg_const (I:=Book U J k h) (price (net c g h) F)]
    refine avgNear lx (legalK _) ?_;intro x
    have lc:=(lcells h ly).app (legal_auto x)
    refine price_near _ _ _ (fun w => ?_) (fun _=>q.within ..) vol
    have u:=q.zero x (cell h 0 w) (by rw [priority_cell];(refine (ask (ad (ad start h) k) _).use ?_;rintro ⟨⟨_,h⟩,k⟩);simp)
    rwa [project_cell] at u
  unfold price at eq
  have z:=eq.symm.le.trans (silent bal q ex large small test)
  unfold price at z
  exact z.balance (le_of_eq (by ring))
end Zig
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
structure Site (c:Clock G) (V:C.Obj) where
  I:NSA.Obj.{0}
  J:NSA.Obj.{0}
  slim:Slim c I
  tiny:Tiny c J
  p:Net I J
  expands :
    letI:=slim.testable
    letI:=tiny.testable
    letI:=slim.ne
    letI:=tiny.ne
    Expands c.d V p
variable {c:Clock G}
namespace Site
variable (s:Site c V)
instance:Testable s.I:=s.slim.testable
instance:Testable s.J:=s.tiny.testable
instance:Nonempty s.I:=s.slim.ne
instance:Nonempty s.J:=s.tiny.ne
end Site
def Supply (c:Clock G) (V:C.Obj):Prop :=
  ∀ {A:NSA.Obj.{0}},Slim c A → ∃ s:Site c V, ∃ g:(Arr s.I A),Balanced g
namespace Zig
variable {U J A:NSA.Obj.{0}} {b t:(fixed ℕ)}
def size (b h:(fixed ℕ)):=b*((2:(fixed ℕ))^h - 1)
lemma bits (x:Bits U b) (h:(fixed ℕ)):Bits (Window U h) (size b h):=by
  unfold Bits;rw [card,x]
  refine (ask (ad (ad start b) h) _).use ?_
  rintro ⟨⟨_,b⟩,h⟩
  exact (pow_mul (2:ℕ) b (2^h-1)).symm
lemma size_mono {i h:(fixed ℕ)} (l:i≤h):size b i ≤ size b h:=by
  (revert l;refine (ask (ad (ad (ad start i) h) b) _).use ?_;rintro ⟨⟨⟨_,i⟩,h⟩,b⟩ l);gcongr
lemma choose (x:Bits U b) (p:1≤b) (ub:b≤c.q) (sa:Slim c A) :
    ∃ h:(fixed ℕ),(Grow 2 ((h:(fixed ℝ))) c.L) ∧
      (∀ i≤h,Slim c (Window U i)) ∧
      ∃ g:(Arr (Window U h) A),Balanced g:=by
  obtain ⟨n,e,r⟩:=sa
  have q1:=(c.q_trigger.2.lt_of_mod (Grow.refl 1) (trop_hnatCast _)).le
  have q4:=one_le_pow₀ q1 (n:=4)
  have r5:n+1≤c.q^5:=by
    have u:=c.q_trigger.2.mul_cancel_right (ne_of_gt (zero_lt_one.trans_le q4))
    rw [one_mul,mul_comm, ←pow_succ] at u
    apply (hnatCast_le (α:=ℝ)).mp
    rw [hnatCast_add,hnatCast_one,hnatCast_pow]
    exact (u.lt_of_mod (r.add (Grow.of_nonneg_le zero_le_one q4))
      (pow_nonneg (trop_hnatCast _) _)).le
  obtain ⟨h,hb,f,g⟩:∃ h:(fixed ℕ),h≤c.L*5∧n ≤ size b h∧size b h≤2*n+b:=by
    unfold Clock.q at r5
    generalize c.L=L at *
    revert r5 p
    refine (ask (ad (ad (ad start n) L) b) _).use ?_
    rintro ⟨⟨⟨_,n⟩,L⟩,b⟩ p r5
    change 1≤b at p
    change n+1≤((2:ℕ)^L)^5 at r5
    change ∃ j:ℕ,j≤L*5∧n≤b*(2^j-1)∧b*(2^j-1)≤2*n+b
    have endp:n≤b*(2^(L*5)-1):=by
      apply le_trans _ (Nat.le_mul_of_pos_left _ p)
      rw [pow_mul]
      exact Nat.le_sub_of_add_le r5
    have ex:∃ i,n≤b*(2^i - 1):=⟨_,endp⟩
    refine ⟨Nat.find ex,Nat.find_min' ex endp,Nat.find_spec ex,?_⟩
    cases e:Nat.find ex with
    | zero=>simp
    | succ i =>
      have:b*(2^i - 1)<n:=not_le.mp (Nat.find_min ex (m:=i) (by omega))
      rw [show 2^(i+1)-1=2*(2^i-1)+1 by rw [pow_succ];have:0<2^i:=pow_pos (by decide) _;omega]
      rw [mul_add,mul_one,mul_left_comm]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this.le) _
  have bound:Grow 2 (h:fixed ℝ) (c.L:fixed ℝ):=by
    have v:=(hnatCast_le (α:=ℝ)).mpr hb
    rw [hnatCast_mul,hnatCast_ofNat] at v
    exact (Grow.of_nonneg_le (trop_hnatCast _) v).trans
      ((show Grow (2:fixed ℝ) 5 1 by simpa using nat_bdd 5).rightOne _)
  refine ⟨h,bound, ?_,(bits x h).onto e f⟩
  intro i l
  refine ⟨_,bits x _,?_⟩
  have t:=(hnatCast_le (α:=ℝ)).mpr ((size_mono (b:=b) l).trans g)
  rw [hnatCast_add,hnatCast_mul,hnatCast_ofNat] at t
  have v:=Grow.of_nonneg_le (g:=2) (trop_hnatCast _) ((hnatCast_le (α:=ℝ)).mpr ub)
  have v':Grow 2 (b:fixed ℝ) ((c.q:fixed ℝ)^4):=v.trans (by simpa using qPow c (by decide:1≤4))
  exact (Grow.of_nonneg_le (trop_hnatCast _) t).trans
    (((Grow.twoBound _).leftOne _ |>.trans r).add v')
end Zig
open Zig
lemma Port.supply [c.Fast] (port:Port c V) (vol:(Grow c.d V.dim 1)) :
    Supply c V:=by
  obtain ⟨U,J,tU,tJ,nU,nJ,b,t,bl,bu,r,bU,bJ,z,ex⟩:=port
  change Bits U b at bU
  change Bits J t at bJ
  have x:Tiny c U :=
    ⟨_,bU,Grow.of_nonneg_le (trop_hnatCast _) ((hnatCast_le (α:=ℝ)).mpr bu)⟩
  have tb:t≤b:=le_trans (show t≤2^40*t by
    refine (ask (ad start t) _).use ?_;rintro ⟨_,t⟩
    exact Nat.le_mul_of_pos_left _ (by norm_num)) r
  have y:Tiny c J :=
    ⟨_,bJ,Grow.of_nonneg_le (trop_hnatCast _) ((hnatCast_le (α:=ℝ)).mpr (tb.trans bu))⟩
  intro A sa
  have bp:1≤b:=le_trans (by refine (ask start _).use ?_;intro;norm_num) bl
  obtain ⟨h,small,all,g0,onto⟩:=Zig.choose bU bp bu sa
  have wh:=all h le_rfl
  have:=wh.testable
  obtain ⟨k,ek⟩:∃ k:(fixed ℕ),k=(2:(fixed ℕ))^(25:(fixed ℕ)):=⟨_,rfl⟩
  have kb:k=33554432:=by
    rw [ek];refine (ask start _).use ?_;intro;norm_num
  have bk:Bits (HFin k) 25:=ek.symm ▸ Bits.fin _
  have tk:Tiny c (HFin k):=⟨_,bk,by
    rw [hnatCast_ofNat]
    exact (show Grow (2:fixed ℝ) 25 1 by simpa using nat_bdd 25).trans c.q_trigger.2.grow⟩
  have k0:Grow 2 (k:fixed ℝ) 1:=by
    rw [kb,hnatCast_ofNat]
    exact (Grow.of_nonneg_le (by norm_num) (show (33554432:fixed ℝ)≤2^25 by norm_num)).trans
      ((Grow.twoBound _).powOne 25)
  have large:32000000≤G.res k:=by rw [kb,hnatCast_ofNat,Scale.res_ofNat];norm_num
  have:=bk.ne
  have:G.Small (HFin k):=Scale.small_hFin (k0.expand (Grow.twoBound _))
  have:Testable (HFin k):=tk.slim.testable
  have key:Tiny c (Key J):=y.prod ((tiny_bit c).prod (tiny_bit c))
  have hop:Tiny c (Hop (Key J)):=key.prod (tiny_bit c)
  have:Testable (Trail k (Key J)):=deck_test hop.slim (k0.trans (by simpa using qPow c (by decide:0≤6)))
  have dice:Slim c (Dice U J k h) :=
    key.slim.prod (tk.slim.prod (x.slim.prod wh))
  have:Testable (Book U J k h):=deck_test dice (by
    rw [hnatCast_mul,hnatCast_add,hnatCast_one]
    have l:Grow 2 (c.L:fixed ℝ) (c.q:fixed ℝ) :=
      Grow.of_nonneg_le (trop_hnatCast _)
        (c.L_trigger.2.lt_of_mod (Grow.selfBound _) (trop_hnatCast _)).le
    exact (((k0.add (Grow.refl _)).rightOne _).trans small).trans
      (l.trans (by simpa using qPow c (by decide:1≤6))))
  have ticket:Bits (Ticket k J) (25+(t+(1+1)+1)*k) :=
    bk.prod (((bJ.prod (Bits.bit.prod Bits.bit)).prod Bits.bit).deck k)
  have w:25+(t+(1+1)+1)*k≤b:=by
    rw [kb]
    (revert bl r;refine (ask (ad (ad start b) t) _).use ?_;rintro ⟨⟨_,b⟩,t⟩ bl r)
    norm_num at *
    omega
  obtain ⟨g,bal⟩:=bU.onto ticket w
  have expand:=expands bal ex vol large k0 small (fun i l=>(all i l).testable)
  let s:Site c V:=⟨Window U h,U,wh,x,net z g h,expand⟩
  exact ⟨s,g0,onto⟩
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
lemma avgLeConst {I:NSA.Obj.{0}} [Testable I] [Nonempty I] {x:G.R} {f:I→G.R}
    (l:Legal f) (h:∀ i,f i≤x):ravg f≤x:=by
  simpa only [ravg_const] using ravg_mono l (legalK x) h
lemma avgAleConst {I:NSA.Obj.{0}} [Testable I] [Nonempty I] {x d:G.R} {f:I→G.R}
    (l:Legal f) (h:∀ i,AlmostLE d (f i) x):AlmostLE d (ravg f) x:=by
  simpa only [ravg_const] using avgAle l (legalK x) h
lemma avgMid {I:NSA.Obj.{0}} [Testable I] [Nonempty I] {f g h:I→G.R}
    (lf:Legal f) (lg:Legal g) (lh:Legal h)
    (e:∀ i,f i≤(g i+h i)/2):ravg f≤(ravg g+ravg h)/2:=by
  have k:=avgPairBound (a:=1/2) (b:=1/2) lf lg lh (fun i=>by linarith only [e i])
  linarith only [k]
lemma Clock.tq (c:Clock G):Grow (c.q:fixed ℝ) (c.t:fixed ℝ) 1:=by
  rw [c.t_trigger]
  have z:=Grow.of_not_flip c.L_trigger.2
  exact z.mulOne ((Grow.of_nonneg_le (trop_hnatCast _) c.g_trigger.2).trans z)
open Deck
variable {I J:NSA.Obj.{0}} {n:(fixed ℕ)}
abbrev Driver (n:(fixed ℕ)) (I J:NSA.Obj.{0}) :=
  (Arr (fixed ℕ) ((Arr (Deck n J) (Net I J))))
abbrev Mix (c:Clock G) (j₀:J) (p:Driver n I J)
    (F:I→V.Flag) (Y:(fixed ℕ)→Deck n J→I→V.Flag) :=
  Cast c j₀ (fun _ _ _ i=>i) (fun t x j i=>p t x j i) F Y
namespace Mix
private def fixPolicy (n:fixed ℕ) (I J:NSA.Obj.{0}):Policy n I J :=
  (by refine (im (ad (ad (ad start n) J) I) _).pick ?_
      exact fun _ _ _ _ i=>i)
private def movePolicy (p:Driver n I J):Policy n I J :=
  (by refine (im (ad (ad (ad (ad start n) J) I) p) _).pick ?_
      exact fun a t x j i=>a.2 t x j i)
private lemma repFix {S:NSA.ShelfModel.Stage} {an:Sample→ℕ} {aI aJ:Sample→Type}
    (vn:Rep S n an) (vJ:Rep S J aJ) (vI:Rep S I aI) :
    Rep S (fixPolicy n I J)
      (fun r (_:ℕ) (_:Fin (an r)→aJ r) (_:aJ r) (i:aI r)=>i):=by
  dsimp only [fixPolicy,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm zk vn) vJ) vI)
private lemma repMove {S:NSA.ShelfModel.Stage} {an:Sample→ℕ} {aI aJ:Sample→Type}
    {p:Driver n I J} {ap:∀ r,ℕ→(Fin (an r)→aJ r)→aJ r→Equiv.Perm (aI r)}
    (vn:Rep S n an) (vJ:Rep S J aJ) (vI:Rep S I aI) (vp:Rep S p ap) :
    Rep S (movePolicy p) (fun r t x j i=>ap r t x j i):=by
  dsimp only [movePolicy,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm zk vn) vJ) vI) vp)
private lemma policies (p:Driver n I J) (t:fixed ℕ) (x:Deck n J) (j:J) (i:I) :
    fixPolicy n I J t x j i=i∧movePolicy p t x j i=p t x j i:=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ t) _ n) _ J) _ I)) fun _ => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx n (zs ℕ) fun _ hn => ?_
  refine zx t (zs ℕ) fun _ ht => ?_
  refine zd p (rep_arr (zs ℕ) (rep_arr (rep_arr (rep_hfin hn) hJ) (rep_arr hJ (rep_equiv hI hI)))) fun r0 _ hp => ?_
  refine zd x (rep_arr (rep_hfin (hn.reidx r0)) (hJ.reidx r0)) fun r1 _ hx => ?_
  refine zd j ((hJ.reidx r0).reidx r1) fun r2 _ hj => ?_
  refine zd i (((hI.reidx r0).reidx r1).reidx r2) fun r3 _ hi => ?_
  have vI:=((((hI.reidx r0).reidx r1).reidx r2).reidx r3)
  have vJ:=((((hJ.reidx r0).reidx r1).reidx r2).reidx r3)
  have vn:=((((hn.reidx r0).reidx r1).reidx r2).reidx r3)
  have vt:=((((ht.reidx r0).reidx r1).reidx r2).reidx r3)
  have vp:=(((hp.reidx r1).reidx r2).reidx r3)
  have vx:=((hx.reidx r2).reidx r3)
  have vj:=(hj.reidx r3)
  have vi:=hi
  have tR:=zs (j:=r3.stage) ℕ
  have xR:=rep_arr (rep_hfin vn) vJ
  have c:=rep_arr vI vI
  have b:=rep_arr vJ c
  have f:=rep_ieval tR (rep_arr xR b) (repFix vn vJ vI) vt
  have g:=rep_ieval tR (rep_arr xR b) (repMove vn vJ vI vp) vt
  have a₀:=rep_ieval vI vI (rep_ieval vJ c (rep_ieval xR b f vx) vj) vi
  have a₁:=rep_ieval vI vI (rep_ieval vJ c (rep_ieval xR b g vx) vj) vi
  have l:=rep_equiv vI vI
  have d:=rep_arr vJ l
  have y:=rep_ieval tR (rep_arr xR d) vp vt
  have a₂:=rep_hevalEq vI vI (rep_ieval vJ l (rep_ieval xR d y vx) vj) vi
  exact zb ⟨zf (ze a₀ vi) (fun _=>rfl),zf (ze a₁ a₂) (fun _=>rfl)⟩
lemma run (c:Clock G) [c.Fast] (w:(Grow 2 ((n:(fixed ℝ))) c.t))
    (j₀:J) (p:Driver n I J) (F:I→V.Flag)
    (lF:Legal F) (bF:∀ i,(F i).Within 0 1) (vol:(Grow c.d V.dim 1)) :
    ∃ Y,Mix c j₀ p F Y:=by
  obtain ⟨a,b,e⟩:∃ a b:Policy n I J,
      ∀ t x j i,a t x j i=i∧b t x j i=p t x j i:=by
    exact ⟨fixPolicy n I J,movePolicy p,policies p⟩
  have ea:(fun t x j i=>a t x j i)=(fun _ _ _ i=>i):=by
    funext t x j i;exact (e t x j i).1
  have eb:(fun t x j i=>b t x j i)=(fun t x j i=>p t x j i):=by
    funext t x j i;exact (e t x j i).2
  have r:=Cast.run c w j₀ a b F lF bF vol
  rw [ea,eb] at r
  exact r
variable {c:Clock G} {j₀:J} {p:Driver n I J}
variable {F:I→V.Flag} {Y:(fixed ℕ)→Deck n J→I→V.Flag}
variable [Testable I] [Nonempty I] [Testable J] [Nonempty J] [Testable (Deck n J)]
variable (m:Mix c j₀ p F Y)
include m
omit [Testable I] [Nonempty I] in
lemma law (t:(fixed ℕ)) (tn:t<n) (q:(I→V.Flag)→(I→V.Flag)→G.R)
    (lq:Legal q) :
    ravg (fun x=>q (Y 0 x) (Y (t+1) x)) =
      ravg fun x=>ravg fun j =>
        q (Y 0 x) (gossip (p t (cap j₀ x t) j) (Y t x)):=by
  have ly:Legal Y:=m.lic
  have l:Legal (fun x=>q (Y 0 x) (Y (t+1) x)) :=
    legal_fun fun P _ hx=>((lq P).app (((ly P).app (legal_auto _ P)).app hx)).app
      (((ly P).app (legal_auto _ P)).app hx)
  rw [refresh t _ l];apply congrArg ravg;funext x;apply congrArg ravg;funext j
  rw [m.base _ x,show Y (t+1) (write x t j)=_ from funext (m.step t tn x j)]
  rfl
omit m in
def Mild (c:Clock G) (V:C.Obj) (p:Net I J):Prop :=
  ∀ (F:I→V.Flag),Legal F→(∀ i,(F i).Within 0 1) →
    (AlmostLE c.d (variance F) (1000000*edge p F))
omit m in
def rate:(fixed ℝ):=1 - 1/2000000
omit m in
lemma mild_decay {g:Net I J} (m:Mild c V g) (F:I→V.Flag)
    (l:Legal F) (b:∀ i,(F i).Within 0 1) :
    (AlmostLE c.d (ravg (fun j=>variance (gossip (g j) F))) (G.res rate*variance F)):=by
  have h:ravg (fun j=>variance (gossip (g j) F))≤variance F - edge g F/2:=by
    have lv:Legal (fun j=>variance (gossip (g j) F)) :=
      legal_fun fun P _ hj=>lVariance.map
        (((((legal_gossip P).app (legal_auto V P)).app (legal_auto I P)).app
          ((legal_ieval_const g P).app hj)).app (l P))
    simpa only [edge,ravg_const] using avgSubHalf lv (legalK (variance F)) (lavg (lEdgeD g l))
      (fun j=>variance_gossip (g j) F l)
  have b':G.Mod 2000000:=(Grow.of_nonneg_le (by norm_num)
    (show (2000000:fixed ℝ)≤2^21 by norm_num)).trans ((Grow.twoBound _).powOne 21)
  have r:G.Mod (1/2000000):=Grow.of_nonneg_le (by norm_num) (by norm_num)
  rw [rate,Scale.res_sub G.mod_one r,Scale.res_div G.mod_one b'
    (not_not.mpr (Grow.of_nonneg_le zero_le_one (by norm_num))),Scale.res_one,Scale.res_ofNat]
  rw [sub_mul,one_mul,one_div,mul_comm _ (variance F),←div_eq_mul_inv]
  exact scaledAle (m F l b) (show (0:G.R)≤1/2000000 by norm_num)
    (Grow.of_nonneg_le (by norm_num) (by norm_num)) (by linarith only [h])
lemma shrink (h:∀ t,t<n → ∀ x,Mild c V (p t (cap j₀ x t)))
    (w:(Grow 2 ((n:(fixed ℝ))) c.t))
    (lF:Legal F) (vol:(Grow c.d V.dim 1)) :
    (AlmostLE c.d (ravg (fun x=>variance (Y n x))) (G.res (rate^n)*variance F)):=by
  have ly:Legal Y:=m.lic
  have lv:Legal (fun t x=>variance (Y t x)) :=
    legal_fun fun _ _ ht=>plot_fun fun P r _ hx =>
      lVariance.map (((ly P).app (ht.reindex r)).app hx)
  have step t (tn:t<n) :
      (AlmostLE c.d (ravg (fun x=>variance (Y (t+1) x))) (G.res rate*ravg (fun x=>variance (Y t x)))):=by
    have lv':Legal (fun _:I→V.Flag=>fun f:I→V.Flag=>variance f) :=
      legal_fun fun P _ _=>lVariance (I:=I) (V:=V) P
    rw [law m t tn (fun _ f=>variance f) lv']
    have lg:Legal (fun x j=>variance (gossip (p t (cap j₀ x t) j) (Y t x))):=by
      have lg:Legal (gossip (I:=I) (V:=V)):=(legal_gossip.app (legal_auto V)).app (legal_auto I)
      have lc:Legal (fun x:Deck n J=>cap j₀ x t) :=
        legal_fun fun P _ hx=>plot_read _ _ _ (plot_push _ _
          (plot_push _ _ (legal_auto _ P) hx) (legal_auto j₀ P))
      have lj:Legal (fun x j=>p t (cap j₀ x t) j) :=
        legal_fun fun P _ hx=>((legal_ieval.app (legal_auto J)).app (legal_auto (HPerm I))).map
          ((legal_ieval_const (p t)).map (lc.map hx))
      exact legal_fun fun _ _ hx=>plot_fun fun P r _ hj=>lVariance.map
        ((lg.map (((lj P).app (hx.reindex r)).app hj)).app
          (((ly P).app (legal_auto t P)).app (hx.reindex r)))
    have lu:=lv.app (legal_auto t)
    rw [←ravg_mul _ lu]
    refine avgAle (lavg lg) (avgMul lu _) ?_;intro x
    exact mild_decay (h t tn x) _ (by exact (fun w0=>(Plot.app (Plot.app (ly w0) (legal_auto t w0)) (legal_auto x w0)))) (m.within t x)
  have k:=decay c (fun t=>ravg (fun x=>variance (Y t x))) rate
    (by unfold rate;norm_num) (by unfold rate;norm_num) ((w.expand (Grow.twoBound _)).trans c.tq) step (lavg lv)
  have e:(AlmostEq c.d (ravg (fun x=>variance (Y 0 x))) (variance F)):=by
    rw [←ravg_const (I:=Deck n J) (variance F)]
    refine avgNear (lv.app (legal_auto 0)) (legalK _) ?_;intro x
    have lx:=(ly.app (legal_auto 0)).app (legal_auto x)
    have ld:=ldSq2 lx lx
    have lf:=ldSq2 lF lF
    refine avgNear (lavg ld) (lavg lf) ?_;intro i
    refine avgNear (ld.app (legal_auto i)) (lf.app (legal_auto i)) ?_;intro j
    exact d_sq_near (m.zero _ _) (m.zero _ _)
      ((Grow.of_nonneg_le (sq_nonneg _) (d_sq_unit (m.within 0 x i) (m.within 0 x j))).trans vol)
  have b:0≤rate^n∧rate^n≤1:=by
    unfold rate;(refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩);norm_num
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have r:=samResRange (G:=G) b.1 b.2
  have d:=e.le.mul_left_nonneg r.1 (Grow.of_nonneg_le r.1 r.2)
  exact k.trans d
omit [Testable J] [Nonempty J] [Testable (Deck n J)] in
lemma cost (w:(Grow 2 ((n:(fixed ℝ))) c.t))
    (f:I→V.Flag→G.R) (lf:Legal f)
    (cv:∀ i X Z,f i (X.mid Z)≤(f i X+f i Z)/2)
    (x:Deck n J)
    (inv:∀ t,t<n → ∀ i,f (p t (cap j₀ x t) (get j₀ x t) i)=f i) :
    ravg (fun i=>f i (Y n x i))≤ravg (fun i=>f i (Y 0 x i)):=by
  have ly:Legal Y:=m.lic
  have l:Legal (fun t i=>f i (Y t x i)) :=
    legal_fun fun _ _ ht=>plot_fun fun P r _ hi =>
      (lf.map hi).app (((ly.map (ht.reindex r)).app (legal_auto x P)).app hi)
  refine Legal.descend (f:=fun t=>ravg (fun i=>f i (Y t x i))) (lavg l)
    ((w.expand (Grow.twoBound _)).trans c.modT) ?_
  intro t tn
  let g:=p t (cap j₀ x t) (get j₀ x t)
  have k:=m.step t tn x (get j₀ x t)
  rw [write_get] at k
  apply le_trans (b:=(ravg (fun i=>f i (Y t x i))+ravg (fun i=>f (g i) (Y t x (g i))))/2)
  · have lv (b:fixed ℕ):Legal (fun i=>f i (Y b x i)):=legal_fun fun P _ hi =>
      ((lf P).app hi).app ((((ly P).app (legal_auto _ P)).app (legal_auto _ P)).app hi)
    have l':Legal (fun i=>f (g i) (Y t x (g i))) :=
      legal_fun fun _ _ hi=>(lv t).map ((legalPerm g).map hi)
    refine avgMid (lv _) (lv t) l' ?_;intro i
    unfold g;rw [k,inv t tn i];exact cv ..
  have lt:Legal (fun i=>f i (Y t x i)):=legal_fun fun P _ hi =>
    ((lf P).app hi).app ((((ly P).app (legal_auto _ P)).app (legal_auto _ P)).app hi)
  rw [ravg_equiv g _ lt,add_self_div_two]
end Mix
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
lemma tinySqRoot {d x:G.R} (h:Much d (x^2) 1):Much d x 1 :=
  fun r=>h (by simpa using r.pow 2)
lemma tinyBound {d x y r:G.R} (h:Much d r 1) (e:x-y≤r) :
    AlmostLE d x y :=
  AlmostLE.relax h.absLeft (abs_nonneg _) (e.trans (le_abs_self _))
lemma avgNeg {I:NSA.Obj.{0}} [Testable I] [Nonempty I] {f:I→G.R} (l:Legal f) :
    ravg (fun i => - f i) = - ravg f:=by
  simpa using ravg_mul (-1) l
lemma avgDiff {I:NSA.Obj.{0}} [Testable I] [Nonempty I]
    {f g h:I→G.R} {m:G.R} (lf:Legal f) (lg:Legal g) (lh:Legal h)
    (e:∀ i,f i - g i ≤ m*h i):ravg f - ravg g ≤ m*ravg h:=by
  rw [←ravg_sub lf lg,←ravg_mul m lh]
  exact ravg_mono (legal_bin Scale.legal_sub lf lg) (avgMul lh m) e
variable {I J D:NSA.Obj.{0}}
variable [Testable I] [Nonempty I]
lemma sq_ravg (f:I→G.R) (l:Legal f:=by assumption) :
    ravg f^2≤ravg (fun i=>f i^2):=by
  let a:=ravg f
  have h (z:G.R):2*z*ravg f - z^2≤ravg (fun i=>f i^2):=by
    have u:=avgMul l (2*z)
    have ls:Legal (fun i=>f i^2):=legal_fun fun _ _ hi=>(Scale.legal_pow 2).map (l.map hi)
    have e:=ravg_mono (legal_bin Scale.legal_sub u (legalK (z^2))) ls
      (fun i=>by linarith only [sq_nonneg (f i-z)])
    rwa [ravg_sub u (legalK _),ravg_const,ravg_mul _ l] at e
  linarith only [h (ravg f)]
lemma variance_bound (F:I→V.Flag) (l:Legal F) (v:∀ i,(F i).Within 0 1) :
    variance F≤V.dim:=by
  exact avgLeConst (lavg (ldSq2 l l)) fun i =>
    avgLeConst ((ldSq2 l l).app (legal_auto i)) fun j=>d_sq_unit (v i) (v j)
variable [Testable D] [Nonempty D]
lemma diagonalS {A:NSA.Obj.{0}} {F:A→I→V.Flag} (lF:Legal F)
    {S:I→V.Flag→G.R} (lS:Legal S):Legal (fun x j i=>S i (F x j)) :=
  legal_fun fun _ _ hx=>plot_fun fun _ r _ hj=>plot_fun fun P t _ hi =>
    ((lS P).app hi).app (((lF P).app ((hx.reindex r).reindex t)).app (hj.reindex t))
lemma lScoreAt {A:NSA.Obj.{0}} {F:A→I→V.Flag} (lF:Legal F)
    {S:I→V.Flag→G.R} (lS:Legal S):Legal (fun x i=>S i (F x i)) :=
  legal_fun fun _ _ hx=>plot_fun fun P t _ hi =>
    ((lS P).app hi).app (((lF P).app (hx.reindex t)).app hi)
lemma diagonal {d:G.R} (F:D→I→V.Flag) (lF:Legal F)
    (tiny:(AlmostLE d (ravg (fun x=>variance (F x))) 0))
    (S:I→V.Flag→G.R) (lS:Legal S)
    {L:G.R} (mod:(Grow d L 1)) (lip:∀ i X Y,S i X - S i Y≤L*X.d Y) :
    (AlmostLE d (ravg (fun x=>ravg fun i=>S i (F x i))) (ravg (fun x=>ravg fun j=>ravg fun i=>S i (F x j)))):=by
  let r:=ravg (fun x=>ravg fun j=>ravg fun i=>(F x j).d (F x i))
  have lr:Legal (fun x j i=>(F x j).d (F x i)) :=
    legal_fun fun _ _ hx=>plot_fun fun _ s _ hj=>plot_fun fun P t _ hi =>
      (((Flag.legal_d P).app (legal_auto _ P)).app
        (((lF P).app ((hx.reindex s).reindex t)).app (hj.reindex t))).app
          (((lF P).app ((hx.reindex s).reindex t)).app hi)
  have lv:Legal (fun x=>variance (F x)):=legal_fun fun _ _ hx=>lVariance.map (lF.map hx)
  have ls:=lAvgTail lr
  have lu:=lavg ls
  have b:r^2≤ravg (fun x=>variance (F x)):=by
    apply (sq_ravg _ lu).trans
    refine ravg_mono (legal_fun fun _ _ hx=>(Scale.legal_pow 2).map (lu.map hx)) lv ?_
    intro x
    have k:=ls.app (legal_auto x)
    apply (sq_ravg _ k).trans
    have j:=lF.app (legal_auto x)
    exact ravg_mono (legal_fun fun _ _ hi=>(Scale.legal_pow 2).map (k.map hi))
      (lavg (ldSq2 j j)) (fun i=>sq_ravg _ ((lr.app (legal_auto x)).app (legal_auto i)))
  suffices ravg (fun x=>ravg fun i=>S i (F x i)) -
      ravg (fun x=>ravg fun j=>ravg fun i=>S i (F x j))≤L*r by
    have tr:Much d (r^2) 1:=(Grow.of_nonneg_le (sq_nonneg _)
      (b.trans (show ravg (fun x=>variance (F x)) ≤
        max (ravg (fun x=>variance (F x)) - 0) 0 by rw [sub_zero];exact le_max_left ..))).trans_much tiny
    apply tinyBound _ this
    rw [mul_comm];exact (tinySqRoot tr).mul_bounded mod
  have l1:=lScoreAt lF lS
  have l2:=diagonalS lF lS
  refine avgDiff (lavg l1) (lavg (lAvgTail l2)) lu ?_;intro x
  rw [←ravg_const (I:=I) (ravg (fun i=>S i (F x i)))]
  refine avgDiff (legalK _) ((lAvgTail l2).app (legal_auto x)) (ls.app (legal_auto x)) ?_
  intro j
  refine avgDiff (l1.app (legal_auto x)) ((l2.app (legal_auto x)).app (legal_auto j))
    ((lr.app (legal_auto x)).app (legal_auto j)) ?_;intro i
  rw [Flag.d_comm];exact lip ..
variable [Testable J] [Nonempty J]
variable {c:Clock G}
open Deck
lemma decouple [c.Fast] (p:Net I J) (ex:Expands c.d V p)
    (vol:(Grow c.d V.dim 1))
    [Testable (Trail c.t J)] [Testable (Deck c.t J)]
    (F:I→V.Flag) (lF:Legal F) (vF:∀ i,(F i).Within 0 1)
    (S:I→V.Flag→G.R) (lS:Legal S)
    (cv:∀ i X Y,(S i X+S i Y)/2≤S i (X.mid Y))
    {L:G.R} (mod:(Grow c.d L 1)) (lip:∀ i X Y,S i X - S i Y≤L*X.d Y)
    (b:G.R)
    (bound:∀ X:V.Flag,X.Within 0 1 →
      (∀ g,(∀ i,Holds g (F i))→Holds g X) →
      (AlmostLE c.d (ravg (fun i=>S i X)) b)) :
    (AlmostLE c.d (ravg (fun i=>ravg fun z:Trail c.t J=>S i (F (walk p z c.t i)))) b):=by
  obtain ⟨d,eq⟩:∃ d:Driver c.t I J, ∀ t x,d t x=p:=by
    exact ⟨iconst _ (iconst _ p),fun _ _=>by simp⟩
  obtain ⟨Y,m⟩:=Mix.run c (Grow.refl _) (Classical.ofNonempty:J) d F lF vF vol
  have ly:Legal Y:=m.lic
  have mild:Mix.Mild c V p:=by
    intro A l v
    exact (ex A l v).trans (.of_le (by linarith only [edge_nonneg p A l]))
  have tiny:(AlmostLE c.d (ravg (fun x=>variance (Y c.t x))) 0):=by
    have k:=Mix.shrink m (fun t _ x=>by rw [eq];exact mild) (Grow.refl _) lF vol
    have w:=decay_long c (a:=Mix.rate) (by unfold Mix.rate;norm_num)
      (by unfold Mix.rate;refine ⟨1,?_⟩;norm_num [max_def]) (by unfold Mix.rate;norm_num)
      (by unfold Mix.rate;refine ⟨21,?_⟩;norm_num [max_def])
    have u:=(Grow.of_nonneg_le (variance_nonneg F lF) (variance_bound F lF vF)).trans vol
    exact k.trans (tinyBound (w.mul_bounded u) (by simp))
  have upper:(AlmostLE c.d (ravg (fun x=>ravg fun i=>S i (Y c.t x i))) b):=by
    apply (diagonal (Y c.t) (by exact (fun w0=>(Plot.app (ly w0) (legal_auto _ w0)))) tiny S lS mod lip).trans
    have lx:=diagonalS (ly.app (legal_auto c.t)) lS
    refine avgAleConst (lavg (lAvgTail lx)) ?_
    intro x
    refine avgAleConst ((lAvgTail lx).app (legal_auto x)) ?_
    intro j
    exact bound _ (m.within ..) (fun _ h=>m.holds h _ _ _)
  have w:Wind p Y c.t:=by
    refine ⟨ly,?_⟩
    intro t tn q lq;rw [Mix.law m t tn q lq];simp only [eq]
  apply Growth.AlmostLE.trans _ upper
  have lt:=lScoreAt (ly.app (legal_auto c.t)) lS
  have lw:Legal (fun (z:Trail c.t J) (i:I)=>walk p z c.t i):=by
    dsimp only [walk,Path.route,Image.pick,ad,extend,start,im,HEquiv.eval]
    exact legal_fun fun _ _ hz=>plot_fun fun P r _ hi =>
      plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
        (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P) (hz.reindex r)) (legal_auto c.t P)))) hi)
  have lm:Legal (fun i z=>S i (F (walk p (z:Trail c.t J) c.t i))) :=
    legal_fun fun _ _ hi=>plot_fun fun P r _ hz=>((lS P).app (hi.reindex r)).app
      (lF.map ((lw.map hz).app (hi.reindex r)))
  rw [ravg_swap _ lt]
  refine avgAle (lavg lm) (lavg (lFlip lt)) ?_;intro i
  have low:=w.compare i (fun _ X => -S i X) (by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(plot_fun (fun w5 _ w7 w8=>(Plot.app (Scale.legal_neg w5) (Plot.app (Plot.app (lS w5) (legal_auto i w5)) w8))))))))
    (fun _ X Y=>by linarith only [cv i X Y]) c.t le_rfl c.modT
  have l0:Legal (fun x z=>S i (Y 0 x (walk p (z:Trail c.t J) c.t i))) :=
    legal_fun fun _ _ hx=>plot_fun fun P r _ hz =>
      ((lS P).app (legal_auto i P)).app ((((ly P).app (legal_auto _ P)).app (hx.reindex r)).app
        ((licWalk p c.t i).map hz))
  have l:ravg (fun x=>ravg fun z:Trail c.t J=>S i (Y 0 x (walk p z c.t i))) ≤
      ravg (fun x=>S i (Y c.t x i)):=by
    have e (x:Deck c.t J):=avgNeg (l0.app (legal_auto x))
    simp_rw [e] at low
    rw [avgNeg ((lFlip lt).app (legal_auto i)),avgNeg (lavg l0)] at low
    exact neg_le_neg_iff.mp low
  apply Growth.AlmostLE.trans _ (show _ from by exact Growth.AlmostLE.of_le l)
  rw [← ravg_const (I:=Deck c.t J) (ravg (fun z:Trail c.t J=>S i (F (walk p z c.t i))))]
  refine avgAle (legalK _) (lavg l0) ?_;intro x
  refine avgAle (lm.app (legal_auto i)) (l0.app (legal_auto x)) ?_;intro z
  let j:=walk p z c.t i
  change (AlmostLE c.d (S i (F j)) (S i (Y 0 x j)))
  have k:=lip i (F j) (Y 0 x j)
  rw [Flag.d_comm] at k
  apply tinyBound _ k
  rw [mul_comm]
  exact (tinySqRoot (m.zero x j)).mul_bounded mod
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
namespace Hinge
variable {I W:NSA.Obj.{0}}
namespace Std
def move {I W:Type} (c d:W→Equiv.Perm W) (e:Equiv.Perm (I×W))
    (s:(Bool×Bool)×W):Equiv.Perm (I×W) :=
  if s.1.1 then
    if s.1.2 then e else (Equiv.refl I).prodCongr (d s.2)
  else (Equiv.refl I).prodCongr (c s.2)
end Std
abbrev Ticket (W:NSA.Obj.{0}):=(ProdObj (((ProdObj Bit Bit))) W)
def side (s:Ticket W):=ifst (ifst s)
variable (c d:Net W W) (e:HPerm ((ProdObj I W)))
def move:Net ((ProdObj I W)) (Ticket W):=(by refine (im (ad (ad (ad (ad (ad start I) W) c) d) e) _).pick ?_;exact (fun ρ=>Std.move ρ.1.1.2 ρ.1.2 ρ.2))
private lemma moves (b:Bit) (u:W) (i:I) (w:W) :
    move c d e (ipair (ipair (std false) b) u) (ipair i w)=ipair i (c u w) ∧
    move c d e (ipair (ipair (std true) (std false)) u) (ipair i w)=ipair i (d u w) ∧
    move c d e (ipair (ipair (std true) (std true)) u)=e:=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ b) _ W) _ I)) fun _ => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx W (zs Type) fun _ hW => ?_
  refine zx b (zs Bool) fun _ hb => ?_
  refine zd c (rep_arr hW (rep_equiv hW hW)) fun r0 ac hc => ?_
  refine zd d (rep_arr (hW.reidx r0) (rep_equiv (hW.reidx r0) (hW.reidx r0))) fun r1 ad' hd => ?_
  refine zd e (rep_equiv (rep_prod ((hI.reidx r0).reidx r1) ((hW.reidx r0).reidx r1)) (rep_prod ((hI.reidx r0).reidx r1) ((hW.reidx r0).reidx r1))) fun r2 ae he => ?_
  refine zd u (((hW.reidx r0).reidx r1).reidx r2) fun r3 _ hu => ?_
  refine zd i ((((hI.reidx r0).reidx r1).reidx r2).reidx r3) fun r4 _ hi => ?_
  refine zd w (((((hW.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4) fun r5 _ hw => ?_
  have vI:=((((((hI.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have vW:=((((((hW.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have vb:=((((((hb.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have vc:=(((((hc.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have vd:=((((hd.reidx r2).reidx r3).reidx r4).reidx r5)
  have ve:=(((he.reidx r3).reidx r4).reidx r5)
  have vu:=((hu.reidx r4).reidx r5)
  have vi:=(hi.reidx r5)
  have vw:=hw
  have m:Rep r5.stage (move c d e) (fun r =>
      Std.move (ac (r1 (r2 (r3 (r4 (r5 r)))))) (ad' (r2 (r3 (r4 (r5 r))))) (ae (r3 (r4 (r5 r))))):=by
    dsimp only [move,Image.pick,ad,extend,start,im]
    exact zr (zm (zm (zm (zm (zm zk vI) vW) vc) vd) ve)
  have a:=rep_prod vI vW
  have k:=rep_equiv a a
  have b₀:=zs (j:=r5.stage) Bool
  have t:=rep_prod (rep_prod b₀ b₀) vW
  have s:=rep_ipair vI vW vi vw
  have u₀:=rep_ipair (rep_prod b₀ b₀) vW (rep_ipair b₀ b₀ (zs false) vb) vu
  have u₁:=rep_ipair (rep_prod b₀ b₀) vW (rep_ipair b₀ b₀ (zs true) (zs false)) vu
  have l₀:=rep_hevalEq a a (rep_ieval t k m u₀) s
  have l₁:=rep_hevalEq a a (rep_ieval t k m u₁) s
  have r₀:=rep_ipair vI vW vi (rep_hevalEq vW vW (rep_ieval vW (rep_equiv vW vW) vc vu) vw)
  have r₁:=rep_ipair vI vW vi (rep_hevalEq vW vW (rep_ieval vW (rep_equiv vW vW) vd vu) vw)
  have u₂:=rep_ipair (rep_prod b₀ b₀) vW (rep_ipair b₀ b₀ (zs true) (zs true)) vu
  have l₂:=rep_ieval t k m u₂
  exact zb ⟨zf (ze l₀ r₀) (fun _=>rfl),zf (ze l₁ r₁) (fun _=>rfl),
    zf (ze l₂ ve) (fun _=>rfl)⟩
variable [Testable I] [Nonempty I] [Testable W] [Nonempty W]
variable (F:((ProdObj I W))→V.Flag) (l:Legal F)
lemma lRows (h:Legal F):Legal (fun i w=>F (ipair i w)) :=
  legal_fun fun _ _ hi=>plot_fun fun _ r _ hw=>h.map ((legal_ipair.map (hi.reindex r)).app hw)
lemma lCols (h:Legal F):Legal (fun w i=>F (ipair i w)) :=
  legal_fun fun _ _ hw=>plot_fun fun _ r _ hi=>h.map ((legal_ipair.map hi).app (hw.reindex r))
lemma lRowEdge (h:Legal F) (s:Net W W) :
    Legal (fun i=>edge s (fun w=>F (ipair i w))) :=
  legal_fun fun _ _ hi=>(lEdge s).map ((lRows F h).map hi)
include l
lemma cost :
    4*edge (move c d e) F =
      2*ravg (fun i=>edge c (fun w=>F (ipair i w))) +
      ravg (fun i=>edge d (fun w=>F (ipair i w))) +
      gap F (fun z=>F (e z)):=by
  have h0 (b) u i w:move c d e (ipair (ipair (std false) b) u) (ipair i w)=ipair i (c u w):=(moves c d e b u i w).1
  have h1 u i w:move c d e (ipair (ipair (std true) (std false)) u) (ipair i w)=ipair i (d u w):=(moves c d e (std false) u i w).2.1
  have h2 u:move c d e (ipair (ipair (std true) (std true)) u)=e :=
    (moves c d e (std false) u Classical.ofNonempty Classical.ofNonempty).2.2
  let f:=fun s=>ravg fun y=>(F y).d (F (move c d e s y))^2
  have lf:Legal f:=lavg (lEdgeD _ l)
  have lm:Legal (fun b=>ravg (fun u=>f (ipair b u))):=lavg
    (legal_fun fun _ _ hb=>plot_fun fun _ r _ hu =>
      lf.map ((legal_ipair.map (hb.reindex r)).app hu))
  have lb:Legal (fun a b=>ravg (fun u=>f (ipair (ipair a b) u))) :=
    legal_fun fun _ _ ha=>plot_fun fun _ r _ hb =>
      lm.map ((legal_ipair.map (ha.reindex r)).app hb)
  have reduce (b:ProdObj Bit Bit) (g:Net W W)
      (k:∀ u i w,move c d e (ipair b u) (ipair i w)=ipair i (g u w)) :
      ravg (fun u=>f (ipair b u))=ravg (fun i=>edge g (fun w=>F (ipair i w))):=by
    have lg:Legal (fun i u w=>(F (ipair i w)).d (F (ipair i (g u w)))^2) :=
      legal_fun fun _ _ hi=>plot_fun fun _ t _ hu=>plot_fun fun P r _ hw =>
        (Scale.legal_pow 2).map ((((Flag.legal_d P).app (legal_auto V P)).app
          (((lRows F l P).app ((hi.reindex t).reindex r)).app hw)).app
            (((lRows F l P).app ((hi.reindex t).reindex r)).app
              (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
                ((legal_ieval_const g P).app (hu.reindex r))) hw))))
    unfold edge
    rw [ravg_swap _ (lAvgTail lg)]
    apply congrArg ravg;funext u
    unfold f
    rw [ravg_pair _ ((lEdgeD (move c d e) l).app (legal_auto _))]
    simp only [k]
  change 4*ravg f=_
  rw [ravg_pair _ lf,ravg_pair _ lm,ravg_bit _ (lavg lb),
    ravg_bit _ (lb.app (legal_auto (std false))),
    ravg_bit _ (lb.app (legal_auto (std true))),reduce _ c (h0 _),reduce _ c (h0 _),reduce _ d h1]
  unfold f gap
  simp only [h2,ravg_const]
  ring
omit l in
lemma residual (both:∀ w,Function.Bijective fun u=>c u (d u w))
    (A:W→V.Flag) (lA:Legal A) :
    variance A≤2*edge d A+2*edge c A:=by
  have lv:Legal (fun u w=>(A w).d (A (c u (d u w)))^2) :=
    legal_fun fun _ _ hu=>plot_fun fun P r _ hw =>
      (Scale.legal_pow 2).map ((((Flag.legal_d P).app (legal_auto V P)).app
        (lA.map hw)).app (lA.map (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
          ((legal_ieval_const c P).app (hu.reindex r)))
            (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
              ((legal_ieval_const d P).app (hu.reindex r))) hw))))))
  have h :
      variance A=ravg fun u=>ravg fun w=>(A w).d (A (c u (d u w)))^2:=by
    unfold variance;symm;rw [ravg_swap _ lv];apply congrArg ravg;funext w
    exact ravg_reindex _ (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Plot.app (legal_ieval_const c w1) w4)) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Plot.app (legal_ieval_const d w1) w4)) (legal_auto w w1))))))))) (both w) (f:=fun x=>(A w).d (A x)^2) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Scale.legal_pow _ w1) (Plot.app (Plot.app (Plot.app (Flag.legal_d w1) (legal_auto V w1)) (legal_auto _ w1)) (Plot.app (lA w1) w4)))))))
  rw [h];unfold edge
  refine avgPairBound (lavg lv) (lavg (lEdgeD d lA)) (lavg (lEdgeD c lA)) ?_;intro u
  rw [←ravg_equiv (d u) (fun x=>(A x).d (A (c u x))^2) ((lEdgeD c lA).app (legal_auto u))]
  have lt:Legal (fun w=>(A (d u w)).d (A (c u (d u w)))^2) :=
    legal_fun fun _ _ hw=>((lEdgeD c lA).app (legal_auto u)).map ((legalPerm _).map hw)
  exact avgPairBound (lv.app (legal_auto u)) ((lEdgeD d lA).app (legal_auto u)) lt
    (fun _=>d_sq_tri ..)
variable {J:NSA.Obj.{0}} [Testable J] [Nonempty J]
omit l in
def Projects (p:Net I J) (V:C.Obj) (e:HPerm ((ProdObj I W))):Prop :=
  ∀ A:I→V.Flag,Legal A →
    edge p A=gap (fun z=>A (ifst z)) (fun z=>A (ifst (e z)))
lemma hinge {p:Net I J} (h:Projects p V e) :
    ravg (fun w=>edge p (fun i=>F (ipair i w))) ≤
      6*ravg (fun i=>variance (fun w=>F (ipair i w))) +
      4*gap F (fun z=>F (e z)):=by
  let fw (w:W) (z:(ProdObj I W)):=F (ipair (ifst z) w)
  have lw:Legal fw:=legal_fun fun _ _ hw=>plot_fun fun _ r _ hz =>
    l.map ((legal_ipair.map (legal_ifst.map hz)).app (hw.reindex r))
  have eq:ravg (fun w=>gap (fw w) F) =
      ravg (fun i=>variance (fun w=>F (ipair i w))):=by
    have lu:Legal (fun i w z=>(F (ipair i w)).d (F (ipair i z))^2) :=
      legal_fun fun _ _ hi=>plot_fun fun _ r _ hw=>plot_fun fun P t _ hz =>
        (Scale.legal_pow 2).map ((((Flag.legal_d P).app (legal_auto V P)).app
          (((lRows F l P).app ((hi.reindex r).reindex t)).app (hw.reindex t))).app
            (((lRows F l P).app ((hi.reindex r).reindex t)).app hz))
    unfold variance gap;symm;rw [ravg_swap _ (lAvgTail lu)]
    apply congrArg ravg;funext w;symm;rw [ravg_pair _ (ldSq (lw.app (legal_auto w)) l)];simp [fw]
  have la:Legal (fun w=>edge p (fun i=>F (ipair i w))) :=
    legal_fun fun _ _ hw=>(lEdge p).map ((lCols F l).map hw)
  have lg:Legal (fun w=>gap (fw w) F) :=
    legal_fun fun P _ hw=>(lGap.map (lw.map hw)).app (l P)
  rw [←eq,← ravg_const (I:=W) (gap F (fun z=>F (e z)))]
  refine avgPairBound la lg (legalK _) ?_;intro w
  rw [h _ ((lCols F l).app (legal_auto w))]
  exact gap_shift e (fw w) F (lw.app (legal_auto w)) l
omit l in
lemma mild {p:Net I J} {a:Clock G} (ex:Expands a.d V p)
    (both:∀ w,Function.Bijective fun u=>c u (d u w))
    (h:Projects p V e):Mix.Mild a V (move c d e):=by
  intro F l v
  have u:=lRows F l
  have w:=lCols F l
  have lv:Legal (fun i=>variance (fun w=>F (ipair i w))) :=
    legal_fun fun _ _ hi=>lVariance.map (u.map hi)
  have ex' :
      (AlmostLE a.d (ravg (fun w=>variance (fun i=>F (ipair i w)))) (100*ravg (fun w=>edge p (fun i=>F (ipair i w))))):=by
    have lp:Legal (fun x=>edge p (fun i=>F (ipair i x))) :=
      legal_fun fun _ _ hx=>(lEdge p).map (w.map hx)
    rw [←ravg_mul _ lp]
    exact avgAle (legal_fun fun _ _ hx=>lVariance.map (w.map hx))
      (avgMul lp 100) (fun x=>ex _ (w.app (legal_auto x)) (fun _=>v _))
  have r:ravg (fun i=>variance (fun w=>F (ipair i w))) ≤
      2*ravg (fun i=>edge d (fun w=>F (ipair i w))) +
      2*ravg (fun i=>edge c (fun w=>F (ipair i w))):=by
    exact avgPairBound lv (lRowEdge F l d) (lRowEdge F l c)
      (fun i=>residual c d both _ (u.app (legal_auto i)))
  have n (s:Net W W):0≤ravg (fun i=>edge s (fun w=>F (ipair i w))):=by
    exact avgNoneg (lRowEdge F l s) (fun i=>edge_nonneg _ _ (u.app (legal_auto i)))
  apply scaledAle ex' zero_le_two (Grow.twoBound _)
  linarith only [r,variance_pair F l,cost c d e F l,hinge e F l h,n c,n d,
    gap_nonneg F (fun z=>F (e z)) l (lPermF e l)]
end Hinge
lemma Mix.Mild.equiv {I I' J:NSA.Obj.{0}} [Testable I] [Nonempty I]
    [Testable I'] [Nonempty I'] [Testable J] [Nonempty J]
    {p:Net I J} {p':Net I' J} {c:Clock G}
    (m:Mix.Mild c V p) (e:HEquiv I I')
    (eq:∀ j i,p' j (e i)=e (p j i)):Mix.Mild c V p':=by
  intro F l v
  rw [←variance_equiv e F,←edge_equiv e p' p eq F]
  exact m _ (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (l w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))) (fun _=>v _)
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
namespace Barrier.Std
open Classical OAI.NumberTheory.EllipticRank.SAM.Path
variable {I J A:Type} {n:ℕ}
def Regular (r:A→Equiv.Perm A):=∀ a,Function.Bijective (fun u=>r u a)
def rot (A:Type):A→Equiv.Perm A :=
  if h:∃ r:A→Equiv.Perm A,Regular r then h.choose else fun _ => .refl _
lemma regular (A:Type) [Finite A] [Nonempty A]:Regular (rot A):=by
  let _:=Fintype.ofFinite A
  let n:=Fintype.card A
  have:NeZero n:=⟨Fintype.card_pos.ne'⟩
  let e:A ≃ Fin n:=Fintype.equivFin A
  have h:∃ r:A→Equiv.Perm A,Regular r:=by
    refine ⟨fun u=>e.trans ((Equiv.addLeft (e u)).trans e.symm),fun a => ?_⟩
    exact (e.trans ((Equiv.addRight (e a)).trans e.symm)).bijective
  rw [rot,dite_eq_left h];exact h.choose_spec
abbrev W (n:ℕ) (J A:Type):=(Fin n→J×Bool)×A
abbrev Seed (n:ℕ) (I J A:Type):=I×W n J A
def left (k:Fin n) (u:W n J A):Equiv.Perm (W n J A) :=
  (Equiv.piCongrRight fun r =>
    if r<k then .refl _ else rot _ (u.1 r)).prodCongr (rot A u.2)
def right (k:Fin n) (u:W n J A):Equiv.Perm (W n J A) :=
  (Equiv.piCongrRight fun r =>
    if r<k then rot _ (u.1 r) else .refl _).prodCongr (.refl A)
lemma both (k:Fin n) [Finite J] [Nonempty J] [Finite A] [Nonempty A]
    (w:W n J A):Function.Bijective fun u=>left k u (right k u w):=by
  let e (α:Type) [Finite α] [Nonempty α] (x:α) :=
    Equiv.ofBijective _ (regular α x)
  let E:=(Equiv.piCongrRight fun r=>e _ (w.1 r)).prodCongr (e A w.2)
  convert E.bijective using 1
  funext u
  refine Prod.ext ?_ rfl
  funext r
  by_cases h:r<k <;> simp [left,right,h,E,e]
def flip (k:Fin n):Equiv.Perm (W n J A) :=
  (Equiv.piCongrRight fun r =>
    if r=k then (Equiv.refl J).prodCongr (Equiv.swap false true)
    else .refl _).prodCongr (.refl A)
def change (g:A→Equiv.Perm I):Equiv.Perm (I×A) where
  toFun z:=(g z.2 z.1,z.2)
  invFun z:=((g z.2).symm z.1,z.2)
  left_inv _:=by simp
  right_inv _:=by simp
variable (p:J→Equiv.Perm I)
def crossed (k:Fin n):Equiv.Perm (Seed n I J A) :=
  change fun w=>stepK p (w.1 k)
def swap (k:Fin n):Equiv.Perm (Seed n I J A) :=
  (crossed p k).trans (((Equiv.refl I).prodCongr (flip k)).trans (crossed p k).symm)
lemma swap_vertex (k:Fin n) (z:Seed n I J A) (j:J) (b:Bool) (h:z.2.1 k=(j,b)) :
    (swap p k z).1=(if b then p j else (p j).symm) z.1:=by
  cases b <;> simp [swap,crossed,change,flip,h,stepK]
def frame (t:ℕ):Equiv.Perm (Seed n I J A) :=
  change fun w=>follow (stepK p) w.1 t
abbrev Ticket (n:ℕ) (J A:Type):=(Bool×Bool)×W n J A
def act (k:Fin n) (t:Ticket n J A):Equiv.Perm (Seed n I J A) :=
  Hinge.Std.move (left k) (right k) (swap p k) t
def gate (k:Fin n) (t:Ticket n J A):Equiv.Perm (Seed n I J A) :=
  (frame p k.val).trans ((act p k t).trans (frame p k.val).symm)
def vertex (s:ℕ) (z:Seed n I J A):=follow (stepK p) z.2.1 s z.1
lemma vertex_step (s:ℕ) (sn:s<n) (z:Seed n I J A) :
    vertex p (s+1) z=stepK p (z.2.1 ⟨s,sn⟩) (vertex p s z):=by simp [vertex,follow,sn]
lemma along {s t:ℕ} (l:s≤t) (tn:t≤n) {z w:Seed n I J A}
    (e:∀ r:Fin n,s≤r.val → r.val<t→z.2.1 r=w.2.1 r) :
    vertex p s z=vertex p s w↔vertex p t z=vertex p t w:=by
  induction t,l using Nat.le_induction with
  | base=>rfl
  | succ t st ih =>
    rw [ih (by omega) (fun _ a b=>e _ a (by omega)),
      vertex_step _ t tn,vertex_step _ t tn,e _ st (show t<t+1 from by omega)]
    exact (Equiv.apply_eq_iff_eq _).symm
lemma fixed (k:Fin n) (t:Ticket n J A) (z:Seed n I J A) (s:ℕ) (sn:s≤n)
    (h:t.1.1=true↔k.val<s) :
    vertex p s (gate p k t z)=vertex p s z:=by
  have f:frame p k.val (gate p k t z)=act p k t (frame p k.val z):=by simp [gate]
  have v:=congrArg Prod.fst f
  change vertex p k.val (gate p k t z)=_ at v
  have w:=congrArg Prod.snd f
  change (gate p k t z).2=_ at w
  rcases t with ⟨⟨_|_,b⟩,u⟩
  · simp at h
    apply (along p h k.isLt.le ?_).mpr v
    intro r _ l;rw [w]
    have:r<k:=l
    simp [act,Hinge.Std.move,left,this,frame,change]
  · simp at h
    cases b
    · apply (along p h.le sn ?_).mp v
      intro r l _;rw [w]
      have:¬r<k:=not_lt_of_ge (show k≤r from l)
      simp [act,Hinge.Std.move,right,this,frame,change]
    · refine (along p (show k.val+1 ≤ s from h) sn ?_).mp ?_
      · intro r l _;rw [w]
        have:r≠k:=by intro e;rw [e] at l;omega
        simp [act,Hinge.Std.move,swap,crossed,change,flip,this,frame]
      · rw [vertex_step _ _ k.isLt,vertex_step _ _ k.isLt,w,v]
        exact (Equiv.apply_symm_apply _ _)
end Barrier.Std
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
namespace Barrier
variable {I J A:NSA.Obj.{0}} {n:(fixed ℕ)}
variable (p:Net I J)
abbrev W (n:(fixed ℕ)) (J A:NSA.Obj.{0}):=(ProdObj (Trail n J) A)
abbrev Seed (n:(fixed ℕ)) (I J A:NSA.Obj.{0}):=(ProdObj I (W n J A))
abbrev Ticket (n:(fixed ℕ)) (J A:NSA.Obj.{0}):=Hinge.Ticket (W n J A)
def vertex (s:(fixed ℕ)):(Arr (Seed n I J A) I):=(by refine (im (ad (ad (ad (ad (ad (ad start I) J) A) n) p) s) _).pick ?_;exact (fun ρ=>Std.vertex ρ.1.2 ρ.2))
open NSA.Tiny NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma repZvertex {S:NSA.ShelfModel.Stage}
    {I:NSA.Obj.{0}} {aI:Sample→Type}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {A:NSA.Obj.{0}} {aA:Sample→Type}
    {n:fixed ℕ} {an:Sample→ℕ}
    {y:Net I J} {ay:∀ r,aJ r→Equiv.Perm (aI r)}
    {s:fixed ℕ} {as₁:Sample→ℕ}
    (vI:Rep S I aI) (vJ:Rep S J aJ) (vA:Rep S A aA) (vn:Rep S n an) (vy:Rep S y ay) (vs:Rep S s as₁) :
    Rep S (vertex y (n:=n) (A:=A) s) (fun r=>Std.vertex (n:=an r) (A:=aA r) (ay r) (as₁ r)):=by
  dsimp only [vertex,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm (zm zk vI) vJ) vA) vn) vy) vs)
private lemma repStayM {S:NSA.ShelfModel.Stage} {aI aJ:Sample→Type}
    {p:Net I J} {ap:∀ r,aJ r→Equiv.Perm (aI r)}
    (vI:Rep S I aI) (vJ:Rep S J aJ) (vp:Rep S p ap) :
    Rep S (Path.stay p) (fun r=>Path.stepK (ap r)):=by
  dsimp only [Path.stay,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm zk vI) vJ) vp)
private lemma repWalkM {S:NSA.ShelfModel.Stage} {aI aJ:Sample→Type}
    {s:fixed ℕ} {an as₁:Sample→ℕ} {p:Net I J} {ap:∀ r,aJ r→Equiv.Perm (aI r)}
    {x:Trail n J} {ax:∀ r,Fin (an r)→aJ r×Bool}
    (vI:Rep S I aI) (vJ:Rep S J aJ) (vn:Rep S n an)
    (vp:Rep S p ap) (vx:Rep S x ax) (vs:Rep S s as₁) :
    Rep S (walk p x s) (fun r=>Path.follow (Path.stepK (ap r)) (ax r) (as₁ r)):=by
  dsimp only [walk,Path.route,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm (zm zk vI) (rep_prod vJ (zs Bool))) vn)
    (repStayM vI vJ vp)) vx) vs)
lemma vertex_walk (s:(fixed ℕ)) (z:Seed n I J A) :
    vertex p s z=walk p (ifst (isnd z)) s (ifst z):=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ s) _ n) _ A) _ J) _ I)) fun _ => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx A (zs Type) fun _ hA => ?_
  refine zx n (zs ℕ) fun _ hn => ?_
  refine zx s (zs ℕ) fun _ hs => ?_
  refine zd p (rep_arr hJ (rep_equiv hI hI)) fun r0 _ hp => ?_
  refine zd z (rep_prod (hI.reidx r0) (rep_prod (rep_arr (rep_hfin (hn.reidx r0)) (rep_prod (hJ.reidx r0) (zs Bool))) (hA.reidx r0))) fun r1 _ hz => ?_
  have vI:=((hI.reidx r0).reidx r1)
  have vJ:=((hJ.reidx r0).reidx r1)
  have vA:=((hA.reidx r0).reidx r1)
  have vn:=((hn.reidx r0).reidx r1)
  have vs:=((hs.reidx r0).reidx r1)
  have vp:=(hp.reidx r1)
  have vz:=hz
  have hopR:=rep_prod vJ (zs Bool)
  have trailR:=rep_arr (rep_hfin vn) hopR
  have wR:=rep_prod trailR vA
  have seedR:=rep_prod vI wR
  have z₁:=rep_ifst vI wR vz
  have z₂:=rep_ifst trailR vA (rep_isnd vI wR vz)
  have l:=rep_ieval seedR vI (repZvertex vI vJ vA vn vp vs) vz
  have y:=repWalkM vI vJ vn vp z₂ vs
  exact zb (zf (ze l (rep_hevalEq vI vI y z₁)) (fun _=>rfl))
def frame (t:(fixed ℕ)):HPerm (Seed n I J A):=(by refine (im (ad (ad (ad (ad (ad (ad start I) J) A) n) p) t) _).pick ?_;exact (fun ρ=>Std.frame ρ.1.2 ρ.2))
lemma balanced (n) (A:NSA.Obj.{0}) (s:(fixed ℕ)) :
    Balanced (vertex (n:=n) (A:=A) p s):=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ s) _ n) _ A) _ J) _ I)) fun _ => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx A (zs Type) fun _ hA => ?_
  refine zx n (zs ℕ) fun _ hn => ?_
  refine zx s (zs ℕ) fun as₁ hs => ?_
  refine zd p (rep_arr hJ (rep_equiv hI hI)) fun r0 ap hp => ?_
  have vI:=(hI.reidx r0)
  have vJ:=(hJ.reidx r0)
  have vA:=(hA.reidx r0)
  have vn:=(hn.reidx r0)
  have vs:=(hs.reidx r0)
  have vp:=hp
  have wR:=rep_prod (rep_arr (rep_hfin vn) (rep_prod vJ (zs Bool))) vA
  have zR:=rep_prod vI wR
  have vr:=repZvertex vI vJ vA vn vp vs
  unfold Balanced
  exact zb (zf (zq (zm (zm (zm zk zR) vI) vr)) (fun r =>
    ⟨_,Std.frame (A:=_) (n:=_) (ap r) (as₁ (r0 r)),fun _=>rfl⟩))
def left (k:HFin n):Net (W n J A) (W n J A):=(by refine (im (ad (ad (ad (ad start J) A) n) k) _).pick ?_;exact (fun ρ=>Std.left ρ.2))
def right (k:HFin n):Net (W n J A) (W n J A):=(by refine (im (ad (ad (ad (ad start J) A) n) k) _).pick ?_;exact (fun ρ=>Std.right ρ.2))
def swap (k:HFin n):HPerm (Seed n I J A):=(by refine (im (ad (ad (ad (ad (ad (ad start I) J) A) n) p) k) _).pick ?_;exact (fun ρ=>Std.swap ρ.1.2 ρ.2))
def gate (k:HFin n):Net (Seed n I J A) (Ticket n J A) :=
  (by refine (im (ad (ad (ad (ad (ad (ad start I) J) A) n) p) k) _).pick ?_;exact (fun ρ=>Std.gate ρ.1.2 ρ.2))
private lemma repZgate {S:NSA.ShelfModel.Stage}
    {I:NSA.Obj.{0}} {aI:Sample→Type}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {A:NSA.Obj.{0}} {aA:Sample→Type}
    {n:fixed ℕ} {an:Sample→ℕ}
    {y:Net I J} {ay:∀ r,aJ r→Equiv.Perm (aI r)}
    {X:HFin n} {aX:∀ r,Fin (an r)}
    (vI:Rep S I aI) (vJ:Rep S J aJ) (vA:Rep S A aA) (vn:Rep S n an) (vy:Rep S y ay) (vX:Rep S X aX) :
    Rep S (gate y (A:=A) X) (fun r=>Std.gate (A:=aA r) (ay r) (aX r)):=by
  dsimp only [gate,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm (zm zk vI) vJ) vA) vn) vy) vX)
private lemma repZswap {S:NSA.ShelfModel.Stage}
    {I:NSA.Obj.{0}} {aI:Sample→Type}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {A:NSA.Obj.{0}} {aA:Sample→Type}
    {n:fixed ℕ} {an:Sample→ℕ}
    {y:Net I J} {ay:∀ r,aJ r→Equiv.Perm (aI r)}
    {X:HFin n} {aX:∀ r,Fin (an r)}
    (vI:Rep S I aI) (vJ:Rep S J aJ) (vA:Rep S A aA) (vn:Rep S n an) (vy:Rep S y ay) (vX:Rep S X aX) :
    Rep S (swap y (A:=A) X) (fun r=>Std.swap (A:=aA r) (ay r) (aX r)):=by
  dsimp only [swap,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm (zm zk vI) vJ) vA) vn) vy) vX)
lemma fixed_vertex (k:HFin n) (t:Ticket n J A) (z:Seed n I J A)
    (s:(fixed ℕ)) (l:s≤n)
    (h:ifst (ifst t)=std true↔hval k<s) :
    vertex p s (gate p k t z)=vertex p s z:=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ s) _ n) _ A) _ J) _ I)) fun _ => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx A (zs Type) fun _ hA => ?_
  refine zx n (zs ℕ) fun _ hn => ?_
  refine zx s (zs ℕ) fun _ hs => ?_
  refine zd p (rep_arr hJ (rep_equiv hI hI)) fun r0 _ hp => ?_
  refine zd k (rep_hfin (hn.reidx r0)) fun r1 _ hk => ?_
  refine zd t (rep_prod (rep_prod (zs Bool) (zs Bool)) (rep_prod (rep_arr (rep_hfin ((hn.reidx r0).reidx r1)) (rep_prod ((hJ.reidx r0).reidx r1) (zs Bool))) ((hA.reidx r0).reidx r1))) fun r2 _ ht => ?_
  refine zd z (rep_prod (((hI.reidx r0).reidx r1).reidx r2) (rep_prod (rep_arr (rep_hfin (((hn.reidx r0).reidx r1).reidx r2)) (rep_prod (((hJ.reidx r0).reidx r1).reidx r2) (zs Bool))) (((hA.reidx r0).reidx r1).reidx r2))) fun r3 _ hz => ?_
  have vI:=((((hI.reidx r0).reidx r1).reidx r2).reidx r3)
  have vJ:=((((hJ.reidx r0).reidx r1).reidx r2).reidx r3)
  have vA:=((((hA.reidx r0).reidx r1).reidx r2).reidx r3)
  have vn:=((((hn.reidx r0).reidx r1).reidx r2).reidx r3)
  have vs:=((((hs.reidx r0).reidx r1).reidx r2).reidx r3)
  have vp:=(((hp.reidx r1).reidx r2).reidx r3)
  have vk:=((hk.reidx r2).reidx r3)
  have vt:=(ht.reidx r3)
  have vz:=hz
  have bR:=zs (j:=r3.stage) Bool
  have b₂:=rep_prod bR bR
  have wR:=rep_prod (rep_arr (rep_hfin vn) (rep_prod vJ bR)) vA
  have zR:=rep_prod vI wR
  have rR:=rep_prod b₂ wR
  have gateR:=repZgate vI vJ vA vn vp vk
  have vertexR:=repZvertex vI vJ vA vn vp vs
  have e:=rep_ieval rR (rep_equiv zR zR) gateR vt
  have y:=rep_hevalEq zR zR e vz
  have lhs:=rep_ieval zR vI vertexR y
  have rhs:=rep_ieval zR vI vertexR vz
  have a:=rep_ifst bR bR (rep_ifst b₂ wR vt)
  have cond:=zi (ze a (zs true)) (plt (rep_hval vn vk) vs)
  exact zb ((zf (zh (ple vs vn) (zh cond (ze lhs rhs))) (fun _ l h=>Std.fixed _ _ _ _ _ l h)) l h)
open Classical
private lemma repPutZ {S:NSA.ShelfModel.Stage} {I J:NSA.Obj.{0}}
    {aI aJ:Sample→Type} {x:Arr I J} {ax:∀ r,aI r→aJ r} {i:I} {ai:∀ r,aI r}
    {j:J} {aj:∀ r,aJ r} (vI:Rep S I aI) (vJ:Rep S J aJ) (vx:Rep S x ax)
    (vi:Rep S i ai) (vj:Rep S j aj) :
    Rep S (put x i j) (fun r=>Function.update (ax r) (ai r) (aj r)):=by
  exact zr (zm (zm (zm (zm (zm zk vI) vJ) vx) vi) vj)
variable [Testable I] [Testable J] [Testable A] [Nonempty I] [Nonempty J] [Nonempty A]
variable [Testable (Trail n J)]
lemma swap_projects (k:HFin n) :
    Hinge.Projects p V (swap (A:=A) p k):=by
  intro F l
  let f i (x:Trail n J) (a:A):=(F i).d (F (ifst (swap p k (ipair i (ipair x a)))))^2
  have lf:Legal f:=by unfold f;exact fun I_1=>plot_fun fun J_1 r x a=>plot_fun fun J_2 r x_1 a=>plot_fun fun J_3 r_1 x_2 a=>Plot.app (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_3) (legal_auto V J_3)) (Plot.app (l J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3)))))) (Plot.app (l J_3) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (W n J A)) J_3) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Type) (fun ρ=>ρ.1.2 ≃ ρ.2) (HEquiv (Seed n I J A) (Seed n I J A)) (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Seed n I J A)) (Seed n I J A)) (swap p k)) J_3) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (W n J A)) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type) (fun ρ=>Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty (Trail n J)) A) J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3)))) ‹Plot x_2›))))))))))
  have eq :
      gap (fun z=>F (ifst z)) (fun z=>F (ifst (swap (A:=A) p k z))) =
        ravg (fun i=>ravg (fun x=>ravg (fun a=>f i x a))):=by
    have l0:Legal (fun z:Seed n I J A=>F (ifst z)) :=
      legal_fun fun _ _ hz=>l.map (legal_ifst.map hz)
    have l1:=ldSq l0 (lPermF (swap p k) l0)
    unfold gap
    rw [ravg_pair _ l1];apply congrArg ravg;funext i
    have l':Legal (fun z:W n J A=>(F (ifst (ipair i z))).d
        (F (ifst (swap p k (ipair i z))))^2) :=
      legal_fun fun P _ hz=>l1.map ((legal_ipair.map (legal_auto i P)).app hz)
    rw [ravg_pair _ l'];simp [f]
  rw [eq,ravg_swap _ (lAvgTail lf)]
  have lm:=lavg (lFlip (lAvgTail lf))
  rw [ravg_put k _ lm]
  symm;rw [←ravg_const (I:=Trail n J) (edge p F)]
  apply congrArg ravg;funext x
  have lp:Legal (fun j=>ravg (fun i=>ravg (f i (put x k j)))) :=
    legal_fun fun P _ hj=>lm.map (Transfer.Prog.plot_read _ _ _
      (Transfer.Prog.plot_push _ _ (legal_auto _ P) hj))
  rw [ravg_pair _ lp]
  unfold edge
  apply congrArg ravg;funext j
  rw [←ravg_const (I:=Bit) (ravg (fun i=>(F i).d (F (p j i))^2))]
  apply congrArg ravg;funext b
  classical
  have v (i:I) (a:A) :
      ifst (swap p k (ipair i (ipair (put x k (ipair j b)) a))) =
        if b=std true then p j i else hsymm (p j) i:=by
    refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ b) _ n) _ A) _ J) _ I)) fun _ => ?_
    refine zx I (zs Type) fun _ hI => ?_
    refine zx J (zs Type) fun _ hJ => ?_
    refine zx A (zs Type) fun _ hA => ?_
    refine zx n (zs ℕ) fun _ hn => ?_
    refine zx b (zs Bool) fun ab hb => ?_
    refine zd p (rep_arr hJ (rep_equiv hI hI)) fun r0 _ hp => ?_
    refine zd k (rep_hfin (hn.reidx r0)) fun r1 _ hk => ?_
    refine zd x (rep_arr (rep_hfin ((hn.reidx r0).reidx r1)) (rep_prod ((hJ.reidx r0).reidx r1) (zs Bool))) fun r2 _ hx => ?_
    refine zd j (((hJ.reidx r0).reidx r1).reidx r2) fun r3 aj hj => ?_
    refine zd i ((((hI.reidx r0).reidx r1).reidx r2).reidx r3) fun r4 _ hi => ?_
    refine zd a (((((hA.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4) fun r5 _ ha => ?_
    have vI:=((((((hI.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
    have vJ:=((((((hJ.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
    have vA:=((((((hA.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
    have vn:=((((((hn.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
    have vb:=((((((hb.reidx r0).reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
    have vp:=(((((hp.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
    have vk:=((((hk.reidx r2).reidx r3).reidx r4).reidx r5)
    have vx:=(((hx.reidx r3).reidx r4).reidx r5)
    have vj:=((hj.reidx r4).reidx r5)
    have vi:=(hi.reidx r5)
    have va:=ha
    have bR:=zs (j:=r5.stage) Bool
    have kR:=rep_hfin vn
    have hR:=rep_prod vJ bR
    have tR:=rep_arr kR hR
    have wR:=rep_prod tR vA
    have zR:=rep_prod vI wR
    have q:=rep_ipair vJ bR vj vb
    have z:=rep_ipair vI wR vi (rep_ipair tR vA
      (repPutZ kR hR vx vk q) va)
    have s:=repZswap vI vJ vA vn vp vk
    have y:=rep_ifst vI wR (rep_hevalEq zR zR s z)
    have f:=rep_ieval vJ (rep_equiv vI vI) vp vj
    have yes:=rep_hevalEq vI vI f vi
    have no:=rep_hevalEq vI vI (rep_hsymm vI vI f) vi
    have h:=ze vb (zs true)
    refine zb ?_
    split_ifs with hb
    · refine zf (zh h (ze y yes)) ?_ hb
      intro r e
      rw [Std.swap_vertex _ _ _ (aj (r4 (r5 r))) (ab (r0 (r1 (r2 (r3 (r4 (r5 r)))))))
        (by simp only [Function.update_self]),if_pos e]
    · refine zf (zh (zn h) (ze y no)) ?_ hb
      intro r e
      rw [Std.swap_vertex _ _ _ (aj (r4 (r5 r))) (ab (r0 (r1 (r2 (r3 (r4 (r5 r)))))))
        (by simp only [Function.update_self]),if_neg e]
  simp_rw [f,v,ravg_const]
  split_ifs
  · rfl
  · have ls:=ldSq l (lPermF (hsymm (p j)) l)
    rw [←ravg_equiv (p j) _ ls]
    apply congrArg ravg;funext;rw [hsymm_apply_apply,Flag.d_comm]
private lemma repZframe {S:NSA.ShelfModel.Stage}
    {I:NSA.Obj.{0}} {aI:Sample→Type}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {A:NSA.Obj.{0}} {aA:Sample→Type}
    {n:fixed ℕ} {an:Sample→ℕ}
    {y:Net I J} {ay:∀ r,aJ r→Equiv.Perm (aI r)}
    {s:fixed ℕ} {as₁:Sample→ℕ}
    (vI:Rep S I aI) (vJ:Rep S J aJ) (vA:Rep S A aA) (vn:Rep S n an) (vy:Rep S y ay) (vs:Rep S s as₁) :
    Rep S (frame (n:=n) (A:=A) y s) (fun r=>Std.frame (A:=aA r) (n:=an r) (ay r) (as₁ r)):=by
  dsimp only [frame,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm (zm zk vI) vJ) vA) vn) vy) vs)
private lemma repZleft {S:NSA.ShelfModel.Stage}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {A:NSA.Obj.{0}} {aA:Sample→Type}
    {n:fixed ℕ} {an:Sample→ℕ}
    {X:HFin n} {aX:∀ r,Fin (an r)}
    (vJ:Rep S J aJ) (vA:Rep S A aA) (vn:Rep S n an) (vX:Rep S X aX) :
    Rep S (left (J:=J) (A:=A) X) (fun r=>Std.left (A:=aA r) (J:=aJ r) (aX r)):=by
  dsimp only [left,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm zk vJ) vA) vn) vX)
private lemma repZright {S:NSA.ShelfModel.Stage}
    {J:NSA.Obj.{0}} {aJ:Sample→Type}
    {A:NSA.Obj.{0}} {aA:Sample→Type}
    {n:fixed ℕ} {an:Sample→ℕ}
    {X:HFin n} {aX:∀ r,Fin (an r)}
    (vJ:Rep S J aJ) (vA:Rep S A aA) (vn:Rep S n an) (vX:Rep S X aX) :
    Rep S (right (J:=J) (A:=A) X) (fun r=>Std.right (A:=aA r) (J:=aJ r) (aX r)):=by
  dsimp only [right,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm zk vJ) vA) vn) vX)
private lemma repHMove {S:NSA.ShelfModel.Stage} {I W:NSA.Obj.{0}} {aI aW:Sample→Type}
    {c d:Net W W} {e:HPerm (ProdObj I W)}
    {ac ad₁:∀ r,aW r→Equiv.Perm (aW r)} {ae:∀ r,Equiv.Perm (aI r×aW r)}
    (vI:Rep S I aI) (vW:Rep S W aW) (vc:Rep S c ac) (vd:Rep S d ad₁) (ve:Rep S e ae) :
    Rep S (Hinge.move c d e) (fun r=>Hinge.Std.move (ac r) (ad₁ r) (ae r)):=by
  dsimp only [Hinge.move,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm zk vI) vW) vc) vd) ve)
private lemma rotEval {S:NSA.ShelfModel.Stage} {B:NSA.Obj.{0}} {aB:Sample→Type}
    {l r:Net B B} {al ar:∀ i,aB i→Equiv.Perm (aB i)}
    {x w:B} {ax aw:∀ i,aB i} (b:Rep S B aB) (u:Rep S l al) (v:Rep S r ar)
    (a:Rep S w aw) (h:Rep S x ax) :
    Rep S (l x (r x w)) (fun i=>al i (ax i) (ar i (ax i) (aw i))) :=
  rep_hevalEq b b (rep_ieval b (rep_equiv b b) u h)
    (rep_hevalEq b b (rep_ieval b (rep_equiv b b) v h) a)
private lemma rotBoth {S:NSA.ShelfModel.Stage} {B:NSA.Obj.{0}} {aB:Sample→Type}
    {l r:Net B B} {al ar:∀ i,aB i→Equiv.Perm (aB i)}
    {w:B} {aw:∀ i,aB i} (b:Rep S B aB) (u:Rep S l al) (v:Rep S r ar)
    (a:Rep S w aw) :
    Tr S (Function.Bijective fun x=>l x (r x w))
      (fun i=>Function.Bijective fun y=>al i y (ar i y (aw i))):=by
  unfold Function.Bijective Function.Injective Function.Surjective
  refine za (zl b fun x s _ hx=>zl (b.reidx s) fun y t _ hy => ?_)
    (zl b fun x s _ hx=>zw (b.reidx s) fun y t _ hy => ?_)
  · have B':=(b.reidx s).reidx t
    have u':=(u.reidx s).reidx t
    have v':=(v.reidx s).reidx t
    have a':=(a.reidx s).reidx t
    exact zh (ze (rotEval B' u' v' a' (hx.reidx t)) (rotEval B' u' v' a' hy)) (ze (hx.reidx t) hy)
  · exact ze (rotEval ((b.reidx s).reidx t) ((u.reidx s).reidx t) ((v.reidx s).reidx t)
      ((a.reidx s).reidx t) hy) (hx.reidx t)
lemma mild {c:Clock G} (ex:Expands c.d V p) (k:HFin n) :
    Mix.Mild c V (gate (A:=A) p k):=by
  have j:HFinite J:=inferInstance;have a:HFinite A:=inferInstance
  have j':Nonempty J:=inferInstance;have a':Nonempty A:=inferInstance
  have both:∀ w:W n J A,Function.Bijective fun u=>left k u (right k u w):=by
    intro w
    refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ n) _ A) _ J)) fun _ => ?_
    refine zx J (zs Type) fun _ hJ => ?_
    refine zx A (zs Type) fun _ hA => ?_
    refine zx n (zs ℕ) fun _ hn => ?_
    refine zd k (rep_hfin hn) fun r0 _ hk => ?_
    refine zd w (rep_prod (rep_arr (rep_hfin (hn.reidx r0)) (rep_prod (hJ.reidx r0) (zs Bool))) (hA.reidx r0)) fun r1 _ hw => ?_
    have vJ:=((hJ.reidx r0).reidx r1)
    have vA:=((hA.reidx r0).reidx r1)
    have vn:=((hn.reidx r0).reidx r1)
    have vk:=(hk.reidx r1)
    have vw:=hw
    have b:=rep_prod (rep_arr (rep_hfin vn) (rep_prod vJ (zs Bool))) vA
    have h:=rotBoth b (repZleft vJ vA vn vk) (repZright vJ vA vn vk) vw
    have q:=zh (zy (rep_finite vJ)) (zh (zy (rep_finite vA)) (zh (zj vJ) (zh (zj vA) h)))
    refine zb (zf q ?_ j a j' a')
    intro i j a j' a'
    exact Std.both _ _
  apply (Hinge.mild _ _ _ ex both (swap_projects p k)).equiv (hsymm (frame p (hval k)))
  intro t z
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ n) _ A) _ J) _ I)) fun _ => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx A (zs Type) fun _ hA => ?_
  refine zx n (zs ℕ) fun _ hn => ?_
  refine zd p (rep_arr hJ (rep_equiv hI hI)) fun r0 _ hp => ?_
  refine zd k (rep_hfin (hn.reidx r0)) fun r1 _ hk => ?_
  refine zd t (rep_prod (rep_prod (zs Bool) (zs Bool)) (rep_prod (rep_arr (rep_hfin ((hn.reidx r0).reidx r1)) (rep_prod ((hJ.reidx r0).reidx r1) (zs Bool))) ((hA.reidx r0).reidx r1))) fun r2 _ ht => ?_
  refine zd z (rep_prod (((hI.reidx r0).reidx r1).reidx r2) (rep_prod (rep_arr (rep_hfin (((hn.reidx r0).reidx r1).reidx r2)) (rep_prod (((hJ.reidx r0).reidx r1).reidx r2) (zs Bool))) (((hA.reidx r0).reidx r1).reidx r2))) fun r3 _ hz => ?_
  have vI:=((((hI.reidx r0).reidx r1).reidx r2).reidx r3)
  have vJ:=((((hJ.reidx r0).reidx r1).reidx r2).reidx r3)
  have vA:=((((hA.reidx r0).reidx r1).reidx r2).reidx r3)
  have vn:=((((hn.reidx r0).reidx r1).reidx r2).reidx r3)
  have vp:=(((hp.reidx r1).reidx r2).reidx r3)
  have vk:=((hk.reidx r2).reidx r3)
  have vt:=(ht.reidx r3)
  have vz:=hz
  have bR:=zs (j:=r3.stage) Bool
  have wR:=rep_prod (rep_arr (rep_hfin vn) (rep_prod vJ bR)) vA
  have zR:=rep_prod vI wR
  have tR:=rep_prod (rep_prod bR bR) wR
  have l:=repZleft vJ vA vn vk
  have r:=repZright vJ vA vn vk
  have e:=repZswap vI vJ vA vn vp vk
  have d:=repHMove vI wR l r e
  have g:=repZgate vI vJ vA vn vp vk
  have f:=rep_hsymm zR zR (repZframe vI vJ vA vn vp (rep_hval vn vk))
  have a:=rep_ieval tR (rep_equiv zR zR) g vt
  have b:=rep_ieval tR (rep_equiv zR zR) d vt
  refine zb (zf (ze (rep_hevalEq zR zR a (rep_hevalEq zR zR f vz))
    (rep_hevalEq zR zR f (rep_hevalEq zR zR b vz))) ?_)
  intro x
  simp [Std.gate,Std.act]
end Barrier
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
namespace Barrier
namespace Std
variable {L:ℕ}
def start (b:Fin L→Bool):ℕ→ℕ
  | 0=>0
  | t+1=>start b t+(if h:t<L then if b ⟨t,h⟩ then 2^(L-(t+1)) else 0 else 0)
lemma bounds (b:Fin L→Bool) {s t:ℕ} (h:s≤t) (w:t≤L) :
    start b s ≤ start b t∧start b t+2^(L-t) ≤ start b s+2^(L-s):=by
  induction t,h using Nat.le_induction with
  | base=>exact ⟨le_rfl,le_rfl⟩
  | succ t _ ih =>
    obtain ⟨x,y⟩:=ih (by omega)
    rw [show L-t=L-(t+1)+1 by omega,pow_succ] at y
    rw [start];split_ifs <;> omega
lemma causal (b b':Fin L→Bool) (t:ℕ)
    (h:∀ i:Fin L,i.val<t→b i=b' i):start b t=start b' t:=by
  induction t with
  | zero=>rfl
  | succ t ih =>
    rw [start,start,ih (fun _ l=>h _ (by omega))]
    split <;> simp [h]
def target (b:Fin L→Bool):Fin (2^L) :=
  ⟨start b L,by simpa [start] using (bounds b (Nat.zero_le L) le_rfl).2⟩
def pivot (b:Fin L→Bool) (t:ℕ):Fin (2^L) :=
  ⟨(start b t+2^(L-(t+1)) - 1) % _,Nat.mod_lt _ (by positivity)⟩
lemma hit (b b':Fin L→Bool) (t:ℕ)
    (h:∀ i:Fin L,i.val<t→b' i=b i) (l:t<L) :
    b ⟨t,l⟩=true↔(pivot b' t).val<(target b).val:=by
  obtain ⟨_,u⟩:=bounds b (Nat.zero_le t) l.le
  simp only [start,Nat.sub_zero,zero_add] at u
  rw [show L-t=L-(t+1)+1 by omega,pow_succ] at u
  have:0<2^(L-(t+1)):=by positivity
  have v:=bounds b (show t+1≤L from l) le_rfl
  rw [start,dite_eq_left l,Nat.sub_self,pow_zero] at v
  unfold pivot target;dsimp
  rw [causal b' b t h,Nat.mod_eq_of_lt (by omega)]
  cases e:b ⟨t,l⟩ <;> simp [e] at v ⊢ <;> omega
end Std
variable {I J A:NSA.Obj.{0}}
abbrev SplitDeck (L:(fixed ℕ)) (J A:NSA.Obj.{0}):=Deck L (Ticket ((2:(fixed ℕ))^L) J A)
def hit {L:(fixed ℕ)} (x:SplitDeck L J A):HFin ((2:(fixed ℕ))^L) :=
  (by refine (im (ad (ad (ad (ad start L) J) A) x) _).pick ?_;exact (fun ρ=>Std.target fun (i:Fin ρ.1.1.1.2)=>(((ρ.2 i).1).1)))
def pivot {L:(fixed ℕ)} (x:SplitDeck L J A) (t:(fixed ℕ)):HFin ((2:(fixed ℕ))^L) :=
  (by refine (im (ad (ad (ad (ad (ad start L) J) A) x) t) _).pick ?_;exact (fun ρ=>Std.pivot (fun (i:Fin ρ.1.1.1.1.2)=>(((ρ.1.2 i).1).1)) ρ.2))
variable (p:Net I J)
def drive (L:(fixed ℕ)) :
    Driver L (Seed ((2:(fixed ℕ))^L) I J A) (Ticket ((2:(fixed ℕ))^L) J A) :=
  (by refine (im (ad (ad (ad (ad (ad start L) J) A) I) p) _).pick ?_;exact (fun ρ t x=>Std.gate ρ.2 (Std.pivot (fun i=>(((x i).1).1)) t)))
open NSA.Tiny NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
private lemma repPivotM {S:NSA.ShelfModel.Stage} {aA aJ:Sample→Type} {L t:fixed ℕ} {aL at₁:Sample→ℕ}
    {x:SplitDeck L J A} {ax:∀ r,Fin (aL r)→Std.Ticket (2^(aL r)) (aJ r) (aA r)}
    (vL:Rep S L aL) (vJ:Rep S J aJ) (vA:Rep S A aA) (vx:Rep S x ax) (vt:Rep S t at₁) :
    Rep S (pivot x t) (fun r=>Std.pivot (fun i=>(ax r i).1.1) (at₁ r)):=by
  dsimp only [pivot,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm zk vL) vJ) vA) vx) vt)
private lemma repDriveM {S:NSA.ShelfModel.Stage} {aI aA aJ:Sample→Type} {L:fixed ℕ} {aL:Sample→ℕ}
    {p:Net I J} {ap:∀ r,aJ r→Equiv.Perm (aI r)}
    (vL:Rep S L aL) (vJ:Rep S J aJ) (vA:Rep S A aA) (vI:Rep S I aI) (vp:Rep S p ap) :
    Rep S (drive (A:=A) p L) (fun r t (x:Fin (aL r)→Std.Ticket (2^(aL r)) (aJ r) (aA r)) =>
      Std.gate (A:=aA r) (ap r) (Std.pivot (fun i=>(x i).1.1) t)):=by
  dsimp only [drive,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm (zm zk vL) vJ) vA) vI) vp)
lemma drive_eq {L:(fixed ℕ)} (t:(fixed ℕ)) (x:SplitDeck L J A) :
    drive p L t x=gate p (pivot x t):=by
  refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ t) _ L) _ A) _ J) _ I)) fun _ => ?_
  refine zx I (zs Type) fun _ hI => ?_
  refine zx J (zs Type) fun _ hJ => ?_
  refine zx A (zs Type) fun _ hA => ?_
  refine zx L (zs ℕ) fun _ hL => ?_
  refine zx t (zs ℕ) fun _ ht => ?_
  refine zd p (rep_arr hJ (rep_equiv hI hI)) fun r0 _ hp => ?_
  refine zd x (rep_arr (rep_hfin (hL.reidx r0)) (rep_prod (rep_prod (zs Bool) (zs Bool)) (rep_prod (rep_arr (rep_hfin (ppow (zs (2:ℕ)) (hL.reidx r0))) (rep_prod (hJ.reidx r0) (zs Bool))) (hA.reidx r0)))) fun r1 _ hx => ?_
  have vI:=((hI.reidx r0).reidx r1)
  have vJ:=((hJ.reidx r0).reidx r1)
  have vA:=((hA.reidx r0).reidx r1)
  have vL:=((hL.reidx r0).reidx r1)
  have vt:=((ht.reidx r0).reidx r1)
  have vp:=(hp.reidx r1)
  have vx:=hx
  have bR:=zs (j:=r1.stage) Bool
  have qR:=ppow (zs (2:ℕ)) vL
  have wR:=rep_prod (rep_arr (rep_hfin qR) (rep_prod vJ bR)) vA
  have sR:=rep_prod vI wR
  have tR:=rep_prod (rep_prod bR bR) wR
  have pR:=rep_arr tR (rep_equiv sR sR)
  have xR:=rep_arr (rep_hfin vL) tR
  have d:=repDriveM vL vJ vA vI vp
  have m:=repPivotM vL vJ vA vx vt
  have l:=rep_ieval xR pR (rep_ieval (zs ℕ) (rep_arr xR pR) d vt) vx
  have r:=repZgate vI vJ vA qR vp m
  exact zb (zf (ze l r) (fun _=>rfl))
open Deck
private lemma repHitM {S:NSA.ShelfModel.Stage} {aA aJ:Sample→Type} {L:fixed ℕ} {aL:Sample→ℕ}
    {x:SplitDeck L J A} {ax:∀ r,Fin (aL r)→Std.Ticket (2^(aL r)) (aJ r) (aA r)}
    (vL:Rep S L aL) (vJ:Rep S J aJ) (vA:Rep S A aA) (vx:Rep S x ax) :
    Rep S (hit x) (fun r=>Std.target (fun i=>(ax r i).1.1)):=by
  dsimp only [hit,Image.pick,ad,extend,start,im]
  exact zr (zm (zm (zm (zm zk vL) vJ) vA) vx)
lemma keep {L:(fixed ℕ)} (j:Ticket ((2:(fixed ℕ))^L) J A) (t:(fixed ℕ)) (l:t<L)
    (x:SplitDeck L J A) (z:Seed ((2:(fixed ℕ))^L) I J A) :
    vertex p (hval (hit x)) (drive p L t (cap j x t) (get j x t) z) =
      vertex p (hval (hit x)) z:=by
  rw [drive_eq]
  apply fixed_vertex
  · generalize hit x=i;(refine (ask (ad (ad start L) i) _).use ?_;rintro ⟨⟨_,L⟩,i⟩);exact i.isLt.le
  ·
    refine zc (b:=(NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge (NSA.Transfer.charge .first _ t) _ L) _ A) _ J)) fun _ => ?_
    refine zx J (zs Type) fun _ hJ => ?_
    refine zx A (zs Type) fun _ hA => ?_
    refine zx L (zs ℕ) fun _ hL => ?_
    refine zx t (zs ℕ) fun _ ht => ?_
    refine zd x (rep_arr (rep_hfin hL) (rep_prod (rep_prod (zs Bool) (zs Bool)) (rep_prod (rep_arr (rep_hfin (ppow (zs (2:ℕ)) hL)) (rep_prod hJ (zs Bool))) hA))) fun r0 x₀ hx => ?_
    refine zd j (rep_prod (rep_prod (zs Bool) (zs Bool)) (rep_prod (rep_arr (rep_hfin (ppow (zs (2:ℕ)) (hL.reidx r0))) (rep_prod (hJ.reidx r0) (zs Bool))) (hA.reidx r0))) fun r1 _ hj => ?_
    have vJ:=((hJ.reidx r0).reidx r1)
    have vA:=((hA.reidx r0).reidx r1)
    have vL:=((hL.reidx r0).reidx r1)
    have vt:=((ht.reidx r0).reidx r1)
    have vx:=(hx.reidx r1)
    have vj:=hj
    have bR:=zs (j:=r1.stage) Bool
    have qR:=ppow (zs (2:ℕ)) vL
    have wR:=rep_prod (rep_arr (rep_hfin qR) (rep_prod vJ bR)) vA
    have tR:=rep_prod (rep_prod bR bR) wR
    have cg:=rep_get tR vt vL vx vj
    have side:=rep_ifst bR bR (rep_ifst (rep_prod bR bR) wR cg)
    have cut:=rep_cap vL tR vt vx vj
    have vp:=rep_hval qR (repPivotM vL vJ vA cut vt)
    have vh:=rep_hval qR (repHitM vL vJ vA vx)
    refine zb (zf (zh (plt vt vL) (zi (ze side (zs true)) (plt vp vh))) ?_ l)
    intro i h
    rw [dite_eq_left h]
    apply Std.hit (fun k=>(x₀ (r1 i) k).1.1) _ _ _ h
    intro j lt;simp [lt]
end Barrier
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
set_option maxRecDepth 4096 in
abbrev Chips (p:(fixed Stage)):Type:=(readType ((_:PUnit.{1})×Stage) (fun ρ=>ChipScalar ρ.2) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p))
set_option maxRecDepth 4096 in
abbrev GatesH (p:(fixed Stage)):Type:=(readType ((_:PUnit.{1})×Stage) (fun ρ=>Gates ρ.2) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p))
set_option maxRecDepth 4096 in
abbrev Window (p:(fixed Stage)):Type:=(readType ((_:PUnit.{1})×Stage) (fun ρ=>Scope ρ.2) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p))
set_option maxRecDepth 4096 in
abbrev Ferries (p:(fixed Stage)):Type:=(readType ((_:PUnit.{1})×Stage) (fun ρ=>Switch ρ.2) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p))
set_option maxRecDepth 4096 in
def model (p:(fixed Stage)):(fixed Housing.Env):=(Prog.read ((_:PUnit.{1})×Stage) (fun ρ=>Housing.Env) (fun ρ=>ρ.2.e) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p) _ (zc (fun w0=>(zx (p) (zs (Stage)) (fun w1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk w2) (zs (Housing.Env)))))))))
set_option maxRecDepth 4096 in
abbrev Hosts (e:(fixed Housing.Env)):Type 1:=(readType ((_:PUnit.{1})×Housing.Env) (fun ρ=>Stock ρ.2.d) (push _ (fun ρ=>Housing.Env) _ Prog.empty (e)))
set_option maxRecDepth 4096 in
def host (p:(fixed Stage)):Hosts (model p):=(Prog.read ((_:PUnit.{1})×Stage) (fun ρ=>Stock ρ.2.e.d) (fun ρ=>ρ.2.stock) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p) _ (zc (fun w0=>(zx (p) (zs (Stage)) (fun w1 w2=>(zb (zg (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk w2) (zt (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Housing.Env) zk (by exact zr (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>Housing.Env) (f:=fun ρ=>ρ.2.e) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk w2)))))))))))
set_option maxRecDepth 4096 in
structure Console (p:(fixed Stage)) (V:C.Obj) where
  hostAction:Action (model p) (host p) V
  live (g:GatesH p) :
    (readProp ((ρ:(_:PUnit.{1})×Stage)×Gates ρ.2) (fun ρ=>Ready ρ.1.2.e ρ.1.2.stock ρ.1.2.L⁻¹ ρ.2) (push ((_:PUnit.{1})×Stage) (fun ρ=>Gates ρ.2) (readType ((_:PUnit.{1})×Stage) (fun ρ=>Gates ρ.2) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p)) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p) (g)))→(hostAction.gate (Prog.read ((ρ:(_:PUnit.{1})×Stage)×Gates ρ.2) (fun ρ=>Gates ρ.1.2) (fun ρ=>ρ.2) (push ((_:PUnit.{1})×Stage) (fun ρ=>Gates ρ.2) (readType ((_:PUnit.{1})×Stage) (fun ρ=>Gates ρ.2) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p)) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p) (g)) _ (zc (fun w0=>(zx (p) (zs (Stage)) (fun w1 w2=>(zd (g) (zt (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk w2)) (fun w3 w4 w5=>(zb (zg (zm (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>Gates ρ.2) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk (w2.reidx w3)) w5) (zt (zm (Γ:=(_:PUnit.{1})×Housing.Env) (α:=fun ρ=>Stock ρ.2.d) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Housing.Env) zk (by exact zr (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>Housing.Env) (f:=fun ρ=>ρ.2.e) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk (w2.reidx w3)))) (by exact zr (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>Stock ρ.2.e.d) (f:=fun ρ=>ρ.2.stock) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk (w2.reidx w3))))))))))))))).ker = ⊥
  length:V.dim=1
  odd:(Hom.id V+Hom.id V).ker = ⊥
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
set_option maxRecDepth 4096 in
def chip (u:Chips p):=a.hostAction.scalar (Prog.read ((ρ:(_:PUnit.{1})×Stage)×ChipScalar ρ.2) (fun ρ=>ChipScalar ρ.1.2) (fun ρ=>ρ.2) (push ((_:PUnit.{1})×Stage) (fun ρ=>ChipScalar ρ.2) (readType ((_:PUnit.{1})×Stage) (fun ρ=>ChipScalar ρ.2) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p)) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p) (u)) _ (zc (fun w0=>(zx (p) (zs (Stage)) (fun w1 w2=>(zd (u) (zt (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk w2)) (fun w3 w4 w5=>(zb (zg (zm (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>ChipScalar ρ.2) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk (w2.reidx w3)) w5) (zt (zm (Γ:=(_:PUnit.{1})×Housing.Env) (α:=fun ρ=>Stock ρ.2.d) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Housing.Env) zk (by exact zr (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>Housing.Env) (f:=fun ρ=>ρ.2.e) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk (w2.reidx w3)))) (by exact zr (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>Stock ρ.2.e.d) (f:=fun ρ=>ρ.2.stock) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk (w2.reidx w3))))))))))))))
set_option maxRecDepth 4096 in
def play (g:GatesH p):=a.hostAction.gate (Prog.read ((ρ:(_:PUnit.{1})×Stage)×Gates ρ.2) (fun ρ=>Gates ρ.1.2) (fun ρ=>ρ.2) (push ((_:PUnit.{1})×Stage) (fun ρ=>Gates ρ.2) (readType ((_:PUnit.{1})×Stage) (fun ρ=>Gates ρ.2) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p)) (push PUnit.{1} (fun _=>Stage) (fixed Stage) Prog.empty p) (g)) _ (zc (fun w0=>(zx (p) (zs (Stage)) (fun w1 w2=>(zd (g) (zt (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk w2)) (fun w3 w4 w5=>(zb (zg (zm (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>Gates ρ.2) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk (w2.reidx w3)) w5) (zt (zm (Γ:=(_:PUnit.{1})×Housing.Env) (α:=fun ρ=>Stock ρ.2.d) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Housing.Env) zk (by exact zr (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>Housing.Env) (f:=fun ρ=>ρ.2.e) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk (w2.reidx w3)))) (by exact zr (Γ:=(_:PUnit.{1})×Stage) (α:=fun ρ=>Stock ρ.2.e.d) (f:=fun ρ=>ρ.2.stock) (zm (Γ:=PUnit.{1}) (α:=fun ρ=>Stage) zk (w2.reidx w3))))))))))))))
set_option maxRecDepth 4096 in
lemma legal_chip:Legal a.chip:=by unfold chip;exact fun I=>plot_fun fun J r x a_1=>Plot.app (a.hostAction.legal_scalar J) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Stage)×ChipScalar ρ.2) (fun ρ=>ChipScalar ρ.1.2) (fun ρ=>ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (fun ρ=>ChipScalar ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma legal_play:Legal a.play:=by unfold play;exact fun I=>plot_fun fun J r x a_1=>Plot.app (a.hostAction.legal_gate J) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Stage)×Gates ρ.2) (fun ρ=>Gates ρ.1.2) (fun ρ=>ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (fun ρ=>Gates ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))
variable {u v w:Chips p} {f g h:GatesH p}
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma ready (g:GatesH p) (e:(by refine (pred (adFast (adFast start p) g) ?_);exact (fun ρ=>Ready (Stage.e ρ.1.2) (Stage.stock ρ.1.2) ρ.1.2.L⁻¹ ρ.2))) :
    (a.play g).ker = ⊥ := a.live g e
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma chip_identity (e:(by refine (pred (adFast (adFast start p) u) ?_);exact (fun ρ=>ρ.2=Stock.identity (Stage.stock ρ.1.2)))):a.chip u=Hom.id V:=by
  unfold chip
  rw [←a.hostAction.identity]
  congr 1
  (revert e;refine (askFast (adFast (adFast start p) u) _).use ?_;rintro ⟨⟨_,p⟩,u⟩ e);exact e
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma chip_mul (e:(by refine (pred (adFast (adFast (adFast (adFast start p) u) v) w) ?_);exact (fun ρ=>Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2∧Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2∧ρ.2=Stock.mul (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2))) :
    a.chip w=(a.chip u).comp (a.chip v):=by
  unfold chip
  rw [←a.hostAction.mul]
  · congr 1
    (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) u) v) w) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,u⟩,v⟩,w⟩ e);exact e.2.2
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) u) v) w) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,u⟩,v⟩,w⟩ e);exact e.1
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) u) v) w) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,u⟩,v⟩,w⟩ e);exact e.2.1
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma chip_add (e:(by refine (pred (adFast (adFast (adFast (adFast start p) u) v) w) ?_);exact (fun ρ=>Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2∧Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2∧Scalar (Stage.stock ρ.1.1.1.2) ρ.2∧ρ.2=ρ.1.1.2+ρ.1.2))) :
    a.chip w=a.chip u+a.chip v:=by
  unfold chip
  rw [←a.hostAction.scalarAdd]
  · congr 1
    (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) u) v) w) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,u⟩,v⟩,w⟩ e);exact e.2.2.2
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) u) v) w) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,u⟩,v⟩,w⟩ e);exact e.1
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) u) v) w) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,u⟩,v⟩,w⟩ e);exact e.2.1
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) u) v) w) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,u⟩,v⟩,w⟩ e);exact e.2.2.2 ▸ e.2.2.1
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma chip_zero (e:(by refine (pred (adFast (adFast start p) u) ?_);exact (fun ρ=>ρ.2=0))):a.chip u=0:=by
  apply (add_eq_left (a:=a.chip u)).mp
  symm
  apply a.chip_add
  (revert e;refine (askFast (adFast (adFast start p) u) _).use ?_;rintro ⟨⟨_,p⟩,u⟩ e)
  rw [e]
  simp [Scalar.zero]
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma play_add (e:(by refine (pred (adFast (adFast (adFast (adFast start p) f) g) h) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2∧Gate (Stage.stock ρ.1.1.1.2) ρ.1.2∧Gate (Stage.stock ρ.1.1.1.2) ρ.2∧ρ.2=ρ.1.1.2+ρ.1.2))) :
    a.play h=a.play f+a.play g:=by
  unfold play
  rw [←a.hostAction.gateAdd]
  · congr 1
    (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) f) g) h) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,g⟩,h⟩ e);exact e.2.2.2
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) f) g) h) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,g⟩,h⟩ e);exact e.1
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) f) g) h) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,g⟩,h⟩ e);exact e.2.1
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) f) g) h) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,g⟩,h⟩ e);exact e.2.2.2 ▸ e.2.2.1
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma play_zero (e:(by refine (pred (adFast (adFast start p) f) ?_);exact (fun ρ=>ρ.2=0))):a.play f=0:=by
  apply (add_eq_left (a:=a.play f)).mp
  symm
  apply a.play_add
  (revert e;refine (askFast (adFast (adFast start p) f) _).use ?_;rintro ⟨⟨_,p⟩,f⟩ e)
  rw [e]
  simp [Gate.zero]
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma post (e:(by refine (pred (adFast (adFast (adFast (adFast start p) f) u) g) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2∧Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2∧ρ.2=Stock.post (Stage.stock ρ.1.1.1.2) ρ.1.2 ρ.1.1.2))) :
    a.play g=(a.chip u).comp (a.play f):=by
  unfold play chip
  rw [←a.hostAction.post]
  · congr 1
    (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) f) u) g) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,u⟩,g⟩ e);exact e.2.2
  all_goals (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) f) u) g) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,u⟩,g⟩ e);first | exact e.1 | exact e.2.1
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma pre (e:(by refine (pred (adFast (adFast (adFast (adFast start p) f) u) g) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2∧Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2∧ρ.2=Stock.pre (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2))) :
    a.play g=(a.play f).comp (a.chip u):=by
  unfold play chip
  rw [←a.hostAction.pre]
  · congr 1
    (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) f) u) g) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,u⟩,g⟩ e);exact e.2.2
  all_goals (revert e;refine (askFast (adFast (adFast (adFast (adFast start p) f) u) g) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,f⟩,u⟩,g⟩ e);first | exact e.1 | exact e.2.1
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma silent (e:(by refine (pred (adFast (adFast start p) g) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.2) ρ.2∧Missing (Stage.e ρ.1.2) (Stage.stock ρ.1.2) ρ.2))):a.play g=0:=by
  unfold play
  apply a.hostAction.missing
  · (revert e;refine (askFast (adFast (adFast start p) g) _).use ?_;rintro ⟨⟨_,p⟩,g⟩ e);exact e.1
  · (revert e;refine (askFast (adFast (adFast start p) g) _).use ?_;rintro ⟨⟨_,p⟩,g⟩ e);exact e.2
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma square {k:GatesH p}
    (e:(by refine (pred (adFast (adFast (adFast (adFast (adFast start p) f) g) h) k) ?_);exact (fun ρ=>Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2∧Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2∧Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.2∧Gate (Stage.stock ρ.1.1.1.1.2) ρ.2∧Square (Stage.e ρ.1.1.1.1.2) (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2))) :
    (a.play f).comp (a.play g)=(a.play h).comp (a.play k):=by
  unfold play
  apply a.hostAction.square
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) g) h) k) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,g⟩,h⟩,k⟩ e);exact e.1
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) g) h) k) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,g⟩,h⟩,k⟩ e);exact e.2.1
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) g) h) k) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,g⟩,h⟩,k⟩ e);exact e.2.2.1
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) g) h) k) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,g⟩,h⟩,k⟩ e);exact e.2.2.2.1
  · (revert e;refine (askFast (adFast (adFast (adFast (adFast (adFast start p) f) g) h) k) _).use ?_;rintro ⟨⟨⟨⟨⟨_,p⟩,f⟩,g⟩,h⟩,k⟩ e);exact e.2.2.2.2
end Console
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing NSA.Lift
open scoped Classical
variable {G:Scale} {kx:Sig G} {C:HX G kx}
namespace Console
variable {p:(fixed Stage)} {V:C.Obj} (a:Console p V)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
def proj (P:Window p):=a.chip (by refine (imFast (adFast (adFast start p) P) _).pick ?_;exact (fun ρ=>diag ρ.2))
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
def view (P:Window p):=(a.proj P).range
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma legal_proj:Legal a.proj:=by unfold proj;exact fun I=>plot_fun fun J r x a_1=>Plot.app (legal_chip a J) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×Stage)×Scope ρ.2) (fun ρ=>ChipScalar ρ.1.2) (fun ρ=>diag ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Stage) (fun ρ=>Scope ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ=>Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma legal_view:Legal a.view:=by unfold view;exact fun I=>plot_fun fun J r x a_1=>Plot.app (Plot.app (Plot.app (Hom.legal_range J) (legal_auto V J)) (legal_auto V J)) (Plot.app (legal_proj a J) ‹Plot x›)
variable {P Q R:Window p} {x:V.El ⊤}
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma proj_top (h:(by refine (pred (adFast (adFast start p) P) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.2),ρ.2 i))):a.proj P = .id V :=
  a.chip_identity (by (revert h;refine (askFast (adFast (adFast start p) P) _).use ?_;rintro ⟨⟨_,p⟩,P⟩ h);exact diag.identity _ h)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma proj_bot (h:(by refine (pred (adFast (adFast start p) P) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.2), ¬ρ.2 i))):a.proj P=0 :=
  a.chip_zero (by (revert h;refine (askFast (adFast (adFast start p) P) _).use ?_;rintro ⟨⟨_,p⟩,P⟩ h);exact diag.zero _ h)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma proj_mul (h:(by refine (pred (adFast (adFast (adFast (adFast start p) R) P) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.1.2),ρ.1.1.2 i↔ρ.1.2 i∧ρ.2 i))) :
    a.proj R=(a.proj P).comp (a.proj Q):=by
  apply a.chip_mul
  (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) R) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,R⟩,P⟩,Q⟩ h)
  exact ⟨diag.scalar _,diag.scalar _,(diag.mul h).symm⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma proj_add (h:(by refine (pred (adFast (adFast (adFast (adFast start p) R) P) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.1.2),ρ.1.1.2 i↔ρ.1.2 i∨ρ.2 i))) (d:(by refine (pred (adFast (adFast (adFast start p) P) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.2),ρ.1.2 i → ¬ρ.2 i))) :
    a.proj R=a.proj P+a.proj Q:=by
  apply a.chip_add
  (revert h d;refine (askFast (adFast (adFast (adFast (adFast start p) R) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,R⟩,P⟩,Q⟩ h d)
  exact ⟨diag.scalar _,diag.scalar _,diag.scalar _,diag.add h d⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
@[simp] theorem proj_proj (P:Window p) (x:V.El ⊤) :
    a.proj P (a.proj P x)=a.proj P x :=
  (Hom.comp_apply ..).symm.trans (Hom.congr (a.proj_mul (by (refine (askFast (adFast (adFast start p) P) _).use ?_;rintro ⟨⟨_,p⟩,P⟩);simp)).symm x)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma proj_mem (P) (x:V.El ⊤):((a.view P).contains (a.proj P x)):=Hom.apply_mem_range ..
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma mem_view:((a.view P).contains x)↔a.proj P x=x:=by
  rw [view,Hom.mem_range]
  constructor
  · rintro ⟨y,rfl⟩;simp
  · exact fun h=>⟨x,h⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma view_top (h:(by refine (pred (adFast (adFast start p) P) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.2),ρ.2 i))):a.view P = ⊤ := by
  apply Sub.ext;intro x;simp [a.mem_view,a.proj_top h]
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma view_bot (h:(by refine (pred (adFast (adFast start p) P) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.2), ¬ρ.2 i))):a.view P = ⊥ := by
  apply Sub.ext;intro x;simp [a.mem_view,a.proj_bot h,eq_comm]
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma view_mono (h:(by refine (pred (adFast (adFast (adFast start p) P) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.2),ρ.1.2 i→ρ.2 i))):a.view P≤a.view Q:=by
  have f:a.proj P=(a.proj Q).comp (a.proj P):=by
    apply a.proj_mul
    (revert h;refine (askFast (adFast (adFast (adFast start p) P) Q) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,Q⟩ h)
    exact fun i=>⟨fun p=>⟨h i p,p⟩,And.right⟩
  rw [Sub.le_iff]
  intro x hx
  replace hx:=a.mem_view.mp hx
  exact a.mem_view.mpr (by simpa [hx] using Hom.congr f.symm x)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma view_inf (h:(by refine (pred (adFast (adFast (adFast (adFast start p) R) P) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.1.2),ρ.1.1.2 i↔ρ.1.2 i∧ρ.2 i))):a.view R=a.view P⊓a.view Q:=by
  apply le_antisymm
  · exact le_inf
      (a.view_mono (by (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) R) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,R⟩,P⟩,Q⟩ h);exact fun i g=>((h i).mp g).1))
      (a.view_mono (by (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) R) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,R⟩,P⟩,Q⟩ h);exact fun i g=>((h i).mp g).2))
  · rw [Sub.le_iff]
    simp only [Sub.mem_inf,a.mem_view,a.proj_mul h,Hom.comp_apply]
    rintro x ⟨hx,g⟩
    rw [g,hx]
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma view_sup (h:(by refine (pred (adFast (adFast (adFast (adFast start p) R) P) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.1.2),ρ.1.1.2 i↔ρ.1.2 i∨ρ.2 i))):a.view R=a.view P⊔a.view Q:=by
  refine le_antisymm ?_ (sup_le
    (a.view_mono (by (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) R) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,R⟩,P⟩,Q⟩ h);exact fun i g=>(h i).mpr (.inl g)))
    (a.view_mono (by (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) R) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,R⟩,P⟩,Q⟩ h);exact fun i g=>(h i).mpr (.inr g))))
  let U:Window p:=(by refine (imFast (adFast (adFast (adFast start p) Q) P) _).pick ?_;exact (fun ρ i=>ρ.1.2 i ∧ ¬ρ.2 i))
  have e:a.proj R=a.proj P+a.proj U:=by
    apply a.proj_add <;> unfold U <;> (revert h;refine (askFast (adFast (adFast (adFast (adFast start p) R) P) Q) _).use ?_;rintro ⟨⟨⟨⟨_,p⟩,R⟩,P⟩,Q⟩ h)
    · intro i;rw [h];tauto
    · tauto
  have l:a.view U≤a.view Q:=a.view_mono (by unfold U;(refine (askFast (adFast (adFast (adFast start p) Q) P) _).use ?_;rintro ⟨⟨⟨_,p⟩,Q⟩,P⟩);exact fun _=>And.left)
  rw [Sub.le_iff]
  intro x hx
  rw [←a.mem_view.mp hx,e,Hom.add_apply,Sub.mem_sup]
  exact ⟨_,a.proj_mem P x,_,Sub.le_iff.mp l (a.proj_mem U x),rfl⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma view_disj (h:(by refine (pred (adFast (adFast (adFast start p) P) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.2),ρ.1.2 i → ¬ρ.2 i))):a.view P⊓a.view Q = ⊥ := by
  rw [← a.view_inf (R:=(by refine (imFast (adFast (adFast (adFast start p) P) Q) _).pick ?_;exact (fun ρ i=>ρ.1.2 i∧ρ.2 i))) (by (refine (askFast (adFast (adFast (adFast start p) P) Q) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,Q⟩);simp)]
  exact a.view_bot (by (revert h;refine (askFast (adFast (adFast (adFast start p) P) Q) _).use ?_;rintro ⟨⟨⟨_,p⟩,P⟩,Q⟩ h);tauto)
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma dim_add (h:(by refine (pred (adFast (adFast (adFast (adFast start p) R) P) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.1.2),ρ.1.1.2 i↔ρ.1.2 i∨ρ.2 i))) (d:(by refine (pred (adFast (adFast (adFast start p) P) Q) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.2),ρ.1.2 i → ¬ρ.2 i))) :
    (a.view R).dim=(a.view P).dim+(a.view Q).dim:=by
  rw [a.view_sup h, ← Sub.dim_inf_add_sup,a.view_disj d,Sub.dim_bot,zero_add]
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma view_not (h:(by refine (pred (adFast (adFast (adFast start p) Q) P) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.2),ρ.1.2 i ↔ ¬ρ.2 i))):a.view Q=(a.proj P).ker:=by
  have e:a.proj P+a.proj Q=Hom.id V:=by
    rw [← a.proj_add (R:=(by refine (imFast (adFast start p) _).pick ?_;exact (fun ρ x=>True)))
      (by (revert h;refine (askFast (adFast (adFast (adFast start p) Q) P) _).use ?_;rintro ⟨⟨⟨_,p⟩,Q⟩,P⟩ h);intro i;rw [h];tauto)
      (by (revert h;refine (askFast (adFast (adFast (adFast start p) Q) P) _).use ?_;rintro ⟨⟨⟨_,p⟩,Q⟩,P⟩ h);intro i;rw [h];tauto)]
    exact a.proj_top (by (refine (askFast (adFast start p) _).use ?_;rintro ⟨_,p⟩);simp)
  apply Sub.ext;intro x
  have g:a.proj P x+a.proj Q x=x:=by simpa using Hom.congr e x
  rw [a.mem_view,Hom.mem_ker]
  exact ⟨fun k=>add_eq_right.mp (by simpa only [k] using g),fun k=>by simpa [k] using g⟩
set_option maxHeartbeats 360000 in
set_option maxRecDepth 4096 in
lemma mem_not (h:(by refine (pred (adFast (adFast (adFast start p) Q) P) ?_);exact (fun ρ=>∀ (i:Slot ρ.1.1.2),ρ.1.2 i ↔ ¬ρ.2 i))):((a.view Q).contains x)↔a.proj P x=0:=by
  rw [a.view_not h,Hom.mem_ker]
end Console
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq
variable {I:NSA.Obj.{0}} [HFinite I]
lemma slackAboveQ {i:ℕ} (h:i≤509999999) (j:ℕ) :
    Much (QS i).v 1 (Slack j) :=
  (Q_Slack_gap _).shrink ((QS_cmp _).1.expand ((Grow.of_nonneg_le (Q_pos _).le
    (Q_strictMono.monotone h)).trans (Grow.selfBound _)))
lemma lowSlack {i:ℕ} (h:i≤509999999) (j:ℕ):QS i≤SlackS j :=
  (Grow.of_nonneg_le (QS i).v_pos.le
    ((slackAboveQ h j).scale_le (Slack_positive _))).trans (SlackS_cmp _).2
lemma cloudBound {i:ℕ} (h:0 < i) (u:(hcard I:fixed ℝ)≤Cloud i):Testable I :=
  Scale.testable_of_bound (u.trans (Much.scale_le (Cloud_below h) horizon_inf.1))
lemma log2Mod (G:Scale):G.Mod (hlog 2) :=
  Grow.of_nonneg_le (by linarith only [hlog_two]) hlog_two.2
lemma laneTest (small:accuracy.Mod (hcard I)):Testable (Lane I lanes):=by
  have i:HFinite I:=inferInstance
  have h:(hcard (Lane I lanes):(fixed ℝ))
      = hexp (lanes*((hcard I+(1:(fixed ℝ)))*hlog 2)):=by
    (revert i;refine (ask (ad (ad start I) lanes) _).use ?_;rintro ⟨⟨_,I⟩,lanes⟩ i)
    rw [Real.exp_nat_mul,add_mul,Real.exp_add,one_mul,
      Real.exp_nat_mul,Real.exp_log (by norm_num)]
    simp [Nat.card_fun]
  have b:(hcard (Lane I lanes):(fixed ℝ))≤Cloud 689000000:=by
    rw [h];unfold Cloud
    have m:∀ x y,x≤y→hexp x≤hexp y:=by
      intro x y h
      obtain ⟨j,X,Y,hx,hy⟩:=pair_rep_hy x y
      exact (ple (Lift.rep_map Real.exp hx) (Lift.rep_map Real.exp hy)).mpr
        (((ple hx hy).mp h).mono fun _ e=>Real.exp_le_exp.mpr e)
    apply m
    have e:(SlackS 690000000).Mod (hcard I) :=
      small.mono (lowSlack (by decide:503000000≤509999999) _)
    have z:=(e.add (SlackS 690000000).mod_one).mul (log2Mod _)
    exact ((Slack_gap (by decide:689000000<690000000)).lt_of_mod
      (Grow.mulOne (Grow.selfBound _) (Grow.expand z (SlackS_cmp _).1)) (Slack_positive _).le).le
  exact cloudBound (by decide:0<689000000) b
end Player
end XTR
end RankCircuits
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth OAI.NumberTheory.RankCircuits.Flow Press Engine
open Classical
def Ties {α:Type*} [LE α] (x y:α):=∀ t,x<=t↔y<=t
namespace Ties
variable {α:Type*} [LE α] {x y z:α}
lemma refl (x:α):Ties x x:=λ _ => .rfl
lemma symm (h:Ties x y):Ties y x:=λt=>(h t).symm
lemma trans (h:Ties x y) (k:Ties y z):Ties x z :=
 λt=>(h t).trans (k t)
end Ties
namespace Ties
variable {α:Type*} [Preorder α] {x y:α}
lemma le (h:Ties x y):x<=y:=(h y).mpr le_rfl
lemma ge (h:Ties x y):y<=x:=h.symm.le
lemma both (h:x<=y) (k:y<=x):Ties x y :=
 λ _=>⟨λa=>k.trans a,λa=>h.trans a⟩
variable {P:Ports} {X Y:Type} {t u s r:Test P X}
lemma add (h:Ties t u) (k:Ties s r):Ties (t+s) (u+r):=by
 intro;rw [Test.add_le,Test.add_le,h _,k _]
lemma pull (h:Ties t u) (f:Y->X):Ties (t.pull f) (u.pull f) :=
 both (Test.pull_mono h.le _) (Test.pull_mono h.ge _)
lemma shift (h:Ties t u) (d):Ties (t.shift d) (u.shift d) :=
 both (Test.shift_mono h.le _) (Test.shift_mono h.ge _)
end Ties
end OAI.NumberTheory.EllipticRank.Forge
end
