import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Glaze_Column
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P065
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P066
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P067
import Mathlib.Logic.Equiv.Fintype
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits EC NSA Pas
namespace Op
variable {S:Obj.{0}} [HIdx S] {K G:Type} [Field K] [Group G]
def control (g:(Arr S (fixed G))):Op S K G :=
  (by refine (im (ad (ad (ad start S) (idxDec (I:=S))) g) _).pick ?_;exact (fun ρ => @Matrix.diagonal ρ.1.1.2 (MonoidAlgebra K G) ρ.1.2 _ (fun i=>MonoidAlgebra.single (ρ.2 i) 1)))
end Op
namespace Jets
abbrev HCoord (d:ℕ) (j:(fixed ℕ)):=(ProdObj (fixed (Grid d)) (HFin j))
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
open Classical in
scoped instance:DecidableEq Pt:=inferInstance
def twist (d:ℕ) [NeZero d] (j:(fixed ℕ)) (g:Grid d→Gate) :
    Op (HCoord d j) K Gate :=
  Op.control (by refine (im (ad start j) _).pick ?_;exact (fun ρ c=>g (c.1)))
def gates (B:Arena E u K) {M:Type} (l:Layout u M) {d:ℕ} (hd:d ∣ u.D)
    (β:M→ℤ) (q:Grid d):Gate :=
  l.shift (fun m=>β m•B.iso.symm (Grid.inc hd q))
namespace ArchKit
variable {B:Arena E u K} (J:ArchKit B)
def torOp (d:ℕ) (j:(fixed ℕ)) (t:u.Γ) :
    Op (HCoord d j) K Gate :=
  Op.ofMatrix (by refine (im (ad start j) _).pick ?_;exact (fun ρ=>J.tor d ρ.2 t))
def formalOp (d:ℕ) (j k:(fixed ℕ)) :
    Op ((ProdObj (HCoord d j) (HFin k))) K Gate :=
  Op.ofMatrix (by refine (im (ad (ad start j) k) _).pick ?_;exact (fun ρ=>J.formal d ρ.1.2 ρ.2))
def torTest (d:ℕ) [NeZero d] (j:(fixed ℕ)) (t:u.Γ) (g:Grid d→Gate) :
    Op (HCoord d j) K Gate :=
  twist d j g⁻¹*J.torOp d j t*twist d j g
def formalTest (d:ℕ) [NeZero d] (j k:(fixed ℕ)) (g:Grid d→Gate) :
    Op ((ProdObj (HCoord d j) (HFin k))) K Gate :=
  Op.inflate hpFst (twist d j g⁻¹)*J.formalOp d j k*Op.inflate hpFst (twist d j g)
end ArchKit
end Jets
open Growth
lemma SmallPort.of_std (A:Type) {n:(fixed ℕ)} (hn:(Much 2 1 ((n:(fixed ℝ)))))
    (h:∃ l:ℕ,Nat.card A=2^l):SmallPort (fixed A) n:=by
  constructor
  · refine (ask start _).use ?_;intro;exact h
  · refine ⟨1, ?_⟩
    have hle:(std (Nat.card A:ℝ):(fixed ℝ))≤n:=by (exact (Much.lt_of_mod hn ((trop_std ↑(Nat.card A)).1) (trop_hnatCast n)).le)
    revert hle;refine (ask (ad start n) _).use ?_;rintro ⟨_,n⟩ hle
    rw [pow_one]
    exact_mod_cast hle
lemma SmallPort.grid {d:ℕ} [NeZero d] {n:(fixed ℕ)} (hn:(Much 2 1 ((n:(fixed ℝ)))))
    (h:∃ l:ℕ,d=2^l):SmallPort (fixed (Grid d)) n:=by
  obtain ⟨l,rfl⟩:=h
  refine of_std _ hn ⟨l*2, ?_⟩
  rw [Nat.card_eq_fintype_card,Grid.card,pow_mul]
namespace Param
variable (u:Param)
lemma dF_dvd:u.dF ∣ u.D:=by
  rw [dF_dyadic,D_dyadic,Nat.mul_comm u.t]
  exact pow_dvd_pow _ (Nat.mul_le_mul_right _ (by decide))
lemma lvl_dvd (i:u.Index):u.lvl i ∣ u.D:=by
  cases i
  · exact u.dF_dvd
  · exact dvd_refl _
lemma lvl_dyadic (i:u.Index):∃ l:ℕ,u.lvl i=2^l:=by
  cases i
  · exact ⟨_,u.dF_dyadic⟩
  · exact ⟨_,u.D_dyadic⟩
end Param
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA Growth
def Frame.smallMenu (F:Frame):F.toPalette.Menu :=
  ⟨∅, by simp,by simp⟩
def Frame.Good (F:Frame) (w:Oracle.World) :=
  Inv.Palette.Prices F.extra F.smallMenu (F.reader.table w)
namespace Input
variable (z:Input)
def Tickets:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Frame) (fun ρ=>ρ.2.Ticket) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)))
def Needs (t:z.Tickets):Prop :=
  (readProp ((ρ:(_:PUnit.{1})×Frame)×ρ.2.Ticket) (fun ρ=>Requested ρ.1.2.book ρ.2) (push _ (fun ρ=>ρ.2.Ticket) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (t)))
def Done (t:z.Tickets) (w:Oracle.Worlds):Prop :=
  (readProp ((ρ:(_:(_:PUnit.{1})×Frame)×Oracle.World)×ρ.1.2.Ticket) (fun ρ=>Inv.Palette.Holds ρ.1.1.2.extra (ρ.1.1.2.reader.table ρ.1.2) (ρ.1.1.2.reader.fee ρ.1.2) ρ.2) (push _ (fun ρ=>ρ.1.2.Ticket) _ (push _ (fun ρ=>Oracle.World) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (w)) (t)))
def Good (w:Oracle.Worlds):Prop :=
  (readProp ((_:(_:PUnit.{1})×Frame)×Oracle.World) (fun ρ=>ρ.1.2.Good ρ.2) (push _ (fun ρ=>Oracle.World) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (w)))
def emptyTicket:z.Tickets:=(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>ρ.2.Ticket) (fun ρ=>Inv.Palette.Ticket.menu ρ.2.smallMenu) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zt (zm zk w2)))))))))
lemma good_iff (w:Oracle.Worlds) :
    z.Good w↔z.Done z.emptyTicket w:=by (suffices q7:∀ (capture:Frame) (w:Oracle.World),capture.Good w↔Inv.Palette.Holds capture.extra (capture.reader.table w) (capture.reader.fee w) (Inv.Palette.Ticket.menu capture.smallMenu) by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zx (w) (zs (Oracle.World)) (fun w3 w4=>(zb (zf (zi (zq (zm (zm zk w2) w4)) (zq (zm (zm (zm zk w2) w4) (by exact zr (zm zk w2))))) (fun w5=>(@q7 (w1 w5) (w3 w5))))))))))));intro capture w;rfl
lemma needs_empty:z.Needs z.emptyTicket:=by (suffices q7:∀ (capture:Frame),Requested capture.book (Inv.Palette.Ticket.menu capture.smallMenu) by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zf (zq (zm (zm zk w2) (by exact zr (zm zk w2)))) (fun w3=>(@q7 (w1 w3))))))))));intro capture;trivial
variable (ω:Oracle.Eye)
lemma honored {t} (ht:z.Needs t) :
    ∃ s,Oracle.Fits s ∧ ∀ w,Oracle.Good s w→z.Done t w:=by
  obtain ⟨x,h⟩:∃ x:Hy Oracle.Ticket,
      ∀ w,Oracle.Good (Oracle.oneSet x) w→z.Done t w:=by
    have wb:=z.width
    revert wb ht
    refine (askSt (adB1 (adB1 (adB1 start z.f) t) Oracle.width) _).use ?_
    rintro ⟨⟨⟨_,F⟩,t⟩,W⟩ ht wb
    obtain ⟨x,h⟩:=F.reader.honors t ht
    exact ⟨x,fun w hw=>h w (by exact_mod_cast hw.1.trans wb) (hw.2 (by simp))⟩
  exact ⟨_,Oracle.fits_singleton x,h⟩
variable {f g:Oracle.Read}
lemma optimistic_on {t} (ht:z.Needs t) (hf:Oracle.Bounded f) :
    ∃ w,z.Done t w∧(AlmostLE z.G.v (ω.eval f) (f w)):=by
  obtain ⟨s,hs,g⟩:=z.honored ht
  have hM:Much z.G.v 1 z.M :=
    z.g_size.2.1.trans_grow (Grow.of_nonneg_le z.g_size.1 z.g_size.2.2)
  have:0<z.M:=(z.g_size.1.trans z.g_size.2.2).lt_of_ne (Ne.symm hM.nonzero)
  let c:=ω.eval f - z.M⁻¹
  have:∃ w,z.Done t w∧c<f w:=by
    by_contra! b
    have u:=ω.eval_mono_on z.ready hs hf (Oracle.bounded_const c) (fun w h=>by
      rw [iconst_apply];exact b w (g w h))
    rw [Oracle.Observer.eval_const] at u
    dsimp [c] at u
    exact (sub_lt_self _ (inv_pos.mpr ‹_›)).not_ge u
  obtain ⟨w,h,j⟩:=this
  dsimp [c] at j
  exact ⟨w,h,(AlmostEq.ofTiny hM.invTiny).le.balance (by linarith only [j])⟩
lemma eval_on {t} (ht:z.Needs t)
    (hf:Oracle.Bounded f) (hg:Oracle.Bounded g)
    (h:∀ w,z.Done t w→(AlmostLE z.G.v (f w) (g w))) :
    (AlmostLE z.G.v (ω.eval f) (ω.eval g)):=by
  obtain ⟨w,d,l⟩:=z.optimistic_on ω ht (hf.sub hg)
  rw [Oracle.Observer.eval_sub,Arr.sub_apply] at l
  (apply AlmostLE.absorb l (h w d);linarith only [])
lemma optimistic (hf:Oracle.Bounded f) :
    ∃ w,z.Good w∧(AlmostLE z.G.v (ω.eval f) (f w)):=by
  obtain ⟨w,d,u⟩:=z.optimistic_on ω z.needs_empty hf
  exact ⟨_,(z.good_iff w).mpr d,u⟩
lemma pessimistic (hf:Oracle.Bounded f) :
    ∃ w,z.Good w∧(AlmostLE z.G.v (f w) (ω.eval f)):=by
  obtain ⟨w,d,u⟩:=z.optimistic ω hf.neg
  rw [Oracle.Observer.eval_neg,Arr.neg_apply] at u
  exact ⟨_,d,by (apply AlmostLE.balance u;linarith only [])⟩
lemma eval_le (hf:Oracle.Bounded f) {c}
    (h:∀ w,z.Good w→(AlmostLE z.G.v (f w) c)) :
    (AlmostLE z.G.v (ω.eval f) c):=by
  obtain ⟨w,d,u⟩:=z.optimistic ω hf
  (apply AlmostLE.absorb u (h w d);linarith only [])
lemma le_eval (hf:Oracle.Bounded f) {c}
    (h:∀ w,z.Good w→(AlmostLE z.G.v c (f w))) :
    (AlmostLE z.G.v c (ω.eval f)):=by
  obtain ⟨w,d,u⟩:=z.pessimistic ω hf
  (apply AlmostLE.absorb u (h w d);linarith only [])
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open Classical
variable {I J:NSA.Obj} {G:Scale}
scoped instance:SemilatticeSup (HFinset I) where
  le:=(· ⊆ ·)
  le_refl:=fun _ _=>id
  le_trans:=fun _ _ _ h k _ m=>k (h m)
  le_antisymm:=fun _ _ h k=>HFinset.ext fun _=>⟨fun m=>h m,fun m=>k m⟩
  sup:=(· ∪ ·)
  le_sup_left:=fun _ _ _ h=>HFinset.mem_union.mpr (.inl h)
  le_sup_right:=fun _ _ _ h=>HFinset.mem_union.mpr (.inr h)
  sup_le:=fun _ _ _ h k _ m=>(HFinset.mem_union.mp m).elim (fun n=>h n) (fun n=>k n)
private lemma nilSpliceR (i:I):i∉(∅ : HFinset I):=by
  obtain ⟨_,_,hi⟩:=exists_rep_hy I
  obtain ⟨r,_,hk⟩:=hi.exists_rep i
  have h:=hi.reidx r
  exact (tr_not _ _ (HFinset.rep_mem h (HFinset.rep_emptySet h) hk)).mpr
    (Filter.Eventually.of_forall fun _=>Finset.notMem_empty _)
scoped instance:OrderBot (HFinset I) where
  bot := ∅
  bot_le:=fun _ i m=>(nilSpliceR i m).elim
@[simp] theorem mem_sup {i:I} {A B:HFinset I} :
    i∈A⊔B↔i∈A∨i∈B:=HFinset.mem_union
@[simp] theorem notMem_bot {i:I}:i∉(⊥ : HFinset I):=nilSpliceR i
lemma only_iff {i:I} {A:HFinset I}:{i}≤A↔i∈A:=by
  refine ⟨fun h=>h (HFinset.mem_singleton.mpr rfl),?_⟩
  intro h k hk
  exact (HFinset.mem_singleton.mp hk).symm ▸ h
def splice (s:HFinset I) (f:(Arr I (HFinset J))):HFinset J:=(Prog.read ((ρ:(ρ:(_:(_:PUnit.{1})×Type _)×Type _)×Finset ρ.1.2)×(ρ.1.1.2→Finset ρ.1.2)) (fun ρ=>Finset ρ.1.1.2) (fun ρ=>ρ.1.2.biUnion ρ.2) (push _ (fun ρ=>ρ.1.1.2→Finset ρ.1.2) _ (push _ (fun ρ=>Finset ρ.1.2) _ (push _ (fun ρ=>Type _) _ (push _ (fun ρ=>Type _) _ Prog.empty (I)) (J)) (s)) (f)) _ (zc (fun w0=>(zx (I) (zs (Type _)) (fun w1 w2=>(zd (s) (rep_hFinset w2) (fun w3 w4 w5=>(zx (J) (zs (Type _)) (fun w6 w7=>(zd (f) (rep_arr (w2.reidx w3) (rep_hFinset w7)) (fun w8 w9 w10=>(zb (zg (zm (zm (zm (zm zk ((w2.reidx w3).reidx w8)) (w7.reidx w8)) (w5.reidx w8)) w10) (rep_hFinset (w7.reidx w8)))))))))))))))
@[simp] theorem mem_splice {s:HFinset I} {f:(Arr I (HFinset J))} {j} :
    j∈splice s f ↔ ∃ i∈s,j∈f i:=by (suffices q7:∀ {J:Type _} {I:Type _} {s:Finset I} {f:I→Finset J} {j:J},j∈s.biUnion f ↔ ∃ i∈s,j∈f i by exact (zc (fun w0=>(zx (J) (zs (Type _)) (fun w1 w2=>(zx (I) (zs (Type _)) (fun w3 w4=>(zd (s) (rep_hFinset w4) (fun w5 w6 w7=>(zd (f) (rep_arr (w4.reidx w5) (rep_hFinset (w2.reidx w5))) (fun w8 w9 w10=>(zd (j) ((w2.reidx w5).reidx w8) (fun w11 w12 w13=>(zb (zf (zi (zq (zm (zm (zm zk (((w2.reidx w5).reidx w8).reidx w11)) (by exact zr (zm (zm (zm (zm zk (((w4.reidx w5).reidx w8).reidx w11)) (((w2.reidx w5).reidx w8).reidx w11)) ((w7.reidx w8).reidx w11)) (w10.reidx w11)))) w13)) (zw (((w4.reidx w5).reidx w8).reidx w11) (fun w14 w15 w16 w17=>(za (zq (zm (zm (zm zk ((((w4.reidx w5).reidx w8).reidx w11).reidx w15)) (((w7.reidx w8).reidx w11).reidx w15)) w17)) (zq (zm (zm (zm zk ((((w2.reidx w5).reidx w8).reidx w11).reidx w15)) (rep_ieval ((((w4.reidx w5).reidx w8).reidx w11).reidx w15) (rep_hFinset ((((w2.reidx w5).reidx w8).reidx w11).reidx w15)) ((w10.reidx w11).reidx w15) w17)) (w13.reidx w15))))))) (fun w14=>(@q7 ((fun i=>(fun i=>w1 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>(fun i=>w3 (w5.run i)) (w8.run i)) (w11.run w14)) ((fun i=>w6 (w8.run i)) (w11.run w14)) (w9 (w11.run w14)) (w12 w14))))))))))))))))));intro J I s f j;simp
lemma light_of_card {A:HFinset I} {B:HFinset J}
    (hb:G.Light B) (h:HFinset.card A≤HFinset.card B):G.Light A:=by
  have:(HFinset.card A:(fixed ℝ))≤HFinset.card B:=(hnatCast_le (α:=ℝ)).mpr h
  exact ⟨by (exact Grow.boundedBy Scale.Light.bound (trop_hnatCast (HFinset.card A)) this)⟩
lemma light_mono {A B:HFinset I}
    (hb:G.Light B) (h:A≤B):G.Light A:=Scale.light_of_subset h
lemma light_sup {A B:HFinset I}
    (ha:G.Light A) (hb:G.Light B):G.Light (A⊔B) :=
  inferInstanceAs (G.Light (A ∪ B))
lemma light_bot:G.Light (⊥ : HFinset I):=inferInstanceAs (G.Light (∅ : HFinset I))
lemma light_splice {s:HFinset I} {f:(Arr I (HFinset J))}
    (h:G.Light s) (k:∀ i∈s,G.Light (f i)):G.Light (splice s f):=by
  let b (i):=(HFinset.card (f i):(fixed ℝ))
  have:=G.count_slim s
  have modBound:G.Mod (hsumOn s b) :=
    heval_mod _ (legal_fun fun P x hx=>Lift.plot_map (fun n:ℕ=>(n:ℝ))
      (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
        (legal_auto _ P) (Plot.app (legal_ieval_const f P) hx))))
      (by rw [HMeasure.supp_count];exact fun i m=>(k i m).bound)
  have:(HFinset.card (splice s f):(fixed ℝ))≤hsumOn s b:=by
    unfold b
    (suffices q7:∀ {J:Type _} {I:Type _} {s:Finset I} {f:I→Finset J},((s.biUnion f).card:ℝ)≤(FMeasure.count s).eval fun (i:I) => ↑(f i).card by exact (zc (fun w0=>(zx (J) (zs (Type _)) (fun w1 w2=>(zx (I) (zs (Type _)) (fun w3 w4=>(zd (s) (rep_hFinset w4) (fun w5 w6 w7=>(zd (f) (rep_arr (w4.reidx w5) (rep_hFinset (w2.reidx w5))) (fun w8 w9 w10=>(zb (zf (ple (phnat (by exact zr (zm (zm zk ((w2.reidx w5).reidx w8)) (by exact zr (zm (zm (zm (zm zk ((w4.reidx w5).reidx w8)) ((w2.reidx w5).reidx w8)) (w7.reidx w8)) w10))))) (by exact zr (zm (zm (zm zk ((w4.reidx w5).reidx w8)) (by exact zr (zm (zm zk ((w4.reidx w5).reidx w8)) (w7.reidx w8)))) (opackOn_rep I (fixed ℝ) (fun i=>(HFinset.card (f i):fixed ℝ)) _ _ (fun i x=>((w9 i x).card:ℝ)) ((w4.reidx w5).reidx w8) (rep_std _ ℝ) (fun x r y hx=>phnat (HFinset.rep_card (((w2.reidx w5).reidx w8).reidx r) (rep_ieval (((w4.reidx w5).reidx w8).reidx r) (rep_hFinset (((w2.reidx w5).reidx w8).reidx r)) (w10.reidx r) hx))) _)))) (fun w11=>(@q7 ((fun i=>w1 (w5.run i)) (w8.run w11)) ((fun i=>w3 (w5.run i)) (w8.run w11)) (w6 (w8.run w11)) (w9 w11))))))))))))))));intro J I s f
    rw [FMeasure.eval_count]
    exact_mod_cast Finset.card_biUnion_le
  exact ⟨Scale.Mod.of_between modBound (trop_hnatCast _) this⟩
def gather (f:(Arr I (HFinset J))):HFinset J :=
  if v:HFinite I then splice (HFinset.univ I) f else ∅
lemma gather_splice [h:HFinite I] (f:(Arr I (HFinset J))) :
    gather f=splice (HFinset.univ I) f:=by simp only [gather,dif_pos h]
lemma mem_gather (h:HFinite I) {f:(Arr I (HFinset J))} {j} :
    j∈gather f ↔ ∃ i,j∈f i:=by rw [gather_splice];simp
lemma light_gather [G.Small I] {f:(Arr I (HFinset J))} (h:∀ i,G.Light (f i)) :
    G.Light (gather f):=by
  have:=G.small_hFinite I
  rw [gather_splice]
  exact light_splice inferInstance (fun i _=>h i)
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS.Photon
open OAI.NumberTheory.RankCircuits EC
variable {d m D:ℕ}
structure Orbit (h:m ∣ D) (x:TapeBits→Grid D):Prop where
  loc:Local x
  move (q:Grid m):∃ g:Gate, ∀ w,x (g w)=x w+Grid.inc h q
lemma Orbit.mono {h:d ∣ D} {x:TapeBits→Grid D} (hx:Orbit h x) (g:m ∣ d) :
    Orbit (g.trans h) x :=
  ⟨hx.loc,fun q=>hx.move (Grid.inc g q)⟩
lemma autoGrid (e:Pt ≃+ Pt) (x:Grid D):e x∈grid D:=by
  rw [mem_grid, ← map_nsmul,Grid.val_killed,map_zero]
def project (e:Pt ≃+ Pt):Grid D ≃+ Grid D where
  toFun x:=⟨e x,autoGrid e x⟩
  invFun x:=⟨e.symm x,autoGrid e.symm x⟩
  left_inv x:=Subtype.ext (e.symm_apply_apply x)
  right_inv x:=Subtype.ext (e.apply_symm_apply x)
  map_add' x y:=Subtype.ext (e.map_add x y)
lemma project_val (e:Pt ≃+ Pt) (x:Grid D) :
    (project e x:Pt)=e x:=rfl
lemma project_inc (e:Pt ≃+ Pt) (h:m ∣ D) (x:Grid m) :
    project e (Grid.inc h x)=Grid.inc h (project e x):=rfl
lemma Orbit.projected {h:m ∣ D} {x:TapeBits→Grid D} (hx:Orbit h x) (e:Pt ≃+ Pt) :
    Orbit h (fun w=>project e (x w)) where
  loc:=by
    obtain ⟨I,hI⟩:=hx.loc
    exact ⟨I,fun _ _ hxy=>congrArg (project e) (hI hxy)⟩
  move q:=by
    obtain ⟨q,rfl⟩:=(project e).surjective q
    obtain ⟨g,hg⟩:=hx.move q
    exact ⟨g,fun w=>by rw [hg,map_add,project_inc]⟩
structure Pattern (hd:d ∣ D) (hm:m ∣ D) where
  start:TapeBits→Grid D
  b:TapeBits→ℤ
  gate:Grid d→Gate
  orbit (z:Grid D):Orbit hm (fun w=>start w+b w•z)
  action (q:Grid d) (w:TapeBits) :
    start ((gate q)⁻¹ w)=start w+b w•Grid.inc hd q
  keep (q:Grid d) (w:TapeBits) :
    b ((gate q)⁻¹ w)=b w
namespace Pattern
variable {hd:d ∣ D} {hm:m ∣ D} (p:Pattern hd hm)
def pos (z:Grid D) (w:TapeBits):Grid D :=
  p.start w+p.b w•z
lemma pos_zero:p.pos 0=p.start:=by funext;simp [pos]
lemma gate_pos (z:Grid D) (q:Grid d) (w:TapeBits) :
    p.pos z ((p.gate q)⁻¹ w)=p.pos (Grid.inc hd q+z) w:=by
  rw [pos,pos,p.action,p.keep,smul_add,add_assoc]
lemma start_orbit:Orbit hm p.start:=by
  rw [← pos_zero]
  exact p.orbit 0
lemma pos_dist (e:Pt ≃+ Pt) (z z':Grid D) (w:TapeBits) :
    dist (project e (p.pos z w):Pt) (project e (p.pos z' w):Pt) ≤
      |(p.b w:ℝ)| * dist (e z) (e z'):=by
  simp only [pos,project_val,AddSubgroup.coe_add,AddSubgroup.coe_zsmul,map_add,map_zsmul,
    dist_add_left]
  rw [dist_eq_norm,dist_eq_norm, ← smul_sub]
  exact norm_zsmul_le ..
end Pattern
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
variable (B:Arena E u K) {M:Type} (l:Layout u M)
def center (w:TapeBits):Grid u.D:=B.iso (l.y w)
def offsetPos (z:M→Grid u.D) (w:TapeBits):Grid u.D :=
  center B l w+z (l.mark w)
lemma offset_orbit (z:M→Grid u.D) :
    Orbit (dvd_refl u.D) (offsetPos B l z) where
  loc:=by
    refine ⟨l.bits,fun x y h => ?_⟩
    have hy:l.y x=l.y y:=l.y.dep (fun i hi=>h i (Finset.mem_union_left _ hi))
    have hm:l.mark x=l.mark y:=l.mark.dep (fun i hi=>h i (Finset.mem_union_right _ hi))
    simp [offsetPos,center,hy,hm]
  move q:=by
    refine ⟨(l.shift (fun _=>B.iso.symm q))⁻¹,fun w => ?_⟩
    change _=offsetPos B l z w+q
    simp [offsetPos,center,add_right_comm]
lemma center_orbit:Orbit (dvd_refl u.D) (center B l):=by
  have e:offsetPos B l 0=center B l:=by funext;simp [offsetPos]
  rw [← e]
  exact offset_orbit ..
lemma center_shift (f:M→u.Γ) (w:TapeBits) :
    center B l ((l.shift f)⁻¹ w)=offsetPos B l (fun m=>B.iso (f m)) w:=by
  rw [center,offsetPos,center,l.y_inv_shift,map_add]
def layoutPattern (hd:d ∣ u.D) (β:M→ℤ) :
    Pattern hd (dvd_refl u.D) where
  start:=center B l
  b w:=β (l.mark w)
  gate:=Jets.gates B l hd β
  orbit z:=offset_orbit B l (fun m=>β m•z)
  action q w:=by
    simp [Jets.gates,center_shift,offsetPos, -zsmul_eq_mul]
  keep q w:=by simp [Jets.gates]
lemma layout_pos (hd:d ∣ u.D) (β:M→ℤ) (t:u.Γ) (w:TapeBits) :
    (layoutPattern B l hd β).pos (B.iso t) w =
      center B l ((l.shift (fun m=>β m•t))⁻¹ w):=by
  simp [Pattern.pos,layoutPattern,center_shift,offsetPos, -zsmul_eq_mul]
end OAI.NumberTheory.RFS.Photon
end
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
namespace Input
variable (z:Input)
def shapes:NSA.Obj.{1}:=(readType ((_:PUnit.{1})×Frame) (fun ρ=>Shape ρ.2.g) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)))
def vol (a:z.shapes):(fixed ℝ):=(Prog.read ((ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g) (fun ρ=>ℝ) (fun ρ=>ρ.2.vol) (push _ (fun ρ=>Shape ρ.2.g) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (a)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zg (zm (zm zk (w2.reidx w3)) w5) (zs (ℝ)))))))))))
def Active (a:z.shapes):Prop:=z.G.Mod (z.vol a)
abbrev Reg:={a:z.shapes // z.Active a}
def Map (a b:z.Reg):NSA.Obj.{0} :=
  (readType ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (fun ρ=>ρ.1.2.Hom ρ.2) (push _ (fun ρ=>Shape ρ.1.2.g) _ (push _ (fun ρ=>Shape ρ.2.g) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (a.1)) (b.1)))
def sz (a:z.Reg):=z.vol a
lemma sz_mod (a:z.Reg):0≤z.sz a∧z.G.Mod (z.sz a) :=
  ⟨by (suffices q7:∀ (capture:Frame) (capture_1:Shape capture.g),0≤capture_1.vol by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zb (zf (ple (zs (0)) (by exact zr (zm (zm zk (w2.reidx w3)) w5))) (fun w6=>(@q7 (w1 (w3.run w6)) (w4 w6))))))))))));intro capture capture;exact Shape.vol_nonneg _,a.property⟩
section
variable (a b:z.Reg)
instance:Zero (z.Map a b):=⟨(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (fun ρ=>ρ.1.2.Hom ρ.2) (fun ρ=>0) (push _ (fun ρ=>Shape ρ.1.2.g) _ (push _ (fun ρ=>Shape ρ.2.g) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (a.1)) (b.1)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)))))))))))))⟩
instance:Add (z.Map a b):=⟨fun x y=>(Prog.read ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2) (fun ρ=>ρ.1.1.1.2.Hom ρ.1.1.2) (fun ρ=>ρ.1.2+ρ.2) (push _ (fun ρ=>ρ.1.1.2.Hom ρ.1.2) _ (push _ (fun ρ=>ρ.1.2.Hom ρ.2) _ (push _ (fun ρ=>Shape ρ.1.2.g) _ (push _ (fun ρ=>Shape ρ.2.g) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (a.1)) (b.1)) (x)) (y)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11=>(zd (y) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))) (fun w12 w13 w14=>(zb (zg (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)) (w11.reidx w12)) w14) (zt (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12))))))))))))))))))⟩
instance:Neg (z.Map a b):=⟨fun x=>(Prog.read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2) (fun ρ=>ρ.1.1.2.Hom ρ.1.2) (fun ρ => -ρ.2) (push _ (fun ρ=>ρ.1.2.Hom ρ.2) _ (push _ (fun ρ=>Shape ρ.1.2.g) _ (push _ (fun ρ=>Shape ρ.2.g) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (a.1)) (b.1)) (x)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11=>(zb (zg (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9)) w11) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))))))))))))))))⟩
instance:Sub (z.Map a b):=⟨fun x y=>(Prog.read ((ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g)×ρ.1.2.Hom ρ.2)×ρ.1.1.2.Hom ρ.1.2) (fun ρ=>ρ.1.1.1.2.Hom ρ.1.1.2) (fun ρ=>ρ.1.2 - ρ.2) (push _ (fun ρ=>ρ.1.1.2.Hom ρ.1.2) _ (push _ (fun ρ=>ρ.1.2.Hom ρ.2) _ (push _ (fun ρ=>Shape ρ.1.2.g) _ (push _ (fun ρ=>Shape ρ.2.g) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (a.1)) (b.1)) (x)) (y)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zd (x) (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11=>(zd (y) (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w9)) ((w5.reidx w6).reidx w9)) (w8.reidx w9))) (fun w12 w13 w14=>(zb (zg (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12)) (w11.reidx w12)) w14) (zt (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w9).reidx w12)) (((w5.reidx w6).reidx w9).reidx w12)) ((w8.reidx w9).reidx w12))))))))))))))))))⟩
private lemma repMapR {j:Stage} {F:Sample→Frame}
    {A B:∀ i,Shape (F i).g} (hF:Rep j z.f F) (hA:Rep j a.val A) (hB:Rep j b.val B) :
    Rep j (z.Map a b) (fun i=>(A i).Hom (B i)):=by
  exact zt (zm (zm (zm zk hF) hA) hB)
private lemma repAddR {j:Stage} {F:Sample→Frame}
    {A B:∀ i,Shape (F i).g} (hF:Rep j z.f F) (hA:Rep j a.val A) (hB:Rep j b.val B)
    {x y:z.Map a b} {X Y:∀ i,(A i).Hom (B i)} (hx:Rep j x X) (hy:Rep j y Y) :
    Rep j (x+y) (fun i=>X i+Y i):=by
  exact zr (zm (zm (zm (zm (zm zk hF) hA) hB) hx) hy)
private lemma mapAssocR (x y w:z.Map a b):x+y+w=x+(y+w):=by
  obtain ⟨j,F,hF⟩:=exists_rep_hy z.f
  have hs:Rep j z.shapes (fun i=>Shape (F i).g):=zt (zm zk hF)
  obtain ⟨r,A,hA⟩:=hs.exists_rep a.val
  obtain ⟨s,B,hB⟩:=(hs.reidx r).exists_rep b.val
  have ht:=repMapR z a b ((hF.reidx r).reidx s) (hA.reidx s) hB
  obtain ⟨u,X,hX⟩:=ht.exists_rep x
  obtain ⟨v,Y,hY⟩:=(ht.reidx u).exists_rep y
  obtain ⟨t,W,hW⟩:=((ht.reidx u).reidx v).exists_rep w
  have hm := @repAddR z a b t.stage _ _ _ (((((hF.reidx r).reidx s).reidx u).reidx v).reidx t)
    ((((hA.reidx s).reidx u).reidx v).reidx t) (((hB.reidx u).reidx v).reidx t)
  have hx:=(hX.reidx v).reidx t
  have hy:=hY.reidx t
  exact ((hm (hm hx hy) hW).eq_iff (hm hx (hm hy hW))).mpr (Filter.Eventually.of_forall fun i=>add_assoc _ _ _)
instance:AddCommGroup (z.Map a b):={
  nsmul:=nsmulRec
  zsmul:=zsmulRec
  sub_eq_add_neg:=by (suffices q7:∀ (capture:Frame) (capture_1 capture_2:Shape capture.g) (a b:capture_1.Hom capture_2),a - b=a + -b by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(zl (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)) w16)) (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)) (by exact zr (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) w16))))))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro capture capture capture;exact sub_eq_add_neg
  zero_add:=by (suffices q7:∀ (capture:Frame) (capture_1 capture_2:Shape capture.g) (a:capture_1.Hom capture_2),0+a=a by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)))) w12)) w12))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro capture capture capture;exact zero_add
  , add_zero:=by (suffices q7:∀ (capture:Frame) (capture_1 capture_2:Shape capture.g) (a:capture_1.Hom capture_2),a+0=a by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) w12) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))))) w12))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro capture capture capture;exact add_zero
  , add_assoc:=mapAssocR z a b
  , add_comm:=by (suffices q7:∀ (capture:Frame) (capture_1 capture_2:Shape capture.g) (a b:capture_1.Hom capture_2),a+b=b+a by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(zl (zt (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10))) (fun w13 w14 w15 w16=>(ze (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) (w12.reidx w14)) w16)) (by exact zr (zm (zm (zm (zm (zm zk ((((w2.reidx w3).reidx w6).reidx w10).reidx w14)) (((w5.reidx w6).reidx w10).reidx w14)) ((w8.reidx w10).reidx w14)) w16) (w12.reidx w14)))))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro capture capture capture;exact add_comm
  neg_add_cancel:=by (suffices q7:∀ (capture:Frame) (capture_1 capture_2:Shape capture.g) (a:capture_1.Hom capture_2), -a+a=0 by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (zl (zt (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)) (fun w9 w10 w11 w12=>(ze (by exact zr (zm (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) (by exact zr (zm (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)) w12))) w12)) (by exact zr (zm (zm (zm zk (((w2.reidx w3).reidx w6).reidx w10)) ((w5.reidx w6).reidx w10)) (w8.reidx w10)))))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro capture capture capture;exact neg_add_cancel
}
end
def empty:z.Reg :=
  ⟨(Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>Shape ρ.2.g) (fun ρ=>Shape.empty ρ.2.g) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zt (zm zk w2))))))))),by
    have:z.vol ((Prog.read ((_:PUnit.{1})×Frame) (fun ρ=>Shape ρ.2.g) (fun ρ=>Shape.empty ρ.2.g) (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zg (zm zk w2) (zt (zm zk w2))))))))))=0:=by (suffices q7:∀ (capture:Frame),(Shape.empty capture.g).vol=0 by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zb (zf (ze (by exact zr (zm (zm zk w2) (by exact zr (zm zk w2)))) (zs (0))) (fun w3=>(@q7 (w1 w3))))))))));intro capture;simp
    unfold Active;rw [this];exact z.G.mod_zero⟩
def pairShape (a b:z.shapes):z.shapes:=(Prog.read ((ρ:(ρ:(_:PUnit.{1})×Frame)×Shape ρ.2.g)×Shape ρ.1.2.g) (fun ρ=>Shape ρ.1.1.2.g) (fun ρ=>ρ.1.2.prod ρ.2) (push _ (fun ρ=>Shape ρ.1.2.g) _ (push _ (fun ρ=>Shape ρ.2.g) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (a)) (b)) _ (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zg (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8) (zt (zm zk ((w2.reidx w3).reidx w6))))))))))))))
abbrev pair (a b:z.Reg):z.Reg :=
  ⟨z.pairShape a.val b.val,by
    have:z.vol (z.pairShape a.val b.val)=z.sz a+z.sz b:=by
      (suffices q7:∀ (capture:Frame) (capture_1 capture_2:Shape capture.g),(capture_1.prod capture_2).vol=capture_1.vol+capture_2.vol by exact (zc (fun w0=>(zx (z.2) (zs (Frame)) (fun w1 w2=>(zd (a.1) (zt (zm zk w2)) (fun w3 w4 w5=>(zd (b.1) (zt (zm zk (w2.reidx w3))) (fun w6 w7 w8=>(zb (zf (ze (by exact zr (zm (zm zk ((w2.reidx w3).reidx w6)) (by exact zr (zm (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6)) w8)))) (pa (by exact zr (zm (zm zk ((w2.reidx w3).reidx w6)) (w5.reidx w6))) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w6)) w8)))) (fun w9=>(@q7 ((fun i=>w1 (w3.run i)) (w6.run w9)) (w4 (w6.run w9)) (w7 w9))))))))))))));intro capture capture capture;simp
    unfold Active;rw [this];exact (z.sz_mod a).2.add (z.sz_mod b).2⟩
open Classical in
def focus (a:z.shapes):z.Reg :=
  if h:z.Active a then ⟨a,h⟩ else z.empty
lemma focus_base {a} (h:z.Active a):(z.focus a).val=a:=by simp [focus,h]
variable {I:NSA.Obj.{0}}
def pi₀ (w:(Arr I z.shapes)):z.shapes:=by
  classical
  exact (Prog.read ((ρ:(_:(_:PUnit.{1})×Frame)×Type)×(ρ.2→Shape ρ.1.2.g)) (fun ρ=>Shape ρ.1.1.2.g) (fun ρ=>if x:Finite ρ.1.2 then Shape.pi ρ.2 else Shape.empty ρ.1.1.2.g) (push _ (fun ρ=>ρ.2→Shape ρ.1.2.g) _ (push _ (fun ρ=>Type) _ (push _ (fun ρ=>Frame) _ Prog.empty (z.2)) (I)) (w)) _ (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zx (z.2) (zs (Frame)) (fun w3 w4=>(zd (w) (rep_arr w2 (zt (zm zk w4))) (fun w5 w6 w7=>(zb (zg (zm (zm (zm zk (w4.reidx w5)) (w2.reidx w5)) w7) (zt (zm zk (w4.reidx w5))))))))))))))
lemma pi_active [sm:z.G.Small I] (w:(Arr I z.shapes))
    (h:∀ i,z.Active (w i)):z.Active (z.pi₀ w):=by
  have fin:=sm.finite
  have l:=Scale.sum_approx (G:=z.G) (g:=fun i=>z.vol (w i))
    (f:=fun i=>z.G.res (z.vol (w i))) (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Plot.app (legal_ieval_const w w1) w4))))))) (fun i=>by (exact Scale.res_approx (h i)))
  have e:hsum (fun i=>z.vol (w i))=z.vol (z.pi₀ w):=by
    classical
    (suffices q7:∀ {I:Type} (fin:Finite I) (capture:Frame) (w:I→Shape capture.g),letI:=Fintype.ofFinite I;((FMeasure.count Finset.univ).eval fun (i:I)=>(w i).vol)=(if x:Finite I then Shape.pi w else Shape.empty capture.g).vol by exact (zc (fun w0=>(zx (I) (zs (Type)) (fun w1 w2=>(zp (fin) (zy (rep_finite w2)) (fun w3 w4=>(zx (z.2) (zs (Frame)) (fun w5 w6=>(zd (w) (rep_arr (w2.reidx w3) (zt (zm zk w6))) (fun w7 w8 w9=>(zb (zf (ze (by exact zr (zm (zm (zm zk ((w2.reidx w3).reidx w7)) (by exact zr (zm (zm zk ((w2.reidx w3).reidx w7)) (HFinset.rep_allS ((w2.reidx w3).reidx w7) fin.out (fun i=>w4 (w7.run i)))))) (opackOn_rep I (fixed ℝ) (fun i=>z.vol (w i)) _ _ (fun i x=>(w8 i x).vol) ((w2.reidx w3).reidx w7) (rep_std _ ℝ) (fun _ r _ hx=>by exact zr (zm (zm zk ((w6.reidx w7).reidx r)) (rep_ieval (((w2.reidx w3).reidx w7).reidx r) (zt (zm zk ((w6.reidx w7).reidx r))) (w9.reidx r) hx))) _))) (by exact zr (zm (zm zk (w6.reidx w7)) (by exact zr (zm (zm (zm zk (w6.reidx w7)) ((w2.reidx w3).reidx w7)) w9))))) (fun w10=>(@q7 ((fun i=>w1 (w3.run i)) (w7.run w10)) (w4 (w7.run w10)) (w5 (w7.run w10)) (w8 w10))))))))))))))));intro I fin capture w
    let:=Fintype.ofFinite I
    simp [fin,finsum_eq_sum_of_fintype]
  unfold Active;rw [← e];exact AlmostEq.grow l.symm (Scale.R.mod _)
def skeleton (w:I→z.Reg):(Arr I z.shapes) :=
  opack fun i=>(w i).val
@[simp] theorem skeleton_apply [Testable I] (w:I→z.Reg) (hw:Legal w) (i) :
    z.skeleton w i=(w i).val:=opack_apply (by exact (fun _=>(plot_fun (fun w1 _ _ w4=>(plot_val (Plot.app (hw w1) w4)))))) _
def many (w:I→z.Reg):z.Reg :=
  z.focus (z.pi₀ (z.skeleton w))
lemma many_base [z.G.Small I] (w:I→z.Reg) (hw:Legal w:=by assumption) :
    (z.many w).val=z.pi₀ (z.skeleton w):=by
  have:=Scale.Small.testable z.G I
  apply z.focus_base (z.pi_active _ fun i => ?_)
  rw [skeleton_apply _ _ hw]
  exact (w i).property
lemma legal_many:Legal (fun (I:NSA.Obj.{0}) [z.G.Small I] => @many z I):=by
  refine legal_fun fun _ bX0 bH0=>plot_fun fun _ bR1 bX1 bH1=>plot_fun fun P bR2 w hw => ?_;let I:=fun j=>bX0 (bR1 (bR2 j));have hI:Plot I:=((bH0.reindex bR1).reindex bR2);let t:=fun j=>bX1 (bR2 j);have ht:Plot t:=(bH1.reindex bR2)
  change Plot fun i=>(z.many (w i)).val
  rw [funext fun i=>z.many_base _ (hw.legal i)]
  have:∀ j,Testable (I j):=fun j => @Scale.Small.testable _ (I j) (t j)
  exact (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ P) hI) (plot_opack hI (legal_auto _ P) (plot_fun (fun w0 w1 _ w3=>(plot_val (Plot.app (Plot.app (Plot.asLegal hw w0) (Plot.app (legal_ieval_const w1 w0) (plot_id w0))) w3)))))))
lemma legal_map:Legal z.Map:=by exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (plot_val (w4.reindex w6))) (plot_val w8))))))))
lemma legal_pair:Legal z.pair:=by unfold pair;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(plot_subtype_mk (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (plot_val (w4.reindex w6))) (plot_val w8)))))))))
lemma legal_add :
    Legal (fun a b (f g:z.Map a b)=>f+g):=by exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w13) (plot_val (((w4.reindex w6).reindex w10).reindex w14))) (plot_val ((w8.reindex w10).reindex w14))) (w12.reindex w14)) w16)))))))))))
lemma legal_zero :
    Legal (fun a b=>(0:z.Map a b)):=by exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w5) (plot_val (w4.reindex w6))) (plot_val w8))))))))
lemma legal_sub :
    Legal (fun a b (f g:z.Map a b)=>f - g):=by exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w13) (plot_val (((w4.reindex w6).reindex w10).reindex w14))) (plot_val ((w8.reindex w10).reindex w14))) (w12.reindex w14)) w16)))))))))))
lemma legal_neg :
    Legal (fun a b (f:z.Map a b) => -f):=by exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun w9 w10 _ w12=>(Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w9) (plot_val ((w4.reindex w6).reindex w10))) (plot_val (w8.reindex w10))) w12)))))))))
abbrev reg (w:(Arr I z.shapes)) (h:∀ i,z.Active (w i)) (i:I) :
    z.Reg:=⟨w i,h i⟩
lemma unpack [Testable I] {w:I→z.Reg} (hw:Legal w) :
    ∃ W h,w=z.reg W h:=by
  refine ⟨z.skeleton w,fun i => ?_, ?_⟩
  · rw [skeleton_apply _ _ hw];exact (w i).property
  · exact funext fun i=>Subtype.ext (z.skeleton_apply _ hw i).symm
end Input
end FQ
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Gauge
open OAI.NumberTheory.RankCircuits NSA Growth
open Polynomial Finset
section finite
variable {K:Type} [Field K]
lemma binomial_sum {J:ℕ} (i j:Fin J) :
    (∑ b:Fin J,(-1:K)^(b.val-j.val)*b.val.choose j.val*i.val.choose b.val) =
      if i=j then 1 else 0:=by
  have t:(X:K[X])^i.val =
      ∑ b:Fin J,(X+C (-1:K))^b.val*C (i.val.choose b.val:K):=by
    rw [Fin.sum_univ_eq_sum_range
      (fun b↦(X+C (-1:K))^b*C (i.val.choose b:K))]
    calc
      (X:K[X])^i.val=((X+C (-1:K))+1)^i.val:=by simp
      _ = ∑ b∈range (i.val+1),(X+C (-1:K))^b*C (i.val.choose b:K):=by
        rw [add_pow]
        simp
      _=_:=by
        refine sum_subset (range_mono i.isLt) ?_
        intro b _ hb
        rw [mem_range,not_lt] at hb
        simp [Nat.choose_eq_zero_of_lt (show i.val<b from hb)]
  have h:=congrArg (fun p:K[X]↦p.coeff j.val) t.symm
  simpa only [finsetSum_coeff,coeff_mul_C,coeff_X_add_C_pow,coeff_X_pow,
    Fin.val_inj,eq_comm (a:=j)] using h
lemma rows_mul_inv {x:K} (hx:x≠0) (J:ℕ) :
    rows x J 0*inv x J=1:=by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  calc
    _=(∑ b:Fin J,(-1:K)^(b.val-j.val)*b.val.choose j.val*i.val.choose b.val) *
        (x^i.val*x⁻¹^j.val):=by
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      simp only [rows,inv,Matrix.of_apply,zero_mul,add_zero]
      ring
    _=_:=by
      rw [binomial_sum]
      split
      · subst j
        rw [← mul_pow,mul_inv_cancel₀ hx,one_pow,one_mul]
      · rw [zero_mul]
lemma norm_choose (m i:ℕ) :
    ‖(m.choose i:ℂ)‖ ≤ Real.exp m:=by
  rw [Complex.norm_natCast]
  calc
    _≤2^m:=by exact_mod_cast Nat.choose_le_two_pow m i
    _≤Real.exp 1^m:=pow_le_pow_left₀ (by norm_num) (by
      linarith [Real.add_one_le_exp (1:ℝ)]) _
    _=_:=by rw [← Real.exp_nat_mul,mul_one]
lemma rows_bound {x:K} (v:Arch K) (hx : ‖v x‖ ≤ Real.exp 1)
    (J r:ℕ) (i j:Fin J) :
    ‖v (rows x J r i j)‖ ≤ Real.exp ((2*(1+r))*J):=by
  simp only [rows,Matrix.of_apply,map_mul,map_pow,map_natCast,norm_mul,norm_pow]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
    (norm_choose ..) (norm_nonneg _) (by positivity)) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith [show (i.val:ℝ)<J by exact_mod_cast i.isLt]
lemma inv_bound {x:K} {C:ℝ} (v:Arch K) (hc:0≤C)
    (hx : ‖v x⁻¹‖ ≤ Real.exp C) (J:ℕ) (i j:Fin J) :
    ‖v (inv x J i j)‖ ≤ Real.exp ((1+C)*J):=by
  simp only [inv,Matrix.of_apply,map_mul,map_pow,map_natCast,map_neg,map_one,
    norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine le_trans (mul_le_mul (norm_choose ..)
    (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity) (by positivity)) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
  have hi:(i.val:ℝ)<J:=by exact_mod_cast i.isLt
  have hj:(j.val:ℝ)<J:=by exact_mod_cast j.isLt
  linarith [mul_le_mul_of_nonneg_left hj.le hc]
end finite
variable {D:Script} (g:Gauge D)
lemma h_unit (σ:D.Br) (q:Nat.Primes) (v:FinEmb D.K q) : ‖v (g.h σ)‖ = 1 :=
  g.unit q (v.comp (σ⁻¹:D.Br))
lemma h_ne_zero (σ:D.Br):g.h σ≠0:=by
  intro he
  have h:=g.h_unit σ ⟨2,Nat.prime_two⟩ (Classical.arbitrary _)
  simp [he] at h
lemma h_arch (σ:D.Br) (v:Arch D.K) : ‖v (g.h σ)‖ ≤ Real.exp 1 :=
  g.arch (v.comp (σ⁻¹:D.Br))
lemma h_integral (σ:D.Br):IsIntegral ℤ (g.h σ) :=
  integral_of_fin fun q v↦(g.h_unit σ q v).le
lemma h_integral_inv (σ:D.Br):IsIntegral ℤ (g.h σ)⁻¹:=by
  apply integral_of_fin
  intro q v
  rw [map_inv₀,norm_inv,g.h_unit,inv_one]
lemma GB:g.G 0*g.B=1:=by
  funext σ
  simp only [G,B,Pi.mul_apply,Pi.one_apply]
  rw [← Op.inflate_mul, ← Op.inflate_one g.port]
  unfold Gmat Bmat
  rw [← Op.ofMatrix_mul, ← Op.ofMatrix_one]
  congr 2
  (refine (ask (ad start g.J) _).use ?_;rintro ⟨_,cap0⟩)
  exact rows_mul_inv (g.h_ne_zero σ) _
lemma BG:g.B*g.G 0=1:=by
  funext σ
  simp only [G,B,Pi.mul_apply,Pi.one_apply]
  rw [← Op.inflate_mul, ← Op.inflate_one g.port]
  unfold Gmat Bmat
  rw [← Op.ofMatrix_mul, ← Op.ofMatrix_one]
  congr 2
  (refine (ask (ad start g.J) _).use ?_;rintro ⟨_,cap0⟩)
  exact mul_eq_one_comm.mpr (rows_mul_inv (g.h_ne_zero σ) _)
lemma Gpure (r:ℕ):(g.G r).Pure:=by
  intro σ
  simp [G,Gmat]
lemma Bpure:g.B.Pure:=by
  intro σ
  simp [B,Bmat]
lemma Gintegral (r:ℕ) (σ:D.Br):(g.G r σ).Integral:=by
  rw [G,Op.inflate_integral]
  (refine (ask (ad start g.J) _).use ?_;rintro ⟨_,cap0⟩)
  classical
  intro i j a
  simp only [Matrix.map_apply,MonoidAlgebra.coeff_single]
  rw [Finsupp.single_apply]
  split
  · exact ((g.h_integral σ).pow _).mul (isIntegral_natCast _)
  · exact isIntegral_zero
lemma Bintegral (σ:D.Br):(g.B σ).Integral:=by
  rw [B,Op.inflate_integral]
  (refine (ask (ad start g.J) _).use ?_;rintro ⟨_,cap0⟩)
  classical
  intro i j a
  simp only [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · exact ((isIntegral_one.neg.pow _).mul (isIntegral_natCast _)).mul
      ((g.h_integral_inv σ).pow _)
  · exact isIntegral_zero
lemma Gbdd (r:ℕ) (σ:D.Br) :
    (g.G r σ).Bdd (std (2*(1+(r:ℝ)))*g.J):=by
  rw [G,Op.inflate_bdd]
  (refine (ask (ad start g.J) _).use ?_;rintro ⟨_,cap0⟩)
  classical
  intro i j a v
  simp only [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · exact rows_bound _ (g.h_arch σ v) ..
  · simp [Real.exp_nonneg]
lemma Bbdd (σ:D.Br) :
    ∃ C:ℝ,0≤C∧(g.B σ).Bdd (std C*g.J):=by
  obtain ⟨c,hc⟩:=(Set.finite_range (fun v:Arch D.K ↦ ‖v (g.h σ)⁻¹‖)).bddAbove
  refine ⟨1+max c 0,by positivity, ?_⟩
  rw [B,Op.inflate_bdd]
  (refine (ask (ad start g.J) _).use ?_;rintro ⟨_,cap0⟩)
  classical
  intro i j a v
  simp only [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  split
  · exact inv_bound v (le_max_right c 0)
      ((hc (Set.mem_range_self v)).trans ((le_max_left c 0).trans (by
        linarith [Real.add_one_le_exp (max c 0)]))) _ _ _
  · simp [Real.exp_nonneg]
lemma good_of (X:D.R) {c:ℝ} (hc:0≤c)
    (hb:X.Bdd (std c*g.J)) (hi:X.Integral) (hp:X.Pure) :
    X.Good D.n∧X.cost D.n≤c*sts ((g.J:(fixed ℝ))/D.n):=by
  have hn:(Much 2 1 ((D.n:(fixed ℝ)))):=Fits.large (S:=D.S)
  have h:=has_sts (show (Grow 2 ((g.J:(fixed ℝ))/(D.n:(fixed ℝ))) 1) from g.fits.ratio)
  refine hb.good ⟨_,Set.finite_singleton _,hp⟩ hi ?_ (mul_nonneg hc ?_)
  · rw [mul_div_assoc]
    exact (HasSt.of_std c).mul h
  · exact (HasSt.zero.le h).mpr (AlmostLE.of_le (div_nonneg (trop_hnatCast _) (trop_hnatCast _)))
lemma Ggood (r:ℕ):(g.G r).Good:=fun σ ↦
  (g.good_of _ (by positivity) (g.Gbdd r σ) (g.Gintegral r σ) (g.Gpure r σ)).1
lemma Bgood:g.B.Good:=by
  intro σ
  obtain ⟨C,hc,hb⟩:=g.Bbdd σ
  exact (g.good_of _ hc hb (g.Bintegral σ) (g.Bpure σ)).1
lemma ok:g.OK where
  Ggood:=g.Ggood
  Gpure:=g.Gpure
  Bgood:=g.Bgood
  Bpure:=g.Bpure
  extraGood r σ:=(g.Ggood r σ).mul (g.Bgood σ)
  extraPure r σ:=(g.Gpure r σ).mul (g.Bpure σ)
  GB:=g.GB
  BG:=g.BG
  cost σ:=by
    simpa using (g.good_of _ (by positivity)
      (g.Gbdd 0 σ) (g.Gintegral 0 σ) (g.Gpure 0 σ)).2
end OAI.NumberTheory.RFS.Gauge
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Growth
variable {n:(fixed ℕ)}
open Lift
private def fact (k:(fixed ℕ)):(fixed ℝ):=Lift.map (fun n:ℕ=>(n.factorial:ℝ)) k
private lemma roundExpR (a:ℝ) (n k:ℕ) :
    |(⌊a*n/(k.factorial:ℝ)⌋ : ℝ)*k.factorial - a*n| ≤ (k.factorial:ℝ):=by
  have hf:(0:ℝ)<k.factorial:=by exact_mod_cast Nat.factorial_pos k
  generalize a*(n:ℝ)=x,(k.factorial:ℝ)=y at *
  have h:=(le_div_iff₀ hf).mp (Int.floor_le (x/y))
  have h':=(div_lt_iff₀ hf).mp (Int.lt_floor_add_one (x/y))
  rw [abs_le];constructor <;> linarith
private lemma factorial_small (hn:(Much 2 1 ((n:(fixed ℝ))))) :
    ∃ k:(fixed ℕ),(Much 2 ((fact k)) ((n:(fixed ℝ)))) ∧ ∀ m,std m≤k:=by
  obtain ⟨k,hk,hm⟩:=overspill (p:=fun k=>(fact k)^2≤n)
    (by
      refine legal_fun fun I x h => ?_
      have f:Plot (fun i=>fact (x i)):=Lift.plot_map (fun k:ℕ=>(k.factorial:ℝ)) h
      exact (legal_truth I).app (Lift.plot_map₂ (fun a b:ℝ=>a≤b)
        (Lift.plot_map (fun a:ℝ=>a^2) f) (legal_auto (n:fixed ℝ) I))) (by
      intro m
      have e:fact (std m)=std (m.factorial:ℝ) :=
        ((rep_map (fun k:ℕ=>(k.factorial:ℝ)) (rep_std .first m)).eq_iff
          (rep_std .first (m.factorial:ℝ))).mpr (Filter.Eventually.of_forall fun _=>rfl)
      rw [e]
      have:=Op.cast_pos hn
      exact (hn.lt_of_mod ((trop_std (m.factorial:ℝ)).1.powOne 2) this.le).le)
  refine ⟨k, ?_,hm⟩
  intro w
  have z:Grow 2 (fact k^2) (fact k):=(Grow.of_nonneg_le (sq_nonneg _) hk).trans w
  apply hn
  by_cases e:fact k=0
  · rw [e] at w;exact w.trans (Grow.zero _)
  · have a:=z.mul (Grow.refl (fact k)⁻¹)
    rw [pow_two,mul_assoc,mul_inv_cancel₀ e,mul_one] at a
    exact w.trans a
open OAI.NumberTheory.RankCircuits.NSA.Pin21 in
private lemma approx_exp (hn:(Much 2 1 ((n:(fixed ℝ))))) (a:ℝ) :
    ∃ y:(fixed ℝ),HasSt (y/n) a ∧ ∀ q:ℚ, ∃ z:(fixed ℤ),(z:(fixed ℝ))=q•y:=by
  obtain ⟨k,hk,hm⟩:=factorial_small hn
  obtain ⟨z,hz⟩:∃ z:(fixed ℤ), |(z:(fixed ℝ))*fact k - std a*n| ≤ fact k:=by
    obtain ⟨j,K,N,hk,hn⟩:=pair_rep_hy k n
    let f:=fun (k n:ℕ) => ⌊a*n/(k.factorial:ℝ)⌋
    refine ⟨Lift.map₂ f k n, ?_⟩
    have hf:=rep_map (fun k:ℕ=>(k.factorial:ℝ)) hk
    have hd:=ps (pm (phint (α:=ℝ) (rep_map₂ f hk hn)) hf) (pm (rep_std j a) (phnat (α:=ℝ) hn))
    rw [abs_le]
    exact ⟨(ple (pn hf) hd).mpr (Filter.Eventually.of_forall fun i=>(abs_le.mp (roundExpR a (N i) (K i))).1),
      (ple hd hf).mpr (Filter.Eventually.of_forall fun i=>(abs_le.mp (roundExpR a (N i) (K i))).2)⟩
  refine ⟨_,(HasSt.of_std a).of_approx (y:=z*fact k/n) ?_, ?_⟩
  · have e:std a=std a*n/(n:(fixed ℝ)):=by rw [mul_div_cancel_right₀ _ (Op.cast_pos hn).ne']
    rw [e,AlmostEq, ←sub_div]
    exact (hk.of_abs_bound hz).ratio
  intro q
  have he:=hm q.den
  simp only [Rat.smul_def]
  let f:=fun (z:ℤ) (k:ℕ)=>z*(k.factorial/q.den:ℕ)*q.num
  obtain ⟨j,Z,K,hz,hk⟩:=pair_rep_hy z k
  refine ⟨Lift.map₂ f z k,?_⟩
  apply ((phint (α:=ℝ) (rep_map₂ f hz hk)).eq_iff
    (pm (rep_std j (q:ℝ)) (pm (phint (α:=ℝ) hz) (rep_map (fun k:ℕ=>(k.factorial:ℝ)) hk)))).mpr
  refine ((ple (rep_std j q.den) hk).mp he).mono ?_
  intro i hi
  have hd:=Nat.mul_div_cancel' (Nat.dvd_factorial q.den_pos hi)
  dsimp only [f]
  generalize K i=k,Z i=z at *
  generalize k.factorial/q.den=d at *
  rw [Rat.cast_def, ← hd]
  push_cast
  field_simp
private lemma approx_linear (hn:(Much 2 1 ((n:(fixed ℝ))))) :
    ∃ f:ℝ →ₗ[ℚ] (fixed ℝ), ∀ d:ℝ,HasSt (f d/n) d ∧
      ∀ q:ℚ, ∃ z:(fixed ℤ),(z:(fixed ℝ))=q•f d:=by
  let b:=Module.Free.chooseBasis ℚ ℝ
  choose y hy he using fun i=>approx_exp hn (b i)
  let f:=b.constr ℚ y
  refine ⟨f,fun d => ?_⟩
  have h:d∈Submodule.span ℚ (Set.range b):=by rw [b.span_eq];trivial
  induction h using Submodule.span_induction with
  | mem d h =>
    obtain ⟨i,rfl⟩:=h
    rw [show f (b i)=y i from b.constr_basis ..]
    exact ⟨hy i,he i⟩
  | zero =>
    rw [map_zero,zero_div]
    exact ⟨HasSt.zero,fun q=>⟨0,by rw [smul_zero];exact hintCast_zero⟩⟩
  | add d e _ _ hd he =>
    rw [map_add,add_div]
    refine ⟨hd.1.add he.1,fun q => ?_⟩
    obtain ⟨x,hx⟩:=hd.2 q
    obtain ⟨y,hy⟩:=he.2 q
    exact ⟨x+y,by rw [smul_add, ←hx, ←hy];exact hintCast_add x y⟩
  | smul q d _ hd =>
    rw [map_smul]
    refine ⟨?_,fun r=>by rw [smul_smul];exact hd.2 _⟩
    rw [Rat.smul_def,Rat.smul_def,mul_div_assoc]
    exact (HasSt.ratCast q).mul hd.1
lemma qExponent_hasSt (hn:(Much 2 1 ((n:(fixed ℝ))))) (p:Nat.Primes) :
    ∀ d,HasSt ((qExponent n p d:(fixed ℝ))/n) (d/Real.log p.val):=by
  obtain ⟨f,hf⟩:=approx_linear hn
  have lift (d:ℝ):∃ z:(fixed ℤ),(z:(fixed ℝ))=f (d/Real.log p.val):=by
    simpa using (hf (d/Real.log p.val)).2 1
  choose z hz using lift
  have inj:Function.Injective (fun x:(fixed ℤ)=>(x:(fixed ℝ))):=by
    intro x y h;exact (hintCast_inj (α:=ℝ)).mp h
  let g:ℝ →+ (fixed ℤ) :=
    { toFun:=z
      map_zero':=by
        apply inj;dsimp;rw [hz,zero_div,map_zero];exact (hintCast_zero (α:=ℝ)).symm
      map_add':=fun x y=>by
        apply inj;dsimp;rw [hz,add_div,map_add, ←hz, ←hz];exact (hintCast_add _ _).symm }
  exact Classical.epsilon_spec (p:=fun g:ℝ →+ (fixed ℤ) =>
      ∀ d,HasSt ((g d:(fixed ℝ))/n) (d/Real.log p.val))
    ⟨g,fun d=>by change HasSt ((z d:(fixed ℝ))/n) _;rw [hz];exact (hf _).1⟩
lemma prime_log_pos (p:Nat.Primes):0<Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)
lemma hasSt_lt {x y:(fixed ℝ)} {a b:ℝ}
    (h:HasSt x a) (k:HasSt y b) (e:a<b):x<y :=
  lt_of_not_ge fun he=>e.not_ge ((k.le h).mpr (.of_le he))
lemma qExponent_strictMono (hn:(Much 2 1 ((n:(fixed ℝ))))) (p:Nat.Primes) :
    StrictMono (qExponent n p):=by
  intro d e h
  have le:=hasSt_lt (qExponent_hasSt hn p d) (qExponent_hasSt hn p e)
    ((div_lt_div_iff_of_pos_right (prime_log_pos p)).mpr h)
  have le:=(div_lt_div_iff_of_pos_right (Op.cast_pos hn)).mp le
  generalize qExponent n p d=x,qExponent n p e=y at *
  exact (hintCast_lt (α:=ℝ)).mp le
lemma qExponent_nonneg (hn:(Much 2 1 ((n:(fixed ℝ))))) (p:Nat.Primes) {d:ℝ} (hd:0≤d) :
    0≤qExponent n p d:=by simpa using (qExponent_strictMono hn p).monotone hd
def qLog (n:(fixed ℕ)) (p:Nat.Primes) (d:ℝ):(fixed ℝ) :=
  (qExponent n p d:(fixed ℝ))*std (Real.log p.val)
lemma qLog_hasSt (hn:(Much 2 1 ((n:(fixed ℝ))))) (p:Nat.Primes) (d:ℝ) :
    HasSt (qLog n p d/n) d:=by
  unfold qLog
  rw [mul_div_right_comm]
  simpa [div_mul_cancel₀ _ (prime_log_pos p).ne'] using
    (qExponent_hasSt hn p d).mul (HasSt.of_std (Real.log p.val))
@[simp] theorem qLog_neg (n:(fixed ℕ)) (p:Nat.Primes) (d:ℝ):qLog n p (-d) = -qLog n p d:=by
  rw [qLog,qLog,map_neg]
  rw [hintCast_neg,neg_mul]
lemma qLog_nonneg (hn:(Much 2 1 ((n:(fixed ℝ))))) (p:Nat.Primes) {d:ℝ} (hd:0≤d) :
    0≤qLog n p d:=by
  have h:=qExponent_nonneg hn p hd
  unfold qLog
  have le:=(hintCast_le (α:=ℝ)).mpr h
  rw [hintCast_zero] at le;exact mul_nonneg le (std_le.mpr (prime_log_pos p).le)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Photon
open OAI.NumberTheory.RankCircuits EC
variable {d m D:ℕ} [NeZero d] [NeZero m] [NeZero D]
def bin (h:m ∣ D) (e:Pt ≃+ Pt) (x:TapeBits→Grid D) (w:TapeBits):Grid m :=
  snap h (project e (x w))
variable {h:m ∣ D} {g:d ∣ D} {x y:TapeBits→Grid D}
lemma Orbit.snap_balanced (hx:Orbit h x):Balanced (fun w=>snap h (x w)):=by
  apply balanced_of_prob_constant (hx.loc.map (snap h))
  intro a b
  obtain ⟨g,hg⟩:=hx.move (a-b)
  refine prob_gate_congr g fun w => ?_
  rw [hg,snap_add, ← eq_sub_iff_add_eq,sub_sub_cancel]
lemma Orbit.bin_balanced (hx:Orbit h x) (e:Pt ≃+ Pt):Balanced (bin h e x) :=
  (hx.projected e).snap_balanced
lemma bin_finer (h:m ∣ d) (g:d ∣ D) (e:Pt ≃+ Pt) (x:TapeBits→Grid D)
    (u v:TapeBits) (he:bin g e x u=bin g e x v) :
    bin (h.trans g) e x u=bin (h.trans g) e x v:=by
  simpa only [bin,snap_snap] using congrArg (snap h) he
lemma Orbit.prob_ne_bin (hx:Orbit g x) (h:m ∣ d) (e:Pt ≃+ Pt)
    {r:ℝ} (hxy:∀ w,dist (e (x w)) (e (y w))≤r) :
    prob (fun w=>bin (h.trans g) e x w≠bin (h.trans g) e y w) ≤
      18*m*(r+3/d):=by
  classical
  have hr:0≤r:=dist_nonneg.trans (hxy default)
  let p:Grid d→Prop:=fun i=>i∈edge h (r+2/d)
  refine le_trans (b:=prob fun w=>p (bin g e x w)) (prob_mono fun w hne => ?_) ?_
  · exact of_not_not fun hw=>hne (agree_via_snap h g _ _ r hw (hxy w))
  rw [(hx.bin_balanced e).prob_eq_frac p,frac_card,div_le_iff₀ (by positivity)]
  have hc:=edge_card h (r+2/d) (by positivity)
  rw [show Finset.univ.filter p=edge h (r+2/d) by ext;simp [p]]
  rw [Nat.card_eq_fintype_card] at hc
  exact hc.trans_eq (by ring)
variable {n:ℕ}
omit [NeZero d] in
lemma Pattern.bin_gate {f:n ∣ D} (p:Pattern f g) (e:Pt ≃+ Pt)
    (t:Grid D) (q:Grid n) (w:TapeBits) :
    bin h e (p.pos t) ((p.gate q)⁻¹ w)=bin h e (p.pos (Grid.inc f q+t)) w:=by
  rw [bin,bin,p.gate_pos]
lemma Pattern.prob_ne_bin {f:n ∣ D} (p:Pattern f g) (h:m ∣ d) (e:Pt ≃+ Pt)
    {C R:ℝ} (hb:∀ w, |(p.b w:ℝ)| ≤ C)
    {z z':Grid D} (hz:dist (e z) (e z')≤R) :
    prob (fun w=>bin (h.trans g) e (p.pos z) w≠bin (h.trans g) e (p.pos z') w) ≤
      18*m*(C*R+3/d) :=
  (p.orbit z).prob_ne_bin h e fun w =>
    (p.pos_dist e z z' w).trans (mul_le_mul (hb w) hz dist_nonneg
      ((abs_nonneg _).trans (hb w)))
variable {E:Geo} {u:Param} {K:Amb} [NumberField K] [IsGalois ℚ K]
    (B:Arena E u K) {M:Type} (l:Layout u M)
def shiftCenter (f:M→u.Γ) (w:TapeBits):Grid u.D :=
  center B l ((l.shift f)⁻¹ w)
lemma shiftCenter_orbit (f:M→u.Γ) :
    Orbit (dvd_refl u.D) (shiftCenter B l f):=by
  rw [show shiftCenter B l f=_ from funext (center_shift B l f)]
  apply offset_orbit
def rounded (g:d ∣ u.D) (e:Pt ≃+ Pt) (a:u.Γ):u.Γ :=
  B.iso.symm ((project e).symm (Grid.inc g (snap g (project e (B.iso a)))))
lemma rounded_eq (g:d ∣ u.D) (e:Pt ≃+ Pt) (f:M→u.Γ) (w:TapeBits) :
    project e (shiftCenter B l (rounded B g e ∘ f) w) =
    project e (center B l w)+Grid.inc g (snap g (project e (B.iso (f (l.mark w))))):=by
  simp [shiftCenter,center_shift,rounded,offsetPos]
lemma rounded_dist (g:d ∣ u.D) (e:Pt ≃+ Pt) (f:M→u.Γ) (w:TapeBits) :
    dist (e (shiftCenter B l f w)) (e (shiftCenter B l (rounded B g e ∘ f) w))≤1/d:=by
  rw [← project_val, ← project_val,rounded_eq,shiftCenter,center_shift,
    offsetPos,map_add,AddSubgroup.coe_add,AddSubgroup.coe_add,Grid.coe_inc,dist_add_left]
  exact snap_dist ..
lemma rounded_bin (g:d ∣ u.D) (e:Pt ≃+ Pt) (f:M→u.Γ) (w:TapeBits) :
    bin g e (shiftCenter B l (rounded B g e ∘ f)) w =
      bin g e (center B l) w+snap g (project e (B.iso (f (l.mark w)))):=by
  rw [bin,rounded_eq,snap_add,bin]
lemma center_dep:DependsOn (center B l) l.y.bits:=l.y.dep.map _
lemma center_bin_dep (h:m ∣ u.D) (e:Pt ≃+ Pt) :
    DependsOn (bin h e (center B l)) l.y.bits :=
  (center_dep B l).map (snap h ∘ project e)
variable {α:Type*} {q:M→α}
lemma balanced_bin_joint (h:m ∣ u.D) (e:Pt ≃+ Pt) (hq:Balanced (q ∘ l.mark)) :
    Balanced (fun w=>(bin h e (center B l) w,q (l.mark w))) :=
  (((center_orbit B l).mono h).bin_balanced e).prod hq (center_bin_dep ..)
    (l.mark.dep.map q) (Finset.disjoint_coe.mpr l.disj)
lemma balanced_shift_joint (h:m ∣ u.D) (e:Pt ≃+ Pt) (hq:Balanced (q ∘ l.mark))
    (f:M→u.Γ) :
    Balanced (fun w=>(bin h e (shiftCenter B l f) w,q (l.mark w))):=by
  simpa only [bin,shiftCenter,l.mark_inv_shift]
    using (balanced_bin_joint B l h e hq).gate ((l.shift f)⁻¹)
lemma rounded_joint_iff (g:d ∣ u.D) (e:Pt ≃+ Pt)
    (q:M→α) (a:α→u.Γ) (x y:TapeBits) :
    let p:=bin g e (center B l)
    let r:=bin g e (shiftCenter B l (rounded B g e ∘ (a ∘ q)))
    ((p x,q (l.mark x))=(p y,q (l.mark y)))↔((r x,q (l.mark x))=(r y,q (l.mark y))):=by
  simp only [Prod.mk.injEq,rounded_bin,Function.comp_apply]
  by_cases h:q (l.mark x)=q (l.mark y) <;> simp [h]
end OAI.NumberTheory.RFS.Photon
end
noncomputable section
namespace OAI.NumberTheory.RFS.Photon
open OAI.NumberTheory.RankCircuits EC
variable {d D:ℕ} [NeZero d] [NeZero D] (h:d ∣ D)
private lemma binary {α A:Type*} [AddCommGroup A] (P:ℕ→(α→A)→Prop)
    (step:∀ {n} {f:α→A},P n f → ∀ (b:α→ℤ),(∀ x, |b x| ≤ 1) →
      ∀ t,P (n+1) (fun x=>f x+b x•t))
    {n:ℕ} {f:α→A} (hf:P n f)
    (k:ℕ) (m:α→ℕ) (hm:∀ x,m x<2^k) (t:A) :
    P (n+k) (fun x=>f x+m x•t):=by
  induction k generalizing m t with
  | zero =>
    simpa [show ∀ x,m x=0 by simpa using hm]
  | succ k ih =>
    have hb:∀ x, |((m x % 2:ℕ):ℤ)| ≤ 1:=by intro x;rw [abs_le];omega
    have p:=ih (fun x=>m x/2)
      (fun x=>by simpa [Nat.div_lt_iff_lt_mul (by decide:0<2), ← pow_succ] using hm x)
      ((2:ℕ)•t)
    rw [show (fun x=>f x+m x•t) =
        (fun x=>f x+(m x/2)•(2:ℕ)•t+((m x % 2:ℕ):ℤ)•t) by
      funext x
      rw [natCast_zsmul,add_assoc, ← mul_smul, ← add_smul,
        show m x/2*2+m x % 2=m x by omega]]
    exact step p _ hb t
private lemma binary_grid {k:ℕ} (hD:D≤2^k)
    (P:ℕ→(Grid D→Grid D)→Prop) (hzero:P 0 0)
    (step:∀ {n} {f:Grid D→Grid D},P n f → ∀ (b:Grid D→ℤ),(∀ x, |b x| ≤ 1) →
      ∀ t,P (n+1) (fun x=>f x+b x•t)) :
    P (2*k) id:=by
  let e:=Grid.ofPair (n:=D)
  have h₁:=binary P step hzero k (fun x=>(e.symm x).1.val)
    (fun x=>(ZMod.val_lt _).trans_le hD) (e (1,0))
  have h₂:=binary P step h₁ k (fun x=>(e.symm x).2.val)
    (fun x=>(ZMod.val_lt _).trans_le hD) (e (0,1))
  rw [show 2*k=0+k+k by omega]
  refine (congrArg (P _) ?_) ▸ h₂
  funext x
  apply e.symm.injective
  ext <;> simp
def residue (y:Grid D):Grid D:=y - Grid.inc h (snap h y)
lemma residue_add (y:Grid D) (q:Grid d) :
    residue h (y+Grid.inc h q)=residue h y:=by
  simp only [residue,snap_add,map_add,add_sub_add_right_eq_sub]
def patternPerm (v:Grid D→Grid d):Equiv.Perm (Grid D) where
  toFun y:=y+Grid.inc h (-(v (residue h y)))
  invFun y:=y+Grid.inc h (v (residue h y))
  left_inv y:=by dsimp only;rw [residue_add,map_neg,neg_add_cancel_right]
  right_inv y:=by dsimp only;rw [residue_add,map_neg,add_neg_cancel_right]
namespace Schedule
variable (r:Reg (Grid D)) (f:Grid D→Grid D) (b:Grid D→ℤ)
def pos (w:TapeBits):=Grid.inc h (snap h (r w))+f (residue h (r w))
lemma pos_orbit:Orbit h (pos h r f) where
  loc:=⟨r.bits,fun _ _ hxy=>by rw [pos,pos,r.dep hxy]⟩
  move q:=by
    refine ⟨(r.gate (patternPerm h (fun _=>q)))⁻¹,fun w => ?_⟩
    rw [pos,pos,Reg.gate_inv_apply]
    change Grid.inc h (snap h (r w+Grid.inc h q))+f (residue h (r w+Grid.inc h q))=_
    rw [residue_add,snap_add,map_add,add_right_comm]
lemma pos_step (t:Grid D) :
    (fun w=>pos h r f w+b (residue h (r w))•t) =
      pos h r (fun x=>f x+b x•t):=by funext;rw [pos,pos,add_assoc]
lemma patternPerm_inv (v:Grid D→Grid d) (x:Grid D) :
    (patternPerm h v)⁻¹ x=x+Grid.inc h (v (residue h x)):=rfl
def pattern:Pattern h h where
  start:=pos h r f
  b w:=b (residue h (r w))
  gate q:=r.gate (patternPerm h (fun x=>b x•q))
  orbit z:=by rw [pos_step];exact pos_orbit ..
  action q w:=by
    rw [pos,pos,Reg.gate_inv_apply,patternPerm_inv,residue_add,
      snap_add,map_add,add_right_comm,map_zsmul]
  keep q w:=by rw [Reg.gate_inv_apply,patternPerm_inv,residue_add]
end Schedule
open Schedule in
lemma schedule {k:ℕ} (hD:D≤2^k) (r:Reg (Grid D))
    (P:ℕ→(TapeBits→Grid D)→Prop)
    (start:P 0 (fun w=>Grid.inc h (snap h (r w))))
    (step:∀ n (p:Pattern h h),(∀ q,(p.gate q).On r.bits) →
      (∀ w, |p.b w| ≤ 1)→P n p.start → ∀ t,P (n+1) (p.pos t)) :
    P (2*k) r:=by
  rw [show (r:TapeBits→Grid D)=pos h r id by funext;simp [pos,residue]]
  refine binary_grid hD (fun n f=>P n (pos h r f)) ?_ ?_
  · rw [show pos h r 0=_ from funext (fun _=>add_zero _)]
    exact start
  · intro n f hf b hb t
    rw [← pos_step]
    exact step n (pattern h r f b) (fun q=>r.gate_on _) (fun w=>hb _) hf t
lemma coarse_orbit (r:Reg (Grid D)):Orbit h (fun w=>Grid.inc h (snap h (r w))):=by
  convert Schedule.pos_orbit h r 0 using 1
  funext;simp [Schedule.pos]
end OAI.NumberTheory.RFS.Photon
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
variable {s:AlphabetH} {I:NSA.Obj.{0}}
def channel (s:AlphabetH) (i:I):Socket s:=(by refine (im (ad (ad (ad start s) I) i) _).pick ?_;exact (fun ρ=>Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2))
lemma channel_apart [h:HFinite I] {i j:I} (n:i≠j) :
    (channel s i).Apart (channel s j):=by
  (have hfin:=h.out;revert hfin n;refine (askSt (adB1 (adB1 (adB1 (adB1 start I) i) j) s) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,i⟩,j⟩,s⟩ n hf)
  letI:Finite I:=hf
  intro t hx hy
  obtain ⟨x,hx⟩:=hx
  obtain ⟨y,hy⟩:=hy
  have e:=hy.trans hx.symm
  have:(i,x)=(j,y):=Alphabet.channel_joint (I:=I) (s:=s) e.symm
  exact n (congrArg Prod.fst this)
lemma channel_surj [h:HFinite I] (k:I) (x:Store s) :
    ∃ i:I, ∃ y:Store s,channel s i y=x:=by
  have hfin:=h.out;revert hfin;refine (askSt (adB1 (adB1 (adB1 (adB1 start I) k) s) x) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,k⟩,s⟩,x⟩ hf
  letI:Finite I:=hf
  letI:Nonempty I:=⟨k⟩
  exact Alphabet.channel_surj (I:=I) (s:=s) x
def L (s:AlphabetH):Socket s:=channel (I:=fixed Bool) s (std false)
def R (s:AlphabetH):Socket s:=channel (I:=fixed Bool) s (std true)
lemma LR:(L s).Apart (R s) :=
  have:HFinite (fixed Bool):=inferInstance
  channel_apart (I:=fixed Bool) (i:=(std false)) (j:=(std true)) (by intro e;exact Bool.false_ne_true (std_injective e))
private lemma glueStdR {I:Type} [Finite I] {s:Alphabet} (F:I→s.Socket)
    (apart:∀ i j,i≠j → ∀ ⦃x⦄, x∈Set.range (F i)→x∉Set.range (F j)) :
    ∃ k:s.Socket, ∀ i:I,(s.channel I i).trans k=F i:=by
  rcases isEmpty_or_nonempty I with hi|hi
  · exact ⟨.refl _,fun i=>isEmptyElim i⟩
  let e:I×s.Store ≃ s.Store:=Equiv.ofBijective _
    ⟨Alphabet.channel_joint,fun x=>by
      obtain ⟨i,y,a⟩:=Alphabet.channel_surj (I:=I) x
      exact ⟨(i,y),a⟩⟩
  let u:I×s.Store ↪ s.Store:=⟨fun p=>F p.1 p.2,by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain rfl:i=j:=by
      by_contra q
      exact apart i j q (Set.mem_range_self x) ⟨y,he.symm⟩
    obtain rfl:x=y:=(F i).injective he
    rfl⟩
  refine ⟨e.symm.toEmbedding.trans u,fun i => ?_⟩
  ext x
  change u (e.symm (e (i,x)))=_
  rw [Equiv.symm_apply_apply];rfl
set_option maxHeartbeats 1200000 in
lemma glue_channels [h:HFinite I] (F:(Arr I (sockets s)))
    (apart:∀ i j,i≠j→Socket.Apart (F i) (F j)) :
    ∃ k:Socket s, ∀ i:I,k.comp (channel s i)=F i:=by
  (have hfin:=h.out;revert hfin apart;refine (askSt (adB1 (adB1 (adB1 start I) s) F) _).use ?_;rintro ⟨⟨⟨_,I⟩,s⟩,F⟩ apart hf)
  exact @glueStdR I hf s F apart
set_option maxHeartbeats 1200000 in
lemma from_pair {f i:Socket s} (h:f.Apart i) :
    ∃ k:Socket s,k.comp (L s)=f∧k.comp (R s)=i:=by
  have:HFinite (fixed Bool):=inferInstance
  let F:(Arr (fixed Bool) (sockets s)):=(by refine (im (ad (ad (ad start s) i) f) _).pick ?_;exact (fun ρ b=>if b=true then ρ.1.2 else ρ.2))
  obtain ⟨k,e⟩:=glue_channels F (by
    unfold F
    have:=h.symm
    revert h this
    refine (askSt (adB1 (adB1 (adB1 start s) f) i) _).use ?_
    rintro ⟨⟨⟨_,s⟩,f⟩,i⟩ h this
    rintro (_|_) (_|_) n
    · exact (n rfl).elim
    · exact h
    · exact this
    · exact (n rfl).elim)
  refine ⟨k,?_⟩
  unfold F at e
  revert e
  refine (askSt (adB1 (adB1 (adB1 (adB1 start s) f) i) k) _).use ?_
  rintro ⟨⟨⟨⟨_,s⟩,f⟩,i⟩,k⟩ e
  exact ⟨e false,e true⟩
open NSA.Tiny in
private lemma sockApplyR {Γ:Type*} {D:Context Γ} {s:AlphabetH} {t:Γ→Alphabet}
    {f:Socket s} {F:∀ z,(t z).Socket} {j:Store s} {J:∀ z,(t z).Store}
    (hs:Val D s t) (hf:Val D f (a:=fun z=>(t z).Socket) F)
    (hj:Val D j (a:=fun z=>(t z).Store) J) :
    Val D (f j) (a:=fun z=>(t z).Store) (fun z=>F z (J z)):=by
  constructor
  intro r m h
  exact zr (zm (zm (zm zk (hs.get h)) (hf.get h)) (hj.get h))
open NSA.Tiny in
private lemma sockCompR {Γ:Type*} {D:Context Γ} {s:AlphabetH} {t:Γ→Alphabet}
    {f g:Socket s} {F G:∀ z,(t z).Socket}
    (hs:Val D s t) (hf:Val D f (a:=fun z=>(t z).Socket) F)
    (hg:Val D g (a:=fun z=>(t z).Socket) G) :
    Val D (f.comp g) (a:=fun z=>(t z).Socket) (fun z=>(G z).trans (F z)):=by
  constructor
  intro r m h
  exact zr (zm (zm (zm zk (hs.get h)) (hg.get h)) (hf.get h))
open NSA.Tiny in
private lemma sockOutsideR {Γ:Type*} {D:Context Γ} {s:AlphabetH} {t:Γ→Alphabet}
    {f:Socket s} {F:∀ z,(t z).Socket} {j:Store s} {J:∀ z,(t z).Store}
    (hs:Val D s t) (hf:Val D f (a:=fun z=>(t z).Socket) F)
    (hj:Val D j (a:=fun z=>(t z).Store) J) :
    Pin21.Rel D (j∈f.rangeᶜ) (fun z=>J z∉Set.range (F z)):=by
  constructor
  intro r m h
  have hf':NSA.Rep r f.range (fun i=>Set.range (F (m i))):=by
    exact zr (zm (zm zk (hs.get h)) (hf.get h))
  have hC:NSA.Rep r (f.rangeᶜ) (fun i=>(Set.range (F (m i)))ᶜ):=by
    exact zr (zm (zm zk (hs.get h)) hf')
  exact zq (F:=fun ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×Set ρ.2.Store)×ρ.1.2.Store=>ρ.2∈ρ.1.2)
    (zm (zm (zm zk (hs.get h)) hC) (hj.get h))
private lemma splitStdR {s:Alphabet} (l r i:s.Socket)
    (this:∀ ⦃x⦄, x∈Set.range l→x∉Set.range r) :
    ∃ k:s.Socket,i.trans k=r ∧ ∀ x∈(Set.range i)ᶜ,k x=l x:=by
  classical
  let k (x):=if h:x∈Set.range i then r h.choose else l x
  have inj:Function.Injective k:=by
    intro x y he;unfold k at he
    split at he <;> split at he
    · rename_i h g
      exact h.choose_spec.symm.trans ((congrArg i (r.injective he)).trans g.choose_spec)
    · exact (this (Set.mem_range_self y) ⟨_,he⟩).elim
    · exact (this (Set.mem_range_self x) ⟨_,he.symm⟩).elim
    · exact l.injective he
  refine ⟨⟨k,inj⟩, ?_,fun x m=>by dsimp only [k];exact dif_neg m⟩
  ext x
  have h:=Set.mem_range_self (f:=i) x
  change k (i x)=_
  unfold k;rw [dif_pos h]
  rw [i.injective h.choose_spec]
set_option maxHeartbeats 1200000 in
lemma socket_split (i:Socket s) :
    ∃ k:Socket s,k.comp i=R s ∧ ∀ j∈i.rangeᶜ,k j=L s j:=by
  classical
  generalize hL:L s=l
  generalize hR:R s=r
  have:l.Apart r:=hL ▸ hR ▸ LR
  let D:=adB1 (adB1 (adB1 (adB1 start s) l) r) i
  have hs:Val D s (a:=fun _=>Alphabet) (fun t=>t.1.1.1.2):=⟨fun g=>g.1.1.1.2⟩
  have hl:Val D l (a:=fun t=>t.1.1.1.2.Socket) (fun t=>t.1.1.2):=⟨fun g=>g.1.1.2⟩
  have hr:Val D r (a:=fun t=>t.1.1.1.2.Socket) (fun t=>t.1.2):=⟨fun g=>g.1.2⟩
  have hi:Val D i (a:=fun t=>t.1.1.1.2.Socket) (fun t=>t.2):=⟨fun g=>g.2⟩
  have hy:Val D (sockets s) (fun t=>t.1.1.1.2.Socket):=by exact typeV (pushV emptyV hs)
  have hu:Val D (stores s) (fun t=>t.1.1.1.2.Store):=by exact typeV (pushV emptyV hs)
  let ha:=askSt (adB1 (adB1 (adB1 (adB1 start s) l) r) i) (l.Apart r)
  revert this
  refine Claim.use (C:=D) ⟨_,impV ha.val (someV hy (fun k=>andV
    (eqV (sockCompR (prev hs) here (prev hi)) (prev hr))
    (everyV (prev hu) (fun j=>impV
      (sockOutsideR (prev (prev hs)) (prev (prev hi)) here)
      (eqV (sockApplyR (prev (prev hs)) here1 here)
        (sockApplyR (prev (prev hs)) (prev (prev hl)) here))))))⟩ ?_
  intro t h
  exact splitStdR (s:=t.1.1.1.2) t.1.1.2 t.1.2 t.2 h
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Pas Classical
variable {S:Obj.{0}} [HIdx S] {K G:Type} [Field K] [Group G]
  {ι:Type} (b:(Arr S (fixed ι)))
def blocks (s:Set ι):Op S K G:=mask (by refine (im (ad (ad start S) b) _).pick ?_;exact (fun ρ x=>ρ.2 x∈s))
def block (i:ι):Op S K G:=mask (by refine (im (ad (ad start S) b) _).pick ?_;exact (fun ρ x=>ρ.2 x=i))
lemma blocks_singleton (i:ι):blocks b {i}=(block b i:Op S K G):=by
  (refine (ask (ad (ad (ad start S) (idxDec (I:=S))) b) _).use ?_;rintro ⟨⟨⟨_,S⟩,cap1⟩,b⟩;letI:=cap1)
  rfl
@[simp] lemma blocks_univ:blocks b Set.univ=(1:Op S K G):=by
  rw [← mask_true,blocks]
  congr 1;(refine (ask (ad (ad start S) b) _).use ?_;rintro ⟨⟨_,S⟩,b⟩);rfl
@[simp] lemma blocks_empty:blocks b ∅ = (0:Op S K G):=by
  rw [← mask_false,blocks]
  congr 1;(refine (ask (ad (ad start S) b) _).use ?_;rintro ⟨⟨_,S⟩,b⟩);rfl
lemma blocks_mul (s t:Set ι) :
    blocks b s*blocks b t=(blocks b (s ∩ t):Op S K G):=by
  rw [blocks,blocks,mask_mul,blocks]
  congr 1
  (refine (ask (ad (ad start S) b) _).use ?_;rintro ⟨⟨_,S⟩,b⟩);rfl
lemma blocks_mul_block (s:Set ι) (i:ι) [Decidable (i∈s)] :
    blocks b s*block b i=(if i∈s then block b i else 0:Op S K G):=by
  rw [← blocks_singleton,blocks_mul]
  split_ifs with h
  · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h)]
  · rw [Set.inter_singleton_of_notMem h,blocks_empty]
lemma block_mul_blocks (i:ι) (s:Set ι) [Decidable (i∈s)] :
    block b i*blocks b s=(if i∈s then block b i else 0:Op S K G):=by
  rw [← blocks_mul_block]
  exact (mask_commute ..).eq
lemma block_mul [DecidableEq ι] (i j:ι) :
    block b i*block b j=(if i=j then block b i else 0:Op S K G):=by
  rw [← blocks_singleton b j,block_mul_blocks]
  simp
@[simp] lemma block_idem (i:ι) :
    block b i*block b i=(block b i:Op S K G):=mask_idem _
private lemma blocksUnionStdR {S:Type} [DecidableEq S] (b:S→ι) {s t:Set ι} (h:Disjoint s t) :
    (Matrix.diagonal (fun i => @ite (MonoidAlgebra K G) (b i∈s ∪ t) (Classical.propDecidable _) 1 0)) =
    Matrix.diagonal (fun i => @ite (MonoidAlgebra K G) (b i∈s) (Classical.propDecidable _) 1 0) +
    Matrix.diagonal (fun i => @ite (MonoidAlgebra K G) (b i∈t) (Classical.propDecidable _) 1 0):=by
  rw [Matrix.diagonal_add]
  congr 1
  funext x
  by_cases hx:b x∈s
  · simp [hx,Set.disjoint_left.mp h hx]
  simp [hx]
set_option maxHeartbeats 1200000 in
lemma blocks_union {s t:Set ι} (h:Disjoint s t) :
    blocks b (s ∪ t)=(blocks b s+blocks b t:Op S K G):=by
  (refine (ask (ad (ad (ad start S) (idxDec (I:=S))) b) _).use ?_;rintro ⟨⟨⟨_,S⟩,cap1⟩,b⟩;letI:=cap1)
  exact @blocksUnionStdR K G _ _ ι _ cap1 b s t h
lemma finset_sum_block (s:Finset ι) :
    ∑ i∈s,block b i=(blocks b ↑s:Op S K G):=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi,ih,Finset.coe_insert, ← Set.singleton_union,
        blocks_union _ (by simpa),blocks_singleton]
lemma sum_block [Fintype ι] : ∑ i,block b i=(1:Op S K G):=by
  rw [finset_sum_block,Finset.coe_univ,blocks_univ]
variable (i:ι)
lemma coeff_block_mul (A:Op S K G) (x y:S) (g:Hy G) :
    (block b i*A).coeff x y g=if b x=std i then A.coeff x y g else 0:=by
  have tie (x:S):x∈(by refine (im (ad (ad start S) b) (IPred S)).pick ?_;exact (fun ρ j=>ρ.2 j=i):IPred S)↔b x=std i:=by
    refine (askSt (adB1 (adB1 (adB1 start S) b) x) _).use ?_
    rintro ⟨⟨⟨_,S⟩,b⟩,x⟩
    exact Iff.rfl
  rw [block,coeff_mask_mul]
  exact if_congr (tie x) rfl rfl
lemma coeff_mul_block (A:Op S K G) (x y:S) (g:Hy G) :
    (A*block b i).coeff x y g=if b y=std i then A.coeff x y g else 0:=by
  have tie (x:S):x∈(by refine (im (ad (ad start S) b) (IPred S)).pick ?_;exact (fun ρ j=>ρ.2 j=i):IPred S)↔b x=std i:=by
    refine (askSt (adB1 (adB1 (adB1 start S) b) x) _).use ?_
    rintro ⟨⟨⟨_,S⟩,b⟩,x⟩
    exact Iff.rfl
  rw [block,coeff_mul_mask]
  exact if_congr (tie y) rfl rfl
@[simp] lemma pure_block:(block b i:Op S K G).Pure:=pure_mask _
@[simp] lemma good_block [NumberField K] (n:(fixed ℕ)) :
    (block b i:Op S K G).Good n:=good_mask _
@[simp] lemma cost_block [NumberField K] (n:(fixed ℕ)) :
    (block b i:Op S K G).cost n=0:=cost_mask ..
@[simp] lemma rat_block [NumberField K] (n:(fixed ℕ)) :
    (block b i:Op S K G).Rat n:=rat_mask _
variable (s:Set ι)
@[simp] lemma pure_blocks:(blocks b s:Op S K G).Pure:=pure_mask _
@[simp] lemma good_blocks [NumberField K] (n:(fixed ℕ)) :
    (blocks b s:Op S K G).Good n:=good_mask _
@[simp] lemma cost_blocks [NumberField K] (n:(fixed ℕ)) :
    (blocks b s:Op S K G).cost n=0:=cost_mask ..
@[simp] lemma rat_blocks [NumberField K] (n:(fixed ℕ)) :
    (blocks b s:Op S K G).Rat n:=rat_mask _
lemma block_commute {ι':Type} (b':(Arr S (fixed ι'))) (i':ι') :
    Commute (block b i) (block b' i':Op S K G):=mask_commute ..
lemma block_zero (j:ι) (A:Op S K G)
    (h:∀ x y g,b x=std i→b y=std j→A.coeff x y g=0) :
    block b i*A*block b j=0:=by
  apply ext;intro x y g
  rw [coeff_mul_block,coeff_block_mul,coeff_zero]
  split_ifs with hy hx
  · exact h _ _ _ hx hy
  · rfl
  · rfl
variable {T:Obj.{0}} [HIdx T] (p:HP T S)
lemma inflate_block :
    inflate p (block b i)=(block (icomp b (hpGet p)) i:Op T K G):=by
  rw [block,inflate_mask,block]
  congr 1;(refine (ask (ad (ad (ad (ad start T) S) b) p) _).use ?_;rintro ⟨⟨⟨⟨_,T⟩,S⟩,b⟩,p⟩);rfl
lemma inflate_blocks :
    inflate p (blocks b s)=(blocks (icomp b (hpGet p)) s:Op T K G):=by
  rw [blocks,inflate_mask,blocks]
  congr 1;(refine (ask (ad (ad (ad (ad start T) S) b) p) _).use ?_;rintro ⟨⟨⟨⟨_,T⟩,S⟩,b⟩,p⟩);rfl
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Growth
open Op
variable {K:Type} [Field K] [NumberField K]
variable (n:(fixed ℕ)) (p:Nat.Primes) (d e:ℝ)
private lemma repQscalarR {j:NSA.ShelfModel.Stage} {z:Sample→ℤ}
    (h:NSA.Rep j (qExponent n p d) z) :
    NSA.Rep j (qScalar n p d:Hy K) (fun i=>(p.val:K)^z i):=by
  exact zr (zm zk h)
private lemma repQlogR {j:NSA.ShelfModel.Stage} {z:Sample→ℤ}
    (h:NSA.Rep j (qExponent n p d) z) :
    NSA.Rep j (qLog n p d) (fun i=>(z i:ℝ)*Real.log p.val) :=
  pm (phint h) (rep_std j (Real.log p.val))
private lemma repVnR {j:NSA.ShelfModel.Stage} {q:Nat.Primes} (v:FinEmb K q) {x:Hy K} {X:Sample→K}
    (h:NSA.Rep j x X):NSA.Rep j (vn v x) (fun i => ‖v (X i)‖):=by
  exact zr (zm zk h)
@[simp] theorem qScalar_zero:(qScalar n p 0:Hy K)=1:=by
  have h:NSA.Rep .first (qExponent n p 0) (fun _=>(0:ℤ)):=by rw [map_zero];exact rep_std _ _
  exact ((repQscalarR n p 0 h).eq_iff (rep_std .first (1:K))).mpr
    (Filter.Eventually.of_forall fun _=>zpow_zero _)
lemma qScalar_add:(qScalar n p (d+e):Hy K)=qScalar n p d*qScalar n p e:=by
  obtain ⟨j,x,y,hx,hy⟩:=pair_rep_hy (qExponent n p d) (qExponent n p e)
  have h:NSA.Rep j (qExponent n p (d+e)) (fun i=>x i+y i):=by
    rw [map_add];exact Lift.rep_map₂ (· + ·) hx hy
  exact ((repQscalarR n p _ h).eq_iff (pm (repQscalarR n p d hx) (repQscalarR n p e hy))).mpr
    (Filter.Eventually.of_forall fun i=>zpow_add₀ (by exact_mod_cast p.property.ne_zero) _ _)
lemma qScalar_neg:(qScalar n p (-d):Hy K)=(qScalar n p d)⁻¹:=by
  obtain ⟨j,x,hx⟩:=exists_rep_hy (qExponent n p d)
  have h:NSA.Rep j (qExponent n p (-d)) (fun i => -x i):=by rw [map_neg];exact pn hx
  exact ((repQscalarR n p _ h).eq_iff (Lift.rep_map (fun a:K=>a⁻¹) (repQscalarR n p d hx))).mpr
    (Filter.Eventually.of_forall fun _=>zpow_neg _ _)
private lemma exp_zpow_log (p:Nat.Primes) (k:ℤ) :
    Real.exp ((k:ℝ)*Real.log p.val)=(p.val:ℝ)^k:=by
  have hp:0<(p.val:ℝ):=by exact_mod_cast p.property.pos
  rw [←Real.log_zpow,Real.exp_log (zpow_pos hp _)]
lemma qScalar_arch :
    (readProp ((_:(_:PUnit.{1})×K)×ℝ) (fun ρ=>∀ (v:Arch K), ‖v ρ.1.2‖ = Real.exp ρ.2) (Prog.push _ (fun ρ=>ℝ) _ (Prog.push _ (fun ρ=>K) _ Prog.empty (qScalar n p d:Hy K)) (qLog n p d))):=by
  obtain ⟨j,x,hx⟩:=exists_rep_hy (qExponent n p d)
  refine (zq (F:=fun ρ:(_:(_:PUnit.{1})×K)×ℝ=>∀ v:Arch K, ‖v ρ.1.2‖ = Real.exp ρ.2)
    (zm (zm zk (repQscalarR (K:=K) n p d hx)) (repQlogR n p d hx))).mpr ?_
  refine Filter.Eventually.of_forall fun i => ?_
  change ∀ v:Arch K, ‖v ((p.val:K)^x i)‖ = Real.exp ((x i:ℝ)*Real.log p.val)
  intro v
  rw [exp_zpow_log,map_zpow₀,map_natCast,norm_zpow,Complex.norm_natCast]
lemma vn_qScalar (v:FinEmb K p) :
    vn v (qScalar n p d)=hexp (-qLog n p d):=by
  obtain ⟨j,x,hx⟩:=exists_rep_hy (qExponent n p d)
  refine ((repVnR v (repQscalarR n p d hx)).eq_iff
    (Lift.rep_map Real.exp (pn (repQlogR n p d hx)))).mpr (Filter.Eventually.of_forall fun i => ?_)
  rw [Real.exp_neg,exp_zpow_log,map_zpow₀,map_natCast,norm_zpow,cp_norm_p,inv_zpow]
lemma cp_unit_other (p q:Nat.Primes) (h:p≠q) : ‖(p.val:Cp q)‖ = 1 :=
  cp_norm_nat_unit.mpr fun hd=>h (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hd).symm)
lemma vn_qScalar_other {q:Nat.Primes} (v:FinEmb K q) (h:p≠q) :
    vn v (qScalar n p d)=1:=by
  obtain ⟨j,x,hx⟩:=exists_rep_hy (qExponent n p d)
  refine ((repVnR v (repQscalarR n p d hx)).eq_iff (rep_std j (1:ℝ))).mpr
    (Filter.Eventually.of_forall fun i => ?_)
  rw [map_zpow₀,map_natCast,norm_zpow,cp_unit_other p q h,one_zpow]
lemma qScalar_archBdd:archBdd (qScalar n p d:Hy K) (qLog n p d):=by
  have h:=qScalar_arch (K:=K) n p d
  (suffices q7:∀ (capture:K) (capture_1:ℝ),(∀ (v:Arch K), ‖v capture‖ = Real.exp capture_1) → ∀ (v:Arch K), ‖v capture‖ ≤ Real.exp capture_1 by exact (zc (fun w0=>(zx (qScalar n p d:Hy K) (zs (K)) (fun w1 w2=>(zx (qLog n p d) (zs (ℝ)) (fun w3 w4=>(zp (h) (zq (zm (zm zk w2) w4)) (fun w5 w6=>(zb (zf (zq (zm (zm zk (w2.reidx w5)) (w4.reidx w5))) (fun w7=>(@q7 (w1 (w5.run w7)) (w3 (w5.run w7)) (w6 w7))))))))))))));intro capture capture h
  exact fun v=>(h v).le
lemma qScalar_hIntegral {n:(fixed ℕ)} (hn:(Much 2 1 ((n:(fixed ℝ))))) (p:Nat.Primes) {d:ℝ} (hd:0≤d) :
    hIntegral (qScalar n p d:Hy K):=by
  have h:=qExponent_nonneg hn p hd
  unfold qScalar
  (suffices q7:∀ (capture:ℤ),0≤capture→IsIntegral ℤ ((p.val:K)^capture) by exact (zc (fun w0=>(dischargeFixed _ _ _ (qExponent n p d) _ (zs (ℤ)) (fun w1 w2=>(zp (h) (ple (zs (0)) w2) (fun w3 w4=>(zb (zf (zq (zm zk (by exact zr (zm zk (w2.reidx w3))))) (fun w5=>(@q7 (w1 (w3.run w5)) (w4 w5))))))))))));intro capture h
  rw [←Int.toNat_of_nonneg h,zpow_natCast]
  exact (isIntegral_natCast _).pow _
namespace Op
variable {S:NSA.Obj.{0}} {G:Type} [Group G] [HIdx S]
@[simp] theorem scalar_qpow:(qpow n p d:Op S K G).Scalar:=scalar_scalar _
@[simp] theorem pure_qpow:(qpow n p d:Op S K G).Pure:=pure_scalar _
lemma qpow_commute (A:Op S K G):Commute (qpow n p d) A:=scalar_commute _ _
@[simp] theorem qpow_zero:qpow n p 0=(1:Op S K G):=by simp [qpow]
lemma qpow_add:qpow n p (d+e)=(qpow n p d*qpow n p e:Op S K G):=by
  simp [qpow,qScalar_add,scalar_mul]
@[simp] theorem qpow_neg_mul:qpow n p (-d)*qpow n p d=(1:Op S K G):=by
  rw [←qpow_add];simp
@[simp] theorem qpow_mul_neg:qpow n p d*qpow n p (-d)=(1:Op S K G):=by
  rw [←qpow_add];simp
@[simp] theorem qpow_left_neg (A:Op S K G) :
    qpow n p (-d)*(qpow n p d*A)=A:=by rw [←mul_assoc,qpow_neg_mul,one_mul]
@[simp] theorem qpow_left_neg' (A:Op S K G) :
    qpow n p d*(qpow n p (-d)*A)=A:=by rw [←mul_assoc,qpow_mul_neg,one_mul]
lemma integralAt_qpow_other {q:Nat.Primes} (v:FinEmb K q) (h:p≠q) :
    (qpow n p d:Op S K G).IntegralAt v :=
  integralAt_scalar (vn_qScalar_other n p d v h).le
lemma bdd_qpow:(qpow n p d:Op S K G).Bdd (qLog n p d) :=
  bdd_scalar (qScalar_archBdd ..)
lemma logHouse_qpow [Nonempty S] :
    (qpow n p d:Op S K G).logHouse=max 0 (qLog n p d):=by
  let Q:=(qpow n p d:Op S K G)
  refine le_antisymm (logHouse_le_iff.mpr ⟨le_max_left ..,
    (bdd_qpow ..).mono (le_max_right ..)⟩) (max_le Q.logHouse_nonneg ?_)
  have h:=bdd_scalar_iff.mp Q.bdd_logHouse
  have e:=qScalar_arch (K:=K) n p d
  obtain ⟨j,x,t,hx,ht⟩:=pair_rep_hy (qExponent n p d) Q.logHouse
  have hs:=repQscalarR (K:=K) n p d hx
  have hl:=repQlogR n p d hx
  have he:=(zq (F:=fun ρ:(_:(_:PUnit.{1})×K)×ℝ =>
    ∀ v:Arch K, ‖v ρ.1.2‖ = Real.exp ρ.2) (zm (zm zk hs) hl)).mp e
  have hb:=(zq (F:=fun ρ:(_:(_:PUnit.{1})×K)×ℝ =>
    ∀ v:Arch K, ‖v ρ.1.2‖ ≤ Real.exp ρ.2) (zm (zm zk hs) ht)).mp h
  refine (ple hl ht).mpr ((he.and hb).mono ?_)
  rintro i ⟨e,h⟩
  obtain ⟨v⟩:Nonempty (Arch K):=inferInstance
  exact Real.exp_le_exp.mp ((e v).symm.le.trans (h v))
variable [Fits S n]
lemma integral_qpow {d:ℝ} (hd:0≤d):(qpow n p d:Op S K G).Integral :=
  integral_scalar (qScalar_hIntegral (Fits.large S) p hd)
lemma good_qpow {d:ℝ} (hd:0≤d):(qpow n p d:Op S K G).Good n :=
  ((bdd_qpow n p d).good (pure_qpow ..).supp (integral_qpow n p hd)
    (qLog_hasSt (Fits.large S) p d) hd).1
lemma cost_qpow_max [Nonempty S]:(qpow n p d:Op S K G).cost n=max 0 d:=by
  rw [cost,logHouse_qpow, ←max_div_div_right (cast_nonneg n),zero_div]
  exact (HasSt.zero.max (qLog_hasSt (Fits.large S) p d)).sts_eq
lemma cost_qpow [Nonempty S] {d:ℝ} (hd:0≤d) :
    (qpow n p d:Op S K G).cost n=d:=by rw [cost_qpow_max,max_eq_right hd]
@[simp] theorem rat_qpow:(qpow n p d:Op S K G).Rat n:=by
  rcases le_total 0 d with hd|hd
  · exact (good_qpow n p hd).rat
  · rw [←neg_neg d,qpow,qScalar_neg]
    exact (good_qpow n p (neg_nonneg.mpr hd)).rat.inv
end Op
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth Classical
variable {s:AlphabetH} {a b:Target s}
def see (r:Sensor a) (d:(fixed ℝ)) (x:Expr a):Claim s:=(by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start s) a) r) d) x) _).pick ?_;exact (fun ρ=>{ target:=ρ.1.1.1.2,sensor:=ρ.1.1.2,offset:=ρ.1.2,expr:=ρ.2 }))
namespace Claim
variable (c:Claim s)
def target:Target s:=(by refine (imB1 (adB1 (adB1 start s) c) _).pick ?_;exact (fun ρ=>ρ.2.target))
def sensor:Sensor c.target:=(by refine (imB1 (adB1 (adB1 start s) c) _).pick ?_;exact (fun ρ=>ρ.2.sensor))
def offset:(fixed ℝ):=(by refine (imB1 (adB1 (adB1 start s) c) _).pick ?_;exact (fun ρ=>ρ.2.offset))
def expr:Expr c.target:=(by refine (imB1 (adB1 (adB1 start s) c) _).pick ?_;exact (fun ρ=>ρ.2.expr))
lemma eta:see c.sensor c.offset c.expr=c:=by (refine (askSt (adB1 (adB1 start s) c) _).use ?_;rintro ⟨⟨_,s⟩,c⟩);rfl
lemma form:∃ a r d, ∃ x:Expr a,c=see r d x:=⟨_,_,_,_,c.eta.symm⟩
def Has (P:(a:Target s)→Sensor a→(fixed ℝ)→Expr a→Prop) (c:Claim s) :=
  P _ c.sensor c.offset c.expr
open NSA.Tiny in
private lemma repSeeR {j:NSA.ShelfModel.Stage} {P:NSA.ShelfModel.Sample→Alphabet}
    {A:∀ i,(P i).Target} {R:∀ i,(P i).Sensor (A i)}
    {X:∀ i,(P i).Expr (A i)} {D:NSA.ShelfModel.Sample→ℝ}
    {r:Sensor a} {d:fixed ℝ} {x:Expr a}
    (hs:NSA.Rep j s P) (ha:NSA.Rep j a A) (hr:NSA.Rep j r R)
    (hd:NSA.Rep j d D) (hx:NSA.Rep j x X) :
    NSA.Rep j (see r d x) (fun i=>(⟨A i,R i,D i,X i⟩:(P i).Claim)):=by
  exact zr (zm (zm (zm (zm (zm zk hs) ha) hr) hd) hx)
lemma injective {r t:Sensor a} {d e:(fixed ℝ)} {x y}
    (h:see r d x=see t e y):r=t∧d=e∧x=y:=by
  let C:=adB1 (adB1 (adB1 (adB1 (adB1 start s) a) r) d) x
  obtain ⟨j,m,w⟩:=C.ok
  have rs:=w.1.1.1.1.2
  have ra:=w.1.1.1.2
  have rr:=w.1.1.2
  have rd:=w.1.2
  have rx:=w.2
  obtain ⟨u,T,rt⟩:=rr.type.exists_rep t
  obtain ⟨v,E,re⟩:=(rd.type.reidx u).exists_rep e
  obtain ⟨l,Y,hy⟩:=((rx.type.reidx u).reidx v).exists_rep y
  have hs:=((rs.reidx u).reidx v).reidx l
  have ha:=((ra.reidx u).reidx v).reidx l
  have hr:=((rr.reidx u).reidx v).reidx l
  have hd:=((rd.reidx u).reidx v).reidx l
  have hx:=((rx.reidx u).reidx v).reidx l
  have ht:=(rt.reidx v).reidx l
  have he:=re.reidx l
  have q:=((repSeeR hs ha hr hd hx).eq_iff (repSeeR hs ha ht he hy)).mp h
  refine ⟨(hr.eq_iff ht).mpr (q.mono fun i hi => ?_),(hd.eq_iff he).mpr (q.mono fun i hi => ?_),
    (hx.eq_iff hy).mpr (q.mono fun i hi => ?_)⟩
  all_goals simp only [Alphabet.Claim.mk.injEq,true_and,heq_eq_eq] at hi
  · exact hi.1
  · exact hi.2.1
  · exact hi.2.2
@[simp] theorem target_see (r:Sensor a) (d) (x):(see r d x).target=a:=by (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start s) a) r) d) x) _).use ?_;rintro ⟨⟨⟨⟨⟨_,s⟩,a⟩,r⟩,d⟩,x⟩);rfl
@[simp] theorem has_see {P} {r:Sensor a} {d} {x}:Has P (see r d x)↔P a r d x:=by
  generalize h:see r d x=c'
  obtain rfl:a=c'.target:=by simp [← h]
  obtain ⟨rfl,rfl,rfl⟩:=injective (h.trans c'.eta.symm)
  rfl
end Claim
namespace Op
variable (u v:Op s)
def run (c:Claim s):Claim s:=(by refine (imB1 (adB1 (adB1 (adB1 start s) u) c) _).pick ?_;exact (fun ρ=>Alphabet.Op.claim ρ.1.2 ρ.2))
def load (g:Guard s):Guard s:=(by refine (imB1 (adB1 (adB1 (adB1 start s) u) g) _).pick ?_;exact (fun ρ=>Alphabet.Op.load ρ.1.2 ρ.2))
open NSA.Tiny in
@[simp] theorem run_see (r:Sensor a) (d) (x) :
    u.run (see r d x)=see r d ((OAI.NumberTheory.EllipticRank.Engine.Op.act u x)):=by
  let C:=adB1 (adB1 (adB1 (adB1 (adB1 start s) a) r) d) x
  obtain ⟨j,m,w⟩:=C.ok
  have rs:=w.1.1.1.1.2
  have rd:=w.1.2
  have opR:NSA.Rep j (ops s) (fun i=>(m i).1.1.1.1.2.Op):=by exact zt (zm zk rs)
  obtain ⟨l,U,hu⟩:=opR.exists_rep u
  have hs:=rs.reidx l
  have ha:=w.1.1.1.2.reidx l
  have hr:=w.1.1.2.reidx l
  have hd:=rd.reidx l
  have hx:=w.2.reidx l
  have hc:=Claim.repSeeR hs ha hr hd hx
  have hrun:NSA.Rep l.stage (u.run (see r d x))
      (fun i=>Alphabet.Op.claim (U i) ⟨(m (l i)).1.1.1.2,(m (l i)).1.1.2,(m (l i)).1.2,(m (l i)).2⟩):=by
    exact zr (zm (zm (zm zk hs) hu) hc)
  have hact:NSA.Rep l.stage (u.act x) (fun i=>U i _ (m (l i)).2):=by
    exact zr (zm (zm (zm (zm zk hs) ha) hu) hx)
  exact (hrun.eq_iff (Claim.repSeeR hs ha hr hd hact)).mpr (Filter.Eventually.of_forall fun _=>rfl)
end Op
namespace Op
variable (u v:Op s)
lemma mem_load {c} {g}:c∈(OAI.NumberTheory.EllipticRank.Engine.Op.load u g) ↔ ∃ c'∈g,u.run c'=c:=by
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start s) u) g) c) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,u⟩,g⟩,c⟩);exact Finset.mem_image
lemma run_mem {g} {c} (h:c∈g):u.run c∈(OAI.NumberTheory.EllipticRank.Engine.Op.load u g):=u.mem_load.mpr ⟨_,h,rfl⟩
@[simp] theorem load_sup (g h):(OAI.NumberTheory.EllipticRank.Engine.Op.load u ((g⊔h)))=(OAI.NumberTheory.EllipticRank.Engine.Op.load u g)⊔(OAI.NumberTheory.EllipticRank.Engine.Op.load u h):=by
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start s) u) g) h) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,u⟩,g⟩,h⟩);exact Finset.image_union ..
@[simp] theorem load_only (c):(OAI.NumberTheory.EllipticRank.Engine.Op.load u ({c})) = {u.run c}:=by
  apply HFinset.ext
  intro t
  simp only [mem_load,HFinset.mem_singleton,exists_eq_left]
  exact eq_comm
@[simp] theorem mul_load (g):(OAI.NumberTheory.EllipticRank.Engine.Op.load ((u*v)) g)=(OAI.NumberTheory.EllipticRank.Engine.Op.load u ((OAI.NumberTheory.EllipticRank.Engine.Op.load v g))):=by
  apply HFinset.ext
  intro c
  rw [mem_load,mem_load]
  have step (t:Claim s):(u*v).run t=u.run (v.run t):=by
    obtain ⟨a,r,d,x,rfl⟩:=t.form
    rw [run_see,run_see,run_see,mul_act]
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨_,v.run_mem h,(step t).symm⟩
  · rintro ⟨b,h,rfl⟩
    obtain ⟨t,ht,rfl⟩:=v.mem_load.mp h
    exact ⟨_,ht,step t⟩
@[simp] theorem one_load (g:Guard s):(OAI.NumberTheory.EllipticRank.Engine.Op.load ((1:Op s)) g)=g:=by
  apply HFinset.ext
  intro c
  have step (t:Claim s):(1:Op s).run t=t:=by
    obtain ⟨a,r,d,x,rfl⟩:=t.form
    rw [run_see,one_act]
  simp only [mem_load,step,exists_eq_right]
end Op
namespace Op
variable {u v:Op s} {g h:Guard s}
lemma load_mono (l:g≤h):(OAI.NumberTheory.EllipticRank.Engine.Op.load u g)≤(OAI.NumberTheory.EllipticRank.Engine.Op.load u h):=by
  apply sup_eq_right.mp
  rw [← load_sup,sup_eq_right.mpr l]
lemma load_congr (e:∀ c∈g,u.run c=v.run c):(OAI.NumberTheory.EllipticRank.Engine.Op.load u g)=(OAI.NumberTheory.EllipticRank.Engine.Op.load v g):=by
  apply HFinset.ext
  intro c
  rw [mem_load,mem_load]
  exact exists_congr fun b=>and_congr_right fun h=>by rw [e b h]
end Op
def Claim.shift (c:Claim s) (d:(fixed ℝ)):Claim s:=(by refine (imB1 (adB1 (adB1 (adB1 start s) d) c) _).pick ?_;exact (fun ρ=>Alphabet.Claim.shift ρ.1.2 ρ.2))
def Guard.shift (g:Guard s) (d:(fixed ℝ)):Guard s:=(by refine (imB1 (adB1 (adB1 (adB1 start s) d) g) _).pick ?_;exact (fun ρ=>Alphabet.Guard.shift ρ.1.2 ρ.2))
open NSA.Tiny in
@[simp] theorem shift_see (r:Sensor a) (d x) (e:(fixed ℝ)) :
    (see r d x).shift e=see r (d+e) x:=by
  let C:=adB1 (adB1 (adB1 (adB1 (adB1 start s) a) r) d) x
  obtain ⟨j,m,w⟩:=C.ok
  have rs:=w.1.1.1.1.2
  have rd:=w.1.2
  obtain ⟨l,E,he⟩:=rd.type.exists_rep e
  have hs:=rs.reidx l
  have ha:=w.1.1.1.2.reidx l
  have hr:=w.1.1.2.reidx l
  have hd:=rd.reidx l
  have hx:=w.2.reidx l
  have hc:=Claim.repSeeR hs ha hr hd hx
  have ht:NSA.Rep l.stage ((see r d x).shift e)
      (fun i=>Alphabet.Claim.shift (E i) ⟨(m (l i)).1.1.1.2,(m (l i)).1.1.2,(m (l i)).1.2,(m (l i)).2⟩):=by
    exact zr (zm (zm (zm zk hs) he) hc)
  exact (ht.eq_iff (Claim.repSeeR hs ha hr (pa hd he) hx)).mpr (Filter.Eventually.of_forall fun _=>rfl)
namespace Guard
variable (g h:Guard s) (d e:(fixed ℝ))
lemma mem_shift {c}:c∈g.shift d ↔ ∃ b∈g,Claim.shift b d=c:=by
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start s) d) g) c) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,d⟩,g⟩,c⟩);exact Finset.mem_image
@[simp] theorem sup_shift:(g⊔h).shift d=g.shift d⊔h.shift d:=by
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start s) d) g) h) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,d⟩,g⟩,h⟩);exact Finset.image_union ..
@[simp] theorem only_shift (c:Claim s):({c}:Guard s).shift d = {c.shift d}:=by
  apply HFinset.ext
  intro t
  simp only [mem_shift,HFinset.mem_singleton,exists_eq_left]
  exact eq_comm
@[simp] theorem shift_shift:(g.shift d).shift e=g.shift (d+e):=by
  have step (c:Claim s):(c.shift d).shift e=c.shift (d+e):=by
    obtain ⟨a,r,f,x,rfl⟩:=c.form
    rw [shift_see,shift_see,shift_see,add_assoc]
  apply HFinset.ext
  intro c
  rw [mem_shift,mem_shift]
  constructor
  · rintro ⟨b,m,rfl⟩
    obtain ⟨t,h,rfl⟩:=(g.mem_shift d).mp m
    exact ⟨_,h,(step t).symm⟩
  · rintro ⟨b,m,rfl⟩
    exact ⟨_,(g.mem_shift d).mpr ⟨_,m,rfl⟩,step b⟩
@[simp] theorem shift_zero:g.shift 0=g:=by
  have step (c:Claim s):c.shift 0=c:=by
    obtain ⟨a,r,f,x,rfl⟩:=c.form
    rw [shift_see,add_zero]
  apply HFinset.ext
  intro c
  simp only [mem_shift,step,exists_eq_right]
lemma load_shift (u:Op s):(OAI.NumberTheory.EllipticRank.Engine.Op.load u (g.shift d))=((OAI.NumberTheory.EllipticRank.Engine.Op.load u g)).shift d:=by
  have step (c:Claim s):u.run (c.shift d)=(u.run c).shift d:=by
    obtain ⟨a,r,f,x,rfl⟩:=c.form
    rw [shift_see,Op.run_see,Op.run_see,shift_see]
  apply HFinset.ext
  intro c
  rw [Op.mem_load,mem_shift]
  constructor
  · rintro ⟨b,h,rfl⟩
    obtain ⟨t,m,rfl⟩:=(g.mem_shift d).mp h
    exact ⟨_,u.run_mem m,(step t).symm⟩
  · rintro ⟨b,h,rfl⟩
    obtain ⟨t,m,rfl⟩:=u.mem_load.mp h
    exact ⟨_,(g.mem_shift d).mpr ⟨_,m,rfl⟩,step t⟩
def move (g:Guard s) (f:Socket s) (d:(fixed ℝ)):Guard s :=
  ((OAI.NumberTheory.EllipticRank.Engine.Op.load (post f d) g)).shift d
lemma move_move (f i:Socket s) :
    (g.move f d).move i e=g.move (i.comp f) (e+d):=by
  simp only [move,load_shift,shift_shift, ← Op.mul_load,Op.post_mul_post,add_comm d]
end Guard
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Pas
variable {S A:Obj.{0}} {k:(fixed ℕ)} {N:ℕ} [NeZero N]
lemma bucket_perm (hk:std N ∣ k) (i j:Fin N) :
    ∃ σ:HPerm (HFin k), ∀ x,bucket N k x=std i↔bucket N k (σ x)=std j:=by
  (revert hk;refine (askSt (adB1 start k) _).use ?_;rintro ⟨_,k⟩ hk)
  obtain ⟨σ,hσ⟩:=bucketStd_perm hk (Equiv.swap i j)
  exact ⟨σ,fun _=>by simp [hσ, ← Equiv.eq_symm_apply]⟩
namespace Op
variable {K G:Type} [Field K] [Group G] [HIdx S]
open NSA.Tiny in
private lemma repInflateR {j:NSA.ShelfModel.Stage} {T U:NSA.ShelfModel.Sample→Type}
    {P:∀ i,Port (T i) (U i)} {M:∀ i,Matrix (U i) (U i) (MonoidAlgebra K G)}
    {p:HP S A} {m:Op A K G}
    (ht:NSA.Rep j S T) (hu:NSA.Rep j A U) (hp:NSA.Rep j p P) (hm:NSA.Rep j m M) :
    NSA.Rep j (inflate p m) (fun i=>Port.infM (P i) (M i)):=by
  exact zr (zm (zm (zm (zm zk ht) hu) hp) hm)
open NSA.Tiny in
private lemma repPermR {j:NSA.ShelfModel.Stage} {T:NSA.ShelfModel.Sample→Type}
    {P:∀ i,T i ≃ T i} {D:∀ i,DecidableEq (T i)} {σ:HPerm S}
    (ht:NSA.Rep j S T) (hp:NSA.Rep j σ P) (hd:NSA.Rep j (idxDec (I:=S)) D) :
    NSA.Rep j (perm σ:Op S K G) (fun i => @Matrix.of (T i) (T i) (MonoidAlgebra K G)
      (fun x y => @ite _ (x=P i y) (D i x (P i y)) 1 0)):=by
  exact zr (zm (zm (zm zk ht) hp) hd)
open NSA.Tiny in
lemma perm_on [HIdx A] (p:HP S A) (σ:HPerm A) :
    ∃ π:HPerm S,inflate p (perm σ)=(perm π:Op S K G):=by
  have witness {S A:Type} (p:Port S A) (σ:A ≃ A)
      [DecidableEq A] [DecidableEq S] :
      ∃ π:S ≃ S,Port.infM p (Matrix.of fun i j=>if i=σ j then (1:MonoidAlgebra K G) else 0) =
        Matrix.of fun i j=>if i=π j then 1 else 0:=by
    refine ⟨⟨fun x=>p.put x (σ (p.get x)),fun x=>p.put x (σ.symm (p.get x)),
      by intro;simp,by intro;simp⟩, ?_⟩
    apply Matrix.ext
    intro x y
    have:p.Fiber x y∧p.get x=σ (p.get y)↔x=p.put y (σ (p.get y)) :=
      ⟨by rintro ⟨h,k⟩;rw [← k];exact Eq.symm h.symm,
       by intro h;rw [h];exact ⟨(p.fiber_put ..).symm,by simp⟩⟩
    simp [Port.infM,Port.vary, ← ite_and,this]
  let C:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) p) σ) (idxDec (I:=A))) (idxDec (I:=S))
  obtain ⟨j,m,w⟩:=C.ok
  have hs:=w.1.1.1.1.1.2
  have ha:=w.1.1.1.1.2
  have hp:=w.1.1.1.2
  have hv:=w.1.1.2
  choose piVar hpiVar using fun i => @witness _ _ (m i).1.1.1.2 (m i).1.1.2 (m i).1.2 (m i).2
  obtain ⟨π,H⟩:=(rep_equiv hs hs).exists_represented piVar
  refine ⟨π, ?_⟩
  have h₁:=repPermR (K:=K) (G:=G) ha hv w.1.2
  have h₂:=repPermR (K:=K) (G:=G) hs H w.2
  exact ((repInflateR hs ha hp h₁).eq_iff h₂).mpr (Filter.Eventually.of_forall hpiVar)
lemma perm_bucket (p:HP S (HFin k)) (hk:std N ∣ k) (i j:Fin N) :
    let b:=icomp (bucket N k) (hpGet p)
    ∃ π:HPerm S,(perm π:Op S K G)*block b i=block b j*perm π ∧
      ∃ f,inflate p f=(perm π:Op S K G):=by
  obtain ⟨σ,h⟩:=bucket_perm hk i j
  have e:(perm σ:Op (HFin k) K G)*block (bucket N k) i =
      block (bucket N k) j*perm σ:=by
    apply perm_mask
    (revert h;refine (askSt (adB1 (adB1 start k) σ) _).use ?_;rintro ⟨⟨_,k⟩,σ⟩ h)
    exact h
  obtain ⟨π,hπ⟩:=perm_on (K:=K) (G:=G) p σ
  refine ⟨π, ?_,perm σ,hπ⟩
  simpa only [inflate_mul,inflate_block,hπ] using congrArg (inflate p) e
end Op
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits NSA Growth NumberField
namespace OAI.NumberTheory.RFS.Arch
abbrev Paint (D:Script):=InfinitePlace D.K→HMatrix D.S D.S ℂ
def wet (D:Script) (f:D.R):Paint D:=fun v =>
  (by refine (im (ad (ad start D.5) f) _).pick ?_;exact (fun ρ => @Matrix.map ρ.1.2 ρ.1.2 D.K ℂ (@Matrix.map ρ.1.2 ρ.1.2 (MonoidAlgebra D.K Gate) D.K ρ.2 (fun (a:MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x=>D.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe (InfinitePlace.embedding v))))
variable {D:Script}
namespace Paint
variable {S:Obj.{0}}
def Lip (m:HMatrix S S ℂ) (x:(fixed ℝ)):Prop :=
  (pred (ad (ad (ad start S) m) x) (fun (ρ:(_:(ρ:(_:Unit)×Type)×Matrix ρ.2 ρ.2 ℂ)×ℝ)=>∀ (i j:ρ.1.1.2), ‖ρ.1.2 i j‖ ≤ Real.exp ρ.2))
namespace Lip
variable {m m':HMatrix S S ℂ} {x y:(fixed ℝ)}
lemma mono (h:Lip m x) (le:x≤y):Lip m y:=by
  (revert h le;refine (askSt (adB1 (adB1 (adB1 (adB1 start S) m) x) y) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,y⟩ h le)
  exact fun i j=>(h i j).trans (Real.exp_le_exp.mpr le)
lemma zero:Lip (0:HMatrix S S ℂ) x:=by
  (refine (askSt (adB1 (adB1 start S) x) _).use ?_;rintro ⟨⟨_,S⟩,x⟩);intro i j
  simp [Real.exp_nonneg]
lemma neg (h:Lip m x):Lip (-m) x:=by
  (revert h;refine (askSt (adB1 (adB1 (adB1 start S) m) x) _).use ?_;rintro ⟨⟨⟨_,S⟩,m⟩,x⟩ h)
  simpa
lemma add (h:Lip m x) (k:Lip m' x):Lip (m+m') (x+1):=by
  (revert h k;refine (askSt (adB1 (adB1 (adB1 (adB1 start S) m) x) m') _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,m'⟩ h k)
  intro i j
  refine (norm_add_le ..).trans ((add_le_add (h i j) (k i j)).trans ?_)
  rw [Real.exp_add, ← mul_two]
  gcongr
  linarith [Real.add_one_le_exp 1]
lemma mul [HIdx S] [ne:Nonempty S] (h:Lip m x) (k:Lip m' y) :
    Lip (m*m') (x+y+hlog (hcard S)):=by
  have hne:Nonempty S:=ne
  (revert h k hne;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) m) x) m') y) (idxFin (I:=S))) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,S⟩,m⟩,x⟩,m'⟩,y⟩,cap8⟩ h k ne;letI:=cap8)
  haveI:Nonempty S:=ne
  intro i j
  change ‖(m*m') i j‖ ≤ Real.exp (x+y+Real.log (Nat.card S))
  rw [Matrix.mul_apply,Real.exp_add,Real.exp_add,Real.exp_log (by exact_mod_cast Nat.card_pos)]
  refine (norm_sum_le ..).trans ?_
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  simp_rw [norm_mul]
  gcongr
  · exact h ..
  · exact k ..
end Lip
def Rate (M:Paint D) (c:ℝ):Prop :=
  ∀ v, ∃ x,Lip (M v) x∧HasSt (x/D.n) c
lemma st_std (D:Script) (c:ℝ):HasSt ((D.n*std c)/D.n) c:=by
  rw [mul_comm,mul_div_cancel_right₀ _ (Op.cast_pos (Fits.large D.S)).ne']
  exact .of_std c
namespace Rate
variable {c d:ℝ} {M N:Paint D}
lemma zero:Rate (0:Paint D) c:=fun _=>⟨_,Lip.zero,st_std D c⟩
lemma neg (h:Rate M c):Rate (-M) c:=by
  intro v;obtain ⟨x,hx,e⟩:=h v;exact ⟨x,hx.neg,e⟩
lemma mono (h:Rate M c) (le:c≤d):Rate M d:=by
  intro v
  obtain ⟨x,hx,e⟩:=h v
  refine ⟨_,hx.mono (le_max_left _ (D.n*std d)), ?_⟩
  rw [← max_div_div_right (Op.cast_nonneg _)]
  simpa [le] using e.max (st_std D d)
lemma add (h:Rate M c) (k:Rate N c):Rate (M+N) c:=by
  intro v
  obtain ⟨x,hx,e⟩:=h v
  obtain ⟨y,hy,e'⟩:=k v
  refine ⟨_,(hx.mono (le_max_left x y)).add (hy.mono (le_max_right ..)), ?_⟩
  rw [add_div, ← max_div_div_right (Op.cast_nonneg _)]
  simpa using (e.max e').add (Op.st_div_of_small (Fits.large D.S) (Fits.large D.S))
lemma sub (h:Rate M c) (k:Rate N c):Rate (M-N) c:=by
  rw [sub_eq_add_neg];exact h.add k.neg
lemma mul (h:Rate M c) (k:Rate N d):Rate (M*N) (c+d):=by
  intro v
  obtain ⟨x,hx,e⟩:=h v
  obtain ⟨y,hy,e'⟩:=k v
  refine ⟨_,hx.mul hy, ?_⟩
  rw [add_div,add_div]
  simpa using (e.add e').add (Op.st_div_of_small (Fits.large D.S) Fits.small)
lemma sum {ι:Type*} {f:ι→Paint D} {s:Finset ι} (h:∀ i∈s,Rate (f i) c) :
    Rate (∑ i∈s,f i) c:=by
  classical
  induction s using Finset.induction_on with
  | empty=>rw [Finset.sum_empty];exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)
lemma uniform (h:Rate M c):∃ x,(∀ v,Lip (M v) x)∧HasSt (x/D.n) c:=by
  choose x hx e using h
  obtain ⟨v,hv⟩:=Finite.exists_max x
  exact ⟨_,fun w=>(hx w).mono (hv w),e v⟩
end Rate
end Paint
open Paint
variable (D) (f g:D.R)
@[simp] lemma wet_add:wet D (f+g)=wet D f+wet D g:=by
  funext v;rw [Pi.add_apply];unfold wet;(refine (askSt (adB1 (adB1 (adB1 start D.S) f) g) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,f⟩,g⟩);ext;simp
@[simp] lemma wet_neg:wet D (-f) = -wet D f:=by
  funext v;rw [Pi.neg_apply];unfold wet;(refine (askSt (adB1 (adB1 start D.S) f) _).use ?_;rintro ⟨⟨_,cap0⟩,f⟩);ext;simp
@[simp] lemma wet_sub:wet D (f-g)=wet D f - wet D g:=by simp [sub_eq_add_neg]
@[simp] lemma wet_zero:wet D 0=0:=by simpa using wet_sub D 1 1
@[simp] lemma wet_one:wet D 1=1:=by
  funext v;rw [Pi.one_apply];unfold wet;(refine (askSt (adB1 (adB1 start D.S) (idxDec (I:=D.S))) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩;letI:=cap1);ext i j
  by_cases h:i=j <;> simp [Matrix.one_apply,h]
variable {f g} {c:ℝ} {x:(fixed ℝ)}
lemma wet_mul (h:f.Pure) (k:g.Pure):wet D (f*g)=wet D f*wet D g:=by
  funext v;rw [Pi.mul_apply];unfold wet
  have e:=h.matrix_mul k
  (revert e;refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) f) g) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,f⟩,g⟩ e;letI:=cap1)
  refine (congrArg (fun M:Matrix cap0 cap0 D.K=>M.map v.embedding) e).trans ?_
  ext;simp [Matrix.mul_apply]
lemma rate_wet (h:f.Bdd x) (e:HasSt (x/D.n) c):Rate (wet D f) c:=by
  intro v
  refine ⟨x, ?_,e⟩
  unfold wet
  (revert h;refine (askSt (adB1 (adB1 (adB1 start D.S) f) x) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,f⟩,x⟩ h)
  exact fun i j=>h i j 1 v.embedding
lemma rate_of_good (h:f.Good D.n):Rate (wet D f) (f.cost D.n) :=
  rate_wet D f.bdd_logHouse h.hasSt
lemma rate_mask (p:IPred D.S):Rate (wet D (Op.mask p)) 0:=by
  simpa using rate_of_good D (Op.good_mask p)
lemma rate_pow (q:Nat.Primes) (x:ℝ):Rate (wet D (D.pow q x)) x :=
  rate_wet D (Op.bdd_qpow ..) (qLog_hasSt (Fits.large D.S) q x)
variable {D}
lemma Paint.Rate.one:Rate (1:Paint D) 0:=by
  simpa using rate_of_good D Op.good_one
end OAI.NumberTheory.RFS.Arch
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank Wind Apex ACT
variable {e:Env} {S:Stock e.d}
namespace Panel
set_option maxRecDepth 12000 in
def value (A:Panel e S) :=
  dens (Axis e.d) (Frame.radius e A.z) * ∏ i,A.width (some i)
set_option maxRecDepth 12000 in
lemma prod_width (A:Panel e S) :
    ∏ i,A.width (some i) =
      (1 - e.s^4)^(e.d+6)*((∏ i,A.w i)*e.eps^6):=by
  simp [Axis,Fintype.prod_sum_type,width,Tag,Finset.prod_mul_distrib,mul_pow,pow_add]
  ring
set_option maxRecDepth 12000 in
lemma Valid.load {P:Piece S} {A:Panel e S} (ha:A.Valid P) (v:e.Valid)
    (i:A.I) (j:A.J) :
    Up (e.s^2) (e.factor*S.weight (A.X i j)) A.value:=by
  have hw:=(ha.room i j).mul_left v.factor_pos.le
  rw [payload,factor_eq] at hw
  unfold value;rw [prod_width]
  have hd:=(Frame.dens v (ha.z_pos v).le).down
  have hs:Close (2*e.s^4) (1 - e.s^4) 1:=by
    apply Close.of_unit (by (linarith only [v.s4]))
    (rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)];ring_nf;exact le_rfl)
  have hp:=hs.down.pow (e.d+6)
  rw [one_pow] at hp
  have h:=hd.mul (hp.mul_right (mul_nonneg
    (Finset.prod_nonneg (s:=Finset.univ) (fun i _=>(ha.w_pos v i).le)) (pow_nonneg v.eps_pos.le 6)))
  rw [one_mul] at h
  apply (hw.trans h).widen
  unfold Env.margin
  push_cast
  have h₁:=mul_le_mul_of_nonneg_right v.ds (pow_pos v.s_pos 3).le
  linarith only [h₁,v.coeff (by decide:2<3) (by norm_num:(16:ℝ)≤1000000),
    v.pw (by decide:3≤100),v.pw (by decide:3≤498),v.pw (by decide:3≤4)]
end Panel
namespace Pack
variable (M:Pack e S) {U:Type} [Finite U] (h:U→ℝ)
set_option maxRecDepth 12000 in
abbrev Key:=(k:M.K)×(M.A k).T
set_option maxRecDepth 12000 in
abbrev Ix:=(b:M.Key)×((M.A b.1).I×(M.A b.1).Pairs b.2)
set_option maxRecDepth 12000 in
def X (i:M.Ix):=(M.A i.1.1).X i.2.1 i.2.2.val
set_option maxRecDepth 12000 in
lemma claim_eq :
    ∑ᶠ i:M.Ix,Nat.card U*(M.A i.1.1).value =
      ∑ᶠ b:M.Key,((M.cert h).B b).claim:=by
  rw [FinSum.sigma]
  apply finsum_congr
  intro b
  rw [FinSum.prod]
  dsimp
  simp only [FinSum.const,cert,Block.claim,block,Panel.value,Nat.card_prod,Nat.cast_mul]
  ring
variable (v:e.Valid) (hf:Fits e S)
include v hf
set_option maxRecDepth 12000 in
lemma load :
    Up (e.s^2) (Nat.card U*(e.factor*S.weight M.out.xs))
      (∑ᶠ b:M.Key,((M.cert h).B b).claim):=by
  rw [←M.claim_eq h]
  have hc:S.weight M.out.xs ≤ ∑ᶠ i,S.weight (M.X i):=by
    apply hf.weight_cover v
    intro x hx
    obtain ⟨k,hx⟩:=Set.mem_iUnion.mp hx
    obtain ⟨i,j,hx⟩:=(M.valid k).full x hx
    exact ⟨⟨⟨k,(M.A k).tile j⟩,i,j,rfl⟩,hx⟩
  rw [←mul_finsum]
  apply Up.mul_left _ (by positivity)
  refine Up.of_left ?_ (mul_nonneg v.factor_pos.le (hf.weight_nonneg v _))
    (mul_le_mul_of_nonneg_left hc v.factor_pos.le)
  rw [mul_finsum]
  exact Up.fsum fun i=>(M.valid i.1.1).load v i.2.1 i.2.2.val
set_option maxRecDepth 12000 in
lemma mass (hh:∀ d, |h d| ≤ 1) :
    Up (e.s^498) (activationMass e S h)
      (Nat.card U*(e.factor*S.weight Set.univ)):=by
  unfold activationMass
  rw [FinSum.prod,FinSum.comm, ←FinSum.const]
  apply Up.fsum
  intro d
  rw [Stock.weight_univ,mul_finsum]
  exact Up.fsum fun x=>((hf.good v (hh d) x).mass_close v).up
set_option maxRecDepth 12000 in
lemma claim (hh:∀ d, |h d| ≤ 1) {tol:ℝ}
    (ht:e.s≤tol)
    (hw:Up (tol/2) (S.weight Set.univ) (S.weight M.out.xs)) :
    (1 - tol)*Real.log 2*activationMass e S h≤(M.cert h).claim:=by
  have hl:=((mass h v hf hh).trans ((hw.mul_left v.factor_pos.le).mul_left
    (Nat.cast_nonneg (α:=ℝ) (Nat.card U)))).trans (M.load h v hf)
  have hl:=hl.widen (b:=3*tol/4) (by
    have:e.s^498+e.s^2≤tol/4:=by (have h:=v.coeff (by decide:1<2) (by norm_num:(8:ℝ)≤1000000);rw [pow_one] at h;linarith only [ht,h,v.pw (by decide:2≤498)])
    linarith)
  unfold Cert.claim
  change _≤(1 - 10^4*e.s^2)*_
    * (∑ᶠ b:M.Key,((M.cert h).B b).claim)
  have ht':10^4*e.s^2≤tol/4:=by (have h:=v.coeff (by decide:1<2) (by norm_num:(40000:ℝ)≤1000000);rw [pow_one] at h;linarith only [h,ht])
  have hs:10^4*e.s^2≤1:=by (linarith only [v.q1])
  have hb:1-tol≤(1-10^4*e.s^2)*(1-3*tol/4):=by nlinarith
  rw [mul_right_comm,mul_right_comm (1-10^4*e.s^2)]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply (mul_le_mul_of_nonneg_right hb hl.left).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl.lower (sub_nonneg.mpr hs)
end Pack
set_option maxRecDepth 12000 in
lemma Piece.Packed.ready {P:Piece S} (hp:P.Packed e) (v:e.Valid) (hf:Fits e S)
    {tol:ℝ} (ht:e.s≤tol)
    (hw:Up (tol/2) (S.weight Set.univ) (S.weight P.xs)) :
    Ready e S tol P.table where
  gate:=hp.good.gate
  nonneg z x y:=by unfold table;split <;> decide
  activates:=by
    obtain ⟨M,rfl⟩:=hp
    intro U _ h N hh hn hc
    exact ⟨M.cert h,M.cert_valid h v hf hh hn hc,M.claim h v hf hh ht hw⟩
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
namespace OAI.NumberTheory.RFS.Script
open OAI.NumberTheory.RankCircuits Classical
variable (D:Script)
lemma card_br:(Fintype.card D.Br:ℝ)=D.g:=by
  unfold Br g
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
lemma card_finEmb (q:Nat.Primes):(Fintype.card (FinEmb D.K q):ℝ)=D.g:=by
  unfold FinEmb g
  rw [NumberField.Embeddings.card]
lemma sum_wt (q:Nat.Primes) : ∑ u:FinEmb D.K q,D.wt ⟨q,u⟩=1:=by
  simp [wt,card_finEmb,D.g_pos.ne']
variable {q:Nat.Primes}
def here (u:FinPlace D.K) (σ:D.Br):AllVPlace D.K :=
  ⟨u.1,VPlace.mk (D.emb u.2 σ)⟩
lemma emb_bijective (σ:D.Br) :
    Function.Bijective (fun u:FinEmb D.K q=>D.emb u σ):=by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun u=>D.emb u σ⁻¹, ?_, ?_⟩
  · intro u;ext x
    change u (σ (σ.symm x))=u x
    rw [AlgEquiv.apply_symm_apply]
  · intro u;ext x
    change u (σ.symm (σ x))=u x
    rw [AlgEquiv.symm_apply_apply]
lemma sum_emb (σ:D.Br) (f:VPlace D.K q→ℝ) :
    ∑ u:FinEmb D.K q,D.wt ⟨q,u⟩*f (VPlace.mk (D.emb u σ)) = ∑ v,v.weight*f v:=by
  rw [VPlace.sum_weight_mul,D.card_finEmb,div_eq_inv_mul]
  unfold wt
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.ofBijective _ (D.emb_bijective σ)) (fun u=>f (VPlace.mk u))
lemma sum_here (σ:D.Br) (v:AllVPlace D.K) (c:ℝ) :
    ∑ u:FinEmb D.K v.1,D.wt ⟨_,u⟩*(if D.here ⟨_,u⟩ σ=v then c else 0) =
      v.2.weight*c:=by
  rcases v with ⟨q,v⟩
  simpa [here] using D.sum_emb σ (fun v'=>if v'=v then c else 0)
lemma proj_apply (s:Set D.Br) (σ:D.Br):D.proj s σ=if σ∈s then 1 else 0:=rfl
lemma single_apply (σ:D.Br) (T) (τ):D.single σ T τ=if τ=σ then T else 0:=by
  simp [single,proj_apply]
lemma proj_commute (s) (T:D.Bop):Commute (D.proj s) T:=by
  unfold Commute SemiconjBy
  funext σ
  by_cases h:σ∈s <;> simp [proj_apply,h]
@[simp] theorem proj_empty:D.proj ∅ = 0:=funext fun _=>by simp [proj_apply]
@[simp] theorem proj_univ:D.proj Set.univ=1:=funext fun _=>by simp [proj_apply]
lemma proj_mul (s t):D.proj s*D.proj t=D.proj (s ∩ t):=by
  funext σ;by_cases h:σ∈s <;> simp [proj_apply,h]
@[simp] theorem proj_sq (s):D.proj s*D.proj s=D.proj s:=by simp [proj_mul]
lemma proj_mul_singleton (s) (σ) :
    D.proj s*D.proj {σ}=if σ∈s then D.proj {σ} else 0:=by
  funext τ
  split_ifs <;> by_cases h:τ=σ <;> simp_all [proj_apply]
lemma proj_mul_bop (σ) (T:D.Bop) :
    D.proj {σ}*T=D.proj {σ}*D.lift (T σ):=by
  funext τ;by_cases h:τ=σ <;> simp [proj_apply,h]
lemma sum_proj : ∑ σ,D.proj {σ}=1:=by
  funext τ;simp [proj_apply]
lemma sum_single (T:D.Bop) : ∑ σ,D.single σ (T σ)=T:=by
  funext τ;simp [single_apply]
@[simp] theorem single_one (σ):D.single σ 1=D.proj {σ}:=by simp [single]
lemma rat_pow (q d):(D.pow q d).Rat D.n:=Op.rat_qpow ..
lemma good_pow (q) {d} (hd:0≤d):(D.pow q d).Good D.n:=Op.good_qpow _ _ hd
lemma cost_pow (q) {d} (hd:0≤d):(D.pow q d).cost D.n=d:=Op.cost_qpow _ _ hd
lemma scalar_pow (q d):(D.pow q d).Scalar:=Op.scalar_qpow ..
lemma pow_add (q d e):D.pow q (d+e)=D.pow q d*D.pow q e:=Op.qpow_add ..
lemma pow_zero (q):D.pow q 0=1:=Op.qpow_zero ..
lemma Bop.Good.rat {D:Script} {T:D.Bop} (h:T.Good):T.Rat:=fun σ=>(h σ).rat
lemma Bop.Good.integralAt {D:Script} {T:D.Bop} (h:T.Good) (u:FinEmb D.K q) :
    T.IntegralAt u:=fun σ=>(h σ).integralAt _
lemma Bop.Scalar.commute {D:Script} {T:D.Bop} (h:T.Scalar) (U:D.Bop) :
    Commute T U:=funext fun σ=>((h σ).commute _).eq
lemma rat_one:(1:D.Bop).Rat:=fun _=>Op.rat_one
lemma rat_zero:(0:D.Bop).Rat:=fun _=>Op.rat_zero
lemma good_proj (s):(D.proj s).Good:=by
  intro σ
  rw [proj_apply];split
  · exact Op.good_one
  · exact Op.good_zero
lemma rat_proj (s):(D.proj s).Rat:=(D.good_proj s).rat
namespace Bop
variable {D} {T U:D.Bop}
lemma Rat.add (h:T.Rat) (k:U.Rat):(T+U).Rat:=fun σ=>(h σ).add (k σ)
lemma Rat.mul (h:T.Rat) (k:U.Rat):(T*U).Rat:=fun σ=>(h σ).mul (k σ)
lemma Rat.neg (h:T.Rat):(-T).Rat:=fun σ=>(h σ).neg
lemma Rat.sub (h:T.Rat) (k:U.Rat):(T-U).Rat:=fun σ=>(h σ).sub (k σ)
lemma Rat.sum {ι:Type*} (s:Finset ι) {f:ι→D.Bop}
    (h:∀ i∈s,(f i).Rat):(∑ i∈s,f i).Rat:=by
  induction s using Finset.induction_on with
  | empty=>simpa using D.rat_zero
  | @insert i s hs ih =>
    rw [Finset.sum_insert hs]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
end Bop
lemma rat_lift {T:D.R} (h:T.Rat D.n):(D.lift T).Rat:=fun _=>h
lemma good_lift {T:D.R} (h:T.Good D.n):(D.lift T).Good:=fun _=>h
lemma scalar_lift {T:D.R} (h:T.Scalar):(D.lift T).Scalar:=fun _=>h
lemma blockConst_lift (T:D.R) (u:FinEmb D.K q):(D.lift T).BlockConst u :=
  fun _ _ _=>rfl
lemma rat_single (σ) {T:D.R} (h:T.Rat D.n):(D.single σ T).Rat :=
  (D.rat_proj _).mul (D.rat_lift h)
end OAI.NumberTheory.RFS.Script
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
variable [NumberField K] {n:(fixed ℕ)} {p:Nat.Primes} {v w:FinEmb K p} {d e:ℝ}
lemma IntegralAt.congr (h:A.IntegralAt v) (he:VPlace.mk v=VPlace.mk w) :
    A.IntegralAt w:=by
  (revert h;refine (askSt (adB1 (adB1 start S) A) _).use ?_;rintro ⟨⟨_,S⟩,A⟩ h)
  intro i j g
  rw [← VPlace.mk_eq_mk.mp he]
  exact h ..
lemma DivAt.congr (h:A.DivAt n v d) (he:VPlace.mk v=VPlace.mk w):A.DivAt n w d :=
  IntegralAt.congr h he
@[simp] theorem divAt_zero:(0:Op S K G).DivAt n v d:=by simp [DivAt]
@[simp] theorem divAt_zero_iff:A.DivAt n v 0↔A.IntegralAt v:=by simp [DivAt]
lemma DivAt.add (h:A.DivAt n v d) (k:B.DivAt n v d):(A+B).DivAt n v d:=by
  rw [DivAt,mul_add];exact IntegralAt.add h k
lemma DivAt.neg (h:A.DivAt n v d):(-A).DivAt n v d:=by
  rw [DivAt,mul_neg];exact IntegralAt.neg h
lemma DivAt.sub (h:A.DivAt n v d) (k:B.DivAt n v d):(A-B).DivAt n v d:=by
  rw [DivAt,mul_sub];exact IntegralAt.sub h k
lemma DivAt.mul (h:A.DivAt n v d) (k:B.DivAt n v e):(A*B).DivAt n v (d+e):=by
  rw [DivAt,neg_add,qpow_add,mul_assoc,(qpow_commute n p _ A).left_comm B, ←mul_assoc]
  exact IntegralAt.mul h k
lemma DivAt.mul_left (h:B.DivAt n v d) (k:A.IntegralAt v):(A*B).DivAt n v d:=by
  simpa using (divAt_zero_iff.mpr k).mul h
lemma DivAt.mul_right (h:A.DivAt n v d) (k:B.IntegralAt v):(A*B).DivAt n v d:=by
  simpa using h.mul (divAt_zero_iff.mpr k)
lemma DivAt.mono [Fits S n] (h:A.DivAt n v d) (he:e≤d):A.DivAt n v e:=by
  rw [DivAt,show -e=d-e + -d by ring,qpow_add,mul_assoc]
  exact ((integral_qpow n p (sub_nonneg.mpr he)).integralAt v).mul h
lemma DivAt.integralAt [Fits S n] (h:A.DivAt n v d) (hd:0≤d):A.IntegralAt v :=
  divAt_zero_iff.mp (h.mono hd)
lemma vn_mul (v:FinEmb K p) (x y:Hy K):vn v (x*y)=vn v x*vn v y:=by
  (refine (askSt (adB1 (adB1 start x) y) _).use ?_;rintro ⟨⟨_,x⟩,y⟩);change ‖v (x*y)‖ = ‖v x‖ * ‖v y‖; rw [map_mul,norm_mul]
private lemma vn_div (x:Hy K) :
    vn v (qScalar n p (-d)*x)≤1↔vn v x≤hexp (-qLog n p d):=by
  rw [vn_mul,vn_qScalar,qLog_neg,neg_neg]
  (refine (askSt (adB1 (adB1 start (qLog n p d)) x) _).use ?_;rintro ⟨⟨_,cap0⟩,x⟩)
  change Real.exp cap0 * ‖v x‖ ≤ 1 ↔ ‖v x‖ ≤ Real.exp (-cap0)
  rw [Real.exp_neg, ←one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
lemma divAt_iff :
    A.DivAt n v d ↔ ∀ i j g,vn v (A.coeff i j g)≤hexp (-qLog n p d):=by
  simp only [DivAt,integralAt_iff,qpow,coeff_scalar_mul,vn_div]
lemma scalar_divAt_iff [Nonempty S] {x:Hy K} :
    (scalar x:Op S K G).DivAt n v d↔vn v x≤hexp (-qLog n p d):=by
  rw [DivAt,qpow, ←scalar_mul,integralAt_scalar_iff,vn_div]
private lemma all_v {x:Hy K} (h:∀ v:FinEmb K p,vn v x≤1) :
    ∀ v:Hy (FinEmb K p),(pred (ad (ad start v) x) (fun (ρ:(_:(_:Unit)×FinEmb K p)×K) => ‖ρ.1.2 ρ.2‖ ≤ 1)):=by
  intro v
  obtain ⟨w,rfl⟩:=MW.StdFinite.surj v
  have hw:=h w
  (revert hw;refine (askSt (adB1 start x) _).use ?_;rintro ⟨_,x⟩ hw);exact hw
private lemma hIntegral_div {x:Hy K} (h:hIntegral x)
    (hv:∀ v:FinEmb K p,vn v (qScalar n p d*x)≤1) :
    hIntegral (qScalar n p d*x):=by
  have hall:=all_v hv
  unfold qScalar at hall ⊢
  (revert h hall;refine (askSt (adB1 (adB1 start x) ((qExponent n p).toFun d)) _).use ?_;rintro ⟨⟨_,x⟩,cap2⟩ h hall)
  apply integral_of_fin
  intro q v
  by_cases he:p=q
  · subst q;exact hall v
  rw [map_mul,norm_mul,map_zpow₀,map_natCast,norm_zpow,cp_unit_other p q he,one_zpow,
    one_mul]
  exact finEmb_norm_le_one v ⟨_,h⟩
lemma Integral.div (h:A.Integral) (hv:∀ v:FinEmb K p,A.DivAt n v d) :
    (qpow n p (-d)*A).Integral:=by
  refine integral_iff.mpr fun i j g => ?_
  rw [qpow,coeff_scalar_mul]
  exact hIntegral_div (integral_iff.mp h i j g)
    (fun v=>(vn_div _).mpr (divAt_iff.mp (hv v) i j g))
lemma Bdd.good_le [Fits S n] {x:(fixed ℝ)} {b c:ℝ} (h:A.Bdd x) (hs:A.FiniteSupport)
    (hi:A.Integral) (hx:HasSt (x/n) b) (hc:0≤c) (he:b≤c) :
    A.Good n∧A.cost n≤c:=by
  have hx':HasSt (max x 0/n) (max b 0):=by
    rw [← max_div_div_right (cast_nonneg n),zero_div]
    exact hx.max HasSt.zero
  obtain ⟨g,h⟩:=(h.mono (le_max_left ..)).good hs hi hx' (le_max_right ..)
  exact ⟨g,h.trans (max_le he hc)⟩
lemma Good.div_cost [Fits S n] (h:A.Good n) (hv:∀ v:FinEmb K p,A.DivAt n v d)
    {c:ℝ} (hc:0≤c) (he:A.cost n≤d+c) :
    (qpow n p (-d)*A).Good n∧(qpow n p (-d)*A).cost n≤c:=by
  have hb:=A.bdd_logHouse.scalar_mul (qScalar_archBdd n p (-d))
  refine hb.good_le ((pure_scalar _).supp.mul h.supp) (h.integral.div hv)
    (b := -d+A.cost n) ?_ hc (by linarith)
  rw [add_div]
  exact (qLog_hasSt (Fits.large S) p (-d)).add h.hasSt
lemma Good.div [Fits S n] (h:A.Good n) (hv:∀ v:FinEmb K p,A.DivAt n v d) :
    (qpow n p (-d)*A).Good n :=
  (h.div_cost hv (le_max_left 0 (A.cost n - d)) (by
    linarith [le_max_right (0:ℝ) (A.cost n - d)])).1
end OAI.NumberTheory.RFS.Op
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
variable {s:AlphabetH} {a b:Target s}
def Expr.On (x:Expr a) (U:Region s) :=
  ∀ (k:Tag s) (t:(fixed ℝ)) (i:Store s),i∉U→x.row k t i=0
def Guard.On (g:Guard s) (U:Region s) :=
  ∀ c:Claim s,c∈g→c.expr.On U
variable {U V:Region s} {x y:Expr a} {g h:Guard s}
namespace Expr
lemma On.mono (hx:x.On U) (l:U ⊆ V):x.On V :=
  fun k t i hi=>hx k t i (fun h=>hi (l h))
lemma On.map (hx:x.On U) (w:WireMap a b):(w.map x).On U:=by
  intro k t i hi;simp [hx _ _ _ hi]
lemma On.add (hx:x.On U) (hy:y.On U):(x+y).On U:=by
  intro k t i hi;simp [hx _ _ _ hi,hy _ _ _ hi]
lemma On.neg (hx:x.On U):(-x).On U:=by
  intro k t i hi;simp [hx _ _ _ hi]
lemma On.sub (hx:x.On U) (hy:y.On U):(x-y).On U:=by
  rw [sub_eq_add_neg];exact hx.add hy.neg
@[simp] theorem on_zero:(0:Expr a).On U:=by intro k t i _;simp
lemma On.cut_eq (hx:x.On U):(OAI.NumberTheory.EllipticRank.Engine.Op.act (cut U) x)=x:=by
  apply Expr.ext;intro k t i
  rw [row_cut]
  split
  · rfl
  · exact (hx _ _ _ ‹_›).symm
lemma on_cut:((OAI.NumberTheory.EllipticRank.Engine.Op.act (cut U) x)).On U:=by
  intro k t i hi;simp [row_cut,hi]
lemma On.cut_zero (hx:x.On Uᶜ):(OAI.NumberTheory.EllipticRank.Engine.Op.act (cut U) x)=0:=by
  apply Expr.ext;intro k t i;rw [row_cut,row_zero]
  split
  · apply hx;simpa
  · rfl
lemma On.peek_zero {f:Socket s} (hx:x.On f.rangeᶜ):(OAI.NumberTheory.EllipticRank.Engine.Op.act (peek f) x)=0:=by
  apply Expr.ext;intro k t i;rw [row_peek,row_zero]
  exact hx _ _ _ (by simp)
lemma on_post (x:Expr a) (f:Socket s) (d:(fixed ℝ)) :
    ((OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)).On f.range :=
  fun _ _ _ hi=>row_post_off _ _ _ _ _ _ hi
lemma On.posted (hx:x.On U) (f:Socket s) (d:(fixed ℝ))
    (l:∀ i∈U,f i∈V):((OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)).On V:=by
  intro k t i hi
  by_cases h:i∈f.range
  · obtain ⟨j,rfl⟩:=f.mem_range.mp h
    rw [row_post]
    exact hx _ _ _ (fun h=>hi (l _ h))
  · exact row_post_off _ _ _ _ _ _ h
lemma On.post_congr (hx:x.On U) (f i:Socket s) (d:(fixed ℝ))
    (h:∀ j∈U,f j=i j) :
    (OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)=(OAI.NumberTheory.EllipticRank.Engine.Op.act (post i d) x):=by
  apply Expr.ext;intro k t j
  by_cases b:∃ u∈U,f u=j
  · obtain ⟨u,hu,rfl⟩:=b
    rw [row_post,h u hu,row_post]
  have e (w:Socket s) (l:∀ u∈U,f u=w u) :
      ((OAI.NumberTheory.EllipticRank.Engine.Op.act (post w d) x)).row k t j=0:=by
    by_cases m:j∈w.range
    · obtain ⟨u,rfl⟩:=w.mem_range.mp m
      rw [row_post]
      exact hx _ _ _ fun hu=>b ⟨u,hu,l _ hu⟩
    · exact row_post_off _ _ _ _ _ _ m
  rw [e f (fun _ _=>rfl),e i h]
end Expr
namespace Guard
@[simp] theorem on_bot:(⊥ : Guard s).On U:=by simp [On]
@[simp] theorem on_only (c:Claim s):({c}:Guard s).On U↔c.expr.On U:=by simp [On]
@[simp] theorem expr_see_on (r:Sensor a) (d x) :
    (see r d x).expr.On U↔x.On U :=
  Claim.has_see (P:=fun _ _ _ y=>y.On U)
@[simp] theorem on_sup:(g⊔h).On U↔g.On U∧h.On U:=by simp [On,or_imp,forall_and]
lemma On.mono (hg:g.On U) (l:U ⊆ V):g.On V:=fun c m=>(hg c m).mono l
lemma On.down (hg:g.On U) (l:h≤g):h.On U:=fun c m=>hg c (l m)
lemma On.transform (hg:g.On U) (u:Op s)
    (r:∀ a (x:Expr a),x.On U→((OAI.NumberTheory.EllipticRank.Engine.Op.act u x)).On V) :
    ((OAI.NumberTheory.EllipticRank.Engine.Op.load u g)).On V:=by
  intro _ m'
  obtain ⟨c,m,rfl⟩:=u.mem_load.mp m'
  obtain ⟨_,_,_,x,rfl⟩:=Claim.form c
  rw [Op.run_see,expr_see_on]
  exact r _ x (by simpa using hg _ m)
lemma On.congr (hg:g.On U) {u v:Op s}
    (h:∀ a (x:Expr a),x.On U→(OAI.NumberTheory.EllipticRank.Engine.Op.act u x)=(OAI.NumberTheory.EllipticRank.Engine.Op.act v x)):(OAI.NumberTheory.EllipticRank.Engine.Op.load u g)=(OAI.NumberTheory.EllipticRank.Engine.Op.load v g):=by
  apply Op.load_congr
  intro c m
  obtain ⟨_,_,_,x,rfl⟩:=Claim.form c
  rw [Op.run_see,Op.run_see,h _ x (by simpa using hg _ m)]
lemma On.cut_eq (hg:g.On U):(OAI.NumberTheory.EllipticRank.Engine.Op.load (cut U) g)=g :=
  (hg.congr (v:=1) (fun _ _ hx=>by rw [hx.cut_eq,Op.one_act])).trans (Op.one_load g)
lemma On.shift (hg:g.On U) (d):(g.shift d).On U:=by
  intro _ m'
  obtain ⟨c,m,rfl⟩:=(g.mem_shift d).mp m'
  obtain ⟨_,_,_,x,rfl⟩:=Claim.form c
  rw [shift_see,expr_see_on];simpa using hg _ m
lemma on_post (g:Guard s) (f:Socket s) (d:(fixed ℝ)) :
    ((OAI.NumberTheory.EllipticRank.Engine.Op.load (post f d) g)).On f.range:=by
  intro _ m'
  obtain ⟨c,m,rfl⟩:=(post f d).mem_load.mp m'
  obtain ⟨_,_,_,x,rfl⟩:=Claim.form c
  rw [Op.run_see,expr_see_on];exact x.on_post f d
lemma On.posted (hg:g.On U) (f:Socket s) (d:(fixed ℝ)) (l:∀ i∈U,f i∈V) :
    ((OAI.NumberTheory.EllipticRank.Engine.Op.load (post f d) g)).On V :=
  hg.transform _ fun _ _ hx=>hx.posted _ _ l
lemma On.post_congr (hg:g.On U) (f i:Socket s) (d:(fixed ℝ))
    (h:∀ j∈U,f j=i j) :
    (OAI.NumberTheory.EllipticRank.Engine.Op.load (post f d) g)=(OAI.NumberTheory.EllipticRank.Engine.Op.load (post i d) g) :=
  hg.congr fun _ _ hx=>hx.post_congr _ _ _ h
end Guard
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square
inductive Camp | main
  deriving DecidableEq
namespace Camp
abbrev rank (_:Camp):=Q
abbrev rankN (_:Camp):=QN
abbrev rankS (_:Camp):=QS
variable (s:Camp)
abbrev roof:=s.rank 100000000
abbrev u:=s.rankS 200000000
abbrev r:=s.rankS 300000000
abbrev h:=s.rankS 400000000
abbrev G (_:Camp):=SlackS 600000000
abbrev sharp (_:Camp):=EjS 54
abbrev T:(fixed ℕ):=s.rankN 700000000
abbrev n:(fixed ℕ):=s.rankN 1000000000
def primes (s:Camp):HFinset hPrimes :=
  (by refine (im (ad start (Q 100000000)) _).pick ?_;exact (fun ρ=>Finset.subtype Nat.Prime (Finset.range (⌊ρ.2⌋₊ + 1))))
lemma mem_primes (p:HPrime):p∈s.primes↔p.num ≤ s.roof:=by
  have h:0 ≤ s.roof:=by cases s;(exact le_of_lt (Q_large 100000000).left)
  unfold primes
  (revert h;refine (ask (ad (ad start (Q 100000000)) p) _).use ?_;rintro ⟨⟨_,cap0⟩,p⟩ h)
  unfold Nat.Primes at *
  rw [Finset.mem_subtype,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff h]
private lemma rankQsLt {i j:ℕ} (e:i<j):QS i<QS j:=by
  apply lt_of_not_ge
  intro h
  exact Q_gap e ((QS_cmp j).2.change ((Scale.le_def.mp h).change (QS_cmp i).1))
private lemma rankRoofMod:s.u.Mod s.roof :=
  (Grow.of_not_flip (Q_gap (by decide:100000000<200000000))).change (QS_cmp _).2
instance:s.u.Light s.primes:=by
  constructor
  have h:0 ≤ s.roof:=by cases s;(exact le_of_lt (Q_large 100000000).left)
  have p:0≤(HFinset.card s.primes:(fixed ℝ)) ∧
      (HFinset.card s.primes:(fixed ℝ)) ≤ s.roof+1:=by
    unfold primes
    (revert h;refine (ask (ad start (Q 100000000)) _).use ?_;rintro ⟨_,cap0⟩ h)
    constructor
    · positivity
    unfold Nat.Primes
    rw [Finset.card_subtype]
    refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans ?_
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    gcongr;exact Nat.floor_le h
  exact Scale.Mod.of_between ((rankRoofMod s).add s.u.mod_one) p.1 p.2
set_option maxHeartbeats 510000 in
lemma standard_mem (p:Nat.Primes):std p∈s.primes:=by
  rw [s.mem_primes]
  have h:HPrime.num (std p)=std (p.val:ℝ):=by (refine (ask start _).use ?_;intro);rfl
  rw [h]
  exact (Much.lt_of_mod (Q_large 100000000).2 (trop_std (p.val:ℝ)).1 (Q_large 100000000).1.le).le
abbrev settings (E:EC.Env) (L:Obj.{0}) [HFinite L] [Nonempty L]:Settings where
  G:=s.G
  sharp:=s.sharp
  sharp_ge:=by
    apply Scale.of_le.mpr
    have l:=(Slack_growth 600000000).2.2
    have y:=(Ej_trigger 54).1
    rw [Ej_zero] at y
    exact Scale.Mod.of_between (show (EjS 54).Mod (Ej 54) from (EjS_cmp _).2)
      (Slack_positive _).le (l.1.trans (l.2.le.trans y))
  h:=s.h
  r:=s.r
  bar:=s.r.v
  u:=s.u
  gaps:=by
    have bu:⊥ < s.u:=by
      apply lt_of_not_ge
      intro e
      have v:=Scale.le_def.mp e
      rw [Scale.v_bot] at v
      exact (Q_large 200000000).2 ((QS_cmp 200000000).2.change v)
    refine ⟨bu,Scale.lt_def.mp (rankQsLt (by decide:200000000<300000000)),
      s.r.v_pos,Scale.le_def.mp le_rfl,rankQsLt (by decide:300000000<400000000), ?_⟩
    apply lt_of_not_ge
    intro e
    have h:Grow (Q 400000000) (Slack 600000000) 1 :=
      (SlackS_cmp 600000000).2.change ((Scale.le_def.mp e).change (QS_cmp 400000000).1)
    exact (Slack_growth 600000000).2.1 (h.change (Grow.of_not_flip
      (Q_gap (by decide:400000000<509999999))))
  n:=s.n
  T:=s.T
  bounds:=by
    have v:Grow (Q 700000000) s.sharp.v 1:=(EjS_cmp 54).1.change
      ((Grow.of_not_flip (Ej_trigger 54).2.2).change
        (Grow.of_not_flip (Q_gap (by decide:510000001<700000000))))
    change Much (EjS 54).v 1 (Q 700000000)∧Much (EjS 54).v (Q 700000000^4) (Q 1000000000)
    refine ⟨?_,(((show Grow (Q 700000000) (Q 700000000) 1 from
      Grow.base_of_le le_rfl).powOne 4).trans_much (Q_gap (by decide:700000000<1000000000))).shrink v⟩
    exact (Q_gap (by decide:510000001<700000000)).shrink
      ((EjS_cmp 54).1.change (Grow.of_not_flip (Ej_trigger 54).2.2))
  L:=L
  primes:=s.primes
  log_mod p hp:=by
    have:=(s.mem_primes p).mp hp
    exact Scale.Mod.of_between (rankRoofMod s) p.log_pos.le (p.log_bounds.2.trans this)
  q:=std E.ell
  q_mem:=s.standard_mem _
end Camp
end OAI.NumberTheory.RankCircuits.Igneous
end
