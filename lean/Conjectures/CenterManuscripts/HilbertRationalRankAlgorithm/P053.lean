import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P002
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P003
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P008
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P026
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P030
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P044
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P048
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P049
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P050
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P051
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P052
import Mathlib
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v
variable {Γ:Type u}
lemma selfModelB1 {C:Context Γ}:Model C C.e (fun z=>z):=⟨fun g=>C.sound g⟩
abbrev imB1 (C:Context Γ) (I:Obj.{v})
   (d:Image C I:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelB1)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp only;rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
abbrev askB1 (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelB1)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [imB1,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
noncomputable abbrev adB1 (C:Context Γ) {I:Obj.{v}} (x:I)
   (d:Image C I:=by exact imB1 _ _):=extend C x d.val
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA Classical
variable (k:NF) {I:Obj.{0}}
def panelMask (p:IPred I):k.mat I I :=
  (by refine (imB1 (adB1 (adB1 (adB1 start I) k) p) _).pick ?_;exact (fun ρ=>Matrix.diagonal fun i=>if ρ.2 i then 1 else 0))
lemma ok_panelMask (p:IPred I):OK (k.panelMask p):=by
  (refine (askB1 (adB1 (adB1 (adB1 start k) I) p) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨_,k⟩,I⟩,p⟩)
  dsimp only at *
  intro i j;by_cases h:i=j
  · subst j;rw [Matrix.diagonal_apply_eq];split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Matrix.diagonal_apply_ne _ h];exact isIntegral_zero
variable [hf:HFinite I]
lemma ht_panelMask (p:IPred I):ht (k.panelMask p)=0:=by
  have hfin:=hf.out
  (revert hfin;refine (askB1 (adB1 (adB1 (adB1 start I) k) p) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨_,I⟩,k⟩,p⟩ hf)
  dsimp only at *
  let:Finite I:=hf
  let:=Fintype.ofFinite I
  refine le_antisymm (rowHt_le.mpr ⟨le_rfl,fun φ i => ?_⟩) (rowHt_nonneg _)
  by_cases h:p i <;> simp [Matrix.diagonal_apply,apply_ite,h]
end OAI.NumberTheory.RankCircuits.Square.NF
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits NSA Pas
namespace OAI.NumberTheory.RankCircuits.Pas
variable {S A B C:Obj.{0}} {x:HP S A} {y:HP S B}
lemma hpOrth.inside (h:hpOrth x y) (z:HP C S):hpOrth (hpSub z x) (hpSub z y):=by
  (revert h;refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) B) x) y) C) z) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,B⟩,x⟩,y⟩,C⟩,z⟩ h);exact h.inside _
section
open NSA.Tiny NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel
private lemma pinPortRep {j:NSA.ShelfModel.Stage}
    {A:Obj.{0}} {X:Sample→Type} (a:Rep j A X)
    {B:Obj.{0}} {Y:Sample→Type} (b:Rep j B Y) :
    Rep j (HP A B) (fun i=>Port (X i) (Y i)) :=
  zt (zm (zm zk a) b)
set_option maxHeartbeats 800000 in
lemma hpOrth.pair {z:HP S C} (hx:hpOrth z x) (hy:hpOrth z y) (h:hpOrth x y) :
    hpOrth z (hpPair x y h):=by
  revert hx hy
  exact zc fun j =>
    zx S (zs Type) fun sS hS =>
    zx A (zs Type) fun sA hA =>
    zx B (zs Type) fun sB hB =>
    zx C (zs Type) fun sC hC =>
    zd x (pinPortRep hS hA) fun rx sx hx =>
    zd y (pinPortRep (hS.reidx rx) (hB.reidx rx)) fun ry sy hy =>
    zd z (pinPortRep ((hS.reidx rx).reidx ry) ((hC.reidx rx).reidx ry)) fun rz sz hz =>
    zp h (zq (zm (zm (zm (zm (zm zk (((hS.reidx rx).reidx ry).reidx rz)) (((hA.reidx rx).reidx ry).reidx rz)) (((hB.reidx rx).reidx ry).reidx rz)) ((hx.reidx ry).reidx rz)) (hy.reidx rz))) fun r hxy =>
    zb (zf (zh (zq (zm (zm (zm (zm (zm zk ((((hS.reidx rx).reidx ry).reidx rz).reidx r)) ((((hC.reidx rx).reidx ry).reidx rz).reidx r)) ((((hA.reidx rx).reidx ry).reidx rz).reidx r)) (hz.reidx r)) (((hx.reidx ry).reidx rz).reidx r))) (zh (zq (zm (zm (zm (zm (zm zk ((((hS.reidx rx).reidx ry).reidx rz).reidx r)) ((((hC.reidx rx).reidx ry).reidx rz).reidx r)) ((((hB.reidx rx).reidx ry).reidx rz).reidx r)) (hz.reidx r)) ((hy.reidx rz).reidx r))) (zq (zm (zm (zm (zm (zm zk ((((hS.reidx rx).reidx ry).reidx rz).reidx r)) ((((hC.reidx rx).reidx ry).reidx rz).reidx r)) (rep_prod ((((hA.reidx rx).reidx ry).reidx rz).reidx r) ((((hB.reidx rx).reidx ry).reidx rz).reidx r))) (hz.reidx r)) (by exact zr (zv (Γ:=((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Port ρ.1.1.2 ρ.1.2)×Port ρ.1.1.1.2 ρ.1.2))
      (P:=fun ρ=>ρ.1.2.Orth ρ.2) (y:=hxy) (zm (zm (zm (zm (zm zk ((((hS.reidx rx).reidx ry).reidx rz).reidx r)) ((((hA.reidx rx).reidx ry).reidx rz).reidx r)) ((((hB.reidx rx).reidx ry).reidx rz).reidx r)) (((hx.reidx ry).reidx rz).reidx r)) ((hy.reidx rz).reidx r)))))))) (fun i h₁ h₂=>Port.Orth.pair h₁ h₂ (hxy i)))
private lemma pinSubRep {j:NSA.ShelfModel.Stage} {V F W:Obj.{0}} {a:HP V F} {b:HP F W}
    {I J K:Sample→Type} {u:∀ i,Port (I i) (J i)} {v:∀ i,Port (J i) (K i)}
    (s:Rep j V I) (w:Rep j F J) (z:Rep j W K) (p:Rep j a u) (q:Rep j b v) :
    Rep j (hpSub a b) (fun i=>(u i).sub (v i)) :=
  zr (zm (zm (zm (zm (zm zk s) w) z) p) q)
private lemma pinFstRep {j:NSA.ShelfModel.Stage} {I J:Sample→Type}
    (s:Rep j A I) (w:Rep j B J) :
    Rep j (hpFst (A:=A) (B:=B)) (fun i=>Port.fst (A:=I i) (B:=J i)) :=
  zr (zm (zm zk s) w)
private lemma pinSndRep {j:NSA.ShelfModel.Stage} {I J:Sample→Type}
    (s:Rep j A I) (w:Rep j B J) :
    Rep j (hpSnd (A:=A) (B:=B)) (fun i=>Port.snd (A:=I i) (B:=J i)) :=
  zr (zm (zm zk s) w)
set_option maxHeartbeats 800000 in
private lemma hpPair_proj (h:hpOrth x y) :
    hpSub (hpPair x y h) hpFst=x∧hpSub (hpPair x y h) hpSnd=y:=by
  exact zc fun j =>
    zx S (zs Type) fun sS hS =>
    zx A (zs Type) fun sA hA =>
    zx B (zs Type) fun sB hB =>
    zd x (pinPortRep hS hA) fun rx sx hx =>
    zd y (pinPortRep (hS.reidx rx) (hB.reidx rx)) fun ry sy hy =>
    zp h (zq (zm (zm (zm (zm (zm zk ((hS.reidx rx).reidx ry)) ((hA.reidx rx).reidx ry)) ((hB.reidx rx).reidx ry)) (hx.reidx ry)) hy)) fun r hxy =>
    let s:=((hS.reidx rx).reidx ry).reidx r
    let a:=((hA.reidx rx).reidx ry).reidx r
    let b:=((hB.reidx rx).reidx ry).reidx r
    let X:=(hx.reidx ry).reidx r
    let Y:=hy.reidx r
    have v:Rep r.stage (hpPair x y h) (fun i=>(sx (ry (r i))).pair (sy (r i)) (hxy i)) :=
      zr (zv (Γ:=((ρ:(ρ:(_:(_:(_:PUnit.{1})×Type)×Type)×Type)×Port ρ.1.1.2 ρ.1.2)×Port ρ.1.1.1.2 ρ.1.2))
        (P:=fun ρ=>ρ.1.2.Orth ρ.2) (y:=hxy) (zm (zm (zm (zm (zm zk s) a) b) X) Y))
    zb (zf (za (ze (pinSubRep s (rep_prod a b) a v (pinFstRep a b)) X)
               (ze (pinSubRep s (rep_prod a b) b v (pinSndRep a b)) Y))
      (fun i=>⟨Port.pair_sub_fst _ _ (hxy i),Port.pair_sub_snd _ _ (hxy i)⟩))
end
lemma hpFst_orth_snd:hpOrth (S:=(ProdObj A B)) hpFst hpSnd:=by
  (refine (askB1 (adB1 (adB1 start A) B) _).use ?_;rintro ⟨⟨_,A⟩,B⟩);exact Port.fst_orth_snd
@[simp] lemma hpPair_fst (h:hpOrth x y):hpSub (hpPair x y h) hpFst=x :=
  (hpPair_proj h).1
@[simp] lemma hpPair_snd (h:hpOrth x y):hpSub (hpPair x y h) hpSnd=y :=
  (hpPair_proj h).2
lemma hpSub_assoc (x:HP S A) (y:HP A B) (z:HP B C) :
    hpSub (hpSub x y) z=hpSub x (hpSub y z):=by (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) C) B) A) x) y) z) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,C⟩,B⟩,A⟩,x⟩,y⟩,z⟩);rfl
def hpInflate {R:Type*} [Zero R] (x:HP S A) (M:HMatrix A A R) :
    HMatrix S S R:=(by refine (imB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) _).pick ?_;exact (fun ρ=>Port.infM ρ.1.2 ρ.2))
end OAI.NumberTheory.RankCircuits.Pas
namespace OAI.NumberTheory.RankCircuits.Pas.Port
open Matrix
variable {S A K:Type*} (x:Port S A)
lemma card_get (p:A→Prop) :
    Nat.card {s // p (x.get s)}*Nat.card A=Nat.card {a // p a}*Nat.card S:=by
  let e:{s // p (x.get s)}×A ≃ {a // p a}×S :=
    { toFun:=fun (⟨s,hs⟩,a)=>(⟨x.get s,hs⟩,x.put s a)
      invFun:=fun (⟨a,ha⟩,s)=>(⟨x.put s a,by simpa⟩,x.get s)
      left_inv:=by rintro ⟨⟨_,_⟩,_⟩;simp
      right_inv:=by rintro ⟨⟨_,_⟩,_⟩;simp }
  simpa only [Nat.card_prod] using Nat.card_congr e
open Matrix.TransvectionStruct in
lemma rank_infM [Field K] [Fintype S] [Fintype A] (M:Matrix A A K) :
    (x.infM M).rank*Nat.card A=M.rank*Nat.card S:=by
  classical
  obtain ⟨l,r,d,e⟩:=Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hd (l:List (Matrix.TransvectionStruct A K)) :
      IsUnit (l.map toMatrix).prod.det:=by simp
  have hd' (l:List (Matrix.TransvectionStruct A K)) :
      IsUnit (x.infM (l.map toMatrix).prod).det :=
    (isUnit_iff_isUnit_det _).mp (((isUnit_iff_isUnit_det _).mpr (hd l)).map x.infHom)
  rw [e,infM_mul,infM_mul,rank_mul_eq_left_of_isUnit_det _ _ (hd r),
    rank_mul_eq_left_of_isUnit_det _ _ (hd' r),rank_mul_eq_right_of_isUnit_det _ _ (hd l),
    rank_mul_eq_right_of_isUnit_det _ _ (hd' l),
    show x.infM (diagonal d)=diagonal (fun s=>d (x.get s)) from x.vary_diagonal (fun _=>d),
    rank_diagonal,rank_diagonal]
  simpa only [Nat.card_eq_fintype_card] using x.card_get (d · ≠ 0)
lemma all_infM_iff [Zero K] [Nonempty S] (p:K→Prop) (hp:p 0) (M:Matrix A A K) :
    (∀ i j,p (x.infM M i j)) ↔ ∀ i j,p (M i j):=by
  constructor
  · intro h i j
    obtain ⟨s,rfl⟩:=x.surject i
    simpa only [infM,vary_put] using h s (x.put s j)
  · intro h i j
    classical
    simp only [infM,vary,of_apply]
    split
    · apply h
    · exact hp
end OAI.NumberTheory.RankCircuits.Pas.Port
namespace OAI.NumberTheory.RFS.Op
variable {S A B:Obj.{0}} {K G:Type} [Field K] {n:(fixed ℕ)} (x:HP S A)
def inflate (M:Op A K G):Op S K G:=(by refine (imB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) _).pick ?_;exact (fun ρ=>Port.infM ρ.1.2 ρ.2))
lemma inflate_subport (y:HP A B) (M:Op B K G) :
    inflate (hpSub x y) M=inflate x (inflate y M):=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) B) A) x) y) M) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨_,S⟩,B⟩,A⟩,x⟩,y⟩,M⟩)
  apply Port.infM_subport
section predicates
variable [hs:Nonempty S]
@[simp] lemma inflate_bdd (M:Op A K G) (c:(fixed ℝ)) :
    (inflate x M).Bdd c↔M.Bdd c:=by
  have hS:Nonempty (S.El):=hs
  (revert hS;refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) c) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩,c⟩ hs)
  exact x.all_infM_iff (fun m=>∀ g (v:Arch K), ‖v (m.coeff g)‖ ≤ Real.exp c)
    (by simp [Real.exp_nonneg]) M
@[simp] lemma inflate_supported (M:Op A K G) (s:Set G) :
    (inflate x M).Supported s↔M.Supported s:=by
  have hS:Nonempty (S.El):=hs
  (revert hS;refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩ hs)
  exact x.all_infM_iff (fun m=>∀ g,m.coeff g≠0 → g∈s) (by simp) M
@[simp] lemma inflate_integral (M:Op A K G) :
    (inflate x M).Integral↔M.Integral:=by
  have hS:Nonempty (S.El):=hs
  (revert hS;refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩ hs)
  exact x.all_infM_iff (fun m=>∀ g,IsIntegral ℤ (m.coeff g)) (by simp [isIntegral_zero]) M
@[simp] lemma logHouse_inflate (M:Op A K G) :
    (inflate x M).logHouse=M.logHouse:=by
  have h:∀ c,_:=inflate_bdd x M
  (revert h;refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩ h)
  dsimp only at h ⊢
  simp_rw [h]
@[simp] lemma cost_inflate (M:Op A K G) :
    (inflate x M).cost n=M.cost n:=by simp [cost]
@[simp] lemma inflate_finiteSupport (M:Op A K G) :
    (inflate x M).FiniteSupport↔M.FiniteSupport:=by simp [FiniteSupport]
@[simp] lemma inflate_good (M:Op A K G) :
    (inflate x M).Good n↔M.Good n:=by
  constructor <;> rintro ⟨a,b,c⟩ <;> constructor <;> simp_all
@[simp] lemma inflate_pure [Group G] (M:Op A K G) :
    (inflate x M).Pure↔M.Pure:=inflate_supported ..
end predicates
variable [Group G]
lemma matrix_inflate (M:Op A K G) :
    (inflate x M).matrix=hpInflate x M.matrix:=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩)
  symm
  exact x.vary_map (fun _=>M) _ (by simp)
lemma inflate_ofMatrix (M:HMatrix A A K) :
    inflate x (ofMatrix M)=(ofMatrix (hpInflate x M):Op S K G):=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩)
  exact x.vary_map (fun _=>M) _ (by simp)
variable [HIdx S] [HIdx A]
@[simp] lemma inflate_mul (M N:Op A K G) :
    inflate x (M*N)=inflate x M*inflate x N:=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) (idxFin (I:=A))) M) N) (idxFin (I:=S))) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,cap3⟩,M⟩,N⟩,cap6⟩;letI:=cap3;letI:=cap6)
  exact x.infM_mul ..
@[simp] lemma inflate_one:inflate x (1:Op A K G)=1:=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) (idxDec (I:=A))) (idxDec (I:=S))) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,cap3⟩,cap4⟩;letI:=cap3;letI:=cap4)
  exact x.vary_one
@[simp] lemma inflate_zero:inflate x (0:Op A K G)=0:=by
  (refine (askB1 (adB1 (adB1 (adB1 start S) A) x) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨_,S⟩,A⟩,x⟩)
  exact x.vary_zero
@[simp] lemma inflate_add (M N:Op A K G) :
    inflate x (M+N)=inflate x M+inflate x N:=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) N) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,M⟩,N⟩)
  exact x.vary_add ..
def inflateHom:Op A K G →+* Op S K G where
  toFun:=inflate x
  map_mul':=inflate_mul x
  map_one':=inflate_one x
  map_zero':=inflate_zero x
  map_add':=inflate_add x
lemma inflate_isUnit {M:Op A K G} (h:IsUnit M):IsUnit (inflate x M):=h.map (inflateHom x)
@[simp] lemma inflate_scalar (c:Hy K):inflate x (scalar c)=(scalar c:Op S K G):=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) (idxDec (I:=A))) c) (idxDec (I:=S))) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,cap3⟩,c⟩,cap5⟩;letI:=cap3;letI:=cap5)
  exact x.vary_diagonal _
@[simp] lemma inflate_gate (g:G):inflate x (gate g)=(gate g:Op S K G):=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) (idxDec (I:=A))) (idxDec (I:=S))) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,cap3⟩,cap4⟩;letI:=cap3;letI:=cap4)
  exact x.vary_diagonal _
@[simp] lemma inflate_mask (p:IPred A) :
    inflate x (mask p)=(mask (icomp p (hpGet x)):Op S K G):=by
  (refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) (idxDec (I:=A))) p) (idxDec (I:=S))) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,cap3⟩,p⟩,cap5⟩;letI:=cap3;letI:=cap5)
  exact x.vary_diagonal _
@[simp] lemma inflate_rat [Nonempty S] (M:Op A K G) :
    (inflate x M).Rat n↔M.Rat n:=by
  unfold Rat
  refine exists_congr fun b => ?_
  rw [← inflate_scalar x b, ← inflate_mul,inflate_good,inflate_good]
open ShelfModel Transfer Transfer.Prog
private lemma rawRankV {Γ:Type*} {C:Context Γ} {T:Γ→Type} [HIdx S]
    {F:∀ t,Fintype (T t)} {M:Op S K G}
    {B:∀ t,Matrix (T t) (T t) (MonoidAlgebra K G)}
    (h:Val C S T)
    (u:Val C (idxFin (I:=S)) (a:=fun t=>Fintype (T t)) F)
    (q:Val C M (a:=fun t=>Matrix (T t) (T t) (MonoidAlgebra K G)) B) :
    Val C M.rawRank (a:=fun _=>ℕ)
      (fun t=>letI:=F t;((B t).map fun a=>a.coeff (1:G)).rank) :=
  ⟨fun d=>rep_read _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty (h.get d)) (u.get d)) (q.get d))⟩
private lemma inflateV {Γ:Type*} {C:Context Γ} {T U:Γ→Type}
    {x:HP S A} {M:Op A K G} {X:∀ t,Port (T t) (U t)}
    {B:∀ t,Matrix (U t) (U t) (MonoidAlgebra K G)}
    (h:Val C S T) (u:Val C A U)
    (p:Val C x (a:=fun t=>Port (T t) (U t)) X)
    (q:Val C M (a:=fun t=>Matrix (U t) (U t) (MonoidAlgebra K G)) B) :
    Val C (inflate x M) (a:=fun t=>Matrix (T t) (T t) (MonoidAlgebra K G))
      (fun t=>Port.infM (X t) (B t)) :=
  ⟨fun d=>rep_read _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty (h.get d)) (u.get d)) (p.get d)) (q.get d))⟩
private lemma cardV {Γ:Type*} {C:Context Γ} {T:Γ→Type} (h:Val C S T) :
    Val C (hcard S) (a:=fun _=>ℕ) (fun t=>Nat.card (T t)) :=
  ⟨fun d=>rep_hcard (h.get d)⟩
private lemma portRankBridge {T U:Type} [Fintype T] [Fintype U]
    (x:Port T U) (M:Matrix U U (MonoidAlgebra K G)) :
    ((x.infM M).map (fun a=>a.coeff (1:G))).rank*Nat.card U =
      (M.map (fun a=>a.coeff (1:G))).rank*Nat.card T:=by
  have h:=x.vary_map (fun _=>M) (fun a=>a.coeff (1:G)) (by simp)
  unfold Port.infM
  rw [← h]
  exact x.rank_infM _
lemma rawRank_inflate (M:Op A K G) :
    (inflate x M).rawRank*hcard A=M.rawRank*hcard S:=by
  let D:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) M) (idxFin (I:=S))) (idxFin (I:=A))
  refine Claim.use (C:=D) ?_ ?_
  · constructor
    apply eqV
    · apply mapV₂
      · apply rawRankV
        · exact prev (prev (prev here2))
        · exact here1
        · apply inflateV
          · exact prev (prev (prev here2))
          · exact prev (prev here2)
          · exact prev here2
          · exact here2
      · exact cardV (prev (prev here2))
    · apply mapV₂
      · apply rawRankV
        · exact prev (prev here2)
        · exact here
        · exact here2
      · exact cardV (prev (prev (prev here2)))
  · intro t
    letI:=t.1.2
    letI:=t.2
    exact portRankBridge t.1.1.1.2 t.1.1.2
@[simp] lemma rank_inflate [hs:Nonempty S] (M:Op A K G) :
    (inflate x M).rank=M.rank:=by
  unfold rank
  congr 1
  have h:=rawRank_inflate x M
  generalize (inflate x M).rawRank=u,M.rawRank=v at *
  have hS:Nonempty S.El:=hs
  revert hS h
  refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) u) v) (idxFin (I:=S))) (idxFin (I:=A))) _).use ?_
  dsimp only [askB1,imB1]
  rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,u⟩,v⟩,i⟩,j⟩ h hS
  dsimp only at *
  letI:=i
  letI:=j
  have:Nonempty A:=hS.map x.get
  have ha:=Nat.card_pos (α:=A)
  have hs:=Nat.card_pos (α:=S)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast h
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits NSA Pas Classical
section
open OAI.NumberTheory.RFS
lemma OAI.NumberTheory.RFS.map_inverse {R T:Type*} [MonoidWithZero R] [MonoidWithZero T]
    {F:Type*} [FunLike F R T] [MonoidHomClass F R T] (f:F) {r:R} (h:IsUnit r) :
    f (Ring.inverse r)=Ring.inverse (f r):=by
  apply (h.map f).mul_left_cancel
  rw [← map_mul,Ring.mul_inverse_cancel _ h,map_one,Ring.mul_inverse_cancel _ (h.map f)]
end
namespace OAI.NumberTheory.RFS.Op
variable {S A B:Obj.{0}} {K G:Type} [Field K]
lemma coeff_inflate (x:HP S A) (M:Op A K G) (i j:S) (g:Hy G) :
    (inflate x M).coeff i j g =
      if hpPut x i (x j)=j then M.coeff (x i) (x j) g else 0:=by
  split_ifs with h
  all_goals
    revert h
    refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) A) x) i) j) M) g) _).use ?_
    dsimp only [askB1,imB1]
    rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,A⟩,x⟩,i⟩,j⟩,M⟩,g⟩ h
    dsimp only at h
    simp [Port.infM,Port.vary,Port.Fiber,h]
variable {x:HP S A} {y:HP S B} {M:Op A K G} {i j:S} {g:Hy G}
lemma coeff_ne_of_inflate (h:(inflate x M).coeff i j g≠0) :
    M.coeff (x i) (x j) g≠0:=by
  rw [coeff_inflate] at h
  split at h
  · exact h
  · exact (h rfl).elim
lemma diag_inflate (ho:hpOrth y x) (h:(inflate x M).coeff i j g≠0) :
    y i=y j:=by
  rw [coeff_inflate] at h
  split at h
  next he =>
    (revert ho he;refine (askB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) B) A) y) x) i) j) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,B⟩,A⟩,y⟩,x⟩,i⟩,j⟩ ho he)
    exact (ho.other.fiber he).symm
  exact (h rfl).elim
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits NSA Classical
section
open OAI.NumberTheory.RFS
lemma Matrix.isUnit_iff_rank_card {S:Type*} [Fintype S] [DecidableEq S]
    {F:Type*} [Field F] (M:Matrix S S F) :
    IsUnit M↔M.rank=Nat.card S:=by
  rw [Nat.card_eq_fintype_card]
  refine ⟨Matrix.rank_of_isUnit M,fun h=>Matrix.mulVec_surjective_iff_isUnit.mp ?_⟩
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  exact h
end
namespace OAI.NumberTheory.RFS.Op
variable {K G:Type} [Field K] [Group G]
variable {S:Obj.{0}} [HIdx S] {A B:Op S K G} {H:Subgroup G}
private def project (H:Subgroup G) (A:Op S K G):Op S K G :=
  (by refine (imB1 (adB1 (adB1 start S) A) _).pick ?_;exact (fun ρ=>Matrix.map ρ.2 fun m=>MonoidAlgebra.ofCoeff (Finsupp.filter (fun x=>x∈H) m.coeff)))
private lemma project_one (H:Subgroup G):project H (1:Op S K G)=1:=by
  (refine (askB1 (adB1 (adB1 start S) (idxDec (I:=S))) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨_,S⟩,cap1⟩;letI:=cap1)
  ext i j g
  rw [Matrix.map_apply,MonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
  by_cases hg:g∈H
  · exact ite_eq_left hg
  have hg':1≠g:=by rintro rfl;exact hg H.one_mem
  rw [ite_eq_right hg,Matrix.one_apply]
  split <;> simp [MonoidAlgebra.one_def,hg']
private lemma projectMatrixMul {T:Type} [Fintype T]
    (X Y:Matrix T T (MonoidAlgebra K G))
    (h:∀ i j g,(X i j).coeff g≠0 → g∈H) :
    X*(Y.map fun m=>MonoidAlgebra.ofCoeff (Finsupp.filter (fun x=>x∈H) m.coeff)) =
      ((X*Y).map fun m=>MonoidAlgebra.ofCoeff (Finsupp.filter (fun x=>x∈H) m.coeff)):=by
  ext i j g
  rw [Matrix.map_apply,MonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
  simp only [Matrix.mul_apply,Matrix.map_apply,MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply,MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.filter_apply]
  split_ifs with hg
  · refine Finset.sum_congr rfl fun l _=>Finsupp.sum_congr fun x hx => ?_
    have hx:=h i l x (Finsupp.mem_support_iff.mp hx)
    rw [ite_eq_left (H.mul_mem (H.inv_mem hx) hg)]
  · unfold Finsupp.sum
    refine Finset.sum_eq_zero fun l _=>Finset.sum_eq_zero fun x hx => ?_
    have hx:=h i l x (Finsupp.mem_support_iff.mp hx)
    dsimp only
    rw [ite_eq_right,mul_zero]
    exact fun hx'=>hg (by simpa using H.mul_mem hx hx')
set_option maxHeartbeats 850000 in
private lemma project_mul (h:A.Supported H) (B:Op S K G) :
    A*project H B=project H (A*B):=by
  (revert h;refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) A) (idxFin (I:=S))) B) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨_,S⟩,A⟩,cap3⟩,B⟩ h;letI:=cap3)
  exact projectMatrixMul A B h
lemma Supported.inverse (h:A.Supported H):(Ring.inverse A).Supported H:=by
  by_cases hu:IsUnit A
  · rw [show Ring.inverse A=project H (Ring.inverse A) by
      apply hu.mul_left_cancel;rw [project_mul h,Ring.mul_inverse_cancel _ hu,project_one]]
    generalize Ring.inverse A=X
    (refine (askB1 (adB1 (adB1 start S) X) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨_,S⟩,X⟩)
    intro i j g
    rw [Matrix.map_apply,MonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
    exact fun h=>of_not_not fun e=>h (ite_eq_right e)
  rw [Ring.inverse_non_unit _ hu]
  exact supported_zero _
lemma Pure.inverse (h:A.Pure):(Ring.inverse A).Pure :=
  Supported.inverse (H:=⊥) h
lemma Supported.mul_subgroup (h:A.Supported H) (h':B.Supported H) :
    (A*B).Supported H:=(h.mul h').mono (by rintro _ ⟨_,ha,_,hb,rfl⟩;exact H.mul_mem ha hb)
lemma Pure.supported_subgroup (h:A.Pure) (H:Subgroup G):A.Supported H :=
  Supported.mono h (Set.singleton_subset_iff.mpr H.one_mem)
def ofMatrixHom:(HMatrix S S K) →+* Op S K G where
  toFun:=ofMatrix
  map_add':=ofMatrix_add
  map_mul':=ofMatrix_mul
  map_one':=ofMatrix_one
  map_zero':=ofMatrix_zero
lemma Pure.isUnit_matrix (hp:A.Pure) (h:IsUnit A):IsUnit A.matrix:=by
  refine isUnit_iff_exists.mpr ⟨(Ring.inverse A).matrix, ?_, ?_⟩
  · rw [← hp.matrix_mul hp.inverse,Ring.mul_inverse_cancel _ h,
      ← ofMatrix_one,matrix_ofMatrix]
  · rw [← hp.inverse.matrix_mul hp,Ring.inverse_mul_cancel _ h,
      ← ofMatrix_one,matrix_ofMatrix]
lemma isUnit_ofMatrix {M:HMatrix S S K} :
    IsUnit (ofMatrix M:Op S K G)↔IsUnit M:=by
  constructor
  · intro h
    simpa using (pure_ofMatrix _).isUnit_matrix h
  · exact fun h=>h.map ofMatrixHom
lemma Pure.isUnit_iff (hp:A.Pure):IsUnit A↔A.rawRank=hcard S:=by
  have h:IsUnit A.matrix↔A.rawRank=hcard S:=by
    rw [isUnit_iff_exists]
    (refine (askB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) A) (idxDec (I:=S))) _).use ?_;dsimp only [askB1,imB1];rintro ⟨⟨⟨⟨_,S⟩,cap1⟩,A⟩,cap3⟩;letI:=cap1;letI:=cap3)
    exact isUnit_iff_exists.symm.trans (Matrix.isUnit_iff_rank_card _)
  rw [← h, ← isUnit_ofMatrix (G:=G),hp.ofMatrix_matrix]
lemma Pure.rank_one [hs:Nonempty S] (hp:A.Pure) (h:IsUnit A):A.rank=1:=by
  rw [rank,hp.isUnit_iff.mp h,div_self,HasSt.one.sts_eq]
  have:HFinite S:=inferInstance
  obtain ⟨v⟩:=hs
  revert this
  refine (askB1 (adB1 (adB1 start S) v) _).use ?_
  dsimp only [askB1,imB1]
  rintro ⟨⟨_,S⟩,v⟩ fin
  have:Finite S:=fin
  have:Nonempty S:=⟨v⟩
  exact_mod_cast (Nat.card_pos (α:=S)).ne'
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Growth Pas
structure Gauge (D:Script) where
  theta:D.K
  unit:∀ q (v:FinEmb D.K q), ‖v theta‖ = 1
  arch:∀ v:Arch D.K, ‖v theta‖ ≤ Real.exp 1
  J:(fixed ℕ)
  port:HP D.S (HFin J)
  fits:(Grow 2 ((J:(fixed ℝ))) ((D.n:(fixed ℝ))))
namespace Gauge
variable {K:Type} [Field K]
def rows (h:K) (J r:ℕ):Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j↦h^(i.val+r*J)*(i.val+r*J).choose j.val
def inv (h:K) (J:ℕ):Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j↦(-1)^(i.val - j.val)*i.val.choose j.val*h⁻¹^j.val
variable {D:Script} (g:Gauge D)
def h (σ:D.Br):D.K:=σ⁻¹ g.theta
def Gmat (J:(fixed ℕ)) (x:Hy K) (r:(fixed ℕ)):Op (HFin J) K Gate :=
  Op.ofMatrix (by refine (imB1 (adB1 (adB1 (adB1 start x) J) r) _).pick ?_;exact (fun ρ=>rows ρ.1.1.2 ρ.1.2 ρ.2))
def Bmat (J:(fixed ℕ)) (x:Hy K):Op (HFin J) K Gate :=
  Op.ofMatrix (by refine (imB1 (adB1 (adB1 start x) J) _).pick ?_;exact (fun ρ=>inv ρ.1.2 ρ.2))
def G (r:ℕ):D.Bop:=fun σ ↦
  Op.inflate g.port (Gmat g.J (std (g.h σ)) (std r))
def B:D.Bop:=fun σ↦Op.inflate g.port (Bmat g.J (std (g.h σ)))
def extra (r:ℕ):D.Bop:=g.G r*g.B
structure OK:Prop where
  Ggood (r:ℕ):(g.G r).Good
  Gpure (r:ℕ):(g.G r).Pure
  Bgood:g.B.Good
  Bpure:g.B.Pure
  extraGood (r:ℕ):(g.extra r).Good
  extraPure (r:ℕ):(g.extra r).Pure
  GB:g.G 0*g.B=1
  BG:g.B*g.G 0=1
  cost:(g.G 0).Costs (2*sts ((g.J:(fixed ℝ))/D.n))
end Gauge
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open HMeasure
variable {G g:Scale} {I:NSA.Obj}
lemma budget_reval (μ:HMeasure I) [SlimSupport μ]
    [G.ModMass μ] [g.ModMass μ] {f:I→G.R}
    (b:∀ i∈supp μ,g.Mod (f i))
    (hf:Legal f:=by assumption) :
    g.Mod (reval μ f):=by
  obtain ⟨a,ha⟩:=hf.approxRes_on μ
  have h:=reval_approx_on μ (by exact (fun w0=>(legal_ieval_const a w0))) ha
  have bm:=heval_mod μ (G:=g) (f:=ieval a) (by exact (fun w0=>(legal_ieval_const a w0)))
    (fun i hi=>AlmostEq.transferGrow (AlmostEq.symm (ha i hi)) (b i hi))
  exact AlmostEq.transferGrow h bm
lemma budget_sumOn (s:HFinset I)
    [G.Light s] [g.Light s] {f:I→G.R}
    (b:∀ i∈s,g.Mod (f i))
    (hf:Legal f:=by assumption) :
    g.Mod (Scale.sumOn s f) :=
  have:SlimSupport (count s):=G.count_slim s
  budget_reval (count s) (by simpa using b) hf
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Growth Pas
open OAI.NumberTheory.RankCircuits.Square (Stamp Slot)
def CoreStamp (s:Stamp):Prop:=s.a=s.t∧s.ell=1/10
namespace Gauge
variable {D:Script}
structure Ramp (_:Gauge D) where
  slot:Stamp
  N:ℕ
  [pos:NeZero N]
  thinner:Fin N→Option Stamp
  thin i s:thinner i=some s→s.Thin slot
instance rinst95c89b55:rankInstanceType (@Ramp.pos) := @Ramp.pos
namespace Ramp
variable {g:Gauge D} (r:g.Ramp)
def order:(fixed ℕ):=Slot.m (std r.slot) D.n
def l:(Arr (HFin g.J) (fixed ℕ)) :=
  (by refine (imB1 (adB1 (adB1 start g.4) D.6) _).pick ?_;exact (fun ρ=>fun (j:Fin ρ.1.2) => @Option.elim Stamp ℕ (@thinner D g r (@bucketStd r.N (by (exact @pos D g r)) ρ.1.2 j)) 0 (fun s=>Stamp.m s ρ.2)))
def slack (D:Script):ℝ:=(1+rdLog D.K)⁻¹
lemma slack_pos (D:Script):0<slack D:=by
  rw [slack]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (rdLog_nonneg _))
lemma slack_le (D:Script):slack D≤1:=by
  rw [slack]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (rdLog_nonneg _))
structure Eligible:Prop where
  core:CoreStamp r.slot
  padding:2*r.order≤g.J
  dvd:std r.N ∣ g.J
  mono {j j'}:hval j≤hval j' → r.l j≤r.l j'
  edge {j}:g.J≤2*hval j → r.l j=r.order
  ramp {j j'}:hval j≤hval j' →
    (r.l j':(fixed ℝ)) - r.l j≤(hval j':(fixed ℝ)) - hval j+std (slack D)*r.order
open Classical in
def probe (h:g.OK):Fee.Probe D where
  N:=r.N
  block:=icomp (bucket r.N g.J) (hpGet g.port)
  thinner:=r.thinner
  A:=g.G 0
  B:=g.B
  extra:=Finset.image g.extra (Finset.range (Module.finrank ℚ D.K+1))
  okA σ:=⟨h.Ggood 0 σ,h.Gpure 0 σ⟩
  okB σ:=⟨h.Bgood σ,h.Bpure σ⟩
  okExtra x hx:=by
    obtain ⟨i, -, rfl⟩:=Finset.mem_image.mp hx
    exact fun σ↦⟨h.extraGood i σ,h.extraPure i σ⟩
  inv₁:=h.BG
  inv₂:=h.GB
def fee (h:g.OK):Fee D:=⟨r.slot,some (r.probe h)⟩
lemma valid_top (h:g.OK):(r.fee h).Valid ⊤ where
  mem:=Menu.mem_top _
  thinner hp:=by
    cases hp
    exact fun i s he↦⟨Menu.mem_top _,r.thin i s he⟩
end Ramp
end Gauge
structure Opening (C:ℝ) (D:Script) (fee:Fee D→ℝ):Prop where
  ordinary {s}:CoreStamp s→fee (.ordinary s)≤C*s.t
  ramp (g:Gauge D) (h:g.OK) (r:g.Ramp) :
    r.Eligible→fee (r.fee h)≤C*sts ((g.J:(fixed ℝ))/D.n)
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Pas Growth
namespace Op
variable {S:Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
    {p:Nat.Primes} {w:FinEmb K p}
lemma local_zero:(0:Op S K G).Local w :=
  ⟨pure_zero.supp,integralAt_zero⟩
lemma Local.sum {ι:Type*} {s:Finset ι} {X:ι→Op S K G}
    (h:∀ i∈s,(X i).Local w):(∑ i∈s,X i).Local w :=
  Finset.sum_induction _ _ (fun _ _=>Local.add) local_zero h
end Op
namespace Gauge
variable (D:Script) {p:Nat.Primes}
abbrev Band:=Fin (Module.finrank ℚ D.K+1)
abbrev Cell (w:FinEmb D.K p) (τ:D.Br) :=
  {σ:D.Br // D.Block w σ τ}
variable {D} (g:Gauge D) (w:FinEmb D.K p) (τ:D.Br)
def RowCert (X:Cell D w τ→D.R):Prop :=
  ∀ r:Band D, ∃ C:Band D→D.R, ∀ σ:Cell D w τ,
    (∀ t,(C t).Local (D.emb w σ.val)) ∧
    (∑ t,C t*g.G t.val σ.val)*X σ=g.G r.val σ.val
variable {g w τ} {X Y:Cell D w τ→D.R}
lemma RowCert.fixed (A:D.R) (e:∀ σ,X σ=A) (hu:IsUnit A)
    (hl:∀ σ:Cell D w τ,(Ring.inverse A).Local (D.emb w σ.val))
    (hc:∀ r σ,Commute (g.G r σ) A) :
    g.RowCert w τ X:=by
  intro r
  refine ⟨fun t=>if t=r then Ring.inverse A else 0,fun σ=>⟨fun t => ?_, ?_⟩⟩
  · dsimp only
    split
    · exact hl σ
    · exact Op.local_zero
  · simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [e,mul_assoc,(hc _ _).eq, ← mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul]
private lemma compose {R ι:Type*} [Semiring R] [Fintype ι] {x y:R} {r:ι}
    {C g:ι→R} {B:ι→ι→R}
    (hx:∀ s,(∑ t,B s t*g t)*x=g s)
    (hy:(∑ s,C s*g s)*y=g r) :
    (∑ t,(∑ s,C s*B s t)*g t)*(x*y)=g r:=by
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm, ← hy,Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hx s]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
lemma RowCert.mul (hx:g.RowCert w τ X) (hy:g.RowCert w τ Y) :
    g.RowCert w τ (fun σ=>X σ*Y σ):=by
  intro r
  obtain ⟨C,hC⟩:=hy r
  choose B hB using hx
  refine ⟨fun t => ∑ s,C s*B s t,fun σ=>⟨fun t => ?_, ?_⟩⟩
  · exact Op.Local.sum (fun s _=>((hC σ).1 s).mul ((hB s σ).1 t))
  · exact compose (B:=B) (C:=C) (r:=r) (x:=X σ) (y:=Y σ)
      (g:=fun t=>g.G t.val σ.val) (fun s=>(hB s σ).2) (hC σ).2
lemma of_cells {P:D.Br→D.R→Prop}
    (h:∀ τ, ∃ X:Cell D w τ→D.R,(∀ σ,P σ.val (X σ))∧g.RowCert w τ X) :
    ∃ X:D.Bop,(∀ σ,P σ (X σ)) ∧
      ∃ C:ℕ→D.Bop,(∀ r,(C r).Local w∧(C r).BlockConst w) ∧
        (∑ r∈Finset.range (Module.finrank ℚ D.K+1),C r*g.G r)*X=g.G 0:=by
  let s:=QuotientGroup.rightRel (padInertia w)
  let rep:=fun σ=>(Quotient.mk s σ).out
  let mark (σ):Cell D w (rep σ):=⟨σ,
    (mem_padInertia ..).mp (QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s:=s) σ))⟩
  choose X hx hX using h
  choose C hC using (fun τ=>hX τ 0)
  refine ⟨fun σ=>X _ (mark σ),fun σ=>hx _ (mark σ),
    fun r σ=>C (rep σ) (Fin.ofNat _ r),fun r=>⟨fun σ=>(hC _ (mark σ)).1 _, ?_⟩, ?_⟩
  · intro σ τ he
    have h':rep τ=rep σ:=congrArg Quotient.out (Quotient.sound
      (s:=s) (QuotientGroup.rightRel_apply.mpr ((mem_padInertia ..).mpr he)))
    dsimp only
    rw [h']
  · rw [← Fin.sum_univ_eq_sum_range]
    funext σ
    rw [Pi.mul_apply,Finset.sum_apply]
    simp only [Pi.mul_apply,Fin.ofNat_val_eq_self]
    exact (hC _ (mark σ)).2
end Gauge
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Growth
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Param MeasureTheory
namespace Budget
variable (u:Param)
structure Plan (D:Script) (q:ℚ) where
  g:Gauge D
  ok:g.OK
  lo:(D.n:(fixed ℝ))*std (scale q*u.L^2)≤g.J
  hi:(g.J:(fixed ℝ))≤(D.n:(fixed ℝ))*std (2*(scale q*u.L^2))
  N:ℕ
  [pos:NeZero N]
  many:64 ∣ N
  dvd:std N ∣ g.J
  fine:u.P^(100*A)≤(N:ℝ)*Gauge.Ramp.slack D
instance rinstd66a773d:rankInstanceType (@Plan.pos) := @Plan.pos
def mark (N:ℕ) (x:ℝ):Fin (N+1) :=
  ⟨min N ⌈N*u.L*x⌉₊, Nat.lt_succ_of_le (min_le_left ..)⟩
def request (N:ℕ) (x:ℝ) (i:Fin N):Fin (N+1) :=
  mark u N (x - tilt N i)
variable {u} {D:Script}
def thinner (q:ℚ) (N:ℕ) [NeZero N] (i:Fin (N+1)):Option Stamp :=
  if h:0 < i.val then
    some (thinSlot q (i.val/(N:ℚ)) (by have:=NeZero.pos N;positivity))
  else none
lemma thinner_spec (q:ℚ) (N:ℕ) [NeZero N] (i:Fin (N+1))
    (s:Stamp) (hs:thinner q N i=some s) :
    s∈targetMenu∧s.Thin (actSlot q):=by
  unfold thinner at hs
  split at hs
  · cases hs
    refine ⟨thinSlot_mem .., thinSlot_thin _ _ ?_⟩
    have:=NeZero.pos N
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  · cases hs
abbrev band:Set ℝ:=Set.Ioc (-(4*C0)) (2*C0)
namespace Plan
variable {q:ℚ} (p:Plan u D q)
def ofRequests (r:Fin p.N→Fin (p.N+1)):p.g.Ramp where
  slot:=actSlot q
  N:=p.N
  thinner i:=thinner q p.N (r i)
  thin _ _ he:=(thinner_spec _ _ _ _ he).2
def ramp (x:ℝ):p.g.Ramp :=
  p.ofRequests (request u p.N x)
def fee (x:ℝ):Fee D:=(p.ramp x).fee p.ok
lemma valid (x:ℝ):(p.fee x).Valid targetMenu where
  mem:=actSlot_mem _
  thinner hp:=by
    cases hp
    exact fun _ _ he↦thinner_spec _ _ _ _ he
def ticket (f:Fee D→ℝ):ℝ :=
  ∫ x in band,f (p.fee x)
def bill (f:Fee D→ℝ):ℝ :=
  (f (.ordinary (actSlot q))+p.ticket f)/(scale q*u.L^3)
lemma bill_congr {f f':Fee D→ℝ} (h:∀ b,b.Valid targetMenu→f b=f' b) :
    p.bill f=p.bill f':=by
  unfold bill ticket
  rw [h _ (Fee.valid_ordinary (actSlot_mem _))]
  simp_rw [h _ (p.valid _)]
end Plan
lemma monotone_mark (u:Param) (N:ℕ):Monotone (mark u N):=by
  intro x y h
  exact min_le_min le_rfl (Nat.ceil_mono
    (mul_le_mul_of_nonneg_left h (by have:=u.L_pos;positivity)))
lemma measurable_request (u:Param) (N:ℕ) :
    Measurable (request u N):=by
  apply Measurable.of_eval
  intro i
  exact (monotone_mark u N).measurable.comp (measurable_id'.sub_const _)
lemma integrable_request (u:Param) (N:ℕ) (f:(Fin N→Fin (N+1))→ℝ)
    {μ:Measure ℝ} [IsFiniteMeasure μ]:Integrable (fun x↦f (request u N x)) μ:=by
  have h:Integrable f (μ.map (request u N)) := .of_finite
  exact (integrable_map_measure h.1 (measurable_request ..).aemeasurable).mp h
namespace Plan
variable {q:ℚ} (p:Plan u D q)
lemma integrable (f:Fee D→ℝ):IntegrableOn (fun x↦f (p.fee x)) band volume :=
  integrable_request _ _ (fun r↦f ((p.ofRequests r).fee p.ok))
lemma ticket_isFee:IsFee p.ticket:=by
  let μ:=(volume.restrict band).map (request u p.N)
  have e:p.ticket=fun f ↦ ∑ r,μ.real {r}*f ((p.ofRequests r).fee p.ok):=by
    ext f
    have h:Integrable (fun r↦f ((p.ofRequests r).fee p.ok)) μ := .of_finite
    exact (integral_map (measurable_request ..).aemeasurable h.1).symm.trans (integral_fintype h)
  rw [e]
  exact IsFee.sum (fun _ _↦(IsFee.proj _).const_mul measureReal_nonneg)
lemma bill_isFee:IsFee p.bill :=
  ((IsFee.proj _).add p.ticket_isFee).div_const (by (have:=u.L_pos;have:=(scale_pos q);positivity))
lemma pieces_le {f:Fee D→ℝ} (hf:0≤f) (h:p.bill f≤21) :
    f (.ordinary (actSlot q)) ≤ scale q*u.L^4∧p.ticket f ≤ scale q*u.L^4:=by
  have h₁:0≤f (.ordinary (actSlot q)):=hf _
  have h₂:0≤p.ticket f:=p.ticket_isFee.nonneg hf
  rw [bill,div_le_iff₀ (by (have:=u.L_pos;have:=(scale_pos q);positivity))] at h
  have h':21*(scale q*u.L^3) ≤ scale q*u.L^4:=by (rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (u.coefLN (by decide) (by norm_num)) (scale_pos q).le)
  constructor <;> linarith
end Plan
end Budget
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
variable {s:AlphabetH} {a b:Target s}
open ShelfModel Transfer Transfer.Prog
private lemma bTag {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
    Val ctx (tags s) (fun l=>(S l).Tag) :=
  ⟨fun h=>rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h))⟩
private lemma bStore {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
    Val ctx (stores s) (fun l=>(S l).Store) :=
  ⟨fun h=>rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h))⟩
private lemma bTarget {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
    Val ctx (targets s) (fun l=>(S l).Target) :=
  ⟨fun h=>rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h))⟩
private lemma bExpr {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A) :
    Val ctx (exprs a) (fun l=>(S l).Expr (A l)) :=
  ⟨fun h=>rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (ha.get h))⟩
private lemma bCoef {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {k:Tag s} {K:∀ l:Γ,(S l).Tag} (hk:Val ctx k K)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A) :
    Val ctx (coefs k a) (fun l=>(S l).Coef (K l) (A l)) :=
  ⟨fun h=>rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hk.get h)) (ha.get h))⟩
private lemma bMaps {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
    {b:Target s} {B:∀ l:Γ,(S l).Target} (hb:Val ctx b B) :
    Val ctx (maps a b) (fun l=>(S l).WireMap (A l) (B l)) :=
  ⟨fun h=>rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (ha.get h)) (hb.get h))⟩
private lemma bOps {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
    Val ctx (ops s) (fun l=>(S l).Op) :=
  ⟨fun h=>rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h))⟩
private lemma bSockets {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
    Val ctx (sockets s) (fun l=>(S l).Socket) :=
  ⟨fun h=>rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h))⟩
private lemma bRegions {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
    Val ctx (regions s) (fun l=>Set (S l).Store) :=
  ⟨fun h=>rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h))⟩
def Expr.row (x:Expr a) (k:Tag s) (t:(fixed ℝ)) (i:Store s):Coef k a :=
  (by refine (im (extend (extend (extend (extend (extend (extend start s constV) a (bTarget here)) x (bExpr here1 here)) k (bTag here2)) t constV) i (bStore (prev (prev here2)))) _ ⟨_,by apply bCoef;exact prev (prev (prev here2));exact here2;exact prev (prev here2)⟩).pick ?_;exact (fun ρ=>DFunLike.coe (F:=Alphabet.Expr ρ.1.1.1.1.1.2 ρ.1.1.1.1.2) (β:=fun (k:Alphabet.Key ρ.1.1.1.1.1.2)=>Alphabet.Coef ρ.1.1.1.1.1.2 k.tag ρ.1.1.1.1.2) ρ.1.1.1.2 { tag:=ρ.1.1.2,time:=ρ.1.2,store:=ρ.2 }))
def Op.act (u:Op s) (x:Expr a):Expr a:=(by refine (im (extend (extend (extend (extend start s constV) a (bTarget here)) u (bOps here1)) x (bExpr here2 here1)) _ ⟨_,bExpr (prev here2) here2⟩).pick ?_;exact (fun ρ=>DFunLike.coe (ρ.1.2 ρ.1.1.2) ρ.2))
def WireMap.mapCoef {k:Tag s} (w:WireMap a b) (v:Coef k a):Coef k b :=
  (by refine (im (extend (extend (extend (extend (extend (extend start s constV) k (bTag here)) a (bTarget here1)) b (bTarget here2)) w (by apply bMaps;exact prev here2;exact here1;exact here)) v (by apply bCoef;exact prev (prev here2);exact prev here2;exact here2)) _ ⟨_,by apply bCoef;exact prev (prev (prev here2));exact prev (prev here2);exact here2⟩).pick ?_;exact (fun ρ=>DFunLike.coe (ρ.1.2 ρ.1.1.1.1.2) ρ.2))
def WireMap.map (w:WireMap a b) (x:Expr a):Expr b :=
  (by refine (im (extend (extend (extend (extend (extend start s constV) a (bTarget here)) b (bTarget here1)) w (by apply bMaps;exact here2;exact here1;exact here)) x (bExpr (prev here2) here2)) _ ⟨_,bExpr (prev (prev here2)) here2⟩).pick ?_;exact (fun ρ=>DFunLike.coe (Alphabet.Expr.map ρ.1.2) ρ.2))
def post (f:Socket s) (d:(fixed ℝ)):Op s:=(by refine (im (extend (extend (extend start s constV) f (bSockets here)) d constV) _ ⟨_,bOps here2⟩).pick ?_;exact (fun ρ=>Alphabet.post ρ.1.2 ρ.2))
def peek (f:Socket s):Op s:=(by refine (im (extend (extend start s constV) f (bSockets here)) _ ⟨_,bOps here1⟩).pick ?_;exact (fun ρ=>Alphabet.peek ρ.2))
def cut (U:Region s):Op s:=(by refine (im (extend (extend start s constV) U (bRegions here)) _ ⟨_,bOps here1⟩).pick ?_;exact (fun ρ=>Alphabet.cut ρ.2))
instance:One (Op s):=⟨(by refine (im (extend start s constV) _ ⟨_,bOps here⟩).pick ?_;exact (fun ρ x=>AddMonoidHom.id (Alphabet.Expr ρ.2 x)))⟩
instance:Mul (Op s):=⟨fun u v=>(by refine (im (extend (extend (extend start s constV) u (bOps here)) v (bOps here1)) _ ⟨_,bOps here2⟩).pick ?_;exact (fun ρ a=>AddMonoidHom.comp (ρ.1.2 a) (ρ.2 a)))⟩
private lemma bRow {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
    {x:Expr a} {X:∀ l:Γ,(S l).Expr (A l)} (hx:Val ctx x X)
    {k:Tag s} {K:∀ l:Γ,(S l).Tag} (hk:Val ctx k K)
    {t:fixed ℝ} {T:∀ l:Γ,ℝ} (ht:Val ctx t T)
    {i:Store s} {I:∀ l:Γ,(S l).Store} (hi:Val ctx i I) :
    Val ctx (x.row k t i) (a:=fun l=>(S l).Coef (K l) (A l)) (fun l=>X l ⟨K l,T l,I l⟩) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (ha.get h)) (hx.get h)) (hk.get h)) (ht.get h)) (hi.get h))⟩
private lemma bAct {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
    {u:Op s} {U:∀ l:Γ,(S l).Op} (hu:Val ctx u U)
    {x:Expr a} {X:∀ l:Γ,(S l).Expr (A l)} (hx:Val ctx x X) :
    Val ctx (u.act x) (fun l=>(U l (A l)) (X l)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (ha.get h)) (hu.get h)) (hx.get h))⟩
private lemma bMap {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
    {b:Target s} {B:∀ l:Γ,(S l).Target} (hb:Val ctx b B)
    {w:WireMap a b} {W:∀ l:Γ,(S l).WireMap (A l) (B l)} (hw:Val ctx w W)
    {x:Expr a} {X:∀ l:Γ,(S l).Expr (A l)} (hx:Val ctx x X) :
    Val ctx (w.map x) (fun l=>Alphabet.Expr.map (W l) (X l)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (ha.get h)) (hb.get h)) (hw.get h)) (hx.get h))⟩
private lemma bMapCoef {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {k:Tag s} {K:∀ l:Γ,(S l).Tag} (hk:Val ctx k K)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
    {b:Target s} {B:∀ l:Γ,(S l).Target} (hb:Val ctx b B)
    {w:WireMap a b} {W:∀ l:Γ,(S l).WireMap (A l) (B l)} (hw:Val ctx w W)
    {c:Coef k a} {C:∀ l:Γ,(S l).Coef (K l) (A l)} (hc:Val ctx c C) :
    Val ctx (w.mapCoef c) (fun l=>W l (K l) (C l)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hk.get h)) (ha.get h)) (hb.get h)) (hw.get h)) (hc.get h))⟩
private lemma bEAdd {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
    {x:Expr a} {X:∀ l:Γ,(S l).Expr (A l)} (hx:Val ctx x X)
    {y:Expr a} {Y:∀ l:Γ,(S l).Expr (A l)} (hy:Val ctx y Y) :
    Val ctx (x+y) (fun l=>X l+Y l) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (ha.get h)) (hx.get h)) (hy.get h))⟩
private lemma bCAdd {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {k:Tag s} {K:∀ l:Γ,(S l).Tag} (hk:Val ctx k K)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A)
    {c:Coef k a} {C:∀ l:Γ,(S l).Coef (K l) (A l)} (hc:Val ctx c C)
    {r:Coef k a} {R:∀ l:Γ,(S l).Coef (K l) (A l)} (hr:Val ctx r R) :
    Val ctx (c+r) (fun l=>C l+R l) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hk.get h)) (ha.get h)) (hc.get h)) (hr.get h))⟩
private lemma bPost {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {f:Socket s} {F:∀ l:Γ,(S l).Socket} (hf:Val ctx f F)
    {d:fixed ℝ} {D:∀ l:Γ,ℝ} (hd:Val ctx d D) :
    Val ctx (post f d) (fun l=>Alphabet.post (F l) (D l)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hf.get h)) (hd.get h))⟩
private lemma bPeek {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {f:Socket s} {F:∀ l:Γ,(S l).Socket} (hf:Val ctx f F) :
    Val ctx (peek f) (fun l=>Alphabet.peek (F l)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hf.get h))⟩
private lemma bCut {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {U:Region s} {Z:∀ l:Γ,Set (S l).Store} (hU:Val ctx U Z) :
    Val ctx (cut U) (fun l=>Alphabet.cut (Z l)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hU.get h))⟩
private lemma bIndex {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {f:Socket s} {F:∀ l:Γ,(S l).Socket} (hf:Val ctx f F)
    {i:Store s} {I:∀ l:Γ,(S l).Store} (hi:Val ctx i I) :
    Val ctx (f i) (fun l=>F l (I l)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hf.get h)) (hi.get h))⟩
private lemma bRange {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {f:Socket s} {F:∀ l:Γ,(S l).Socket} (hf:Val ctx f F) :
    Val ctx (f.range) (fun l=>Set.range (F l)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hf.get h))⟩
private lemma bMem {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {U:Region s} {Z:∀ l:Γ,Set (S l).Store} (hU:Val ctx U Z)
    {i:Store s} {I:∀ l:Γ,(S l).Store} (hi:Val ctx i I) :
    Rel ctx (i∈U) (fun l=>I l∈Z l) :=
  ⟨fun h=>tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hU.get h)) (hi.get h))⟩
private lemma bCZero {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {k:Tag s} {K:∀ l:Γ,(S l).Tag} (hk:Val ctx k K)
    {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A) :
    Val ctx ((0:Coef k a)) (fun l=>(0:(S l).Coef (K l) (A l))) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hk.get h)) (ha.get h))⟩
private lemma bOAdd {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {u:Op s} {U:∀ l:Γ,(S l).Op} (hu:Val ctx u U)
    {v:Op s} {V:∀ l:Γ,(S l).Op} (hv:Val ctx v V) :
    Val ctx (u+v) (fun l=>U l+V l) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hu.get h)) (hv.get h))⟩
private lemma bOMul {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
    {u:Op s} {U:∀ l:Γ,(S l).Op} (hu:Val ctx u U)
    {v:Op s} {V:∀ l:Γ,(S l).Op} (hv:Val ctx v V) :
    Val ctx (u*v) (fun l=>fun a=>(U l a).comp (V l a)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h)) (hu.get h)) (hv.get h))⟩
private lemma bOOne {Γ:Type*} {ctx:Context Γ}
    {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
    Val ctx ((1:Op s)) (fun l=>fun a=>AddMonoidHom.id ((S l).Expr a)) :=
  ⟨fun h=>rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (hs.get h))⟩
namespace Expr
variable (x y:Expr a) (k:Tag s) (t:(fixed ℝ)) (i:Store s)
variable (w:WireMap a b) (f:Socket s) (d:(fixed ℝ))
lemma ext (h:∀ k t i,x.row k t i=y.row k t i):x=y:=by
  revert h
  let z₀:=extend (extend (extend (extend start s constV) a (bTarget here)) x (bExpr here1 here)) y (bExpr here2 here1)
  have hs:Val z₀ s (fun z=>z.1.1.1.2):=⟨fun g=>g.1.1.1.2⟩
  refine (ask z₀ _
    ⟨fun z=>(∀ k t i,z.1.2 ⟨k,t,i⟩=z.2 ⟨k,t,i⟩)→z.1.2=z.2,by
      apply impV
      · refine everyV (bTag hs) (q:=fun z =>
          ∀ t i,z.1.1.2 ⟨z.2,t,i⟩=z.1.2 ⟨z.2,t,i⟩) ?_
        intro k
        let z₁:=extend z₀ k (bTag hs)
        refine everyV (constV (C:=z₁) (x:=ℝ)) (q:=fun z =>
          ∀ i,z.1.1.1.2 ⟨z.1.2,z.2,i⟩=z.1.1.2 ⟨z.1.2,z.2,i⟩) ?_
        intro t
        let z₂:=extend z₁ t constV
        have hs₂:Val z₂ s (fun z=>z.1.1.1.1.1.2):=⟨fun g=>g.1.1.1.1.1.2⟩
        refine everyV (bStore hs₂) (q:=fun z =>
          z.1.1.1.1.2 ⟨z.1.1.2,z.1.2,z.2⟩=z.1.1.1.2 ⟨z.1.1.2,z.1.2,z.2⟩) ?_
        intro i
        apply eqV <;> apply bRow <;> solve
          | repeat' first | rfl | apply here | apply prev | apply backV
      · exact eqV here1 here⟩).use ?_
  rintro ⟨⟨⟨⟨_,s⟩,a⟩,x⟩,y⟩ h
  exact DFinsupp.ext (fun k=>h k.tag k.time k.store)
@[simp] theorem row_add:(x+y).row k t i=x.row k t i+y.row k t i:=by
  refine (ask (extend (extend (extend (extend (extend (extend (extend start s constV) k (bTag here)) a (bTarget here1)) x (bExpr here2 here)) y (bExpr (prev here2) here1)) t constV) i (bStore (prev (prev (prev here2))))) _ ⟨_,by
      repeat' first
        | apply bRow | apply bEAdd | apply bCAdd
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,x⟩,y⟩,t⟩,i⟩
  rfl
@[simp] theorem row_zero:(0:Expr a).row k t i=0:=by
  have h:=row_add (0:Expr a) 0 k t i
  rw [zero_add] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))
@[simp] theorem row_neg:(-x).row k t i = -(x.row k t i):=by
  rw [eq_neg_iff_add_eq_zero,← row_add,neg_add_cancel,row_zero]
@[simp] theorem row_sub:(x - y).row k t i=x.row k t i - y.row k t i:=by
  rw [sub_eq_add_neg,row_add,row_neg,sub_eq_add_neg]
@[simp] theorem row_map:(w.map x).row k t i=w.mapCoef (x.row k t i):=by
  refine (ask (extend (extend (extend (extend (extend (extend (extend (extend start s constV) k (bTag here)) a (bTarget here1)) b (bTarget here2)) w (by apply bMaps;exact prev here2;exact here1;exact here)) x (bExpr (prev (prev here2)) here2)) t constV) i (bStore (prev (prev (prev (prev here2)))))) _ ⟨_,by
      repeat' first
        | apply bRow | apply bMap | apply bMapCoef
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,b⟩,w⟩,x⟩,t⟩,i⟩
  rfl
lemma row_post_at:((OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)).row k (t+d) (f i)=x.row k t i:=by
  refine (ask (extend (extend (extend (extend (extend (extend (extend (extend start s constV) k (bTag here)) a (bTarget here1)) f (bSockets here2)) d constV) x (bExpr (prev (prev here2)) here2)) t constV) i (bStore (prev (prev (prev (prev here2)))))) _ ⟨_,by
      repeat' first
        | apply bRow | apply bAct | apply bPost | apply bIndex | apply mapV₂
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,f⟩,d⟩,x⟩,t⟩,i⟩
  exact Alphabet.Expr.post_apply f d x ⟨k,t,i⟩
@[simp] theorem row_post:((OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)).row k t (f i)=x.row k (t-d) i:=by
  simpa using x.row_post_at k (t-d) i f d
lemma row_post_off (h:i∉f.range):((OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)).row k t i=0:=by
  revert h
  refine (ask (extend (extend (extend (extend (extend (extend (extend (extend start s constV) k (bTag here)) a (bTarget here1)) f (bSockets here2)) d constV) x (bExpr (prev (prev here2)) here2)) t constV) i (bStore (prev (prev (prev (prev here2)))))) _ ⟨_,by
      repeat' first
        | apply bMem | apply bRange | apply bRow | apply bAct | apply bPost | apply bCZero
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,f⟩,d⟩,x⟩,t⟩,i⟩
  intro h
  exact Alphabet.Expr.post_off f d x ⟨k,t,i⟩ h
@[simp] theorem row_peek:((OAI.NumberTheory.EllipticRank.Engine.Op.act (peek f) x)).row k t i=x.row k t (f i):=by
  refine (ask (extend (extend (extend (extend (extend (extend (extend start s constV) k (bTag here)) a (bTarget here1)) f (bSockets here2)) x (bExpr (prev here2) here1)) t constV) i (bStore (prev (prev (prev here2))))) _ ⟨_,by
      repeat' first
        | apply bRow | apply bAct | apply bPeek | apply bIndex
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,f⟩,x⟩,t⟩,i⟩
  change x ⟨k,t+0,f i⟩=x ⟨k,t,f i⟩
  rw [add_zero]
open Classical in
lemma row_cut (U:Region s) :
    ((OAI.NumberTheory.EllipticRank.Engine.Op.act (cut U) x)).row k t i=if i∈U then x.row k t i else 0:=by
  by_cases h:i∈U
  · rw [if_pos h]
    revert h
    refine (ask (extend (extend (extend (extend (extend (extend (extend start s constV) k (bTag here)) a (bTarget here1)) U (bRegions here2)) x (bExpr (prev here2) here1)) t constV) i (bStore (prev (prev (prev here2))))) _ ⟨_,by
      repeat' first
        | apply bMem | apply bRow | apply bAct | apply bCut | apply bCZero
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
    dsimp only [ask,im]
    rintro ⟨⟨⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,U⟩,x⟩,t⟩,i⟩
    intro h
    change Alphabet.Expr.cut U x ⟨k,t,i⟩=_
    simp only [Alphabet.Expr.cut_apply,h, ↓reduceIte]
  · rw [if_neg h]
    revert h
    refine (ask (extend (extend (extend (extend (extend (extend (extend start s constV) k (bTag here)) a (bTarget here1)) U (bRegions here2)) x (bExpr (prev here2) here1)) t constV) i (bStore (prev (prev (prev here2))))) _ ⟨_,by
      repeat' first
        | apply bMem | apply bRow | apply bAct | apply bCut | apply bCZero
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
    dsimp only [ask,im]
    rintro ⟨⟨⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,U⟩,x⟩,t⟩,i⟩
    intro h
    change Alphabet.Expr.cut U x ⟨k,t,i⟩=_
    simp only [Alphabet.Expr.cut_apply,h, ↓reduceIte]
end Expr
namespace WireMap
variable (w:WireMap a b) {k:Tag s} (x y:Expr a) (i j:Coef k a)
@[simp] theorem mapCoef_zero:w.mapCoef (0:Coef k a)=0:=by
  refine (ask (extend (extend (extend (extend (extend start s constV) k (bTag here)) a (bTarget here1)) b (bTarget here2)) w (by apply bMaps;exact prev here2;exact here1;exact here)) _ ⟨_,by
      repeat' first
        | apply bMapCoef | apply bCZero
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨_,s⟩,k⟩,a⟩,b⟩,w⟩
  exact map_zero (w k)
@[simp] theorem map_add:w.map (x+y)=w.map x+w.map y:=by
  refine (ask (extend (extend (extend (extend (extend (extend start s constV) a (bTarget here)) b (bTarget here1)) w (by apply bMaps;exact here2;exact here1;exact here)) x (bExpr (prev here2) here2)) y (bExpr (prev (prev here2)) (prev here2))) _ ⟨_,by
      repeat' first
        | apply bMap | apply bEAdd
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨⟨_,s⟩,a⟩,b⟩,w⟩,x⟩,y⟩
  exact (Alphabet.Expr.map w).map_add x y
@[simp] theorem map_sub:w.map (x - y)=w.map x - w.map y:=by
  rw [eq_sub_iff_add_eq,← map_add,sub_add_cancel]
end WireMap
namespace Op
variable (u v:Op s) (x y:Expr a)
@[simp] theorem act_add:(OAI.NumberTheory.EllipticRank.Engine.Op.act u ((x+y)))=(OAI.NumberTheory.EllipticRank.Engine.Op.act u x)+(OAI.NumberTheory.EllipticRank.Engine.Op.act u y):=by
  refine (ask (extend (extend (extend (extend (extend start s constV) a (bTarget here)) u (bOps here1)) x (bExpr here2 here1)) y (bExpr (prev here2) here2)) _ ⟨_,by
      repeat' first
        | apply bAct | apply bEAdd
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨_,s⟩,a⟩,u⟩,x⟩,y⟩
  exact map_add (u a) x y
@[simp] theorem act_zero:(OAI.NumberTheory.EllipticRank.Engine.Op.act u ((0:Expr a)))=0:=by
  have h:=act_add u (0:Expr a) 0
  rw [zero_add] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))
@[simp] theorem act_sub:(OAI.NumberTheory.EllipticRank.Engine.Op.act u ((x - y)))=(OAI.NumberTheory.EllipticRank.Engine.Op.act u x) - (OAI.NumberTheory.EllipticRank.Engine.Op.act u y):=by
  rw [eq_sub_iff_add_eq,← act_add,sub_add_cancel]
@[simp] theorem add_act:(OAI.NumberTheory.EllipticRank.Engine.Op.act ((u+v)) x)=(OAI.NumberTheory.EllipticRank.Engine.Op.act u x)+(OAI.NumberTheory.EllipticRank.Engine.Op.act v x):=by
  refine (ask (extend (extend (extend (extend (extend start s constV) a (bTarget here)) u (bOps here1)) v (bOps here2)) x (bExpr (prev here2) here2)) _ ⟨_,by
      repeat' first
        | apply bAct | apply bEAdd | apply bOAdd
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨_,s⟩,a⟩,u⟩,v⟩,x⟩
  rfl
@[simp] theorem zero_act:(OAI.NumberTheory.EllipticRank.Engine.Op.act ((0:Op s)) x)=0:=by
  have h:=add_act 0 0 x
  rw [zero_add] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))
@[simp] theorem neg_act:(OAI.NumberTheory.EllipticRank.Engine.Op.act ((-u)) x) = -((OAI.NumberTheory.EllipticRank.Engine.Op.act u x)):=by
  rw [eq_neg_iff_add_eq_zero,← add_act,neg_add_cancel,zero_act]
@[simp] theorem sub_act:(OAI.NumberTheory.EllipticRank.Engine.Op.act ((u - v)) x)=(OAI.NumberTheory.EllipticRank.Engine.Op.act u x) - (OAI.NumberTheory.EllipticRank.Engine.Op.act v x):=by
  rw [eq_sub_iff_add_eq,← add_act,sub_add_cancel]
@[simp] theorem one_act:(OAI.NumberTheory.EllipticRank.Engine.Op.act ((1:Op s)) x)=x:=by
  refine (ask (extend (extend (extend start s constV) a (bTarget here)) x (bExpr here1 here)) _ ⟨_,by
      repeat' first
        | apply bAct | apply bOOne
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨_,s⟩,a⟩,x⟩
  rfl
@[simp] theorem mul_act:(OAI.NumberTheory.EllipticRank.Engine.Op.act ((u*v)) x)=(OAI.NumberTheory.EllipticRank.Engine.Op.act u ((OAI.NumberTheory.EllipticRank.Engine.Op.act v x))):=by
  refine (ask (extend (extend (extend (extend (extend start s constV) a (bTarget here)) u (bOps here1)) v (bOps here2)) x (bExpr (prev here2) here2)) _ ⟨_,by
      repeat' first
        | apply bAct | apply bOMul
        | apply eqV | apply negV | apply impV
        | apply here | apply here1 | apply here2 | apply hereD
        | (solve | repeat' first | rfl | apply here | apply prev | apply backV)
        | rfl⟩).use ?_
  dsimp only [ask,im]
  rintro ⟨⟨⟨⟨⟨_,s⟩,a⟩,u⟩,v⟩,x⟩
  rfl
lemma ext (h:∀ a (x:Expr a),(OAI.NumberTheory.EllipticRank.Engine.Op.act u x)=(OAI.NumberTheory.EllipticRank.Engine.Op.act v x)):u=v:=by
  revert h
  let z₀:=extend (extend (extend start s constV) u (bOps here)) v (bOps here1)
  have hs:Val z₀ s (fun z=>z.1.1.2):=⟨fun g=>g.1.1.2⟩
  refine (ask z₀ _
    ⟨fun z=>(∀ a x,z.1.2 a x=z.2 a x)→z.1.2=z.2,by
      apply impV
      · refine everyV (bTarget hs) (q:=fun z =>
          ∀ x,z.1.1.2 z.2 x=z.1.2 z.2 x) ?_
        intro a
        let z₁:=extend z₀ a (bTarget hs)
        have hs₁:Val z₁ s (fun z=>z.1.1.1.2):=⟨fun g=>g.1.1.1.2⟩
        have ha₁:Val z₁ a (fun z=>z.2):=⟨fun g=>g.2⟩
        refine everyV (bExpr hs₁ ha₁) (q:=fun z =>
          z.1.1.1.2 z.1.2 z.2=z.1.1.2 z.1.2 z.2) ?_
        intro x
        apply eqV <;> apply bAct <;> solve
          | repeat' first | rfl | apply here | apply prev | apply backV
      · exact eqV here1 here⟩).use ?_
  rintro ⟨⟨⟨_,s⟩,u⟩,v⟩ h
  exact funext fun a=>AddMonoidHom.ext (h a)
@[simp] theorem post_id:post (Socket.id s) 0=1:=by
  refine ext _ _ fun _ z => ?_
  apply Expr.ext;intro k t i
  simpa only [Socket.id_apply,sub_zero,one_act] using z.row_post k t i (Socket.id s) 0
@[simp] theorem peek_post (f:Socket s):peek f*post f 0=1:=by
  refine ext _ _ fun _ z => ?_
  apply Expr.ext;intro k t i
  simp
lemma post_mul_post (f g:Socket s) (d e:(fixed ℝ)) :
    post f d*post g e=post (f.comp g) (d+e):=by
  refine ext _ _ fun _ z => ?_
  rw [mul_act]
  apply Expr.ext;intro k t i
  by_cases h:i∈(f.comp g).range
  · obtain ⟨j,rfl⟩:=(f.comp g).mem_range.mp h
    rw [Expr.row_post z _ _ _ (f.comp g)]
    simp [sub_add_eq_sub_sub]
  rw [Expr.row_post_off _ _ _ _ _ _ h]
  by_cases hi:i∈f.range
  · obtain ⟨j,rfl⟩:=f.mem_range.mp hi
    rw [Expr.row_post]
    refine Expr.row_post_off _ _ _ _ _ _ (fun hj=>h ?_)
    obtain ⟨k,rfl⟩:=g.mem_range.mp hj
    exact (f.comp g).mem_range.mpr ⟨k,Socket.comp_apply ..⟩
  exact Expr.row_post_off _ _ _ _ _ _ hi
lemma post_map (w:WireMap a b) (f:Socket s) (d:(fixed ℝ)) :
    (OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) (w.map x))=w.map ((OAI.NumberTheory.EllipticRank.Engine.Op.act (post f d) x)):=by
  apply Expr.ext;intro k t i
  by_cases h:i∈f.range
  · obtain ⟨_,rfl⟩:=f.mem_range.mp h;simp
  rw [Expr.row_map,Expr.row_post_off _ _ _ _ _ _ h,Expr.row_post_off _ _ _ _ _ _ h,
    WireMap.mapCoef_zero]
end Op
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Jet Classical
variable {K:Amb} {ι:Type*}
lemma Copy.inv [Fintype ι] [DecidableEq ι] {M:Matrix ι ι K} {N:Matrix ι ι ℂ}
    (h:Copy M N) (hu:IsUnit M) :
    Copy (Ring.inverse M) (Ring.inverse N):=by
  rw [← h.map_eq]
  change Copy _ (Ring.inverse (K.val.toRingHom.mapMatrix _))
  rw [← map_inverse _ hu]
  intro _ _;rfl
abbrev LeafMat (K:Type*) (d j k:ℕ):=Matrix (Leaf d j k) (Leaf d j k) K
namespace Fixture
variable {E:Geo} {u:Param} [NumberField K] [IsGalois ℚ K] {A:Arena E u K}
    {d j:ℕ} [NeZero d] {P:Pt}
    (F:Fixture A d)
def stem (P:Pt) (j:ℕ):Block d j K :=
  if hj:Dyad j then copy K ((F.packet hj).center P) else 0
def spray (P:Pt) (a:Option (Arc E K)) (hj:Dyad j) (k:ℕ) :
    Block d j (Jet k ℂ) :=
  (F.packet hj).transfer (along P a k)
def forward (P:Pt) (a:Option (Arc E K)) (j k:ℕ):LeafMat K d j k :=
  if hj:Dyad j then copy K (flat (F.spray P a hj k)) else 0
namespace Site
variable {F}
    (hp:F.Site P) (a:Option (Arc E K)) (hj:Dyad j) (k:ℕ)
include hp hj
lemma stem_copy:Copy (F.stem P j) ((F.packet hj).center P):=by
  rw [stem,dite_eq_left hj]
  exact copy_of_mem ((F.based hj).center hp.point)
lemma spray_based (x y):(F.spray P a hj k x y).Based K :=
  (F.based hj).transfer (based_along hp.point a k) x y
lemma forward_copy:Copy (F.forward P a j k) (flat (F.spray P a hj k)):=by
  rw [forward,dite_eq_left hj]
  exact copy_of_mem (flat_mem (hp.spray_based a hj k))
lemma spray_unit:IsUnit (F.spray P a hj k) :=
  (F.packet hj).transfer_unit (hp.safe hj) _
lemma forward_unit:IsUnit (F.forward P a j k) :=
  (hp.forward_copy a hj k).unit ((hp.spray_unit a hj k).map flat)
lemma forward_inv :
    Copy (Ring.inverse (F.forward P a j k)) (flat (Ring.inverse (F.spray P a hj k))):=by
  rw [map_inverse _ (hp.spray_unit a hj k)]
  exact (hp.forward_copy a hj k).inv (hp.forward_unit a hj k)
lemma forward_none (x y):F.forward P none j k x y =
    if x.2=y.2 then F.stem P j x.1 y.1 else 0:=by
  apply Subtype.ext
  rw [hp.forward_copy none hj k x y,flat_apply,spray,along,Packet.transfer_constantAt,
    Matrix.map_apply,algebraMap_eq,toe_con_apply]
  split
  · exact (hp.stem_copy hj _ _).symm
  · rfl
end Site
lemma stem_zero (hj:Dyad j):F.stem 0 j=1:=by
  have h:=F.zero.stem_copy hj
  rw [Packet.center_zero] at h
  exact h.unique Copy.one
end Fixture
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC Classical
variable {E:Geo} {u:Param} {m d j k:ℕ} {ε R τ:ℝ}
def sharp (u:Param) (n:ℝ):=Real.exp (1e21*n*u.L)
def mMax (u:Param):=Real.exp (1e18*u.L)
namespace LocParams
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
lemma numerics (h:LocParams u d j k ε τ R) (hR:R≤1)
    (hd:d≤u.D) (hj:0<j) (hm:(m:ℝ) ≤ mMax u)
    (F:Focus E) (hs:F.s^1000≤u.L) (hb:F.b=buffer ε R) :
    ∃ n:ℕ,
      (n*2*k:ℝ)≤ε*F.r^2/8*(j*(d:ℝ)^2*k) ∧
      F.error m j k n (j*(d:ℝ)^2*k) (sharp u (j+k))≤Real.exp (-τ):=by
  obtain ⟨he,he',ht,hR',mesh⟩:=h
  let n := ⌈1e30*(τ+(j+(k:ℝ))*u.L)⌉₊
  refine ⟨n, ?_, ?_⟩
  · (have hl:=u.L_pos;have h2:=F.two
     have hf:0<F.s:=by linarith only [h2]
     have hj1:(1:ℝ)≤j:=by exact_mod_cast hj
     have e:1≤τ+(j+(k:ℝ))*u.L:=by
       linarith only [ht,one_le_mul_of_one_le_of_one_le (hj1.trans (le_add_of_nonneg_right (Nat.cast_nonneg k))) u.L0]
     have a:(n:ℝ)≤2e30*(τ+(j+(k:ℝ))*u.L):=by
       have t:=Nat.ceil_lt_add_one (show 0≤1e30*(τ+(j+(k:ℝ))*u.L) by positivity)
       unfold n
       linarith only [e,t]
     have b:1e45*F.s^80≤u.L:=by
       have z:1e45≤F.s^920:=(le_trans ((by norm_num:(1e45:ℝ)≤2^160).trans (pow_le_pow_right₀ (by norm_num) (show 160≤920 by decide))) (pow_le_pow_left₀ zero_le_two h2 920))
       refine (mul_le_mul_of_nonneg_right z (pow_pos hf 80).le).trans ?_
       rw [←pow_add]
       exact hs
     have c:=(mul_le_mul_of_nonneg_right b (zero_le_one.trans e)).trans mesh
     have q:=mul_le_mul_of_nonneg_right a (pow_pos hf 80).le
     rw [←mul_assoc _ (_*(d:ℝ)^2) (k:ℝ)]
     apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
     rw [Focus.r,hb,buffer]
     field_simp
     linarith only [c,q,mul_pos (pow_pos hf 80) (zero_lt_one.trans_le e)])
  · rw [Focus.error]
    generalize hN:(j*(d:ℝ)^2*k)=N
    let C:=sharp u (j+k)
    rw [show N*((N*((F.inner^n*F.cost m^j*F.cost m^k)*C)) *
        (F.outer^n*F.cost m^j*1)) =
      N^2*(F.inner*F.outer)^n*(F.cost m)^(j+k+j)*C by ring]
    have hc:0≤F.cost m∧F.cost m≤Real.exp (1e20*u.L):=by (
      have hl:=u.L_pos;have h2:=F.two
      have hf:0<F.s:=by linarith only [h2]
      have hj1:(0:ℝ)<j:=by exact_mod_cast hj
      have e:1≤ε*R*(u.D:ℝ)^2:=by
        have t:(j:ℝ)≤u.L*(τ+(j+(k:ℝ))*u.L):=by
          have a:=le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) j) u.L0
          have b:=le_mul_of_one_le_left (show 0≤τ+(j+(k:ℝ))*u.L by positivity) u.L0
          linarith only [ht,a,b,mul_nonneg (Nat.cast_nonneg k) hl.le]
        have v:ε^3*R^2≤ε*R :=
          mul_le_mul (by simpa only [pow_one] using pow_le_pow_of_le_one he.le he'.le (show 1≤3 by decide)) (by simpa only [pow_one] using pow_le_pow_of_le_one hR'.le hR (show 1≤2 by decide)) (sq_nonneg R) he.le
        have w:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) d) (show (d:ℝ)≤u.D by exact_mod_cast hd) 2
        apply le_of_mul_le_mul_right _ hj1
        linarith only [t.trans mesh,mul_le_mul_of_nonneg_right (mul_le_mul v w (sq_nonneg _) (mul_pos he hR').le) hj1.le]
      have s54:=(pow_le_pow_right₀ (show 1≤F.s by linarith only [h2]) (show 54≤1000 by decide)).trans hs
      have hd1:(0:ℝ)<u.D:=by exact_mod_cast u.D_pos
      have a:F.s^14/F.r≤1e6*u.L*(u.D:ℝ)^2:=by
        rw [Focus.r,hb,buffer]
        field_simp
        linarith only [s54,mul_le_mul_of_nonneg_left e hl.le]
      have l:1e6*u.L≤Real.exp (1e7*u.L):=by linarith only [Real.add_one_le_exp (1e7*u.L),hl]
      have d2:(u.D:ℝ)^2≤Real.exp (4e10*u.L):=by
        rw [← Real.log_le_iff_le_exp (by positivity)]
        have e:Real.log ((u.D:ℝ)^2)=u.g:=by rw [Param.g,Param.card_Γ,Nat.cast_pow]
        rw [e,u.g_real]
        exact mul_le_mul_of_nonneg_left u.hL (by norm_num)
      rw [Focus.cost]
      refine ⟨mul_nonneg (div_nonneg (pow_pos hf _).le F.r_pos.le) (Nat.cast_nonneg _), ?_⟩
      refine (mul_le_mul (a.trans (mul_le_mul l d2 (sq_nonneg _) (Real.exp_pos _).le)) hm (Nat.cast_nonneg _) (by positivity)).trans ?_
      rw [mMax,←Real.exp_add,←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hl]))
    have ho:0≤F.inner*F.outer∧F.inner*F.outer≤Real.exp (-1):=by
      (have hp:=F.pos;have h2:=F.two
       have hf:0<F.s:=by linarith only [h2]
       rw [Focus.inner,Focus.outer]
       refine ⟨by positivity, ?_⟩
       have a:F.b^2/F.s^20*(F.s^10/F.b^2)=1/F.s^10:=by field_simp
       rw [a,Real.exp_neg,←one_div]
       exact one_div_le_one_div_of_le (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans ((by norm_num:(2.7182818286:ℝ)≤2^10).trans (pow_le_pow_left₀ zero_le_two h2 _))))
    generalize F.cost m=c at *
    generalize F.inner*F.outer=i at *
    have hn:N^2≤C:=by
      rw [← hN]
      exact u.jet_degree_bound k hd hj
    have hcp:c^(j+k+j)≤C:=by
      apply (pow_le_pow_left₀ hc.1 hc.2 _).trans
      rw [← Real.exp_nat_mul]
      (unfold C sharp;apply Real.exp_le_exp.mpr;push_cast;linarith only [mul_nonneg (Nat.cast_nonneg j) u.L_pos.le,mul_nonneg (Nat.cast_nonneg k) u.L_pos.le])
    have hi:i^n≤Real.exp (-n):=by simpa [Real.exp_neg] using
      (pow_le_pow_left₀ ho.1 ho.2 n |>.trans_eq (Real.exp_nat_mul _ n).symm)
    have hcp0:=pow_nonneg hc.1 (j+k+j)
    have hi0:=pow_nonneg ho.1 n
    generalize c^(j+k+j)=cp at *
    generalize i^n=ip at *
    (have hl:=u.L_pos;have hC:0<C:=Real.exp_pos _
     refine (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hn hi hi0 hC.le) hcp hcp0 (mul_pos hC (Real.exp_pos _)).le) hC.le).trans ?_
     unfold C sharp
     rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
     apply Real.exp_le_exp.mpr
     have a:1e30*(τ+(j+(k:ℝ))*u.L)≤(n:ℝ):=Nat.le_ceil _
     linarith only [a,ht,mul_nonneg (Nat.cast_nonneg j) hl.le,mul_nonneg (Nat.cast_nonneg k) hl.le])
end LocParams
namespace Packet
lemma clustered [NeZero d] [NeZero m] {H:Packet E d j} {P}
    (h:H.Clear P) (hp:LocParams u d j k ε τ R)
    (hd:d≤u.D) (hm:(m:ℝ) ≤ mMax u)
    (e:AutC) (hs:E.slack (.inf e)^1000≤u.L)
    (hc:∀ i l, ‖e (H.test P m k i l)‖ ≤ sharp u (j+k))
    {src dst:Leaf d j k→Grid u.D}
    (hsrc:∀ l,(src l).val=E.auto e l.1.1.val)
    (hdst:∀ i,(dst i).val=E.auto e (P+i.1.1.val)) :
    Clustered src dst ((H.test P m k).map e) ε R τ:=by
  rcases le_total 1 R with hR|hR
  · exact clustered_large _ _ _ hp.eps_pos.le hR
  let F:Focus E:=⟨e,buffer ε R,by (have:=hp.eps_pos;have:=hp.radius_pos;unfold buffer;positivity),
    by (unfold buffer;rw [div_le_iff₀ (by norm_num)];linarith only [mul_le_mul hp.eps_lt.le hR hp.radius_pos.le zero_le_one])⟩
  obtain ⟨n,hn,herr⟩:=hp.numerics hR hd H.j_pos hm F hs rfl
  have hr:2*F.r≤F.b:=by unfold Focus.r;rw [←mul_div_assoc,div_le_iff₀ (pow_pos (by linarith [F.two]) _),mul_comm];exact mul_le_mul_of_nonneg_left (F.two.trans (le_self_pow₀ ((by norm_num:(1:ℝ)≤2).trans F.two)   (by decide:40≠0))) F.pos.le
  apply clustered_of_local _ _ _ hp.eps_pos hp.eps_lt hp.radius_pos hR F.r_pos hr
  intro Q
  obtain ⟨Q,rfl⟩:=(E.auto e).surjective Q
  obtain ⟨M,hM,hM'⟩:=F.approximate m h Q n hc
  refine ⟨M.map e, ?_, ?_⟩
  · rw [card_leaf,show (M.map e).rank=M.rank from rank_map e.toRingHom M]
    apply (Nat.cast_le.mpr hM).trans
    push_cast
    exact hn
  · intro i l hi hl
    rw [hdst,dist_eq_norm, ← map_sub] at hi
    rw [hsrc,dist_eq_norm, ← map_sub] at hl
    rw [Matrix.map_apply,Matrix.map_apply, ← map_sub]
    apply (hM' i l hi hl).trans
    rw [card_leaf]
    push_cast
    exact herr
lemma localizes [NeZero d] [NeZero m] {H:Packet E d j} {P} {K:Amb}
    (h:H.Clear P) (hp:LocParams u d j k ε τ R)
    (hd:d ∣ u.D) (hP:P∈grid u.D) (hm:(m:ℝ) ≤ mMax u)
    (hs:∀ e,E.slack (.inf e)^1000≤u.L)
    (hc:∀ (e:AutC) i l, ‖e (H.test P m k i l)‖ ≤ sharp u (j+k))
    {ι:Type} [Fintype ι] (a:ι ≃ Leaf d j k) (A:Matrix ι ι K)
    (ha:∀ i l,(A i l:ℂ)=H.test P m k (a i) (a l)) :
    Localizes E u (fun i=>(a i).1.1) P ε τ R A:=by
  intro e
  have he Q (hq:Q∈grid u.D):E.auto e Q∈grid u.D:=by
    rw [mem_grid, ← map_nsmul,mem_grid.mp hq,map_zero]
  let s (t:Grid d):Grid u.D:=⟨_,he _ (grid_mono hd t.property)⟩
  let z (t:Grid d):Grid u.D:=⟨_,he _ (add_mem hP (grid_mono hd t.property))⟩
  obtain ⟨l,hl,F,hF,hF'⟩:=clustered h hp (Nat.le_of_dvd u.D_pos hd) hm e (hs e)
    (hc e) (src:=fun i=>s i.1.1) (dst:=fun i=>z i.1.1)
    (fun _=>rfl) (fun _=>rfl)
  refine ⟨l ∘ s,l ∘ z, ?_,fun t=>hl (s t), ?_,F.submatrix a a, ?_, ?_⟩
  · intro hp0
    have:s=z:=by ext t;simp [s,z,hp0]
    rw [this]
  · intro t
    rw [add_comm]
    exact hl (z t)
  · rwa [Matrix.rank_submatrix,Fintype.card_congr a]
  · intro i j
    rw [ha]
    exact hF' (a i) (a j)
end Packet
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits.EC Real Classical
def allowanceBase (E:Geo) (d:ℕ) (P:Pt) :=
  3*asum (fun w=>log (E.slack w))+2*log d+(d:ℝ)^2*height E P
namespace Fixture.Site
variable {E:Geo} {K:Amb} [NumberField K] [IsGalois ℚ K]
  {u:Param} {A:Arena E u K} {d j:ℕ} [NeZero d] {F:Fixture A d}
  {P:Pt} (hp:F.Site P) (hj:Dyad j)
private lemma priceIneq {S D L A B U V:ℝ}
    (s:1≤S) (d:0<D) (l:1≤L) (dl:D≤L)
    (a:0<A) (b:0<B) (sa:A≤S) (sb:B≤S)
    (u:A≤S*U) (v:B≤S*V) :
    let M:=S^3*L^2/D/A/B
    S≤M∧L≤M∧1≤D*M∧1≤U*M∧1≤V*M:=by
  have sp:=zero_lt_one.trans_le s
  have lp:=zero_lt_one.trans_le l
  have h:=mul_le_mul sa sb b.le sp.le
  have c:D*A*B≤S^2*L:=by
    rw [mul_assoc,mul_comm,sq]
    exact mul_le_mul h dl d.le (mul_nonneg sp.le sp.le)
  have up:=pos_of_mul_pos_right (a.trans_le u) sp.le
  have vp:=pos_of_mul_pos_right (b.trans_le v) sp.le
  have bound (x):x≤S^3*L^2/D/A/B↔x*(D*A*B)≤S^3*L^2:=by
    rw [le_div_iff₀ b,le_div_iff₀ a,le_div_iff₀ d]
    ring_nf
  have mult (x):1≤x*(S^3*L^2/D/A/B)↔D*A*B≤x*(S^3*L^2):=by
    rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,le_div_iff₀ b,le_div_iff₀ a,le_div_iff₀ d]
    ring_nf
  have hl:=le_self_pow₀ l (by decide:2≠0)
  have hs:=pow_le_pow_right₀ s (by decide:2≤3)
  refine ⟨(bound _).mpr ?_,(bound _).mpr ?_,(mult _).mpr ?_,(mult _).mpr ?_,(mult _).mpr ?_⟩
  · apply (mul_le_mul_of_nonneg_left c sp.le).trans
    convert mul_le_mul_of_nonneg_left hl (pow_nonneg sp.le 3) using 1
    ring
  · apply (mul_le_mul_of_nonneg_left c lp.le).trans
    convert mul_le_mul_of_nonneg_right hs (sq_nonneg L) using 1
    ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h.trans (by rw [←sq];exact hs)).trans
      (le_mul_of_one_le_right (pow_nonneg sp.le _) (one_le_pow₀ l))) d.le
  · rw [mul_assoc]
    apply (mul_le_mul (dl.trans hl) (mul_le_mul u sb b.le (a.trans_le u).le) (mul_nonneg a.le b.le)
      (sq_nonneg L)).trans
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sq_nonneg L)) up.le using 1
    ring
  · rw [mul_assoc]
    apply (mul_le_mul (dl.trans hl) (mul_le_mul sa v b.le sp.le) (mul_nonneg a.le b.le)
      (sq_nonneg L)).trans
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (sq_nonneg L)) vp.le using 1
    ring
include hp
lemma fees :
    ∃ f,WFinite f∧asum f=allowanceBase E d P ∧
      ∀ w,(F.packet hj).Budget w P (exp (f w)):=by
  have ha:=(F.packet hj).nonzero
  let α:=(F.packet hj).α
  have ht:IsOfFinAddOrder α:=F.tors.nsmul
  have hz:=Defined.algebraic K hp.point
  have hd:(d:ℂ)∈alg:=natCast_mem _ _
  have hf:=(WFinite.log_slack E).const_mul 3
  have h':=WFinite.log_green (add_mem (Defined.algebraic K F.mem) (nsmul_mem hz d))
  refine ⟨_,((((hf.add ((WFinite.winf (log d)).const_mul 2)).sub
    (WFinite.log_v hd)).sub (WFinite.log_green (algebraic_of_tors E ht))).sub h'), ?_, ?_⟩
  · rw [asum_sub,asum_sub,asum_sub,asum_add,asum_const_mul,asum_const_mul,asum_winf,
      asum_log_v hd,sub_zero,sub_eq_add_neg _ (asum _), ← height,
      sub_eq_add_neg, ← height,height_tors E ht,add_zero,add_comm F.b,
      height_add_tors (nsmul_mem hz d) F.tors,height_nsmul _ hz]
    rfl
  intro w
  have ae:α≠0:=ha
  have pe:=hp.avoids.ne
  have d1:(1:ℝ)≤d:=by exact_mod_cast NeZero.pos d
  have loss:exp (winf (log d) w)=w.loss d:=by
    cases w
    · exact exp_log (by exact zero_lt_one.trans_le d1)
    · exact exp_zero
  have le:w.v d≤w.loss d:=by
    cases w
    · simp [World.inf_nat]
    · exact OAI.NumberTheory.RankCircuits.Mist.Ultra.nat _ _
  rw [exp_sub,exp_sub,exp_sub,exp_add,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,
    show (2:ℝ)=((2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_nat_mul,loss,
    exp_log (by exact zero_lt_one.trans_le (E.one_le_slack _)),exp_log (w.v.pos (NeZero.ne (d:ℂ))),
    green,ite_eq_right ae,exp_log (E.delta_pos w ae),
    green,ite_eq_right pe,exp_log (E.delta_pos w pe)]
  constructor
  case' site=>change 1≤E.rho w (F.b+d•P)*_
  all_goals
    have l:1≤w.loss d:=by cases w <;> simp [d1]
    obtain ⟨x,y,z,a,b⟩:=priceIneq (E.one_le_slack w) (w.v.pos (NeZero.ne (d:ℂ))) l le
      (E.delta_pos w ae) (E.delta_pos w pe) (E.delta_le ..) (E.delta_le ..)
      (E.delta_compare w α).1 (E.delta_compare w (F.b+d•P)).1
    first | exact x | exact y | exact z | exact a | exact b
include hj in
lemma stem_tag :
    Tag (F.stem P j) (j*(650*allowanceBase E d P)):=by
  obtain ⟨f,hf,eq,h⟩:=hp.fees hj
  refine ⟨_,(hf.const_mul 650).const_mul j,
    fun w=>mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (one_le_exp_iff.mp (h w).one)),by rw [asum_const_mul,asum_const_mul,eq], ?_⟩
  intro w x y
  simpa [hp.stem_copy hj x y, ← exp_nat_mul] using (h w).bound x y
lemma forward_tag (a:Option (Arc E K)) :
    ∃ c:ℝ, ∀ {j},Dyad j → ∀ k,
      Tag (F.forward P a j k) (((j+k:ℕ):ℝ)*c):=by
  obtain ⟨g,hg,hg0,r⟩:=Postage.extract (Postage.funded a)
  refine ⟨650*(allowanceBase E d P+asum g), ?_⟩
  intro j hj k
  obtain ⟨f,hf,eq,h⟩:=hp.fees hj
  have f0 w:=one_le_exp_iff.mp (h w).one
  have g0 w:=one_le_exp_iff.mp ((E.one_le_slack w).trans (hg0 w))
  refine ⟨_,((hf.add hg).const_mul 650).const_mul ((j+k:ℕ):ℝ),fun w =>
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (f0 w) (g0 w))),
    by rw [asum_const_mul,asum_const_mul,asum_add,eq], ?_⟩
  intro w i i'
  rw [hp.forward_copy a hj k i i',Jet.flat_coeff]
  split
  · have b:=(h w).mono (exp_le_exp.mpr (le_add_of_nonneg_right (g0 w)))
    let x:Stamp E:=⟨w,_,b.slack⟩
    have rx:x.Funded a:=r x (exp_le_exp.mpr (le_add_of_nonneg_left (f0 w)))
    have hf':=b.function i.1 i'.1
    rw [← pow_mul] at hf'
    rw [spray,Packet.transfer_eq _ b.clear,show (650:ℝ)=((650:ℕ):ℝ) by norm_num,
      exp_nat_mul,exp_nat_mul, ← pow_mul]
    exact (rx hf' _).inc (by omega)
  · rw [map_zero];exact exp_nonneg _
end Fixture.Site
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Classical
variable {E:Geo} {p:Nat.Primes} {d j k:ℕ} [NeZero d]
  {K:Amb} [NumberField K] [IsGalois ℚ K]
  {u:Param} {A:Arena E u K}
  {e:ℂ ≃+* Cp p} {P:Pt}
lemma packet_budget (need:A.Need p) (e:ℂ ≃+* Cp p) {H:Packet E d j}
    (hd:Dyad d) (hj:Dyad j) (hb:A.Avoid H.b) (hs:A.Avoid (H.b+d•P)) :
    H.Budget (.fin e) P 1 :=
  ⟨(E.slack_good e need.good).le,by simp,
    by rw [hd.unit need.good e,one_mul],
    by rw [Packet.α,(hb.dyad (hj.mul hd)).rho need e,one_mul],
    by rw [hs.rho need e,one_mul]⟩
lemma det_bound {H:Packet E d j} (h:H.Budget (.fin e) P 1) :
    (World.fin e).v (H.center P).det≤1:=by
  let M:Block d j (ball e):=Matrix.of fun x y=>⟨H.center P x y,show (World.fin e).v _≤1 by
    simpa using h.bound x y⟩
  have eq:(ball e).subtype M.det=(H.center P).det:=(ball e).subtype.map_det M
  rw [← eq]
  exact M.det.property
namespace Fixture.Site
variable {F:Fixture A d} (need:A.Need p)
include need
lemma budget (hp:F.Site P) (e:ℂ ≃+* Cp p) (hj:Dyad j) :
    (F.packet hj).Budget (.fin e) P 1 :=
  packet_budget need e F.dyad hj F.avoid hp.avoids
lemma det_eq (hp:F.Site P) (e:ℂ ≃+* Cp p) (hj:Dyad j) :
    (World.fin e).v ((F.packet hj).center P).det=1:=by
  have h:=det_bound (hp.budget need e hj)
  have back:((F.packet hj).slide (hp.safe hj)).Budget (.fin e) (-P) 1:=by
    apply packet_budget need e F.dyad hj hp.avoids
    simpa [packet] using F.avoid
  have eq:=congrArg Matrix.det ((F.packet hj).slide_back (hp.safe hj))
  rw [Matrix.det_mul,Matrix.det_one] at eq
  have t:=congrArg (World.fin e).v eq
  rw [map_mul,map_one] at t
  have u:=det_bound back
  refine le_antisymm h ?_
  rw [← t]
  first | exact mul_le_of_le_one_left ((World.fin e).v.nonneg _) u
        | exact mul_le_of_le_one_right ((World.fin e).v.nonneg _) u
variable {L:Dial E K e} (hc:F.Site L.center) (hj:Dyad j)
include hc hj
lemma clean (x y):L.disk.Clean K ((F.packet hj).function x y):=by
  refine ⟨(F.based hj).function x y, ?_⟩
  apply (((hc.budget need e hj).function x y).mono (by simp)).restrict
  intro Q h
  simpa [Disk.mem_iff] using L.near h
def reservoir:Block d j (L.disk.algebra K) :=
  Matrix.of fun x y=>⟨_,hc.clean need hj x y⟩
lemma specialize (hm:P∈L.disk) {R:Type*} [CommRing R] [Algebra ℂ R] (a:Read E P R) :
    (Disk.read hm a).mapMatrix (hc.reservoir need hj)=(F.packet hj).transfer a:=by
  have b:=(hc.budget need e hj).near (Q:=P) (by simpa using L.near hm)
  ext x y
  rw [(F.packet hj).transfer_eq b.clear]
  rfl
lemma unimodular:IsUnit (hc.reservoir need hj):=by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply L.unit
  change (World.fin e).v (Disk.read L.mem (Read.here E L.center) _)=1
  rw [RingHom.map_det,hc.specialize]
  exact hc.det_eq need e hj
variable {I:Type*} [Finite I] {z:I→Pt} {Y:I→Polynomial ℂ}
    {a:I→Option (Arc E K)} (t:L.Track z Y a)
include t
lemma record (k:ℕ) (x y) :
    Record K e Y (fun i=>F.spray (z i) (a i) hj k x y):=by
  simp only [spray, ← fun i=>hc.specialize need hj (t.mem i) (along (z i) (a i) k)]
  exact t.record (hc.clean need hj x y) k
lemma record_inv (k:ℕ) (x y) :
    Record K e Y (fun i=>Ring.inverse (F.spray (z i) (a i) hj k) x y):=by
  simp only [spray, ← fun i=>hc.specialize need hj (t.mem i) (along (z i) (a i) k),
    ← map_inverse _ (hc.unimodular need hj)]
  exact t.record ((Ring.inverse (hc.reservoir need hj) x y).property) k
end Fixture.Site
section
variable {B:Type*} [Field B] {ι:Type*}
def LocalMat (v:FinEmb B p) (M:Matrix ι ι B):Prop:=∀ x y, ‖v (M x y)‖ ≤ 1
def LocalBoth [Fintype ι] [DecidableEq ι] (v:FinEmb B p) (M:Matrix ι ι B):Prop :=
  LocalMat v M∧LocalMat v (Ring.inverse M)
end
def SameBall (e:ℂ ≃+* Cp p) (v:FinEmb K p):Prop :=
  ∀ x:K,(x:ℂ)∈slice K e → ‖v x‖ ≤ 1
variable {v:FinEmb K p}
omit [NumberField K] [IsGalois ℚ K] in
lemma sameBall_of_ext (h:∀ x:K,e x=v x):SameBall e v :=
  fun _ hx=>by rw [← h];exact hx.2
omit [NumberField K] [IsGalois ℚ K] in
lemma Copy.lokal {ι:Type*} {M:Matrix ι ι K} {B:Matrix ι ι ℂ}
    (h:Copy M B) (hv:SameBall e v) (hb:∀ x y,B x y∈slice K e) :
    LocalMat v M:=fun x y=>hv _ (by rw [h x y];exact hb x y)
namespace Fixture
def LocalPath (F:Fixture A d) (v:FinEmb K p) (P:Pt) (a:Option (Arc E K)):Prop :=
  ∀ j,Dyad j → ∀ k,LocalBoth v (F.forward P a j k)
namespace Site
variable {F:Fixture A d} (need:A.Need p)
include need
lemma localPath {L:Dial E K e} (hc:F.Site L.center)
    {I:Type*} [Finite I] {z:I→Pt} {Y:I→Polynomial ℂ}
    {a:I→Option (Arc E K)} (t:L.Track z Y a)
    (hv:SameBall e v) (i:I) (hi:F.Site (z i)) :
    F.LocalPath v (z i) (a i):=by
  intro j hj k
  exact ⟨(hi.forward_copy _ hj k).lokal hv
      (flat_mem (fun x y=>(hc.record need hj t k x y).eval (t.node i))),
    (hi.forward_inv _ hj k).lokal hv
      (flat_mem (fun x y=>(hc.record_inv need hj t k x y).eval (t.node i)))⟩
lemma local_none (hp:F.Site P) (v:FinEmb K p):F.LocalPath v P none:=by
  obtain ⟨e,he⟩:=extendFinite v
  let L:=dial A e need hp.point
  exact localPath need hp (L.still (z:=fun _:Unit=>P) (Y:=fun _=>0)
      (fun _=>rfl) L.mem hp.point (fun _=>zero_mem _)) (sameBall_of_ext he) () hp
end Site
end Fixture
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
variable {G:Scale} {κ:Sig G} {C:HX G κ}
private lemma array [C.FullStock] (X:C.Obj) (u:ℕ→X.Sub) :
    ∃ b:HFin horizonN→X.Sub,Legal b ∧ ∀ n, ∃ i,b i=u n:=by
  have point (n:ℕ):∃ i:HFin horizonN,hval i=std n:=by
    have h:=horizonN_gt n
    (revert h;refine (ask (ad start horizonN) _).use ?_;rintro ⟨_,cap0⟩ h)
    exact ⟨⟨_,h⟩,rfl⟩
  obtain ⟨i,_⟩:=point 0
  obtain ⟨r⟩:=stocked_sub (fun _:HFin horizonN=>X) (legal_fun fun J _ _=>legal_auto X J)
  choose a ha using fun n=>r.surj i (u n)
  obtain ⟨g,hg⟩:=extend_seq a
  have hl:=r.legal_get
  refine ⟨fun j=>r.get i (g (hval j)),by exact fun I=>plot_fun fun J r_1 x a=>Plot.app (Plot.app (hl J) (legal_auto i J)) (Plot.app (legal_ieval_const g J) (Transfer.Prog.plot_read ((ρ:(_:PUnit.{1})×ℕ)×Fin ρ.2) (fun ρ=>ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×ℕ) (fun ρ=>Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ=>ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J) ‹Plot x›))),fun n => ?_⟩
  obtain ⟨j,h⟩:=point n
  exact ⟨j,by dsimp only;rw [h,hg,ha]⟩
private lemma signs (x:(fixed ℝ)):(AlmostLE 2 x 0) ↔
    ∀ n:ℕ,2^n*max x 0<1:=by
  simp [AlmostLE,Much,Grow,abs_of_nonneg (le_max_right x 0)]
lemma diagonal [C.FullStock] (X:C.Obj) (f:ℕ→X.Sub→G.R)
    (hf:∀ n,Legal (f n))
    (h:∀ n, ∃ U, ∀ i≤n,(AlmostLE 2 (f i U) 0)) :
    ∃ U, ∀ i,(AlmostLE 2 (f i U) 0):=by
  choose u hu using h
  obtain ⟨b,hb,beta⟩:=array X u
  choose g hg using fun i =>
    (show Legal (fun j=>f i (b j)) by exact fun I=>plot_fun fun J r x a=>Plot.app (hf i J) (Plot.app (hb J) ‹Plot x›)).approxRes
  have comp i j:(AlmostLE 2 (f i (b j)) 0)↔(AlmostLE 2 (g i j) 0):=by
    exact Scale.collapse_order (hg i j)
  obtain ⟨j,hj⟩:=saturation (fun n j =>
      2^n.unpair.2*max (g n.unpair.1 j) 0<1)
    (fun n=>legal_fun fun J _ a =>
      legal_truth.map (Lift.plot_map₂ (fun u v:ℝ=>u<v)
        (Lift.plot_map₂ (fun u v:ℝ=>u*v)
          (legal_auto ((2:Hy ℝ)^n.unpair.2) J)
          (Lift.plot_map₂ (fun u v:ℝ=>max u v)
            ((legal_ieval_const (g n.unpair.1)).map a) (legal_auto (0:Hy ℝ) J)))
        (legal_auto (1:Hy ℝ) J)))
    (fun n=>by
      obtain ⟨j,hj⟩:=beta n
      exact ⟨j,fun k hkn=>(signs _).mp ((comp _ _).mp
        (by rw [hj];exact hu n _ ((Nat.unpair_left_le k).trans hkn))) _⟩)
  exact ⟨b j,fun i=>(comp _ _).mpr ((signs _).mpr (fun n=>by
    simpa using hj (i.pair n)))⟩
end OAI.NumberTheory.RFS.RC
end
noncomputable section
namespace OAI.NumberTheory.RFS.Jets
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter Jet Classical
structure Caliber (E:Geo) (u:Param) where
  a:ℕ
  a_pos:0<a
  fin (p:Nat.Primes) (e:ℂ ≃+* Cp p):(World.fin e).v a*E.slack (.fin e)≤1
  slack (e:AutC):E.slack (.inf e)^1000≤u.L
  m:ℕ
  m_def:m=(a*u.D)^650
  m_bound:(m:ℝ) ≤ mMax u
namespace Caliber
lemma available (E:Geo):∀ᶠ u in large,Nonempty (Caliber E u):=by
  obtain ⟨a,ha,hf⟩:=clear_slack E
  filter_upwards [Param.tendsto_L.eventually
    (eventually_ge_atTop (max 2 (E.Cgeo:ℝ)^1000)),
    Param.tendsto_L.eventually (eventually_ge_atTop (a:ℝ))] with u hu hu'
  exact ⟨a,ha,hf,fun e=>by simpa using hu,_,rfl,by (have hd1:(0:ℝ)<u.D:=(by exact_mod_cast u.D_pos);have d1:u.L≤u.D:=u.LX.trans (by rw [u.D_real];simpa only [pow_one] using pow_le_pow_right₀ u.X0 (show 1≤100*Param.B by norm_num [Param.B]));have hd2:Real.log (u.D:ℝ)≤4e10*u.L:=(by rw [u.D_real,Real.log_pow,show (↑(100*Param.B:ℕ):ℝ)=2e10 by norm_num [Param.B]];change 2e10*u.h≤_;linarith only [u.hL,u.h_pos]);have ha:(0:ℝ)<a:=(by exact_mod_cast ha);push_cast;rw [mMax,←Real.log_le_iff_le_exp (by positivity),Real.log_pow,Real.log_mul ha.ne' hd1.ne'];push_cast;linarith only [hd2,Real.log_le_log ha (hu'.trans d1),u.L_pos])⟩
variable {E:Geo} {u:Param} (c:Caliber E u)
lemma m_pos:0<c.m:=by
  have h (k m:ℕ) (hm:m=(c.a*u.D)^k):0 < m :=
    hm.symm ▸ pow_pos (mul_pos c.a_pos u.D_pos) k
  exact h 650 c.m c.m_def
instance:NeZero c.m:=⟨c.m_pos.ne'⟩
variable {K:Amb} [NumberField K] [IsGalois ℚ K]
  (A:Arena E u K) {d j k:ℕ} {P:Pt}
private lemma arch15 (e:AutC) (hp:addOrderOf (u.D•P)=15) :
    1≤15*u.D*E.rho (.inf e) P:=by
  have hg:P∈grid (15*u.D):=by
    rw [mem_grid,mul_smul, ← hp,addOrderOf_nsmul_eq_zero]
  have ne:P≠0:=by rintro rfl;simp at hp
  simpa using E.rho_grid (.inf e) (Nat.mul_pos (by decide) u.D_pos) hg ne
private lemma fin15 {p:Nat.Primes} (e:ℂ ≃+* Cp p) (hp:addOrderOf (u.D•P)=15) :
    E.rho (.fin e) P=1:=by
  exact le_antisymm (E.rho_le_one ..) ((rho_fifteen E e hp).symm.le.trans (E.rho_nsmul_le ..))
variable [NeZero d]
private lemma alpha15 (hd:d ∣ u.D) (hj:Dyad j) :
    addOrderOf (u.D•((reference A hd).packet hj).α)=15 :=
  (Dyad.D u).fifteen ((hj.mul ((Dyad.D u).of_dvd hd)).fifteen A.b15_order)
private lemma site15 (hd:d ∣ u.D) (hj:Dyad j) (hp:P∈grid u.D) :
    addOrderOf (u.D•(((reference A hd).packet hj).b+d•P))=15:=by
  rw [smul_add,smul_comm u.D d,mem_grid.mp hp,smul_zero,add_zero]
  exact (Dyad.D u).fifteen A.b15_order
include c in
lemma arch_budget (hd:d ∣ u.D) (hj:Dyad j) (hp:P∈grid u.D) (e:AutC) :
    ((reference A hd).packet hj).Budget (.inf e) P (15*u.D):=by
  have h1:(1:ℝ)≤d:=by exact_mod_cast NeZero.pos d
  refine ⟨by (have hd1:(0:ℝ)<u.D:=(by exact_mod_cast u.D_pos);have d1:u.L≤u.D:=u.LX.trans (by rw [u.D_real];simpa only [pow_one] using pow_le_pow_right₀ u.X0 (show 1≤100*Param.B by norm_num [Param.B]));have hd2:Real.log (u.D:ℝ)≤4e10*u.L:=(by rw [u.D_real,Real.log_pow,show (↑(100*Param.B:ℕ):ℝ)=2e10 by norm_num [Param.B]];change 2e10*u.h≤_;linarith only [u.hL,u.h_pos]);have h2:=c.slack e;have a:E.slack (.inf e)≤u.L:=(by by_cases hv:E.slack (.inf e)≤1;exact hv.trans u.L0;refine le_trans ?_ h2;simpa only [pow_one] using pow_le_pow_right₀ (not_le.mp hv).le (show 1≤1000 by decide));linarith only [a,d1,hd1]), ?_, ?_, ?_, ?_⟩
  · rw [World.loss_inf]
    (have a:(d:ℝ)≤u.D:=(by exact_mod_cast Nat.le_of_dvd u.D_pos hd);linarith only [a,Nat.cast_nonneg (α:=ℝ) d])
  · rw [World.inf_nat]
    (have h2:(1:ℝ)≤u.D:=(by exact_mod_cast u.D_pos);exact one_le_mul_of_one_le_of_one_le h1 (by linarith only [h2]))
  · rw [mul_comm];exact arch15 e (alpha15 A hd hj)
  · rw [mul_comm];exact arch15 e (site15 A hd hj hp)
lemma finite_budget (hd:d ∣ u.D) (hj:Dyad j) (hp:P∈grid u.D)
    {p:Nat.Primes} (e:ℂ ≃+* Cp p) :
    ∃ M,((reference A hd).packet hj).Budget (.fin e) P M ∧
      M^650*(World.fin e).v c.m≤1:=by
  let w:=World.fin e
  have ha:=w.v_nat_both c.a c.a_pos.ne'
  have hD:=w.v_nat_both u.D u.D_pos.ne'
  have hs:E.slack (.fin e)≤((World.fin e).v c.a*(World.fin e).v u.D)⁻¹:=by
    have x:=(World.fin e).v.pos (show (c.a:ℂ)≠0 by exact_mod_cast c.a_pos.ne')
    have y:=(World.fin e).v.pos (show (u.D:ℂ)≠0 by exact_mod_cast u.D_pos.ne')
    rw [←one_div,le_div_iff₀ (mul_pos x y),mul_comm,mul_right_comm]
    exact (mul_le_of_le_one_right (mul_nonneg x.le (zero_le_one.trans (E.one_le_slack _))) (Mist.Ultra.nat _ _)).trans (c.fin p e)
  refine ⟨_,⟨hs,by rw [World.loss_fin];exact (E.one_le_slack _).trans hs, ?_, ?_, ?_⟩, ?_⟩
  · have hx:(World.fin e).v u.D≤(World.fin e).v d:=by
      obtain ⟨x,hx⟩:=hd
      rw [hx];push_cast
      rw [map_mul];exact mul_le_of_le_one_right ((World.fin e).v.nonneg _) (Mist.Ultra.nat _ _)
    have hpos:=mul_pos ((World.fin e).v.pos (show (c.a:ℂ)≠0 by exact_mod_cast c.a_pos.ne'))
      ((World.fin e).v.pos (show (u.D:ℂ)≠0 by exact_mod_cast u.D_pos.ne'))
    rw [←div_eq_mul_inv,one_le_div hpos]
    exact (mul_le_of_le_one_left ((World.fin e).v.nonneg _) (Mist.Ultra.nat _ _)).trans hx
  · rw [fin15 e (alpha15 A hd hj)]
    rw [one_mul];exact (E.one_le_slack _).trans hs
  · rw [fin15 e (site15 A hd hj hp)]
    rw [one_mul];exact (E.one_le_slack _).trans hs
  · rw [c.m_def,Nat.cast_pow,Nat.cast_mul,map_pow,map_mul, ← mul_pow]
    exact pow_le_one₀ (by exact mul_nonneg (inv_nonneg.mpr (mul_nonneg ((World.fin e).v.nonneg _) ((World.fin e).v.nonneg _))) (mul_nonneg ((World.fin e).v.nonneg _) ((World.fin e).v.nonneg _))) (by exact inv_mul_le_one)
end Caliber
variable {E:Geo} {u:Param} {d j k:ℕ} [NeZero d] {P:Pt}
namespace Packet
lemma test_entry {H:Packet E d j} {w:World} {M:ℝ} (h:H.Budget w P M)
    (m:ℕ) [NeZero m] (x y:Leaf d j k) :
    w.v (H.test P m k x y) ≤
      (M^650*w.v m)^(j+(y.2.val - x.2.val)):=by
  rw [test,Matrix.smul_apply,flat_coeff,smul_eq_mul,map_mul,map_pow]
  have m0:=one_pos.trans_le h.one
  have hn:0≤M^650*w.v m:=mul_nonneg (by positivity) (w.v.nonneg _)
  split
  · apply (mul_le_mul_of_nonneg_left (h.scaled m _ _ _) (pow_nonneg (w.v.nonneg _) _)).trans
    rw [← mul_assoc, ← mul_pow,pow_add,Jet.diff_val,mul_comm (w.v m)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (w.v.nonneg _)) (by exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by decide:46≤650)) (w.v.nonneg _)) _)
      (pow_nonneg hn _)
  · rw [map_zero,mul_zero]
    exact pow_nonneg hn _
lemma test_tri (H:Packet E d j) (P) (m:ℕ) [NeZero m] (x y:Leaf d j k)
    (hne:y.2<x.2):H.test P m k x y=0:=by
  rw [test,Matrix.smul_apply,flat_coeff,ite_eq_right (not_le_of_gt hne),smul_zero]
end Packet
namespace Caliber
variable (c:Caliber E u) {K:Amb} [NumberField K] [IsGalois ℚ K]
  (A:Arena E u K)
lemma arch_bound (hd:d ∣ u.D) (hj:Dyad j) (hp:P∈grid u.D)
    (e:AutC) (x y:Leaf d j k) :
    ‖e (((reference A hd).packet hj).test P c.m k x y)‖ ≤
      sharp u (j+(y.2.val:ℝ) - x.2.val):=by
  rcases lt_or_ge y.2 x.2 with h|h
  · rw [Packet.test_tri _ _ _ _ _ h,map_zero,norm_zero]
    exact (Real.exp_pos _).le
  apply (Packet.test_entry (c.arch_budget A hd hj hp e) c.m x y).trans
  rw [World.inf_nat]
  have hb:(15*(u.D:ℝ))^650*(c.m:ℝ) ≤ sharp u 1:=by (have hd1:(0:ℝ)<u.D:=(by exact_mod_cast u.D_pos);have d1:u.L≤u.D:=u.LX.trans (by rw [u.D_real];simpa only [pow_one] using pow_le_pow_right₀ u.X0 (show 1≤100*Param.B by norm_num [Param.B]));have hd2:Real.log (u.D:ℝ)≤4e10*u.L:=(by rw [u.D_real,Real.log_pow,show (↑(100*Param.B:ℕ):ℝ)=2e10 by norm_num [Param.B]];change 2e10*u.h≤_;linarith only [u.hL,u.h_pos]);have a:(15*(u.D:ℝ))^650≤Real.exp (1e18*u.L):=(by rw [←Real.log_le_iff_le_exp (by positivity),Real.log_pow,Real.log_mul (by norm_num) hd1.ne'];push_cast;linarith only [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<15),hd2,u.L0]);refine (mul_le_mul a c.m_bound (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_;rw [mMax,sharp,←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith only [u.L_pos]))
  apply (pow_le_pow_left₀ (by positivity) hb _).trans
  rw [sharp,sharp, ← Real.exp_nat_mul,Nat.cast_add,Nat.cast_sub (Fin.le_def.mp h)]
  exact le_of_eq (by congr 1;ring)
lemma arch_coarse (hd:d ∣ u.D) (hj:Dyad j) (hp:P∈grid u.D)
    (e:AutC) (x y:Leaf d j k) :
    ‖e (((reference A hd).packet hj).test P c.m k x y)‖ ≤ sharp u (j+k) :=
  (c.arch_bound A hd hj hp e x y).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by (have h:(y.2.val:ℝ)≤k:=(by exact_mod_cast y.2.isLt.le);linarith only [h,Nat.cast_nonneg (α:=ℝ) x.2.val])) u.L_pos.le))
lemma fin_bound (hd:d ∣ u.D) (hj:Dyad j) (hp:P∈grid u.D)
    {p:Nat.Primes} (e:ℂ ≃+* Cp p) (x y:Leaf d j k) :
    ‖e (((reference A hd).packet hj).test P c.m k x y)‖ ≤ 1:=by
  obtain ⟨M,h,hM⟩:=c.finite_budget A hd hj hp e
  exact (Packet.test_entry h c.m x y).trans (pow_le_one₀ (by exact mul_nonneg (pow_nonneg (zero_le_one.trans h.one) _) ((World.fin e).v.nonneg _)) hM)
end Caliber
end OAI.NumberTheory.RFS.Jets
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
variable {t:Tilt G}
abbrev Coin:=fixed Bool
namespace Tilt
variable (t:Tilt G)
abbrev Mat:=(Arr t.Col ((Arr t.Row Coin)))
instance:Nonempty t.Mat:=by (refine (ask (ad start (m t)) _).use ?_;rintro ⟨_,cap0⟩);infer_instance
abbrev Goal (V:C.Obj):=(HX.Obj.pi (fun _:t.Row=>V))
abbrev Deck (V:C.Obj):=(HX.Obj.pi (fun _:t.Col=>V))
def tail (V:C.Obj) (i:(fixed ℕ)):(t.Goal V).Sub :=
  Sub.pi (fun k=>if hval k < i then ⊥ else ⊤)
lemma ltPlot {P:Probe} {x y:P→fixed ℕ} (u:Plot x) (v:Plot y) :
    Plot (fun i=>x i<y i):=by
  have e:(fun i=>x i<y i)=(fun i=>¬ min (y i) (x i)=y i):=by
    funext i;simp [min_eq_left_iff]
  rw [e]
  exact legal_not.map (((legal_internal_eq.map (legal_auto (fixed ℕ) P)).app (Lift.plot_map₂ min v u)).app v)
lemma legal_tail:Legal (t.tail (C:=C)):=by
  refine legal_fun fun _ _ v=>plot_fun fun P r _ i => ?_
  refine ((((Sub.legal_pi P).app (legal_auto t.Row P)).app (plot_proof _)).app
    (plot_fun fun _ q _ _=>(v.reindex r).reindex q)).app ?_
  refine plot_fun fun W f _ z => ?_
  have u:=(v.reindex r).reindex f
  exact plot_ite
    (ltPlot (hvalMap.map z) (i.reindex f))
    (Sub.legal_bot.map u) (Sub.legal_top.map u)
lemma legalTailField (V:C.Obj) (i:fixed ℕ) :
    Legal (fun k:t.Row=>if hval k < i then (⊥ : V.Sub) else ⊤):=by
  refine legal_fun fun P _ h => ?_
  exact plot_ite
    (ltPlot (hvalMap.map h) (legal_auto i P))
    (legal_auto _ P) (legal_auto _ P)
end Tilt
def inj (V:C.Obj) (i:t.Row):(HX.Hom V (t.Goal V)):=Hom.single (fun _=>V) i
lemma legal_inj:Legal (inj (t:=t) (C:=C)):=by unfold inj;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J_1) (legal_auto (Tilt.Row t) J_1)) (plot_proof fun i=>Tilt.instSmallRow t)) (plot_fun fun J_2 r_1 x_2 a=>Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_1›
lemma tail_disjoint (i:t.Row) :
    (inj V i).preimage (t.tail V (hval i+1)) = ⊥ := by
  unfold inj Tilt.tail
  rw [Hom.preimage_single_pi (legalK V) (t.legalTailField V _),ite_eq_left (by (refine (ask (ad (ad start (Tilt.m t)) i) _).use ?_;rintro ⟨⟨_,cap0⟩,i⟩);exact Nat.lt_succ_self _)]
lemma tail_step (i:t.Row) :
    t.tail V (hval i)=(inj V i).image ⊤ ⊔ t.tail V (hval i+1):=by
  unfold inj Tilt.tail
  apply le_antisymm
  · rw [Sub.le_iff]
    intro x hx
    rw [Sub.mem_pi (legalK V) (t.legalTailField V _)] at hx
    refine Sub.mem_sup.mpr ⟨_,(Hom.single (fun _=>V) i).mem_image_of_mem (Sub.mem_top (x:=x.eval i)),
      _, ?_,add_sub_cancel ..⟩
    rw [Sub.mem_pi (legalK V) (t.legalTailField V _)]
    intro k
    split_ifs with h
    · rw [El.eval_sub,Hom.eval_single]
      split_ifs with e
      · subst k;simp
      · rw [sub_zero]
        have lt:hval k<hval i:=by
          (revert h e;refine (ask (ad (ad (ad start (Tilt.m t)) k) i) _).use ?_;rintro ⟨⟨⟨_,N⟩,k⟩,i⟩ h e)
          exact (show ∀ (x y:Fin N),x.val<y.val+1→x≠y→x.val<y.val from by
            intro x y h d;exact lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun g=>d (Fin.ext g)))
            k i (by assumption) (by assumption)
        have y:=hx k;rw [ite_eq_left lt] at y;exact y
    · exact Sub.mem_top
  · refine sup_le ?_ (Sub.pi_mono ?_ (legalK V) (t.legalTailField V _))
    · rw [Hom.image_le,Hom.preimage_single_pi (legalK V) (t.legalTailField V _),ite_eq_right (lt_irrefl _)]
    · intro k
      split_ifs with a b b
      · exact le_refl _
      · exact bot_le
      · exact (a (b.trans (by (refine (ask (ad (ad start (Tilt.m t)) i) _).use ?_;rintro ⟨⟨_,n⟩,i⟩);exact Nat.lt_succ_self _))).elim
      · exact le_refl _
def through (X:(t.Goal V).Sub) (i:(fixed ℕ)):=X.leak (t.tail V i)
def line (X:(t.Goal V).Sub) (i:t.Row) :=
  (inj V i).preimage (X⊔t.tail V (hval i+1))
lemma legal_through:Legal (through (t:=t) (V:=V)):=by unfold through;exact fun I=>plot_fun fun J r x a=>plot_fun fun J_1 r x_1 a=>Plot.app (Plot.app (Plot.app (Sub.legal_leak J_1) (legal_auto (Tilt.Goal t V) J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Tilt.legal_tail t J_1) (legal_auto V J_1)) ‹Plot x_1›)
lemma legal_line:Legal (line (t:=t) (V:=V)):=by
  refine legal_fun fun _ _ x=>plot_fun fun P r _ i => ?_
  have h:=(t.legal_tail.map (legal_auto V P)).app (Lift.plot_map₂ (· + ·)
    (hvalMap.map i) (legal_auto (1:fixed ℕ) P))
  exact ((((Hom.legal_preimage P).app (legal_auto V P)).app (legal_auto (t.Goal V) P)).app
    ((legal_inj.map (legal_auto V P)).app i)).app
    (((Sub.legal_sup.map (legal_auto (t.Goal V) P)).app (x.reindex r)).app h)
lemma jump (X:(t.Goal V).Sub) (i:t.Row) :
    through X (hval i+1) - through X (hval i)=(line X i).dim:=by
  have h:=(inj V i).leak_image ⊤ (t.tail V (hval i+1))
  have e:=(inj V i).leak_image ⊤ (X⊔t.tail V (hval i+1))
  rw [tail_disjoint,Sub.leak_bot,Sub.dim_top,Sub.leak_eq,← tail_step] at h
  rw [Sub.top_leak,Sub.leak_eq,sup_left_comm,← tail_step] at e
  unfold through line
  rw [Sub.leak_eq,Sub.leak_eq]
  (linarith only [h,e])
lemma final_rank (X:(t.Goal V).Sub):through X t.m=X.dim:=by
  have h:t.tail V t.m = ⊥ := by
    unfold Tilt.tail
    have u:(fun i:t.Row=>if hval i<t.m then (⊥ : V.Sub) else ⊤)=fun _=>⊥ := by
      funext i
      apply ite_eq_left
      refine (ask (ad (ad start t.m) i) _).use ?_
      rintro ⟨⟨_,m⟩,i⟩;exact i.isLt
    rw [u]
    exact Sub.pi_bot (A:=fun (_:t.Row)=>V)
  rw [through,h,Sub.leak_bot]
lemma cross (X Y Z:(t.Goal V).Sub) (i:t.Row) (U:V.Sub)
    (common:Z≤X⊓Y) (add:(inj V i).image U≤X⊔Y) :
    (U⊔line Z i).dim ≤
      (through X (hval i+1) - through X (hval i)) +
      (through Y (hval i+1) - through Z (hval i+1)):=by
  have zx:Z≤X:=common.trans inf_le_left
  have zy:Z≤Y:=common.trans inf_le_right
  have a:U⊔line Z i≤line (X⊔Y) i :=
    sup_le (Hom.image_le.mp (add.trans le_sup_left))
      (Hom.preimage_mono _ (sup_le_sup_right (zx.trans le_sup_left) _))
  apply (Sub.dim_mono a).trans
  rw [← jump]
  have b:through X (hval i)≤through (X⊔Y) (hval i):=Sub.leak_mono_left le_sup_left _
  let T:=t.tail V (hval i+1)
  have s:=(X⊔T).dim_inf_add_sup (Y⊔T)
  have q:=Sub.dim_mono (le_inf (sup_le_sup_right zx T) (sup_le_sup_right zy T))
  rw [sup_sup_sup_comm,sup_idem] at s
  unfold through at b ⊢
  simp only [Sub.leak_eq] at b ⊢
  unfold T at s q
  linarith only [s,q,b]
def col (V:C.Obj) (A:t.Mat) (j:t.Col):(HX.Hom V (t.Goal V)) :=
  Hom.pi (fun i=>if A j i=std true then Hom.id V else 0)
lemma legal_col:Legal (col (C:=C) (t:=t)):=by
  refine legal_fun fun _ _ v=>plot_fun fun _ r _ a=>plot_fun fun P q _ j => ?_
  have h:=(v.reindex r).reindex q
  have y:=((((legal_ieval P).app (legal_auto t.Col P)).app
    (legal_auto (Arr t.Row Coin) P)).app (a.reindex q)).app j
  refine (((((Hom.legal_pi P).app (legal_auto t.Row P)).app (plot_proof _)).app
    h).app (plot_fun fun _ b _ _=>h.reindex b)).app ?_
  refine plot_fun fun W f _ k => ?_
  have e:=((((legal_ieval W).app (legal_auto t.Row W)).app
    (legal_auto Coin W)).app (y.reindex f)).app k
  exact plot_ite
    (((legal_internal_eq.map (legal_auto Coin W)).app e).app (legal_auto (std true) W))
    (Hom.legal_id.map (h.reindex f)) ((Hom.legal_zero.map (h.reindex f)).app (h.reindex f))
def toggle {I J:NSA.Obj.{0}} (i:I) (j:J) (A:(Arr J ((Arr I Coin)))) :
    (Arr J ((Arr I Coin))):=(by refine (im (ad (ad (ad (ad (ad start J) I) j) i) A) _).pick ?_;exact (fun ρ k l=>if k=ρ.1.1.2∧l=ρ.1.2 then !ρ.2 k l else ρ.2 k l))
lemma toggle_bij (i:t.Row) (j:t.Col):Function.Bijective (toggle i j):=by
  apply Function.Involutive.bijective
  intro A
  (refine (ask (ad (ad (ad (ad start (Tilt.m t)) j) i) A) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,j⟩,i⟩,A⟩);funext;simp only [];split_ifs <;> simp
lemma toggle_col (i:t.Row) (j:t.Col) (A:t.Mat) (k:t.Col) (h:k≠j) :
    col V (toggle i j A) k=col V A k:=by
  have e:toggle i j A k=A k:=by (revert h;refine (ask (ad (ad (ad (ad (ad start (Tilt.m t)) k) j) i) A) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,k⟩,j⟩,i⟩,A⟩ h);simp [h]
  rw [col,col,e]
lemma eval_col (A:t.Mat) (j:t.Col) (i:t.Row) (x:V.El ⊤) :
    (col V A j x).eval i=if A j i=std true then x else 0:=by
  rw [col,Hom.eval_pi]
  · split_ifs <;> simp
  · exact legalK V
  · refine legal_fun fun P _ h => ?_
    have e:=((((legal_ieval P).app (legal_auto t.Row P)).app
      (legal_auto Coin P)).app (legal_auto (A j) P)).app h
    exact plot_ite
      (((legal_internal_eq.map (legal_auto Coin P)).app e).app (legal_auto (std true) P)) (legal_auto _ P) (legal_auto _ P)
lemma toggle_span (i:t.Row) (j:t.Col) (A:t.Mat) (U:V.Sub) :
    (inj V i).image U≤(col V A j).image U⊔(col V (toggle i j A) j).image U:=by
  rw [Hom.image_le_iff]
  intro x hx
  let a:=col V A j x
  let b:=col V (toggle i j A) j x
  let W:=(col V A j).image U⊔(col V (toggle i j A) j).image U
  have ha:((W).contains a):=(show _≤W from le_sup_left) (Hom.mem_image_of_mem _ hx)
  have hb:((W).contains b):=(show _≤W from le_sup_right) (Hom.mem_image_of_mem _ hx)
  have e:inj V i x=(if A j i=std true then a - b else b - a):=by
    apply El.pi_ext;intro k
    unfold a b
    rw [inj,Hom.eval_single,apply_ite (fun z=>El.eval z k)]
    simp only [El.eval_sub,eval_col]
    by_cases h:k=i
    · subst k
      have f:toggle i j A j i=std true↔A j i≠std true:=by (refine (ask (ad (ad (ad (ad start (Tilt.m t)) j) i) A) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,j⟩,i⟩,A⟩);simp
      simp [f];split_ifs <;> simp_all
    · have f:toggle i j A j k=A j k:=by (revert h;refine (ask (ad (ad (ad (ad (ad start (Tilt.m t)) k) i) j) A) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,k⟩,i⟩,j⟩,A⟩ h);simp [h]
      simp [h,f]
  rw [e]
  split_ifs
  · exact W.sub_mem ha hb
  · exact W.sub_mem hb ha
def fold (V:C.Obj) (A:t.Mat):(HX.Hom (t.Deck V) (t.Goal V)):=Hom.copi (col V A)
lemma legal_fold:Legal (fold (C:=C) (t:=t)):=by
  refine legal_fun fun _ _ v=>plot_fun fun P r _ a => ?_
  have h:=v.reindex r
  exact (((((Hom.legal_copi P).app (legal_auto t.Col P)).app (plot_proof _)).app
    ((((HX.Obj.legal_pi P).app (legal_auto t.Row P)).app (plot_proof _)).app
        (plot_fun fun _ b _ _=>h.reindex b))).app (plot_fun fun _ b _ _=>h.reindex b)).app ((legal_col.map h).app a)
def fan (A:t.Mat) (T:t.Col→V.Sub) (n:(fixed ℕ)) :=
  (HX.Obj.Sub.join (fun j=>if hval j<n then (col V A j).image (T j) else ⊥))
lemma legal_fan:Legal (fan (V:=V) (t:=t)):=by
  refine legal_fun fun _ _ a=>plot_fun fun _ r _ l=>plot_fun fun P q _ n => ?_
  refine ((((Sub.legal_join P).app (legal_auto t.Col P)).app (plot_proof _)).app
    (legal_auto (t.Goal V) P)).app ?_
  refine plot_fun fun W f _ k => ?_
  have h:=((legal_col.map (legal_auto V W)).app (((a.reindex r).reindex q).reindex f)).app k
  exact plot_ite
    (Tilt.ltPlot (hvalMap.map k) (n.reindex f))
    ((((Hom.legal_image.map (legal_auto V W)).app (legal_auto (t.Goal V) W)).app h).app
      (((l.reindex q).reindex f).app k)) (legal_auto _ W)
variable (A:t.Mat) {T:t.Col→V.Sub} (lT:Legal T)
private lemma fanLegal (n:fixed ℕ) {T:t.Col→V.Sub} (h:Legal T) :
    Legal (fun j=>if hval j<n then (col V A j).image (T j) else ⊥):=by
  refine legal_fun fun W _ k => ?_
  have i:=((legal_col.map (legal_auto V W)).app (legal_auto A W)).app k
  exact plot_ite
    (Tilt.ltPlot (hvalMap.map k) (legal_auto n W))
    ((((Hom.legal_image.map (legal_auto V W)).app (legal_auto (t.Goal V) W)).app i).app
      (h.map k)) (legal_auto _ W)
lemma fan_part (j:t.Col) {n} (h:hval j<n):(col V A j).image (T j)≤fan A T n:=by
  unfold fan
  apply le_trans _ (Sub.le_join _ j)
  rw [ite_eq_left h]
lemma fan_early (n) (S:t.Col→V.Sub) (h:∀ j,hval j<n→T j=S j) :
    fan A T n=fan A S n:=by
  unfold fan
  congr 1;funext k
  split_ifs with hk
  · rw [h k hk]
  · rfl
include lT
lemma fan_last:fan A T (2*t.m)=(fold V A).image (Sub.pi T):=by
  rw [fold,Hom.image_copi_pi (legalK V) ((legal_col.app (legal_auto V)).app (legal_auto A)) lT,fan]
  congr 1;funext j
  rw [ite_eq_left (by (refine (ask (ad (ad start (Tilt.m t)) j) _).use ?_;rintro ⟨⟨_,cap0⟩,j⟩);exact j.isLt)]
lemma fan_cap (n:(fixed ℕ)):fan A T n≤fan A T (2*t.m):=by
  unfold fan
  refine Sub.join_mono ?_ (fanLegal A n lT)
  intro k
  rw [ite_eq_left (show hval k<2*t.m by (refine (ask (ad (ad start (Tilt.m t)) k) _).use ?_;rintro ⟨⟨_,cap0⟩,k⟩);exact k.isLt)]
  split_ifs <;> simp
lemma corner (i:t.Row) (j:t.Col) :
    (T j⊔line (fan A T (hval j)) i).dim ≤
      (through (fan A T (hval j+1)) (hval i+1) -
        through (fan A T (hval j+1)) (hval i)) +
      (through (fan (toggle i j A) T (hval j+1)) (hval i+1) -
        through (fan A T (hval j)) (hval i+1)):=by
  have h:hval j<hval j+1:=by (refine (ask (ad (ad start (Tilt.m t)) j) _).use ?_;rintro ⟨⟨_,cap0⟩,j⟩);exact Nat.lt_succ_self _
  apply cross
  · conv_lhs=>unfold fan
    refine Sub.join_le ?_ (fanLegal A (hval j) lT)
    intro k
    split_ifs with e
    · refine le_inf (fan_part A k (e.trans h)) ?_
      rw [← toggle_col i j A k (by rintro rfl;exact lt_irrefl _ e)]
      exact fan_part _ k (e.trans h)
    · exact bot_le
  · exact (toggle_span ..).trans (sup_le_sup (fan_part A j h) (fan_part _ j h))
end OAI.NumberTheory.RankCircuits.XTR.Dither
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Flag
variable (X Y Z W:V.Flag)
def bend:=(X.mid Y).pair Z - (X.pair Z+Y.pair Z)/2
lemma legal_bend:Legal (@bend G κ C):=by unfold bend;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Scale.legal_sub w13) (Plot.app (Plot.app (Plot.app (legal_pair w13) (((w4.reindex w6).reindex w10).reindex w14)) (Plot.app (Plot.app (Plot.app (legal_mid w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14))) w16)) (Plot.app (Scale.legal_div_const _ w13) (Plot.app (Plot.app (Scale.legal_add w13) (Plot.app (Plot.app (Plot.app (legal_pair w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) w16)) (Plot.app (Plot.app (Plot.app (legal_pair w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) w16)))))))))))))
lemma bend_nonneg:0≤X.bend Y Z:=sub_nonneg.mpr (mid_pair ..)
lemma cat_mid :
    (X.mid Y).d Z^2+2*X.bend Y Z =
      (X.d Z^2+Y.d Z^2)/2 - X.d Y^2/4:=by
  have n (T:V.Flag):T.pair T=T.norm^2:=by
    let s:=stageOf T T
    have u:=Stage.Eval.x s
    refine s.finish (Stage.eq (u.pair u) u.norm) ?_
    intros;ring
  unfold bend
  rw [d_sq_pair,d_sq_pair,d_sq_pair,n (X.mid Y),mid_norm,n X,n Y]
  ring
lemma bend_le:4*X.bend Y Z≤X.quadGap Z Y W:=by
  have a:=Z.d_mid_sq W (X.mid Y)
  rw [d_comm Z (X.mid Y),d_comm W (X.mid Y)] at a
  unfold quadGap;rw [d_comm Z Y,d_comm W X]
  linarith only [a,sq_nonneg ((Z.mid W).d (X.mid Y)),X.cat_mid Y Z,X.d_mid_sq Y W]
lemma lfats:Legal (X.fat Y) :=
  ((legal_fat.app (legal_auto V)).app (legal_auto X)).app (legal_auto Y)
lemma bend_lift:X.bend Y Z=Z.lift (X.fat Y):=by
  have lm (T:V.Flag):Legal T.moment :=
    (legal_moment.app (legal_auto V)).app (legal_auto T)
  have u:Legal (fun U=>X.moment U+Y.moment U) :=
    legal_fun fun _ _ h=>(Scale.legal_add.map ((lm X).map h)).app ((lm Y).map h)
  have l:Legal (fun U=>(X.moment U+Y.moment U)/2) :=
    legal_fun fun _ _ h=>(Scale.legal_div_const _).map (u.map h)
  unfold bend
  rw [pair_comm _ Z,pair_comm _ Z,pair_comm _ Z]
  unfold pair fat
  rw [lift_sub _ _ _ (lm (X.mid Y)) l,lift_div _ _ _ u,lift_add _ _ _ (lm X) (lm Y)]
lemma bend_trim (g:Bins G):X.bend Y (g.trim Z)≤X.bend Y Z:=by
  rw [bend_lift,bend_lift,lift_layer _ _ (X.lfats Y),lift_layer _ _ (X.lfats Y)]
  apply Piece.integral_le
  intro t
  rw [density_val,density_val]
  refine sub_le_sub ?_ le_rfl
  have h:X.fat Y ((g.trim Z).cut t)≤X.fat Y (Z.cut t):=by
    rw [Bins.trim,cut_clamp]
    split_ifs
    · rw [fat_bot];exact fat_nonneg ..
    · rw [fat_top];exact fat_nonneg ..
    · exact le_rfl
  exact h
lemma d₁_mid_le:(X.mid Y).d₁ 0≤(X.d₁ 0+Y.d₁ 0)/2:=by
  let s:=stageOf X Y
  have u:=Stage.Eval.x s
  have v:=Stage.Eval.y s
  have z:=Stage.Eval.zero s
  refine s.finish (Stage.le (((u.add v).scale _ (modHalf G)).d₁ z)
    (((u.d₁ z).add (v.d₁ z)).div)) ?_
  intro x y _ _
  rw [Scale.R.val_ofNat]
  simp only [sub_zero,max_eq_left (show (0:(fixed ℝ))≤1/2 by norm_num)]
  rw [one_div,inv_mul_eq_div,abs_div,abs_of_nonneg (show (0:(fixed ℝ))≤2 by norm_num)]
  exact div_le_div_of_nonneg_right (abs_add_le ..) (by norm_num)
end Flag
namespace Bins
variable (g:Bins G) (X Y Z W:V.Flag)
local instance binsTest:Testable g.Shift:=Scale.Small.testable G _
def bill :=
  X.quadGap Z Y W/4+g.err*(X.d₁ 0+Y.d₁ 0)
private lemma rowsLegal (f:V.Sub→G.R) (l:Legal f) :
    Legal (fun p i=>f (g.part p Z i).lo) :=
  legal_fun fun _ _ hp=>plot_fun fun I r _ hi=>l.map
    (((Sector.legal_lo I).app (legal_auto V I)).app
      (((((g.legal_part I).app (legal_auto V I)).app (hp.reindex r)).app
        (legal_auto Z I)).app hi))
private lemma fat_sum (p:g.Shift) :
    Scale.sum (fun i=>X.fat Y (g.part p Z i).lo) =
      Scale.sum (fun i=>(X.mid Y).moment (g.part p Z i).lo) -
      (1/2:G.R)*(Scale.sum (fun i=>X.moment (g.part p Z i).lo)
                  + Scale.sum (fun i=>Y.moment (g.part p Z i).lo)):=by
  have l (T:V.Flag) :=
    (g.rowsLegal Z T.moment ((Flag.legal_moment.app (legal_auto V)).app
      (legal_auto T))).app (legal_auto p)
  have a:=legal_bin Scale.legal_add (l X) (l Y)
  rw [← Scale.sum_add (l X) (l Y), ← Scale.sum_mul (1/2:G.R) a,
    ← Scale.sum_sub (l (X.mid Y)) (legal_bin Scale.legal_mul (legalK _) a)]
  apply congrArg Scale.sum
  funext i
  unfold Flag.fat
  ring
lemma sum_fat :
    g.ht*ravg (fun p=>Scale.sum (fun i=>X.fat Y (g.part p Z i).lo))≤g.bill X Y Z W:=by
  have a:=(abs_le.mp (g.moments (X.mid Y) Z)).2
  have b:=(abs_le.mp (g.moments X Z)).1
  have c:=(abs_le.mp (g.moments Y Z)).1
  let Q (T:V.Flag) :=
    g.ht*ravg (fun p=>Scale.sum (fun i=>T.moment (g.part p Z i).lo))
  apply le_trans (b:=Q (X.mid Y) - (Q X+Q Y)/2)
  · have l (T:V.Flag):=g.sumRows
      (g.rowsLegal Z T.moment ((Flag.legal_moment.app (legal_auto V)).app (legal_auto T)))
    have e:=legal_bin Scale.legal_add (l X) (l Y)
    unfold Q
    rw [funext (g.fat_sum X Y Z),ravg_sub (l (X.mid Y))
      (legal_bin Scale.legal_mul (legalK _) e),ravg_mul _ e,ravg_add (l X) (l Y)]
    exact le_of_eq (by ring)
  rw [Flag.tr_mid] at a
  have h:=X.bend_trim Y Z g
  have l:=X.bend_le Y Z W
  unfold Flag.bend at h l
  unfold bill Q
  linarith only [a,b,c,h,l,mul_le_mul_of_nonneg_left (X.d₁_mid_le Y) g.err_nn]
private lemma charge_close (U T:V.Flag) (c:(fixed ℝ)) (m:G.Mod c)
    (h:T.Within (c-g.h) (c+g.h)) (r:G.R) :
    U.excess (V.const c m) (r+g.ht)≤U.excess T r:=by
  unfold Flag.excess ht
  let s:=stageOf U T
  have u:=Stage.Eval.x s
  have v:=Stage.Eval.y s
  have a:=Stage.Eval.const s c m
  have b:=((Stage.scalar_default r).add (Stage.scalar_rep g.h g.mh)).neg
  refine s.finish (s.usingHyp (Stage.le ((u.tail a b).add (a.tail u b)) (u.excess v r))
    (v.within_iff _ _).mp h) ?_
  intro x y _ _ hy
  apply add_le_add
  all_goals apply pow_le_pow_left₀ (le_max_right ..) (max_le_max (by linarith only [hy.1,hy.2]) le_rfl)
lemma excess_center (p) (r:G.R) :
    Scale.sum (fun i=>(g.part p Z i).charge X _ (g.center_mod (hval i)) (r+g.ht)) ≤
      X.excess (g.trim Z) r:=by
  apply le_trans _ ((g.slices p Z).excess X (g.trim Z) r)
  have x:=(g.slices p Z).seePlot X
  have y:=(g.slices p Z).seePlot (g.trim Z)
  have z:=(g.slices p Z).objPlot
  have u:Legal (fun i=>(g.part p Z i).charge X _ (g.center_mod (hval i)) (r+g.ht)) :=
    legal_fun fun I _ e=>((((((Sector.legal_charge I).app (legal_auto V I)).app
      ((g.slices p Z).slicePlot.map e)).app (legal_auto X I)).app
      (g.legal_center.map (legal_hval.map e))).app (plot_proof _)).app (legal_auto (r+g.ht) I)
  refine Scale.sum_mono u (legal_fun fun I _ e =>
    (((Flag.legal_excess.map (z.map e)).app (x.map e)).app (y.map e)).app (legal_auto r I)) ?_
  intro i
  apply g.charge_close
  rw [trim,Sector.see,CutMap.map_clamp]
  exact g.within p Z i
def loss:=ravg (fun p=>(g.slices p Z).loss X Y)
lemma legal_loss :
    Legal (fun V:C.Obj=>g.loss (V:=V)):=by unfold loss;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg w13) (legal_auto _ w13)) (plot_proof (fun _=>binsTest g))) (plot_proof _)) (plot_proof _)) (plot_fun (fun w17 w18 _ w20=>(Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Slices.legal_loss w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) (legal_auto _ w17)) (plot_proof _)) (Plot.app (Plot.app (Plot.app (legal_slices g w17) ((((w4.reindex w6).reindex w10).reindex w14).reindex w18)) w20) (w16.reindex w18))) (((w8.reindex w10).reindex w14).reindex w18)) ((w12.reindex w14).reindex w18))))))))))))))
lemma lossesLegal:Legal (fun p=>(g.slices p Z).loss X Y) :=
  legal_fun fun I _ h =>
    ((((((Slices.legal_loss I).app (legal_auto V I)).app (legal_auto (g.n+1) I)).app
      (plot_proof _)).app ((((g.legal_slices I).app (legal_auto V I)).app h).app
        (legal_auto Z I))).app (legal_auto X I)).app (legal_auto Y I)
lemma loss_nonneg:0≤g.loss X Y Z:=by
  simpa only [loss,ravg_const] using ravg_mono (legalK (0:G.R)) (g.lossesLegal X Y Z)
    (fun _=>Slices.loss_nonneg ..)
private lemma amortize (hh:0<g.ht) {r:G.R} (hr:0≤r) (x y:G.R)
    (h:∀ p,(g.slices p Z).loss X Y≤16*r *
      Scale.sum (fun i=>X.fat Y (g.part p Z i).lo)+2*x+2*y) :
    g.loss X Y Z≤16*r*(g.bill X Y Z W/g.ht)+2*x+2*y:=by
  apply le_trans _ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hh).mpr (g.sum_fat X Y Z W)) (by positivity)) le_rfl) le_rfl)
  have l:=g.sumRows (g.rowsLegal Z _ (X.lfats Y))
  have a:=legal_bin Scale.legal_mul (legalK (16*r)) l
  have b:=legal_bin Scale.legal_add a (legalK (2*x))
  have e:=ravg_mono (g.lossesLegal X Y Z) (legal_bin Scale.legal_add b (legalK (2*y))) h
  rwa [ravg_add b (legalK _),ravg_const,ravg_add a (legalK _),ravg_const,ravg_mul _ l] at e
lemma loss_zero_bound (hh:0<g.ht) {r:G.R} (hr:0≤r) :
    g.loss X Y Z ≤
      16*r*(g.bill X Y Z W/g.ht) +
      2*X.excess 0 r+2*Y.excess 0 r :=
  g.amortize _ _ _ _ hh hr _ _ (fun _=>Slices.loss_bound_zero _ _ _ hr)
lemma loss_center_bound (hh:0<g.ht) {r:G.R} (hr:0≤r) :
    g.loss X Y Z ≤
      16*(r+g.ht)*(g.bill X Y Z W/g.ht) +
      2*X.excess (g.trim Z) r+2*Y.excess (g.trim Z) r:=by
  apply g.amortize _ _ _ _ hh (by positivity)
  intro p
  apply ((g.slices p Z).loss_bound X Y _ g.center_mod g.center_step
    (add_nonneg hr hh.le) g.legal_center).trans
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (g.excess_center X Z ..) (by norm_num)))
    (mul_le_mul_of_nonneg_left (g.excess_center Y Z ..) (by norm_num))
lemma loss_edge (T:V.Flag) :
    g.loss X Y T≤X.quadGap Y Z W+g.loss X Z T+g.loss Y W T:=by
  have a:=legal_bin Scale.legal_add (legalK (X.quadGap Y Z W)) (g.lossesLegal X Z T)
  have h:=ravg_mono (g.lossesLegal X Y T)
    (legal_bin Scale.legal_add a (g.lossesLegal Y W T)) (fun _=>Slices.loss_edge ..)
  rwa [ravg_add a (g.lossesLegal Y W T),ravg_add (legalK _) (g.lossesLegal X Z T),ravg_const] at h
end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Witness
open Adic
namespace Residue
abbrev J (H:Type) [Field H] [NumberField H] (n:ℕ):Ideal (𝓞 H) :=
  Ideal.span {(modulus n:𝓞 H)}
abbrev Q (H:Type) [Field H] [NumberField H] (n:ℕ):=(𝓞 H) ⧸ J H n
variable {H:Type} [Field H] [NumberField H] {β:H} {l:A} {n:ℕ}
lemma q_card (H:Type) [Field H] [NumberField H] (n:ℕ) :
    Nat.card (Q H n)=modulus n^Module.finrank ℚ H:=by
  rw [← RingOfIntegers.rank,← Ideal.absNorm_span_natCast,Ideal.absNorm_apply]
  rfl
def res (n:ℕ) (x:H):Q H n :=
  if h:IsIntegral ℤ x then Ideal.Quotient.mk _ (⟨x,h⟩:𝓞 H) else 0
lemma res_iff {x y:H} (hx:IsIntegral ℤ x) (hy:IsIntegral ℤ y) :
    res n x=res n y↔Close (modulus n:H) x y:=by
  erw [res,res,dite_eq_left hx,dite_eq_left hy,Ideal.Quotient.eq,Ideal.mem_span_singleton,Close]
  have hm:(modulus n:H)≠0:=by exact_mod_cast (mod_pos n).ne'
  constructor
  · rintro ⟨z,hz⟩
    have h:x-y=(modulus n:H)*z:=by
      have he:=congrArg (algebraMap (𝓞 H) H) hz
      rw [map_mul,map_natCast] at he
      exact he
    rw [h,mul_div_cancel_left₀ _ hm]
    exact z.property
  intro h
  refine ⟨⟨_,h⟩,RingOfIntegers.ext ?_⟩
  change x-y=algebraMap (𝓞 H) H (modulus n:𝓞 H)*_
  rw [map_natCast]
  exact (mul_div_cancel₀ _ hm).symm
lemma res_surj (hb:valid β l) (w:Q H n) :
    ∃ u:A,IsIntegral ℤ (val β u)∧res n (val β u)=w:=by
  obtain ⟨x,rfl⟩:=Ideal.Quotient.mk_surjective w
  obtain ⟨u,hu⟩:=(show Function.Surjective (val β) from FieldRect.val_onto β hb.2) x
  refine ⟨u,hu.symm ▸ x.property,?_⟩
  rw [hu,res,dite_eq_left (show IsIntegral ℤ (x:H) from x.property)]
  rfl
end Residue
end Witness
end
end PRank
end
end
