import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P099
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P101
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
namespace OAI.NumberTheory.RFS
namespace Square
variable {D:Script} (S:Square D)
lemma exists_charts:∃ P:S.Patch,Nonempty P.Charts:=by
 choose put see using λ(v:AllVPlace D.K) (w) =>
  (S.vtower v).liftToSuf _ (λd=>S.vread v d w) (λh=>S.trim_vread v h w)
 have lift (v) (f:D.R):∃ g:(S.vtower v).Hom (S.vtower v),
    f.Good D.n -> g.Sends 0 0 ∧
    ∀ {w w'},w+f.cost D.n<=w' -> ∀ x,
     (put v w' (S.send f w w' x)).val=g (put v w x).val:=by
  by_cases hf:f.Good D.n
  · obtain ⟨g,hg,he⟩:=(S.vtower v).liftHom _ (S.vbarOp v f)
     (λs=>S.vbarOp_shift v hf s)
    refine ⟨g,λ _=>⟨hg 0,λ{w w'} h x => ?_⟩⟩
    apply (S.vtower v).eq_of_see (put v w' _).property (hg 0 (put v w x).property)
    intro d
    change (S.vtower v).see 0 d (put v w' _)=_
    rw [see, <- he 0 d (put v w x),see,S.vbarOp_read v hf d h]
  · exact ⟨0,λh=>(hf h).elim⟩
 choose op hop using lift
 let P:S.Patch:=⟨S.vtower,λv w =>
  letI:AddCommGroup (S.vtower v).α:=(S.vtower v).group
  ((S.vtower v).suf 0).subtype.comp (put v w)⟩
 refine ⟨P,⟨{
  put_mem v w x:=(put v w x).property
  proj v d:=S.vread v d d
  surj:=S.surj_vread
  ker:=S.ker_vread
  see v d w x:=(see v w d x).trans (S.vread_low v d w x).symm
  roll v {s} hs {w w'} h x := ?_
  op:=op
  sends v _ hf:=(hop v _ hf).1
  action v _ hf:=(hop v _ hf).2
 }⟩⟩
 change (put v w' (S.send _ _ _ x)).val=(S.vtower v).roll s (put v w x).val
 have ha:0<=0+s:=by linarith
 apply (S.vtower v).eq_of_see (put v w' _).property
  ((S.vtower v).anti ha ((S.vtower v).roll_mem s (put v w x).property))
 intro d
 have hb:d<=d+s:=by linarith
 change (S.vtower v).see 0 d (put v w' _)=_
 rw [← (S.vtower v).bars_shift_see s ha hb (put v w x),see,see,S.shift_vread v hs d h]
end Square
end OAI.NumberTheory.RFS
noncomputable section
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory
namespace RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj OAI.NumberTheory.RankCircuits EC Param Function Filter Activation MeasureTheory
namespace Activation
variable {E:Geo} {u:Param} {D:ActData E u}
variable {M:Type} {q:ℚ}
variable {W:WC D.script.wt} [W.Sound]
variable (P:Plate D.script W (actSlot q))
private lemma rr (D:Script) (q r):(actSlot q).ram D r=6*diffLog D.K r:=by
 rw [OAI.NumberTheory.RankCircuits.Square.Stamp.ram,actSlot_t,actSlot_a,
  mul_right_comm,mul_div_cancel_right₀ _ (scale_pos q).ne']
def rows (D:Script):=Finset.range (Module.finrank ℚ D.K+1)
structure Harness (g:Gauge D.script) (L:P.Bases):Prop where
 ok:g.OK
 fin:∀ᶠ v in cofinite,L v=P.base v
 le (v):L v<=P.base v
 ram (v):(P.enf v).down ((actSlot q).ram D.script v.1)<=L v
 extra (v):∀ i∈rows D.script,(P.hot v (g.extra i)).Sends (L v) (P.base v)
variable [FlagTheory.{1}]
def Bridge (S:Switch D.arena M) (g:Gauge D.script) (B:D.script.Bop)
  (Ω:F P.obj.Cut):Prop :=
 ∀ (v:FinPlace D.K),D.arena.Hot v.1 →
  ∃ X:D.script.Bop,X.Rat/\X.IntegralAt v.2/\Bijective (P.act X) ∧
   (¬S.ID v.2->X=B) ∧
   gap (unwarp (P.act B) Ω) (unwarp (P.act X) Ω)<=fringe u q ∧
   ∃ C:ℕ->D.script.Bop,(∀ i,(C i).Local v.2/\(C i).BlockConst v.2) ∧
    (∑ i∈rows D.script,C i*g.G i)*X=g.G 0
variable {S:Switch D.arena M} {g:Gauge D.script} {B:D.script.Bop}
variable {L:P.Bases} {Ω:F P.obj.Cut}
open Classical in
private lemma qTf
    (full:P.Full) (vol:P.obj.vol <= scale q)
    (hl:Harness P g L)
    (br:Bridge P S g B Ω)
    {x y:F P.obj.Cut}
    (hx:Simple x) (hy:Simple y)
    (ox:x=warp (P.act (g.G 0)) (unwarp (P.act B) Ω))
    (oy:y=warp (P.act (g.G 0)) Ω)
    (v:FinPlace D.K) :
    (∫ t in Set.Ioc (-3*C0) (2*C0),
      (P.gainAt v (P.base v) (cut x t) - P.gainAt v (L v) (cut y t))) <= R7 q S v:=by
  let δ:=(actSlot q).ram D.script v.1
  have hr:δ=6*diffLog D.K v.1:=rr _ _ _
  have nn:0<=δ:=hr.symm ▸ (mul_nonneg (by norm_num) (diffLog_nonneg ..))
  let I:=Set.Ioc (-3*C0) (2*C0)
  have hint:Integrable (λt =>
      P.gainAt v (P.base v) (cut x t) - P.gainAt v (L v) (cut y t)) (volume.restrict I) :=
    (hx.integrableOn (P.gainAt v _)).sub (hy.integrableOn (P.gainAt v _))
  by_cases hot:D.arena.Hot v.1
  · obtain ⟨X,a,b,bx,off,close,C,c,id⟩:=br v hot
    let z:=unwarp (P.act X) Ω
    let r:=warp (P.act (g.G 0)) z
    have k t:(P.act X).map (cut z t)<=cut Ω t:=by
      rw [cut_unwarp bx,Hom.map_comap_of_surjective bx.2]
    calc
      _ <= ∫ t in I,δ*gap (cut x t) (cut r t):=by
        refine integral_mono hint
          (((integrable_gap_cut x r).const_mul δ).restrict) (λt => ?_)
        rw [oy,cut_warp (hl.ok.bijective _),cut_warp (hl.ok.bijective _)]
        exact P.gainAt_inertia v full nn (hl.ram _) (hl.le _) hl.ok _ (hl.extra _)
          a b (k t) _ c id
      _<=δ*gap x r:=by
        rw [integral_const_mul, <- integral_gap_cut]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_gap_cut ..)
          (.of_forall λ _=>gap_nonneg ..)) nn
      _ <= R7 q S v:=by
        rw [qJ2 _ _ hot, <- hr,ox,gap_warp]
        refine mul_le_mul_of_nonneg_left ?_ nn
        split
        · exact close
        · rename_i h
          rw [← off h,gap_self]
  · calc
      _ <= ∫ _:ℝ in I,δ*scale q:=by
        refine integral_mono hint (integrable_const _) (λt => ?_)
        refine (sub_le_self _ ?_).trans
          ((P.gainAt_can_le v full nn _).trans
            (mul_le_mul_of_nonneg_left ((cut x t).len_le_vol.trans vol) nn))
        exact Tower.Sub.idx_nonneg _ ((hl.le _).trans (P.le_enf v))
      _=R7 q S v:=by
        have vI:volume.real I=5*C0:=by
          rw [Real.volume_real_Ioc];norm_num [C0]
        rw [setIntegral_const,vI,smul_eq_mul,hr]
        by_cases h:v.1∈D.arena.exc
        · rw [qJ1 _ _ h];ring
        · have unram:Unram D.K v.1:=by_contra λe=>hot ⟨h,e⟩
          rw [qJ4 _ _ unram,unram.diffLog_eq];ring
lemma launch
  (full:P.Full) (vol:P.obj.vol <= scale q)
  (hl:Harness P g L)
  (br:Bridge P S g B Ω)
  (b:Bijective (P.act B)) (rb:B.Rat)
  (bc:Commute B (g.G 0))
  {w:ℝ} (low:(P.sep w).Fee (P.sep w) (P.act B) (scale q*u.X^39))
  (tin:SimpleOn (P.can w).stock (warp (P.act (g.G 0)) Ω)) :
  tally (P.can w).balance
    (warp (P.act (g.G 0)) (unwarp (P.act B) Ω)) (-3*C0) (2*C0) ≤
   tally ((P.can w).receipt L hl.fin)
    (warp (P.act (g.G 0)) Ω) (-3*C0) (2*C0)+scale q*u.X^40:=by
 obtain ⟨I,hI⟩:=D.script.zd6 (P.enf_fin.and hl.fin)
 have e:=unwarp_warp_commute (P.act_commute rb (hl.ok.Ggood 0).rat bc) Ω
 rw [← e]
 have hx:=tin.simple.unwarp (P.act B)
 refine (WC.Bundle.tally_transfer (A:=P.can w)
  (L:=L) (l:=hl.fin) low b.2 _ hI hx tin
  (λt=>(cut_unwarp b _ t).symm)
  (by norm_num [C0]) (R7 q S)
  (λv _=>qTf P full vol hl br hx tin.simple e rfl v)).trans ?_
 rw [add_assoc]
 exact add_le_add le_rfl
  ((add_le_add le_rfl (qJ3 q S I)).trans (by (have hh:=(u.LpowX (n:=3) (by norm_num)).trans ((by simpa only [pow_one] using pow_le_pow_right₀ u.X0 (show 1<=39 by decide)):u.X<=u.X^39);have sq:=scale_pos q;unfold C0;linarith only [mul_le_mul_of_nonneg_left hh sq.le,mul_le_mul_of_nonneg_left (u.coefX (a:=39) (b:=40) (c:=5e20+1) (by decide) (by norm_num)) sq.le])))
end Activation
end OAI.NumberTheory.RFS
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits EC NSA Pas Jets
variable {E:Geo} {u:Param} {M:Type}
section
variable {K:Amb} [NumberField K] [IsGalois ℚ K] {A:Arena E u K}
 (S:Switch A M)
def Switch.Q1 (i:u.Index):Fixture A (u.lvl i) :=
 ⟨u.lvl_dvd i,S.b,S.b_mem,S.b_tors,S.avoid⟩
lemma Switch.uD (i σ):(S.Q1 i).Site (S.z i σ) :=
 ⟨S.z_mem i σ,S.avoid_z i σ⟩
lemma Switch.xH (i t):(S.Q1 i).Site (A.iso t) :=
 (S.Q1 i).site_grid (A.iso t).property
def Switch.gates (l:Layout u M) (i:u.Index) :=
 Jets.gates A l (u.lvl_dvd i) (S.β i)
end
namespace Jets
def wheel (u:Param):List u.Index :=
 none :: ((List.finRange u.cap).map some)
namespace Workshop
variable {D:ActData E u} {s:ℝ}
 (W:Workshop D s) (J:ArchKit D.arena)
 (l:Layout u M) (S:Switch D.arena M)
section
variable (i:u.Index) (P:Pt) (a:Option (Arc E D.K))
def bend:D.script.R:=Op.inflate (W.station i) (twist _ _ (S.gates l i))
def raw:D.script.R:=Op.inflate (W.both i)
 (Op.ofMatrix (by refine (imB1 (adB1 start D.toSpectator.2) _).pick ?_;exact (λρ=>Fixture.forward (Switch.Q1 S i) P a (upDy (Nat.cast ρ.2*Param.jScale u s i)) (upDy (Nat.cast ρ.2*(s*Param.L u^2))))))
def term:D.script.R :=
 Ring.inverse (W.bend l S i)*W.raw S i P a*W.bend l S i
end
def ride (σ:D.script.Br) (P:u.Index->Pt) (a:u.Index->Option (Arc E D.K)) :
  D.script.R :=
 ((wheel u).map (λi=>W.term l S i (P i) (a i))).prod *
  Op.gate ((perm D l σ)⁻¹)
def hub:D.script.Bop :=
 λσ=>W.ride l S σ (λi=>S.z i σ) (λ _=>none)
structure Routes:Prop where
 eligible (σ):Eligible D.n l.safe (W.hub l S σ)
 onPool (σ):OnPort W.pool (W.hub l S σ)
 clears (σ):Clears D.n (s*u.X^39) (W.hub l S σ)
 idle:S.z=0 -> ∀ σ,W.hub l S σ=Op.gate ((perm D l σ)⁻¹)
 close (σ P a):(∀ i,(S.Q1 i).Site (P i)) →
  Close W J l S (W.ride l S σ P (λ _=>none)) (W.ride l S σ P a)
 endpoint (σ t):Endpoint W J l S σ t
  (W.ride l S σ (λi=>D.arena.iso (t i)) (λ _=>none))
end Workshop
section
variable {A:Obj.{0}} [HIdx A] {K G:Type} [Field K] [Group G]
open NSA.Tiny NSA.ShelfModel NSA.Transfer
private lemma zaN {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj.{0}} [HIdx I] {S:Γ->Type} (hi:Val C I S)
  {F:∀ t,Fintype (S t)} (hf:Val C (idxFin (I:=I)) F)
  {x y:Op I K G} {X Y:∀ t,Matrix (S t) (S t) (MonoidAlgebra K G)}
  (hx:Val C x X) (hy:Val C y Y) :
  Val C (x*y) (λt=>letI:=F t;X t*Y t) :=
 ⟨λh=>zr (zm (zm (zm (zm (zm (zm zk (hi.get h)) (hi.get h)) (hi.get h)) (hf.get h)) (hx.get h)) (hy.get h))⟩
private lemma Vi {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj.{0}} {S:Γ->Type} (hi:Val C I S)
  {x:Op I K G} {X:∀ t,Matrix (S t) (S t) (MonoidAlgebra K G)} (hx:Val C x X)
  {i j:I} {a b:∀ t,S t} (ha:Val C i a) (hb:Val C j b)
  {g:Hy G} {q:Γ->G} (hg:Val C g q) :
  Val C (x.coeff i j g) (a:=λ _=>K) (λt=>(X t (a t) (b t)).coeff (q t)) :=
 ⟨λh=>zr (zm (zm (zm (zm (zm zk (hi.get h)) (hx.get h)) (ha.get h)) (hb.get h)) (hg.get h))⟩
lemma via {X Y:Op A K G} {i j g} (h:(X*Y).coeff i j g≠0) :
  ∃ k g₁ g₂,X.coeff i k g₁≠0/\Y.coeff k j g₂≠0:=by
 (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start A) (idxFin (I:=A))) X) Y) i) j) g) _ ⟨_,by
  apply impV
  apply negV
  apply eqV
  apply Vi
  exact prev (prev (prev (prev (here2))))
  apply zaN
  exact prev (prev (prev (prev (here2))))
  exact prev (prev (prev (here2)))
  exact prev (prev (here2))
  exact prev (here2)
  exact here2
  exact here1
  exact here
  exact constV
  apply someV
  case h=>exact prev (prev (prev (prev (here2))))
  intro
  apply someV
  case h=>exact constV
  intro
  apply someV
  case h=>exact constV
  intro
  apply andV
  apply negV
  apply eqV
  apply Vi
  exact prev (prev (prev (prev (prev (prev (prev (here2)))))))
  exact prev (prev (prev (prev (prev (here2)))))
  exact prev (prev (prev (here2)))
  exact here2
  exact here1
  exact constV
  apply negV
  apply eqV
  apply Vi
  exact prev (prev (prev (prev (prev (prev (prev (here2)))))))
  exact prev (prev (prev (prev (here2))))
  exact here2
  exact prev (prev (here2))
  exact here
  exact constV
  all_goals rfl⟩).use ?_;try dsimp only [askSt,imB1,im];rintro ⟨⟨⟨⟨⟨⟨⟨_,A⟩,cap1⟩,X⟩,Y⟩,i⟩,j⟩,g⟩ h;letI:=cap1)
 have ne:(X*Y) i j≠0:=λe=>h (by simp [e])
 rw [Matrix.mul_apply] at ne
 obtain ⟨k,_,hne⟩:=Finset.exists_ne_zero_of_sum_ne_zero ne
 have aux {x:MonoidAlgebra K G} (hx:x≠0):∃ a,x.coeff a≠0:=by
  by_contra! h0
  exact hx (by ext;simp [h0])
 obtain ⟨a,ha⟩:=aux (left_ne_zero_of_mul hne)
 obtain ⟨b,hb⟩:=aux (right_ne_zero_of_mul hne)
 exact ⟨k,a,b,ha,hb⟩
end
variable {D:ActData E u} {s:ℝ} {W:Workshop D s}
lemma Tri.mul {X Y} (hx:Tri W X) (hy:Tri W Y):Tri W (X*Y):=by
 intro x y g h
 obtain ⟨_,_,_,h₁,h₂⟩:=via h
 exact (hx _ _ _ h₁).trans (hy _ _ _ h₂)
lemma Tri.gate (g:Gate):Tri W (Op.gate g):=by
 intro x y a h
 rw [Op.coeff_gate] at h
 split at h
 next he=>rw [he.1]
 exact (h rfl).elim
lemma zhl {A S:Obj.{0}} [HIdx A] {K:Type} [Field K] {p:HP S A}
  {B:HMatrix A A K} {x y g}
  (h:(Op.inflate p (Op.ofMatrix B):Op S K Gate).coeff x y g≠0) :
  B (p x) (p y)≠0:=by
 have hh:=Op.coeff_ne_of_inflate h
 rw [Op.coeff_ofMatrix] at hh
 split at hh
 · exact hh
 · exact (hh rfl).elim
namespace Workshop
variable (W) (l:Layout u M) (S:Switch D.arena M) (i:u.Index) {P:Pt}
 (a:Option (Arc E D.K))
lemma sI (x:D.S):W.both i x=ipair (W.station i x) (W.probe x) :=
 hpPair_apply ..
private lemma zFy {S K:Type} [Field K] (M:Matrix S S K)
  [f:Fintype S] [d:DecidableEq S] (h:IsUnit M) :
  ∀ f':Fintype S, ∀ d':DecidableEq S,letI:=f';letI:=d';IsUnit M:=by
 intro f' d'
 cases Subsingleton.elim f f'
 cases Subsingleton.elim d d'
 exact h
private lemma qKQ {n:ℕ} (h:∃ k:ℕ,n=2^k):Dyad n:=h
private def Nh {S:Obj.{0}} {K:Type} [Field K] (M:HMatrix S S K):Prop :=
 Transfer.Prog.readProp ((ρ:(_:Unit)×Type)×Matrix ρ.2 ρ.2 K)
  (λρ=>∀ f:Fintype ρ.1.2, ∀ d:DecidableEq ρ.1.2,letI:=f;letI:=d;IsUnit ρ.2)
  (Transfer.Prog.push _ (λρ:(_:Unit)×Type=>Matrix ρ.2 ρ.2 K) (HMatrix S S K)
   (Transfer.Prog.push Unit (λ _=>Type) (fixed Type) Transfer.Prog.empty S) M)
private lemma Nh.out {S:Obj.{0}} [HIdx S] {K:Type} [Field K]
  (M:HMatrix S S K) (h:Nh M):IsUnit M:=by
 rw [isUnit_iff_exists]
 revert h
 refine (askSt (adB1 (adB1 (adB1 (adB1 start S) M) (idxFin (I:=S))) (idxDec (I:=S))) _).use ?_
 dsimp only [askSt,imB1]
 rintro ⟨⟨⟨⟨_,S⟩,M⟩,f⟩,d⟩ h
 letI:=f
 letI:=d
 exact isUnit_iff_exists.mp (h f d)
set_option maxRecDepth 4096 in
lemma zmq (hp:(S.Q1 i).Site P):IsUnit (W.raw S i P a):=by
 apply Op.inflate_isUnit
 rw [Op.isUnit_ofMatrix]
 refine Nh.out _ ?_
 have hj:=(u.j_sized D.large W.pos i).dyadic
 (revert hj;refine (askSt (adB1 start D.n) _).use ?_;rintro ⟨_,n⟩ hj)
 have hj':Dyad (upDy ((n:ℝ)*u.jScale s i)):=qKQ (by simpa using hj)
 exact zFy _ (hp.forward_unit a hj' _)
lemma zmp (hp:(S.Q1 i).Site P):Tri W (W.raw S i P a):=by
 intro x y g h
 unfold raw at h
 have he:=zhl h
 rw [sI,sI] at he
 have hj:=(u.j_sized D.large W.pos i).dyadic
 (revert hj he;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.n) D.S) (station W i)) x) (probe W)) y) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,cap2⟩,cap3⟩,x⟩,cap5⟩,y⟩ he hj)
 by_contra hn
 refine he (Subtype.ext ?_)
 have hj':Dyad (upDy ((cap0:ℝ)*u.jScale s i)):=qKQ (by simpa using hj)
 rw [hp.forward_copy a hj' _ _ _,Jet.flat_coeff]
 exact ite_eq_right (λh=>hn h)
def oU (W:Workshop D s) (i:u.Index):Arch.Frame D (u.lvl i) where
 point:=Arch.Frame.SP (W.station i)
 raw:=1
lemma QD:W.bend l S i=(W.oU i).bend (S.gates l i) :=
 (W.oU i).JJ _ _ rfl
lemma bend_unit:IsUnit (W.bend l S i):=by
 rw [QD]
 exact Arch.Frame.bend_unit ..
lemma bend_good:(W.bend l S i).Good D.n:=by
 rw [QD]
 exact Arch.Frame.bend_good ..
lemma WZ:(Ring.inverse (W.bend l S i)).Good D.n:=by
 rw [QD,Arch.Frame.nI]
 exact Arch.Frame.bend_good ..
lemma bend_inv:Ring.inverse (W.bend l S i) =
  Op.inflate (W.station i) (twist _ _ (S.gates l i)⁻¹):=by
 rw [QD,Arch.Frame.nI,(W.oU i).JJ _ _ rfl]
lemma zDH (X:Op _ D.K Gate):Tri W (Op.inflate (W.station i) X) :=
 λ _ _ _ h=>by rw [Op.diag_inflate (W.vK i).symm h]
lemma Pu:Tri W (W.bend l S i) :=
 W.zDH _ _
lemma Nu:Tri W (Ring.inverse (W.bend l S i)):=by
 rw [bend_inv]
 exact W.zDH _ _
lemma zGD (hp:(S.Q1 i).Site P):Tri W (W.term l S i P a) :=
 ((W.Nu l S i).mul (W.zmp _ _ _ hp)).mul (W.Pu l S i)
end Workshop
end Jets
end OAI.NumberTheory.RFS
end
namespace OAI.NumberTheory.RFS.Activation.Scene
open OAI.NumberTheory.RankCircuits EC
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
lemma honors {T:d.script.Bop} (ht:T.Rat) (hs:T.Safe c.l.safe) (z) :
  c.S.Honors c.dose.hist z T:=by
 intro m hm σ _
 have h:c.dose.hist.On (c.S.tape.Stable (T σ)):=by
  refine (c.S.on_charges ..).mpr λv i => ?_
  refine c.stable_of_act (ht σ) (hs σ) (λg hg => ?_) _
  rw [Meter.act,c.S.action]
  exact c.fixed hg v
 exact h m hm
set_option maxRecDepth 4096 in
omit [TapeTheory] [FlagTheory] in
lemma qSU (q:ℚ) {a:ℝ} (ha:8*scale q*u.P<=a) :
   u.P<=(actSlot q).lo d.arena.p a:=by
 rw [(actSlot q).lo_pos _ (show 0<=a by exact le_trans (by have:=scale_pos q;have:=u.P_pos;positivity) ha),
   le_sub_iff_add_le,le_div_iff₀ (actSlot q).pos']
 have he:(actSlot q).err d.arena.p=Real.log d.arena.p.val:=by
   rw [OAI.NumberTheory.RankCircuits.Square.Stamp.err,actSlot_t,actSlot_a,
    mul_div_cancel_left₀ _ (scale_pos _).ne']
 rw [he]
 apply le_trans (mul_le_mul (add_le_add le_rfl d.arena.p_small) (actSlot q).b_le
   (actSlot q).pos'.le (show 0<=u.P+2*u.P by (have:=u.P_pos;positivity)))
 rw [actSlot_a]
 exact le_trans (by nlinarith only [u.ubP,u.P_pos,(scale_pos q)]) ha
variable (w:FinEmb d.K d.arena.p)
set_option maxRecDepth 4096 in
def day:c.P.Eye where
 family:=c.S.bases c.dose.hist c.slot
 v:=⟨_,w⟩
 depth:=u.P
 precision:=10*scale c.q*u.P
 safe:=c.l.safe
 depth_nn:=u.P_pos.le
 precision_nn:=by (have:=u.P_pos;have:=(scale_pos c.q);positivity)
 power:=λ _ hx =>
  Tower.Lat.down_anti _ (qSU c.q (by nlinarith only [u.ubP,u.P_pos,(scale_pos c.q)]))
    ((c.dose.valid.plate c.slot).pow_lo ⟨_,w⟩ _ hx)
 sends h :=
  c.dose.valid.current.sends_bases_unram c.slot h.rat (c.honors h.rat h.safe _)
    d.arena.unram h.integral
lemma qKv (x:c.Flag):(c.day w).iris x=c.screen w x:=rfl
end Scene
namespace Scene
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
lemma qBj {g} (h:g∈c.l.safe) (v) :
  c.S.meter.act g (c.target v)=c.target v:=by
 rw [target,Meter.act,gateAct_dil]
 exact congrArg (dil _) (c.act_marker h v)
variable [PriceTheory]
lemma qYQ :
  dist (shift c.dose.price c.cash) (c.S.price c.target) <= scale c.q/u.P:=by
 have h:=c.S.dist_price_le d.arena.unram (λv=>shift (c.dose.Q v) c.cash) c.target
 rw [c.S.price_shift d.arena.unram, <- Finset.sum_mul,VPlace.sum_weight,one_mul] at h
 refine h.trans ((Finset.sum_le_sum (λv _ =>
  mul_le_mul_of_nonneg_left (c.near v) (VPlace.weight_pos v).le)).trans_eq ?_)
 rw [← Finset.sum_mul,VPlace.sum_weight,one_mul]
lemma qBh {g} (h:g∈c.l.safe) :
  c.S.meter.act g (c.S.price c.target)=c.S.price c.target :=
 (c.S.price_law d.arena.unram).act c.target g |>.symm.trans
  (congrArg _ (funext <| c.qBj h))
def Q5 (X:c.Cut):Prop :=
 ∀ {x:c.S.State},c.site.Marker c.l.mark.bits x →
  (∀ g∈c.l.safe,c.S.meter.act g x=x)->pair (c.showFlag x) (indic X)=0
variable {c} {X:c.Cut}
lemma Uncolored.white {I} (h:c.Uncolored I X):c.Q5 X :=
 λhx _=>h.zero hx
lemma zNM {z:c.Flag} (hz:∀ t,c.Q5 (cut z t))
  {B:d.script.Bop} (hr:B.Rat) (hs:B.Safe c.l.safe)
  (hb:Function.Bijective (c.P.act B)) (t) :
  c.Q5 (cut (unwarp (c.P.act B) z) t):=by
 intro x hx hi
 rw [← pair_warp (c.P.act B),c.warp_show hr hs hi,warp_indic hb, <- cut_warp hb,warp_unwarp]
 exact hz t hx hi
lemma Q5.zOS (h:c.Q5 X) (v) :
  pair (c.showFlag (c.target v)) (indic X)=0 :=
 h (.ch (c.ch_target v)) λ _ hg=>c.qBj hg v
lemma Q5.zOO (h:c.Q5 X) :
  pair (c.showFlag (c.S.price c.target)) (indic X)=0 :=
 h ⟨c.target,c.ch_target,rfl⟩ λ _ hg=>c.qBh hg
set_option maxRecDepth 4096 in
omit [PriceTheory] in
private lemma error {x y:c.S.State}
    (h:pair (c.showFlag x) (indic X)=0)
    (d:dist (shift y c.cash) x <= scale c.q/u.P) :
    |pair (c.showFlag y) (indic X)+c.cash*len X| ≤
      (actSlot c.q).width*(scale c.q/u.P):=by
  have hp:=abs_pair_sub_left (c.showFlag (shift y c.cash)) (c.showFlag x) (indic X)
  rw [h,sub_zero] at hp
  rw [← show len (indic X)=len X from len_ind _, <- pair_shift_left, <- c.show_shift]
  apply hp.trans
  refine le_of_sq_le_sq ?_ (mul_nonneg (actSlot _).width_pos.le (by (have:=u.P_pos;have:=(scale_pos c.q);positivity)))
  rw [mul_pow,c.dist_sq_show,show size (indic X)^2=len X from size_sq_ind _]
  have:len X<=(actSlot c.q).width:=(len_le_total X).trans_eq c.vol
  calc
    _<=(actSlot c.q).width*(scale c.q/u.P)^2*(actSlot c.q).width:=by
      have:=len_nonneg X
      have:=(actSlot c.q).width_pos
      gcongr
    _=_:=by ring
lemma Q5.qx8 (h:c.Q5 X) (v) :
  |pair (c.showFlag (c.dose.Q v)) (indic X)+c.cash*len X| ≤
   (actSlot c.q).width*(scale c.q/u.P) :=
 error (h.zOS v) (c.near v)
lemma Q5.qx9 (h:c.Q5 X) :
  |pair (c.dose.quoteOn c.slot) (indic X)+c.cash*len X| ≤
   (actSlot c.q).width*(scale c.q/u.P) :=
 error h.zOO c.qYQ
end Activation.Scene
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open scoped BigOperators
namespace WC.Bundle
lemma zop {D:Script} {W:WC D.wt} [W.Sound] (A:W.Bundle)
  {X Y:A.obj.Cut} (h:IsCompl X Y) (hx:0<=A.deg X) (hy:0<=A.deg Y)
  (p:Nat.Primes) (t:ℝ) :
  (𝔼 w:FinEmb D.K p,gap ⊤ (A.trace ⟨_,w⟩ t X⊔A.trace ⟨_,w⟩ t Y))<=A.mass:=by
 have H:=Sound.rebate A.integral_id X Y (D.patch {p})
  (λv=>gap ⊤ (A.trace v t X⊔A.trace v t Y)) (λv _=>by
   refine ⟨_,t,A.spec_id v, ?_⟩
   simp [Spec.defect,A.bar_id,h.sup_eq_top,gap])
 simp only [D.zd7,Finset.sum_singleton,Stage.Obj.Hom.id_comap,Stage.Obj.Hom.id_map,
  h.inf_eq_bot,h.sup_eq_top,Sound.deg_bot,deg_top,zero_add,WithBot.coe_zero,add_zero] at H
 exact WithBot.coe_le_coe.mp ((le_add_of_nonneg_left (add_nonneg hx hy)).trans H)
end WC.Bundle
namespace Chi
variable {X Y:Type 1} [Flags X] [Flags Y]
lemma qRi {A B:Obj X} (h:IsCompl A B) :
  len A+len B=rate X:=by
 rw [← len_val,h.inf_eq_bot,h.sup_eq_top,len_bot,zero_add,len_top,total_obj]
lemma qRj {c:ℝ} {r:Obj X->Obj Y} (hr:Grade c r)
  {A B:Obj X} (h:IsCompl A B) :
  len (r A)+len (r B)=rate Y:=by
 rw [hr.len_eq,hr.len_eq, <- mul_add,qRi h,hr.rate_eq]
lemma qEn {c:ℝ} {r:Obj X->Obj Y} (hr:Grade c r)
  {A B:Obj X} (h:IsCompl A B) :
  gap ⊤ (r A⊔r B)=len (r A⊓r B):=by
 rw [gap,top_inf_eq,len_top,total_obj, <- qRj hr h, <- len_val,add_sub_cancel_right]
end Chi
namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable [TapeTheory] [FlagTheory.{1}]
variable {E:Geo} {u:Param} {d:ActData E u} (c:Scene d)
open MeasureTheory
abbrev initial:=c.P.can (actSlot c.q).width
lemma solvent {X:c.S.states} (hx:c.S.Cheap X) :
  0<=c.initial.deg (c.S.realize c.slot X):=by
 have h:=c.S.valid_nil.deg hx.nice.toFine c.slot
 rw [c.S.tape.deg_nil,hx.raw.ht,neg_zero,mul_zero,WithBot.coe_zero] at h
 exact h
namespace Duo
variable {c} (m:c.Duo) {r:ℝ} (hr:0<=r) (w:FinEmb d.K d.arena.p)
def col (t:ℝ):ℝ:=gap ⊤ ((c.dawn w hr).trace (cut m.src t) ⊔
 (c.dawn w hr).trace (cut m.dst (-t)))
lemma Fb:IntegrableOn (m.col hr w) (band u):=by
 let e:=c.dawn w hr
 refine (gap_cadd_clip (e.iris m.src) (e.iris m.dst) (scope_pos u).le).1.congr_fun
  (λt _ => ?_) measurableSet_Icc
 dsimp only
 rw [e.cut_iris,e.cut_iris]
 exact (Chi.qEn (Y:=F e.bar.Cut) e.grade (m.source.compl t)).symm
lemma qpa (t) :
   (𝔼 w,m.col hr w t)<=c.initial.mass:=by
 refine c.initial.zop (m.source.compl t) ?_ ?_ d.arena.p r
 · rw [src,showFlag,(c.S.embed_realize _).toPush.cut_push]
   exact c.solvent (c.cheap_marker _ t)
 · rw [dst,showFlag,(c.S.embed_realize _).toPush.cut_push]
   exact c.solvent (m.cheapNeg _)
lemma qpc (t) :
  gap ⊤ ((c.dawn w hr).trace (cut (m.fst w) t) ⊔
   (c.dawn w hr).trace (cut (m.snd w) (-t)))=m.col hr w t:=by
 let e:=c.dawn w hr
 have h:∀ σ,m.g w σ∈e.safe:=λ _=>trivial
 rw [← e.cut_iris, <- e.cut_iris,fst,snd,e.iris_route h,e.iris_route h,cut_warpIso,
   cut_warpIso,e.cut_iris,e.cut_iris]
 let j:=warpIso (e.see (d.script.gates (m.g w)))
 have h:=j.embed
 rw [← h.sup, <- h.top,h.gap_eq,one_mul]
 rfl
lemma qM7 (low:c.initial.mass <= scale c.q*u.L^4) :
   (𝔼 w,u.L*leak u (m.col hr w)) <= scale c.q*u.X^10:=by
 simp only [Finset.expect_eq_sum_div_card, <- Finset.mul_sum,mul_div_assoc,leak,
   <- integral_finsetSum _ (λw _=>m.Fb hr w), <- integral_div]
 refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on
   ((integrable_finsetSum _ (λw _=>m.Fb hr w)).div_const _)
   (integrable_const (scale c.q*u.L^4)) measurableSet_Icc ?_)
     u.L_pos.le).trans ?_
 · intro t _
   simpa [Finset.expect_eq_sum_div_card] using (m.qpa hr t).trans low
 · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc]
   (have hl:=u.L_pos;have hs:=scale_pos c.q;have hx:=u.X_pos
    have h:scope u<=u.L:=(Real.rpow_le_rpow_of_exponent_le u.L0 (show (0.1:ℝ)<=1 by norm_num)).trans_eq (Real.rpow_one _)
    have h1:max (scope u - -scope u) 0<=2*u.L:=max_le (by linarith only [h]) (by positivity)
    have h2:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (mul_pos hs (pow_pos hl 4)).le) hl.le
    have a:=(u.coefLN (a:=6) (b:=7) (c:=2) (by decide) (by norm_num)).trans (u.LpowX (by norm_num))
    have b:=a.trans (le_self_pow₀ u.X0 (by decide:10≠0))
    linarith only [h2,mul_le_mul_of_nonneg_left b hs.le])
end Duo
end Activation.Scene
end OAI.NumberTheory.RFS
end
section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX
variable {s:AlphabetH} {G:Scale} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
def plug (f:Socket s):=post f 0
lemma Budget.Good.inPlug {x:Expr a} (hx:B.Good x) (f):B.Good ((OAI.NumberTheory.EllipticRank.Engine.Op.act (plug f) x)) :=
 hx.post f (by (exact Scale.mod_std _ _))
lemma Budget.Ok.inPlug (hg:B.Ok g) (f):B.Ok ((OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) g)) :=
 hg.post f (by (exact Scale.mod_std _ _))
@[simp] theorem zia (f i:Socket s) (d:(fixed ℝ)) :
  post f d*plug i=post (f.comp i) d:=by
 rw [plug,Op.post_mul_post,add_zero]
@[simp] theorem zhi (f i:Socket s) (d:(fixed ℝ)) :
  plug f*post i d=post (f.comp i) d:=by
 rw [plug,Op.post_mul_post,zero_add]
@[simp] theorem zhm (f i:Socket s):plug f*plug i=plug (f.comp i) :=
 zia _ _ _
@[simp] theorem zeI (f:Socket s) (x:Expr a) :
  (OAI.NumberTheory.EllipticRank.Engine.Op.act (peek f) ((OAI.NumberTheory.EllipticRank.Engine.Op.act (plug f) x)))=x:=by
 rw [plug,← Op.mul_act,Op.peek_post,Op.one_act]
lemma Expr.onPlug (x:Expr a) (f):((OAI.NumberTheory.EllipticRank.Engine.Op.act (plug f) x)).On f.range :=
 x.on_post _ _
lemma Guard.onPlug (g:Guard s) (f):((OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) g)).On f.range :=
 g.on_post _ _
namespace Market
variable (M)
def pay (g:Guard s) (_:B.Ok g):=M.cost g
lemma legal_pay:Legal M.pay:=M.legalCost
lemma inPlug (hg:B.Ok g) (f):M.cost ((OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) g))=M.cost g:=by
 simpa [plug,Guard.move] using M.move hg f (d:=0) (by (exact Scale.mod_std _ _))
open Transfer.Prog in
lemma BE {T:Probe} {g h:T->Guard s} (hg:Plot g) (hh:Plot h) :
  Plot (λi=>g i⊔h i) :=
 plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ T) hg) hh)
open Transfer.Prog in
lemma AP {T:Probe} {c:T->Claim s} (hc:Plot c) :
  Plot (λi=>({c i}:Guard s)) :=
 plot_read _ _ _ (plot_push _ _ (legal_auto _ T) hc)
open Transfer.Prog in
set_option maxHeartbeats 590000 in
lemma BP {T:Probe} {a:T->Target s} {w:∀ i,Sensor (a i)} {d:T->Hy ℝ} {x:∀ i,Expr (a i)}
  (ha:Plot a) (hw:Plot w) (hd:Plot d) (hx:Plot x) :
  Plot (λi=>see (w i) (d i) (x i)) :=
 Transfer.Prog.plot_read ((ρ:(_:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Target ρ.2)×Alphabet.Sensor ρ.1.2 ρ.2)×ℝ)×Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (λρ=>Alphabet.Claim ρ.1.1.1.1.2) (λρ=>{ target:=ρ.1.1.1.2,sensor:=ρ.1.1.2,offset:=ρ.1.2,expr:=ρ.2 }) (Transfer.Prog.plot_push ((_:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Target ρ.2)×Alphabet.Sensor ρ.1.2 ρ.2)×ℝ) (λρ=>Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (plot_push ((ρ:(ρ:(_:Unit)×Alphabet)×Alphabet.Target ρ.2)×Alphabet.Sensor ρ.1.2 ρ.2) (λρ=>ℝ) (plot_push ((ρ:(_:Unit)×Alphabet)×Alphabet.Target ρ.2) (λρ=>Alphabet.Sensor ρ.1.2 ρ.2) (plot_push ((_:Unit)×Alphabet) (λρ=>Alphabet.Target ρ.2) (legal_auto (Transfer.Prog.push Unit (λ _=>Alphabet) (fixed Alphabet) Transfer.Prog.empty s) T) ha) hw) hd) hx)
set_option maxHeartbeats 590000 in
lemma receipt (hg:B.Ok g) (hh:B.Ok h)
  (free:∀ c∈h, ∀ k,B.Ok k -> g<=k->M.cost (k ⊔ {c})<=M.cost k) :
  M.cost (g⊔h)=M.cost g:=by
 have e:=Pp (⊤ : Obs G) h hh.1 (law:=by
  refine legal_fun λ _ _ hv=>plot_fun λT r l _ => ?_
  exact ((M.legal_pay T).app (BE (legal_auto g T) (hv.reindex r))).app
   (plot_proof λi=>hg.sup (hh.down (l i))))
  (λr l=>M.pay (g⊔r) (hg.sup (hh.down l))) (by
   intro r l c m _
   unfold pay
   rw [← sup_assoc,vanish_top,sub_eq_zero]
   have k:=hg.sup (hh.down l)
   exact le_antisymm (free c m _ k le_sup_left)
    (M.mono (k.sup (hh.down (only_iff.mpr m))) le_sup_left))
 simpa [pay,sub_eq_zero] using e
lemma mix (hg:B.Ok g) (hh:B.Ok h) {f i:Socket s} (a:f.Apart i) :
  M.cost ((OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) g)⊔(OAI.NumberTheory.EllipticRank.Engine.Op.load ((plug i+plug f)) h))<=M.cost g+M.cost h:=by
 let u:Op s:=1+plug f*peek i
 have ef:u*plug f=plug f:=by
  refine Op.ext _ _ λ _ x => ?_
  simp [u,((x.onPlug f).mono a).peek_zero]
 have ei:u*plug i=plug i+plug f:=Op.ext _ _ λ _ x=>by simp [u]
 have ok:=(hg.inPlug f).sup (hh.inPlug i)
 have e:M.cost ((OAI.NumberTheory.EllipticRank.Engine.Op.load u _))<=_:=(M.shear ok a.symm (d:=0) (by (exact Scale.mod_std _ _)) le_rfl).1
 rw [Op.load_sup, <- Op.mul_load, <- Op.mul_load,ef,ei,
  M.separate (hg.inPlug _) (hh.inPlug _) (g.onPlug f) ((h.onPlug i).mono a.symm),
  M.inPlug hg,M.inPlug hh] at e
 exact e
lemma ssa (hg:B.Ok g) (hh:B.Ok h) (l:k<=g) (r:k<=h) :
  M.cost k+M.cost (g⊔h)<=M.cost g+M.cost h:=by
 obtain ⟨f,i,a⟩:∃ f i:Socket s,f.Apart i:=⟨_,_,LR⟩
 have hk:=hg.down l
 let u:=plug i+plug f
 let q:=(OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) g)⊔(OAI.NumberTheory.EllipticRank.Engine.Op.load u h)
 have ok:B.Ok q:=(hg.inPlug _).sup (hh.load u (λ _ _ hx=>by
  unfold u;rw [ Op.add_act]
  exact (hx.inPlug _).add (hx.inPlug _)))
 have free:M.cost (q⊔(OAI.NumberTheory.EllipticRank.Engine.Op.load (plug i) k))=M.cost q:=by
  apply M.receipt ok (hk.inPlug _)
  intro b m t ht lt
  obtain ⟨c,v,rfl⟩:=(plug i).mem_load.mp m
  have mix:u.run c∈t:=lt (mem_sup.mpr (.inr (u.run_mem (r v))))
  have pure:(plug f).run c∈t:=lt (mem_sup.mpr (.inl ((plug f).run_mem (l v))))
  obtain ⟨_,_,_,x,rfl⟩:=Claim.form c
  rw [Op.run_see] at mix pure ⊢
  simpa [u] using M.diff ht mix pure
 have cut_eq:cut f.range*u=plug f:=by
  refine Op.ext _ _ λ _ x => ?_
  simp [u,((x.onPlug i).mono a.symm).cut_zero,(x.onPlug f).cut_eq]
 have slice:(OAI.NumberTheory.EllipticRank.Engine.Op.load (cut f.range) q)=(OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) ((g⊔h))):=by
  unfold q
  rw [Op.load_sup,Op.load_sup,(g.onPlug f).cut_eq,← Op.mul_load,cut_eq]
 have e:=M.triangle (hk.inPlug i) ok ((k.onPlug i).mono a.symm)
 rw [sup_comm,free,slice,M.inPlug hk,M.inPlug (hg.sup hh)] at e
 exact e.trans (M.mix hg hh a)
def delta (g h:Guard s):=M.cost (g⊔h) - M.cost g
lemma shrink (hg:B.Ok g) (hh:B.Ok h) (l:k<=g) :
  M.delta g h<=M.delta k h:=by
 have e:=M.ssa hg ((hg.down l).sup hh) l le_sup_left
 rw [← sup_assoc,sup_eq_left.mpr l] at e
 unfold delta;linarith
lemma nonneg (hg:B.Ok g) (hh:B.Ok h):0<=M.delta g h :=
 sub_nonneg.mpr (M.mono (hg.sup hh) le_sup_left)
lemma chain (g h k:Guard s) :
  M.delta g (h⊔k)=M.delta g h+M.delta (g⊔h) k:=by
 unfold delta;rw [sup_assoc];ring
lemma Fz (hg:B.Ok g) (hh:B.Ok h) (l:k<=h) :
  M.delta g k<=M.delta g h :=
 sub_le_sub (M.mono (hg.sup hh) (sup_le_sup le_rfl l)) le_rfl
end Market
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX Classical
variable {s:AlphabetH} {G:Scale} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable {o:Obs G}
namespace Market
structure Knows (M:Market B) (o:Obs G) (g h:Guard s):Prop where
 left:B.Ok g
 right:B.Ok h
 bill:o.Vanish (M.delta g h)
namespace Knows
lemma approx (p:M.Knows o g h):o.Vanish (M.cost (g⊔h) - M.cost g) :=
 p.bill
lemma IT (p:M.Knows ⊤ g h):M.cost (g⊔h)=M.cost g :=
 sub_eq_zero.mp (vanish_top.mp p.approx)
lemma free (hg:B.Ok g) (hh:B.Ok h) (l:M.cost (g⊔h)<=M.cost g):M.Knows o g h :=
 ⟨hg,hh,by
  unfold delta
  rw [le_antisymm l (M.mono (hg.sup hh) le_sup_left),sub_self,o.vanish_iff,zero_div,Scale.R.val_zero]
  exact Much.zero_one _⟩
lemma of_le (hg:B.Ok g) (l:h<=g):M.Knows o g h :=
 free hg (hg.down l) (by rw [sup_eq_left.mpr l])
lemma refl (hg:B.Ok g):M.Knows o g g :=
 of_le hg le_rfl
lemma down (p:M.Knows o g h) (l:k<=h):M.Knows o g k :=
 ⟨p.left,p.right.down l,by
  exact Grow.trans_much (Grow.of_nonneg_le
   (show 0<=(M.delta g k).val from M.nonneg p.left (p.right.down l))
   (show (M.delta g k).val<=(M.delta g h).val from M.Fz p.left p.right l)) p.bill⟩
lemma fst (p:M.Knows o g (h⊔k)):M.Knows o g h:=p.down le_sup_left
lemma snd (p:M.Knows o g (h⊔k)):M.Knows o g k:=p.down le_sup_right
lemma up (p:M.Knows o g h) (hk:B.Ok k) (l:g<=k):M.Knows o k h :=
 ⟨hk,p.right,by
  exact Grow.trans_much (Grow.of_nonneg_le
   (show 0<=(M.delta k h).val from M.nonneg hk p.right)
   (show (M.delta k h).val<=(M.delta g h).val from M.shrink hk p.right l)) p.bill⟩
lemma zHo (p:M.Knows o g h) (q:M.Knows o (g⊔h) k):M.Knows o g (h⊔k) :=
 ⟨p.left,p.right.sup q.right,by rw [M.chain];exact Much.add p.bill q.bill⟩
lemma both (p:M.Knows o g h) (q:M.Knows o g k):M.Knows o g (h⊔k) :=
 p.zHo (q.up (p.left.sup p.right) le_sup_left)
lemma trans (p:M.Knows o g h) (q:M.Knows o h k):M.Knows o g k :=
 (p.zHo (q.up (p.left.sup p.right) le_sup_right)).snd
lemma TZ (hg:B.Ok g) (hh:B.Ok h)
  (p:∀ c∈h,M.Knows ⊤ g {c}):M.Knows o g h :=
 free hg hh (M.receipt hg hh λc m _ hk l=>((p c m).up hk l).IT.le).le
lemma reciprocal (p:M.Knows o g h) (q:M.Knows o h g) :
  o.Vanish (M.cost g - M.cost h):=by
 have b:=q.approx;rw [sup_comm] at b
 rw [show M.cost g - M.cost h =
   (M.cost (g⊔h) - M.cost h) + -(M.cost (g⊔h) - M.cost g) by abel]
 exact Much.add b (Much.negLeft p.approx)
end Knows
end Market
variable {I J:NSA.Obj}
@[simp] theorem zCp (F:(Arr I (HFinset J))):splice ⊥ F = ⊥ := by (refine (askSt (adB1 (adB1 (adB1 start J) I) F) _).use ?_;rintro ⟨⟨⟨_,J⟩,I⟩,F⟩);simp
@[simp] theorem zCu (F:(Arr I (HFinset J))) (i):splice {i} F=F i:=by (refine (askSt (adB1 (adB1 (adB1 (adB1 start J) I) i) F) _).use ?_;rintro ⟨⟨⟨⟨_,J⟩,I⟩,i⟩,F⟩);simp
@[simp] theorem Xo (F:(Arr I (HFinset J))) (r t) :
 splice (r⊔t) F=splice r F⊔splice t F:=by (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start J) I) r) t) F) _).use ?_;rintro ⟨⟨⟨⟨⟨_,J⟩,I⟩,r⟩,t⟩,F⟩);exact Finset.union_biUnion
lemma HQ {F:(Arr I (HFinset J))} {r t} (l:r<=t):splice r F <= splice t F :=
 sup_eq_right.mp (by rw [← Xo,sup_eq_right.mpr l])
lemma qM3 (F:(Arr I (HFinset J))) {i} {t:HFinset I} (m:i∈t):F i <= splice t F:=by
 rw [← zCu];exact HQ (only_iff.mpr m)
lemma qRP (o:Obs G) {t:HFinset I} (h:o.q.Light t):G.Light t :=
 ⟨by (exact Grow.expand Scale.Light.bound (Obs.q_mod o))⟩
namespace Market.Knows
set_option maxHeartbeats 590000 in
lemma batch (hg:B.Ok g) (t:HFinset I) (F:(Arr I (HFinset (claims s))))
   (ht:o.q.Light t) (p:∀ i∈t,M.Knows o g (F i)) :
   M.Knows o g (splice t F):=by
 have ok:=B.Oi t F (qRP o ht) (λi m=>(p i m).right)
 refine ⟨hg,ok,?_⟩
 have e:=Pp (law:=by classical exact λI_1=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>Plot.app (Plot.app (legal_pay M J_1) (Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Type 1)×Finset ρ.2)×Finset ρ.1.2) (λρ=>Finset ρ.1.1.2) (λρ=>ρ.1.2 ∪ ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Type 1)×Finset ρ.2) (λρ=>Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type 1) (λρ=>Finset ρ.2) (HFinset (claims s)) (Transfer.Prog.push PUnit.{1} (λρ=>Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) g) J_1) (Transfer.Prog.plot_read ((ρ:(ρ:(_:(_:PUnit.{1})×Type u_1)×Type 1)×Finset ρ.1.2)×(ρ.1.1.2->Finset ρ.1.2)) (λρ=>Finset ρ.1.1.2) (λρ=>Finset.biUnion ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:(_:PUnit.{1})×Type u_1)×Type 1)×Finset ρ.1.2) (λρ=>ρ.1.1.2->Finset ρ.1.2) (Transfer.Prog.plot_push ((_:(_:PUnit.{1})×Type u_1)×Type 1) (λρ=>Finset ρ.1.2) (legal_auto (Transfer.Prog.push ((_:PUnit.{1})×Type u_1) (λρ=>Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (λρ=>Type u_1) (GermKit.U.standard (Type u_1)) Transfer.Prog.empty I) (claims s)) J_1) (Plot.reindex ‹Plot x› r)) (legal_auto F J_1)))))) (plot_proof λi=>Budget.Ok.sup hg (Budget.Ok.down ok (HQ (x_1 i))))) o t ht
   (λr l=>M.pay (g⊔splice r F) (hg.sup (ok.down (HQ l)))) (by
    intro r l i m _
    unfold pay
    rw [Xo,zCu,← sup_assoc]
    exact ((p i m).up (hg.sup (ok.down (HQ l))) le_sup_left).approx)
 simpa [delta,pay] using e
lemma joinAll [o.q.Small I] (hg:B.Ok g) (F:(Arr I (HFinset (claims s))))
  (p:∀ i,M.Knows o g (F i)):M.Knows o g (gather F):=by
 have:=o.q.small_hFinite I
 rw [gather_splice]
 exact batch hg _ F inferInstance λi _=>p i
lemma inPlug (p:M.Knows o g h) (f):M.Knows o ((OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) g)) ((OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) h)):=by
 refine ⟨p.left.inPlug _,p.right.inPlug _,?_⟩
 unfold delta
 rw [← Op.load_sup,M.inPlug (p.left.sup p.right),M.inPlug p.left]
 exact p.approx
lemma move (p:M.Knows o g h) (f) {d} (md:G.Mod d) :
   M.Knows o (g.move f d) (h.move f d):=by
 refine ⟨p.left.move _ md,p.right.move _ md,?_⟩
 unfold delta
 rw [show _⊔_=(g⊔h).move f d by simp [Guard.move],
   M.move (p.left.sup p.right) _ md,M.move p.left _ md]
 exact p.approx
end Knows
end Market
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX
variable {s:AlphabetH} {G:Scale} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable {o:Obs G}
open Classical
variable {i j:Owner s} {D E:Board s}
def Board.area (D:Board s):Region s:=(by refine (imB1 (adB1 (adB1 start s) D) _).pick ?_;exact (λρ=>{x | x.owner∈ρ.2}))
def Owner.area (j:Owner s):Region s:=({j}:Board s).area
@[simp] theorem HG {x:Store s}:x∈D.area↔x.owner∈D:=by (refine (askSt (adB1 (adB1 (adB1 start s) D) x) _).use ?_;rintro ⟨⟨⟨_,s⟩,D⟩,x⟩);rfl
@[simp] theorem qVY {x:Store s}:x∈j.area↔x.owner=j:=by simp [Owner.area]
lemma Owner.zH (j:Owner s):j.socket.range ⊆ j.area:=by
 intro x m
 obtain ⟨i,rfl⟩:=j.socket.mem_range.mp m
 simp
lemma Board.G7 (l:D<=E):D.area ⊆ E.area :=
 λ _ m=>HG.mpr (l (HG.mp m))
lemma Owner.FZ (m:j∈D):j.area ⊆ D.area :=
 Board.G7 (only_iff.mpr m)
lemma Owner.zAE (m:j∈D):j.socket.range ⊆ D.area :=
 λ _ v=>FZ m (j.zH v)
lemma Board.oM (n:j∉D):D.area ⊆ j.areaᶜ :=
 λ _ v=>mem_compl.mpr λw=>n (qVY.mp w ▸ HG.mp v)
lemma Board.Sh (n:j∉D):D.area ⊆ j.socket.rangeᶜ :=
 λ _ v=>mem_compl.mpr λw=>mem_compl.mp (oM n v) (j.zH w)
lemma Owner.apart (n:i≠j):i.socket.Apart j.socket :=
 λ _ v=>Board.Sh (D:={i}) (by simp [Ne.symm n]) (i.zH v)
lemma Board.outside (D:Board s):∃ j:Owner s,j∉D:=by
 have:∃ j:Owner s,j.level=D.nextLevel:=by
  (refine (askSt (adB1 (adB1 start s) D) _).use ?_;rintro ⟨⟨_,s⟩,D⟩);exact ⟨⟨0,D.sup Alphabet.Owner.level+1,0,Sum.inl 0⟩,rfl⟩
 obtain ⟨j,h⟩:=this
 exact ⟨j,λm=>(Board.level_lt m).ne h⟩
lemma Board.fresh (D:Board s):∃ i:Socket s,D.area ⊆ i.rangeᶜ:=by
 obtain ⟨j,n⟩:=D.outside;exact ⟨_,Board.Sh n⟩
namespace Board
def qKS (s:AlphabetH):Arr (owners s) (HFinset (claims s)) :=
 (by refine (imB1 (adB1 start s) _).pick ?_;exact (λρ j=>Alphabet.Guard.move (Alphabet.tick j.time) j.time (Alphabet.Message.job (Function.invFun (Alphabet.messageCode ρ.2) j.handle) (Alphabet.Owner.socket (Alphabet.Owner.tick j (-j.time))))))
set_option maxHeartbeats 375000 in
lemma qKT (j:Owner s):qKS s j=Owner.job j:=by
 (refine (askSt (adB1 (adB1 start s) j) _).use ?_;rintro ⟨⟨_,s⟩,j⟩)
 rfl
def B2 (D:Board s):Guard s:=splice D (qKS s)
lemma Ph {c}:c∈D.B2 ↔ ∃ j∈D,c∈Owner.job j:=by
 simp only [B2,mem_splice,qKT]
@[simp] theorem qKV:(⊥ : Board s).B2 = ⊥ := zCp _
@[simp] theorem wU (j:Owner s):({j}:Board s).B2=j.job:=by
 apply HFinset.ext;simp [Ph]
@[simp] theorem qKZ (D E:Board s):(D⊔E).B2=D.B2⊔E.B2:=Xo ..
lemma NJ (l:D<=E):D.B2<=E.B2:=HQ l
lemma qMY (m:j∈D):j.job<=D.B2:=by
 rw [← wU];exact NJ (only_iff.mpr m)
def E4 (D:Board s) :=
 ∀ j:Owner s,j∈D->j.parents<=D
lemma Hx:E4 (⊥ : Board s):=by simp [E4]
lemma E4.sup (hD:D.E4) (hE:E.E4):(D⊔E).E4 :=
 λj m=>(mem_sup.mp m).elim (λv=>(hD j v).trans le_sup_left)
  (λv=>(hE j v).trans le_sup_right)
lemma qou {I:NSA.Obj} (t:HFinset I) (f:(Arr I (HFinset (owners s))))
  (h:∀ i∈t,E4 (f i)):E4 (splice t f):=by
 intro j m
 obtain ⟨k,v,w⟩:=mem_splice.mp m
 exact (h k v j w).trans (qM3 f v)
end Board
def Owner.cluster (j:Owner s):=j.parents⊔({j}:Board s)
lemma Owner.self (j:Owner s):j∈j.cluster:=by simp [cluster]
lemma Board.E4.sub (h:D.E4) (m:j∈D):j.cluster<=D :=
 sup_le (h _ m) (only_iff.mpr m)
lemma Owner.closed (h:j.parents.E4):j.cluster.E4:=by
 intro i m
 rcases mem_sup.mp m with v|v
 · exact (h _ v).trans le_sup_left
 · obtain rfl:i=j:=by simpa using v
   exact le_sup_left
def Owner.pB (j:Owner s):Guard s:=(OAI.NumberTheory.EllipticRank.Engine.Op.load (cut j.area) j.job)
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX
variable {s:AlphabetH} {G:Scale} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable {o:Obs G}
structure Card (B:Budget G s) (a:Target s) where
 g:Guard s
 x:Expr a
 ok:B.Ok g
 good:B.Good x
namespace Card
lemma ext {E F:Card B a} (h:E.g=F.g) (l:E.x=F.x):E=F:=by
 cases E;cases F;cases h;cases l;rfl
abbrev space:=(internalSpace Dyn.{1}).prod (internalSpace Dyn.{1})
instance:Law (Card B a) space:=Law.pull (λE=>(E.g,E.x))
instance:AllLegal (Card B a) :=
 ⟨λE I=>⟨legal_all E.g I,legal_all E.x I⟩⟩
lemma legal_mk:Legal (@Card.mk _ _ B):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λ _ bR2 bX2 bH2=>plot_fun λ _ bR3 bX3 bH3=>plot_fun λI bR4 good hgood => ?_;let a:=λj=>bX0 (bR1 (bR2 (bR3 (bR4 j))));have ha:Plot a:=((((bH0.reindex bR1).reindex bR2).reindex bR3).reindex bR4);let g:=λj=>bX1 (bR2 (bR3 (bR4 j)));have hg:Plot g:=(((bH1.reindex bR2).reindex bR3).reindex bR4);let x:=λj=>bX2 (bR3 (bR4 j));have hx:Plot x:=((bH2.reindex bR3).reindex bR4);let ok:=λj=>bX3 (bR4 j);have hok:Plot ok:=(bH3.reindex bR4)
 exact ⟨hg,hx⟩
lemma Ig:Legal (@Card.g _ _ B):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λI bR1 E h => ?_;exact h.1
lemma legal_x:Legal (@Card.x _ _ B):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λI bR1 E h => ?_;exact h.2
variable (E:Card B a)
def into (f:Socket s):Card B a :=
 ⟨(OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) E.g),(OAI.NumberTheory.EllipticRank.Engine.Op.act (plug f) E.x),E.ok.inPlug f,E.good.inPlug f⟩
lemma legal_into:Legal (@into _ _ B):=by unfold into;exact λI=>plot_fun λJ r x a=>plot_fun λJ_1 r x_1 a=>plot_fun λJ_2 r_1 x_2 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Transfer.Prog.plot_read ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Op ρ.2)×Finset (Alphabet.Claim ρ.1.2)) (λρ=>Alphabet.Guard ρ.1.1.2) (λρ=>Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Op ρ.2) (λ(ρ:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Op ρ.2)=>Finset (Alphabet.Claim ρ.1.2)) (Transfer.Prog.plot_push ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Op ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) (Transfer.Prog.plot_read ((_:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Socket ρ.2)×ℝ) (λ(ρ:(_:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Socket ρ.2)×ℝ)=>Alphabet.Op ρ.1.1.2) (λρ=>Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Socket ρ.2) (λρ=>ℝ) (Transfer.Prog.plot_push ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Socket ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) ‹Plot x_2›) (legal_auto 0 J_2)))) (Plot.app (Plot.app (Ig J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.reindex ‹Plot x_1› r_1))))) (Transfer.Prog.plot_read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×Alphabet.Op ρ.1.2)×Alphabet.Expr ρ.1.1.2 ρ.1.2) (λ(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×Alphabet.Op ρ.1.2)×Alphabet.Expr ρ.1.1.2 ρ.1.2)=>Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (λ(ρ:(ρ:(ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×Alphabet.Op ρ.1.2)×Alphabet.Expr ρ.1.1.2 ρ.1.2)=>(ρ.1.2 ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ:(ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target)×Alphabet.Op ρ.1.2) (λρ=>Alphabet.Expr ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Alphabet)×ρ.2.Target) (λρ=>Alphabet.Op ρ.1.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Alphabet) (λρ=>ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Transfer.Prog.plot_read ((_:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Socket ρ.2)×ℝ) (λρ=>Alphabet.Op ρ.1.1.2) (λρ=>Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Socket ρ.2) (λρ=>ℝ) (Transfer.Prog.plot_push ((_:PUnit.{1})×Alphabet) (λρ=>Alphabet.Socket ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (λρ=>Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_2) ‹Plot x_2›) (legal_auto 0 J_2)))) (Plot.app (Plot.app (legal_x J_2) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1)) (Plot.reindex ‹Plot x_1› r_1))))) (plot_proof λi=>(λ{s:AlphabetH} {G:Scale} {B:Budget G s} {a:Target s} (E:Card B a) (f:Socket s)=>Budget.Ok.inPlug E.ok f) (x_1 (ieval r_1 i)) (x_2 i))) (plot_proof λi=>(λ{s:AlphabetH} {G:Scale} {B:Budget G s} {a:Target s} (E:Card B a) (f:Socket s)=>Budget.Good.inPlug E.good f) (x_1 (ieval r_1 i)) (x_2 i))
def On (U:Region s):=E.g.On U/\E.x.On U
lemma wE (f):(E.into f).On f.range :=
 ⟨E.g.onPlug f,E.x.onPlug f⟩
@[simp] theorem rU (f i):(E.into f).into i=E.into (i.comp f):=by
 apply Card.ext
 · simp [into,← Op.mul_load]
 · simp [into,← Op.mul_act]
lemma On.mono {E:Card B a} {U V} (h:E.On U) (l:U ⊆ V):E.On V :=
 ⟨h.1.mono l,h.2.mono l⟩
lemma On.congr {E:Card B a} {U} (h:E.On U) {f i:Socket s}
  (e:∀ j∈U,f j=i j):E.into f=E.into i :=
 Card.ext (h.1.post_congr _ _ 0 e) (h.2.post_congr _ _ 0 e)
def lock (r:Sensor a) (y:Expr a):Guard s :=
 E.g ⊔ {see r 0 (E.x-y)}
def full (r:Sensor a):Guard s :=
 E.g ⊔ {see r 0 E.x}
set_option maxHeartbeats 390000 in
lemma legal_full:Legal (@full _ _ B):=by
 refine legal_fun λ _ _ ha=>plot_fun λ _ r E hE=>plot_fun λT q w hw => ?_
 have hg:=((Ig (B:=B) T).app ((ha.reindex r).reindex q)).app (hE.reindex q)
 have hx:=((legal_x (B:=B) T).app ((ha.reindex r).reindex q)).app (hE.reindex q)
 exact Market.BE hg (Market.AP
  (Market.BP ((ha.reindex r).reindex q) hw (legal_auto 0 T) hx))
lemma zhk (f r y):(OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) (E.lock r y))=(E.into f).lock r ((OAI.NumberTheory.EllipticRank.Engine.Op.act (plug f) y)):=by
 simp [lock,into]
lemma zhj (f r):(OAI.NumberTheory.EllipticRank.Engine.Op.load (plug f) (E.full r))=(E.into f).full r:=by simp [full,into]
variable {r:Sensor a}
lemma PG (hr:B.sense r) {y} (hy:B.Good y):B.Ok (E.lock r y) :=
 E.ok.sup (Budget.P4 hr (by (exact Scale.mod_std _ _)) (E.good.sub hy))
lemma vE (hr:B.sense r):B.Ok (E.full r) :=
 E.ok.sup (Budget.P4 hr (by (exact Scale.mod_std _ _)) E.good)
variable {E} {U:Region s}
lemma On.lock (h:E.On U) (r) {y:Expr a} (hy:y.On U) :
 (E.lock r y).On U:=by simp [Card.lock,h.1,h.2.sub hy]
lemma On.full (h:E.On U) (r):(E.full r).On U:=by simp [Card.full,h.1,h.2]
lemma On.Xy (h:E.On U) (r) {y:Expr a} (hy:y.On Uᶜ) :
  (OAI.NumberTheory.EllipticRank.Engine.Op.load (cut U) (E.lock r y))=E.full r:=by
 simp [Card.lock,Card.full,h.1.cut_eq,h.2.cut_eq,hy.cut_zero]
end Card
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX
variable {s:AlphabetH} {G:Scale} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable {o:Obs G}
variable {r:Sensor a} {x y:Expr a} {d:(fixed ℝ)}
lemma Budget.Ok.split (h:B.Ok {see r d x}) :
 B.sense r/\G.Mod d/\B.Good x:=by simpa using h
namespace Market.Knows
lemma good (p:M.Knows o g {see r d x}):B.Good x:=p.right.split.2.2
lemma sense (p:M.Knows o g {see r d x}):B.sense r:=p.right.split.1
lemma offset (p:M.Knows o g {see r d x}):G.Mod d:=p.right.split.2.1
lemma null (hg:B.Ok g) (hr:B.sense r) (md:G.Mod d) :
  M.Knows o g {see r d 0} :=
 free hg (Budget.P4 hr md B.good_zero) (M.null hg hr md)
lemma sub (p:M.Knows o g {see r d x}) (q:M.Knows o g {see r d y}) :
  M.Knows o g {see r d (x-y)} :=
 (p.both q).trans (.free (p.right.sup q.right)
  (Budget.P4 p.sense p.offset (p.good.sub q.good))
  (M.diff (p.right.sup q.right) (by simp) (by simp)))
lemma neg (p:M.Knows o g {see r d x}):M.Knows o g {see r d (-x)}:=by
 simpa using (null p.left p.sense p.offset).sub p
lemma add (p:M.Knows o g {see r d x}) (q:M.Knows o g {see r d y}) :
 M.Knows o g {see r d (x+y)}:=by simpa using p.sub q.neg
lemma earlier (p:M.Knows o g {see r d x}) {e} (me:G.Mod e) (l:e<=d) :
  M.Knows o g {see r e x} :=
 p.trans (.free p.right (Budget.P4 p.sense me p.good) (M.earlier p.right (by simp) me l))
lemma zLe (hk:B.Ok k) (md:G.Mod d) (l:0<=d) :
  M.Knows o (k.shift d) k:=by
 apply TZ (hk.shift md) hk
 intro c m
 obtain ⟨_,r,e,x,rfl⟩:=Claim.form c
 have i:see r (e+d) x∈k.shift d:=(k.mem_shift d).mpr ⟨_,m,by simp⟩
 exact (of_le (hk.shift md) (only_iff.mpr i)).earlier
  ((hk.down (only_iff.mpr m)).split.2.1) (by simpa)
end Market.Knows
def Stable (B:Budget G s) (u:Op s) :=
 ∀ ⦃a:Target s⦄ ⦃x:Expr a⦄, B.Good x->B.Good ((OAI.NumberTheory.EllipticRank.Engine.Op.act u x))
namespace Stable
variable {u v:Op s}
lemma load (su:Stable B u) (hg:B.Ok g):B.Ok ((OAI.NumberTheory.EllipticRank.Engine.Op.load u g)) :=
 hg.load _ λ _ _ hx=>su hx
lemma zero:Stable B 0:=by intro _ _ _;rw [Op.zero_act];exact B.good_zero
lemma sub (su:Stable B u) (sv:Stable B v):Stable B (u-v):=by
 intro _ _ hx;rw [Op.sub_act];exact (su hx).sub (sv hx)
lemma add (su:Stable B u) (sv:Stable B v):Stable B (u+v):=by
 intro _ _ hx;rw [Op.add_act];exact (su hx).add (sv hx)
lemma one:Stable B 1:=by intro _ _ hx;rw [Op.one_act];exact hx
lemma mul (su:Stable B u) (sv:Stable B v):Stable B (u*v):=by
 intro _ _ hx;rw [Op.mul_act];exact su (sv hx)
lemma post (f) (md:G.Mod d):Stable B (post f d):=λ _ _ hx=>hx.post _ md
lemma plug (f):Stable B (plug f):=λ _ _ hx=>hx.inPlug _
lemma peek (f):Stable B (peek f):=λ _ _ hx=>hx.peek _
end Stable
namespace Market.Knows
variable {u v:Op s}
lemma load_zero (hg:B.Ok g) (hh:B.Ok h) :
  M.Knows o g ((OAI.NumberTheory.EllipticRank.Engine.Op.load ((0:Op s)) h)):=by
 apply TZ hg (Stable.zero.load hh)
 intro _ i
 obtain ⟨c,m,rfl⟩:=Op.mem_load _ |>.mp i
 obtain ⟨_,_,_,_,rfl⟩:=Claim.form c
 obtain ⟨r,d,_⟩:=(hh.down (only_iff.mpr m)).split
 rw [Op.run_see,Op.zero_act]
 exact null hg r d
lemma load_sub (p:M.Knows o g ((OAI.NumberTheory.EllipticRank.Engine.Op.load u h))) (q:M.Knows o g ((OAI.NumberTheory.EllipticRank.Engine.Op.load v h)))
  (hh:B.Ok h) (su:Stable B u) (sv:Stable B v) :
  M.Knows o g ((OAI.NumberTheory.EllipticRank.Engine.Op.load ((u-v)) h)):=by
 apply (p.both q).trans
 have ok:=p.right.sup q.right
 apply TZ ok ((su.sub sv).load hh)
 intro _ i
 obtain ⟨c,m,rfl⟩:=Op.mem_load _ |>.mp i
 obtain ⟨_,_,_,_,rfl⟩:=Claim.form c
 have m₁:=u.run_mem m
 have m₂:=v.run_mem m
 rw [Op.run_see] at m₁ m₂ ⊢
 rw [Op.sub_act]
 exact (of_le ok ((only_iff.mpr m₁).trans le_sup_left)).sub
  (of_le ok ((only_iff.mpr m₂).trans le_sup_right))
lemma load_add (p:M.Knows o g ((OAI.NumberTheory.EllipticRank.Engine.Op.load u h))) (q:M.Knows o g ((OAI.NumberTheory.EllipticRank.Engine.Op.load v h)))
  (hh:B.Ok h) (su:Stable B u) (sv:Stable B v) :
  M.Knows o g ((OAI.NumberTheory.EllipticRank.Engine.Op.load ((u+v)) h)):=by
 simpa using p.load_sub ((load_zero p.left hh).load_sub q hh .zero sv) hh su (.sub .zero sv)
lemma close (p:M.Knows o g {see r d x}) (hd:G.Tiny d) :
  M.Knows o g {see r 0 x}:=by
 rcases le_total 0 d with l|l
 · exact p.earlier (by (exact Scale.mod_std _ _)) l
 apply p.trans
 have ok:=Budget.P4 p.sense (d:=0) (by (exact Scale.mod_std _ _)) p.good
 refine free p.right ok ?_
 rw [sup_comm,((refl (M:=M) ok).earlier p.offset l).IT]
 exact M.close p.sense hd p.good
end Knows
end Market
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX
variable {s:AlphabetH} {G:Scale} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable {o:Obs G}
variable {i j:Owner s} {D E:Board s}
namespace Market
structure Certified (M:Market B) (o:Obs G) (j:Owner s):Prop where
 closed:j.parents.E4
 lower (i:Owner s):i∈j.parents->i.level<j.level
 ok:B.Ok j.job
 place:j.job.On j.cluster.area
 fee:o.Vanish (M.delta j.parents.B2 j.job - M.cost j.pB)
structure Valid (M:Market B) (o:Obs G) (D:Board s):Prop where
 light:o.q.Light D
 closed:D.E4
 cert {j:Owner s}:j∈D->M.Certified o j
namespace Valid
lemma ok (p:M.Valid o D):B.Ok D.B2:=by
 apply B.Oi _ _ (qRP o p.light)
 intro j m
 rw [Board.qKT]
 exact (p.cert m).ok
lemma place (p:M.Valid o D):D.B2.On D.area:=by
 intro c m
 obtain ⟨j,v,w⟩:=Board.Ph.mp m
 exact ((p.cert v).place.mono (Board.G7 (p.closed.sub v))) c w
lemma bot:M.Valid o ⊥ := ⟨light_bot,Board.Hx,by simp⟩
lemma sup (p:M.Valid o D) (q:M.Valid o E):M.Valid o (D⊔E) :=
 ⟨light_sup p.light q.light,p.closed.sup q.closed,
  λ{_} m=>(mem_sup.mp m).elim (λv=>p.cert v) (λv=>q.cert v)⟩
lemma down (p:M.Valid o D) (closed:E.E4) (l:E<=D):M.Valid o E :=
 ⟨light_mono p.light l,closed,λ{_} m=>p.cert (l m)⟩
lemma extend (p:M.Valid o j.parents) (cj:M.Certified o j) :
   M.Valid o j.cluster:=by
 refine ⟨light_sup p.light inferInstance,Owner.closed p.closed, ?_⟩
 intro i m
 rcases mem_sup.mp m with v|v
 · exact p.cert v
 · obtain rfl:i=j:=by simpa using v
   exact cj
variable {I:NSA.Obj} (F:(Arr I (HFinset (owners s))))
lemma batch {t:HFinset I} (ht:o.q.Light t) (p:∀ i∈t,M.Valid o (F i)) :
  M.Valid o (splice t F):=by
 refine ⟨light_splice ht (λi m=>(p i m).light),
  Board.qou t F (λi m=>(p i m).closed), ?_⟩
 intro j m
 obtain ⟨k,v,w⟩:=mem_splice.mp m
 exact (p k v).cert w
lemma joinAll [o.q.Small I] (p:∀ i,M.Valid o (F i)):M.Valid o (gather F):=by
 have:=o.q.small_hFinite I
 rw [gather_splice];exact batch F inferInstance (λi _=>p i)
end Valid
end Market
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.Tropic
open OAI.NumberTheory.RankCircuits.Tropic.Steps
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX
variable {s:AlphabetH} {G:Scale} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable {o:Obs G}
def tilt (f:Socket s) (u:Op s):Op s:=1+u*peek f
lemma zH6 (f:Socket s) (u:Op s):tilt f u*plug f=plug f+u :=
 Op.ext _ _ λ _ _=>by simp [tilt]
lemma Stable.tilt {u:Op s} (su:Stable B u) (f):Stable B (tilt f u) :=
 .add .one (.mul su (.peek f))
lemma Stable.neg {u:Op s} (su:Stable B u):Stable B (-u):=by
 simpa using Stable.zero.sub su
lemma Expr.On.tilt {f:Socket s} {x:Expr a} (hx:x.On f.rangeᶜ) (u) :
 (OAI.NumberTheory.EllipticRank.Engine.Op.act (tilt f u) x)=x:=by simp [Engine.tilt,hx.peek_zero]
lemma Guard.On.tilt {f:Socket s} (hg:g.On f.rangeᶜ) (u) :
  (OAI.NumberTheory.EllipticRank.Engine.Op.load (tilt f u) g)=g :=
 (hg.congr (v:=1) (λ _ _ hx=>by rw [hx.tilt,Op.one_act])).trans (Op.one_load g)
private lemma Xp {f:Socket s} (u v:Op s)
  (l:∀ ⦃a:Target s⦄ (x:Expr a),((OAI.NumberTheory.EllipticRank.Engine.Op.act v x)).On f.rangeᶜ) :
  tilt f (u+v)=tilt f u*tilt f v:=by
 refine Op.ext _ _ λ _ x => ?_
 simp [tilt,(l ((OAI.NumberTheory.EllipticRank.Engine.Op.act (peek f) x))).peek_zero]
 abel
lemma Yp (f:Socket s):tilt f (0:Op s)=1 :=
 Op.ext _ _ λ _ x=>by simp [tilt]
namespace Market
structure Action (M:Market B) (U:Region s) (u:Op s):Prop where
 stable:Stable B u
 inside {a:Target s} (x:Expr a):((OAI.NumberTheory.EllipticRank.Engine.Op.act u x)).On U
 iso {f:Socket s} (l:U ⊆ f.rangeᶜ) {g} (hg:B.Ok g) :
  M.cost ((OAI.NumberTheory.EllipticRank.Engine.Op.load (tilt f u) g))=M.cost g
variable {U V:Region s} {u v:Op s}
namespace Action
lemma Ri (p:M.Action U u) (g:Guard s):((OAI.NumberTheory.EllipticRank.Engine.Op.load u g)).On U:=by
 intro _ i
 obtain ⟨c,_,rfl⟩:=u.mem_load.mp i
 obtain ⟨_,_,_,_,rfl⟩:=Claim.form c
 rw [Op.run_see,Guard.expr_see_on]
 exact p.inside _
lemma mono (p:M.Action U u) (l:U ⊆ V):M.Action V u :=
 ⟨p.stable,λ _=>(p.inside _).mono l,
  λm _ hg=>p.iso (λ _ a=>m (l a)) hg⟩
lemma zero:M.Action U 0 :=
 ⟨.zero,λ _=>by simp,by intros;rw [Yp,Op.one_load]⟩
lemma add (p:M.Action U u) (q:M.Action U v):M.Action U (u+v):=by
 refine ⟨p.stable.add q.stable,λx => ?_,?_⟩
 · rw [Op.add_act];exact (p.inside x).add (q.inside x)
 · intro f l z ok
   rw [Xp _ _ (λ _ x=>(q.inside x).mono l),Op.mul_load,
    p.iso l ((q.stable.tilt f).load ok),q.iso l ok]
lemma neg (p:M.Action U u):M.Action U (-u):=by
 have r {b:Target s} (x:Expr b):((OAI.NumberTheory.EllipticRank.Engine.Op.act ((-u)) x)).On U:=by rw [Op.neg_act];exact (p.inside x).neg
 refine ⟨p.stable.neg,r,?_⟩
 intro f l z ok
 rw [← p.iso l ((p.stable.neg.tilt f).load ok),← Op.mul_load,
  <- Xp _ _ (λ _ x=>(r x).mono l),add_neg_cancel,Yp,Op.one_load]
lemma sub (p:M.Action U u) (q:M.Action U v):M.Action U (u-v):=by
 rw [sub_eq_add_neg];exact p.add q.neg
lemma posted (i:Socket s) {d} (md:G.Mod d) (hd:0<=d) :
  M.Action i.range (post i d):=by
 refine ⟨.post i md,λx=>x.on_post i d,?_⟩
 intro f l z ok
 have a:f.Apart i:=flip_compl l
 refine le_antisymm (M.shear ok a md hd).1 ?_
 have e:=(M.shear ((((Stable.post i md).tilt f).load ok)) a md hd).2
 have t:1 - post i d*peek f=tilt f (-post i d) :=
  Op.ext _ _ λ _ _=>by simp [tilt,sub_eq_add_neg]
 rw [t,← Op.mul_load,← Xp _ _ (λ _ x=>(x.on_post i d).mono l),
  neg_add_cancel,Yp,Op.one_load] at e
 exact e
lemma plug (f:Socket s):M.Action f.range (plug f) :=
 posted _ (by (exact Scale.mod_std _ _)) le_rfl
end Action
namespace Knows
lemma cancel (p:M.Knows o (g⊔h) k)
  (a:g.On U) (b:h.On Uᶜ) (c:k.On U):M.Knows o g k:=by
 have hg:=p.left.down le_sup_left
 have hh:=p.left.down le_sup_right
 refine ⟨hg,p.right,?_⟩
 have z:=p.approx
 rw [sup_right_comm,M.separate (hg.sup p.right) hh (Guard.on_sup.mpr ⟨a,c⟩) b,
  M.separate hg hh a b,add_sub_add_right_eq_sub] at z
 exact z
lemma tilted (p:M.Knows o g h) {f:Socket s}
  (a:M.Action f.rangeᶜ u) :
  M.Knows o ((OAI.NumberTheory.EllipticRank.Engine.Op.load (tilt f u) g)) ((OAI.NumberTheory.EllipticRank.Engine.Op.load (tilt f u) h)):=by
 have l:f.rangeᶜ ⊆ f.rangeᶜ:=λ _=>id
 refine ⟨(a.stable.tilt f).load p.left,(a.stable.tilt f).load p.right,?_⟩
 unfold delta
 rw [← Op.load_sup,a.iso l (p.left.sup p.right),a.iso l p.left]
 exact p.approx
lemma act (p:M.Knows o g h) {f:Socket s}
  (a:M.Action f.rangeᶜ u):M.Knows o ((OAI.NumberTheory.EllipticRank.Engine.Op.load u g)) ((OAI.NumberTheory.EllipticRank.Engine.Op.load u h)):=by
 have ok:=(a.stable.load p.left).sup (p.left.inPlug f)
 have priv:=p.inPlug f
 have mix:=priv.tilted a
 rw [← Op.mul_load,← Op.mul_load,zH6] at mix
 have z:=((of_le ok le_sup_right).load_add (of_le ok le_sup_left)
  p.left (.plug f) a.stable).trans mix
 have d:=z.load_sub (priv.up ok le_sup_right) p.right (.add (.plug f) a.stable) (.plug f)
 rw [add_sub_cancel_left] at d
 exact d.cancel (a.Ri _) (by rw [compl_compl_region];exact g.onPlug _) (a.Ri _)
end Knows
end Market
end Engine
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX
variable {s:AlphabetH} {G:Scale} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable {o:Obs G}
variable {I:NSA.Obj.{0}} (z:(Arr I (exprs a)))
open NSA.Transfer NSA.Transfer.Prog NSA.Tiny Classical
private lemma oO {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S)
  {a:Target s} {A:∀ l:Γ,(S l).Target} (ha:Val ctx a A) :
  Val ctx (exprs a) (λl=>(S l).Expr (A l)) :=
 ⟨λh=>rep_readType _ _ _ _ (zm (zm zk (hs.get h)) (ha.get h))⟩
private lemma Te {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj} {J:Γ->Type _} (hi:Val C I J)
  {X:NSA.Obj} {Y:Γ->Type _} (hx:Val C X Y)
  {f:Arr I X} {F:∀ t,J t->Y t} (hf:Val C f F)
  {i:I} {j:∀ t,J t} (h:Val C i j) :
  Val C (ieval f i) (a:=Y) (λt=>F t (j t)) :=
 ⟨λg=>rep_ieval (hi.get g) (hx.get g) (hf.get g) (h.get g)⟩
private lemma Ue {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj} {J:Γ->Type _} (hi:Val C I J)
  {s:AlphabetH} {B:Γ->Alphabet} (hs:Val C s B)
  {a:Target s} {A:∀ t,(B t).Target} (ha:Val C a A)
  {S:HFinset I} {T:∀ t,Finset (J t)} (hp:Val C S T)
  {z:Arr I (exprs a)} {Z:∀ t,J t->(B t).Expr (A t)} (hz:Val C z Z) :
  Val C (Expr.sum S z) (λt => ∑ i∈T t,Z t i) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm (zm (zm (zm zk (hi.get h)) (hs.get h)) (ha.get h)) (hp.get h)) (hz.get h))⟩
private lemma qH3 {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj} {J:Γ->Type _} (hi:Val C I J)
  {S:HFinset I} {T:∀ t,Finset (J t)} (hS:Val C S T)
  {i:I} {j:∀ t,J t} (h:Val C i j) :
  Rel C (i∈S) (λt=>j t∈T t) :=
 ⟨λg=>HFinset.rep_mem (hi.get g) (hS.get g) (h.get g)⟩
private lemma qH1 {Γ:Type*} {C:Context Γ} {I:NSA.Obj} {A:NSA.Obj} {i:Γ->Type _} {a:Γ->Type _}
  (h:Val C I i) (v:Val C A a):Val C (NSA.Arr I A) (λt=>i t->a t) :=
 ⟨λs=>NSA.rep_arr (h.get s) (v.get s)⟩
private lemma qH5 {Γ:Type*} {ctx:Context Γ}
  {s:AlphabetH} {S:∀ l:Γ,Alphabet} (hs:Val ctx s S) :
  Val ctx (targets s) (λl=>(S l).Target) :=
 ⟨λh=>rep_readType _ _ _ _ (zm zk (hs.get h))⟩
private lemma qWg {Γ:Type*} {C:Context Γ}
  {I:NSA.Obj} {J:Γ->Type _} (hi:Val C I J)
  {S:HFinset I} {T:∀ t,Finset (J t)} (hS:Val C S T)
  {i:I} {j:∀ t,J t} (h:Val C i j) :
  Val C ({i}⊔S) (λt=>({j t}:Finset (J t)) ∪ T t) :=
 ⟨λg=>rep_read _ _ _ _ _ _ _ (zm (zm (zm zk (hi.get g)) (HFinset.rep_sing (hi.get g) (h.get g))) (hS.get g))⟩
private lemma qd9 {Γ:Type*} {C:Context Γ}
  {s:AlphabetH} {B:Γ->Alphabet} (hs:Val C s B)
  {a:Target s} {A:∀ t,(B t).Target} (ha:Val C a A)
  {x y:Expr a} {X Y:∀ t,(B t).Expr (A t)} (hx:Val C x X) (hy:Val C y Y) :
  Val C (x+y) (λt=>X t+Y t) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm (zm (zm zk (hs.get h)) (ha.get h)) (hx.get h)) (hy.get h))⟩
private lemma zeroIR {Γ:Type*} {C:Context Γ}
  {s:AlphabetH} {B:Γ->Alphabet} (hs:Val C s B)
  {a:Target s} {A:∀ t,(B t).Target} (ha:Val C a A) :
  Val C (0:Expr a) (λt=>(0:(B t).Expr (A t))) :=
 ⟨λh=>rep_read _ _ _ _ _ _ _ (zm (zm zk (hs.get h)) (ha.get h))⟩
private lemma zE6 {J:Type} [DecidableEq J] {s:Alphabet} {a:s.Target} (t:Finset J)
 (i:J) (z:J->s.Expr a) (n:i∉t) :
 (∑ j∈({i} ∪ t),z j)=z i + ∑ j∈t,z j:=by simp [n]
private lemma zE5 {J:Type} {s:Alphabet} {a:s.Target} (z:J->s.Expr a) :
 (∑ j∈(∅ : Finset J),z j)=0:=Finset.sum_empty
@[simp] theorem Expr.zFb:sum ⊥ z=0:=by (refine (askSt (adB1 (adB1 (adB1 (adB1 start s) a) I) z) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,a⟩,I⟩,z⟩);exact zE5 (a:=a) z
lemma Expr.sum_insert (t:HFinset I) (i) (n:i∉t) :
  sum (t ⊔ {i}) z=z i+sum t z:=by
 classical
 rw [sup_comm]
 revert n
 refine (ask (extend (extend (extend (extend (extend (extend start s constV) a (qH5 here)) I constV)
  t (typeV (pushV emptyV here))) i here1)
  z (by apply qH1;exact here2;apply oO;exact prev (prev here2);exact prev here2)) _ ⟨_,by
  apply impV
  apply negV
  apply qH3
  exact prev (here2)
  exact here2
  exact here1
  apply eqV
  apply Ue
  exact prev (here2)
  exact prev (prev (prev (here2)))
  exact prev (prev (here2))
  apply qWg
  exact prev (here2)
  exact here2
  exact here1
  exact here
  apply qd9
  exact prev (prev (prev (here2)))
  exact prev (prev (here2))
  apply Te
  exact prev (here2)
  apply oO
  exact prev (prev (prev (here2)))
  exact prev (prev (here2))
  exact here
  exact here1
  apply Ue
  exact prev (here2)
  exact prev (prev (prev (here2)))
  exact prev (prev (here2))
  exact here2
  exact here⟩).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,s⟩,a⟩,I⟩,t⟩,i⟩,z⟩ n
 exact zE6 (s:=s) (a:=a) t i z n
lemma Expr.sum_single (t:HFinset I) (i) (m:i∈t) (h:∀ j,j≠i->z j=0) :
  sum t z=z i:=by
 revert m h
 refine (ask (extend (extend (extend (extend (extend (extend start s constV) a (qH5 here)) I constV)
  t (typeV (pushV emptyV here))) i here1)
  z (by apply qH1;exact here2;apply oO;exact prev (prev here2);exact prev here2)) _ ⟨_,by
  apply impV
  apply qH3
  exact prev (here2)
  exact here2
  exact here1
  apply impV
  apply everyV
  case h=>exact prev here2
  intro
  apply impV
  apply negV
  apply eqV
  exact here
  exact here2
  apply eqV
  apply Te
  exact prev (prev (here2))
  apply oO
  exact prev (prev (prev (prev (here2))))
  exact prev (prev (prev (here2)))
  exact here1
  exact here
  apply zeroIR
  exact prev (prev (prev (prev (here2))))
  exact prev (prev (prev (here2)))
  apply eqV
  apply Ue
  exact prev (here2)
  exact prev (prev (prev (here2)))
  exact prev (prev (here2))
  exact here2
  exact here
  apply Te
  exact prev (here2)
  apply oO
  exact prev (prev (prev (here2)))
  exact prev (prev (here2))
  exact here
  exact here1⟩).use ?_
 rintro ⟨⟨⟨⟨⟨⟨_,s⟩,a⟩,I⟩,t⟩,i⟩,z⟩ m h
 exact Finset.sum_eq_single_of_mem _ m λj _=>h j
namespace Market.Knows
variable {r:Sensor a} {x y:Expr a} {d:(fixed ℝ)}
lemma cost_add (p:M.Knows o g {see r d x}) (hy:B.Good y) :
   o.Vanish (M.cost (g ⊔ {see r d (x+y)}) - M.cost (g ⊔ {see r d y})):=by
 have l:=p.left.sup (Budget.P4 p.sense p.offset (p.good.add hy))
 have r:=p.left.sup (Budget.P4 p.sense p.offset hy)
 apply reciprocal
 · refine (of_le l le_sup_left).both ?_
   simpa using (of_le l le_sup_right).sub (p.up l le_sup_left)
 · exact (of_le r le_sup_left).both ((p.up r le_sup_left).add (of_le r le_sup_right))
set_option maxHeartbeats 590000 in
lemma sum [o.q.Small I] (hg:B.Ok g) (hr:B.sense r) (md:G.Mod d)
  (t:HFinset I) (p:∀ i,M.Knows o g {see r d (z i)}) :
  M.Knows o g {see r d (Expr.sum t z)}:=by
 have:=o.small I
 have good (s):=B.good_sum s z (λi=>(p i).good)
 have ok (s):=Budget.P4 hr md (good s)
 refine ⟨hg,ok t,?_⟩
 have e:=Pp o t inferInstance (law:=by
  refine legal_fun λ _ x hv=>plot_fun λT u _ _ => ?_
  have hx:Plot (λi=>Expr.sum (x (u i)) z) :=
   Transfer.Prog.plot_read ((ρ:(ρ:(ρ:(_:(_:PUnit.{1})×Type)×Alphabet)×Alphabet.Target ρ.2)×Finset ρ.1.1.2)×(ρ.1.1.1.2->Alphabet.Expr ρ.1.1.2 ρ.1.2)) (λρ=>Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (λρ => ∑ i∈ρ.1.2,ρ.2 i) (Transfer.Prog.plot_push ((ρ:(ρ:(_:(_:PUnit.{1})×Type)×Alphabet)×Alphabet.Target ρ.2)×Finset ρ.1.1.2) (λρ=>ρ.1.1.1.2->Alphabet.Expr ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push ((ρ:(_:(_:PUnit.{1})×Type)×Alphabet)×Alphabet.Target ρ.2) (λρ=>Finset ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_:(_:PUnit.{1})×Type)×Alphabet) (λρ=>Alphabet.Target ρ.2) (targets s) (Transfer.Prog.push ((_:PUnit.{1})×Type) (λρ=>Alphabet) (fixed Alphabet) (Transfer.Prog.push PUnit.{1} (λρ=>Type) (GermKit.U.standard Type) Transfer.Prog.empty I) s) a) T) (hv.reindex u)) (legal_auto z T))
  exact ((M.legal_pay T).app (BE (legal_auto g T)
   (AP (BP (legal_auto a T) (legal_auto r T) (legal_auto d T) hx)))).app
   (plot_proof λi=>hg.sup (ok _)))
  (λs _=>M.pay (g ⊔ {see r d (Expr.sum s z)}) (hg.sup (ok s))) (by
   intro s _ i _ n
   unfold pay
   rw [Expr.sum_insert _ _ _ n]
   exact (p i).cost_add (good s))
 unfold pay at e
 rw [Expr.zFb,(null hg hr md).IT] at e
 exact e
end Knows
end Market
end Engine
end EllipticRank
end NumberTheory
end OAI
open OAI.NumberTheory.RankCircuits.NSA
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
open HX
variable {s:AlphabetH} {G:Scale} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable {o:Obs G}
variable {i j:Owner s} {D E:Board s}
variable {U:Region s}
open Classical NSA.Transfer NSA.Transfer.Prog NSA.Pin21
private def zoP (s:AlphabetH):Arr (regions s) (IPred (owners s)) :=   (by refine (imB1 (adB1 start s) _).pick ?_;exact λρ U j =>     ∀ D:Finset (Alphabet.Owner ρ.2),       (∀ k∈D, ∀ v,v∈Finset.image (λl=>Alphabet.Owner.tick l k.time)         (Function.invFun (Alphabet.messageCode ρ.2) k.handle).parents->v∈D) ->       (∀ x,x∈U->x.owner∈D)->j∈D)
def Region.JG (U:Region s):IPred (owners s) :=
 zoP s U
set_option maxHeartbeats 560000 in
lemma Region.eV :
    j∈U.JG ↔ ∀ D:Board s,D.E4->U ⊆ D.area->j∈D:=by
  have hh (D:Board s):D.E4 ↔
      Transfer.Prog.readProp ((ρ:(_:Unit)×Alphabet)×Finset (Alphabet.Owner ρ.2))
        (λρ=>∀ k∈ρ.2, ∀ v,v∈Finset.image (λl=>Alphabet.Owner.tick l k.time)
          (Function.invFun (Alphabet.messageCode ρ.1.2) k.handle).parents->v∈ρ.2)
        (Transfer.Prog.push ((_:Unit)×Alphabet) (λρ=>Finset (Alphabet.Owner ρ.2)) (HFinset (owners s))
          (Transfer.Prog.push Unit (λ _=>Alphabet) (fixed Alphabet) Transfer.Prog.empty s) D):=by
    let pp (ρ:(u:(v:(_:Unit)×Alphabet)×Finset (Alphabet.Owner v.2))×Alphabet.Owner u.1.2) :=
      ρ.2∈ρ.1.2 -> ∀ v,v∈Finset.image (λl=>Alphabet.Owner.tick l ρ.2.time) (Function.invFun (Alphabet.messageCode ρ.1.1.2) ρ.2.handle).parents->v∈ρ.1.2
    refine (askSt (adB1 (adB1 start s) D) _ ⟨_,by
     apply iffV
     refine everyV (q:=pp) (typeV (pushV emptyV here1)) ?_
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelB1)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply stepReader | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply stepTruth | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [imB1,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (unfold pp;rfl)
     all_goals try (solve | exact here1 | exact here2 | exact prev here | exact prev (prev here) | exact prev (prev (prev here)) | exact prev (prev (prev (prev here))))
     all_goals try rfl⟩).use ?_
    rintro ⟨⟨_,s⟩,D⟩;rfl
  simp only [hh]
  (refine (askSt (adB1 (adB1 (adB1 start s) U) j) _).use ?_;rintro ⟨⟨⟨_,s⟩,U⟩,j⟩);rfl
def Owner.collect (p:IPred (owners s)):Board s :=
  (by refine (imB1 (adB1 (adB1 start s) p) _).pick ?_;exact (λρ=>if h:Set.Finite {j | ρ.2 j} then Set.Finite.toFinset h else ∅))
def Region.home (U:Region s):=Owner.collect U.JG
set_option maxHeartbeats 410000 in
lemma Region.spec (p:M.Valid o D) (h:U ⊆ D.area) :
    M.Valid o U.home/\U ⊆ U.home.area:=by
  have l (j) (v:j∈U.JG):=Region.eV.mp v D p.closed h
  have m (j:Owner s):j∈U.home↔j∈U.JG:=by
    generalize e:U.JG=P at l
    unfold home
    rw [e]
    (revert l;refine (askSt (adB1 (adB1 (adB1 (adB1 start s) P) D) j) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,P⟩,D⟩,j⟩ l)
    have:Set.Finite {j | P j}:=D.finite_toSet.subset (λ _ v=>l _ v)
    rw [dite_eq_left this,Set.Finite.mem_toFinset]
    rfl
  refine ⟨p.down ?_ (λj v=>l j ((m j).mp v)), ?_⟩
  · intro j hj i hi
    refine (m i).mpr (Region.eV.mpr (λE c e => ?_))
    exact c j (Region.eV.mp ((m j).mp hj) E c e) hi
  · exact λx v=>HG.mpr ((m _).mpr (Region.eV.mpr
      λ _ _ a=>HG.mp (a v)))
def Expr.footprint (x:Expr a):Region s :=
  (by refine (imB1 (adB1 (adB1 (adB1 start s) a) x) _).pick ?_;exact (λρ=>{i | ∃ k t,DFunLike.coe ρ.2 { tag:=k,time:=t,store:=i }≠0}))
lemma Expr.footprint_sub {x:Expr a}:x.footprint ⊆ U↔x.On U:=by
 (refine (askSt (adB1 (adB1 (adB1 (adB1 start s) a) x) U) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,a⟩,x⟩,U⟩)
 constructor
 · intro h k t i n
   by_contra v;exact n (h i ⟨k,t,v⟩)
 · rintro h i ⟨k,t,v⟩
   by_contra n;exact v (h k t i n)
def Guard.footprint (g:Guard s):Region s :=
  (by refine (imB1 (adB1 (adB1 start s) g) _).pick ?_;exact (λρ=>{i | ∃ c∈ρ.2, ∃ k t,DFunLike.coe c.expr { tag:=k,time:=t,store:=i }≠0}))
lemma Guard.footprint_sub:g.footprint ⊆ U↔g.On U:=by
 (refine (askSt (adB1 (adB1 (adB1 start s) g) U) _).use ?_;rintro ⟨⟨⟨_,s⟩,g⟩,U⟩)
 constructor
 · intro h c m k t i n
   by_contra v;exact n (h i ⟨c,m,k,t,v⟩)
 · rintro h i ⟨c,m,k,t,v⟩
   by_contra n;exact v (h c m k t i n)
def Expr.home (x:Expr a):=x.footprint.home
def Guard.home (g:Guard s):=g.footprint.home
lemma qPz:Legal (@Region.JG s):=by
 unfold Region.JG
 exact legal_ieval_const (zoP s)
end Engine
end EllipticRank
end NumberTheory
end OAI
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Rep-> XB,NSA.Obj-> SB,NSA.Pin21.extend-> GB,NSA.fixed-> ND,NSA.Legal-> LD,NSA.Plot-> AD,NSA.Scale-> TD,NSA.Testable-> ZF,NSA.Pin21.prev-> KF,NSA.Pin21.here-> UF
namespace OAI.NumberTheory
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX
variable {s:AlphabetH} {G:TD} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable{o:Obs G}
namespace Market
variable(M)
def width (r:Sensor a) (E:Card B a) :=
 M.cost (E.full r) - M.cost E.g
def cross (r:Sensor a) (E F:Card B a) :=
 M.cost (E.g⊔F.lock r E.x)
def toll (r:Sensor a) (E F:Card B a) :=
 M.cross r (E.into (L s)) (F.into (R s)) - M.cost E.g - M.cost (F.full r)
variable{r:Sensor a}
lemma ie (hr:B.sense r) (E:Card B a) (i):
  M.cost ((E.into i).full r)=M.cost (E.full r):=by
 rw[← Card.zhj,M.inPlug (E.vE hr)]
lemma Ly (hr:B.sense r) (E F:Card B a) (i):
  M.cross r (E.into i) (F.into i)=M.cross r E F:=by
 unfold cross
 rw [← M.inPlug (E.ok.sup (F.PG hr E.good)) i,Op.load_sup,F.zhk]
 rfl
lemma WQ (hr:B.sense r) (E F:Card B a) {f i:Socket s} (a:f.Apart i):
  M.toll r E F=M.cross r (E.into f) (F.into i) - M.cost E.g - M.cost (F.full r):=by
 obtain ⟨k,rfl,rfl⟩:=from_pair a
 rw[← Card.rU,← Card.rU,M.Ly hr];rfl
lemma fY (hr:B.sense r) (E F:Card B a) {i:Socket s} (u:E.On i.rangeᶜ):
  M.toll r E F=M.delta E.g ((F.into i).lock r E.x) - M.cost (F.full r):=by
 obtain ⟨k,rk,lk⟩:=socket_split i
 unfold toll
 rw [← u.congr lk,← rk,← Card.rU,M.Ly hr]
 rfl
lemma toll_nonneg (hr:B.sense r) (E F:Card B a):0<=M.toll r E F:=by
 obtain ⟨f,i,a⟩:∃ f i:Socket s,f.Apart i:=⟨_,_,LR⟩
 rw [M.WQ hr _ _ a]
 have out:=(E.wE f).mono a
 have h:=M.triangle (E.into f).ok ((F.into i).PG hr (E.into f).good) out.1
 rw [(F.wE i).Xy r out.2,M.ie hr,
  show M.cost (E.into f).g=_ from M.inPlug E.ok f] at h
 unfold cross;linarith
lemma cross_comm (hr:B.sense r) (E F:Card B a):
  M.cross r E F=M.cross r F E:=by
 have dir (E F:Card B a):
   M.Knows ⊤ (E.g⊔F.lock r E.x) (F.g⊔E.lock r F.x):=by
  have p:=Knows.refl (M:=M) (o:=⊤) (E.ok.sup (F.PG hr E.good))
  refine p.snd.fst.both (p.fst.both ?_)
  simpa using p.snd.snd.neg
 exact sub_eq_zero.mp (vanish_top.mp ((dir E F).reciprocal (dir F E)))
lemma skew (hr:B.sense r) (E F:Card B a):
  M.toll r E F - M.toll r F E=M.width r E - M.width r F:=by
 rw [M.WQ hr E F LR,M.WQ hr F E LR.symm,M.cross_comm hr]
 unfold width;ring
lemma zIY (hr:B.sense r) (E F:Card B a) (f):
  M.toll r (E.into f) F=M.toll r E F:=by
 have apart:((L s).comp f).Apart (R s):=by
  intro x m
  obtain ⟨y,rfl⟩:=Socket.mem_range _ |>.mp m
  rw [Socket.comp_apply];exact LR ((L s).mem _)
 rw [M.WQ hr _ _ LR,M.WQ hr _ _ apart,Card.rU,
  show M.cost (E.into f).g=_ from M.inPlug E.ok f]
lemma zI3 (hr:B.sense r) {E E':Card B a} (p:M.Knows o E.g E'.g)
  (hx:E.x=E'.x) (F:Card B a) (z:o.Vanish (M.toll r E' F)):
  o.Vanish (M.toll r E F):=by
 let q:=(F.into (R s)).lock r ((EllipticRank.Engine.Op.act (plug (L s)) E'.x))
 have ok:B.Ok q:=(F.into _).PG hr (E'.good.inPlug _)
 let A:=(EllipticRank.Engine.Op.load (plug (L s)) E.g)
 let B':=(EllipticRank.Engine.Op.load (plug (L s)) E'.g)
 have k:M.Knows o A B':=p.inPlug _
 have l:M.toll r E F<=M.toll r E' F+M.delta A B':=by
  unfold toll cross
  rw [← M.inPlug E.ok (L s),← M.inPlug E'.ok (L s),
   show (E.into (L s)).x=(E'.into (L s)).x by simp [Card.into,hx]]
  change M.delta A q - _<=M.delta B' q - _+M.delta A B'
  have d:=M.Fz k.left (k.right.sup ok) le_sup_right
  rw [M.chain] at d
  linarith [M.shrink (k.left.sup k.right) ok le_sup_right]
 have w:o.Vanish (M.toll r E' F+M.delta A B'):=Much.add z k.bill
 exact Grow.trans_much (M4 (show 0<=(M.toll r E F).val from M.toll_nonneg hr E F)
  (show(M.toll r E F).val<=(M.toll r E' F+M.delta A B').val from l)) w
end EllipticRank.Engine.Market
open RankCircuits.NSA.Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX IPred Classical
variable{I:SB}{G:TD}
private def BB {M:Type*} (t:Finset M) (q: ↥t->Prop) :=
 Finset.filter (λj=>∃ h:j∈t,q ⟨j,h⟩) t
private lemma zew {M:Type*} (t:Finset M):
 BB t (λ _=>False) = ∅ :=by ext;simp[BB]
private lemma zev {M:Type*} (t:Finset M):
 BB t (λ _=>True)=t:=by ext;simp[BB]
private lemma zeA {M:Type*} (t:Finset M) (q: ↥t->Prop) (i: ↥t)
  (h:¬q i):i.val∈t/\i.val∉BB t q ∧
   BB t (λk=>k=i\/q k) =
   BB t q ⊔ {i.val}:=by
 unfold BB
 refine ⟨i.2,by simpa [i.2] using h, ?_⟩
 ext j
 by_cases m:j=i.val
 · simp [m,i.2]
 ·simp[Subtype.ext_iff,m]
set_option maxHeartbeats 495000 in
private def zep {α:Type*} (t:Finset α) (lvl:α->ℕ) (y x: ↥t):Prop :=
 let:LinearOrder ↥t:=WellOrderingRel.isWellOrder.linearOrder
 toLex (lvl x.1,x)<toLex (lvl y.1,y)
private lemma JV {α:Type*} (t:Finset α) (lvl:α->ℕ):
  let p:=zep t lvl
  (∀ i, ¬ p i i) ∧
  (∀ i j k,p j i->p k j->p k i) ∧
  (∀ i j, ¬ p j i -> ¬ p i j->i=j) ∧
  (∀ i j,lvl i.1<lvl j.1->p j i):=by
 let:LinearOrder ↥t:=WellOrderingRel.isWellOrder.linearOrder
 let f (x: ↥t):=toLex (lvl x.1,x)
 exact ⟨λ _=>lt_irrefl _,λ _ _ _=>lt_trans,
  λx y a b=>HY (λz=>(ofLex z).2)
   (UJ (le_of_not_gt b) (le_of_not_gt a)),
  λ _ _ h=>Prod.Lex.left _ _ h⟩
private def zex (t:HFinset I) (lvl:Arr I (ND ℕ)):
  Arr (ISub (HFinset.pred t)) (IPred (ISub (HFinset.pred t))):=by
 refine (imB1 (adB1 (adB1 (adB1 start I) t) lvl) _).pick ?_
 exact λρ=>zep ρ.1.2 ρ.2
set_option maxHeartbeats 464000 in
private lemma zez (o:Obs G) (t:HFinset I) (ht:o.q.Light t)
   (lvl:Arr I (ND ℕ))
   (μ:(r:HFinset I) -> r<=t->G.R)
   (step:∀ r (l:r<=t) i (mi:i∈t) (_:i∉r)
    (_:∀ j∈t,lvl j<lvl i->j∈r)
    (_:∀ j∈r,lvl j<=lvl i),
    o.Vanish (μ (r ⊔ {i}) (sup_le l (only_iff.mpr mi)) - μ r l))
   (law:LD μ:=by assumption):o.Vanish (μ t AY - μ ⊥ bot_le):=by
 let J:=ISub (HFinset.pred t)
 have:G.Small J:=o.small J
 let p:Arr J (IPred J):=zex t lvl
 have ir (i:J):i∉p i:=by
   unfold p
   unfold J at *
   refine (askSt (adB1 (adB1 (adB1 (adB1 start I) t) lvl) i) _).use ?_
   rintro ⟨⟨⟨⟨_,I⟩,t⟩,lvl⟩,i⟩
   exact (JV t lvl).1 i
 have tr (i j k:J):i∈p j->j∈p k->i∈p k:=by
   unfold p
   unfold J at *
   refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start I) t) lvl) i) j) k) _).use ?_
   rintro ⟨⟨⟨⟨⟨⟨_,I⟩,t⟩,lvl⟩,i⟩,j⟩,k⟩
   exact (JV t lvl).2.1 i j k
 have tot (i j:J):i∉p j->j∉p i->i=j:=by
   unfold p
   unfold J at *
   refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start I) t) lvl) i) j) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,I⟩,t⟩,lvl⟩,i⟩,j⟩
   exact (JV t lvl).2.2.1 i j
 have lo (i j:J):lvl (ival i)<lvl (ival j)->i∈p j:=by
   unfold p
   unfold J at *
   refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start I) t) lvl) i) j) _).use ?_
   rintro ⟨⟨⟨⟨⟨_,I⟩,t⟩,lvl⟩,i⟩,j⟩
   exact (JV t lvl).2.2.2 i j
 have emp:portion t emptyP = ⊥ := by (refine (askSt (adB1 (adB1 start I) t) _).use ?_;rintro ⟨⟨_,I⟩,t⟩);exact zew t
 have full:portion t fullP=t:=by (refine (askSt (adB1 (adB1 start I) t) _).use ?_;rintro ⟨⟨_,I⟩,t⟩);exact zev t
 let f (q:IPred J):=μ (portion t q) (XG ..)
 have:LD f:=by unfold f;exact λI_1=>A4 λJ_1 r x a=>B1 (B1 (law J_1) (M1 _ _ _ (X1 _ _ (C4 (Transfer.Prog.push ((_:PUnit.{1})×Type _) (λρ=>Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (λρ=>Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) t) J_1) ‹AD x›))) (E5 λi=>XG t (x i))
 have bills (i:J):o.Vanish (f (plus i (p i)) - f (p i)):=by
   let r:=portion t (p i)
   have E:ival i∈t/\ival i∉r ∧
     portion t (plus i (p i))=r ⊔ {ival i}:=by
    unfold r
    unfold J at *
    have hi:=ir i
    generalize p i=q at hi ⊢
    (revert hi;refine (askSt (adB1 (adB1 (adB1 (adB1 start I) t) q) i) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,t⟩,q⟩,i⟩ hi)
    exact zeA t q i hi
   obtain ⟨mi,n,e⟩:=E
   have mem (j:J):ival j∈r↔j∈p i:=by
    unfold r
    generalize p i=q
    unfold J at *
    (refine (askSt (adB1 (adB1 (adB1 (adB1 start I) t) q) j) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,t⟩,q⟩,j⟩)
    change j.val∈ BB t q↔q j
    simp [BB,j.2]
   have point (j:I) (m:j∈t):∃ k:J,ival k=j:=by
    unfold J
    (revert m;refine (askSt (adB1 (adB1 (adB1 start I) t) j) _).use ?_;rintro ⟨⟨⟨_,I⟩,t⟩,j⟩ m)
    exact ⟨⟨j,m⟩,rfl⟩
   have left (j) (m:j∈t) (h:lvl j<lvl (ival i)):j∈r:=by
    obtain ⟨k,rfl⟩:=point j m
    exact (mem k).mpr (lo k i h)
   have right (j) (m:j∈r):lvl j<=lvl (ival i):=by
    obtain ⟨k,rfl⟩:=point j (XG _ _ m)
    exact le_of_not_gt λh=>ir i (tr i k i (lo i k h) ((mem k).mp m))
   simpa only [f,e] using step r (XG ..) (ival i) mi n left right
 have aux (v:IPred J->G.R) (lv:LD v)
    (h:∀ i:J,(AlmostLE o.q.v ((v (plus i (p i)) - v (p i):G.R)) 0)):
    (AlmostLE o.q.v ((v fullP - v emptyP:G.R)) 0):=by
   rw [← sum_chain p ir tr tot v (G4 p) lv]
   exact Scale.sum_nonpos_thru o.le _ (by exact λI=>A4 λJ_1 r x a=>B1 (B1 (Scale.legal_sub J_1) (B1 (lv J_1) (M1 _ _ _ (X1 _ _ (X1 _ _ (C4 (Transfer.Prog.push PUnit.{1} (λρ=>Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty J) J_1) ‹AD x›) (B1 (G4 p J_1) ‹AD x›))))) (B1 (lv J_1) (B1 (G4 p J_1) ‹AD x›))) h
 have bill_eq (i:J):AlmostEq o.q.v
    (((f (plus i (p i)) - f (p i))/o.unit:G.R).val) 0 :=
   C5 ((o.vanish_iff _).mp (bills i))
 have a:=aux (λj=>f j/o.unit) (by exact λI=>A4 λJ_1 r x a=>B1 (Scale.legal_div_const o.unit J_1) (B1 (this J_1) ‹AD x›)) (λi=>by rw [← sub_div];exact (bill_eq i).le)
 have b:=aux (λj => - (f j/o.unit)) (by exact λI=>A4 λJ_1 r x a=>B1 (Scale.legal_neg J_1) (B1 (Scale.legal_div_const o.unit J_1) (B1 (this J_1) ‹AD x›)))
   (λi=>by rw [← neg_sub', <- sub_div];simpa only [AlmostLE,Scale.R.val_neg,zero_sub,sub_zero] using (bill_eq i).symm.le)
 rw [← sub_div] at a
 rw [← neg_sub', <- sub_div] at b
 simp only [f,full,emp] at a b
 apply (o.vanish_iff _).mpr
 have q:=AlmostLE.antisymm a (by
   simpa only [AlmostLE,Scale.R.val_neg,sub_zero,zero_sub] using b)
 simpa only[AlmostEq,sub_zero,Scale.Tiny] using q
end EllipticRank.Engine
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX
variable {s:AlphabetH} {G:TD} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable{o:Obs G}{i j:Owner s}{D E:Board s}
namespace Market
lemma Certified.persist (cj:M.Certified o j) (hg:B.Ok g) (hh:B.Ok h)
  (paid:j.parents.B2<=g) (pg:g.On j.areaᶜ) (ph:h.On j.areaᶜ):
  o.Vanish (M.delta (g⊔j.job) h - M.delta g h):=by
 have l:=M.shrink (hg.sup cj.ok) hh le_sup_left
 have cap:M.cost j.pB<=M.delta (g⊔h) j.job :=
  le_sub_iff_add_le'.mpr (M.triangle (hg.sup hh) cj.ok (Guard.on_sup.mpr ⟨pg,ph⟩))
 have u:=M.shrink hg cj.ok paid
 have e:M.delta (g⊔h) j.job - M.delta g j.job =
   M.delta (g⊔j.job) h - M.delta g h:=by
  unfold delta;rw [sup_right_comm];ring
 have up:M.delta g h - M.delta (g⊔j.job) h ≤
   M.delta j.parents.B2 j.job - M.cost j.pB:=by linarith only [cap,u,e]
 have bound:o.Vanish (M.delta g h - M.delta (g⊔j.job) h) :=
  Grow.trans_much (M4
   (show 0<=(M.delta g h - M.delta (g⊔j.job) h).val from sub_nonneg.mpr l)
   (show (M.delta g h - M.delta (g⊔j.job) h).val ≤
    (M.delta j.parents.B2 j.job - M.cost j.pB).val from up)) cj.fee
 rw [← neg_sub]
 exact Much.negLeft bound
namespace Valid
private def zer (s:AlphabetH):Arr (owners s) (ND ℕ):=by
 refine (imB1 (adB1 start s) _).pick ?_
 exact λρ=>Alphabet.Owner.level
private lemma zes (j:Owner s):zer s j=Owner.level j:=by
 refine (askSt (adB1 (adB1 start s) j) _).use ?_
 intro t
 rfl
lemma persist (p:M.Valid o D) (q:M.Valid o E) (l:D<=E)
  (hg:B.Ok g) (pg:∀ j:Owner s,j∈E->j∉D -> g.On j.areaᶜ):
  o.Vanish (M.delta E.B2 g - M.delta D.B2 g):=by
 have ok (r:Board s) (k:r<=E):=q.ok.down (Board.NJ (sup_le l k))
 have e:=zez o E q.light (zer s)
  (λr k=>M.pay _ ((ok r k).sup hg) - M.pay _ (ok r k)) (by
   intro r k j m n below above
   change o.Vanish (M.delta (D⊔(r ⊔ {j})).B2 g - M.delta (D⊔r).B2 g)
   rw [← sup_assoc]
   by_cases v:j∈D⊔r
   · rw [sup_eq_left.mpr (only_iff.mpr v),sub_self];exact (by rw [Obs.vanish_iff,zero_div,T1];exact ddX _)
   simp only [zes]
    at below above
   have incl (i:Owner s) (w:i∈E) (a:i.level<=Owner.level j):
     i.parents<=r :=
    λt ht=>below t (q.closed _ w ht) (((q.cert w).lower t ht).trans_le a)
   have closed:Board.E4 r:=λi w=>incl i (k w) (above i w)
   have prior:=p.sup (q.down closed k)
   rw [Board.qKZ,Board.wU]
   exact (q.cert m).persist prior.ok hg
    (Board.NJ ((incl _ m AY).trans le_sup_right))
    (prior.place.mono (Board.oM v))
    (pg j m (λhj=>v (mem_sup.mpr (.inl hj)))))
   (by
    refine T4 λ _ x hx=>A4 λT u k _ => ?_
    have hr:AD (λi=>D⊔x (u i)) :=
     M1 _ _ _ (X1 _ _ (C4 _ T) (hx.reindex u))
    have hj:AD (λi=>(D⊔x (u i)).B2) :=
     M1 _ _ _ (X1 _ _ (X1 _ _ (C4 _ T) hr) (C4 _ T))
    exact ((Scale.legal_sub T).app (((M.legal_pay T).app (BE hj (C4 g T))).app
     (E5 λi=>(ok _ (k i)).sup hg))).app (((M.legal_pay T).app hj).app
     (E5 λi=>ok _ (k i))))
 unfold pay at e
 rw [sup_eq_right.mpr l,sup_bot_eq] at e
 exact e
lemma descend (p:M.Valid o D) (q:M.Valid o E) (l:D<=E)
  (pg:g.On D.area) (k:M.Knows o E.B2 g):
  M.Knows o D.B2 g :=
 ⟨p.ok,k.right,by
  have y:=p.persist q l k.right (λ _ _ n=>pg.mono (Board.oM n))
  rw [show M.delta D.B2 g=M.delta E.B2 g + -(M.delta E.B2 g - M.delta D.B2 g) by abel]
  exact Much.add k.bill (Much.negLeft y)⟩
end EllipticRank.Engine.Market.Valid
end
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX
variable {s:AlphabetH} {G:TD} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable{o:Obs G}
namespace Market
variable{E F:Card B a}{r:Sensor a}{i:Socket s}{u:Op s}
lemma zIW (fresh:E.On i.rangeᶜ) (a:M.Action i.rangeᶜ u)
  (p:M.Knows o E.g ((EllipticRank.Engine.Op.load u F.g)))
  (e:M.Knows o E.g {see r 0 ((EllipticRank.Engine.Op.act u F.x) - E.x)}):
  o.Vanish (M.toll r E F):=by
 have hr:=e.sense
 let q:=(F.into i).lock r E.x
 have ok:B.Ok q:=(F.into i).PG hr E.good
 let t:=E.g⊔(F.into i).full r
 have ht:B.Ok t:=E.ok.sup ((F.into i).vE hr)
 have k:M.Knows o t ((EllipticRank.Engine.Op.load (tilt i u) ((E.g⊔q)))):=by
  have rfl':=Knows.refl (M:=M) (o:=o) ht
  rw [Op.load_sup,fresh.1.tilt]
  apply rfl'.fst.both
  unfold q Card.lock
  rw [Op.load_sup,Op.load_only,Op.run_see,Op.act_sub,fresh.2.tilt]
  change M.Knows o t ((EllipticRank.Engine.Op.load (tilt i u) ((EllipticRank.Engine.Op.load (plug i) F.g))) ⊔
   {see r 0 ((EllipticRank.Engine.Op.act (tilt i u) ((EllipticRank.Engine.Op.act (plug i) F.x))) - E.x)})
  rw [← Op.mul_load,← Op.mul_act,zH6,Op.add_act,add_sub_assoc]
  have priv:M.Knows o t ((EllipticRank.Engine.Op.load (plug i) F.g)):=rfl'.snd.fst
  exact (priv.load_add (p.up ht le_sup_left) F.ok (.plug i) a.stable).both
   (rfl'.snd.snd.add (e.up ht le_sup_left))
 have width:M.cost t=M.cost E.g+M.cost (F.full r):=by
  unfold t
  rw [M.separate E.ok ((F.into i).vE hr) fresh.1 (by
   rw [compl_compl_region];exact (F.wE i).full r),M.ie hr]
 have l:=M.mono (k.left.sup k.right) le_sup_right
 rw [a.iso (λ _=>id) (E.ok.sup ok)] at l
 have fee:M.toll r E F=M.cost (E.g⊔q) - M.cost t:=by
  rw [M.fY hr _ _ fresh,width]
  unfold delta q;ring
 have step {v:G.R} (u:o.Vanish v) (h:M.toll r E F<=v):o.Vanish (M.toll r E F) :=
  Grow.trans_much (M4 (show 0<=(M.toll r E F).val from M.toll_nonneg hr E F)
   (show (M.toll r E F).val<=v.val from h)) u
 apply step k.approx
 rw [fee]
 exact sub_le_sub l AY
end EllipticRank.Engine.Market
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX
variable {s:AlphabetH} {G:TD} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable{o:Obs G}{i j:Owner s}{D E:Board s}{x y:Expr a}{r:Sensor a}{d:(ND ℝ)}
namespace Market
structure Live (M:Market B) (o:Obs G) (x:Expr a):Prop where
 good:B.Good x
 cover:∃ D,M.Valid o D/\x.On D.area
namespace Live
lemma home (p:M.Live o x):M.Valid o x.home/\x.On x.home.area:=by
 obtain ⟨D,k,h⟩:=p.cover
 obtain ⟨v,l⟩:=Region.spec k (Expr.footprint_sub.mpr h)
 exact⟨v,Expr.footprint_sub.mp l⟩
lemma zero:M.Live o (0:Expr a):=⟨B.good_zero,⊥,.bot,Expr.on_zero⟩
lemma add (p:M.Live o x) (q:M.Live o y):M.Live o (x+y):=by
 obtain ⟨_,v,h⟩:=p.cover
 obtain ⟨_,w,k⟩:=q.cover
 exact ⟨p.good.add q.good,_,v.sup w,
  (h.mono (Board.G7 le_sup_left)).add (k.mono (Board.G7 le_sup_right))⟩
lemma neg (p:M.Live o x):M.Live o (-x) :=
 ⟨p.good.neg,_,p.home.1,p.home.2.neg⟩
lemma sub (p:M.Live o x) (q:M.Live o y):M.Live o (x-y):=by
 rw[dcT];exact p.add q.neg
end Live
def Ready (M:Market B) (o:Obs G) (f:Socket s) :=
 ∃ D,M.Valid o D/\f.range ⊆ D.area
def Plays (M:Market B) (o:Obs G) (u:Op s) :=
 ∃ D,M.Valid o D/\M.Action D.area u
variable{f:Socket s}{u v:Op s}
namespace Ready
lemma home (p:M.Ready o f):M.Valid o f.range.home/\f.range ⊆ f.range.home.area :=
 let ⟨_,v,h⟩:=p;Region.spec v h
lemma comp (p:M.Ready o f) (i):M.Ready o (f.comp i):=by
 obtain ⟨_,v,h⟩:=p
 refine ⟨_,v,?_⟩
 intro _ m
 obtain ⟨_,rfl⟩:=Socket.mem_range _ |>.mp m
 rw[Socket.comp_apply];exact h (f.mem _)
lemma post (p:M.Ready o f) (md:G.Mod d) (l:0<=d):
  M.Plays o (post f d) :=
 let ⟨_,v,h⟩:=p
 ⟨_,v,(Action.posted f md l).mono h⟩
lemma plays(p:M.Ready o f):M.Plays o (plug f):=p.post (by (exact J2 _ _)) AY
end Ready
namespace Plays
lemma zero:M.Plays o 0:=⟨⊥,.bot,.zero⟩
lemma sub (p:M.Plays o u) (q:M.Plays o v):M.Plays o (u-v) :=
 let ⟨_,d,h⟩:=p;let ⟨_,e,k⟩:=q
 ⟨_,d.sup e,(h.mono (Board.G7 le_sup_left)).sub (k.mono (Board.G7 le_sup_right))⟩
lemma stable (p:M.Plays o u):Stable B u :=
 let ⟨_,_,a⟩:=p;a.stable
lemma live (p:M.Plays o u) (hx:B.Good x):M.Live o ((EllipticRank.Engine.Op.act u x)) :=
 let ⟨_,d,a⟩:=p;⟨a.stable hx,_,d,a.inside x⟩
end Plays
lemma Knows.play (p:M.Knows o g h) (q:M.Plays o u):
  M.Knows o ((EllipticRank.Engine.Op.load u g)) ((EllipticRank.Engine.Op.load u h)) :=
 let ⟨D,_,a⟩:=q;let ⟨_,l⟩:=D.fresh;p.act (a.mono l)
def Silent (M:Market B) (o:Obs G) (g:Guard s) :=
 ∃ D,M.Valid o D/\M.Knows o D.B2 g
namespace Silent
lemma ok (p:M.Silent o g):B.Ok g :=
 let ⟨_,_,k⟩:=p;k.right
lemma CO (p:M.Silent o g) (v:M.Valid o D) (l:g.On D.area):M.Knows o D.B2 g :=
 let ⟨_,w,k⟩:=p
 v.descend (v.sup w) le_sup_left l (k.up (v.sup w).ok (Board.NJ le_sup_right))
lemma bot:M.Silent o ⊥ := ⟨⊥,.bot,.of_le (Valid.bot (M:=M) (o:=o)).ok bot_le⟩
lemma trans (p:M.Silent o g) (k:M.Knows o g h):M.Silent o h :=
 let ⟨_,d,l⟩:=p;⟨_,d,l.trans k⟩
lemma down(p:M.Silent o g) (l:h<=g):M.Silent o h:=p.trans (.of_le p.ok l)
lemma fst(p:M.Silent o (g⊔h)):M.Silent o g:=p.down le_sup_left
lemma snd(p:M.Silent o (g⊔h)):M.Silent o h:=p.down le_sup_right
lemma both (p:M.Silent o g) (q:M.Silent o h):M.Silent o (g⊔h) :=
 let ⟨_,d,l⟩:=p;let ⟨_,e,m⟩:=q
 ⟨_,d.sup e,(l.up (d.sup e).ok (Board.NJ le_sup_left)).both
  (m.up (d.sup e).ok (Board.NJ le_sup_right))⟩
@[simp] theorem qjx:M.Silent o (g⊔h)↔M.Silent o g/\M.Silent o h :=
 ⟨λp=>⟨p.fst,p.snd⟩,λp=>p.1.both p.2⟩
lemma null (hr:B.sense r) (md:G.Mod d):M.Silent o {see r d 0} :=
 bot.trans (.null B.OG hr md)
lemma neg (p:M.Silent o {see r d x}):M.Silent o {see r d (-x)} :=
 p.trans ((Knows.refl p.ok).neg)
lemma sub (p:M.Silent o {see r d x}) (q:M.Silent o {see r d y}):
  M.Silent o {see r d (x-y)} :=
 let ⟨_,v,h⟩:=p.both q;⟨_,v,h.fst.sub h.snd⟩
lemma add (p:M.Silent o {see r d x}) (q:M.Silent o {see r d y}):
 M.Silent o {see r d (x+y)}:=by simpa using p.sub q.neg
lemma earlier (p:M.Silent o {see r d x}) {e} (me:G.Mod e) (l:e<=d):
  M.Silent o {see r e x} :=
 p.trans ((Knows.refl p.ok).earlier me l)
lemma load_zero (hg:B.Ok g):M.Silent o ((EllipticRank.Engine.Op.load ((0:Op s)) g)) :=
 bot.trans (.load_zero B.OG hg)
lemma load_sub (p:M.Silent o ((EllipticRank.Engine.Op.load u g))) (q:M.Silent o ((EllipticRank.Engine.Op.load v g)))
  (hg:B.Ok g) (su:Stable B u) (sv:Stable B v):
  M.Silent o ((EllipticRank.Engine.Op.load ((u-v)) g)) :=
 let ⟨_,d,h⟩:=p.both q;⟨_,d,h.fst.load_sub h.snd hg su sv⟩
end EllipticRank.Engine.Market.Silent
end
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX
variable {s:AlphabetH} {G:TD} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable{o:Obs G}{i j:Owner s}{D E:Board s}{x y:Expr a}{r:Sensor a}{d:(ND ℝ)}
def blank(g:Guard s):Message s:=(by refine(im (ad (ad start s) g) _).pick ?_;exact(λρ=>{ parents := ∅, guard:=ρ.2 }))
def seed(g:Guard s):Owner s:=(blank g).birth 0
def sample(g:Guard s):Socket s:=(seed g).socket
lemma rQ (g:Guard s):(seed g).parents = ⊥ := by
 rw[seed,Owner.parents_birth];(refine(ask (ad (ad start s) g) _).use ?_;rintro⟨⟨_,s⟩,g⟩);rfl
lemma qX (g:Guard s):(seed g).job=(EllipticRank.Engine.Op.load (plug (sample g)) g):=by
 rw[seed,Owner.job_birth];(refine(ask (ad (ad start s) g) _).use ?_;rintro⟨⟨_,s⟩,g⟩);rfl
namespace Market
variable(M o)
lemma rY (hg:B.Ok g):M.Valid o {seed g}:=by
 have c:(seed g).cluster = {seed g}:=by simp [Owner.cluster,rQ]
 rw [← c]
 apply Valid.extend (by rw [rQ];exact .bot)
 have place:(seed g).job.On (seed g).area:=by
   rw [qX];exact (g.onPlug _).mono (seed g).zH
 refine ⟨by rw [rQ];exact Board.Hx,by simp [rQ],
   by rw [qX];exact hg.inPlug _,by rw [c];exact place,?_⟩
 rw [Owner.pB,place.cut_eq,rQ,Board.qKV]
 simp only [delta,bot_sup_eq,M.cost_empty,sub_zero,sub_self]
 exact(by rw[Obs.vanish_iff,zero_div,T1];exact ddX _)
lemma Xl (hg:B.Ok g):M.Ready o (sample g) :=
 ⟨_,M.rY o hg,(seed g).zH⟩
lemma qzb:∃ f,M.Ready o f:=⟨_,M.Xl o B.OG⟩
lemma zy0 (hg:B.Ok g):M.Silent o ((EllipticRank.Engine.Op.load (plug (sample g)) g)) :=
 ⟨_,M.rY o hg,.of_le (M.rY o hg).ok (by rw[Board.wU,qX])⟩
end EllipticRank.Engine.Market
open RankCircuits.NSA Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX
variable {s:AlphabetH} {G:TD} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable{o:Obs G}{i j:Owner s}{D E:Board s}{x y:Expr a}{r:Sensor a}{d:(ND ℝ)}
section
variable{Γ:Type*}{C:Context Γ}{S:Γ->Alphabet}{A:∀ i,(S i).Target}
private lemma Fm (hs:Val C s (a:=λ _=> Alphabet) S):
  Val C (targets s) (a:=λ _=>Type 1) (λi=>(S i).Target) :=
 Q2 (A:=λ(p:(_:Unit)×Alphabet)=>p.2.Target) (Y1 W1 hs)
private lemma zpK (hs:Val C s (a:=λ _=> Alphabet) S):
  Val C (sockets s) (a:=λ _=>Type 1) (λi=>(S i).Socket) :=
 Q2 (A:=λ(p:(_:Unit)×Alphabet)=>p.2.Socket) (Y1 W1 hs)
private lemma Em (hs:Val C s (a:=λ _=> Alphabet) S)
  (ha:Val C a (a:=λi=>(S i).Target) A):
  Val C (sensors a) (a:=λ _=>Type 1) (λi=>(S i).Sensor (A i)) :=
 Q2 (A:=λ(p:(p:(_:Unit)×Alphabet)×p.2.Target)=>p.1.2.Sensor p.2) (Y1 (Y1 W1 hs) ha)
private lemma MK (hs:Val C s (a:=λ _=> Alphabet) S)
  (ha:Val C a (a:=λi=>(S i).Target) A):
  Val C (exprs a) (a:=λ _=>Type 1) (λi=>(S i).Expr (A i)) :=
 Q2 (A:=λ(p:(p:(_:Unit)×Alphabet)×p.2.Target)=>p.1.2.Expr p.2) (Y1 (Y1 W1 hs) ha)
end
def request (D:Board s) (g:Guard s) (r:Sensor a) (y x:Expr a):
  Message s:=by
 let c1:=adB1 start s
 let c2:=adB1 c1 D
 let c3:=adB1 c2 g
 let c4:=GB c3 a (Fm (KF (KF UF)))
 let c5:=GB c4 r (Em (KF (KF (KF UF))) UF)
 let c6:=GB c5 y (MK (KF (KF (KF (KF UF)))) (KF UF))
 let c7:=GB c6 x (MK (KF (KF (KF (KF (KF UF))))) (KF (KF UF)))
 refine (imB1 c7 _).pick ?_
 exact λρ=>{ parents:=ρ.1.1.1.1.1.2,guard:=ρ.1.1.1.1.2,tie:=some ⟨ρ.1.1.1.2,(ρ.1.1.2,ρ.1.2,ρ.2)⟩ }
open NSA.Tiny NSA.ShelfModel Classical in
set_option maxHeartbeats 401000 in
lemma zpM (D:Board s) (g:Guard s) (r:Sensor a) (y x):
  (request D g r y x).parents=D:=by
 let c1:=adB1 start s
 let c2:=adB1 c1 D
 let c3:=adB1 c2 g
 let c4:=GB c3 a (Fm (KF (KF UF)))
 let c5:=GB c4 r (Em (KF (KF (KF UF))) UF)
 let c6:=GB c5 y (MK (KF (KF (KF (KF UF)))) (KF UF))
 let c7:=GB c6 x (MK (KF (KF (KF (KF (KF UF))))) (KF (KF UF)))
 obtain ⟨j,T,h⟩:=c7.ok
 let S0:=λi=>(T i).1.1.1.1.1.1.2
 have hs:XB j s S0:=h.1.1.1.1.1.1.2
 let D0:=λi=>(T i).1.1.1.1.1.2
 have hd:XB j D D0:=h.1.1.1.1.1.2
 let G0:=λi=>(T i).1.1.1.1.2
 have hg:XB j g G0:=h.1.1.1.1.2
 let A0:=λi=>(T i).1.1.1.2
 have ha:XB j a A0:=h.1.1.1.2
 let R0:=λi=>(T i).1.1.2
 have hr:XB j r R0:=h.1.1.2
 let Y0:=λi=>(T i).1.2
 have hy:XB j y Y0:=h.1.2
 let X0:=λi=>(T i).2
 have hx:XB j x X0:=h.2
 let M0:∀ i,Alphabet.Message (S0 i):=λi =>
  ⟨D0 i,G0 i,some ⟨A0 i,R0 i,Y0 i,X0 i⟩⟩
 have hm:XB j (request D g r y x) M0 :=
  zr (zm (zm (zm (zm (zm (zm (zm zk hs) hd) hg) ha) hr) hy) hx)
 have hp:XB j (request D g r y x).parents D0:=by
  refine zr (Γ:=(ρ:(_:Unit)×Alphabet)×Alphabet.Message ρ.2)
   (s:=λi=>⟨⟨(),S0 i⟩,M0 i⟩) ?_
  exact zm (zm zk hs) hm
 exact NSA.Rep.unique hp hd
open NSA.Tiny NSA.ShelfModel Classical in
set_option maxHeartbeats 401000 in
lemma zpN (D:Board s) (g:Guard s) (r:Sensor a) (y x) (f):
  (request D g r y x).job f=(EllipticRank.Engine.Op.load (plug f) g) ⊔ {see r 0 ((EllipticRank.Engine.Op.act (plug f) y)-x)}:=by
 let c1:=adB1 start s
 let c2:=adB1 c1 D
 let c3:=adB1 c2 g
 let c4:=GB c3 a (Fm (KF (KF UF)))
 let c5:=GB c4 r (Em (KF (KF (KF UF))) UF)
 let c6:=GB c5 y (MK (KF (KF (KF (KF UF)))) (KF UF))
 let c7:=GB c6 x (MK (KF (KF (KF (KF (KF UF))))) (KF (KF UF)))
 let c8:=GB c7 f (zpK (KF (KF (KF (KF (KF (KF UF)))))))
 obtain ⟨j,T,h⟩:=c8.ok
 let S0:=λi=>(T i).1.1.1.1.1.1.1.2
 have hs:XB j s S0:=h.1.1.1.1.1.1.1.2
 let D0:=λi=>(T i).1.1.1.1.1.1.2
 have hd:XB j D D0:=h.1.1.1.1.1.1.2
 let G0:=λi=>(T i).1.1.1.1.1.2
 have hg:XB j g G0:=h.1.1.1.1.1.2
 let A0:=λi=>(T i).1.1.1.1.2
 have ha:XB j a A0:=h.1.1.1.1.2
 let R0:=λi=>(T i).1.1.1.2
 have hr:XB j r R0:=h.1.1.1.2
 let Y0:=λi=>(T i).1.1.2
 have hy:XB j y Y0:=h.1.1.2
 let X0:=λi=>(T i).1.2
 have hx:XB j x X0:=h.1.2
 let F0:=λi=>(T i).2
 have hf:XB j f F0:=h.2
 let M0:∀ i,Alphabet.Message (S0 i):=λi =>
  ⟨D0 i,G0 i,some ⟨A0 i,R0 i,Y0 i,X0 i⟩⟩
 have hm:XB j (request D g r y x) M0 :=
  zr (zm (zm (zm (zm (zm (zm (zm zk hs) hd) hg) ha) hr) hy) hx)
 let P0:=λi=>Alphabet.post (F0 i) 0
 have hp:XB j (plug f) P0:=zr (zm (zm (zm zk hs) hf) (zs (0:ℝ)))
 let YY:=λi=>P0 i (A0 i) (Y0 i)
 have ht:XB j (Op.act (plug f) y) YY:=zr (zm (zm (zm (zm zk hs) ha) hp) hy)
 let E0:=λi=>YY i - X0 i
 have he:XB j (Op.act (plug f) y - x) E0:=zr (zm (zm (zm (zm zk hs) ha) ht) hx)
 let C0:∀ i,(S0 i).Claim:=λi=>⟨A0 i,R0 i,0,E0 i⟩
 have hc:XB j (see r 0 (Op.act (plug f) y - x)) C0 :=
  zr (zm (zm (zm (zm (zm zk hs) ha) hr) (zs (0:ℝ))) he)
 have hQ:XB j (claims s) (λi=>(S0 i).Claim):=zt (zm zk hs)
 let H0:=λi=>({C0 i}:(S0 i).Guard)
 have hH:XB j ({see r 0 (Op.act (plug f) y - x)}:Guard s) H0:=zr (zm (zm zk hQ) hc)
 let L0:=λi=>Alphabet.Op.load (P0 i) (G0 i)
 have hL:XB j (Op.load (plug f) g) L0:=by
  refine zr (Γ:=(ρ:(ρ:(_:Unit)×Alphabet)×ρ.2.Op)×ρ.1.2.Guard)
   (s:=λi=>⟨⟨⟨(),S0 i⟩,P0 i⟩,G0 i⟩) ?_
  exact zm (zm (zm zk hs) hp) hg
 let J0:=λi=>L0 i ∪ H0 i
 have hJ:XB j (Op.load (plug f) g ⊔ {see r 0 (Op.act (plug f) y - x)}) J0 :=
  zr (zm (zm (zm zk hQ) hL) hH)
 have hj:XB j ((request D g r y x).job f) (λi=>(M0 i).job (F0 i)) :=
  by
   refine zr (Γ:=(ρ:(ρ:(_:Unit)×Alphabet)×Alphabet.Message ρ.2)×ρ.1.2.Socket)
    (s:=λi=>⟨⟨⟨(),S0 i⟩,M0 i⟩,F0 i⟩) ?_
   exact zm (zm (zm zk hs) hm) hf
 exact NSA.Rep.unique hj hJ
def Card.mint (F:Card B a) (D:Board s) (r:Sensor a) (x:Expr a) (n:(ND ℕ)) :=
 (request D F.g r F.x x).birth n
open Transfer.Prog in
set_option maxHeartbeats 510000 in
private lemma zeo {T:Probe} {m:T->Message s} {n:T->ND ℕ}
  (hm:AD m) (hn:AD n):AD (λi=>(m i).birth (n i)):=by
 classical
 dsimp only [Message.birth,Image.pick,ad,GB]
 refine plot_read ((_:(ρ:(_:PUnit.{1})×Alphabet)×Alphabet.Message ρ.2)×ℕ)
  (λρ=>Alphabet.Owner ρ.1.1.2)
  (λρ=>{ time:=0,level:=Finset.sup ρ.1.2.parents Alphabet.Owner.level+1,nonce:=ρ.2,handle:=DFunLike.coe (Alphabet.messageCode ρ.1.1.2) ρ.1.2 }) ?_
 exact plot_push _ _ (plot_push _ _ (C4 _ T) hm) hn
open Transfer.Prog in
set_option maxHeartbeats 426000 in
private lemma zey {T:Probe} {a:T->Target s} {D:T->Board s} {g:T->Guard s}
  {r:∀ i,Sensor (a i)} {y x:∀ i,Expr (a i)}
  (hd:AD D) (hg:AD g) (ha:AD a) (hr:AD r) (hy:AD y) (hx:AD x):
  AD (λi=>request (D i) (g i) (r i) (y i) (x i)):=by
 dsimp only [request,Image.pick,adB1,GB]
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
  (plot_push _ _ (plot_push _ _ (C4 _ T) hd) hg) ha) hr) hy) hx)
set_option maxHeartbeats 562000 in
lemma Card.legal_mint:LD (@Card.mint _ _ B):=by
 refine T4 λ _ a ha=>A4 λ _ i f hf=>A4 λ _ j d hd =>
  A4 λ _ k r hr=>A4 λ _ l x hx=>A4 λT u n hn => ?_
 have hv:=((((ha.reindex i).reindex j).reindex k).reindex l).reindex u
 have hb:=(((hf.reindex j).reindex k).reindex l).reindex u
 exact zeo (zey (((hd.reindex k).reindex l).reindex u) hb.1 hv
  ((hr.reindex l).reindex u) hb.2 (hx.reindex u)) hn
namespace Market
def Hit (M:Market B) (o:Obs G) (r:Sensor a) (F:Card B a) (x:Expr a) :=
 ∃ u:Op s,M.Plays o u/\M.Silent o ((EllipticRank.Engine.Op.load u F.g))/\M.Silent o {see r 0 ((EllipticRank.Engine.Op.act u F.x) - x)}
variable{F:Card B a}
namespace Valid
def tag (p:M.Valid o D) (hx:B.Good x):Card B a :=
 ⟨D.B2,x,p.ok,hx⟩
lemma mint (p:M.Valid o D) (hr:B.sense r) (hx:B.Good x) (loc:x.On D.area)
  (z:o.Vanish (M.toll r (p.tag hx) F)) (n:(ND ℕ)):
  M.Ready o (F.mint D r x n).socket ∧
  M.Silent o ((F.into (F.mint D r x n).socket).lock r x):=by
 let j:=F.mint D r x n
 have par:j.parents=D:=by unfold j;rw [Card.mint,Owner.parents_birth,zpM]
 have lvl:j.level=D.nextLevel:=by simp [j,Card.mint,zpM]
 have job:j.job=(F.into j.socket).lock r x:=by
  unfold j Card.mint
  rw [Owner.job_birth,zpN];rfl
 have miss:j∉D:=λm=>(Board.level_lt m).ne lvl
 have privateOn:=(F.wE j.socket).mono j.zH
 have v:M.Valid o j.cluster:=by
  apply Valid.extend (by rw [par];exact p)
  refine ⟨by rw [par];exact p.closed,by rw [lvl,par];exact λ _=>Board.level_lt,
    by rw [job];exact (F.into _).PG hr hx,?_,?_⟩
  · rw [job]
    exact (privateOn.mono (Owner.FZ j.self)).lock _
     (loc.mono (Board.G7 (by unfold Owner.cluster;rw [par];exact le_sup_left)))
  · rw [par,Owner.pB,job,privateOn.Xy r (loc.mono (Board.oM miss)),M.ie hr]
    have l:(p.tag hx).On D.area:=⟨p.place,loc⟩
    rw [M.fY hr _ _ (l.mono (Board.Sh miss))] at z
    exact z
 refine ⟨⟨_,v,Owner.zAE j.self⟩,_,v,.of_le v.ok ?_⟩
 exact job ▸ Board.qMY j.self
lemma zI2 (p:M.Valid o D) (q:M.Valid o E) (l:D<=E)
  (hr:B.sense r) (hx:B.Good x) (loc:x.On D.area) (F:Card B a):
  o.Vanish (M.toll r (q.tag hx) F - M.toll r (p.tag hx) F):=by
 obtain ⟨i,fresh⟩:=E.fresh
 have d:(p.tag hx).On D.area:=⟨p.place,loc⟩
 have e:(q.tag hx).On E.area:=⟨q.place,loc.mono (Board.G7 l)⟩
 rw [M.fY hr _ _ (e.mono fresh),
  M.fY hr _ _ ((d.mono (Board.G7 l)).mono fresh),sub_sub_sub_cancel_right]
 apply p.persist q l ((F.into i).PG hr hx)
 intro j m n
 exact ((F.wE i).mono (flip_compl (λ _ v=>fresh (Owner.FZ m v)))).lock _
  (loc.mono (Board.oM n))
lemma Se (p:M.Valid o D) (hr:B.sense r)
   (hx:B.Good x) (loc:x.On D.area):
   M.Hit o r F x↔o.Vanish (M.toll r (p.tag hx) F):=by
 constructor
 · rintro ⟨u,⟨E,t,a⟩,g,e⟩
   have q:=p.sup t
   have A:M.Action (D⊔E).area u:=a.mono (Board.G7 le_sup_right)
   have l:x.On (D⊔E).area:=loc.mono (Board.G7 le_sup_left)
   have z:o.Vanish (M.toll r (q.tag hx) F):=by
    obtain ⟨i,fresh⟩:=Board.fresh (D⊔E)
    have inside:(q.tag hx).On (D⊔E).area:=⟨q.place,l⟩
    exact zIW (inside.mono fresh) (A.mono fresh)
     (g.CO q (A.Ri _)) (e.CO q (by simp [(A.inside F.x).sub l]))
   have hz:=p.zI2 q le_sup_left hr hx loc F
   rw [show M.toll r (p.tag hx) F=M.toll r (q.tag hx) F +
    -(M.toll r (q.tag hx) F - M.toll r (p.tag hx) F) by abel]
   exact Much.add z (Much.negLeft hz)
 · intro z
   obtain ⟨f,h⟩:=p.mint hr hx loc z 0
   exact⟨_,f.plays,h.fst,h.snd⟩
end EllipticRank.Engine.Market.Valid
end
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX
variable {s:AlphabetH} {G:TD} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable{o:Obs G}{i j:Owner s}{D E:Board s}{x y:Expr a}{r:Sensor a}{d:(ND ℝ)}(d)
lemma qof (z:Store s):clk d (clk (-d) z)=z:=by
 rw[← Socket.comp_apply,clk_clk,add_neg_cancel,clk_zero,Socket.id_apply]
lemma Xa (z:Store s) (h:z∈D.area):clk d z∈(D.tick d).area:=by
 rw [HG,clk_owner,Board.mem_tick]
 exact⟨_,HG.mp h,rfl⟩
lemma Board.E4.tick (c:D.E4):(D.tick d).E4:=by
 intro _ m
 obtain ⟨i,v,rfl⟩:=(Board.mem_tick ..).mp m
 rw [Owner.parents_tick]
 exact tick_mono _ (c _ v)
lemma Guard.tick_mono (l:g<=h):g.tick d<=h.tick d :=
 sup_eq_right.mp (by rw[← sup_tick,sup_eq_right.mpr l])
private lemma qKW (D:Board s):(D.tick d).B2<=D.B2.tick d:=by
 intro c m
 obtain ⟨i,v,w⟩:=Board.Ph.mp m
 obtain ⟨j,n,rfl⟩:=(Board.mem_tick ..).mp v
 rw [Owner.job_tick] at w
 exact Guard.tick_mono d (Board.qMY n) w
lemma Board.qK0 (D:Board s):(D.tick d).B2=D.B2.tick d:=by
 refine UJ (qKW ..) ?_
 simpa[Board.tick_tick,Guard.tick_tick] using Guard.tick_mono d (qKW (-d) (D.tick d))
lemma Owner.qTg (j:Owner s):(j.tick d).pB=j.pB.tick d:=by
 have e:cut (j.tick d).area*post (clk d) d=post (clk d) d*cut j.area:=by
  refine Op.ext _ _ λ _ z => ?_
  apply Expr.ext;intro k t i
  obtain ⟨i,rfl⟩:∃ i',clk d i'=i:=⟨_,qof d i⟩
  classical
  simp [Expr.row_cut,(Owner.tick_inj d).eq_iff]
 unfold pB
 rw [job_tick]
 unfold Guard.tick Guard.move
 rw[Guard.load_shift,← Op.mul_load,e,Op.mul_load]
variable{d}
lemma Budget.Ok.tick (hg:B.Ok g) (md:G.Mod d):B.Ok (g.tick d) :=
 hg.move _ md
lemma Budget.Good.hop (hx:B.Good x) (md:G.Mod d):B.Good ((EllipticRank.Engine.Op.act (hop d) x)) :=
 hx.post _ md
namespace Market
lemma tick (M:Market B) (hg:B.Ok g) (md:G.Mod d):M.cost (g.tick d)=M.cost g :=
 M.move hg _ md
lemma Valid.tick (p:M.Valid o D) (md:G.Mod d):M.Valid o (D.tick d):=by
 refine ⟨light_of_card p.light (Board.tick_card ..),p.closed.tick d,?_⟩
 intro _ m
 obtain ⟨j,v,rfl⟩:=(Board.mem_tick ..).mp m
 change Owner s at j
 have c:=p.cert v
 have ok:=(p.down c.closed (p.closed _ v)).ok
 constructor
 · rw [Owner.parents_tick];exact c.closed.tick d
 · rw [Owner.parents_tick]
   intro _ h
   obtain ⟨i,m,rfl⟩:=(Board.mem_tick ..).mp h
   simpa using c.lower i m
 · rw [Owner.job_tick];exact c.ok.tick md
 · rw [Owner.job_tick,
    show (j.tick d).cluster=j.cluster.tick d by simp [Owner.cluster,Owner.parents_tick]]
   exact (c.place.posted (clk d) d (Xa d)).shift d
 · rw [Owner.parents_tick,Owner.job_tick,Owner.qTg,Board.qK0]
   have s:B.Ok j.pB:=c.ok.cut _
   unfold delta
   rw [← Guard.sup_tick,M.tick (ok.sup c.ok) md,M.tick ok md,M.tick s md]
   exact c.fee
lemma Silent.tick (p:M.Silent o g) (md:G.Mod d):M.Silent o (g.tick d):=by
 obtain ⟨_,v,h⟩:=p
 exact⟨_,v.tick md,by rw[Board.qK0];exact h.move (clk d) md⟩
lemma zy3 (md:G.Mod d):M.Silent o (g.tick d)↔M.Silent o g :=
 ⟨λp=>by simpa[Guard.tick_tick] using p.tick md.neg,λp=>p.tick md⟩
lemma Live.hop (p:M.Live o x) (md:G.Mod d):M.Live o ((EllipticRank.Engine.Op.act (hop d) x)) :=
 let ⟨_,v,h⟩:=p.cover
 ⟨p.good.hop md,_,v.tick md,h.posted _ _ (Xa d)⟩
lemma Ready.tick {i} (w:M.Ready o i) (md:G.Mod d):M.Ready o ((clk d).comp i):=by
 obtain ⟨_,v,h⟩:=w
 refine ⟨_,v.tick md,?_⟩
 intro _ m
 obtain ⟨_,rfl⟩:=Socket.mem_range _ |>.mp m
 rw[Socket.comp_apply];exact Xa _ _ (h (i.mem _))
end EllipticRank.Engine.Market
section
open RankCircuits.NSA Pin21
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX
variable {s:AlphabetH} {G:TD} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable{o:Obs G}{i j:Owner s}{D E:Board s}{x y:Expr a}{r:Sensor a}{d:(ND ℝ)}
lemma qMX {I J:SB} (h:HFinite I) (F:(Arr I (HFinset J))) (i:I):
  F i<=gather F:=by
 rw[gather_splice];exact qM3 _ (HFinset.mem_univ i)
namespace Market
variable{I:SB.{0}}[o.q.Small I]
open Transfer.Prog in
lemma zfK:LD (@Region.home s):=by
 refine T4 λT q hq => ?_
 dsimp only [Region.home,Owner.collect,Image.pick,adB1,GB]
 exact plot_read _ _ _ (plot_push _ _ (C4 _ T) ((qPz T).app hq))
set_option maxHeartbeats 362000 in
lemma Valid.covers (F:(Arr I (regions s)))
  (p:∀ i, ∃ D,M.Valid o D/\F i ⊆ D.area):
  ∃ D,M.Valid o D /\ ∀ i,F i ⊆ D.area:=by
 letI:ZF I:=E2 o.q I
 let t:=opack λi=>Region.home (F i)
 have v (i):M.Valid o (t i)/\F i ⊆ Board.area (t i):=by
  unfold t
  rw [opack_apply (f:=λi=>Region.home (F i))
   (T4 λT j hj=>(zfK T).app ((G4 F T).app hj))]
  obtain ⟨_,d,h⟩:=p i
  exact Region.spec d h
 exact ⟨_,Valid.joinAll t (λi=>(v i).1),
  λi _ h=>Board.G7 (qMX (o.q.small_hFinite I) t i) ((v i).2 h)⟩
variable(z:(Arr I (exprs a)))
lemma Live.covers (p:∀ i,M.Live o (z i)):
  ∃ D,M.Valid o D /\ ∀ i,Expr.On (z i) D.area:=by
 letI:ZF I:=E2 o.q I
 obtain ⟨D,v,h⟩:=Valid.covers (opack λi=>Expr.footprint (z i)) (by
  intro i
  rw [opack_apply (by refine T4 λT j hj => ?_;exact M1 _ _ _ (X1 _ _ (C4 _ T) ((G4 z T).app hj)))]
  simpa only [Expr.footprint_sub] using (p i).cover)
 refine ⟨D,v,λi => ?_⟩
 specialize h i
 rw [opack_apply (by refine T4 λT j hj => ?_;exact M1 _ _ _ (X1 _ _ (C4 _ T) ((G4 z T).app hj))),Expr.footprint_sub] at h
 exact h
lemma Live.sum (t) (p:∀ i,M.Live o (z i)):M.Live o (Expr.sum t z):=by
 have:=o.small I
 obtain ⟨_,v,h⟩:=Live.covers z p
 exact⟨B.good_sum _ _ (λi=>(p i).good),_,v,Expr.on_sum _ _ (λi _=>h i)⟩
lemma Silent.sum (t) (live:∀ i,M.Live o (z i)) (hr:B.sense r) (md:G.Mod d)
  (p:∀ i,M.Silent o {see r d (z i)}):M.Silent o {see r d (Expr.sum t z)} :=
 let ⟨_,v,h⟩:=Live.covers z live
 ⟨_,v,.sum z v.ok hr md t (λi=>(p i).CO v (by simp[h]))⟩
lemma Silent.joinAll (F:(Arr I (HFinset (claims s))))
  (live:∀ i, ∃ D,M.Valid o D/\Guard.On (F i) D.area)
  (p:∀ i,M.Silent o (F i)):M.Silent o (gather F):=by
 letI:ZF I:=E2 o.q I
 obtain ⟨D,v,h⟩:=Valid.covers (opack λi=>Guard.footprint (F i)) (by
  intro i
  rw [opack_apply (by refine T4 λT j hj => ?_;exact M1 _ _ _ (X1 _ _ (C4 _ T) ((G4 F T).app hj)))]
  simpa only [Guard.footprint_sub] using live i)
 refine ⟨D,v,.joinAll v.ok F (λi=>(p i).CO v ?_)⟩
 specialize h i
 rw [opack_apply (by refine T4 λT j hj => ?_;exact M1 _ _ _ (X1 _ _ (C4 _ T) ((G4 F T).app hj))),Guard.footprint_sub] at h
 exact h
end EllipticRank.Engine.Market
section
open RankCircuits.Growth RankCircuits.Tropic RankCircuits.Tropic.Steps
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX Motor Market
variable {s:AlphabetH} {G:TD} {b:Budget G s} {K:Sig G}
 {H:Motor b K} {o:Obs G} {A B C:K.Wire}
abbrev Motor.Signal(H:Motor b K) (A:K.Wire):=Expr (H.port A)
variable{x:H.Signal A}
namespace Motor
variable(H)
def send(f:K.Arr A B) (x:H.Signal A):H.Signal B:=(H.route f).map x
lemma legal_send:LD (@send _ _ _ _ H):=by
 refine T4 λ _ a ha=>A4 λ _ i d hd=>A4 λ _ j f hf =>
  A4 λT k x hx => ?_
 have p:=((ha.reindex i).reindex j).reindex k
 have q:=(hd.reindex j).reindex k
 have w:=(((H.legal_route T).app p).app q).app (hf.reindex k)
 exact M1 _ _ _
  (X1 _ _ (X1 _ _
   (X1 _ _ (X1 _ _ (C4 _ T)
    ((H.qPP T).app p)) ((H.qPP T).app q)) w) hx)
@[simp] theorem send_add (f:K.Arr A B) (x y):
 H.send f (x+y)=H.send f x+H.send f y:=WireMap.map_add _ _ _
@[simp] theorem qo (f:K.Arr A B) (x y):
 H.send f (x-y)=H.send f x - H.send f y:=WireMap.map_sub _ _ _
@[simp] theorem zwi (x):H.send (Knobs.id A) x=x:=by
 apply Expr.ext;intros;simp[send,H.route_id]
@[simp] theorem vH (f:K.Arr B C) (k:K.Arr A B) (x):
  H.send (f.comp k) x=H.send f (H.send k x):=by
 apply Expr.ext;intros;simp[send,H.route_comp]
@[simp] theorem zwn (f k:K.Arr A B) (x):
  H.send (f+k) x=H.send f x+H.send k x:=by
 apply Expr.ext;intros;simp[send,H.route_add]
@[simp] theorem zOR (x):H.send (0:K.Arr A B) x=0:=by
 simpa using(H.zwn (0:K.Arr A B) 0 x).symm
@[simp] theorem zid (f:K.Arr A B) (i d x):
 (EllipticRank.Engine.Op.act (post i d) (H.send f x))=H.send f ((EllipticRank.Engine.Op.act (post i d) x)):=Op.post_map ..
@[simp] theorem WG (f:K.Arr A B) (i x):
 (EllipticRank.Engine.Op.act (plug i) (H.send f x))=H.send f ((EllipticRank.Engine.Op.act (plug i) x)):=H.zid ..
@[simp] theorem qH9 (f:K.Arr A B) (d x):
 (EllipticRank.Engine.Op.act (hop d) (H.send f x))=H.send f ((EllipticRank.Engine.Op.act (hop d) x)):=H.zid ..
lemma ok_eye (hx:b.Good x):b.Ok {see (H.eye A) 0 x} :=
 Budget.P4 (H.sense_eye A) (by (exact J2 _ _)) hx
end Motor
lemma Budget.Good.send (hx:b.Good x) (f:K.Arr A B):b.Good (H.send f x) :=
 hx.map _ (λ _=>H.safe_route f)
namespace Market
lemma Live.send (p:H.Live o x) (f:K.Arr A B):H.Live o (H.send f x) :=
 let ⟨_,d,h⟩:=p.cover
 ⟨p.good.send f,_,d,h.map _⟩
lemma Knows.send {g} (p:H.Knows o g {see (H.eye A) 0 x}) (f:K.Arr A B):
  H.Knows o g {see (H.eye B) 0 (H.send f x)} :=
 p.trans (.free p.right (H.ok_eye (p.good.send f)) (H.wire f p.right (by simp)))
lemma Silent.send (p:H.Silent o {see (H.eye A) 0 x}) (f:K.Arr A B):
  H.Silent o {see (H.eye B) 0 (H.send f x)} :=
 p.trans ((Knows.refl p.ok).send f)
end EllipticRank.Engine.Market
end
namespace EllipticRank.Engine
open RankCircuits NSA Growth HX
variable {s:AlphabetH} {G:TD} {B:Budget G s}
 {a:Target s} {M:Market B} {g h k:Guard s}
variable{o:Obs G}{i j:Owner s}{D E:Board s}{x y:Expr a}{r:Sensor a}{d:(ND ℝ)}
namespace Market
variable{I:SB.{0}}[o.q.Small I]
lemma Ready.glue (F:I->Socket s) (l:LD F)
   (p:∀ i,M.Ready o (F i)) (a:∀ i j,i≠j->(F i).Apart (F j)):
   ∃ k,M.Ready o k /\ ∀ i,k.comp (channel s i)=F i:=by
 letI:ZF I:=E2 o.q I
 classical
 rcases isEmpty_or_nonempty I with n|⟨t⟩
 · obtain ⟨k,w⟩:=M.qzb o
   exact ⟨k,w,λi=>isEmptyElim i⟩
 have:=o.q.small_hFinite I
 obtain ⟨F,rfl⟩:=l.internal
 obtain ⟨k,e⟩:=glue_channels F a
 obtain ⟨D,v,h⟩:=Valid.covers (opack λi=>Socket.range (F i)) (by
   intro i
   rw [opack_apply (by refine T4 λT j hj => ?_;exact M1 _ _ _ (X1 _ _ (C4 _ T) ((G4 F T).app hj)))]
   exact p i)
 refine ⟨k,⟨D,v,?_⟩,e⟩
 intro x m
 obtain ⟨y,rfl⟩:=k.mem_range.mp m
 obtain ⟨i,z,rfl⟩:=channel_surj t.some y
 rw [← k.comp_apply,e]
 specialize h i
 rw [opack_apply (by refine T4 λT j hj => ?_;exact M1 _ _ _ (X1 _ _ (C4 _ T) ((G4 F T).app hj)))] at h
 exact h (Socket.mem ..)
lemma Silent.qEZ {k} (w:M.Ready o k) (F:(Arr I (HFinset (claims s)))):
  M.Silent o ((EllipticRank.Engine.Op.load (plug k) (gather F))) ↔ ∀ i,M.Silent o ((EllipticRank.Engine.Op.load (plug k) (F i))):=by
 letI:ZF I:=E2 o.q I
 have hk:=o.q.small_hFinite I
 refine ⟨λh i=>h.down (Op.load_mono (qMX hk F i)),λh => ?_⟩
 let Y:=opack λi=>(EllipticRank.Engine.Op.load (plug k) (F i))
 have app (i):Y i=(EllipticRank.Engine.Op.load (plug k) (F i)):=opack_apply (by refine T4 λT j hj => ?_;exact M1 _ _ _ (X1 _ _ (C4 _ T) ((G4 F T).app hj))) _
 obtain ⟨D,d,l⟩:=w
 have p:M.Silent o (gather Y) :=
  joinAll Y (λi=>⟨D,d,by rw [app];exact (Guard.onPlug _ _).mono l⟩) (λi=>by rw [app];exact h i)
 apply p.down
 intro _ m
 obtain ⟨c,g,rfl⟩:=Op.mem_load _ |>.mp m
 obtain ⟨i,v⟩:=(mem_gather hk).mp g
 exact(mem_gather hk).mpr ⟨i,by rw[app];exact Op.run_mem _ v⟩
end EllipticRank.Engine.Market
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
open RankCircuits.NSA Pin21
namespace RankCircuits.HX
open NSA
variable{G:TD}{kx:Sig G}{C:HX G kx}{s:Obs G}{I J K:SB.{0}}
namespace Obj.Sector
variable{X Y M:C.Obj}(t:X.Sector)
lemma mem_span (x:t.hi.obj.El s) (U:t.obj.Sub):
  ((t.up U).contains (t.hi.inc x))↔((U).contains (t.proj x)):=by
 induction x using El.ind
 rename_i p hp
 have e:t.proj (t.hi.obj.view p hp)=t.obj.view p hp:=t.ksub.proj_view _ _
 simp only [Sub.inc_view,e]
 erw [Sub.view_mem,Sub.view_mem];rfl
lemma span (U:t.obj.Sub):
   t.hi.inc.image (t.proj.preimage U)=t.up U:=by
 apply HX.Obj.Sub.ext;intro y
 rw [W6]
 constructor
 · rintro ⟨x,hx,rfl⟩
   exact (t.mem_span ..).mpr (Hom.mem_preimage.mp hx)
 intro hy
 obtain ⟨x,rfl⟩:=Sub.exists_inc
   (Sub.leAt_iff.mp (LeAt.of_le (t.le_hi U)) hy)
 exact⟨x,Hom.mem_preimage.mpr ((t.mem_span ..).mp hy),rfl⟩
lemma align {f:(WD M X)} {q:(WD M Y)}
  (i:f.Injective) (r:q.Surjective) (lo:f.image q.ker=t.lo) (hi:f.range=t.hi):
  ∃ e:(HX.Obj.Iso Y t.obj), ∀ U:Y.Sub,t.up (e.hom.image U)=f.image (q.preimage U):=by
 let F:=f.corestrict t.hi hi.le
 let Q:=t.proj.comp F
 have a {s} (x:M.El s) (U):((t.up U).contains (f x))↔((U).contains (Q x)):=by
  simpa only [Q,Hom.comp_apply,F,Hom.inc_corestrict] using t.mem_span (F x) U
 have k {s} (x:M.El s):q x=0↔Q x=0:=by
  rw [← Hom.mem_ker,← i.apply_mem_image,lo,← t.up_bot,a,Sub.mem_bot]
 let g:=q.epiDesc Q r (by
  rw [← leAt_top,Sub.leAt_iff]
  exact λx hx=>Hom.mem_ker.mpr ((k x).mp (Hom.mem_ker.mp hx)))
 have e {s} (x:M.El s):g (q x)=Q x:=Hom.epiDesc_spec ..
 have j:g.Injective:=by
  rw [ddE]
  intro y hy
  obtain ⟨x,rfl⟩:=r y
  rw [e] at hy
  exact (k _).mpr hy
 have w (U):t.up (g.image U)=f.image (q.preimage U):=by
  have b (x:M.El ⊤):((t.up (g.image U)).contains (f x))↔((q.preimage U).contains x):=by
    rw [a, <- e,j.apply_mem_image,G5]
  apply HX.Obj.Sub.ext;intro y
  rw [W6]
  constructor
  · intro hy
    obtain ⟨x,rfl⟩:=Hom.mem_range.mp
     (Sub.leAt_iff.mp (LeAt.of_le ((t.le_hi _).trans hi.ge)) hy)
    exact ⟨x,(b x).mp hy,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (b x).mpr hx
 refine ⟨⟨g,j,?_⟩,w⟩
 rw [← del,Hom.range,← up_inj,w,Hom.preimage_top,up_top]
 exact hi
end OAI.NumberTheory.RankCircuits.HX.Obj.Sector
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.Obj-> SB,HX.Hom-> WD,NSA.Legal-> LD,NSA.Scale-> TD
namespace OAI.NumberTheory
section
open RankCircuits.NSA Pin21
namespace RankCircuits.HX
open NSA
variable{G:TD}{kx:Sig G}{C:HX G kx}{s:Obs G}{I J K:SB.{0}}
namespace Obj.Sector
variable{X Y M:C.Obj}(t:X.Sector){A:I->C.Obj}[G.Small I]
lemma zec (a:∀ i,(A i).Sector) {f:(WD (((HX.Obj.pi (λi=>A i)))) Y)} (i:f.Injective)
   (hA:LD A:=by exact J1 _) (ha:LD a:=by exact J1 _):
   let t:=(pi a hA ha).image f
   ∃ e:(HX.Obj.Iso (((HX.Obj.pi (λi=>(a i).obj)))) t.obj),
     ∀ U:∀ i,(a i).obj.Sub,LD U →
       t.up (e.hom.image (.pi U))=f.image (.pi (λi=>(a i).up (U i))):=by
 intro t
 have hu:LD (λi=>(a i).hi):=by
   refine T4 λQ x hx => ?_
   exact (legal_hi.map (hA.map hx)).app (ha.map hx)
 have hs:LD (λi=>(a i).hi.obj):=by
   refine T4 λQ x hx => ?_
   exact (Sub.legal_obj.map (hA.map hx)).app (hu.map hx)
 have ht:LD (λi=>(a i).obj):=by
   refine T4 λQ x hx => ?_
   exact (legal_obj.map (hA.map hx)).app (ha.map hx)
 have hm:LD (λi=>(a i).hi.inc):=by
   refine T4 λQ x hx => ?_
   exact (Sub.legal_inc.map (hA.map hx)).app (hu.map hx)
 have hq:LD (λi=>(a i).proj):=by
   refine T4 λQ x hx => ?_
   exact (legal_proj.map (hA.map hx)).app (ha.map hx)
 let m:=Hom.block (λi=>(a i).hi.inc)
 let q:=Hom.block (λi=>(a i).proj)
 have j:(f.comp m).Injective:=by
   apply i.comp
   unfold m;rw [← Hom.ker_eq_bot_iff,Hom.ker_block hs hA hm]
   simp (disch:=(first | assumption | exact J1 _)) [λi=>(a i).hi.inc_injective.ker]
   all_goals assumption
 have r:q.Surjective:=by
   unfold q;rw [← del,Hom.range_block hs ht hq]
   simp (disch:=(first | assumption | exact J1 _)) [λi=>(a i).proj_surjective.range]
   all_goals assumption
 have p (U:∀ i,(a i).obj.Sub) (l:LD U):
     (f.comp m).image (q.preimage (.pi U))=f.image (.pi (λi=>(a i).up (U i))):=by
   have hpre:LD (λi=>(a i).proj.preimage (U i)):=by
     refine T4 λQ x hx => ?_
     exact (((Hom.legal_preimage.map (hs.map hx)).app (ht.map hx)).app (hq.map hx)).app (l.map hx)
   unfold m q;rw [J5,Hom.preimage_block_pi hs ht hq l,Hom.image_block_pi hs hA hm hpre]
   simp only [span]
 have lo:(f.comp m).image q.ker=t.lo:=by
   simpa only [Sub.pi_bot] using! p (λ _=>⊥) (T4 λQ x hx=>Sub.legal_bot.map (ht.map hx))
 have hi:(f.comp m).range=t.hi:=by
   simpa (disch:=(first | assumption | exact J1 _)) only [Sub.pi_top,Hom.preimage_top] using! p (λ _=>⊤) (T4 λQ x hx=>Sub.legal_top.map (ht.map hx))
 obtain ⟨e,s⟩:=t.align j r lo hi
 exact⟨e,λU l=>(s _).trans (p U l)⟩
end RankCircuits.HX.Obj.Sector
end
end OAI.NumberTheory
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND
namespace OAI.NumberTheory
open RankCircuits.NSA.Pin21
namespace EllipticRank.Casting
open RankCircuits Square NSA Growth ScaleSeq
namespace Playhouse
variable(z:Playhouse)
def Open:=(pred (adB1 start z.1) (λ (ρ:(_:Unit)×Production)=>Nonempty ρ.2.U))
def Tickets:Obj:=(obj (adB1 start z.1) (λ (ρ:(_:Unit)×Production)=>ρ.2.U))
abbrev Ticket:=z.Tickets.El
def rate(k:z.Ticket):(ND ℝ):=(by refine(imB1 (adB1 (adB1 start z.1) k) _).pick ?_;exact(λ ρ=>(ρ.1.2.item ρ.2).e))
def fee(k:z.Ticket):(ND ℝ):=(by refine(imB1 (adB1 (adB1 start z.1) k) _).pick ?_;exact(λ ρ=>(ρ.1.2.item ρ.2).h))
def rods:(ND ℝ):=(by refine(imB1 (adB1 start z.1) _).pick ?_;exact(λ ρ=>Scenery.rods ρ.2.toScenery))
def rent:(ND ℝ):=(by refine(imB1 (adB1 start z.1) _).pick ?_;exact(λ ρ=>Scenery.rent ρ.2.toScenery))
def par:(ND ℝ):=(by refine(imB1 (adB1 start z.1) _).pick ?_;exact(λ ρ=>Scenery.par ρ.2.toScenery))
def coeff:(ND ℝ):=(by refine(imB1 (adB1 start z.1) _).pick ?_;exact(λ ρ=>Scenery.coeff ρ.2.toScenery))
end OAI.NumberTheory.EllipticRank.Casting.Playhouse
end
noncomputable section
open OAI.NumberTheory.RankCircuits renaming NSA.fixed-> ND
namespace OAI.NumberTheory
section
open RankCircuits.NSA.Pin21
namespace EllipticRank.Casting
open RankCircuits Square NSA Growth ScaleSeq
namespace Advert
variable{z:Playhouse}(f:Advert z)
def Print(k:z.Ticket):=
 (pred (adB1 (adB1 (adB1 start z.1) f) k) (λ (ρ:(u:(t:(_:Unit)×Production)×Flyer t.2.toScenery)×u.1.2.U)=>Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku (Scenery.tix ρ.1.1.2.toScenery)))
def uU(e h:(ND ℝ))(i:z.Ticket):z.Ticket:=
 (by refine (imB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.1) f) e) h) i) _).pick ?_
     exact(λ ρ=> @Program.index ρ.1.1.1.1.2.toProgram ⟨ρ.2⟩ ρ.1.1.1.2 ρ.1.1.2 ρ.1.2))
lemma DH(o:z.Open):Nonempty z.Ticket:=by
 revert o
 refine (askSt (adB1 start z.p) _).use ?_
 rintro ⟨_,P⟩ o
 exact o
def index(e h:(ND ℝ))(o:z.Open):z.Ticket:=
 f.uU e h (Classical.choice (DH o))
def Stock(e h:(ND ℝ)):=
 ∃ start,
  f.Print (f.index e h start) ∧
  (AlmostLE Ceiling.v e (z.rate (f.index e h start))) ∧
  (AlmostLE Ceiling.v (z.fee (f.index e h start)) h)
def Backed(r p:(ND ℝ)):=
 (by refine Pin21.pred (adB1 (adB1 (adB1 (adB1 start z.1) f) r) p) ?_;exact(λ ρ=>Flyer.Backed ρ.1.1.2 ρ.1.2 ρ.2))
private lemma zQy(P:Production)(f:Flyer P.toScenery)(e r p h a b:ℝ)
  (retail:P.toProgram.qcy) (score:Score P.theater.P P.K0)
  (wide:∀ i,f.widths i<=P.toScenery.wide) (box:f.Box)
  (ea:a <= max (r/P.toScenery.par) 0) (pb:p/P.toScenery.rent<=b)
  (caps:0<(P.n:ℝ)/\(0<=a/\a<=P.toScenery.ceiling) ∧
   b<=P.toScenery.ceiling /\ |a| <= (P.n:ℝ)^2 /\ |b| <= (P.n:ℝ)^2)
  (s:f.Backed r p):Nonempty P.U /\ ∀ j:P.U,
   letI:Nonempty P.U:=⟨j⟩
   let y:=P.toProgram.pick f e h
   f.Print y.sku P.tix/\e - y.e <= max (e - a) (b - h)+P.tix ∧
    y.h - h <= max (e - a) (b - h)+P.tix:=by
 obtain ⟨pos,ac,bc,ae,bh⟩:=caps
 have:=score.laws
 obtain ⟨i,q,ab,bb⟩:=f.list pos wide s ea pb ac bc
 rw[←ab] at ae
 rw[←bb] at bh
 have start:Nonempty P.U:=by
  obtain ⟨j,_⟩:=retail f box i q ae bh
  exact ⟨j⟩
 refine ⟨start,λ j=> ?_⟩
 letI:Nonempty P.U:=⟨j⟩
 have ih:=P.toProgram.index_spec (i:=i) (f:=f) retail box q ae bh e h
 rw[ab,bb] at ih
 exact ih
variable[z.OffBook]{f}
lemma stock(fit:f.Fit){e h r p:(ND ℝ)}(s:f.Backed r p)
  (me:Ceiling.Mod e) (mh:Ceiling.Mod h)
  (er:(AlmostLE Ceiling.v e (r/z.par))) (ph:(AlmostLE Ceiling.v (p/z.rent) h)):
  f.Stock e h:=by
 let a:=max (min e (r/z.par)) 0
 let b:=max (p/z.rent) h
 have ea:a <= max (r/z.par) 0:=max_le_max (dck ..) AY
 have pb:p/z.rent<=b:=KJ ..
 have mm:0<=a/\Ceiling.Mod a/\Ceiling.Mod b:=by
  have c:Ceiling.Mod (max (p/z.rent - h) 0):=Much.grow ph
  have eq:b=max (p/z.rent - h) 0+h:=by
    unfold b
    rw[← max_add_add_right,sub_add_cancel,zero_add]
  refine ⟨AU ..,C1 (me.max Ceiling.mod_zero) (AU ..)
    (max_le_max (dcB ..) AY),?_⟩
  rw[eq]
  exact c.add mh
 have gap:(AlmostLE Ceiling.v (max (e - a) (b - h)) 0):=by
  have u:AlmostLE Ceiling.v e a:=by
    have t:=(AlmostLE.refl e).congrMin er
    rw[min_self] at t
    exact t.trans (W5 (KJ ..))
  have v:AlmostLE Ceiling.v b h:=by
    have t:=ph.congrMax (AlmostLE.refl h)
    rwa [max_self] at t
  have t:=(u.balance (show (e - a) - 0<=e - a by rw[sub_zero])).congrMax
    (v.balance (show (b - h) - 0<=b - h by rw[sub_zero]))
  rwa [max_self] at t
 have caps:(0<(z.n:(ND ℝ)))/\(0<=a/\a<=z.QI^4) ∧
    b<=z.QI^4 /\ |a| <= (z.n:(ND ℝ))^2 /\ |b| <= (z.n:(ND ℝ))^2:=by
  have d:Much Ceiling.v 1 z.QI:=by
    rw[z.jc]
    exact (Ej_gap (show 50<55 by decide)).shrink (HQ _).1
  have n:Much Ceiling.v 1 (z.n:Hy ℝ):=by
    rw[z.facts.2.1]
    exact (Q_gap (show 510000001<1000000000 by decide)).shrink (castEj_mod (j:=50))
  have u:2<=z.QI:=z.jc.symm ▸ dcC 55
  have v:=zero_lt_two.trans_le u
  have p:=zero_lt_two.trans_le z.uA
  have y:=le_self_pow₀ (one_le_two.trans u) (show 4≠0 by decide)
  have w:=le_self_pow₀ (one_le_two.trans z.uA) (show 2≠0 by decide)
  exact ⟨p,⟨mm.1,(d.leftDrop mm.2.1 v).trans y⟩,(d.leftDrop mm.2.2 v).trans y,
    (n.leftDrop mm.2.1.abs p).trans w,(n.leftDrop mm.2.2.abs p).trans w⟩
 let loss:=max (e - a) (b - h)+z.tix
 have low:(AlmostLE Ceiling.v loss 0):=by
  have n:Much Ceiling.v 1 (z.n:Hy ℝ):=by
    rw[z.facts.2.1]
    exact (Q_gap (show 510000001<1000000000 by decide)).shrink (castEj_mod (j:=50))
  have q:=(n.trans_grow (M4 (U5 _) (YZ XZ))).invTiny
  have u:Ceiling.Tiny z.tix:=by
    rw[z.weather.2.2.2.2,pow_two]
    exact q.mul_bounded q.grow
  have t:=gap.add (C5 u).le
  rwa [add_zero] at t
 suffices z.Open /\ ∀ seed:z.Ticket,
    f.Print (f.uU e h seed) ∧
    e - z.rate (f.uU e h seed)<=loss/\z.fee (f.uU e h seed) - h<=loss by
  obtain ⟨start,check⟩:=this
  obtain ⟨q,ea',pb'⟩:=check (Classical.choice (DH start))
  refine ⟨start,q,?_⟩
  exact ⟨low.balance (ea'.trans_eq (sub_zero _).symm),
    low.balance (pb'.trans_eq (sub_zero _).symm)⟩
 have retail:=z.retail
 have score:=z.score
 have wide:=fit.widths
 have box:=fit.box
 unfold loss
 (revert s;revert caps;revert pb;revert ea;revert box;revert wide;revert score;revert retail;refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start z.p) f) e) r) p) h) a) b) _).use ?_)
 intro w retail score wide box ea pb caps back
 dsimp only at retail score wide box ea pb caps back ⊢
 exact zQy w.1.1.1.1.1.1.1.2 w.1.1.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2 retail score (λ x=>(wide x).2) box ea pb caps back
end EllipticRank.Casting.Advert
end
end OAI.NumberTheory
end
