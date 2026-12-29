import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B028
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ:Type w₁) where
  data:Env Γ
  holds:(j:Stage) → (Sample → Γ) → Prop
  valid : ∃ j s,Models j data s ∧ holds j s
  move : ∀ {j s},holds j s → ∀ r:Reidx j,holds r.stage (fun i => s (r i))
private abbrev wdBase:CapturePack Unit where
  data:=empty
  holds _ _:=True
  valid := ⟨.first,_,models_empty,trivial⟩
  move _ _:=trivial
private noncomputable abbrev wdPush {Γ:Type w₁} (b:CapturePack Γ) (F:Γ → Type w₂)
    {I:Obj.{w₂}} (x:I)
    (hr : ∀ j s,b.holds j s → Rep j I (fun i => F (s i)):=by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    CapturePack (Sigma F) where
  data:=push _ F _ b.data x
  holds j u:=b.holds j (fun i => (u i).1) ∧ Rep j x (fun i => (u i).2)
  valid:=by
    obtain ⟨j,s,m,h⟩ := b.valid
    obtain ⟨r,y,k⟩ := (hr j s h).exists_rep x
    exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
  move h r := ⟨b.move h.1 r,h.2.reidx r⟩
private noncomputable abbrev wdRead {Γ:Type w₁} (b:CapturePack Γ) (F:Γ → Type w₂)
    (f : ∀ u,F u) {I:Obj.{w₂}}
    (hr : ∀ j s,b.holds j s → Rep j I (fun i => F (s i)):=by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    I:=read _ F f b.data I (by
      obtain ⟨j,s,m,h⟩ := b.valid
      exact fits _ _ _ _ _ _ m (hr j s h))
end
-- OAI.NumberTheory.EllipticRank.Rebase.Arbor
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq
namespace Arbor
open Classical
abbrev Card (l r:ℕ):=Σ d:Fin (l+1),Fin (r^d.val)
def table {X:Type} [AddCommGroup X] (r:ℕ) (a:ℕ → X) :
    ℕ → ℕ → ℕ → X
  | 0,_,i => a i
  | d+1,c,i =>
    let x:=table r a d (c / r) (2*i)
    x + (c % r) • (table r a d (c / r) (2*i+1) - x)
variable {X:Type} [AddCommGroup X]
variable {W:Type} [Finite W] [Nonempty W]
set_option synthInstance.maxSize 2048 in
theorem grow (ok:X → Prop) (minus : ∀ x y,ok x → ok y → ok (x-y))
    (plus : ∀ x y,ok x → ok y → ∀ n:ℕ,ok (x + n • y))
    (l r:ℕ) (h:Nat.card W ≤ 2^l) (g:W → X) (a : ∀ w,ok (g w)) :
    ∃ f:Card l r → W → X,(∃ i,f i = g) ∧ ∀ i,
      (∃ x,ok x ∧ ∀ w,f i w = x) ∨
      ∃ b m:W → X,(∀ w,ok (b w)) ∧ (∀ w,ok (m w)) ∧
        (∀ w,f i w = b w ∨ f i w = b w + m w) ∧
        ∃ j:Fin r → Card l r,∀ t,(j t).1.val = i.1.val + 1 ∧
          ∀ w,f (j t) w = b w + t.val • m w:=by
  let lab:=Finite.equivFin W
  let ix w:=(lab w).val
  let root i:=g (Function.invFun ix i)
  let T:=table r root
  have good (d c i:ℕ):ok (T d c i):=by
    induction d generalizing c i with
    | zero => exact a _
    | succ d ih =>
      unfold T; rw [table]
      exact plus _ _ (ih ..) (minus _ _ (ih ..) (ih ..)) _
  refine ⟨fun i w => T i.1.val i.2.val (ix w / 2^i.1.val),⟨⟨0,⟨0,by simp⟩⟩,?_⟩,?_⟩
  · have inj:Function.Injective ix:=Fin.val_injective.comp lab.injective
    funext w; simp [T,table,root,Function.leftInverse_invFun inj w]
  rintro ⟨⟨d,hd⟩,⟨c,hc⟩⟩
  change c < r^d at hc
  rcases Nat.lt_or_eq_of_le (show d ≤ l by omega) with step | last
  · let k w:=ix w / 2^(d+1)
    right
    refine ⟨fun w => T d c (2*k w),
      fun w => T d c (2*k w+1) - T d c (2*k w),
      fun _ => good ..,fun _ => minus _ _ (good ..) (good ..),?_,
      (fun t => ⟨⟨d+1,by omega⟩,⟨t.val + r*c,?_⟩⟩),?_⟩
    · intro w
      have num:ix w / 2^d = 2*k w ∨ ix w / 2^d = 2*k w+1:=by
        unfold k; rw [pow_succ,← Nat.div_div_eq_div_mul]; omega
      rcases num with e|e <;> simp [e]
    · change _ < r^(d+1)
      rw [pow_succ']
      nlinarith [t.isLt]
    · intro t
      refine ⟨rfl,fun w => ?_⟩
      change table r root (d+1) (t.val+r*c) (k w) = _
      rw [table,Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt t.isLt),
        Nat.div_eq_of_lt t.isLt,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt t.isLt]
  · subst d
    left
    refine ⟨_,good l c 0,fun w => ?_⟩
    change T l c (ix w / 2^l) = _
    rw [Nat.div_eq_of_lt ((lab w).isLt.trans_le h)]
def Leaf (l r:(fixed ℕ)):NSA.Obj:=(readType _ (fun η => Card η.1.2 η.2) (push _ (fun _ => ℕ) _ (push _ (fun _ => ℕ) _ empty l) r))
open NSA.ShelfModel Filter
set_option maxHeartbeats 800000 in
private theorem repLeaf {j:Stage} {l r:fixed ℕ} {a b:Sample → ℕ}
    (hl:Rep j l a) (hr:Rep j r b) :
    Rep j (Leaf l r) (fun i => Card (a i) (b i)):=by
  unfold Leaf
  exact rep_readType _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty hl) hr)
def level {l r:(fixed ℕ)} (i:Leaf l r):(fixed ℝ) :=
  wdRead (wdPush (wdPush (wdPush wdBase (fun _ => ℕ) l (fun j _ _ => rep_std j ℕ))
    (fun _ => ℕ) r (fun j _ _ => rep_std j ℕ))
    (fun η => Card η.1.2 η.2) i (fun _ _ h => repLeaf h.1.2 h.2))
    (fun _ => ℝ) (fun η => (η.2.1.val:ℝ)) (fun j _ _ => rep_std j ℝ)
private theorem repLevel {j:Stage} {l r:Hy ℕ} {a b:Sample→ℕ}
    {i:Leaf l r} {X:∀ t,Card (a t) (b t)}
    (u:Rep j l a) (v:Rep j r b) (e:Rep j i X):
    Rep j (level i) (fun t=>((X t).1.val:ℝ)):=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty u) v) e)
set_option synthInstance.maxSize 2048 in
instance finite_leaf (l r):HFinite (Leaf l r):=by
  obtain ⟨j,a,b,hl,hr⟩ := pair_rep_hy l r
  exact ⟨(rep_finite (repLeaf hl hr)).mpr (Eventually.of_forall fun _ => by infer_instance)⟩
set_option synthInstance.maxSize 2048 in
theorem size_leaf (l:(fixed ℕ)) {r:(fixed ℕ)} (hr:0 < r) :
    (hcard (Leaf l r):(fixed ℝ)) ≤ (l+1:(fixed ℝ)) * ((r^l:(fixed ℕ)):(fixed ℝ)):=by
  obtain ⟨j,a,b,hl,hb⟩ := pair_rep_hy l r
  apply (ple (phnat (α:=ℝ) (rep_hcard (repLeaf hl hb)))
    (pm (pa (phnat hl) (po j)) (phnat (ppow hb hl)))).mpr
  filter_upwards [(plt (pz j) hb).mp hr] with i hi
  generalize a i = l' at *
  generalize b i = r' at *
  norm_cast
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,show (l'+1)*r'^l' = ∑ _i:Fin (l'+1),r'^l' by simp]
  exact Finset.sum_le_sum fun d _ => by
    rw [Fintype.card_fin]
    exact pow_le_pow_right₀ hi (Nat.le_of_lt_succ d.isLt)
end Arbor
namespace Params
open Arbor Classical NF NSA.ShelfModel Filter
open NSA.Pin21
variable (z:Params)
def OKs {p} (a:z.localMat p) := ∀ v,z.OkB (a v)
set_option synthInstance.maxSize 2048 in
theorem OKs.okLocal {z:Params} {p} {a:z.localMat p} (h:z.OKs a):z.OkLocal a:=by
  obtain ⟨j,K,L,P,A,_,_,hk,hl,hp,ha,_,_,_⟩ := FlightRep.getL z p a a a
  have hv:=rep_fin hk hp
  have hg:=rep_Gal hk
  have hm:=rep_mat hk hl hl
  have b:=(tr_all _ _ (fun v => z.OkB (a v))
    (fun i v => ∀ σ,Integral (A i v σ)) hv (by
      intro v r V hV
      have hB:=rep_ieval (hv.reidx r) ((rep_arr hg hm).reidx r) (ha.reidx r) hV
      refine tr_all _ _ _ _ (hg.reidx r) ?_
      intro σ s S hS
      have c:=rep_ieval ((hg.reidx r).reidx s) ((hm.reidx r).reidx s) (hB.reidx s) hS
      exact rep_OK ((hk.reidx r).reidx s) ((hl.reidx r).reidx s) ((hl.reidx r).reidx s) c)).mp h
  apply (FlightRep.ol hk hl hp ha).mpr
  filter_upwards [b] with t h
  intro v σ i j
  exact finEmb_norm_le_one (v.comp σ.toRingEquiv.toRingHom) ⟨_,h v σ i j⟩
open FlightRep
private def goodR {k:StationField} {L:Type} (x:Row k L):=∀ σ,Integral (x σ)
private def goodL {k:StationField} {L:Type} {p:Nat.Primes} (x:Box k L p):=∀ v,goodR (x v)
section
variable {z:Params} {j:Stage} {k:Sample→StationField} {L:Sample→Type}
  {p:HPrime} {q:Sample→Nat.Primes} {X:z.branch} {x:∀ i,Row (k i) (L i)}
  {A B M:z.localMat p} {a b m:∀ i,Box (k i) (L i) (q i)}
  (g:Rep j z.k k) (l:Rep j z.L L)
include g l
private lemma goodRow (h:Rep j X x):Tr j (z.OkB X) (fun i=>goodR (x i)):=
  tr_all _ _ (fun σ=>z.OK (X σ)) (fun i σ=>Integral (x i σ)) (rep_Gal g)
    (fun _ r _ w=>rep_OK (g.reidx r) (l.reidx r) (l.reidx r)
      (rep_ieval ((rep_Gal g).reidx r) ((rep_mat g l l).reidx r) (h.reidx r) w))
variable (u:Rep j p q)
include u
private lemma goodBox (h:Rep j A a):Tr j (z.OKs A) (fun i=>goodL (a i)):=
  tr_all _ _ (fun v=>z.OkB (A v)) (fun i v=>goodR (a i v)) (rep_fin g u)
    (fun _ r _ w=>goodRow (g.reidx r) (l.reidx r)
      (rep_ieval ((rep_fin g u).reidx r)
        ((rep_arr (rep_Gal g) (rep_mat g l l)).reidx r) (h.reidx r) w))
private lemma maskRep {S:IPred (z.k.fin p)} {s:∀ i,FinEmb (k i).K (q i)→Prop}
    (h:Rep j S s):
    Rep j (z.mask S) (fun i v=>if s i v then (1:Row (k i) (L i)) else 0):=by
  have V:=rep_fin g u
  have U:=rep_Gal g
  have T:=rep_mat g l l
  have W:=rep_arr U T
  refine opack_rep _ _ _ _ _ _ V W ?_
  intro v r t e
  have d:=rep_truth (rep_ieval (V.reidx r) (rep_std r.stage Prop) (h.reidx r) e)
  obtain ⟨Y,w⟩:=(W.reidx r).exists_represented
    (fun i=>if s (r i) (t i) then 1 else 0)
  by_cases a:v∈S
  · rw [if_pos a]
    have hh:Rep r.stage (1:z.branch) _:=(rep_iconst U T (rep_matrixOne g l)).reidx r
    have y:(1:z.branch)=Y:=(hh.eq_iff w).mpr (by
      filter_upwards [d.mp a] with i hi
      exact (if_pos hi).symm)
    exact y.symm ▸ w
  · rw [if_neg a]
    have hh:Rep r.stage (0:z.branch) _:=(rep_iconst U T (rep_matrixZero g l l)).reidx r
    have y:(0:z.branch)=Y:=(hh.eq_iff w).mpr (by
      filter_upwards [(tr_not _ _ d).mp a] with i hi
      exact (if_neg hi).symm)
    exact y.symm ▸ w
private lemma atNum {n:Hy ℕ} {N:Sample→ℕ} (h:Rep j n N):
    Rep j (z.vertical p (z.natMat n))
      (fun i (_:FinEmb (k i).K (q i)) (_:(k i).K ≃ₐ[ℚ] (k i).K)=>
        (N i:(k i).K) • (1:Matrix (L i) (L i) (k i).K)):=
  rep_iconst (rep_fin g u) (rep_arr (rep_Gal g) (rep_mat g l l))
    (rep_iconst (rep_Gal g) (rep_mat g l l)
      (rep_matrixSMul g l l (rep_nn g h) (rep_matrixOne g l)))
variable {d r:Hy ℕ} {D R:Sample→ℕ} {F:Arr (Leaf d r) (z.localMat p)}
  {f:∀ i,Card (D i) (R i)→Box (k i) (L i) (q i)}
  {I:Leaf d r} {y:∀ i,Card (D i) (R i)}
  (w:∀ i,Finite (L i)) (h:Rep j d D) (v:Rep j r R) (e:Rep j F f) (o:Rep j I y)
include w h v e o
set_option maxHeartbeats 520000 in
private lemma numStep (c:Rep j B b) (n:Rep j M m):
    Tr j (∃ J:Arr (HFin r) (Leaf d r),∀ t,level (J t)=level I+1 ∧
        F (J t)=B+z.vertical p (z.natMat (hval t))*M)
      (fun i=>letI:=w i;letI:=Fintype.ofFinite (L i)
        ∃ J:Fin (R i)→Card (D i) (R i),∀ t,((J t).1.val:ℝ)=(y i).1.val+1 ∧
        f i (J t)=b i+(fun _ _=>(t.val:(k i).K) • (1:Matrix (L i) (L i) (k i).K))*m i):=by
  have Y:=repLeaf h v
  have T:=rep_hfin v
  have V:=rep_arr (rep_fin g u) (rep_arr (rep_Gal g) (rep_mat g l l))
  refine tr_ex _ _ _ _ (rep_arr T Y) ?_
  intro J s _ a
  refine tr_all _ _ _ _ (T.reidx s) ?_
  intro t r _ b
  have G:=(g.reidx s).reidx r
  have U:=(l.reidx s).reidx r
  have P:=(u.reidx s).reidx r
  have H:=(h.reidx s).reidx r
  have W:=(v.reidx s).reidx r
  have Z:=(Y.reidx s).reidx r
  have i:=rep_ieval ((T.reidx s).reidx r) Z (a.reidx r) b
  have t':=atNum G U P (rep_hval W b)
  have m':=loc G U P t' ((n.reidx s).reidx r) z.finite.out (fun i=>w (s (r i)))
  exact tr_and _ _ _ _
    ((repLevel H W i).eq_iff (pa (repLevel H W ((o.reidx s).reidx r)) (po _)))
    ((rep_ieval Z ((V.reidx s).reidx r) ((e.reidx s).reidx r) i).eq_iff
      (addL G U P ((c.reidx s).reidx r) m'))
set_option maxHeartbeats 550000 in
private lemma growPair (c:Rep j B b) (n:Rep j M m):
    Tr j (∃ s:IPred (z.k.fin p),z.OKs B ∧ z.OKs M ∧ F I=B+z.mask s*M ∧
        ∃ J:Arr (HFin r) (Leaf d r),∀ t,level (J t)=level I+1 ∧
          F (J t)=B+z.vertical p (z.natMat (hval t))*M)
      (fun i=>letI:=w i;letI:=Fintype.ofFinite (L i)
        ∃ s:FinEmb (k i).K (q i)→Prop,goodL (b i) ∧ goodL (m i) ∧
          f i (y i)=b i+(fun a=>if s a then 1 else 0)*m i ∧
          ∃ J:Fin (R i)→Card (D i) (R i),∀ t,((J t).1.val:ℝ)=(y i).1.val+1 ∧
          f i (J t)=b i+(fun _ _=>(t.val:(k i).K) • (1:Matrix (L i) (L i) (k i).K))*m i):=by
  have V:=rep_fin g u
  have T:=rep_arr V (rep_arr (rep_Gal g) (rep_mat g l l))
  have a:=rep_ieval (repLeaf h v) T e o
  refine tr_ex _ _ _ _ (rep_arr V (rep_std j Prop)) ?_
  intro S s _ t
  have G:=g.reidx s
  have U:=l.reidx s
  have P:=u.reidx s
  have f':=fun i=>w (s i)
  have C:=c.reidx s
  have N:=n.reidx s
  have Z:=loc G U P (maskRep G U P t) N z.finite.out f'
  exact tr_and _ _ _ _ (goodBox G U P C) (tr_and _ _ _ _ (goodBox G U P N)
    (tr_and _ _ _ _ ((a.reidx s).eq_iff (addL G U P C Z))
      (numStep G U P f' (h.reidx s) (v.reidx s) (e.reidx s) (o.reidx s) C N)))
private def pickNode {k:StationField} {L:Type} {p:Nat.Primes} {d r:ℕ}
    (w:Finite L) (f:Card d r→Box k L p) (i:Card d r):=
  letI:=w
  letI:=Fintype.ofFinite L
  (∃ x,goodR x ∧ f i=fun _=>x) ∨
  ∃ (b m:Box k L p) (s:FinEmb k.K p→Prop),goodL b ∧ goodL m ∧
    f i=b+(fun a=>if s a then 1 else 0)*m ∧
    ∃ J:Fin r→Card d r,∀ t,((J t).1.val:ℝ)=i.1.val+1 ∧
      f (J t)=b+(fun _ _=>(t.val:k.K) • (1:Matrix L L k.K))*m
private def node {z:Params} {p:HPrime} {d r:Hy ℕ} (F:Arr (Leaf d r) (z.localMat p)) (I:Leaf d r):=
  (∃ x,z.OkB x ∧ F I=z.atPrime p x) ∨
  ∃ (B M:z.localMat p) (s:IPred (z.k.fin p)),z.OKs B ∧ z.OKs M ∧ F I=B+z.mask s*M ∧
    ∃ J:Arr (HFin r) (Leaf d r),∀ t,level (J t)=level I+1 ∧
      F (J t)=B+z.vertical p (z.natMat (hval t))*M
set_option maxHeartbeats 580000 in
private lemma growNode:Tr j (node F I) (fun i=>pickNode (w i) (f i) (y i)):=by
  have V:=rep_fin g u
  have T:=rep_arr (rep_Gal g) (rep_mat g l l)
  have Y:=rep_arr V T
  have a:=rep_ieval (repLeaf h v) Y e o
  unfold node pickNode
  refine tr_or _ _ _ _ (tr_ex _ _ _ _ T ?_) (tr_ex _ _ _ _ Y ?_)
  · intro X s _ t
    exact tr_and _ _ _ _ (goodRow (g.reidx s) (l.reidx s) t)
      ((a.reidx s).eq_iff (rep_iconst (V.reidx s) (T.reidx s) t))
  · intro B s _ c
    refine tr_ex _ _ _ _ (Y.reidx s) ?_
    intro M r _ n
    exact growPair ((g.reidx s).reidx r) ((l.reidx s).reidx r) ((u.reidx s).reidx r)
      (fun i=>w (s (r i))) ((h.reidx s).reidx r) ((v.reidx s).reidx r)
      ((e.reidx s).reidx r) ((o.reidx s).reidx r) (c.reidx r) n
end
set_option maxHeartbeats 500000 in
private lemma ordinaryGrow {fld:StationField} {L:Type} {p:Nat.Primes} {l r:ℕ}
    (fin:Finite L) (g:Box fld L p) (h:Nat.card (FinEmb fld.K p)≤2^l) (a:goodL g):
    ∃ f:Card l r→Box fld L p,(∃ i,f i=g) ∧ ∀ i,pickNode fin f i:=by
  letI:=fin
  letI:=Fintype.ofFinite L
  let ok (b:(fld.K ≃ₐ[ℚ] fld.K) → Matrix L L fld.K) :=
    ∀ σ i j,IsIntegral ℤ (b σ i j)
  obtain ⟨f,e,k⟩ := Arbor.grow ok
    (fun x y xx yy σ i j => (xx σ i j).sub (yy σ i j))
    (fun x y xx yy m σ i j => (xx σ i j).add (by
      change IsIntegral ℤ (m • y σ i j)
      rw [nsmul_eq_mul]
      exact (isIntegral_natCast _).mul (yy σ i j))) l r h g a
  refine ⟨f,e,fun i => ?_⟩
  rcases k i with ⟨x,hx,h⟩ | ⟨b,m,bm,mm,t,j,J⟩
  · exact .inl ⟨x,hx,funext h⟩
  right
  refine ⟨b,m,(fun w => f i w ≠ b w),bm,mm,?_,j,fun t => ⟨by rw [(J t).1]; simp,?_⟩⟩
  · funext w
    rw [Pi.add_apply,Pi.mul_apply]
    split
    · rw [one_mul]; exact (t w).resolve_left ‹_›
    · rw [zero_mul,add_zero]; exact not_not.mp ‹_›
  · funext w σ
    simp only [(J t).2 w,Pi.add_apply,Pi.mul_apply,Pi.smul_apply]
    rw [smul_mul_assoc,one_mul,Nat.cast_smul_eq_nsmul]
set_option maxHeartbeats 620000 in
private lemma growRep {z:Params} {j:Stage} {k:Sample→StationField} {L:Sample→Type}
    {p:HPrime} {q:Sample→Nat.Primes} {d r:Hy ℕ} {D R:Sample→ℕ}
    {A:z.localMat p} {a:∀ i,Box (k i) (L i) (q i)}
    (g:Rep j z.k k) (l:Rep j z.L L) (u:Rep j p q) (h:Rep j d D) (v:Rep j r R)
    (t:Rep j A a) (w:∀i,Finite (L i)) (b:hcard (z.k.fin p)≤2^d) (y:z.OKs A):
    ∃ F:Arr (Leaf d r) (z.localMat p),(∃ i,F i=A) ∧ ∀ i,node F i:=by
  have T:=repLeaf h v
  have W:=rep_fin g u
  have U:=rep_arr W (rep_arr (rep_Gal g) (rep_mat g l l))
  refine (tr_ex _ _ _ (fun i f=>(∃ a',f a'=a i) ∧ ∀ a',pickNode (w i) f a') (rep_arr T U) ?_).mpr ?_
  · intro F s _ e
    have H:=T.reidx s
    refine tr_and _ _ _ _ (tr_ex _ _ _ _ H ?_) (tr_all _ _ _ _ H ?_)
    · intro I r _ o
      exact (rep_ieval (H.reidx r) ((U.reidx s).reidx r) (e.reidx r) o).eq_iff ((t.reidx s).reidx r)
    · intro I r _ o
      exact growNode ((g.reidx s).reidx r) ((l.reidx s).reidx r) ((u.reidx s).reidx r)
        (fun i=>w (s (r i))) ((h.reidx s).reidx r) ((v.reidx s).reidx r) (e.reidx r) o
  · filter_upwards [(ple (rep_hcard W) (ppow (rep_std j (2:ℕ)) h)).mp b,
      (goodBox g l u t).mp y] with i hi yi
    exact ordinaryGrow (w i) (a i) hi yi
set_option maxHeartbeats 460000 in
theorem grow {p} (l r:(fixed ℕ)) (h:hcard (z.k.fin p) ≤ 2^l)
    {g:z.localMat p} (a:z.OKs g) :
    ∃ f:Arr (Leaf l r) (z.localMat p),(∃ i,f i = g) ∧ ∀ i,
      (∃ x,z.OkB x ∧ f i = z.atPrime p x) ∨
      ∃ (b m:z.localMat p) (s:IPred (z.k.fin p)),z.OKs b ∧ z.OKs m ∧
        f i = b + z.mask s * m ∧
        ∃ j:Arr (HFin r) (Leaf l r),∀ t,level (j t) = level i + 1 ∧
          f (j t) = b + z.vertical p (z.natMat (hval t)) * m:=by
  let C:=ad (ad (ad (ad (ad (ad start z.k) z.L) p) l) r) g
  obtain ⟨j,s,w⟩:=((ask C (HFinite z.L)).keep z.finite).ok
  exact growRep (z:=z) w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
    (fun i=>(s i).2) h a
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.EllipticRank.XTR.Stage.Attr
-- Proof automation only. See the separate dependency ledger.
-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Moments
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta.Moments
open Set MeasureTheory Filter
variable {𝕜:Type*} [RCLike 𝕜]
abbrev I:=Icc (0:ℝ) 1
structure Moment (n:ℕ) (f:ℝ → 𝕜) (v:𝕜):Prop where
  cont:ContinuousOn (fun x:ℝ ↦ (x:𝕜)^n * f x) I
  val:((n+2:𝕜)*(n+1)) * (∫ x in (0:ℝ)..1,(x:𝕜)^n * f x) = v
namespace Moment
variable {n:ℕ} {f g:ℝ → 𝕜} {a b:𝕜}
lemma int (h:Moment n f a):IntervalIntegrable (fun x:ℝ ↦ (x:𝕜)^n * f x) volume (0:ℝ) 1 :=
  h.cont.intervalIntegrable_of_Icc zero_le_one
lemma add (hf:Moment n f a) (hg:Moment n g b):Moment n (fun x ↦ f x + g x) (a+b) where
  cont:=by simp only [mul_add]; exact hf.cont.add hg.cont
  val:=by
    rw [← hf.val,← hg.val]
    simp only [mul_add,intervalIntegral.integral_add hf.int hg.int]
lemma sub (hf:Moment n f a) (hg:Moment n g b):Moment n (fun x ↦ f x - g x) (a-b) where
  cont:=by simp only [mul_sub]; exact hf.cont.sub hg.cont
  val:=by simp only [mul_sub,intervalIntegral.integral_sub hf.int hg.int,hf.val,hg.val]
lemma smul (c:𝕜) (hf:Moment n f a):Moment n (fun x ↦ c * f x) (c*a):=by
  constructor <;> simp only [mul_left_comm _ c]
  · exact continuousOn_const.mul hf.cont
  · rw [intervalIntegral.integral_const_mul,mul_left_comm _ c,hf.val]
lemma div (c:𝕜) (hf:Moment n f a):Moment n (fun x ↦ f x / c) (a/c):=by
  simpa only [div_eq_inv_mul] using hf.smul c⁻¹
lemma reval (hf:Moment n f a) (e:a = b):Moment n f b:=e ▸ hf
lemma cast {f:ℝ → ℝ} {a:ℝ} (hf:Moment n f a) :
    Moment n (fun x ↦ (f x:ℂ)) (a:ℂ) where
  cont:=by simpa [Function.comp_def] using (Complex.continuous_ofReal.comp_continuousOn hf.cont)
  val:=by rw [← hf.val]; simp [← intervalIntegral.integral_ofReal]
lemma tsum_both {ι:Type*} [Countable ι] {F:ι → ℝ → 𝕜} {v:ι → 𝕜} {u:ι → ℝ}
    (hm : ∀ i,Moment n (F i) (v i)) (hu:Summable u)
    (hb : ∀ i,∀ x ∈ I,‖(x:𝕜)^n * F i x‖ ≤ u i) :
    Moment n (fun x ↦ ∑' i,F i x) (∑' i,v i) ∧ Summable v:=by
  have aeI : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1),x ∈ I :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Ioc_subset_Icc_self hx
  have hs:HasSum (fun i ↦ ∫ x in (0:ℝ)..1,(x:𝕜)^n * F i x)
      (∫ x in (0:ℝ)..1,(x:𝕜)^n * ∑' i,F i x):=by
    simp only [intervalIntegral.integral_of_le zero_le_one,← tsum_mul_left]
    refine hasSum_integral_of_dominated_convergence (fun i _ ↦ u i)
      (fun i ↦ (hm i).int.1.aestronglyMeasurable) (fun i ↦ aeI.mono fun _ hx ↦ hb i _ hx)
      (Eventually.of_forall (fun _ ↦ hu)) (integrable_const _) (aeI.mono fun x hx ↦ ?_)
    exact (hu.of_norm_bounded (fun i ↦ hb i _ hx)).hasSum
  have hv:=(hs.mul_left _).congr_fun fun i ↦ (hm i).val.symm
  refine ⟨⟨?_,hv.tsum_eq.symm⟩,hv.summable⟩
  simp only [← tsum_mul_left]
  exact continuousOn_tsum (fun i ↦ (hm i).cont) hu hb
end Moment
private lemma real_unique {f:ℝ → ℝ} (hc:ContinuousOn f I)
    (h : ∀ n:ℕ,∫ x in (0:ℝ)..1,(x^2)^n * f x = 0) {x:ℝ} (hx:x ∈ I) :
    f x = 0:=by
  by_contra hn
  let L := ∫ x in (0:ℝ)..1,(f x)^2
  have hp:0 < L :=
    intervalIntegral.integral_pos zero_lt_one (hc.pow _) (fun _ _ ↦ sq_nonneg _)
      ⟨_,hx,sq_pos_of_ne_zero hn⟩
  have hi (p:Polynomial ℝ) :
      IntervalIntegrable (fun x ↦ p.eval (x^2) * f x) volume 0 1 :=
    ((p.continuous.comp (continuous_id'.pow _)).continuousOn.mul hc).intervalIntegrable_of_Icc
      zero_le_one
  have hz (p:Polynomial ℝ) : ∫ x in (0:ℝ)..1,p.eval (x^2) * f x = 0:=by
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simp only [Polynomial.eval_add,add_mul,intervalIntegral.integral_add (hi p) (hi q),
        ih,jh,add_zero]
    | monomial n a =>
      simp only [Polynomial.eval_monomial,mul_assoc,intervalIntegral.integral_const_mul,
        h,mul_zero]
  have hsqrt:MapsTo Real.sqrt I I:=by
    rintro y ⟨h0,h1⟩
    exact ⟨Real.sqrt_nonneg _,by simpa using Real.sqrt_le_sqrt h1⟩
  obtain ⟨p,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 _
    (hc.comp Real.continuous_sqrt.continuousOn hsqrt) (√(L/2)) (by positivity)
  have hh:L ≤ L/2:=calc
    _ ≤ ∫ y in (0:ℝ)..1,2 * (p.eval (y^2) * f y) + L/2:=by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hc.pow 2).intervalIntegrable_of_Icc zero_le_one)
        (((hi p).const_mul _).add intervalIntegrable_const) ?_
      rintro y ⟨hy,hy'⟩
      have he:=hq (y^2) ⟨sq_nonneg _,by nlinarith only [hy,hy']⟩
      simp only [Function.comp_apply,Real.sqrt_sq hy] at he
      have e:=pow_le_pow_left₀ (abs_nonneg _) he.le 2
      rw [sq_abs,Real.sq_sqrt (by positivity)] at e
      nlinarith only [e,sq_nonneg (p.eval (y^2))]
    _ = _:=by
      rw [intervalIntegral.integral_add ((hi p).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul,hz]
      simp
  linarith only [hp,hh]
lemma moment_unique {f g:ℝ → ℂ}
    (h : ∀ n:ℕ,∃ v,Moment (2*n+2) f v ∧ Moment (2*n+2) g v)
    {x:ℝ} (hx:x ∈ Ioc 0 1):f x = g x:=by
  let d (x):=f x - g x
  have hd (n):Moment (2*n+2) d 0:=by
    obtain ⟨v,hf,hg⟩ := h n
    exact (hf.sub hg).reval (sub_self _)
  let e (y:ℝ):=(y:ℂ)^2 * d y
  have hc:ContinuousOn e I:=(hd 0).cont
  have hh (L:ℂ →L[ℝ] ℝ):L (e x) = 0:=by
    refine real_unique (L.continuous.comp_continuousOn hc) ?_ (Ioc_subset_Icc_self hx)
    intro n
    have he (y:ℝ):(y^2)^n * (L ∘ e) y = L ((y:ℂ)^(2*n+2)*d y):=by
      rw [Function.comp_apply,← smul_eq_mul,← map_smul]
      simp [e,pow_add,pow_mul,mul_assoc]
    simp only [he]
    erw [L.intervalIntegral_comp_comm (hd n).int,
      (mul_eq_zero.mp (hd n).val).resolve_left (by norm_cast),map_zero]
  have h0:e x = 0:=Complex.ext (hh Complex.reCLM) (hh Complex.imCLM)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.1.ne')))
end OAI.NumberTheory.RankCircuits.Zeta.Moments
end
end
-- OAI.NumberTheory.RankCircuits.Bose.Hinge
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose.Hinge
open MeasureTheory Filter Complex
open scoped RealInnerProductSpace ComplexConjugate
private def φ (t:ℝ):=exp (t*I)
private def J (t:ℝ):=1 + t*I - φ t
private theorem kernel (t:ℝ) :
    (∫ a in Set.Ioi (0:ℝ),(max 0 (t-a):ℝ) * φ a) = J (max 0 t):=by
  rcases le_or_gt t 0 with h | h
  · rw [max_eq_left h,show J 0 = 0 by simp [J,φ]]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro a ha
    rw [max_eq_left (sub_nonpos.mpr (le_trans h (Set.mem_Ioi.mp ha).le))]
    simp
  let f (a:ℝ) := -(1 + ((t-a:ℝ):ℂ)*I) * φ a
  rw [max_eq_right h.le,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc 0 t ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self) ?_,
    ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f)]
  · simp [f,J,φ]
    ring
  · intro a ha
    rw [max_eq_right (sub_nonneg.mpr ((Set.uIcc_of_le h.le ▸ ha :
      a ∈ Set.Icc 0 t)).2)]
    have hl:=((((hasDerivAt_id' a).const_sub t).ofReal_comp.mul_const I).const_add 1).neg
    have he:=((hasDerivAt_id' a).ofReal_comp.mul_const I).cexp
    convert! hl.mul he using 1
    dsimp [φ]
    push_cast
    linear_combination (t-a) * exp (a*I) * I_sq
  · apply Continuous.intervalIntegrable
    unfold φ
    fun_prop
  · intro a ha
    have hl:t ≤ a:=le_of_not_ge (fun h => ha.2 ⟨ha.1,h⟩)
    rw [max_eq_left (sub_nonpos.mpr hl)]; simp
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]
def Transform (μ:Measure E) (f:E → ℝ → ℝ) :=
  (∀ᵐ k ∂μ,k ≠ 0) ∧ ∀ x a,0 < a →
    Integrable (fun k => max 0 (⟪x,k⟫ - a)) μ ∧
    (∫ k,max 0 (⟪x,k⟫ - a) ∂μ) = f x a
variable [BorelSpace E]
variable {μ:Measure E} [SFinite μ] {f:E → ℝ → ℝ}
private def A (f:E → ℝ → ℝ) (x:E) :=
  ∫ a in Set.Ioi 0,f x a * φ a
private def B (f:E → ℝ → ℝ) (x:E):=A f x + conj (A f (-x))
private theorem half (h:Transform μ f)
    (x:E) (hi:IntegrableOn (f x) (Set.Ioi 0)) :
    Integrable (fun k => J (max 0 ⟪x,k⟫)) μ ∧
    (∫ k,J (max 0 ⟪x,k⟫) ∂μ) = A f x:=by
  have ha:=ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))
  let g a k:=(max 0 (⟪x,k⟫ - a):ℝ) * φ a
  have hig:Integrable (Function.uncurry g) ((volume.restrict (Set.Ioi 0)).prod μ):=by
    rw [integrable_prod_iff (by unfold Function.uncurry g φ; fun_prop)]
    refine ⟨ha.mono fun a ha => (h.2 x a ha).1.ofReal.mul_const (φ a),hi.integrable.congr ?_⟩
    filter_upwards [ha] with a ha
    rw [← (h.2 x a ha).2]
    simp [Function.uncurry,g,φ,abs_of_nonneg]
  simp_rw [← kernel]
  refine ⟨hig.integral_prod_right,(integral_integral_swap hig).symm.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [ha] with a ha
  simp only [g,integral_mul_const,integral_complex_ofReal,(h.2 x a ha).2]
private theorem transform_J (h:Transform μ f)
    (hi : ∀ x,IntegrableOn (f x) (Set.Ioi 0)) (x:E) :
    Integrable (fun k => J ⟪x,k⟫) μ ∧
    (∫ k,J ⟪x,k⟫ ∂μ) = B f x:=by
  have e k:J ⟪x,k⟫ = J (max 0 ⟪x,k⟫) + conj (J (max 0 ⟪-x,k⟫)):=by
    rw [inner_neg_left]
    rcases le_total 0 ⟪x,k⟫ with h | h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
      simp [J,φ]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
      simp [J,φ,← exp_conj]
  obtain ⟨hp,ep⟩ := half h x (hi _)
  obtain ⟨hn,en⟩ := half h (-x) (hi _)
  have hz:Integrable (fun k => conj (J (max 0 ⟪-x,k⟫))) μ:=conjCLE.toContinuousLinearMap.integrable_comp hn
  simp_rw [e]
  exact ⟨hp.add hz,by rw [integral_add hp hz,integral_conj,ep,en]; rfl⟩
open scoped NNReal
private def weight (t:ℝ):ℝ≥0 := ⟨2-2*Real.cos t,by linarith [Real.cos_le_one t]⟩
private theorem weight_φ (t s:ℝ) :
    (weight t) • (φ s) = J (s+t) + J (s-t) - 2 * J s:=by
  have e:(weight t:ℂ) = 2 - φ t - φ (-t):=by
    change (↑(2 - 2 * Real.cos t):ℂ) = _
    unfold φ
    rw [exp_mul_I,exp_mul_I]
    push_cast
    rw [cos_neg,sin_neg]
    ring
  rw [NNReal.smul_def,real_smul,e]
  simp only [J,φ,sub_eq_add_neg,ofReal_add,ofReal_neg,add_mul,exp_add]
  ring
private def shade (μ:Measure E) (x:E):=μ.withDensity (fun k => weight ⟪x,k⟫)
private theorem continuous_weight:Continuous weight :=
  Continuous.subtype_mk (by fun_prop) _
private theorem Transform.shade_formula (h:Transform μ f)
    (hi : ∀ x,IntegrableOn (f x) (Set.Ioi 0)) (x:E) :
    IsFiniteMeasure (shade μ x) ∧
    ∀ y,charFun (shade μ x) y = B f (y+x) + B f (y-x) - 2 * B f y:=by
  have hw:Measurable fun k => weight ⟪x,k⟫ :=
    continuous_weight.measurable.comp (by fun_prop)
  have both y:Integrable (fun k => φ ⟪k,y⟫) (shade μ x) ∧
      charFun (shade μ x) y = B f (y+x) + B f (y-x) - 2 * B f y:=by
    unfold Hinge.shade
    rw [charFun_apply]
    change Integrable _ _ ∧ (∫ k,φ ⟪k,y⟫ ∂(μ.withDensity (fun k => weight ⟪x,k⟫))) = _
    rw [integrable_withDensity_iff_integrable_smul hw,
      integral_withDensity_eq_integral_smul hw]
    have e k:weight ⟪x,k⟫ • φ ⟪k,y⟫ =
        J ⟪y+x,k⟫ + J ⟪y-x,k⟫ - 2 * J ⟪y,k⟫ := by
      rw [show ⟪k,y⟫ = ⟪y,k⟫ by exact real_inner_comm ..,weight_φ,inner_add_left,inner_sub_left]
    simp_rw [e]
    obtain ⟨hp,ep⟩ := transform_J h hi (y+x)
    obtain ⟨hn,en⟩ := transform_J h hi (y-x)
    obtain ⟨hy,ey⟩ := transform_J h hi y
    refine ⟨(hp.add hn).sub (hy.const_mul _),?_⟩
    rw [integral_sub,integral_add hp hn,integral_const_mul,ep,en,ey]
    · exact hp.add hn
    · exact hy.const_mul _
  refine ⟨?_,fun y => (both y).2⟩
  simpa [φ,integrable_const_iff] using (both 0).1
private def lit (x:E) := {k | weight ⟪x,k⟫ ≠ 0}
omit [SFinite μ] in
private theorem restrict_lit (x:E) :
    μ.restrict (lit x) =
      (shade μ x).withDensity (fun k => (weight ⟪x,k⟫:ENNReal)⁻¹):=by
  classical
  have hm:Measurable (fun k => weight ⟪x,k⟫) :=
    continuous_weight.measurable.comp (by fun_prop)
  have hml:MeasurableSet (lit x):=(measurableSet_eq_fun hm measurable_const).compl
  have e:=withDensity_indicator (μ:=μ) hml 1
  rw [withDensity_one] at e
  rw [← e,shade,← withDensity_mul]
  · apply congrArg
    funext k
    by_cases h:weight ⟪x,k⟫ = 0
    · simp [lit,h]
    · simp [lit,h,ENNReal.mul_inv_cancel]
  · exact hm.coe_nnreal_ennreal
  · exact hm.coe_nnreal_ennreal.inv
open TopologicalSpace
variable [SecondCountableTopology E] [CompleteSpace E]
theorem Transform.unique {ν:Measure E} [SFinite ν] (h:Transform μ f)
    (hn:Transform ν f) (hi : ∀ x,IntegrableOn (f x) (Set.Ioi 0)) :
    μ = ν:=by
  have eq (x:E):shade μ x = shade ν x:=by
    obtain ⟨_,e⟩ := h.shade_formula hi x
    obtain ⟨_,e'⟩ := hn.shade_formula hi x
    exact Measure.ext_of_charFun (funext fun y => by rw [e,e'])
  have cov k (hk:k ≠ (0:E)):k ∈ ⋃ n,lit (denseSeq E n):=by
    rw [Set.mem_iUnion]
    by_contra! hc
    have hzero (x:E):weight ⟪x,k⟫ = 0 :=
      (denseRange_denseSeq E).induction_on x
        (isClosed_eq (continuous_weight.comp (by fun_prop)) continuous_const)
        (fun n => not_not.mp (hc n))
    have hπ:=hzero ((Real.pi / ‖k‖^2) • k)
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (by positivity)] at hπ
    have:=congrArg NNReal.toReal hπ
    change 2 - 2 * Real.cos Real.pi = 0 at this
    norm_num at this
  rw [← Measure.restrict_eq_self_of_ae_mem (h.1.mono cov),
    ← Measure.restrict_eq_self_of_ae_mem (hn.1.mono cov),
    Measure.restrict_iUnion_congr]
  intro n
  rw [restrict_lit,restrict_lit,eq]
end Hinge
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.RankCircuits.Pas.CRT
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Real Square Filter
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
omit [NumberField K] in
lemma fin_same_below {q:Nat.Primes} (v:FinEmb K p) (w:FinEmb K q)
    (h : ∀ a,‖v a‖ = ‖w a‖):p = q:=by
  have e:=h p.val
  rw [map_natCast,map_natCast,cp_norm_p] at e
  have lt : ‖(p.val:Cp q)‖ < 1:=by
    rw [← e]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  have d:=cp_norm_nat_lt.mp lt
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp d).symm)
lemma small_lift [PlaceAPI] (d:ℕ) (x:FinEmb K p → K)
    (h : ∀ v:FinEmb K p,‖v (x v)‖ ≤ 1)
    (hx : ∀ v w:FinEmb K p,(∀ a,‖v a‖ = ‖w a‖) → x v = x w) :
    ∃ y:K,IsIntegral ℤ y ∧
      (∀ σ:Arch K,‖σ y‖ ≤ exp (adelicCost K + d * log p.val)) ∧
      (∀ v:FinEmb K p,‖v (y - x v)‖ ≤ (p.val:ℝ)⁻¹ ^ d):=by
  let b:Place K → K
    | .arch _ => 0
    | .fin ⟨q,w⟩ => if he:q = p then x (he ▸ w) else 0
  have bf : ∀ᶠ v in cofinite,b v = 0:=by
    filter_upwards [(Set.finite_range (fun v:FinEmb K p => Place.fin ⟨p,v⟩)).compl_mem_cofinite]
    rintro (σ|⟨q,w⟩) v
    · rfl
    by_cases e:q=p
    · subst q; exact (v ⟨_,rfl⟩).elim
    simp [b,e]
  have bu : ∀ {v w:Place K},v.abs = w.abs → b v = b w:=by
    rintro (σ|⟨q,v⟩) (τ|⟨r,w⟩) e
    · rfl
    · exact (Divisor.arch_fin_ne _ _ e).elim
    · exact (Divisor.arch_fin_ne _ _ e.symm).elim
    have he : ∀ a,‖v a‖ = ‖w a‖ := DFunLike.congr_fun e
    obtain rfl:=fin_same_below v w he
    by_cases eq:q=p
    · subst q; simpa [b] using hx v w he
    simp [b,eq]
  let a:Divisor K:=Divisor.arch (adelicCost K) + Divisor.prin ((p.val:K)^d)
  obtain ⟨y,_,hy⟩ := PlaceAPI.approx a (by simp [a,-Divisor.prin_pow]) b bf bu
  have pp:(p.val:K)^d ≠ 0:=pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
  have arch (σ:Arch K) : ‖σ y‖ ≤ exp (adelicCost K + d * log p.val):=by
    have u:=hy (.arch σ)
    simp only [b,a,sub_zero,Divisor.add_apply,Divisor.arch_arch,Divisor.prin_apply] at u
    change ‖σ y‖ ≤ exp (_ + log ‖σ _‖) at u
    simpa [Real.log_pow] using u
  have fin {q} (v:FinEmb K q) :
      ‖v (y - b (.fin ⟨q,v⟩))‖ ≤ ‖(p.val:Cp q)‖^d:=by
    have u:=hy (.fin ⟨q,v⟩)
    simp only [a,Divisor.add_apply,Divisor.arch_fin,zero_add,Divisor.prin_apply] at u
    change ‖v _‖ ≤ exp (log ‖v _‖) at u
    rw [exp_log (norm_pos_iff.mpr ((map_ne_zero v).mpr pp)),map_pow,map_natCast,norm_pow] at u
    exact u
  have cost:(Divisor.arch (adelicCost K + d * log p.val)).Cost y:=by
    rintro (σ|⟨q,v⟩)
    · exact arch σ
    rw [Divisor.arch_fin,exp_zero]
    change ‖v y‖ ≤ 1
    rw [← sub_add_cancel y (b (.fin ⟨q,v⟩)),map_add]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      ((fin v).trans (pow_le_one₀ (norm_nonneg _) ?_)) ?_)
    · rw [cp_norm_nat]; simpa using Padic.norm_int_le_one (p:=q.val) p.val
    · by_cases e:q=p
      · subst q; simpa [b] using h v
      · simp [b,e]
  exact ⟨y,(Divisor.cost_arch.mp cost).1,arch,fun v => by simpa [b,cp_norm_p] using fin v⟩
lemma small_lift_matrix [PlaceAPI] {I J:Type*} [Finite I] [Finite J] [Nonempty J]
    (d:ℕ) (X:FinEmb K p → Matrix I J K)
    (h : ∀ (v:FinEmb K p) i j,‖v (X v i j)‖ ≤ 1)
    (hx : ∀ v w:FinEmb K p,(∀ a,‖v a‖ = ‖w a‖) → X v = X w) :
    ∃ Y:Matrix I J K,Integral Y ∧
      rowHt Y ≤ adelicCost K + d * log p.val + log (Nat.card J) ∧
      (∀ (v:FinEmb K p) i j,
        ‖v (Y i j - X v i j)‖ ≤ (p.val:ℝ)⁻¹ ^ d):=by
  choose y ok arch fin using fun i j =>
    small_lift d (fun v => X v i j) (fun v => h v i j) (fun v w e => by rw [hx v w e])
  refine ⟨Matrix.of y,ok,?_,fun v i j => fin i j v⟩
  let:=Fintype.ofFinite J
  rw [rowHt_le,Nat.card_eq_fintype_card]
  refine ⟨?_,fun σ i => ?_⟩
  · have a:0 ≤ log p.val:=log_nonneg (by exact_mod_cast p.prop.one_lt.le)
    have b:0 ≤ log (Fintype.card J):=log_nonneg (by exact_mod_cast Fintype.card_pos)
    have:=rdLog_nonneg K
    unfold adelicCost; positivity
  · rw [exp_add,exp_log (by positivity),mul_comm]
    exact (Finset.sum_le_sum (fun j _ => arch i j σ)).trans_eq (by simp)
end OAI.NumberTheory.RankCircuits.Pas
end
end
-- OAI.NumberTheory.RankCircuits.Spectral.Coupons
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectral
variable {X Y:Type*}
def Draw (u:X → ℂ) (U G:Submodule ℂ (X → ℂ)) (d n:ℕ):Prop :=
  ∃ b:X → ℂ,(∀ x,b x ≠ 0) ∧ b ∈ U * G^d ∧ b*u ∈ U * G^n
namespace Draw
variable {u v:X → ℂ} {U V G:Submodule ℂ (X → ℂ)} {d n d' n' : ℕ}
theorem zero_zero:Draw u U G 0 0 ↔ Below (cell u) U:=by
  simp [Draw,below_cell]
theorem pullback (h:Draw u U G d n) (p:Y → X) :
    Draw (u ∘ p) (pull p U) (pull p G) d n:=by
  obtain ⟨b,nz,den,num⟩ := h
  refine ⟨b ∘ p,fun _ => nz _,?_,?_⟩
  · rw [← map_pow,← map_mul]
    exact pull_mem p den
  · rw [← map_pow,← map_mul]
    exact pull_mem p num
theorem mono (h:Draw u U G d n) (le:Below U V) :
    Draw u V G d n:=by
  obtain ⟨b,nz,den,num⟩ := h
  obtain ⟨k,knz,hk⟩ := le
  have step m t (ht:t ∈ U * G^m):k*t ∈ V * G^m:=by
    induction ht using Submodule.mul_induction_on' with
    | mem_mul_mem _ h₁ _ h₂ =>
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (hk _ h₁) h₂
    | add _ _ _ _ h₁ h₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂
  exact ⟨k*b,fun x => mul_ne_zero (knz x) (nz x),
    step _ _ den,by rw [mul_assoc]; exact step _ _ num⟩
theorem mul (h:Draw u U G d n) (h' : Draw v V G d' n') :
    Draw (u*v) (U*V) G (d+d') (n+n'):=by
  obtain ⟨b,nz,den,num⟩ := h
  obtain ⟨b',nz',den',num'⟩ := h'
  refine ⟨b*b',fun x => mul_ne_zero (nz x) (nz' x),?_,?_⟩
  · rw [pow_add,mul_mul_mul_comm U]
    exact Submodule.mul_mem_mul den den'
  · rw [pow_add,mul_mul_mul_comm U,mul_mul_mul_comm b]
    exact Submodule.mul_mem_mul num num'
end Draw
end OAI.NumberTheory.RankCircuits.Spectral
end
end
-- OAI.NumberTheory.RankCircuits.Spectral.Stacks
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectral
variable {K X I J C:Type*}
def sheets (φ:K → ℂ) (d:I → X → K) :=
  cards (fun i => φ ∘ d i)
section
variable [Zero K] [One K]
open Classical in
def patches (K:Type*) [Zero K] [One K] (c:X → C) (x y:X):K :=
  if c y = c x then 1 else 0
theorem pull_le_sheets [Finite X] (φ:K → ℂ) (one:φ 1 = 1) (zero:φ 0 = 0)
    (c:X → C):pull c ⊤ ≤ sheets φ (patches K c):=by
  classical
  let:=Fintype.ofFinite X
  intro u hu
  rcases mem_pull.mp hu with ⟨f,-,rfl⟩
  choose rep hr using fun z:Set.range c => z.property
  have e:(fun y => f (c y)) =
      ∑ z:Set.range c,f z • (φ ∘ patches K c (rep z)):=by
    funext y
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (⟨c y,Set.mem_range_self y⟩ : Set.range c)
      (Finset.mem_univ _)]
    · simp [patches,hr,one]
    · intro z _ ne
      have:c y ≠ z:=fun e => ne (Subtype.ext e.symm)
      simp [patches,hr,this,zero]
  rw [e]; exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (mem_cards _ _)
end
variable [Field K] (φ:K →+* ℂ)
def overlays (d:I → X → K) (e:J → X → K) (p:I × J):X → K :=
  d p.1 * e p.2
theorem sheets_overlays (d:I → X → K) (e:J → X → K) :
    sheets φ (overlays d e) = sheets φ d * sheets φ e:=by
  unfold sheets
  rw [cards_mul]
  congr 1; funext p x
  exact map_mul _ _ _
theorem cell_pow_le_sheets (u:X → K) (n:ℕ) :
    cell (φ ∘ u) ^ n ≤ sheets φ (fun i:Fin (n+1) => u^i.val):=by
  refine (cell_pow_le ..).trans_eq ?_
  unfold sheets; congr 1; funext i x
  exact (map_pow φ _ _).symm
theorem cell_pair_le_sheets (u v:X → K) (n:ℕ) :
    (cell (φ ∘ u) ⊔ cell (φ ∘ v)) ^ n ≤
      sheets φ (fun p:PairBound n => u ^ p.val.1.val * v ^ p.val.2.val):=by
  refine (cell_pair_pow_le ..).trans_eq ?_
  unfold sheets; congr 1; funext p x
  simp
end OAI.NumberTheory.RankCircuits.Spectral
end
end
-- OAI.NumberTheory.RankCircuits.WFlags.Buffered
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC}
namespace HX.Obj.Flag
variable {V:C.Obj} {s:Grain G}
def bulge (F:V.Flag) (d x:(fixed ℝ)) :=
  (F.cut (x-d)).dim - (F.cut x).dim
set_option synthInstance.maxSize 2048 in
lemma legal_bulge:Legal (@bulge G _ C):=by
  refine legal_fun fun _ _ a => plot_fun fun _ r _ b =>
    plot_fun fun _ q _ c => plot_fun fun _ p _ e => ?_
  have v:=((a.reindex r).reindex q).reindex p
  have k:=(legal_cut.map v).app ((b.reindex q).reindex p)
  have dim:=Sub.legal_dim.map v
  have d:=Lift.plot_map₂ (fun x y:ℝ => x-y) e (c.reindex p)
  exact (Scale.legal_sub.map (dim.app (k.app d))).app (dim.app (k.app e))
set_option synthInstance.maxSize 2048 in
lemma bulge_nonneg (F:V.Flag) {d} (hd:0 ≤ d) (x):0 ≤ F.bulge d x :=
  sub_nonneg.mpr (Sub.dim_mono (F.antitone (sub_le_self x hd)))
def stress (F:V.Flag) (f:V.Sub → G.R) (d:(fixed ℝ)) (w:G.R) (x:(fixed ℝ)) :=
  w * F.bulge d x - f (F.cut x)
set_option synthInstance.maxSize 2048 in
lemma legal_stress:Legal (@stress G _ C):=by
  refine legal_fun fun _ _ a => plot_fun fun _ r _ b => plot_fun fun _ q _ c =>
    plot_fun fun _ p _ e => plot_fun fun _ y _ f => plot_fun fun _ z _ k => ?_
  have v:=((((a.reindex r).reindex q).reindex p).reindex y).reindex z
  have l:=(((b.reindex q).reindex p).reindex y).reindex z
  have h:=(((legal_bulge.map v).app l).app ((e.reindex y).reindex z)).app k
  exact (Scale.legal_sub.map ((Scale.legal_mul.map (f.reindex z)).app h)).app
    ((((c.reindex p).reindex y).reindex z).app (((legal_cut.map v).app l).app k))
structure Buffered (F:V.Flag) (f:V.Sub → G.R) (d:(fixed ℝ)) (w:G.R) (p:s.Pick):Prop where
  box:F.Within s.lo s.hi
  legal:Legal f
  nonneg:0 ≤ d
  md:G.Mod d
  w_nonneg:0 ≤ w
  opt:p.Minimizes (F.stress f d w)
variable {F:V.Flag} {f:V.Sub → G.R} {d:(fixed ℝ)} {w:G.R} {p:s.Pick}
set_option synthInstance.maxSize 2048 in
lemma Within.exists_buffered (h:F.Within s.lo s.hi)
    (f:V.Sub → G.R) (hd:0 ≤ d) (hw:0 ≤ w)
    (md:G.Mod d:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) (l:Legal f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    ∃ p:s.Pick,F.Buffered f d w p:=by
  obtain ⟨r,g⟩ := F.grain
  obtain ⟨u,n⟩ := (F.shift d md).grain
  have g' := (g.mono (show _ ⊆ r ∪ u from Grain.subset_union_left)).mono
    (show _ ⊆ s ∪ (r ∪ u) from Grain.subset_union_right)
  have n' := (n.mono (show _ ⊆ r ∪ u from Grain.subset_union_right)).mono
    (show _ ⊆ s ∪ (r ∪ u) from Grain.subset_union_right)
  obtain ⟨p,hp⟩ := s.exists_pick (F.stress f d w) (s ∪ (r ∪ u)) Grain.subset_union_left
    (fun x _ hx => by
      have v:=n'.ceil hx
      rw [cut_shift,cut_shift] at v
      unfold stress bulge
      rw [g'.ceil hx,v])
    (((((legal_stress.app (legal_all V)).app (legal_all F)).app l).app
      (legal_all d)).app (legal_all w))
  exact ⟨p,h,l,hd,md,hw,hp⟩
namespace Buffered
variable (h:F.Buffered f d w p)
include h
set_option synthInstance.maxSize 2048 in
lemma earns (P:Piece G) (k : ∀ x,P x ≤ w * F.bulge d (p.snap x)) :
    F.lift f - (F.round p).lift f + P.integral ≤ w * (G.res d * V.dim):=by
  have l:Legal f:=h.legal
  have eq:(F.shift d h.md).tr - F.tr = G.res d * V.dim:=by
    rw [tr_shift]; ring
  rw [←eq]
  rw [F.lift_layer f l,(F.round p).lift_layer f l,tr_layer,tr_layer,
    ← Piece.integral_sub,← Piece.integral_add,← Piece.integral_sub,← Piece.integral_smul]
  apply Piece.integral_le
  intro x
  simp only [Piece.add_val,Piece.sub_val,Piece.smul_val,density_val]
  rw [h.box.cut_round,cut_shift]
  have a:=h.opt.snap x
  have b:=k x
  unfold stress at a
  unfold bulge at *
  linarith
set_option synthInstance.maxSize 2048 in
lemma lift :
    F.lift f - (F.round p).lift f ≤ w * (G.res d * V.dim):=by
  have:=h.earns 0 fun _ => mul_nonneg h.w_nonneg (F.bulge_nonneg h.nonneg _)
  rwa [Piece.integral_zero,add_zero] at this
set_option synthInstance.maxSize 2048 in
lemma sample (i:s.cell) :
    s.mass i * (w * F.bulge d (p.sample i)) ≤
      (F.round p).lift f - F.lift f + w * (G.res d * V.dim):=by
  have e:=h.earns (Piece.pulse _ _ (s.left_mod i) (s.right_mod i)
    (w * F.bulge d (p.sample i))) (by
      intro x; rw [Piece.pulse_val]
      split
      · next a => rw [p.snap_cell (show s.Has i x from a)]
      · exact mul_nonneg h.w_nonneg (F.bulge_nonneg h.nonneg _))
  rw [Piece.integral_pulse,←Grain.mass,max_eq_left (s.mass_nonneg i)] at e
  linarith
end Buffered
set_option synthInstance.maxSize 2048 in
lemma cut_leak_bulge {U:C.Obj} (E:U.Flag) (g:HX.Hom U V)
    (F:V.Flag) (hd:0 ≤ d) (x)
    (md:G.Mod d:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) (mx:G.Mod x:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :
    G.res d * ((g.image (E.cut x)).leak (F.cut x) - F.bulge d x) ≤ E.leak g F:=by
  have e:=E.cut_le_leak g F (x-d) x (mx.sub md) mx
  rw [Scale.res_sub mx md,sub_sub_cancel,max_eq_left (B35.nonneg md hd)] at e
  have l:(F.cut (x-d)).leak (F.cut x) = F.bulge d x:=by
    rw [Sub.leak,inf_of_le_right (F.antitone (sub_le_self x hd))]
    rfl
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) (B35.nonneg md hd)) e
  rw [←l]; exact Sub.leak_triangle _ _ _
set_option synthInstance.maxSize 2048 in
lemma Buffered.round_leak (h:F.Buffered f d w p) (g:HX.Hom V V)
    (i:s.cell) (pos:0 < G.res d) :
    (g.image ((F.round p).cut (s.right i))).leak ((F.round p).cut (s.right i)) ≤
      F.leak g F / G.res d + F.bulge d (p.sample i):=by
  rw [round_cut_right,←sub_le_iff_le_add,le_div_iff₀' pos]
  have a:=p.has i
  have b:=((s.right_mod i).sub (s.left_mod i)).of_between
    (sub_nonneg.mpr a.1.le) (sub_le_sub a.2 le_rfl)
  exact F.cut_leak_bulge g F h.nonneg (p.sample i) h.md
    (by simpa only [sub_add_cancel] using b.add (s.left_mod i))
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.Rebase.TreeZero
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX
open ScaleSeq NSA.Pin21 NSA.ShelfModel Filter
section
variable {G:Scale} {I J:NSA.Obj} [Testable I] [G.Small J]
variable (w f:I → G.R)
set_option maxHeartbeats 420000 in
theorem tree_zero
    (pos : ∀ i,0 < w i) (bound : ∀ i,w i + 1 < G.res (hcard J))
    (step : ∀ i,f i ≤ 0 ∨ ∃ c:Arr J I,(∀ t,w (c t) = w i + 1) ∧
      (G.res (hcard J) - 1) * f i ≤ Scale.sum (fun t => f (c t)))
    (x:I)
    (lw:Legal w:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (lf:Legal f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]):f x ≤ 0:=by
  by_contra! hx
  have:Nonempty I := ⟨x⟩
  obtain ⟨i,h⟩:=Legal.exists_max (f:=fun i=>w i*f i)
    (legal_fun fun _ _ a=>(Scale.legal_mul.map (lw.map a)).app (lf.map a))
  have ff:=pos_of_mul_pos_right ((mul_pos (pos x) hx).trans_le (h x)) (pos i).le
  obtain ⟨c,e,s⟩ := (step i).resolve_left (not_le.mpr ff)
  have u:(w i + 1) * ((G.res (hcard J) - 1) * f i) ≤
      G.res (hcard J) * (w i * f i):=by
    apply le_trans (mul_le_mul_of_nonneg_left s (by linarith [pos i]))
    have l:Legal (fun t=>f (c t)):=legal_fun fun _ _ a=>lf.map ((legal_ieval_const c).map a)
    rw [← Scale.sum_mul _ l,←Scale.sum_const]
    apply Scale.sum_mono (legal_fun fun _ _ a=>
      (Scale.legal_mul.map (legal_all _).plot).app (l.map a))
      (legal_fun fun _ _ _=>(legal_all _).plot)
    intro t; rw [← e t]; exact h (c t)
  linarith [mul_lt_mul_of_pos_right (bound i) ff]
end
namespace Arbor
abbrev depth:=SlackN 4
abbrev degree:=SlackN 3
abbrev Nodes:=Leaf depth degree
abbrev Fork:=HFin degree
set_option synthInstance.maxSize 2048 in
theorem degree_pos:0 < degree:=by
  apply (hnatCast_lt (α:=ℝ)).mp
  rw [hnatCast_zero]
  exact Slack_positive 3
set_option synthInstance.maxSize 2048 in
instance:Nonempty Fork:=by
  have p:=degree_pos
  revert p
  refine (ask (ad start degree) _).use ?_
  rintro ⟨_,d⟩ p
  exact ⟨⟨0,p⟩⟩
private lemma atHorizon {x:Hy ℝ} (t:BelowHorizon x):Grow horizonH x 1:=
  Grow.base_of_le ((Grow.base_of_le le_rfl).trans_much t).abs_lt.le
private lemma leaner {i j:ℕ} (h:i<j):Slack j≤Slack i:=
  (le_abs_self _).trans (((Grow.base_of_le le_rfl).trans_much (Slack_gap h)).abs_lt.le.trans
    (abs_of_pos (Slack_positive i)).le)
set_option maxHeartbeats 490000 in
instance:Testable Nodes:=by
  have r:((degree^depth:(fixed ℕ)):(fixed ℝ)) ≤ Cloud 2:=by
    have e:((degree^depth:(fixed ℕ)):(fixed ℝ)) =
        hexp ((depth:(fixed ℝ))*hlog degree):=by
      have p:=degree_pos
      revert p
      refine (ask (ad (ad start degree) depth) _).use ?_
      rintro ⟨⟨_,a⟩,b⟩ p
      rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
      push_cast; rfl
    rw [e]
    have h:(SlackN 4:(fixed ℝ))*hlog degree ≤ Slack 2:=by
      change (SlackN 4:(fixed ℝ))*hlog (Slack 3) ≤ _
      have le:hlog (Slack 3)≤Slack 3:=by
        have p:=Slack_positive 3
        revert p
        refine (ask (ad start (Slack 3)) _).use ?_
        rintro ⟨_,a⟩ p
        exact (Real.log_le_sub_one_of_pos p).trans (sub_le_self _ zero_le_one)
      have g:=Grow.pow (Grow.base_of_le (le_refl |Slack 3|)) 2
      rw [one_pow] at g
      have v:=g.trans_much (Slack_gap (i:=2) (by decide))
      exact (mul_le_mul_of_nonneg_left le (Slack_positive 4).le).trans
        ((mul_le_mul_of_nonneg_right (leaner (i:=3) (j:=4) (by decide)) (Slack_positive 3).le).trans
          (by rw [←sq];exact (le_abs_self _).trans (v.abs_lt.le.trans (abs_of_pos (Slack_positive _)).le)))
    change hexp ((SlackN 4:(fixed ℝ))*hlog degree) ≤ hexp (Slack 2)
    revert h
    refine (ask (ad (ad start ((SlackN 4:Hy ℝ)*hlog degree)) (Slack 2)) _).use ?_
    rintro ⟨⟨_,a⟩,b⟩ h
    exact Real.exp_le_exp.mpr h
  rw [testable_iff_card]
  unfold Nodes depth degree at *
  have a:=size_leaf (SlackN 4) (show 0<SlackN 3 from degree_pos)
  have h:=Grow.add (atHorizon (Slack_below 4)) (Grow.refl (g:=horizonH) 1)
  have b:=Grow.mul h (atHorizon (Cloud_below (i:=2) (by decide)))
  rw [one_mul] at b
  have v:=a.trans (mul_le_mul_of_nonneg_left r (add_nonneg (Slack_positive 4).le zero_le_one))
  refine Grow.trans (Grow.of_abs_le ?_) b
  have pos:0≤(hcard (Leaf (SlackN 4) (SlackN 3)):Hy ℝ):=by
    obtain ⟨j,N,h⟩:=exists_rep_hy (hcard (Leaf (SlackN 4) (SlackN 3)))
    exact (ple (pz _) (phnat h)).mpr (.of_forall fun _=>Nat.cast_nonneg _)
  exact (abs_of_nonneg pos).le.trans (v.trans (le_abs_self _))
variable (z:Plates true) [Rooted z]
include z
set_option synthInstance.maxSize 2048 in
theorem room (p):hcard (z.k.fin p) ≤ 2^depth:=by
  have a:hlog z.k.dg ≤ (depth:(fixed ℝ))*hlog 2:=by
    unfold depth
    have u:=B35.gap z.gaps.2.1 (Rooted.mesh (z:=z)).low_bar
    have b:=Grow.change ((z.fits.log_dg.add z.fits.log_dg).mono u) (SlackS_cmp 600000000).1
    have v:=b.trans_much (Slack_gap (i:=4) (by decide))
    have r:=(le_abs_self _).trans (v.abs_lt.le.trans (abs_of_pos (Slack_positive 4)).le)
    change _ ≤ Slack 4*hlog 2
    exact le_trans (by linarith only [r]:hlog z.k.dg ≤ Slack 4*(1/2))
      (mul_le_mul_of_nonneg_left hlog_two.1 (Slack_positive 4).le)
  revert a
  refine (ask (ad (ad (ad start z.k) p) depth) _).use ?_
  rintro ⟨⟨⟨_,fld⟩,p⟩,d⟩ a
  rw [Nat.card_eq_fintype_card,NumberField.Embeddings.card]
  have w:=Real.exp_le_exp.mpr a
  push_cast at w
  rw [Real.exp_log (by exact_mod_cast Module.finrank_pos),Real.exp_nat_mul,Real.exp_log (by norm_num)] at w
  exact_mod_cast w
set_option synthInstance.maxSize 2048 in
theorem modest:z.G.Mod degree:=by
  have i:z.G ≤ EjS 17 ∧ EjS 17 ≤ z.G:=by rw [Rooted.mid (z:=z)]; exact ⟨le_rfl,le_rfl⟩
  apply Scale.Mod.mono _ i.2
  have b:Slack 3≤Ej 17:=by
    exact (Slack_growth 3).2.2.1.trans (Slack_zero.le.trans
      ((Ej_trigger 17).2.1.symm.le.trans (Ej_trigger 17).1))
  exact Grow.change (Grow.base_of_le ((abs_of_pos (Slack_positive _)).le.trans
    (b.trans (le_abs_self _)))) (EjS_cmp 17).2
set_option synthInstance.maxSize 2048 in
theorem small:z.G.Small Fork:=by
  exact ⟨inferInstance,by rw [hcard_hFin]; exact modest z⟩
set_option synthInstance.maxSize 2048 in
omit z [Rooted z] in
theorem level_bounds (i:Nodes) :
    0 ≤ level i ∧ level i ≤ SlackN 4:=by
  change _ ∧ level i ≤ depth
  refine (ask (ad (ad (ad start depth) degree) i) _).use ?_
  rintro ⟨⟨⟨_,d⟩,r⟩,i⟩
  exact ⟨by positivity,by exact_mod_cast Nat.le_of_lt_succ i.1.isLt⟩
set_option maxHeartbeats 620000 in
theorem zero [z.G.Small Fork] (f:Nodes → z.G.R)
    (step : ∀ i,f i ≤ 0 ∨ ∃ c:Arr Fork Nodes,(∀ t,level (c t) = level i + 1) ∧
      (z.G.res (hcard Fork) - 1) * f i ≤ Scale.sum (fun t => f (c t)))
    (i) (lf:Legal f:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]):f i ≤ 0:=by
  have h:z.G.Mod (SlackN 3):=modest z
  have le:Slack 4+1+1+1≤Slack 3:=by
    have s:=B35.selfMod (SlackS 4)
    have u:(SlackS 4).Mod (Slack 4):=(SlackS_cmp 4).2
    have v:=Grow.change (((u.add (Scale.mod_one _)).add (Scale.mod_one _)).add (Scale.mod_one _)) (SlackS_cmp 4).1
    have t:=v.trans_much (Slack_gap (i:=3) (by decide))
    exact (le_abs_self _).trans (t.abs_lt.le.trans (abs_of_pos (Slack_positive _)).le)
  have ml (i:Nodes):z.G.Mod (level i):=h.of_between (level_bounds i).1
    ((level_bounds i).2.trans (leaner (by decide:3<4)))
  obtain ⟨q,hq⟩:∃ q:Arr Nodes (fixed ℝ),∀ i,q i=level i:=by
    obtain ⟨j,D,R,d,r⟩:=pair_rep_hy depth degree
    have u:=repLeaf d r
    have a:=rep_std j ℝ
    obtain ⟨q,v⟩:=(rep_arr u a).exists_represented (fun i t=>(t.1.val:ℝ))
    refine ⟨q,fun t=>?_⟩
    obtain ⟨s,T,w⟩:=u.exists_rep t
    exact (rep_ieval (u.reidx s) (a.reidx s) (v.reidx s) w).unique
      (repLevel (d.reidx s) (r.reidx s) w)
  have lg:Legal (fun i:Nodes=>level i):=by
    simp_rw [←hq]
    exact legal_ieval_const q
  have lv:=Scale.legal_res_of_mod lg ml
  refine tree_zero (J:=Fork) (fun i=>z.G.res (level i)+1) f ?_ ?_ ?_ i
    (legal_fun fun _ _ a=>(Scale.legal_add.map (lv.map a)).app (legal_all _).plot) lf
  · intro i;exact add_pos_of_nonneg_of_pos (B35.nonneg (ml i) (level_bounds i).1) zero_lt_one
  · intro i
    rw [show hcard Fork = SlackN 3 from hcard_hFin degree]
    have q:=z.G.mod_one
    have t:=B35.res ((((ml i).add q).add q).add q) h
      ((add_le_add_left (add_le_add_left (add_le_add_left (level_bounds i).2 1) 1) 1).trans le)
    rw [Scale.res_add (((ml i).add q).add q) q,Scale.res_add ((ml i).add q) q,
      Scale.res_add (ml i) q,Scale.res_one] at t
    linarith only [t]
  intro x
  rcases step x with e|⟨c,e,w⟩
  · exact .inl e
  exact .inr ⟨c,fun t=>by rw [e t,Scale.res_add (ml x) z.G.mod_one,Scale.res_one],w⟩
end Arbor
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.EllipticRank.XTR.Stage.Core
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
structure Stage (X Y:V.Flag) where
  F:V.Frame
  x:F.Code X
  y:F.Code Y
def stageOf (X Y:V.Flag):Stage X Y :=
  Classical.choice (by obtain ⟨F,x,y,_⟩ := X.frame Y; exact ⟨⟨F,x,y⟩⟩)
namespace Stage
abbrev Fn:=(fixed ℝ) → (fixed ℝ) → (fixed ℝ)
abbrev Pred:=(fixed ℝ) → (fixed ℝ) → Prop
variable {X Y:V.Flag} (s:Stage X Y)
def run {α:Sort*} (f:(fixed ℝ) → (fixed ℝ) → α) (i):=f (s.x.val i) (s.y.val i)
def Eval (A:V.Flag) (f:Fn):Prop :=
  ∃ z:s.F.Code A,∀ i,z.val i = s.run f i
def Mark (a:V.Sub) (p:Pred):Prop :=
  s.F.Marks a (s.run p)
def Val (a:G.R) (f:Fn):Prop :=
  ∃ r:s.F.index → G.R,Legal r ∧
    a = Scale.sum (fun i => r i * s.F.mass i) ∧
    ∀ i,G.Mod (s.run f i) ∧ r i = G.res (s.run f i)
def AE (p:Pred):Prop := ∀ i,0 < s.F.mass i → s.run p i
def Goal (a:Prop) (p:Pred):Prop:=s.AE p → a
def Hyp (a:Prop) (p:Pred):Prop:=a → s.AE p
set_option synthInstance.maxSize 2048 in
theorem finish {a:Prop} {p} (g:s.Goal a p)
    (h : ∀ x y,G.Mod x → G.Mod y → p x y):a :=
  g (fun _ _ => h _ _ (s.x.mod _) (s.y.mod _))
set_option synthInstance.maxSize 2048 in
theorem usingHyp {a b:Prop} {p q} (g:s.Goal b q) (h:s.Hyp a p) (ha:a) :
    s.Goal b (fun x y => p x y → q x y) :=
  fun k => g (fun i hi => k i hi (h ha i hi))
variable {s} {a b:G.R} {f g:Fn}
set_option synthInstance.maxSize 2048 in
theorem le (h:s.Val a f) (k:s.Val b g) :
    s.Goal (a ≤ b) (fun x y => f x y ≤ g x y):=by
  rintro p
  obtain ⟨r,lr,rfl,e⟩ := h
  obtain ⟨t,lt,rfl,d⟩ := k
  refine Scale.sum_mono (legal_bin Scale.legal_mul lr s.F.legal_mass)
    (legal_bin Scale.legal_mul lt s.F.legal_mass) ?_
  intro i
  rcases (s.F.mass_nonneg i).eq_or_lt with z | pos
  · simp [← z]
  rw [(e i).2,(d i).2]
  exact mul_le_mul_of_nonneg_right ((Scale.res_le_iff (e i).1 (d i).1).mpr
    (.of_le (p i pos))) pos.le
set_option synthInstance.maxSize 2048 in
theorem eq (h:s.Val a f) (k:s.Val b g) :
    s.Goal (a = b) (fun x y => f x y = g x y) :=
  fun p => le_antisymm (le h k (fun i hi => le_of_eq (p i hi)))
    (le k h (fun i hi => ge_of_eq (p i hi)))
set_option synthInstance.maxSize 2048 in
theorem zero (s:Stage X Y):s.Val 0 (fun _ _ => 0) :=
  ⟨fun _ => 0,legalK _,by simp only [zero_mul,Scale.sum_const,mul_zero],
    fun _ => ⟨G.mod_zero,Scale.res_zero.symm⟩⟩
set_option synthInstance.maxSize 2048 in
theorem Val.add (h:s.Val a f) (k:s.Val b g) :
    s.Val (a+b) (fun x y => f x y + g x y):=by
  obtain ⟨r,lr,rfl,e⟩ := h
  obtain ⟨t,lt,rfl,d⟩ := k
  refine ⟨fun i => r i + t i,legal_bin Scale.legal_add lr lt,?_,?_⟩
  · simp only [add_mul,Scale.sum_add (legal_bin Scale.legal_mul lr s.F.legal_mass)
      (legal_bin Scale.legal_mul lt s.F.legal_mass)]
  intro i
  exact ⟨(e i).1.add (d i).1,
    ((congrArg₂ _ (e i).2 (d i).2).trans (Scale.res_add (e i).1 (d i).1).symm)⟩
def Scalar (a:G.R) (x:(fixed ℝ)):=G.Mod x ∧ a = G.res x
set_option synthInstance.maxSize 2048 in
theorem scalar_rep (x h):Scalar (G.res' x h) x := ⟨h,rfl⟩
set_option synthInstance.maxSize 2048 in
theorem scalar_default (a:G.R):Scalar a a.val := ⟨a.mod,(Scale.res_val _).symm⟩
set_option synthInstance.maxSize 2048 in
theorem Val.neg (h:s.Val a f):s.Val (-a) (fun x y => -f x y):=by
  obtain ⟨r,lr,rfl,e⟩ := h
  refine ⟨fun i => -r i,legal_fun fun _ _ p => Scale.legal_neg.map (lr.map p),?_,?_⟩
  · rw [← neg_one_mul,← Scale.sum_mul _ (legal_bin Scale.legal_mul lr s.F.legal_mass)]
    simp only [neg_one_mul,neg_mul,one_mul]
  intro i
  exact ⟨(e i).1.neg,(congrArg _ (e i).2).trans (Scale.res_neg ..).symm⟩
set_option synthInstance.maxSize 2048 in
theorem Val.sub (h:s.Val a f) (k:s.Val b g) :
    s.Val (a-b) (fun x y => f x y - g x y):=by simp only [sub_eq_add_neg]; exact h.add k.neg
set_option synthInstance.maxSize 2048 in
theorem Val.mul_r {c} (h:s.Val a f) (k:Scalar b c) :
    s.Val (a*b) (fun x y => f x y * c):=by
  obtain ⟨r,lr,rfl,e⟩ := h
  refine ⟨fun i => r i * b,legal_bin Scale.legal_mul lr (legalK _),?_,?_⟩
  · rw [mul_comm,← Scale.sum_mul _ (legal_bin Scale.legal_mul lr s.F.legal_mass)]
    apply congrArg
    funext i
    ring
  intro i
  exact ⟨(e i).1.mul k.1,(congrArg₂ _ (e i).2 k.2).trans (Scale.res_mul (e i).1 k.1).symm⟩
set_option synthInstance.maxSize 2048 in
theorem Val.mul_l {c} (h:s.Val a f) (k:Scalar b c) :
    s.Val (b*a) (fun x y => c * f x y):=by simp only [mul_comm b a,mul_comm c]; exact h.mul_r k
set_option synthInstance.maxSize 2048 in
theorem Val.div (h:s.Val a f) :
    s.Val (a/b) (fun x y => f x y / b.val):=by
  simp only [div_eq_mul_inv]
  exact h.mul_r (scalar_default _)
set_option synthInstance.maxSize 2048 in
theorem goal_abs (h:s.Val a f) (k:s.Val b g) :
    s.Goal (|a| ≤ b) (fun x y => |f x y| ≤ g x y) :=
  fun p => abs_le.mpr ⟨le k.neg h (fun i hi => (abs_le.mp (p i hi)).1),
    le h k (fun i hi => (abs_le.mp (p i hi)).2)⟩
end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end
-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.BasicMoment
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta.Moments
open Real Set MeasureTheory
lemma pow (n m:ℕ) :
    Moment n (fun x:ℝ ↦ x^m) (((n:ℝ)+2)*((n:ℝ)+1)/(n+m+1)) where
  cont:=by fun_prop
  val:=by
    simp [← pow_add,integral_pow,div_eq_mul_inv]
lemma unit (n:ℕ):Moment n (fun _ ↦ (1:ℝ)) (n+2):=by
  simpa [mul_div_cancel_right₀ _ (show ((n:ℝ)+1) ≠ 0 by positivity)] using pow n 0
lemma linear (n:ℕ):Moment n (fun x ↦ (x:ℝ)) (n+1):=by
  simpa using ((pow n 1).reval (b:=(n:ℝ)+1) (by push_cast; field_simp <;> ring))
lemma line (n:ℕ):Moment n (fun x ↦ (1-x:ℝ)) 1 :=
  ((unit n).sub (linear n)).reval (by ring)
private lemma continuous_power_log (n:ℕ) (hn:0 < n) :
    Continuous (fun x:ℝ ↦ x^n * log x):=by
  cases n with
  | zero => cases hn
  | succ n =>
    simp only [pow_succ,mul_assoc]
    exact (continuous_id'.pow n).mul continuous_mul_log
private lemma integral_power_log (n:ℕ) (hn:0 < n) :
    ∫ x in (0:ℝ)..1,x^n * log x = -1/(n+1:ℝ)^2:=by
  have hd (x) (hx:x ∈ Ioo (0:ℝ) 1):HasDerivAt (fun x ↦ x^(n+1) * log x)
      ((n+1:ℝ) * (x^n * log x) + x^n) x:=by
    refine ((hasDerivAt_pow (n+1) x).mul (Real.hasDerivAt_log hx.1.ne')).congr_deriv ?_
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    have:=hx.1.ne'
    field_simp <;> ring
  have h₁:=((continuous_power_log n hn).intervalIntegrable 0 1 (μ:=volume)).const_mul
    (n+1:ℝ)
  have h₂:IntervalIntegrable (fun x ↦ x^n) volume (0:ℝ) 1 :=  (continuous_id'.pow n).intervalIntegrable (0:ℝ) 1 (μ:=volume)
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_power_log (n+1) (by omega)).continuousOn hd (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,integral_pow] at h
  simp at h
  field_simp at h ⊢
  linarith only [h]
lemma entropy (n:ℕ):Moment n (fun x ↦ x * log x) (-((n+1)/(n+2))) where
  cont:=((continuous_id'.pow n).mul continuous_mul_log).continuousOn
  val:=by
    simp only [RCLike.ofReal_real_eq_id,id_eq,← mul_assoc,← pow_succ]
    rw [integral_power_log _ (by omega)]
    push_cast
    field_simp <;> ring
lemma poleTerm (n:ℕ) (hn:0 < n) :
    Moment n (fun x ↦ (1-x)*log x) (-(1/(n+1) + 1/(n+2))):=by
  have hl:Moment n log (-((n+2)/(n+1))) :=
    ⟨(continuous_power_log n hn).continuousOn,by
      simp [integral_power_log n hn]
      field_simp <;> ring⟩
  simp only [sub_mul,one_mul]
  exact (hl.sub (entropy n)).reval (by field_simp <;> ring)
lemma ramp (n:ℕ) {c:ℝ} (hc:c ∈ I) :
    Moment n (fun x ↦ max (c-x) 0) (c^(n+2)):=by
  have h:Continuous (fun x ↦ x^n * max (c-x) 0):=by fun_prop
  refine ⟨h.continuousOn,?_⟩
  have h0:(∫ x in c..1,x^n * max (c-x) 0) = 0:=by
    rw [intervalIntegral.integral_congr (g:=fun _ ↦ 0) ?_]
    · simp
    rw [uIcc_of_le hc.2]; exact fun x hx ↦ by simp [hx.1]
  have hi (m:ℕ):IntervalIntegrable (fun x ↦ x^m) volume 0 c :=
    (continuous_id'.pow m).intervalIntegrable 0 c
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 c) (h.intervalIntegrable c 1),h0,add_zero,
    intervalIntegral.integral_congr (g:=fun x ↦ c*x^n - x^(n+1)) ?_,
    intervalIntegral.integral_sub ((hi _).const_mul _) (hi _),
    intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  · simp
    field_simp
    ring
  · rw [uIcc_of_le hc.1]
    intro x hx
    simp only [max_eq_left (sub_nonneg.mpr hx.2)]
    ring
open Complex in
lemma cpow (n:ℕ) {z:ℂ} (hz:0 < z.re) :
    Moment n (fun x ↦ (x:ℂ)^z) (((n:ℂ)+2)*((n:ℂ)+1)/(n+z+1)):=by
  have hn:0 < ((n:ℂ)+z).re:=by simp; positivity
  have he (x:ℝ):(x:ℂ)^n * (x:ℂ)^z = (x:ℂ)^((n:ℂ)+z):=by
    by_cases hx:x = 0
    · simp only [hx,ofReal_zero,zero_cpow (show z ≠ 0 from fun e ↦ by simp [e] at hz),
        zero_cpow (show (n:ℂ)+z ≠ 0 from fun e ↦ by simp [e] at hn),mul_zero]
    rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx),Complex.cpow_natCast]
  have hn' : (n:ℂ)+z+1 ≠ 0:=by intro e; rw [eq_neg_of_add_eq_zero_left e,neg_re,one_re] at hn; linarith only [hn]
  constructor <;> simp only [RCLike.ofReal_eq_complex_ofReal,he]
  · exact (continuous_ofReal_cpow_const hn).continuousOn
  · rw [integral_cpow (.inl (by linarith only [hn]))]
    rw [ofReal_zero,ofReal_one,zero_cpow hn',Complex.one_cpow,sub_zero,← mul_div_assoc,
      mul_one]
end OAI.NumberTheory.RankCircuits.Zeta.Moments
end
end
-- OAI.NumberTheory.RankCircuits.Crystal.Recess
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Recess
open Real Filter
variable {K:Type} [Field K] [NumberField K] {q:Nat.Primes}
def fee (K:Type) [Field K] [NumberField K] (q:Nat.Primes) (N n:ℕ) :=
  adelicCost K + (N:ℝ)^2 + n * log q.val
lemma fee_nonneg (N n:ℕ):0 ≤ fee K q N n:=by
  have:=rdLog_nonneg K
  have:=log_nonneg (by exact_mod_cast q.prop.one_lt.le:(1:ℝ) ≤ q.val)
  unfold fee adelicCost
  positivity
def err (q:Nat.Primes) (n:ℕ):=(q.val:ℝ)⁻¹ ^ n
structure Hit (q:Nat.Primes) (N n:ℕ) (x:FinEmb K q → K) (z y:K):Prop where
  arch : ∀ σ:Arch K,‖σ y‖ ≤ exp (fee K q N n)
  aim : ∀ v:FinEmb K q,‖v (y - x v)‖ ≤ err q n
  away : ∀ p ≠ q,∀ v:FinEmb K p,‖v (y-z)‖ ≤ 1
  recess : ∀ p ≠ q,p.val ≤ N → ∀ v:FinEmb K p,‖v (y-z)‖ < 1
open Divisor
private def targets (x:FinEmb K q → K) (z:K):Place K → K
  | .arch _ => -z
  | .fin ⟨p,v⟩ => if h:p=q then x (h ▸ v) - z else 0
private lemma support (x:FinEmb K q → K) (z:K) :
    ∀ᶠ v in cofinite,targets x z v = 0:=by
  filter_upwards [(Set.finite_range (Place.arch (K:=K))).compl_mem_cofinite,
    (Set.finite_range (fun v:FinEmb K q => Place.fin ⟨q,v⟩)).compl_mem_cofinite]
  rintro (σ|⟨p,v⟩) h k
  · exact (h ⟨_,rfl⟩).elim
  by_cases he:p=q
  · subst p; exact (k ⟨_,rfl⟩).elim
  simp [targets,he]
lemma hit [PlaceAPI] (N n:ℕ) (x:FinEmb K q → K) (z:K)
    (hx : ∀ v w:FinEmb K q,(∀ a,‖v a‖ = ‖w a‖) → x v = x w) :
    ∃ y,Hit q N n x z y:=by
  have good : ∀ {v w},v.abs = w.abs → targets x z v = targets x z w:=by
    rintro (σ|⟨p,v⟩) (τ|⟨r,w⟩) e
    · rfl
    · exact (arch_fin_ne _ _ e).elim
    · exact (arch_fin_ne _ _ e.symm).elim
    have he : ∀ a,‖v a‖ = ‖w a‖ := DFunLike.congr_fun e
    obtain rfl:=Pas.fin_same_below v w he
    by_cases eq:p=q
    · subst p; simp [targets,hx v w he]
    simp [targets,eq]
  let d:=N.factorial * q.val^n
  have Npos:=N.factorial_pos
  have qpos:=q.prop.pos
  have dne:(d:K) ≠ 0:=Nat.cast_ne_zero.mpr (by unfold d; positivity)
  let a:Divisor K:=arch (adelicCost K) + prin (d:K)
  obtain ⟨b,_,h⟩ := PlaceAPI.approx a (by simp [a]) _ (support x z) good
  have fin {p} (v:FinEmb K p) :
      ‖v (b - targets x z (.fin ⟨p,v⟩))‖ ≤ ‖(d:Cp p)‖ := by
    specialize h (.fin ⟨p,v⟩)
    simp only [a,Divisor.add_apply,arch_fin,zero_add,prin_apply] at h
    change ‖v _‖ ≤ exp (log ‖v _‖) at h
    rwa [exp_log (norm_pos_iff.mpr ((map_ne_zero v).mpr dne)),map_natCast] at h
  have away {p} (v:FinEmb K p) (ne:p ≠ q) : ‖v (b+z-z)‖ ≤ ‖(d:Cp p)‖ := by
    simpa [targets,ne] using fin v
  have nn p (m:ℕ) : ‖(m:Cp p)‖ ≤ 1:=by
    rw [cp_norm_nat]; simpa using Padic.norm_int_le_one (p:=p.val) m
  refine ⟨b+z,?_,?_,fun p ne v => (away v ne).trans (nn ..),?_⟩
  · intro σ
    specialize h (.arch σ)
    simp only [targets,sub_neg_eq_add,a,Divisor.add_apply,arch_arch,prin_apply] at h
    change ‖σ _‖ ≤ exp (_ + log ‖σ _‖) at h
    refine h.trans (exp_le_exp.mpr ?_)
    rw [map_natCast,Complex.norm_natCast]
    unfold d fee
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,←add_assoc]
    gcongr
    have:=log_le_log (by positivity)
      (by exact_mod_cast N.factorial_le_pow:(N.factorial:ℝ) ≤ N^N)
    rw [log_pow] at this
    rw [pow_two]
    exact this.trans (mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity))
  · intro v
    rw [show b + z - x v = b - targets x z (.fin ⟨q,v⟩) by simp only [targets,dite_eq_left]; ring]
    refine (fin v).trans ?_
    simp only [d,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,cp_norm_p,err]
    exact mul_le_of_le_one_left (by positivity) (nn ..)
  · intro p ne le v
    exact (away v ne).trans_lt (cp_norm_nat_lt.mpr
      (dvd_mul_of_dvd_left (Nat.dvd_factorial p.prop.pos le) _))
lemma err_nonneg (n):0 ≤ err q n:=by unfold err; positivity
lemma err_lt {n} (h:0 < n):err q n < 1:=pow_lt_one₀ (by positivity)
  (inv_lt_one_of_one_lt₀ (by exact_mod_cast q.prop.one_lt:(1:ℝ) < q.val)) h.ne'
variable {N n:ℕ} {x:FinEmb K q → K} {y z:K}
lemma Hit.bound (h:Hit q N n x z y) (unit:z = 0 ∨ z = 1) {p} (ne:p ≠ q) (v:FinEmb K p) :
    ‖v y‖ ≤ 1:=by
  rw [←sub_add_cancel y z,map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (h.away p ne v) (by rcases unit with rfl|rfl <;> simp))
end OAI.NumberTheory.RankCircuits.Crystal.Recess
end
end
-- OAI.NumberTheory.RankCircuits.Spectral.Color
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectral
open EC
variable {E:Env} {X C:Type*}
def dewCell (J:Job E) (s:X → Grid J.d) :=
  cell (fun x => E.T.zeta ((s x).val + J.b))
def ColoredDraw (J:Job E) (c:X → C) (s t:X → Grid J.d)
    (d e m n:ℕ) (u:X → J.K):Prop :=
  ∃ a b,Draw (J.incl ∘ u)
    (series E.T d a (fun x => (s x).val.up) *
      series E.T e b (fun x => (t x).val.up) * pull c ⊤)
    (dewCell J s ⊔ dewCell J t) m n
theorem dewCell_eq (J:Job E) (s:X → Grid J.d) :
    dewCell J s = cell (J.incl ∘ (J.drop ∘ s)):=by
  have e:J.incl ∘ (J.drop ∘ s) =
      (fun x => E.T.zeta ((s x).val + J.b)) + J.incl J.float • (1:X → ℂ):=by
    funext; simp [J.incl_drop]
  rw [e]
  unfold dewCell
  generalize (fun x => E.T.zeta ((s x).val + J.b)) = f,J.incl J.float = z
  apply le_antisymm
  · refine Submodule.span_le.mpr (Set.insert_subset (one_mem_cell _) ?_)
    apply Set.singleton_subset_iff.mpr
    have h:=(cell (f + z • 1)).sub_mem (mem_cell _) ((cell _).smul_mem z (one_mem_cell _))
    rwa [add_sub_cancel_right] at h
  · refine Submodule.span_le.mpr (Set.insert_subset (one_mem_cell _) ?_)
    exact Set.singleton_subset_iff.mpr ((cell f).add_mem (mem_cell f) ((cell f).smul_mem z (one_mem_cell f)))
theorem ColoredDraw.unary {J:Job E} {s:X → Grid J.d}
    {d:ℕ} {a:Z} {u:X → J.K}
    (h:Below (cell (J.incl ∘ u)) (series E.T d a (fun x => (s x).val.up)))
    (c:X → C) (t:X → Grid J.d) :
    ColoredDraw J c s t d 0 0 0 u:=by
  refine ⟨a,0,Draw.zero_zero.mpr (h.trans (Below.of_le ?_))⟩
  rw [Nat.cast_zero,series_zero,mul_one]
  exact le_trans (mul_one _).symm.le (mul_le_mul' le_rfl ((map_one (pull c)).symm.le.trans
    (pull_mono _ le_top)))
theorem Test.draw_smul {J:Job E} (T:Test J) (c:X → C) (s t:X → Grid J.d)
    (a:ℤ) :
    ColoredDraw J c s t (2*a.natAbs^2) 0 0 0 (T.read ∘ (a • s)):=by
  have read:=T.reads (a • s) (fun x => a • (s x).val.up) (fun x => by rw [map_zsmul,pr_up]; rfl)
  apply ColoredDraw.unary (a:=a • T.label)
  have cast:((2*a.natAbs^2:ℕ):ℤ) = a^2*2:=by simp [mul_comm]
  rw [cast]
  apply (read.below).trans (Below.of_le ?_)
  intro v hv
  obtain ⟨f,hf,rfl⟩ := mem_series.mp hv
  exact mem_series_of (hf.pull a) _
abbrev Pages (X:Type*) (a b m:ℕ) :=
  (((Fin (a+1) × Fin 2) × (Fin (b+1) × Fin 2)) × X) × PairBound m
variable {J:Job E}
def column (s:X → Grid J.d) (T H:Test J) (a:ℕ) :=
  overlays (fun i:Fin (a+1) => (T.read ∘ s)^i.val) (fun i:Fin 2 => (H.read ∘ s)^i.val)
def dewPair (s t:X → Grid J.d) (m:ℕ) (p:PairBound m) :=
  (J.drop ∘ s) ^ p.val.1.val * (J.drop ∘ t) ^ p.val.2.val
def atlas (c:X → C) (s t:X → Grid J.d) (T H U G:Test J) (a b m:ℕ) :
    Pages X a b m → X → J.K :=
  overlays (overlays (overlays (column s T H a) (column t U G b)) (patches _ c)) (dewPair s t m)
theorem dewPair_le (s t:X → Grid J.d) (m:ℕ) :
    (dewCell J s ⊔ dewCell J t)^m ≤ sheets J.incl (dewPair s t m):=by
  rw [dewCell_eq,dewCell_eq]; exact cell_pair_le_sheets ..
variable [Finite X]
theorem column_cover (s:X → Grid J.d) {T H:Test J}
    (ne:pr H.label ≠ pr T.label)
    {a d:ℕ} (gap:d ≤ 2*a) (z:Z) :
    Below (series E.T d z (fun x => (s x).val.up)) (sheets J.incl (column s T H a)):=by
  apply ((T.reads s _ (fun _ => pr_up _)).cover (H.reads s _ (fun _ => pr_up _)) ne
    (show (d:ℤ) ≤ 2*(a:ℤ) by exact_mod_cast gap)).trans
  apply Below.of_le
  rw [column,sheets_overlays]
  have h:=cell_pow_le_sheets J.incl (H.read ∘ s) 1
  rw [pow_one] at h
  exact mul_le_mul' (cell_pow_le_sheets ..) h
theorem ColoredDraw.reads {c:X → C} {s t:X → Grid J.d}
    {d e m n:ℕ} {u:X → J.K} (h:ColoredDraw J c s t d e m n u)
    {T H U G:Test J} (ne₁:pr H.label ≠ pr T.label) (ne₂:pr G.label ≠ pr U.label)
    {a b:ℕ} (gap₁:d ≤ 2*a) (gap₂:e ≤ 2*b) :
    ReadsWith J.incl (fun _:Unit => u) (atlas c s t T H U G a b m) (atlas c s t T H U G a b n):=by
  obtain ⟨z,w,h⟩ := h
  obtain ⟨k,nz,hd,hn⟩ := h.mono (((column_cover s ne₁ gap₁ z).mul (column_cover t ne₂ gap₂ w)).mul
    (Below.of_le (pull_le_sheets J.incl (map_one _) (map_zero _) c)))
  refine ⟨k,nz,?_,fun _ => ?_⟩
  · change k ∈ sheets _ _
    simp only [atlas,sheets_overlays]
    exact (mul_le_mul' le_rfl (dewPair_le ..)) hd
  · change _ ∈ sheets J.incl (atlas c s t T H U G a b n)
    simp only [atlas,sheets_overlays]
    exact (mul_le_mul' le_rfl (dewPair_le ..)) hn
end OAI.NumberTheory.RankCircuits.Spectral
end
end
-- OAI.NumberTheory.RankCircuits.WFlags.Crisp
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {s:Grain G}
namespace NSA.Grain
structure Crisp (s:Grain G) (g:Scale):Prop where
  le:g ≤ G
  lo:g.Mod s.lo
  hi:g.Mod s.hi
  floor : ∃ d:G.R,0 < d ∧ ¬g.Tiny d ∧ s.MassFloor d
set_option synthInstance.maxSize 2048 in
lemma HasMesh.crisp {a b d e} (h:s.HasMesh a b d e)
    (le:g ≤ G) (l:g.Mod a) (r:g.Mod b)
    (p:0 < d) (q:g.Mod d) (w : ¬g.Tiny d):s.Crisp g :=
  by
    have m:=q.mono le
    have k:¬g.Tiny (G.res d).val:=by
      intro t
      apply w
      simpa only [sub_add_cancel] using (Scale.Tiny.mono (Scale.res_approx m) le).add t
    exact ⟨le,h.lo.symm ▸ l,h.hi.symm ▸ r,G.res d,
      lt_of_le_of_ne (B35.nonneg m p.le) (fun y=>k (by rw [← y,Scale.R.val_zero];exact g.tiny_zero)),k,h.massFloor⟩
end NSA.Grain
structure Ceiling (g:Scale) (f:V.Sub → G.R):Prop where
  le:g ≤ G
  legal_f:Legal f
  top:g.Mod (f ⊤)
  bot:g.Mod (f ⊥)
  roof : ∃ c:G.R,g.Mod c ∧ ∀ u,f u ≤ c
namespace Ceiling
variable {f:V.Sub → G.R} (h:Ceiling g f)
include h
set_option synthInstance.maxSize 2048 in
lemma mod_pos (u):g.Mod (max (f u) 0:G.R):=by
  obtain ⟨c,m,b⟩ := h.roof
  exact D37.md (y:=max c 0) (m.max g.mod_zero) (le_max_right ..) (max_le_max (b u) le_rfl)
set_option maxHeartbeats 535000 in
lemma mod_lift_pos {F:V.Flag} (hf:F.Fits g) :
    g.Mod (max (F.lift f) 0:G.R):=by
  obtain ⟨c,m,b⟩ := h.roof
  have lf:Legal f:=h.legal_f
  have hg:=h.le
  obtain ⟨r,p,mr,w⟩ := hf.bound
  have e : -r ≤ r:=neg_le_self p
  have t:=mr.mono hg
  have bound:lineInt (-r) r (fun x => f (F.cut x)) t.neg t ≤
      (G.res r - G.res (-r)) * c:=by
    have a:Legal (fun x=>f (F.cut x)):=legal_fun fun _ _ u=>lf.map (F.legal.map u)
    have v:Legal (fun _:Hy ℝ=>c):=legal_fun fun _ _ _=>(legal_all c).plot
    rw [←lineInt_const (ma:=t.neg) (mb:=t) e,lineInt_layer _ _ _ _ _ a,lineInt_layer _ _ _ _ _ v]
    apply Piece.integral_le
    intro x
    simp only [Piece.window_val]
    split
    · exact b _
    · exact le_rfl
  rw [Flag.Within.lift w e f t.neg t]
  have a:=B35.resMod hg mr.neg
  have d:=B35.resMod hg mr
  have u:=((a.mul h.top).sub (d.mul h.bot)).add ((d.sub a).mul m)
  have v:=Scale.R.val_le.mpr bound
  simp only [Scale.R.val_mul,Scale.R.val_sub] at v
  simp only [Scale.R.val_max,Scale.R.val_zero,Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul]
  exact B35.down (u.max g.mod_zero) (le_max_right ..) (max_le_max (add_le_add le_rfl v) le_rfl)
set_option maxHeartbeats 535000 in
lemma crisp_cut {F:V.Flag} (o:F.On s) (cr:s.Crisp g)
    (cost:g.Mod (F.lift f)) (x):g.Mod (f (F.cut x)):=by
  rcases s.cases x with l|r|⟨i,hi⟩
  · rw [o.low l]; exact h.top
  · rw [o.high r]; exact h.bot
  have lf:Legal f:=h.legal_f
  obtain ⟨c,m,b⟩ := h.roof
  obtain ⟨d,p,v,w⟩ := cr.floor
  have k:=o.mass_le_lift w (fun u => -f u) (-c)
    (fun _ _ => neg_le_neg (b _)) hi.inside (legal_fun fun _ _ u=>Scale.legal_neg.map (lf.map u))
  rw [Flag.lift_neg _ _] at k
  have l:=B35.resMod cr.le cr.lo
  have u:=B35.resMod cr.le cr.hi
  have y:=(cost.neg.sub ((l.mul h.top.neg).sub (u.mul h.bot.neg))).sub ((u.sub l).mul m.neg)
  have r:=Scale.R.val_le.mpr k
  simp only [Scale.R.val_sub,Scale.R.val_mul,Scale.R.val_neg] at r
  have a:=B35.down y (mul_nonneg (D37.lo p.le) (sub_nonneg.mpr (neg_le_neg (Scale.R.val_le.mpr (b _))))) r
  have j:=a.mul (Scale.mod_inv_of_nontiny v)
  rw [mul_comm d.val,mul_assoc,mul_inv_cancel₀ (D37.positive38 p).ne',mul_one] at j
  simpa only [sub_add_cancel,neg_neg] using (j.add m.neg).neg
end Ceiling
namespace HX.Obj.Flag.Buffered
variable {F:V.Flag} {f:V.Sub → G.R} {d:(fixed ℝ)} {w:G.R} {p:s.Pick}
variable (b:F.Buffered f d w p)
include b
set_option maxHeartbeats 535000 in
lemma lift_margin (e:g ≤ G) (m:g.Mod V.dim)
    (tiny:g.Tiny (w * G.res d:G.R)) :
    AlmostLE (G.res g.v) (F.lift f) ((F.round p).lift f):=by
  have h:=b.lift
  rw [← mul_assoc] at h
  apply (C38.pass e).mpr
  have u:=Scale.R.val_le.mpr h
  rw [Scale.R.val_sub,Scale.R.val_mul] at u
  exact B35.bound (tiny.mul_mod m) u
set_option synthInstance.maxSize 2048 in
lemma round_mod (h:Ceiling g f) (cr:s.Crisp g) (cost:g.Mod (F.lift f))
    (m:g.Mod V.dim) (tiny:g.Tiny (w * G.res d:G.R)) :
    g.Mod ((F.round p).lift f):=by
  have r:=h.mod_lift_pos ((F.round_on p).within.fits cr.lo cr.hi)
  exact B35.bounded cost r ((C38.pass h.le).mp (b.lift_margin h.le m tiny))
    (B35.le (Scale.R.val_le.mpr (le_max_left ..)))
set_option maxHeartbeats 535000 in
lemma stable (h:Ceiling g f) (cr:s.Crisp g) (cost:g.Mod (F.lift f))
    {k:Scale} (up:g ≤ k) (m:k.Mod V.dim)
    (buf:k.Mod (w * G.res d:G.R))
    (large : ¬ k.Mod w) (pos:0 < G.res d)
    (u:HX.Hom V V) (leak:k.Tiny (F.leak u F / G.res d:G.R)) (x) :
    k.Tiny ((u.image ((F.round p).cut x)).leak ((F.round p).cut x)):=by
  have o:=F.round_on p
  rcases s.cases x with l|r|⟨i,hi⟩
  · rw [o.low l];simp;exact k.tiny_zero
  · rw [o.high r];simp;exact k.tiny_zero
  rw [o.cell hi]
  have r:=h.mod_lift_pos (o.within.fits cr.lo cr.hi)
  obtain ⟨δ,pd,ld,base⟩ := cr.floor
  have k1:=b.sample i
  rw [←mul_assoc w] at k1
  have t:k.Tiny (F.bulge d (p.sample i)):=by
    have n:=F.bulge_nonneg b.nonneg (p.sample i)
    have j:=mul_nonneg b.w_nonneg n
    have v:=((r.mono up).sub (cost.mono up)).add (buf.mul m)
    have l:=(mul_le_mul_of_nonneg_right (base i) j).trans k1
    have t:=Scale.R.val_le.mpr (l.trans (add_le_add (sub_le_sub (le_max_left _ 0) le_rfl) le_rfl))
    rw [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul (w*_),Scale.R.val_mul δ] at t
    have a:=B35.down v (mul_nonneg (D37.lo pd.le) (D37.lo j)) t
    by_contra bad
    apply large
    have z:=a.mul (Scale.mod_inv_of_nontiny (G:=k) (x:=δ.val) (fun e=>ld (e.mono up)))
    rw [mul_comm δ.val,mul_assoc,mul_inv_cancel₀ (D37.positive38 pd).ne',mul_one] at z
    have e:(F.bulge d (p.sample i)).val ≠ 0:=fun eq=>bad (eq.symm ▸ k.tiny_zero)
    simpa only [Scale.R.val_mul,mul_assoc,mul_inv_cancel₀ e,mul_one] using z.mul (Scale.mod_inv_of_nontiny bad)
  exact D37.td (y:=F.leak u F/G.res d + F.bulge d (p.sample i)) (leak.add t)
    (Sub.leak_nonneg ..) (b.round_leak u i pos)
end HX.Obj.Flag.Buffered
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.XTR.Stage.Rules
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Stage
open Classical
variable {X Y:V.Flag} {s:Stage X Y}
variable {A B:V.Flag} {f g:Fn} {a b:V.Sub} {p q:Pred}
set_option synthInstance.maxSize 2048 in
theorem Eval.y (s:Stage X Y):s.Eval Y (fun _ y => y) :=
  ⟨s.y,fun _ => rfl⟩
set_option synthInstance.maxSize 2048 in
theorem Eval.x (s:Stage X Y):s.Eval X (fun x _ => x) :=
  ⟨s.x,fun _ => rfl⟩
set_option synthInstance.maxSize 2048 in
theorem Eval.zero (s:Stage X Y):s.Eval 0 (fun _ _ => 0) :=
  ⟨s.F.zero,fun _ => rfl⟩
set_option synthInstance.maxSize 2048 in
theorem Eval.const (s:Stage X Y) (t m):s.Eval (V.const t m) (fun _ _ => t) :=
  ⟨s.F.const t m,fun _ => rfl⟩
set_option synthInstance.maxSize 2048 in
theorem Eval.add (h:s.Eval A f) (k:s.Eval B g) :
    s.Eval (A+B) (fun x y => f x y + g x y):=by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨u.add v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.sup (h:s.Eval A f) (k:s.Eval B g) :
    s.Eval (A ⊔ B) (fun x y => max (f x y) (g x y)):=by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨u.sup v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.inf (h:s.Eval A f) (k:s.Eval B g) :
    s.Eval (A ⊓ B) (fun x y => min (f x y) (g x y)):=by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨u.inf v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.scale (h:s.Eval A f) (t m) :
    s.Eval (A.scale t m) (fun x y => max t 0 * f x y):=by
  obtain ⟨u,e⟩ := h
  refine ⟨u.scale t m,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.shift (h:s.Eval A f) (t m) :
    s.Eval (A.shift t m) (fun x y => f x y+t):=by
  obtain ⟨u,e⟩ := h
  refine ⟨u.shift t m,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.clip (h:s.Eval A f) (t m) :
    s.Eval (A.clip t m) (fun x y => min (max (f x y) (-t)) t):=by
  obtain ⟨u,e⟩ := h
  refine ⟨u.clip t m,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.clamp (h:s.Eval A f) (l hi m n) :
    s.Eval (A.clamp l hi m n) (fun x y => min (max (f x y) l) hi):=by
  obtain ⟨u,e⟩ := h
  refine ⟨u.clamp l hi m n,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.rescore (h:s.Eval A f) (r m b l) :
    s.Eval (A.rescore r m b l) (fun x y => r (f x y)):=by
  obtain ⟨u,e⟩ := h
  refine ⟨u.rescore r m b l,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e]
  rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.combine (h:s.Eval A f) (k:s.Eval B g) (r ok) :
    s.Eval (A.combine B r ok) (fun x y => r (f x y) (g x y)):=by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨u.combine v r ok,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.cut (h:s.Eval A f) (t):s.Mark (A.cut t) (fun x y => t ≤ f x y):=by
  obtain ⟨u,e⟩ := h
  exact (u.marks t).congr (fun i => by rw [e]; rfl)
set_option synthInstance.maxSize 2048 in
theorem Eval.pair (h:s.Eval A f) (k:s.Eval B g) :
    s.Val (A.pair B) (fun x y => f x y * g x y):=by
  obtain ⟨u,e⟩ := h
  obtain ⟨v,d⟩ := k
  refine ⟨fun i => u.res i * v.res i,legal_bin Scale.legal_mul u.legal_res v.legal_res,
    u.pair v,fun i => ?_⟩
  dsimp only [run] at *
  rw [← e,← d]
  exact ⟨(u.mod i).mul (v.mod i),(Scale.res_mul (u.mod i) (v.mod i)).symm⟩
set_option synthInstance.maxSize 2048 in
theorem Eval.tr (h:s.Eval A f):s.Val A.tr f:=by
  obtain ⟨u,e⟩ := h
  refine ⟨u.res,u.legal_res,u.tr,fun i => ?_⟩
  rw [← e]
  exact ⟨u.mod i,rfl⟩
set_option synthInstance.maxSize 2048 in
theorem Mark.inf (h:s.Mark a p) (k:s.Mark b q) :
    s.Mark (a ⊓ b) (fun x y => p x y ∧ q x y) :=
  Frame.Marks.inf h k
set_option synthInstance.maxSize 2048 in
theorem Mark.sup (h:s.Mark a p) (k:s.Mark b q) :
    s.Mark (a ⊔ b) (fun x y => p x y ∨ q x y) :=
  Frame.Marks.sup h k
set_option synthInstance.maxSize 2048 in
theorem Mark.top:s.Mark ⊤ (fun _ _ => True):=s.F.marks_top
set_option synthInstance.maxSize 2048 in
theorem Mark.bot:s.Mark ⊥ (fun _ _ => False):=s.F.marks_bot
set_option synthInstance.maxSize 2048 in
theorem Mark.dim (h:s.Mark a p) :
    s.Val a.dim (fun x y => if p x y then 1 else 0):=by
  have l:=Frame.Marks.legal h
  have:Testable s.F.index:=Scale.Small.testable G _
  refine ⟨fun i => if s.run p i then 1 else 0,legal_switch l (legalK _) (legalK _),?_,?_⟩
  · rw [Frame.Marks.dim h]
    congr 1; funext i; split <;> simp [*]
  · intro i
    dsimp only [run]
    by_cases e:p (s.x.val i) (s.y.val i) <;> simp only [e,if_true,if_false]
    · exact ⟨G.mod_one,Scale.res_one.symm⟩
    · exact ⟨G.mod_zero,Scale.res_zero.symm⟩
set_option synthInstance.maxSize 2048 in
theorem Val.congr {u:G.R} (h:s.Val u f) (g:Fn) (e : ∀ x y,f x y = g x y) :
    s.Val u g:=funext (fun x => funext (e x)) ▸ h
set_option synthInstance.maxSize 2048 in
theorem Mark.leak (h:s.Mark a p) (k:s.Mark b q) :
    s.Val (a.leak b) (fun x y => if p x y ∧ ¬q x y then 1 else 0) :=
  (h.dim.sub (h.inf k).dim).congr _ fun x y => by
    by_cases hp:p x y <;> by_cases hq:q x y <;> simp [hp,hq]
set_option synthInstance.maxSize 2048 in
theorem dim:s.Val V.dim (fun _ _ => 1):=by
  rw [← Sub.dim_top]
  exact Mark.top.dim.congr _ (by simp)
def Two (s:Stage X Y) (a:Prop) (p:Pred):=a ↔ s.AE p
set_option synthInstance.maxSize 2048 in
theorem Eval.within_iff (h:s.Eval A f) (u v) :
    s.Two (A.Within u v) (fun x y => u ≤ f x y ∧ f x y ≤ v):=by
  unfold Two
  obtain ⟨z,e⟩ := h
  simp only [z.within_iff,e]; rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.box_iff (h:s.Eval A f) (v) :
    s.Two (A.box v) (fun x y => |f x y| ≤ v):=by
  unfold Two
  obtain ⟨z,e⟩ := h
  simp only [z.box_iff,e]; rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.le_iff (h:s.Eval A f) (k:s.Eval B g) :
    s.Two (A ≤ B) (fun x y => f x y ≤ g x y):=by
  unfold Two
  obtain ⟨z,e⟩ := h
  obtain ⟨w,d⟩ := k
  simp only [z.le_iff w,e,d]; rfl
set_option synthInstance.maxSize 2048 in
theorem Eval.eq_iff (h:s.Eval A f) (k:s.Eval B g) :
    s.Two (A=B) (fun x y => f x y = g x y):=by
  obtain ⟨z,e⟩ := h
  obtain ⟨w,d⟩ := k
  simp only [Two,z.eq_iff w,e,d]; rfl
set_option synthInstance.maxSize 2048 in
theorem Mark.le_iff (h:s.Mark a p) (k:s.Mark b q) :
    s.Two (a ≤ b) (fun x y => p x y → q x y) :=
  Frame.Marks.le_iff h k
set_option synthInstance.maxSize 2048 in
theorem Mark.eq_iff (h:s.Mark a p) (k:s.Mark b q) :
    s.Two (a=b) (fun x y => p x y ↔ q x y):=by
  simp only [Two,le_antisymm_iff,Frame.Marks.le_iff h k,Frame.Marks.le_iff k h,AE,
    run,iff_def,forall_and]
set_option synthInstance.maxSize 2048 in
theorem Two.goal {u:Prop} (h:s.Two u p):s.Goal u p:=h.mpr
set_option synthInstance.maxSize 2048 in
theorem Two.hyp {u:Prop} (h:s.Two u p):s.Hyp u p:=h.mp
end Stage
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end
-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Arch
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real Filter
def arch_piece (k n:ℕ) (x:ℝ) :=
  (1-x^(k*(n+1)+1))/((n+1)*(k*(n+1)+1:ℝ))
def arch_series (k:ℕ) (x:ℝ) := ∑' n,arch_piece k n x
def arch (k:ℕ) (x:ℝ) :=
  k * (1-x+x*log x) - arch_series k x
private def H (m:ℕ) := ∑ n ∈ Finset.range m,(n+1:ℝ)⁻¹
private lemma H_succ (m):H (m+1) = H m + (m+1:ℝ)⁻¹:=Finset.sum_range_succ _ _
private lemma telescope (f:ℕ → ℝ) (h : ∀ n,f (n+1) ≤ f n)
    (ht:Tendsto f atTop (nhds 0)) :
    HasSum (fun n ↦ f n - f (n+1)) (f 0):=by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr (h n))]
  simp_rw [Finset.sum_range_sub']
  simpa using ht.const_sub (f 0)
private lemma diffs (m:ℕ) :
    HasSum (fun n:ℕ ↦ (n+1:ℝ)⁻¹ - (n+m+1:ℝ)⁻¹) (H m):=by
  induction m with
  | zero => simp [H]
  | succ m ih =>
    have ht:Tendsto (fun n:ℕ ↦ (n+m+1:ℝ)⁻¹) atTop (nhds 0):=by
      simpa [Function.comp_def] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ) |>.comp (tendsto_add_atTop_nat m)
    have h:=telescope _ (fun n ↦ by gcongr; omega) ht
    simp only [Nat.cast_zero,zero_add] at h
    rw [H_succ]
    refine (ih.add h).congr_fun (fun n ↦ ?_)
    push_cast
    ring_nf
open Moments
private lemma sqsum:Summable (fun n:ℕ ↦ 1/(n+1:ℝ)^2):=by
  simpa [Function.comp_def] using
    (summable_one_div_nat_pow.mpr (by norm_num:1 < 2)).comp_injective Nat.succ_injective
lemma arch_piece_bound {k:ℕ} (hk:0 < k) (n:ℕ) {x:ℝ} (hx:x ∈ I) :
    ‖arch_piece k n x‖ ≤ 1/(n+1:ℝ)^2:=by
  have hpow:x^(k*(n+1)+1) ≤ 1:=pow_le_one₀ hx.1 hx.2
  rw [arch_piece,Real.norm_of_nonneg
    (div_nonneg (sub_nonneg.mpr hpow) (by positivity))]
  exact div_le_div₀ (by norm_num) (sub_le_self _ (pow_nonneg hx.1 _)) (by positivity) (by
        rw [sq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have a:(1:ℝ) ≤ k:=by exact_mod_cast hk
        linarith only [le_mul_of_one_le_left (show 0 ≤ (n:ℝ)+1 by positivity) a])
lemma arch_hasSum {k:ℕ} (hk:0 < k) {x:ℝ} (hx:x ∈ I) :
    HasSum (fun n ↦ arch_piece k n x) (arch_series k x) :=
  (sqsum.of_norm_bounded (fun n ↦ arch_piece_bound hk n hx)).hasSum
private lemma series_moment (k n m:ℕ) (hk:0 < k) (hs:n+2 = k*m) :
    Moment n (arch_series k) (H m):=by
  rw [← (diffs m).tsum_eq]
  refine (Moment.tsum_both (F:=arch_piece k) (fun i ↦ ?_) sqsum ?_).1
  · refine (((unit n).sub (pow n _)).div _).reval ?_
    push_cast
    field_simp
    have e:(n:ℝ)+2 = k*m:=by exact_mod_cast hs
    rw [show (n:ℝ) = k*m-2 by linarith only [e]]
    ring
  · intro i x hx
    simp only [RCLike.ofReal_real_eq_id,id_eq,norm_mul,Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
      (arch_piece_bound hk i hx)
private lemma digamma_H (m:ℕ) :
    Complex.digamma (m+1) + (eulerMascheroniConstant:ℂ) = H m:=by
  induction m with
  | zero => simp [H,Complex.digamma_one]
  | succ m ih =>
    have hn (l:ℕ):(m+1:ℂ) ≠ -l:=by
      intro e; apply_fun Complex.re at e; simp at e; linarith only [e,Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) l]
    rw [H_succ]
    push_cast
    rw [Complex.digamma_apply_add_one _ hn,← ih]; ring
lemma arch_moment (k n m:ℕ) (hk:0 < k) (hs:n+2 = k*m) :
    Moment n (fun x ↦ (arch k x:ℂ))
      (-(Complex.digamma ((n+2)/(k:ℂ)) + (eulerMascheroniConstant:ℂ))):=by
  cases m with
  | zero => simp at hs
  | succ m =>
    have hm:Moment n (arch k) (-H m):=by
      refine ((((line n).add (entropy n)).smul (k:ℝ)).sub (series_moment k n _ hk hs)).reval ?_
      rw [H_succ]
      field_simp
      have e:(n:ℝ)+2 = k*((m:ℝ)+1):=by exact_mod_cast hs
      rw [show (n:ℝ) = k*((m:ℝ)+1)-2 by linarith only [e]]
      ring
    refine hm.cast.reval ?_
    rw [Complex.ofReal_neg,← digamma_H]
    have he:(n+2:ℂ) = k*((m:ℂ)+1):=by exact_mod_cast hs
    rw [he,mul_div_cancel_left₀ _ (by exact_mod_cast hk.ne')]
lemma arch_one {x:ℝ} (hx:x ∈ Set.Ico 0 1) :
    arch 1 x = x*log x + (1-x)*log (1-x):=by
  let f (n:ℕ):=(1-x^(n+1))/(n+1:ℝ)
  have ht:Tendsto f atTop (nhds 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact Eventually.of_forall fun n ↦ div_nonneg
        (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2.le)) (by positivity)
    · exact Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
        (sub_le_self _ (pow_nonneg hx.1 _)) (by positivity)
  have hx' : |x| < 1:=by rw [abs_of_nonneg hx.1]; exact hx.2
  have h:HasSum (fun n ↦ f n - f (n+1))
      (arch_series 1 x - (1-x)*(-log (1-x))):=by
    refine ((arch_hasSum (by norm_num) ⟨hx.1,hx.2.le⟩).sub
      ((Real.hasSum_pow_div_log_of_abs_lt_one hx').mul_left (1-x))).congr_fun fun n ↦ ?_
    simp [f,arch_piece]
    field_simp
    rw [pow_succ x (n+1)]
    ring
  have h' := h.tendsto_sum_nat
  simp_rw [Finset.sum_range_sub'] at h'
  have he:=tendsto_nhds_unique h' (ht.const_sub (f 0))
  rw [show f 0 = 1-x by simp [f]] at he
  unfold arch
  push_cast
  linarith only [he]
lemma arch_small {k:ℕ} (hk:0 < k) :
    ∃ A:ℝ,0 < A ∧ ∀ x ∈ I,
      |arch k x - arch k 0| ≤ A*x*(1+|log x|):=by
  let B := ∑' n:ℕ,1/(n+1:ℝ)^2
  have hB:0 ≤ B:=tsum_nonneg (fun _ ↦ by positivity)
  refine ⟨k+B,by positivity,?_⟩
  rintro x ⟨h0,h1⟩
  have hd:=(arch_hasSum hk (by simp [I]:(0:ℝ) ∈ I)).sub (arch_hasSum hk ⟨h0,h1⟩)
  have hp (n:ℕ):arch_piece k n 0 - arch_piece k n x =
      x^(k*(n+1)+1)/((n+1)*(k*(n+1)+1:ℝ)):=by
    rw [arch_piece,arch_piece,← sub_div]
    simp
  simp_rw [hp] at hd
  have hl:0 ≤ arch_series k 0 - arch_series k x :=
    hasSum_le (fun n ↦ by positivity) hasSum_zero hd
  have hu:arch_series k 0 - arch_series k x ≤ x*B:=by
    refine hasSum_le (fun n ↦ ?_) hd (sqsum.hasSum.mul_left x)
    rw [← mul_div_assoc,mul_one,pow_succ]
    exact div_le_div₀ h0 (mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)) (by positivity)
      (by
        rw [sq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have a:(1:ℝ) ≤ k:=by exact_mod_cast hk
        linarith only [le_mul_of_one_le_left (show 0 ≤ (n:ℝ)+1 by positivity) a])
  have a:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h0
  have c:=mul_le_mul_of_nonneg_left (le_abs_self (log x)) a
  have d:=mul_le_mul_of_nonneg_left (neg_le_abs (log x)) a
  have b:=mul_nonneg hB h0
  have e:=mul_nonneg b (abs_nonneg (log x))
  unfold arch
  rw [abs_le]
  simp only [sub_zero,zero_mul,add_zero]
  constructor <;> linarith only [a,b,c,d,e,hl,hu]
end OAI.NumberTheory.RankCircuits.Zeta
end
end
-- OAI.NumberTheory.RankCircuits.EC.DiskMax
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Filter Topology
lemma World.exists_between (w:World) {a b:ℝ} (ha:0 < a) (h:a < b) :
    ∃ z,a < w.v z ∧ w.v z < b:=by
  obtain ⟨c,u⟩ : ∃ c,1 < w.v c:=by
    cases w with
    | inf g => exact ⟨2,by rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.inf_num];norm_num⟩
    | @fin p e =>
      refine ⟨(p.val:ℂ)⁻¹,?_⟩
      rw [map_inv₀,OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_p,inv_inv]
      exact_mod_cast p.prop.one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (w.v c) (one_lt_div ha |>.mpr h)
  have n0:0 < n:=Nat.pos_of_ne_zero (by rintro rfl; rw [pow_zero] at hn; exact u.not_gt hn)
  rw [div_pow,lt_div_iff₀ (pow_pos ha _)] at hn
  obtain ⟨m,l,r⟩ := exists_mem_Ico_zpow (pow_pos ha n) u
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ (m+1)) n0
  refine ⟨z,?_⟩
  rw [←pow_lt_pow_iff_left₀ ha.le (w.v.nonneg _) n0.ne',
    ←pow_lt_pow_iff_left₀ (w.v.nonneg _) (ha.trans h).le n0.ne',←map_pow,hz,map_zpow₀]
  refine ⟨r,?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans u).ne']
  exact (mul_le_mul_of_nonneg_right l (w.v.nonneg _)).trans_lt (by rwa [mul_comm])
lemma Model.exists_between (E:Model) (w:World) [Mist.Ultra w.v]
    {a b:ℝ} (hb:0 < b) (hb1:b ≤ 1) (h:a < b) :
    ∃ P,a < E.rho w P ∧ E.rho w P < b:=by
  obtain ⟨z,l,r⟩ := w.exists_between (a:=max a (b/2)) (b:=b)
    (by (first | nlinarith [hb] | (field_simp; nlinarith [hb]) | grind)) (by (first | nlinarith [h,hb] | (field_simp; nlinarith [h,hb]) | grind))
  obtain ⟨P,np,x⟩ := E.T.x_surj (z⁻¹ ^ 2)
  have m:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_x E) w np
  rw [x] at m
  have vz:0<w.v z:=(half_pos hb).trans_le ((le_max_right ..).trans l.le)
  have u:w.v z<1:=r.trans_le hb1
  rw [map_pow,map_inv₀,max_eq_right (one_le_pow₀ (one_le_inv₀ vz |>.mpr u.le)),
    inv_pow,←div_eq_mul_inv,div_eq_iff (pow_ne_zero 2 vz.ne'),one_mul] at m
  have e:= (sq_eq_sq₀ (E.rho_nonneg w P) vz.le).mp m
  exact ⟨P,e.symm ▸ (show a<w.v z ∧ w.v z<b from ⟨(le_max_left ..).trans_lt l,r⟩)⟩
namespace Geo
variable (E:Geo) (w:World)
def rim (r:ℝ):Filter Z:=comap (fun x ↦ E.rho w (pr x)) (𝓝[<] r)
lemma rim_lim (r):Tendsto (fun x ↦ E.rho w (pr x)) (E.rim w r) (𝓝 r) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds
lemma rim_lt (r) : ∀ᶠ x in E.rim w r,E.rho w (pr x) < r:=tendsto_comap self_mem_nhdsWithin
lemma rim_gt {r a} (h:a < r) : ∀ᶠ x in E.rim w r,a < E.rho w (pr x) :=
  E.rim_lim w r (lt_mem_nhds h)
variable [Mist.Ultra w.v] {r:ℝ}
lemma rim_neBot (hr:0 < r) (hr1:r ≤ 1):(E.rim w r).NeBot:=by
  apply comap_neBot_iff.mpr
  intro s hs
  obtain ⟨a,l,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  obtain ⟨P,b⟩ := E.exists_between w hr hr1 l
  exact ⟨P.up,h (by simpa only [pr_up,Set.mem_Ioo] using b)⟩
private lemma disk_delta (good:E.slack w=1) (P):E.delta w P=E.rho w P:=by
  have q:=E.delta_compare w P
  rw [good,one_mul,one_mul] at q
  exact le_antisymm q.1 q.2
private lemma disk_sub (P Q):
    E.rho w (P-Q) ≤ max (E.rho w P) (E.rho w Q) ∧
    E.rho w P ≤ max (E.rho w (P-Q)) (E.rho w Q) ∧
    E.rho w Q ≤ max (E.rho w P) (E.rho w (P-Q)):=by
  simpa only [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_ultra,one_mul] using
    OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_sub_rules E.toModel w P Q
private lemma disk_far {P Q} (h:E.rho w P<E.rho w Q):E.rho w (P-Q)=E.rho w Q:=by
  obtain ⟨a,_,b⟩:=disk_sub E w P Q
  rw [max_eq_right h.le] at a
  exact le_antisymm a ((le_max_iff.mp b).resolve_left h.not_ge)
lemma rim_delta (good:E.slack w = 1) {P} (hp:E.rho w P < r) (Q) :
    ∀ᶠ x in E.rim w r,E.delta w (P-Q) ≤ E.delta w (pr x - Q):=by
  rcases lt_or_ge (E.rho w Q) r with h|h
  · filter_upwards [E.rim_gt w h,E.rim_gt w hp] with x a b
    rw [disk_delta E w good,disk_delta E w good]
    exact (disk_sub E w P Q).1.trans ((max_le b.le a.le).trans
      ((le_max_iff.mp (disk_sub E w (pr x) Q).2.1).resolve_right a.not_ge))
  · filter_upwards [E.rim_lt w r] with x a
    rw [disk_delta E w good,disk_delta E w good,disk_far E w (hp.trans_le h),
      disk_far E w (a.trans_le h)]
variable {d:ℤ} {z:Z} {f:Z → ℂ}
lemma rim_sec (good:E.slack w = 1) (hf:E.T.Sec d z f)
    {x} (hx:E.rho w (pr x) < r) :
    ∀ᶠ y in E.rim w r,
      w.v (f x) / E.weight w d z x ≤ w.v (f y) / E.weight w d z y:=by
  obtain ⟨P,c,hc,e⟩ := E.cost_bound_factor w hf
  filter_upwards [eventually_all.mpr (fun i ↦ E.rim_delta w good hx (P i))] with y h
  rw [e,e]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ E.delta_nonneg ..) (fun i _ ↦ h i)) hc
lemma cost_constant (good:E.slack w = 1) (hf:E.T.Sec d z f)
    (hn : ∀ x,E.rho w (pr x) < r → f x ≠ 0)
    {x y} (hx:E.rho w (pr x) < r) (hy:E.rho w (pr y) < r) :
    w.v (f x) / E.weight w d z x = w.v (f y) / E.weight w d z y:=by
  obtain ⟨P,c,_,e⟩ := E.cost_bound_factor w hf
  rw [e,e]
  refine congrArg (c * ·) (Finset.prod_congr rfl (fun i hi ↦ ?_))
  have far:r ≤ E.rho w (P i):=by
    by_contra! lt
    obtain ⟨u,hu⟩ := pr_surjective (P i)
    apply hn u (by rwa [hu])
    rw [←E.cost_zero w d z u,e,Finset.prod_eq_zero hi (by simp [hu]),mul_zero]
  rw [disk_delta E w good,disk_delta E w good,disk_far E w (hx.trans_le far),
    disk_far E w (hy.trans_le far)]
set_option maxHeartbeats 540000 in
lemma rim_regular (good:E.slack w = 1)
    (hf:E.T.Regular d z {x | E.rho w (pr x) < r} f) {x} (hx:E.rho w (pr x) < r) :
    ∀ᶠ y in E.rim w r,
      w.v (f x) / E.weight w d z x ≤ w.v (f y) / E.weight w d z y:=by
  obtain ⟨k,t,n,b,hn,hb,e⟩ := hf
  filter_upwards [E.rim_sec w good hn hx,E.rim_lt w r] with y h hy
  rw [(e x hx).2,(e y hy).2,E.weight_add,E.weight_add] at h
  have j:=E.cost_constant w good hb (fun u hu ↦ (e u hu).1) hx hy
  rw [map_mul,map_mul,mul_div_mul_comm,mul_div_mul_comm,←j] at h
  have pos:0<w.v (b x)/E.weight w k t x:=div_pos (w.v.pos (e x hx).1) (E.weight_pos ..)
  exact le_of_mul_le_mul_right h pos
end Geo
lemma Theta.Regular.divide_sigma {T:Theta} {d z f S}
    (hf:T.Regular d z S f) (hs:0 ∈ S) (h0:f 0 = 0) :
    ∃ g,T.Regular (d-1) z S g ∧ ∀ x ∈ S,f x = T.sigma x * g x:=by
  obtain ⟨k,t,n,b,hn,hb,e⟩ := hf
  obtain ⟨m,hm,eq⟩ := hn.divide_psi (a:=0) (by rw [neg_zero,(e 0 hs).2,h0,zero_mul])
  refine ⟨fun x ↦ m x / b x,⟨k,t,m,b,hm.adjust (by abel) (by abel),hb,
    fun x hx ↦ ⟨(e x hx).1,(div_mul_cancel₀ _ (e x hx).1).symm⟩⟩,fun x hx ↦ ?_⟩
  rw [←mul_div_assoc,eq_div_iff (e x hx).1,←(e x hx).2,eq,Theta.psi_zero_left]
namespace Geo
variable (E:Geo) (w:World) [Mist.Ultra w.v]
  (good:E.slack w = 1) {r:ℝ} (hr:0 < r) (hr1:r ≤ 1)
  {d:ℤ} {z:Z} {f:Z → ℂ}
include good hr hr1
lemma schwarz (hf:E.T.Regular d z {x | E.rho w (pr x) < r} f)
    (h0:f 0 = 0) {B:ℝ}
    (b : ∀ᶠ x in E.rim w r,w.v (f x) / E.weight w d z x ≤ B)
    {x} (hx:E.rho w (pr x) < r) :
    w.v (f x) / E.weight w d z x ≤ B * (E.rho w (pr x) / r):=by
  have:=E.rim_neBot w hr hr1
  obtain ⟨g,hg,e⟩ := hf.divide_sigma (by simpa) h0
  let v y:=w.v (g y) / E.weight w (d-1) z y
  have m y (hy:E.rho w (pr y) < r) :
      w.v (f y) / E.weight w d z y = E.rho w (pr y) * v y:=by
    have a:=E.weight_sub w d 1 z 0 y
    rw [sub_zero,weight_zero,Int.cast_one,one_mul] at a
    rw [e y hy,map_mul,metric]
    unfold v
    rw [disk_delta E w good,a,div_div_eq_mul_div]
    ring
  have t:r * v x ≤ B:=by
    apply le_of_tendsto ((E.rim_lim w r).mul_const (v x))
    filter_upwards [E.rim_regular w good hg hx,b,E.rim_lt w r] with y h l hy
    rw [m y hy] at l
    exact (mul_le_mul_of_nonneg_left h (E.rho_nonneg ..)).trans l
  rw [m x hx]
  exact (mul_le_mul_of_nonneg_left ((le_div_iff₀' hr).mpr t) (E.rho_nonneg w _)).trans_eq
    (by ring)
lemma ell_schwarz {g:Pt → ℂ} (hg:E.T.Ell {P | E.rho w P < r} g) (h0:g 0 = 0) {B:ℝ}
    (b : ∀ P,E.rho w P < r → w.v (g P) ≤ B) {P} (hp:E.rho w P < r) :
    w.v (g P) ≤ B * (E.rho w P / r):=by
  obtain ⟨x,rfl⟩ := pr_surjective P
  simpa using E.schwarz w good hr hr1 hg.regular (by simpa) (B:=B) (by
    filter_upwards [E.rim_lt w r] with y hy; simpa using b _ hy) hp
lemma ell_lipschitz {g:Pt → ℂ} (hg:E.T.Ell {P | E.rho w P < r} g) {B:ℝ}
    (b : ∀ P,E.rho w P < r → w.v (g P) ≤ B) {P Q} (hp:E.rho w P < r) (hq:E.rho w Q < r) :
    w.v (g P - g Q) ≤ B * (E.rho w (P-Q) / r):=by
  have add (X) (h:E.rho w X < r):E.rho w (X+Q) < r:=by
    have j:=OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_add E.toModel w X Q
    rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_ultra,one_mul] at j
    exact j.trans_lt (max_lt h hq)
  have e:=E.ell_schwarz w good hr hr1
    ((hg.translate Q (s' := {P | E.rho w P < r}) add).sub (E.T.ell_const (g Q))) (by simp)
    (B:=B) (fun X h ↦ by
      have a:=OAI_S2Pin.NumberTheory.RankCircuits.EC.World.v_add w (g (X+Q)) (-g Q)
      rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.World.loss_ultra,one_mul,w.v.map_neg] at a
      exact a.trans (max_le (b _ (add _ h)) (b Q hq))) (P:=P-Q)
      ((disk_sub E w P Q).1.trans_lt (max_lt hp hq))
  simpa using e
end Geo
end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.EC.Growth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Base
open Aut
variable (E:Base) {m n:ℕ} {g:G}
lemma drift_step (hg:g ∈ E.Fix n) {P} (hp:P ∈ E.level (n*m)) :
    E.auto g P - P ∈ grid m:=by
  rw [← E.nsmul_level] at hp
  rw [mem_grid,smul_sub,← map_nsmul,E.fix_point hg hp,sub_self]
lemma lead_step (hg:g ∈ E.Fix n) {z} (hz:pr z ∈ E.level (n*m))
    (hp:E.auto g (pr z) = pr z) :
    (g (E.T.lead z) / E.T.lead z) ^ (m^2) = 1:=by
  rw [← E.nsmul_level,← map_nsmul] at hz
  let x:E.Match g := ⟨(z,z),hp⟩
  change E.ratio x ^ _ = 1
  rw [← Model.ratio_nsmul,Model.ratio,map_nsmul,map_nsmul]
  change g (E.T.lead (m • z)) / E.T.lead (m • z) = 1
  exact (div_eq_one_iff_eq (by simp)).mpr (E.of_Fix hg (.lead _ hz))
variable [NeZero n] [NeZero m]
lemma unity_step (hg:g ∈ E.Fix n) {ζ:ℂ} (hζ:IsPrimitiveRoot ζ (condN (n*m))) :
    (g ζ / ζ) ^ (m^2) = 1:=by
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hζ.ne_zero (NeZero.ne _))),← map_pow]
  apply E.of_Fix hg
  apply Deck.unity
  rw [← pow_mul,show m^2 * condN n = condN (n*m) by unfold condN; ring]
  exact hζ.pow_eq_one
namespace Tune
variable {E} {ι:Type} [Finite ι] (T:Tune E ι)
include T
lemma point_step {H:Subgroup G} (hle:H ≤ E.Fix n)
    (h : ∀ g ∈ H,∀ P ∈ grid m,E.auto g P = P) :
    ∃ K:Subgroup G,K ≤ H ∧ K.index ∣ H.index * m ^ (2 * Nat.card ι) ∧
      ∀ g ∈ K,∀ P ∈ E.level (n*m),E.auto g P = P:=by
  let P i:=pr (T.gens (n*m) i)
  let d (g:H) (i):Grid m :=
    ⟨E.auto g (P i) - P i,E.drift_step (hle g.property) (T.gens_mem i)⟩
  obtain ⟨K,hK,D,F⟩ := kill (Multiplicative.ofAdd ∘ d) (by
    intro g k
    change d (g*k) = d g + d k
    funext i
    ext
    have e:E.auto g (E.auto k (P i) - P i) = E.auto k (P i) - P i :=
      h _ g.property _ (d k i).property
    rw [map_sub] at e
    change E.auto (g.val*k.val) _ - _ = _ - _ + (E.auto k (P i) - P i)
    rw [Model.auto_mul,← e]
    abel)
  change _ ∣ _ * Nat.card (ι → Grid m) at D
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=Grid m),Grid.card,← pow_mul] at D
  refine ⟨K,hK,D,fun g hg => T.fixes_level (fun i => sub_eq_zero.mp ?_)⟩
  exact congrArg (fun y => (Multiplicative.toAdd y i).val) (F g hg)
def rate (ι:Type):ℕ :=
  2 * Nat.card ι + 2 * Nat.card (Option (ι ⊕ ι × ι))
lemma step {H:Subgroup G} (hle:H ≤ E.Fix n)
    (h : ∀ g ∈ H,∀ P ∈ grid m,E.auto g P = P)
    (μ : ∀ g ∈ H,∀ z:ℂ,z ^ (m^2) = 1 → g z = z) :
    (E.Fix (n*m)).index ∣ H.index * m ^ rate ι:=by
  obtain ⟨K,hK,D,hp⟩ := T.point_step hle h
  obtain ⟨ζ,hζ⟩ : ∃ ζ:ℂ,IsPrimitiveRoot ζ (condN (n*m)) :=
    ⟨_,Complex.isPrimitiveRoot_exp _ (NeZero.ne _)⟩
  let b:=T.gens (n*m)
  let x:Option (ι ⊕ ι × ι) → ℂ
    | none => ζ
    | some (.inl i) => E.T.lead (b i)
    | some (.inr (i,j)) => E.T.lead (b i + b j)
  obtain ⟨L,hL,D',F⟩ := radicals (fun g hg => μ g (hK hg)) x (by
    intro g hg
    have hgn:=hle (hK hg)
    have lead {z} (hz:pr z ∈ E.level (n*m)):=E.lead_step hgn hz (hp _ hg _ hz)
    rintro (_ | (i|⟨i,j⟩))
    · exact E.unity_step hgn hζ
    · exact lead (T.gens_mem i)
    · exact lead (z:=b i + b j) (by rw [map_add]; exact add_mem (T.gens_mem i) (T.gens_mem j)))
  have sub:L ≤ E.Fix (n*m):=by
    intro g hg
    refine E.mem_Fix (E.of_Fix (hle (hK (hL hg))) .root) ?_ (hp _ (hL hg)) ?_
    · intro z hz
      have he:g ζ = ζ:=F g hg none
      obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      rw [map_pow,he]
    · intro z hz
      exact E.lead_fixed (fun i => hp _ (hL hg) _ (T.gens_mem i))
        (fun i => F g hg (some (.inl i))) (fun i j _ => F g hg (some (.inr (i,j))))
        (T.mem_closure.mpr hz)
  rw [rate,pow_add,← mul_assoc,pow_mul m 2 (Nat.card (Option _))]
  exact (Subgroup.index_dvd_of_le sub).trans (D'.trans (mul_dvd_mul_right D _))
lemma step_dvd (hm:m ∣ n) :
    (E.Fix (n*m)).index ∣ (E.Fix n).index * m ^ rate ι:=by
  refine T.step le_rfl (fun _ hg _ hp => E.fix_point hg (E.grid_level n (grid_mono hm hp))) ?_
  intro g hg z hz
  rw [← orderOf_dvd_iff_pow_eq_one] at hz
  exact E.of_Fix hg (.unity _ (orderOf_dvd_iff_pow_eq_one.mp (hz.trans
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hm 2) 2))))
lemma finite_index (m:ℕ) [NeZero m]:(E.Fix m).index ≠ 0:=by
  let s:Set ℂ := {E.root,-E.root} ∪ {z | z ^ (m^2) = 1} ∪
    (E.T.x '' grid m) ∪ (E.T.y '' grid m)
  have hs:s.Finite:=by
    have hf:(grid m:Set Pt).Finite:=inferInstanceAs (Finite (Grid m))
    refine ((((Set.finite_singleton _).insert _).union ?_).union (hf.image _)).union
      (hf.image _)
    exact (Set.finite_range (fun z:rootsOfUnity (m^2) ℂ => z.val.val)).subset
      (fun z hz => ⟨rootsOfUnity.mkOfPowEq _ hz,rfl⟩)
  obtain ⟨H,hH,F⟩ := fixes_finite hs (by
    rintro g z ((((rfl|rfl)|hz)|⟨P,hp,rfl⟩)|⟨P,hp,rfl⟩)
    · exact .inl (.inl (.inl (E.root_pm g)))
    · refine .inl (.inl (.inl ?_))
      rcases E.root_pm g with h|h <;> simp [h]
    · refine .inl (.inl (.inr ?_))
      change _ ^ _ = 1 at hz ⊢
      rw [← map_pow,hz,map_one]
    · exact .inl (.inr ⟨_,(E.auto_grid g).mpr hp,E.auto_x _ _⟩)
    · exact .inr ⟨_,(E.auto_grid g).mpr hp,E.auto_y _ _⟩)
  have h1:H ≤ E.Fix 1:=by
    have one {P} (hp:P ∈ E.level 1):P ∈ E.seed:=by simpa [E.mem_level] using hp
    intro g hg
    refine E.mem_Fix (F g hg _ (.inl (.inl (.inl (.inl rfl))))) ?_
      (fun P hp => E.seed_fixed g P (one hp)) (fun z hz => T.fixed g z (one hz))
    intro z hz
    change z^2 = 1 at hz
    rcases sq_eq_one_iff.mp hz with rfl|rfl <;> simp
  rw [← one_mul m]
  refine (Nat.pos_of_dvd_of_pos (T.step h1 ?_ ?_)
    (Nat.pos_of_ne_zero (mul_ne_zero hH (pow_ne_zero _ (NeZero.ne _))))).ne'
  · intro g hg P hp
    exact (E.auto_congr (h:=1) (F g hg _ (.inl (.inr ⟨_,hp,rfl⟩)))
      (F g hg _ (.inr ⟨_,hp,rfl⟩))).trans (E.auto_one _)
  · exact fun g hg z hz => F g hg z (.inl (.inl (.inr hz)))
lemma arithmetic (n:ℕ) [NeZero n] :
    NumberField (E.field n) ∧ IsGalois ℚ (E.field n) ∧
      Module.finrank ℚ (E.field n) = (E.Fix n).index :=
  (T.stable n).arithmetic (T.finite_index n)
lemma growth (hm:m ∣ n) (r:ℕ) :
    (E.Fix (n * m^r)).index ∣ (E.Fix n).index * m ^ (r * rate ι):=by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc,Nat.succ_mul,pow_add,← mul_assoc]
    exact (T.step_dvd (dvd_mul_of_dvd_left hm _)).trans (mul_dvd_mul_right ih _)
end Tune
end OAI.NumberTheory.RankCircuits.EC.Base
end
end
-- OAI.NumberTheory.RankCircuits.EC.MetricExists
section
namespace OAI.NumberTheory.RankCircuits.EC.Model
theorem exists_geo (E:Model) : ∃ G:Geo,G.toModel = E:=by
  obtain ⟨A,a⟩ := E.arch_metric
  let B := |(discriminant E.a E.b:ℝ)|^2
  obtain ⟨N,n⟩ := exists_nat_gt (max A B)
  let C:=N + E.a.natAbs + E.b.natAbs + 1
  have large:max A B ≤ C:=n.le.trans (by exact_mod_cast show N ≤ C by unfold C; omega)
  have ex (w) : ∃ q d,E.MetricAt w C q d:=by
    cases w with
    | inf g =>
      obtain ⟨q,d,m⟩ := a g
      exact ⟨q,d,m.mono ((le_max_left ..).trans large)⟩
    | fin e =>
      obtain ⟨q,d,m⟩ := E.finite_metric (.fin e)
      exact ⟨q,d,m.mono ((le_max_right ..).trans large)⟩
  choose q d met using ex
  exact ⟨{
    toModel:=E
    delta:=d
    logN:=q
    metric w:=(met w).metric
    quadratic w:=(met w).quadratic
    Cgeo:=C
    Cgeo_pos:=Nat.succ_pos _
    coeff:=by unfold C; omega
    x_metric w:=(met w).x
    arch_upper g:=(met (.inf g)).upper
    arch_lower g:=(met (.inf g)).lower
    x_exact e P hp h:=by
      rw [← World.v_fin] at h ⊢
      have x:=E.rho_x (.fin e) hp
      have small (h:1 < (World.fin e).v (E.T.x P)):E.rho (.fin e) P < 1:=by
        by_contra! hn
        have hp2:1 ≤ E.rho (.fin e) P ^2:=by
          nlinarith [mul_nonneg (sub_nonneg.mpr hn) (add_nonneg (zero_le_one.trans hn) zero_le_one)]
        rw [max_eq_right h.le] at x
        have hh:1 < E.rho (.fin e) P ^2 * (World.fin e).v (E.T.x P):=by
          calc
            1 < (World.fin e).v (E.T.x P):=h
            _ ≤ _:=le_mul_of_one_le_left ((World.fin e).v.nonneg _) hp2
        exact (ne_of_lt hh x.symm).elim
      rw [(met (.fin e)).exact P (h.imp_right small)]
      exact x
  },rfl⟩
end OAI.NumberTheory.RankCircuits.EC.Model
end
-- OAI.NumberTheory.RankCircuits.EC.Prepare
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC
open Steps
structure Shoots (r:ℕ) where
  lift:Steps r →+ Z
def Shoots.point {r} (S:Shoots r):=pr.comp S.lift
lemma Shoots.pr_lift {r} (S:Shoots r) (x):pr (S.lift x) = S.point x:=rfl
namespace Model
structure Prepared (E:Model) {r} (S:Shoots r) (bad:Finset Nat.Primes):Prop where
  inj:Function.Injective S.point
  rat : ∀ x,E.Rational (S.point x)
  flat : ∀ x,pr (bar (S.lift x)) = 0
  small : ∀ p ∈ bad,∀ e:ℂ ≃+* Cp p,∀ x,E.rho (.fin e) (S.point x) < 1
variable {r:ℕ}
lemma prepare {E:Model} {a:Steps r →+ Pt} (ha:Function.Injective a)
    (rat : ∀ x,E.Rational (a x)) (bad:Finset Nat.Primes) :
    ∃ S:Shoots r,E.Prepared S bad:=by
  let z i:=(a (step i)).up
  choose b bp bf using fun i => bar_tors (z i)
  choose d dp ds using fun (i:Fin r × bad) => (rat (step i.1)).disk i.2
  let n:=(∏ i,b i) * ∏ j,d j
  have pos:0 < n:=mul_pos (Finset.prod_pos fun i _ => bp i) (Finset.prod_pos fun j _ => dp j)
  let S:Shoots r := ⟨combine (fun i => n • z i)⟩
  have step' (i):S.lift (step i) = n • z i:=combine_step _ _
  have point (x):S.point x = a (n • x):=by
    induction x using Steps.induction with
    | basis i => rw [← S.pr_lift,step',map_nsmul,map_nsmul,pr_up]
    | zero => simp
    | add _ _ hx hy => rw [map_add,hx,hy,smul_add,map_add]
    | neg _ hx => rw [map_neg,hx,smul_neg,map_neg]
  refine ⟨S,?_,?_,?_,?_⟩
  · intro x y h
    rw [point,point] at h
    exact nsmul_right_injective pos.ne' (ha h)
  · intro x; rw [point]; exact rat _
  · intro x
    induction x using Steps.induction with
    | basis i =>
      obtain ⟨m,hm⟩ : b i ∣ n :=
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
      rw [step',map_nsmul,hm,mul_comm,mul_smul,map_nsmul,bf,smul_zero]
    | zero => simp
    | add _ _ hx hy => simp [hx,hy]
    | neg _ hx => simp [hx]
  · intro p hp e x
    induction x using Steps.induction with
    | basis i =>
      let j:Fin r × bad:=(i,⟨p,hp⟩)
      obtain ⟨m,hm⟩ : d j ∣ n :=
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
      rw [point,map_nsmul,hm,mul_comm,mul_smul]
      exact (E.rho_nsmul_le ..).trans_lt (ds j e)
    | zero => simp
    | add _ _ hx hy => rw [map_add]; exact ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_ultra E (.fin e) _ _)).trans_lt (max_lt hx hy)
    | neg _ hx => simpa
inductive Key:Steps r → Prop
  | one (i):Key (step i)
  | pair (i j) (ne:i ≠ j):Key (step i + step j)
lemma Key.ne {x:Steps r} (h:Key x):x ≠ 0:=by
  intro he
  cases h with
  | one i => simpa using congrFun he i
  | pair i j ne => simpa [step,Pi.single_apply,ne,Ne.symm ne] using congrFun he i
lemma set_keys {a:Steps r →+ Pt} (ha:Function.Injective a)
    (f:Steps r → ℂ) (hf : ∀ x,Key x → f x ≠ 0) :
    ∃ B:Bichar Pt ℂ,∀ x,Key x → B (a x) (a x) = f x:=by
  let y x:=Complex.log (f x)
  let M i j:=if i = j then y (step i) else
    (y (step i + step j) - y (step i) - y (step j))/2
  choose l hl using fun i => extends_hom ha (combine (M i))
  choose k hk using fun i =>
    extends_hom ha (combine (fun j => if i = j then (1:ℂ) else 0))
  let A P Q := ∑ i,k i P * l i Q
  have lft P Q R:A (P+Q) R = A P R + A Q R:=by
    simp [A,add_mul,Finset.sum_add_distrib]
  have rgt P Q R:A P (Q+R) = A P Q + A P R:=by
    simp [A,mul_add,Finset.sum_add_distrib]
  have m i j:A (a (step i)) (a (step j)) = M i j:=by simp [A,hk,hl]
  refine ⟨{
    toFun:=fun P Q => Complex.exp (A P Q)
    nz:=fun _ _ => Complex.exp_ne_zero _
    left:=fun _ _ _ => by rw [lft,Complex.exp_add]
    right:=fun _ _ _ => by rw [rgt,Complex.exp_add] },?_⟩
  intro x hx
  suffices A (a x) (a x) = y x from
    (congrArg Complex.exp this).trans (Complex.exp_log (hf x hx))
  cases hx with
  | one i => simp [m,M]
  | pair i j ne =>
    simp [lft,rgt,m,M,ne,Ne.symm ne,add_comm (step j) (step i)]
    ring
def multiply (B D:Bichar Pt ℂ):Bichar Pt ℂ where
  toFun P Q:=B P Q * D P Q
  nz:=by simp
  left _ _ _:=by rw [B.add_left,D.add_left,mul_mul_mul_comm]
  right _ _ _:=by rw [B.add_right,D.add_right,mul_mul_mul_comm]
def adjust (E:Model) (B:Bichar Pt ℂ):Model :=
  { E with T := { E.T with gauge:=multiply E.T.gauge B } }
lemma sigma_adjust (E:Model) (B:Bichar Pt ℂ) (z) :
    (E.adjust B).T.sigma z = E.T.sigma z * B (pr z) (pr z):=by
  have q:(E.adjust B).T.q z z = E.T.q z z * B (pr z) (pr z):=(mul_assoc ..).symm
  rw [Theta.sigma,q,← mul_assoc]; rfl
variable {E:Model} {S:Shoots r} {bad:Finset Nat.Primes}
lemma Prepared.point_ne (H:E.Prepared S bad) {x} (hx:Key x) :
    pr (S.lift x) ≠ 0:=(map_ne_zero_iff _ H.inj).mpr hx.ne
structure Primed (E:Model) (S:Shoots r) (bad:Finset Nat.Primes):Prop
    extends E.Prepared S bad where
  fixed : ∀ x,Key x → ∀ g:Aut.G,g (E.T.sigma (S.lift x)) = E.T.sigma (S.lift x)
  norm : ∀ x,Key x → ∀ p:Nat.Primes,∀ e:ℂ ≃+* Cp p,
    (World.fin e).v (E.T.sigma (S.lift x)) = E.rho (.fin e) (S.point x)
lemma Prepared.prime (H:E.Prepared S bad) :
    ∃ F:Model,F.a = E.a ∧ F.b = E.b ∧ F.Primed S bad:=by
  choose! d dn df dv using
    fun x (hx:Key x) => (H.rat x).denominator (H.point_ne hx)
  have ne (x) (hx:Key x):E.T.sigma (S.lift x) ≠ 0 :=
    mt (E.T.sigma_eq_zero _).mp (H.point_ne hx)
  obtain ⟨B,hB⟩ := set_keys H.inj (fun x => d x / E.T.sigma (S.lift x))
    (fun x hx => div_ne_zero (dn x hx) (ne x hx))
  have eq (x) (hx:Key x):(E.adjust B).T.sigma (S.lift x) = d x:=by
    rw [sigma_adjust,S.pr_lift,hB _ hx,mul_div_cancel₀ _ (ne x hx)]
  refine ⟨E.adjust B,rfl,rfl,⟨H.inj,H.rat,H.flat,H.small⟩,?_,?_⟩
  · intro x hx g; rw [eq x hx]; exact df x hx g
  · intro x hx p e; rw [eq x hx]; exact dv x hx p e
end Model
end OAI.NumberTheory.RankCircuits.EC
end
end
-- OAI.NumberTheory.RankCircuits.WFlags.Pass
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
namespace Ceiling
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
variable {F:V.Flag} {f:V.Sub → G.R} (h:Ceiling g f)
include h
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
lemma pass_window {l r} (hf:F.Within l r) (e:l ≤ r)
    (ml:g.Mod l) (mr:g.Mod r) (cost:g.Mod (F.lift f))
    {W} (high:g ≤ W) (etop:W ≤ G)
    (B:(fixed ℝ) → G.R)
    (up : ∀ x,l < x → x ≤ r → W.Mod (max (B x) 0:G.R))
    (ok : ∀ x,l < x → x ≤ r → W.Mod (f (F.cut x)) →
      OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v) (B x) 0)
    (L:Legal B:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (G.res g.v)
      (lineInt l r B (ml.mono h.le) (mr.mono h.le)) 0:=by
  have hg:=h.le
  obtain ⟨c,m,b⟩ := h.roof
  have:Legal f:=h.legal_f
  have a:=ml.mono hg
  have t:=mr.mono hg
  rw [hf.lift e f a t] at cost
  let pot:=lineInt l r (fun _ => c) a t -
    lineInt l r (fun x => f (F.cut x)) a t
  have mp:g.Mod pot:=by
    unfold pot
    rw [lineInt_const e]
    have u:=B35.resMod hg ml
    have v:=B35.resMod hg mr
    have j:=cost.sub ((u.mul h.top).sub (v.mul h.bot))
    simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul,add_sub_cancel_left] at j
    exact ((v.sub u).mul m).sub j
  refine spend le_rfl hg pot mp ?_
  intro d pd nd
  rw [zero_add]
  have k:Legal (fun _:Hy ℝ=>c):=legal_fun fun _ _ _=>(legal_all c).plot
  have u:Legal (fun x=>f (F.cut x)):=legal_fun fun _ _ v=>this.map (F.legal.map v)
  unfold pot
  rw [lineInt_layer _ _ _ _ _ L,lineInt_layer _ _ _ _ _ k,lineInt_layer _ _ _ _ _ u,
    ← Piece.integral_sub,← Piece.integral_smul]
  with_reducible_and_instances apply Piece.Layer.both
  intro x
  simp only [Piece.Layer.Rule.Goal,Piece.smul_val,Piece.sub_val,Piece.window_val]
  split
  · next j =>
    have pos:=mul_nonneg pd.le (sub_nonneg.mpr (b (F.cut x)))
    by_cases mx:W.Mod (f (F.cut x))
    · refine .inr ⟨(C38.pass hg).mpr (B35.seq ((C38.pass hg).mp (ok x j.1 j.2 mx))
        (B35.le (Scale.R.val_le.mpr pos))),C38.interval hg ml mr j⟩
    left
    by_contra! z
    apply mx
    have w:=Grow.mul nd (Grow.refl (c-f (F.cut x)))
    rw [one_mul] at w
    have y:W.Mod (c-f (F.cut x):G.R):=Grow.trans (((C38.changeG hg).mp w).mono_scale
      ((B35.twoMod W).max ((B35.selfMod g).mono high).abs))
      (D37.md (up x j.1 j.2) pos (z.le.trans (le_max_left ..)))
    simpa only [Scale.R.val_sub,sub_sub_cancel] using (m.mono high).sub y
  · exact .inl (by simp)
set_option synthInstance.maxSize 2048 in
lemma pass (hf:F.Fits g) (cost:g.Mod (F.lift f))
    {W} (high:g ≤ W) (etop:W ≤ G)
    (B:V.Sub → G.R)
    (bot:g.Tiny (B ⊥)) (top:g.Tiny (B ⊤))
    (up : ∀ u,W.Mod (max (B u) 0:G.R))
    (ok : ∀ x,W.Mod (f (F.cut x)) → AlmostLE (G.res g.v) (B (F.cut x)) 0)
    (L:Legal B:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    AlmostLE (G.res g.v) (F.lift B) 0:=by
  obtain ⟨r,p,m,w⟩ := hf.bound
  have ml:=m.neg
  have e:=neg_le_self p
  rw [Flag.Within.lift w e B (ml.mono h.le) (m.mono h.le)]
  have a:=h.pass_window w e ml m cost high etop (fun x => B (F.cut x))
    (fun _ _ _ => up _) (fun _ _ _ => ok _)
    (legal_fun fun _ _ u=>L.map (F.legal.map u))
  have t:=((top.mul_mod (B35.resMod h.le ml)).sub (bot.mul_mod (B35.resMod h.le m)))
  apply (C38.pass h.le).mpr
  exact B35.combine ((C38.pass h.le).mp a) (B35.bound (a:=_) (b:=0) t (sub_zero _).le)
    (by simp only [Scale.R.val_add,Scale.R.val_sub,Scale.R.val_mul];apply le_of_eq;ring)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
lemma pass_buffer (hf:F.Fits g) (cost:g.Mod (F.lift f)) (md:g.Mod V.dim)
    {W k s} (high:g ≤ W) (wk:W ≤ k) (gap:k < s) (sg:s ≤ G)
    (B:V.Sub → G.R)
    (bot:g.Tiny (B ⊥)) (top:g.Tiny (B ⊤))
    (up : ∀ u,W.Mod (max (B u) 0:G.R))
    (ok : ∀ x,W.Mod (f (F.cut x)) →
      (∀ u:HX.Hom V V,s.Tiny (F.leak u F) →
        k.Tiny ((u.image (F.cut x)).leak (F.cut x))) →
      AlmostLE (G.res g.v) (B (F.cut x)) 0)
    (L:Legal B:=by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    AlmostLE (G.res g.v) (F.lift B) 0:=by
  have wg:=wk.trans (gap.le.trans sg)
  obtain ⟨r,p,m,box⟩ := hf.bound
  have ml:=m.neg
  have hg:=h.le
  have l:=ml.mono hg
  have t:=m.mono hg
  have e:=neg_le_self p
  rw [Flag.Within.lift box e B l t]
  let w:=G.res s.v
  let d:=(s.v⁻¹)^2
  have pd:0 ≤ d:=sq_nonneg _
  have ks:=gap.le.trans sg
  have large:Much g.v 1 s.v:=fun v=>gap.not_ge (Scale.le_def.mpr (Scale.Mod.mono v (high.trans wk)))
  have inv:=B35.bigInv large
  have gd:G.Mod d:=(inv.mod.mono hg).pow 2
  have ds:¬s.Tiny (G.res d).val:=by
    intro q
    have a:s.Tiny d:=by simpa only [sub_add_cancel] using
      (Scale.Tiny.mono (Scale.res_approx gd) sg).add q
    have j:=a.mul_mod ((B35.selfMod s).pow 2)
    rw [show d*s.v^2=1 by unfold d;rw [←mul_pow,inv_mul_cancel₀ large.nonzero,one_pow]] at j
    exact j (Grow.refl 1)
  have pp:0<G.res d:=lt_of_le_of_ne (B35.nonneg gd pd)
    (fun y=>ds (by rw [←y,Scale.R.val_zero];exact s.tiny_zero))
  have sm:=(B35.selfMod s).mono sg
  have wp:0≤w:=B35.nonneg sm (zero_le_two.trans s.two_le)
  have ww:¬k.Mod w.val:=fun a=>gap.not_ge (Scale.le_def.mpr
    (B35.approx (Scale.Tiny.mono (Scale.res_approx sm) ks) a))
  have tw:g.Tiny (w*G.res d:G.R):=by
    unfold w
    rw [←Scale.res_mul sm gd,show s.v*d=s.v⁻¹ by
      unfold d;rw [sq,←mul_assoc,mul_inv_cancel₀ large.nonzero,one_mul]]
    simpa only [sub_sub_cancel] using inv.sub (Scale.Tiny.mono (Scale.res_approx (inv.mod.mono hg)) hg)
  let need:=lineInt (-r) r (fun x => B (F.cut x)) l t
  suffices AlmostLE (G.res g.v) need (w*G.res d*V.dim) by
    unfold need at this
    have j:=(top.mul_mod (B35.resMod hg ml)).sub (bot.mul_mod (B35.resMod hg m))
    have q:=j.add (tw.mul_mod md)
    apply (C38.pass hg).mpr
    exact B35.combine ((C38.pass hg).mp this) (B35.bound (a:=_) (b:=0) q (sub_zero _).le)
      (by simp only [Scale.R.val_zero,Scale.R.val_mul,Scale.R.val_add,Scale.R.val_sub];apply le_of_eq;ring)
  have a:Legal (fun x=>B (F.cut x)):=legal_fun fun _ _ u=>L.map (F.legal.map u)
  have v:Legal (F.bulge d):=((Flag.legal_bulge.app (legal_all V)).app (legal_all F)).app (legal_all d)
  have j:Legal (fun x=>B (F.cut x)-w*F.bulge d x):=legal_fun fun _ _ u=>
    (Scale.legal_sub.map (a.map u)).app ((Scale.legal_mul.map (legal_all w).plot).app (v.map u))
  let bad:=lineInt (-r) r (fun x => B (F.cut x) - w * F.bulge d x) l t
  have b:AlmostLE (G.res g.v) bad 0:=by
    refine h.pass_window box e ml m cost high wg _ ?_ ?_ j
    · intro x _ _
      exact D37.md (up (F.cut x)) (le_max_right ..)
        (max_le_max (sub_le_self _ (mul_nonneg wp (F.bulge_nonneg pd x))) le_rfl)
    intro x lo hi afford
    by_cases tiny:k.Tiny (F.bulge d x)
    · have stable:=ok x afford (by
        intro u leak
        have tiny' : k.Tiny (F.leak u F / G.res d:G.R):=by
          rw [Scale.R.val_div,div_eq_mul_inv]
          exact (leak.mul_mod (Scale.mod_inv_of_nontiny ds)).mono gap.le
        have mx:G.Mod x:=t.entry24 (abs_le.mpr ⟨lo.le,hi⟩)
        have h:=F.cut_leak_bulge u F pd x gd mx
        rw [←le_div_iff₀' pp] at h
        apply D37.td (y:=F.leak u F/G.res d+F.bulge d x) _
          (Sub.leak_nonneg (u.image (F.cut x)) (F.cut x)) (sub_le_iff_le_add.mp h)
        rw [Scale.R.val_add]
        exact tiny'.add tiny)
      exact (C38.pass hg).mpr (B35.seq (B35.le (Scale.R.val_le.mpr
        (sub_le_self _ (mul_nonneg wp (F.bulge_nonneg pd x))))) ((C38.pass hg).mp stable))
    apply (C38.pass hg).mpr
    apply B35.le
    apply Scale.R.val_le.mpr
    apply sub_nonpos.mpr
    apply le_of_not_ge
    intro y
    have q:=D37.md ((up (F.cut x)).mono wk) (mul_nonneg wp (F.bulge_nonneg pd x))
      (y.trans (le_max_left ..))
    have c:=q.mul (Scale.mod_inv_of_nontiny tiny)
    have nz:(F.bulge d x).val≠0:=fun e=>tiny (e.symm ▸ k.tiny_zero)
    rw [Scale.R.val_mul,mul_assoc,mul_inv_cancel₀ nz,mul_one] at c
    exact ww c
  have pay:need ≤ bad + w * G.res d * V.dim:=by
    have eq:G.res d * V.dim = (F.shift d gd).tr - F.tr:=by
      rw [Flag.tr_shift]; ring
    rw [mul_assoc,eq]
    unfold need bad
    rw [lineInt_layer _ _ _ _ _ a,lineInt_layer _ _ _ _ _ j,Flag.tr_layer,Flag.tr_layer,
      ←Piece.integral_sub,←Piece.integral_smul,←Piece.integral_add]
    apply Piece.integral_le
    intro x
    simp only [Piece.window_val,Piece.add_val,Piece.smul_val,Piece.sub_val,Flag.density_val]
    rw [Flag.cut_shift]
    have nn:=F.bulge_nonneg pd x
    unfold Flag.bulge at nn ⊢
    split
    · linarith
    · linarith [mul_nonneg wp nn]
  apply (C38.pass hg).mpr
  exact B35.move ((C38.pass hg).mp b)
    (by simpa only [Scale.R.val_zero,sub_zero,sub_le_iff_le_add,←Scale.R.val_add] using Scale.R.val_le.mpr pay)
end Ceiling
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.XTR.Stage.Tactic
-- Proof automation only. See the separate dependency ledger.
-- OAI.NumberTheory.RankCircuits.WFlags.Ceiling
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
namespace Square.Curve.Bundle
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {κH:HX.Sig G} {H:HX G κH} {t:Roof G} {W:Curve C H t}
  {X:C.Obj} {X' : HPrime → H.Obj} (a:W.Bundle X X')
set_option synthInstance.maxSize 2048 in
lemma ceiling_of_bound [C.Compact] (hg:g ≤ G)
    (v:g.Mod a.vol) {b:(fixed ℝ)} (m:g.Mod b)
    (h : ∀ U,AlmostLE g.v (a.d U).val b) :
    Ceiling g (fun U => a.d U) where
  le:=hg
  legal_f:=a.ld38 _
  top:=v
  bot:=by rw [a.d_bot,Scale.R.val_zero];exact g.mod_zero
  roof:=by
    refine ⟨G.res b+1,(B35.resMod hg m).add g.mod_one,fun U=>?_⟩
    have v:=B35.seq (h U) (B35.left hg (Scale.res_approx (m.mono hg)))
    have d:=Growth.Much.abs_lt v
    rw [abs_one] at d
    apply Scale.R.val_le.mp
    rw [Scale.R.val_add,Scale.R.val_one]
    linarith only [(abs_lt.mp d).2,le_max_left ((a.d U).val-(G.res b).val) 0]
end Square.Curve.Bundle
namespace SQ
open Square
variable {z:Station} {g:Scale} {s:Slot} {x:(fixed ℝ)}
set_option synthInstance.maxSize 2048 in
lemma Fixture.ceiling_base (a:Fixture z)
    (hg:g ≤ z.u) (hs:s.Mod g) (hx:g.Mod x) :
    Ceiling g (fun U => (z.slot s x a.base).d U):=by
  have s':=Slot.later35 hs hg
  have m:=(B35.unif a.K_bounds.2 g).mul (Slot.self35 hs)
  have n:=Slot.nu35 hs
  have x':=hx.mono hg
  refine Curve.Bundle.ceiling_of_bound _ (hg.trans z.ug35) ?_ (b:=a.tax s+max x 0*s.nu)
    (m.add ((hx.max g.mod_zero).mul n)) (fun U=>B35.weaken hg (a.base_upper s' x' U))
  exact B35.bounded (((Slot.mu35 hs).mul n).neg.add (hx.mul n)) (m.add (hx.mul n))
    (B35.weaken hg (a.base_vol_lower (z.live s') x')) (B35.weaken hg (a.base_vol_upper s' x'))
set_option synthInstance.maxSize 2048 in
lemma Setup.ceiling_body [Passage] (k:Setup z)
    (hg:g ≤ k.f) (hs:s.Good g) (hx:g.Mod x) :
    Ceiling g (fun U => (k.body s x).d U):=by
  have s':=Slot.good37 hs hg
  have x':=hx.mono hg
  have n:=Slot.nu35 hs.1
  refine Curve.Bundle.ceiling_of_bound _ (hg.trans (k.fu37.trans z.ug35)) ?_ (b:=k.tax s+max x 0*s.nu)
    ((k.modTax35 hs.1).add ((hx.max g.mod_zero).mul n)) (fun U=>B35.weaken hg (k.body_upper s' x' U))
  exact B35.bounded (((Slot.mu35 hs.1).mul n).neg.add (hx.mul n)) ((k.modTax35 hs.1).add (hx.mul n))
    (B35.weaken hg (k.body_vol_lower s' x')) (B35.weaken hg (k.body_vol_upper s' x'))
end SQ
end OAI.NumberTheory.RankCircuits
end
end
