import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D051
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
namespace B74
section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j:Stage} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y:∀ i,A (s i)} {x:I} {f:∀ t,A t}
private abbrev zm:=@models_empty j
private abbrev zp:=@models_push j G A I e x s y
private abbrev zr {h:Fits G A f e I}:=@rep_read j G A f e I h s
end
end B74
open B74
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Scope
open NSA Growth HX HX.Obj Params
open scoped Classical
variable {z:Station} (p:z.Scope)
open HFinset
variable {p} {s:IPred z.coords}
theorem solid_of_share {s:HFinset z.coords} (h:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.v) (share s) (1))) :
  p.Solid (onSet s):=by
 let e:=p.shade (onSet s)
 have h1:z.G.res (share s)=1:=Scale.res_eq h
 have hr:e.range = ⊤ :=Sub.eq_of_le_of_dim_ge le_top (by
  change _≤(p.shade _).rank
  rw[Sub.dim_top,p.shade_rank,h1,one_mul])
 change e=1
 apply Hom.ext
 intro x
 rw[Hom.one_apply]
 apply (p.shade_proj _).mem_range.mp
 change ((e.range).contains (x))
 rw[hr]
 simp
theorem Solid.inter (g:p.Solid s) {t} (h:p.Solid t) {u}
  (e: ∀ i,i∈u↔i∈s∧i∈t):p.Solid u:=by
 unfold Solid at *
 rw[← p.shade_mul _ _ _ e,g,h,one_mul]
theorem Solid.pull (g:p.Solid s) (σ:HPerm z.coords) {t}
  (e: ∀ i,i∈t↔σ i∈s):p.Solid t:=by
 have v:=congrArg ((p.tint σ⁻¹).hom * ·) (p.slide _ _ _ e)
 unfold Solid at *
 rwa [g,one_mul,← mul_assoc,← Iso.hom_mul,← tint_mul,inv_mul_cancel,tint_one,
  Iso.hom_one,one_mul] at v
variable {A B D:NSA.Obj.{0}}
open NSA.Transfer NSA.ShelfModel Filter
private theorem preChunk {I A B D:NSA.Obj.{0}} [a:HFinite A] [b:HFinite B] [d:HFinite D]
 (e:HEquiv I (ProdObj A B)) (u:Arr D A) (inj:Function.Injective u) (ne:Nonempty I):
 ∃ t:HFinset I,(∀ i,i∈t→∃ x,u x=ifst (e i)) ∧
 (card t:Hy ℝ)/hcard I=(hcard D:Hy ℝ)/hcard A:=by
 obtain ⟨j,C,Y,v,w⟩:=pair_rep_hy I A
 obtain ⟨r,L,l⟩:=(rep_std j Type).exists_rep B
 obtain ⟨s,D',f⟩:=(rep_std r.stage Type).exists_rep D
 obtain ⟨t,F,h⟩:=(rep_arr f ((w.reidx r).reidx s)).exists_rep u
 obtain ⟨k,E,q⟩:=(rep_equiv (((v.reidx r).reidx s).reidx t)
  (rep_prod (((w.reidx r).reidx s).reidx t) ((l.reidx s).reidx t))).exists_rep e
 have c:=(((v.reidx r).reidx s).reidx t).reidx k
 have y:=(((w.reidx r).reidx s).reidx t).reidx k
 have p:=((l.reidx s).reidx t).reidx k
 have m:=(f.reidx t).reidx k
 have z:=h.reidx k
 have g:Tr k.stage (∀ x y,u x=u y→x=y) (fun i=>∀ x y,F (k i) x=F (k i) y→x=y):=by
  refine tr_all _ _ _ _ m fun x b _ hx=>tr_all _ _ _ _ (m.reidx b) fun y' d _ hy=>?_
  exact tr_arrow _ _ _ _ (((rep_ieval (m.reidx b) (y.reidx b) (z.reidx b) hx).reidx d).eq_iff
    (rep_ieval ((m.reidx b).reidx d) ((y.reidx b).reidx d) ((z.reidx b).reidx d) hy)) ((hx.reidx d).eq_iff hy)
 have n:Tr k.stage (∃ _x:I,True) (fun i=>∃ _x:C (r (s (t (k i)))),True):=
  tr_ex _ _ _ _ c fun _ _ _ _=>iff_of_true trivial (Eventually.of_forall fun _=>trivial)
 refine (tr_ex _ _ _ (fun i T=>(∀ x,x∈T→∃ d,F (k i) d=(E i x).1) ∧
  (T.card:ℝ)/Nat.card (C (r (s (t (k i)))))=(Nat.card (D' (t (k i))):ℝ)/Nat.card (Y (r (s (t (k i))))))
  (rep_hFinset c) ?_).mpr ?_
 · intro T j _ hT
   have N:=c.reidx j
   have M:=m.reidx j
   have A:=y.reidx j
   refine tr_and _ _ _ _ (tr_all _ _ _ _ N ?_) ((pd (phnat (rep_card N hT)) (phnat (rep_hcard N))).eq_iff
    (pd (phnat (rep_hcard M)) (phnat (rep_hcard A))))
   intro x i _ hx
   have a:=A.reidx i
   have b:=(p.reidx j).reidx i
   have u:=rep_ifst a b (rep_hevalEq (N.reidx i) (rep_prod a b) ((q.reidx j).reidx i) hx)
   refine tr_arrow _ _ _ _ (rep_mem (N.reidx i) (hT.reidx i) hx) (tr_ex _ _ _ _ (M.reidx i) ?_)
   exact fun _ r _ hr=>(rep_ieval ((M.reidx i).reidx r) (a.reidx r) (((z.reidx j).reidx i).reidx r) hr).eq_iff (u.reidx r)
 · filter_upwards [g.mp (fun _ _=>@inj _ _),n.mp ⟨ne.some,trivial⟩,(rep_finite y).mp a.out,
     (rep_finite p).mp b.out,(rep_finite m).mp d.out] with i hg hn ha hb hd
   let A:=Y (r (s (t (k i))))
   let B:=L (s (t (k i)))
   let D:=D' (t (k i))
   let e:=E i
   let u:=F (k i)
   have inj:Function.Injective u:=fun {_ _}=>hg _ _
   have ne:Nonempty (C (r (s (t (k i))))) :=⟨hn.choose⟩
   let:=Fintype.ofFinite A
   let:=Fintype.ofFinite B
   let:=Fintype.ofFinite D
   have:Nonempty B:=⟨(e (Classical.choice ne)).2⟩
   let emb:=(Function.Embedding.prodMap (⟨u,inj⟩:D ↪ A)
      (Function.Embedding.refl B)).trans e.symm.toEmbedding
   refine ⟨Finset.univ.map emb,?_,?_⟩
   · intro i hi
     obtain ⟨⟨x,y⟩,_,rfl⟩:=Finset.mem_map.mp hi
     exact ⟨x,by change u x=(e (e.symm _)).1; simp⟩
   · rw[Nat.card_congr e]
     simp [Nat.card_eq_fintype_card]
     exact mul_div_mul_right _ _ (by positivity:((Fintype.card B:ℕ):ℝ)≠0)
theorem solid_chunk [a:HFinite A] [b:HFinite B] [d:HFinite D]
  (e:HEquiv z.coords ((NSA.ProdObj (A) (B)))) (u:(NSA.Arr (D) (A)))
  (inj:Function.Injective u)
  (dense:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.v) ((hcard D:(NSA.fixed ℝ))/(hcard A:(NSA.fixed ℝ))) (1)))
  (hits: ∀ i,(∃ x,u x=ifst (e i))→i∈s) :
  p.Solid s:=by
 obtain ⟨t,g,h⟩: ∃ t:HFinset z.coords,(∀ i,i∈onSet t→i∈s) ∧
   share t=(hcard D:(NSA.fixed ℝ))/(hcard A:(NSA.fixed ℝ)):=by
  obtain ⟨t,r,h⟩:=preChunk e u inj z.coords_nonempty
  exact ⟨t,fun i v=>hits i (r i (mem_pred.mp v)),h⟩
 have v:p.Solid (onSet t):=solid_of_share (by rwa [h])
 exact (v.shade_eq (u:=s) (v:=onSet t) (fun i r=>by simp only [r,g i r])).trans v
end OAI.NumberTheory.RankCircuits.Square.Station.Scope
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
open scoped Classical
variable {z:Station} {p:z.Scope} {n:(NSA.fixed ℕ)}
structure Wing (p:z.Scope) (n:(NSA.fixed ℕ)) where
 short:z.G.Mod n
 key:(NSA.Arr (z.coords) (Dice n))
 core:IPred z.coords
 solid:p.Solid core
 hoist:(NSA.Arr (HPerm (Dice n)) (HPerm z.coords))
 hoist_mul β γ:hoist (β*γ)=hoist β*hoist γ
 core_eq β i:hoist β i∈core↔i∈core
 key_eq β i:i∈core→key (hoist β i)=β (key i)
 key_local β γ i:i∈core→β (key i)=γ (key i)→hoist β i=hoist γ i
namespace Dice
def tumblerBits {n} (x:Fin n→Bool):Equiv.Perm (Fin n→Bool) where
 toFun y i:=x i ^^ y i
 invFun y i:=x i ^^ y i
 left_inv y:=funext fun _=>by simp
 right_inv y:=funext fun _=>by simp
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
private theorem die {j:Stage} {N:Sample→ℕ} (a:Rep j n N):
 Rep j (Dice n) (fun i=>Fin (N i)→Bool):=
 rep_readType _ _ _ _ (zp zm a)
section
variable {j:Stage} {N:Sample→ℕ} {x y:Dice n} {k:fixed ℕ}
 {X Y:∀ i,Fin (N i)→Bool} {K:Sample→ℕ}
private theorem rTurn (a:Rep j n N) (h:Rep j x X) (t:Rep j y Y):
 Rep j (turn x y) (fun i l=>X i l ^^ Y i l):=by
 have b:Rep j (turn x) (fun i (w:Fin (N i)→Bool) l=>X i l ^^ w l):=
  zr (zp
  (zp zm a) h)
 exact rep_ieval (die a) (die a) b t
private theorem rPlain (a:Rep j n N) (h:Rep j x X) (t:Rep j k K):
 Tr j (plain x k) (fun i=>∀ b:Fin (N i),b.val=K i→X i b=false):=
 tr_readProp _ _ _ _ (zp (zp
  (zp zm a) h) t)
private theorem rFore (a:Rep j n N) (h:Rep j x X) (t:Rep j k K):
 Rep j (fore x k) (fun i b=>if b.val<K i then X i b else false):=
 zr (zp (zp
  (zp zm a) h) t)
end
private theorem turns (n:fixed ℕ):∃ b:Arr (Dice n) (HPerm (Dice n)),∀ x y,b x y=turn x y:=by
 obtain ⟨j,N,a⟩:=exists_rep_hy n
 have d:=die a
 obtain ⟨b,h⟩:=(rep_arr d (rep_equiv d d)).exists_represented (fun _=>tumblerBits)
 refine ⟨b,fun x y=>?_⟩
 obtain ⟨r,X,g⟩:=d.exists_rep x
 obtain ⟨w,Y,t⟩:=(d.reidx r).exists_rep y
 have c:=(d.reidx r).reidx w
 have q:=rep_ieval c (rep_equiv c c) ((h.reidx r).reidx w) (g.reidx w)
 exact ((rep_hevalEq c c q t).eq_iff (rTurn ((a.reidx r).reidx w) (g.reidx w) t)).mpr
  (Eventually.of_forall fun _=>rfl)
def tumbler (x:Dice n):HPerm (Dice n):=(turns n).choose x
@[simp] theorem tumbler_apply (x y:Dice n):tumbler x y=turn x y:=(turns n).choose_spec x y
private theorem tumbles:Legal (@tumbler n):=legal_ieval_const (turns n).choose
theorem tumbler_mul (x y:Dice n):tumbler (turn x y)=tumbler x*tumbler y:=
 HEquiv.ext (fun _=>by simp [turn_assoc])
theorem plain_turn (x y:Dice n) (k:fixed ℕ):
 plain (turn x y) k ↔(plain x k↔plain y k):=by
 obtain ⟨j,N,a⟩:=exists_rep_hy n
 obtain ⟨r,X,h⟩:=(die a).exists_rep x
 obtain ⟨s,Y,t⟩:=((die a).reidx r).exists_rep y
 obtain ⟨u,K,v⟩:=(rep_std s.stage ℕ).exists_rep k
 have d:=((a.reidx r).reidx s).reidx u
 have g:=(h.reidx s).reidx u
 have f:=t.reidx u
 refine finish _ _ (tr_iff _ _ _ _ (rPlain d (rTurn d g f) v)
  (tr_iff _ _ _ _ (rPlain d g v) (rPlain d f v))) ?_
 intro i
 by_cases q:K i<N (r (s (u i)))
 · let b:Fin (N (r (s (u i)))):=⟨K i,q⟩
   have e (l:Fin (N (r (s (u i))))):l.val=K i↔l=b:=⟨fun h=>Fin.ext h,fun h=>(congrArg Fin.val h)⟩
   simp only [e,forall_eq]
   cases X (s (u i)) b<;>cases Y (u i) b<;>decide
 · simp [show ∀ l:Fin (N (r (s (u i)))),l.val≠K i from fun _=>by omega]
private theorem tags (n:fixed ℕ):∃ b:Arr (fixed ℕ) (IPred (Dice n)),∀ k x,x∈b k↔plain x k:=by
 obtain ⟨j,N,a⟩:=exists_rep_hy n
 have d:=die a
 obtain ⟨b,h⟩:=(rep_arr (rep_std j ℕ) (rep_arr d (rep_std j Prop))).exists_represented
  (fun i k x=>∀ l:Fin (N i),l.val=k→x l=false)
 refine ⟨b,fun k x=>?_⟩
 obtain ⟨r,K,g⟩:=(rep_std j ℕ).exists_rep k
 obtain ⟨s,X,t⟩:=(d.reidx r).exists_rep x
 have c:=(d.reidx r).reidx s
 have p:=rep_std s.stage Prop
 have q:=rep_ieval (rep_std s.stage ℕ) (rep_arr c p) ((h.reidx r).reidx s) (g.reidx s)
 exact (rep_truth (rep_ieval c p q t)).trans (rPlain ((a.reidx r).reidx s) t (g.reidx s)).symm
private theorem tagPlot {I:NSA.Obj} (f:Arr I (Dice n)):
 Legal (fun k:fixed ℕ=>icomp ((tags n).choose k) f):=by
 refine legal_fun fun _ _ h=>?_
 have u:=(legal_ieval_const (tags n).choose).map h
 refine plot_read _ _ _ ?_
 repeat' first | assumption | exact (legal_auto _).plot | refine plot_push _ _ ?_ ?_
private theorem dstT (n:fixed ℕ):
 ∃ D:Arr (fixed ℕ) (Arr (Dice n) (Arr (Dice n) (Dice n))),∀ k x y,D k x y=turn (turn x y) (fore y k):=by
 obtain ⟨j,N,a⟩:=exists_rep_hy n
 have d:=die a
 obtain ⟨D,b⟩:=(rep_arr (rep_std j ℕ) (rep_arr d (rep_arr d d))).exists_represented
  (fun _ k x y l=>(x l ^^ y l) ^^ (if l.val<k then y l else false))
 refine ⟨D,fun k x y=>?_⟩
 obtain ⟨r,K,g⟩:=(rep_std j ℕ).exists_rep k
 have i:=d.reidx r
 have v:=rep_ieval (rep_std r.stage ℕ) (rep_arr i (rep_arr i i)) (b.reidx r) g
 obtain ⟨s,X,h⟩:=i.exists_rep x
 have p:=i.reidx s
 have w:=rep_ieval p (rep_arr p p) (v.reidx s) h
 obtain ⟨u,Y,e⟩:=p.exists_rep y
 have c:=((a.reidx r).reidx s).reidx u
 have t:=rTurn c (h.reidx u) e
 exact ((rep_ieval (p.reidx u) (p.reidx u) (w.reidx u) e).eq_iff
  (rTurn c t (rFore c e ((g.reidx s).reidx u)))).mpr (Eventually.of_forall fun _=>rfl)
private theorem destFn (x:Dice n) (k:fixed ℕ):
 ∃ f:Arr (Dice n) (Dice n),∀ y,f y=turn (turn x y) (fore y k):=
 ⟨(dstT n).choose k x,(dstT n).choose_spec k x⟩
end Dice
namespace Wing
variable (w:Wing p n)
def tag (k:(NSA.fixed ℕ)):IPred z.coords:=
 icomp ((Dice.tags n).choose k) w.key
theorem mem_tag (k i):i∈w.tag k↔plain (w.key i) k:=by
 change Truth (ieval (icomp ((Dice.tags n).choose k) w.key) i)↔_
 rw[icomp_apply]
 exact (Dice.tags n).choose_spec k (w.key i)
@[simp] theorem hoist_one:w.hoist 1=1:=by
 have e:=(w.hoist_mul 1 1).symm
 rw[one_mul] at e
 exact mul_left_cancel (e.trans (mul_one _).symm)
abbrev belt (β):=p.tint (w.hoist β)
theorem legal_belt:Legal w.belt:=legal_fun fun _ _ a=>p.legal_tint.map ((legal_ieval_const w.hoist).map a)
@[simp] theorem belt_one:w.belt 1=1:=by simp [belt]
theorem belt_mul (β γ):w.belt (β*γ)=w.belt β*w.belt γ:=by
 rw[belt,w.hoist_mul,tint_mul]
def rig:Rig n p.tape where
 short:=w.short
 mask k:=p.shade (w.tag k)
 xorLane x:=w.belt (tumbler x)
 legal_mask:=legal_fun fun _ _ a=>p.legal_shade.map ((Dice.tagPlot w.key).map a)
 legal_lane:=legal_fun fun _ _ a=>w.legal_belt.map (Dice.tumbles.map a)
 proj _:=p.shade_proj _
 comm _ _:=p.shade_comm _ _
 xor_mul x y:=by rw[tumbler_mul,belt_mul]
 bright x k e:=w.solid.slide (w.hoist (tumbler x)) (w.tag k) (w.tag k) fun i hi=>by
  rw[mem_tag,mem_tag,w.key_eq _ i hi,tumbler_apply,plain_turn]
  simp [e]
 dark x k e:=by
  have h:=w.solid.slide (w.hoist (tumbler x)) (w.tag k) (otherSide (w.tag k)) fun i hi=>by
   rw[other_mem,mem_tag,mem_tag,w.key_eq _ i hi,tumbler_apply,plain_turn]
   simp [e]
  rw[shade_other] at h
  exact h
abbrev Seed (p:z.Scope) (n:(NSA.fixed ℕ)):=
 {A:Swatch (Dice n) p.tape // ∀ x,p.Tight (A.val x)}
theorem ink [Testable (Dice n)] (A:Seed p n):w.rig.Ink A.val where
 shade _:=soft_of_all (fun x=>(A.property x).shade_le _)
 lit _:=soft_of_all (fun y=>((A.property y).tint_fix _ (fun _=>rfl)).le)
end Wing
end OAI.NumberTheory.RankCircuits.Butterfly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Real Set Filter
variable {K:Type*} [Field K] [NumberField K]
variable (w:Spectrum K)
namespace Spectrum
def h:=1 + ‖w.z‖
def mass:=1/(‖w.z‖ * ‖1-w.z‖)
lemma h_one:1≤w.h:=by unfold h; simp
lemma h_pos:0<w.h:=lt_of_lt_of_le zero_lt_one w.h_one
variable [IsGalois ℚ K]
lemma one_sub_ne:1-w.z≠0:=
 sub_ne_zero.mpr (fun e ↦ (by simpa [← e] using w.strip.2))
lemma mass_pos:0<w.mass:=
 one_div_pos.mpr (mul_pos (norm_pos_iff.mpr w.ne) (norm_pos_iff.mpr w.one_sub_ne))
end Spectrum
variable (K) [IsGalois ℚ K]
lemma mass_bound: ∃ B:ℝ,0<B ∧ ∀ w:Spectrum K,w.mass*w.h^2≤B:=by
 obtain ⟨B,hB⟩:=((spectrum_finite K 1).image (fun w ↦ w.mass*w.h^2)).bddAbove
 refine ⟨max B 8,lt_of_lt_of_le (by norm_num:(0:ℝ)<8) (le_max_right ..),fun w ↦ ?_⟩
 by_cases hw: ‖w.z‖ ≤ 2^1
 · exact (hB ⟨w,hw,rfl⟩).trans (le_max_left ..)
 apply le_sup_of_le_right
 rw[Spectrum.mass,one_div,inv_mul_le_iff₀ (by have:=w.ne; have:=w.one_sub_ne; positivity)]
 have ht:=norm_sub_norm_le w.z 1
 rw[norm_sub_rev,norm_one] at ht
 unfold Spectrum.h
 have g:2 < ‖w.z‖ :=by simpa using not_le.mp hw
 nlinarith only [g,sq_nonneg (‖w.z‖ - 2),
   mul_le_mul_of_nonneg_left ht (norm_nonneg w.z)]
private lemma gap {a:ℝ} (ha:0<a) (ha':a≤1) :
  a≤4*(1-(2:ℝ)^(-a)):=by
 rw[rpow_neg (by norm_num)]
 have h₁:(2:ℝ)^a≤2:=(rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2) ha').trans
  (rpow_one _).le
 have h₂:log 2*a+1≤(2:ℝ)^a:=by
  rw[rpow_def_of_pos (by norm_num)]
  exact add_one_le_exp _
 have h₃:a*2^a≤4*(2^a-1):=by
  have z:1/2≤log 2:=by linarith only [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_right z ha.le,h₂,mul_le_mul_of_nonneg_left h₁ ha.le]
 apply le_of_mul_le_mul_right _ (by positivity:(0:ℝ)<2^a)
 rwa [mul_assoc,sub_mul,one_mul,inv_mul_cancel₀ (by positivity)]
lemma weighted_mass :
  ∃ D:ℝ,0<D ∧ ∀ a:ℝ,0<a→a≤1 →
   ∀ S:Finset (Spectrum K),∑ w∈S,w.mass*w.h^(1-a)≤D/a^2:=by
 obtain ⟨B,hB,hb⟩:=mass_bound K
 obtain ⟨C,hC,hc⟩:=packet_card K
 let F:=4*C*B
 have hF:0<F:=by unfold F; positivity
 refine ⟨F*16,by positivity,fun a ha ha' S ↦ ?_⟩
 let r:=(2:ℝ)^(-a)
 have hr:0<r:=by unfold r; positivity
 have hg:a≤4*(1-r):=gap ha ha'
 have block (n:ℕ) (T:Finset (Spectrum K)) (lo: ∀ w∈T,2^n≤w.h)
   (hi: ∀ w∈T,w.h<2^(n+1)) :
   ∑ w∈T,w.mass*w.h^(1-a)≤F*((n+1:ℝ)*r^n):=by
  have hT:T⊆packet K (n+1):=
   fun w hw ↦ mem_packet.mpr (by have a:=hi w hw; unfold Spectrum.h at a; linarith only [a])
  have hcard:=(Nat.cast_le.mpr (Finset.card_le_card hT)).trans (hc (n+1))
  apply le_of_mul_le_mul_right _ (by positivity:(0:ℝ)<2^n)
  rw[Finset.sum_mul]
  calc
   _ ≤ ∑ _w∈T,B*r^n:=by
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hrw:w.h^(-a)≤r^n:=by
     rw[show r^n=((2:ℝ)^n)^(-a) by
      rw[← rpow_natCast_mul (by norm_num),mul_comm,rpow_mul_natCast (by norm_num)]]
     exact rpow_le_rpow_of_nonpos (by positivity) (lo w hw) (neg_nonpos.mpr ha.le)
    rw[sub_eq_add_neg,rpow_add w.h_pos,rpow_one]
    have p:=w.h_pos
    have m:=w.mass_pos
    calc
     _≤w.mass*(w.h*w.h^(-a))*w.h:=
      mul_le_mul_of_nonneg_left (lo w hw) (by positivity)
     _=w.mass*w.h^2*w.h^(-a):=by ring
     _≤_:=mul_le_mul (hb w) hrw (rpow_pos_of_pos p _).le hB.le
   _=(T.card:ℝ)*(B*r^n):=by simp
   _≤_:=by
    have hh:(T.card:ℝ)≤4*C*(n+1)*2^n:=by
     unfold bill at hcard
     rw[pow_succ] at hcard
     push_cast at hcard
     linarith only [hcard,show 0≤C*(n:ℝ)*2^n by positivity]
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (le_of_eq (by unfold F; ring))
 have blocks (n:ℕ) (T:Finset (Spectrum K)) (hi: ∀ w∈T,w.h<2^n) :
   ∑ w∈T,w.mass*w.h^(1-a)≤F * ∑ j∈Finset.range n,(j+1:ℝ)*r^j:=by
  induction n generalizing T with
  | zero =>
   have:T = ∅ :=Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
    (hi w hw).not_ge (by simpa using w.h_one)
   simp [this]
  | succ n ih =>
   rw[Finset.sum_range_succ,mul_add,
    ← Finset.sum_filter_add_sum_filter_not T (fun w ↦ w.h<2^n)]
   exact add_le_add (ih _ fun _ hw ↦ (Finset.mem_filter.mp hw).2)
    (block _ _ (fun _ hw ↦ not_lt.mp (Finset.mem_filter.mp hw).2)
     (fun w hw ↦ hi w (Finset.mem_filter.mp hw).1))
 obtain ⟨n,hn⟩: ∃ n:ℕ,∀ w∈S,w.h<2^n:=
  (S.eventually_all.mpr fun w _ ↦
   (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_gt_atTop w.h)).exists
 have hs:HasSum (fun j:ℕ ↦ (j+1:ℝ)*r^j) (1/(1-r)^2):=by
  simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 (by rw[Real.norm_of_nonneg hr.le]; linarith only [ha,hg]: ‖r‖ < 1)
 refine (blocks n S hn).trans ?_
 rw[mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ hF.le
 refine (hs.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans ?_
 have g:0<1-r:=by linarith only [ha,hg]
 rw[hs.tsum_eq,div_le_div_iff₀ (by positivity) (by positivity)]
 linarith only [pow_le_pow_left₀ ha.le hg 2]
lemma summable_weighted_mass {a:ℝ} (ha:0<a) (ha':a≤1) :
  Summable (fun w:Spectrum K ↦ w.mass*w.h^(1-a)):=
 let ⟨_,_,h⟩:=weighted_mass K
 summable_of_sum_le (fun w ↦ mul_nonneg w.mass_pos.le (rpow_nonneg w.h_pos.le _)) (h a ha ha')
lemma summable_mass:Summable (Spectrum.mass (K:=K)):=by
 simpa using summable_weighted_mass K zero_lt_one le_rfl
lemma summable_sqrt:Summable (fun w:Spectrum K ↦ w.mass * √w.h):=by
 simp only [Real.sqrt_eq_rpow]
 rw[show (1:ℝ)/2=1-1/2 from by norm_num]
 exact summable_weighted_mass K (by norm_num) (by norm_num)
end OAI.NumberTheory.RankCircuits.Zeta
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Complex Metric Filter Set
open scoped Topology
lemma anchored {U:Set ℂ} (ho:IsOpen U) (hp:IsPreconnected U)
  {L g:ℂ→ℂ} {b:ℂ} (hb:b∈U)
  (h0:exp (L b)=g b)
  (hl: ∀ z∈U,HasDerivAt L (logDeriv g z) z)
  (hg: ∀ z∈U,DifferentiableAt ℂ g z)
  (hn: ∀ z∈U,g z≠0) {z} (hz:z∈U):exp (L z)=g z:=by
 have hd (w) (hw:w∈U):HasDerivAt (fun w ↦ exp (L w)/g w) 0 w:=by
  refine ((hl w hw).cexp.div (hg w hw).hasDerivAt (hn w hw)).congr_deriv ?_
  rw[logDeriv_apply,mul_assoc,div_mul_cancel₀ _ (hn w hw),sub_self,zero_div]
 have h:=ho.is_const_of_deriv_eq_zero hp
  (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hd w hw).deriv)
  hz hb
 rw[h0,div_self (hn b hb)] at h
 exact (div_eq_one_iff_eq (hn z hz)).mp h
private lemma slope {R M:ℝ} (hr:0<R) (hm:0<M)
  {g:ℂ→ℂ} (h0:g 0=1) (hd:Differentiable ℂ g)
  (hn: ∀ z∈ball 0 R,g z≠0)
  (hb: ∀ z∈ball 0 R,‖g z‖ ≤ Real.exp M)
  {z:ℂ} (hz: ‖z‖ < R/4) :
  ‖logDeriv g z-logDeriv g 0‖ ≤
    (2*(4*M/(R/4)))/(R/4) * ‖z‖ :=by
 have hd':DifferentiableOn ℂ (logDeriv g) (ball 0 R):=
  hd.deriv.differentiableOn.div hd.differentiableOn hn
 obtain ⟨L,h0L,hl⟩:=hd'.isExactOn_ball.with_val_at 0 0
 have hdL:DifferentiableOn ℂ L (ball 0 R):=
  fun w hw ↦ (hl w hw).differentiableAt.differentiableWithinAt
 have hmL:MapsTo L (ball 0 R) {x | x.re≤M}:=by
  intro w hw
  have he:=anchored isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hr)
    (by simp [h0L,h0]) hl (fun w _ ↦ hd w) hn hw
  exact Real.exp_le_exp.mp (by rw[← norm_exp,he]; exact hb w hw)
 have hbL {w:ℂ} (hw: ‖w‖ < R/2): ‖L w‖ ≤ 2*M:=by
  refine (borelCaratheodory_zero hm hdL hmL hr
    (mem_ball_zero_iff.mpr (by linarith only [hw,hr])) h0L).trans ?_
  rw[div_le_iff₀ (by linarith only [hw,hr])]
  linarith only [mul_lt_mul_of_pos_left hw hm]
 have hb' {w:ℂ} (hw: ‖w‖ < R/4): ‖logDeriv g w‖ ≤ 4*M/(R/4):=by
  have hs {x} (hx:x∈ball w (R/4)): ‖x‖ < R/2:=by
    rw[mem_ball,dist_eq_norm] at hx
    linarith only [norm_sub_norm_le x w,hx,hw]
  rw[← (hl w (mem_ball_zero_iff.mpr (by linarith only [hw,hr]))).deriv]
  refine norm_deriv_le_div_of_mapsTo_ball (hdL.mono ?_) ?_ (by positivity)
  · exact fun x hx ↦ mem_ball_zero_iff.mpr (by linarith only [hs hx,hr])
  · intro x hx
    rw[mem_closedBall,dist_eq_norm]
    linarith only [norm_sub_le (L x) (L w),hbL (hs hx),hbL (w:=w) (by linarith only [hw,hr])]
 rw[← dist_eq_norm,← dist_zero_right z]
 refine dist_le_div_mul_dist_of_mapsTo_ball
  (hd'.mono (ball_subset_ball (by linarith only [hr]))) ?_ (mem_ball_zero_iff.mpr hz)
 intro w hw
 rw[mem_closedBall,dist_eq_norm,two_mul]
 exact (norm_sub_le ..).trans (add_le_add (hb' (mem_ball_zero_iff.mp hw)) (hb' (by rw[norm_zero]; positivity)))
variable {K:Type*} [Field K] [NumberField K] [IsGalois ℚ K]
lemma Residual.xi_pitch {S:Finset (Spectrum K)} {g:ℂ→ℂ} (h:Residual S g)
  {s:ℂ} (hz:xi K s≠0) :
  logDeriv (xi K) s=(∑ w∈S,1/(s-w.z))+logDeriv g s:=by
 have hx (t):xi K t=((∏ w∈S,w.sheet t)*g t)*pole K:=by
  rw[← h.factor,normxi,div_mul_cancel₀ _ (pole_ne K)]
 have hg:Jet g (logDeriv g s) s:=by
  rw[logDeriv_apply]
  refine Jet.of_deriv (h.hd s).hasDerivAt (fun e ↦ hz ?_)
  rw[hx,e,mul_zero,zero_mul]
 have hs (w:Spectrum K):Jet w.sheet (1/(s-w.z)) s:=by
  have hn:s≠w.z:=fun e ↦ hz (e ▸ w.root)
  have he:1/(s-w.z)=(1 / -w.z)/w.sheet s:=by
    rw[Spectrum.sheet,div_div_div_cancel_right₀ (neg_ne_zero.mpr w.ne)]
  rw[he]
  exact Jet.of_deriv (w.sheet_diff _) (w.sheet_nz hn)
 have hp (T:Finset (Spectrum K)):Jet (fun t ↦ ∏ w∈T,w.sheet t)
    (∑ w∈T,1/(s-w.z)) s:=by
  induction T using Finset.induction_on with
  | empty=>simp; exact Jet.const _ one_ne_zero
  | @insert w T hw ih =>
    simp only [Finset.sum_insert hw,Finset.prod_insert hw]
    exact (hs w).mul ih
 have hj:=((hp S).mul hg).mul (Jet.const _ (pole_ne K))
 rw[add_zero] at hj
 exact (hj.congr (Eventually.of_forall hx)).logDeriv_eq
lemma summable_geo {r:ℝ} (hr:0≤r) (hlt:r<1) :
  Summable (fun n:ℕ ↦ (n+1:ℝ)*r^n):=by
 have h: ‖r‖ < 1:=by rwa [Real.norm_of_nonneg hr]
 simpa [add_mul] using
  (summable_pow_mul_geometric_of_norm_lt_one 1 h).add (summable_geometric_of_lt_one hr hlt)
private lemma residual_diff {g:ℕ→ℂ→ℂ}
  (hg: ∀ j,Residual (packet K j) (g j)) (s:ℂ) :
  Tendsto (fun j ↦ logDeriv (g j) s-logDeriv (g j) 0) atTop (𝓝 0):=by
 obtain ⟨C,hC,h⟩:=peel_bound K
 refine squeeze_zero_norm' ?_
  ((summable_geo (r:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
   (128*C*‖s‖)).tendsto_atTop_zero
 filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).eventually
  (eventually_gt_atTop (4*‖s‖))] with j hj
 have hb:=(h _ _ _ (fun _ hw ↦ mem_packet.mp hw) (hg j)).2
 refine (slope (by positivity) (mul_pos hC (zero_lt_one.trans_le (one_le_bill j)))
  (hg j).zero (hg j).hd
  (fun z hz ↦ (hg j).nz _ (mem_ball_zero_iff.mp hz).le)
  (fun z hz ↦ hb _ (mem_ball_zero_iff.mp hz).le) (by linarith only [hj])).trans (le_of_eq ?_)
 rw[bill,inv_pow]
 field_simp
 ring
def Spectrum.fraction (w:Spectrum K) (s:ℂ):=
 (1/(s-w.z)-1/(1-s-w.z))/2
variable (K)
lemma pitch_symm (s:ℂ):logDeriv (xi K) (1-s) = -logDeriv (xi K) s:=by
 have h:=(xi_entire K (1-s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)
 simp only [Function.comp_def,xi_symm] at h
 rw[logDeriv_apply,logDeriv_apply,h.deriv,xi_symm]
 ring
lemma partial_limit {s:ℂ} (hs:1<s.re) :
  Tendsto (fun j ↦ ∑ w∈packet K j,w.fraction s) atTop (𝓝 (formGrad K s)):=by
 choose g hg using fun j ↦ peel (packet K j)
 have h:=(tendsto_const_nhds (x:=formGrad K s)).sub
  (((residual_diff hg s).sub (residual_diff hg (1-s))).div_const 2)
 rw[sub_zero,zero_div,sub_zero] at h
 refine h.congr fun j ↦ ?_
 have jet:=xi_jet K hs
 simp only [Spectrum.fraction,← Finset.sum_div,Finset.sum_sub_distrib,sub_sub_sub_cancel_right]
 rw[eq_sub_of_add_eq ((hg j).xi_pitch jet.nz).symm,
  eq_sub_of_add_eq ((hg j).xi_pitch ((xi_symm K _).trans_ne jet.nz)).symm,pitch_symm,jet.logDeriv_eq]
 ring
end OAI.NumberTheory.RankCircuits.Zeta
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
open Prism Pas
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj}
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
private theorem passTwo (w:Bool) (i:lane):pass w (pass w i)=i:=by
 obtain ⟨t,N,h⟩:=exists_rep_hy Igneous.pencilWidthN
 have a:=rep_prod (rep_hfin h) (rep_std _ Bool)
 have b:Rep t (pass w) (fun j (x:Fin (N j)×Bool)=>(x.1,w ^^ x.2)):=
  zr (zp zm h)
 obtain ⟨r,x,k⟩:=a.exists_rep i
 have d:=a.reidx r
 have v:=rep_ieval d d (b.reidx r) k
 exact ((rep_ieval d d (b.reidx r) v).eq_iff k).mpr (Eventually.of_forall fun _=>by simp)
private theorem batInv (w:Bool):(baton w)⁻¹=baton w:=by
 obtain ⟨t,N,h⟩:=exists_rep_hy Igneous.pencilWidthN
 have a:=rep_prod (rep_hfin h) (rep_std _ Bool)
 have b:Rep t (baton w) (fun j=>pairPerm (N:=N j) w):=
  zr (zp zm h)
 exact (rep_hsymm a a b).unique b
lemma pass_rev (w:Bool) :
  Fits (zRot (baton w)) (pass w) (iid lane):=by
 intro i j e
 have h:j=pass w i:=by simpa using pass_fits w i j e
 rw[h]
 rw[passTwo,iid_apply]
def toggle (b:Board lane V) (w:Bool):=b.rot (baton w)
namespace Venue
variable {b:Board lane V} (h:Venue g b) (w:Bool)
include h
lemma toggle_hom:(toggle b w).hom=b.seat (zRot (baton w)):=
 h.seats.covers.rot_hom _
lemma toggle_sq:toggle b w*toggle b w=1:=by
 apply Iso.hom_injective
 change (toggle b w).hom*(toggle b w).hom=1
 have m:=h.seats.covers.ok_rot (baton w)
 have e:=zRot_mul_inv (baton w)
 rw[batInv] at e
 rw[h.toggle_hom,← h.seats.covers.mul m m,e,h.seats.covers.one]
lemma plays {X} (p:Book g b X) :
  Unison (X (iid lane)) ((toggle b w).move (X (pass w))):=by
 have d:Dark g (X (iid lane)) ((toggle b w).move (X (pass w))):=by
  have twice (Y):(toggle b w).move ((toggle b w).move Y)=Y:=by
    change toggle b w•toggle b w•Y=Y; rw[← mul_smul,h.toggle_sq,one_smul]
  constructor
  · rw[Hears,Flag.leak_id,← (toggle b w).over_move,
     twice,← Iso.leak_eq_over,h.toggle_hom]
    exact p.hears (zHt_rot _) (pass_fits w)
  · rw[Hears,Flag.leak_id,← Iso.leak_eq_over,h.toggle_hom]
    exact p.hears (zHt_rot _) (pass_rev w)
 exact fun q=>d.nd h.toRoom (p.fits _) ((p.fits _).map (toggle b w).cutMap) (Grow.weaken q)
end Venue
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y:Type} {W:Finset S→ℝ} {L:Layout S X} {M:Layout S Y}
 {w w':X→ℝ} {T:X→K}
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v:AbsoluteValue K ℝ} {N:Layout S' X} (P:Price W v)
lemma sector_move_on [DecidableEq S] (hN:N.supp.Finite) (hw:N.IsScore w)
  (T:X→K) (f g:S'→S) (s:Finset S')
  (hs: ∀ i∈s,Finite (N.Leg i)) (h: ∀ i∈N.supp,i∉s→f i=g i) :
  P.sector (N.map f) w T≤P.sector (N.map g) w T +
   ↑(∑ i∈s,W {f i,g i}*Real.log (Nat.card (N.Leg i))):=by
 refine P.sector_map_le_of_hist hN f fun t ht hi a ha => ?_
 refine le_trans ?_ (add_le_add (P.mPay_le_sector g (ht.flat hw) ha) le_rfl)
 rw[← EReal.coe_add,EReal.coe_le_coe_iff,← sub_le_iff_le_add',mPay,mPay,← sub_div,
  (add_sub_add_right_eq_sub),div_le_iff₀ t.cast_len_pos,Finset.sum_mul]
 have:Nonempty t.A:=⟨a⟩
 refine le_trans (le_trans (le_abs_self _)
  (P.move_on _ _ _ _ s (fun i h'=>h i (supp_subset hi h')))) (Finset.sum_le_sum ?_)
 intro i his
 have:=hs i his
 rw[mul_assoc,mul_comm (Real.log _:ℝ) t.len,← Real.log_pow]
 refine mul_le_mul_of_nonneg_left
  (Real.log_le_log (by exact_mod_cast Nat.card_pos) ?_) (P.width_nonneg _ (by simp))
 exact_mod_cast castLeg_bound hi i
section
variable {S₁ S₂:Type} {W₁:Finset S₁→ℝ} {W₂:Finset S₂→ℝ}
 {v₁ v₂:AbsoluteValue K ℝ} {w₁ w₂:X→ℝ} {a b:ℝ}
lemma sector_interp (P₁:Price W₁ v₁) (P₂:Price W₂ v₂)
  (hN:N.supp.Finite) (f:S'→S) (f₁:S'→S₁) (f₂:S'→S₂)
  (hw₁:N.IsScore w₁) (hw₂:N.IsScore w₂)
  (ha:0≤a) (hb:0≤b)
  (hp: ∀ {Y:Type} [Finite Y] (M:Layout S' Y),M.supp⊆N.supp → ∀ D,
   P.real (M.map f) D≤a*P₁.real (M.map f₁) D+b*P₂.real (M.map f₂) D)
  (hw: ∀ x,T x≠0→w x≤a*w₁ x+b*w₂ x) :
  P.sector (N.map f) w T ≤
   a*P₁.sector (N.map f₁) w₁ T+b*P₂.sector (N.map f₂) w₂ T:=by
 refine P.sector_map_le_of_hist hN f fun t ht hi x hx => ?_
 refine le_trans ?_ (add_le_add
  (mul_le_mul_of_nonneg_left (P₁.mPay_le_sector f₁ (ht.flat hw₁) hx) (by exact_mod_cast ha))
  (mul_le_mul_of_nonneg_left (P₂.mPay_le_sector f₂ (ht.flat hw₂) hx) (by exact_mod_cast hb)))
 rw[← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,EReal.coe_le_coe_iff,
  mPay,mPay,mPay,← mul_div_assoc,← mul_div_assoc,← add_div,mul_add,mul_add b,
  (add_add_add_comm) _ (a*_)]
 refine div_le_div_of_nonneg_right (add_le_add (hp _ (supp_subset hi) _) ?_) t.cast_len_pos.le
 rw[score,score,score,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun _ _=>hw _ (read_ne_zero_iff.mp hx _)
lemma sector_scale (P₁:Price W₁ v₁) (hN:N.supp.Finite)
   (f:S'→S) (f₁:S'→S₁) (hw₁:N.IsScore w₁) (T:X→K) (ha:0<a)
   (hp: ∀ {Y:Type} [Finite Y] (M:Layout S' Y),M.supp⊆N.supp → ∀ D,
    P.real (M.map f) D=a*P₁.real (M.map f₁) D) :
   P.sector (N.map f) (fun x=>a*w₁ x) T=a*P₁.sector (N.map f₁) w₁ T:=by
 apply le_antisymm
 · simpa using P.sector_interp (T:=T) (w:=fun x=>a*w₁ x)
    P₁ P₁ hN f f₁ f₁ hw₁ hw₁ ha.le (le_refl 0)
    (fun M h D=>by rw[hp M h D,zero_mul,add_zero]) (fun _ _=>by simp)
 · have h:=P₁.sector_interp (T:=T) (w:=w₁)
    P P hN f₁ f f (hw₁.const_mul a) (hw₁.const_mul a) (inv_pos.mpr ha).le (le_refl 0)
    (fun M h D=>by rw[zero_mul,add_zero,hp M h D,inv_mul_cancel_left₀ ha.ne'])
    (fun _ _=>by rw[zero_mul,add_zero,inv_mul_cancel_left₀ ha.ne'])
   rw[EReal.coe_zero,zero_mul,add_zero] at h
   have h':=mul_le_mul_of_nonneg_left h (show (0:EReal)≤a by exact_mod_cast ha.le)
   rwa [← mul_assoc,← EReal.coe_mul,mul_inv_cancel₀ ha.ne',EReal.coe_one,one_mul] at h'
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y:Type} {W:Finset S→ℝ} {L:Layout S X} {M:Layout S Y}
 {w w':X→ℝ} {T:X→K}
namespace OAI.NumberTheory.RankCircuits.ScoreSector
def embedBot:WithBot ℝ →+ EReal where
 toFun:=WithBot.recBotCoe ⊥ Real.toEReal
 map_zero':=rfl
 map_add':=by
  intro x y
  cases x<;>cases y<;>rfl
@[simp] lemma embedBot_bot:embedBot ⊥ = ⊥ :=rfl
@[simp] lemma embedBot_coe (x:ℝ):embedBot x=x:=rfl
@[simp] lemma embedBot_le {x y:WithBot ℝ}:embedBot x≤embedBot y↔x≤y:=by
 cases x<;>cases y<;>simp
lemma embedBot_ne_top (x:WithBot ℝ):embedBot x ≠ ⊤ :=by cases x<;>simp
end OAI.NumberTheory.RankCircuits.ScoreSector
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open Trial
variable [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
lemma sector_const_eq [Finite X] (L:Layout S X) (c:ℝ) (T:X→K) :
   P.sector L (fun _=>c) T=embedBot (P.val L T + ↑c):=by
 rcases eq_or_ne T 0 with rfl | h
 · simp [sector_zero_tensor]
 · rw[P.val_eq_real _ h,← WithBot.coe_add,P.sector_const_score L _ h,embedBot_coe]
private lemma val_word_le {t:Trial L} (ht:t.Flat w) (hw:L.IsScore w)
  (D:t.I→X→K) (a:t.A) :
  embedBot (P.val t.M (tpi D ∘ t.word) + ↑(t.score w a)) ≤ ∑ i,P.sector L w (D i):=by
 rw[← P.sector_tpi (fun _:t.I=>hw) D,← P.sector_const_eq]
 exact P.sector_le_of_pull t.local_word (fun _=>rfl) (fun b=>ht a b)
private lemma div_le_of_mul {x:ℝ} {n:ℕ} (hn:0<n) {y:WithBot ℝ}
  (h:(x:WithBot ℝ)≤n•y): ↑(x/n)≤embedBot y:=by
 cases y with
 | bot =>
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [succ_nsmul] at h
 | coe y =>
  rw[← WithBot.coe_nsmul,WithBot.coe_le_coe,nsmul_eq_mul,mul_comm] at h
  rwa [embedBot_coe,EReal.coe_le_coe_iff,div_le_iff₀ (by positivity:0<(n:ℝ))]
variable {s:Finset S}
lemma sector_sum_le_soft [Fintype I] (hs:s.Nonempty) (hL:L.supp⊆s)
  (hw:L.IsScore w) {D:I→X→K} {c:I→WithBot ℝ}
  (h: ∀ i,P.sector L w (D i)≤embedBot (c i)) :
  P.sector L w (∑ i,D i)≤embedBot (soft (W s) c):=by
 refine P.sector_le_of_hist_inj (s.finite_toSet.subset hL) fun t ht hi a ha => ?_
 let U (f:t.I→ I):=tpi (fun j=>D (f j)) ∘ t.word
 have he:t.read (∑ i,D i) = ∑ f,U f:=by
  funext x
  simp [Trial.read,U,Fintype.prod_sum]
 have he' :
   t.len•soft (W s) c=soft (W s) (fun f:t.I→ I => ∑ j,c (f j)):=by
  simpa [len] using sum_soft (W s) (fun _:t.I=>c)
 rw[payoff]
 apply div_le_of_mul t.len_pos
 rw[WithBot.coe_add,← P.val_eq_real _ (fun e=>ha (congrFun e a)),he,he']
 refine le_trans (add_le_add (P.val_sum_le_soft hs ((supp_subset hi).trans hL) U) le_rfl) ?_
 rw[← soft_add_const]
 refine soft_mono (P.width_nonneg _ hs) fun f => ?_
 rw[← embedBot_le,map_sum]
 exact (P.val_word_le (ht.flat hw) hw _ _).trans (Finset.sum_le_sum fun _ _=>h _)
lemma sector_sum_le [Fintype I] (hs:s.Nonempty) (hL:L.supp⊆s)
  (hw:L.IsScore w) {D:I→X→K} {c:ℝ}
  (h: ∀ i,P.sector L w (D i)≤c) :
  P.sector L w (∑ i,D i) ≤ ↑(c+W s*Real.log (Fintype.card I)):=by
 refine (P.sector_sum_le_soft hs hL hw (c:=fun _ => ↑c) h).trans ?_
 rw[← embedBot_coe,embedBot_le,WithBot.coe_add]
 exact soft_le_add_log_card (P.width_nonneg _ hs) (fun _=>le_rfl)
lemma sector_delta [Finite X] [DecidableEq X] (hw:L.IsScore w) (x:X) :
  P.sector L w (fun y=>if y=x then 1 else 0)=w x:=by
 rw[P.sector_score_congr hw (.const L (w x)),P.sector_const_eq,P.val_delta,
  zero_add,embedBot_coe]
 intro y hy
 simp at hy
 rw[hy]
lemma sector_single [Finite X] [DecidableEq X] (hw:L.IsScore w) (x:X) (c:K) :
   P.sector L w (fun y=>if y=x then c else 0)=embedBot (logBot (v c) + ↑(w x)):=by
 rw[P.sector_score_congr hw (.const L (w x)),P.sector_const_eq]
 · rw[show (fun y=>if y=x then c else 0) =
    c•(fun y=>if y=x then (1:K) else 0) by ext; simp,
    P.val_smul,P.val_delta,add_zero]
 · intro y hy
   simp at hy
   rw[hy.1]
lemma sector_le_soft_entry [Fintype X] (hs:s.Nonempty) (hL:L.supp⊆s)
  (hw:L.IsScore w) (T:X→K) :
  P.sector L w T≤embedBot (soft (W s) (fun x=>logBot (v (T x)) + ↑(w x))):=by
 have he:T = ∑ x,fun y=>if y=x then T x else 0:=funext fun y=>by simp
 conv_lhs=>rw[he]
 exact P.sector_sum_le_soft hs hL hw fun x=>(P.sector_single hw x _).le
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
structure Receipt (x:Desk P α) (mail:α→A) (ticket:Ticket F α) (ρ:ℝ) where
 k:Desk P α
 income:ℝ
 holds:Holds x k id
 gone:k.Vanish mail
 balance:k.e+income=x.e
 refund:k.ht+ρ*income≤x.liquid ticket
 paid (t:Exact α) (d:ℝ) (hd:0≤d) :
  cold k t+d*income≤cold x (t+Test.exact d mail)
theorem Receipt.cap {x:Desk P α} [Laws P] {mail:α→A} {ticket ρ}
  (r:Receipt x mail ticket ρ):r.income≤x.H mail:=by
 have h:=r.paid 0 1 zero_le_one
 rw[cold_zero,zero_add,zero_add,one_mul] at h
 exact h
def prior (ticket:Ticket F α) (p:β→α):Ticket F β:=
 fun σ=>(ticket σ).pull p
def Refundable (P:Setup F S) (mail:α→A) (ticket:Ticket F α) (ρ:ℝ):=
 ∀ {β} (y:Desk P β) (p:β→α),Nonempty (Receipt y (mail ∘ p) (prior ticket p) ρ)
omit [NumberField F] in
theorem prior_zero (p:β→α):prior (0:Ticket F α) p=0:=by
 funext σ
 exact Test.zero_pull _
namespace Refundable
variable {mail:α→A} {ticket:Ticket F α} {ρ:ℝ}
theorem comp (h:Refundable P mail ticket ρ) (p:β→α) :
  Refundable P (mail ∘ p) (prior ticket p) ρ:=by
 intro γ y q
 have e:prior (prior ticket p) q=prior ticket (p ∘ q):=by
  funext σ; simp [prior]
 rw[e]
 exact h y (p ∘ q)
variable [Laws P]
theorem zero (mail:α→A):Refundable P mail 0 0:=by
 intro β y p
 rw[prior_zero]
 let r:=y.reveal (mail ∘ p)
 refine ⟨⟨r.k,y.H (mail ∘ p),r.holds,r.kernel.vanish,?_,?_,?_⟩⟩
 · rw[r.kernel.e,sub_add_cancel]
 · rw[zero_mul,add_zero]
   exact (le_add_of_nonneg_right r.kernel.nonneg).trans r.kernel.ht'
 · intro t d hd
   rw[add_comm]
   exact r.kernel.subgradient d hd t
theorem assemble {J:Type} [Fintype J] {W:J→Type} (post: ∀ j,A→W j)
   (inj:Function.Injective fun a j=>post j a)
   (d:J→Arch F→ℝ)
   (nn: ∀ j σ,0≤d j σ)
   (rate: ∀ j,postage (d j)=ρ)
   (reads: ∀ j σ,d j σ=0∨Test.exact (d j σ) (post j ∘ mail)≤ticket σ) :
   Refundable P mail ticket ρ:=by
 intro β y p
 let msgs (j):=post j ∘ mail ∘ p
 obtain ⟨v⟩:=Tape.make y Finset.univ msgs
 refine ⟨⟨_,_,v.holds,?_,v.income,?_,?_⟩⟩
 · have h:v.k.Vanish (fun a j=>msgs j a):=Desk.vanish_pi (fun j=>v.gone j (Finset.mem_univ _))
   exact h.entails (fun _ _ e=>inj e)
 · have h:=v.stamps 0 d nn
   simp_rw [rate,←Finset.mul_sum,zero_add] at h
   refine h.trans (Grading.liquid y fun σ => ?_)
   rw[Finset.sum_apply]
   apply Test.sum_le.mpr
   intro j _
   unfold stamp
   rcases reads j σ with h|h
   · rw[h]
     exact Test.exact_le.mpr fun _ _ a=>congrArg _ (a.eq Test.snd_le)
   · have i:=Test.pull_mono h p
     rw[Test.exact_pull] at i
     exact i.trans Test.fst_le
 · intro t b hb
   rw[Finset.mul_sum]
   refine (v.paid t (fun _=>b) (fun _=>hb)).trans (cold_mono y (add_le_add le_rfl ?_))
   exact Test.sum_le.mpr fun j _=>Test.exact_le.mpr fun _ _ a =>
     congrArg (post j) (a.eq le_rfl)
end Refundable
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
open scoped Classical
variable {z:Station} {p:z.Scope} {n:(NSA.fixed ℕ)}
variable {A B:NSA.Obj.{0}}
structure Pier (z:Station) (n:(NSA.fixed ℕ)) (A B:NSA.Obj.{0}) where
 loc:HEquiv z.coords ((NSA.ProdObj (A) (B)))
 short:z.G.Mod n
 send:(NSA.Arr (Dice n) (A))
 back:(NSA.Arr (A) (Dice n))
 read_send (x):back (send x)=x
 dense:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.G.v) ((hcard (Dice n):(NSA.fixed ℝ))/(hcard A:(NSA.fixed ℝ))) (1))
namespace Pier
variable (r:Pier z n A B)
theorem send_inj:Function.Injective r.send:=
 Function.LeftInverse.injective r.read_send
def addr (i):=ifst (r.loc i)
def guest (i):=isnd (r.loc i)
section
open NSA NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
open scoped Classical
variable {A B X D:NSA.Obj.{0}}
private theorem projInt:IsInternal (@ifst A B):=by
 obtain ⟨j,U,a⟩:=exists_rep_hy A
 obtain ⟨r,V,b⟩:=(rep_std j Type).exists_rep B
 have c:=rep_prod (a.reidx r) b
 obtain ⟨f,h⟩:=(rep_arr c (a.reidx r)).exists_represented (fun _=>Prod.fst)
 refine ⟨f,funext fun i=>?_⟩
 obtain ⟨w,Y,e⟩:=c.exists_rep i
 exact ((rep_ifst ((a.reidx r).reidx w) (b.reidx w) e).eq_iff
  (rep_ieval (c.reidx w) ((a.reidx r).reidx w) (h.reidx w) e)).mpr (Eventually.of_forall fun _=>rfl)
private theorem locInt (l:HEquiv X A):IsInternal (fun i=>l i):=by
 obtain ⟨j,U,a⟩:=exists_rep_hy X
 obtain ⟨r,V,b⟩:=(rep_std j Type).exists_rep A
 obtain ⟨t,L,h⟩:=(rep_equiv (a.reidx r) b).exists_rep l
 have c:=(a.reidx r).reidx t
 obtain ⟨f,g⟩:=(rep_arr c (b.reidx t)).exists_represented (fun k=>L k)
 refine ⟨f,funext fun i=>?_⟩
 obtain ⟨w,Y,e⟩:=c.exists_rep i
 exact ((rep_hevalEq (c.reidx w) ((b.reidx t).reidx w) (h.reidx w) e).eq_iff
  (rep_ieval (c.reidx w) ((b.reidx t).reidx w) (g.reidx w) e)).mpr (Eventually.of_forall fun _=>rfl)
private def along (l:HEquiv X (ProdObj A B)):Arr X A:=
 icomp (ipack ifst) (ipack (fun i=>l i))
private theorem alongAt (l:HEquiv X (ProdObj A B)) (i:X):along l i=ifst (l i):=by
 rw[along,icomp_apply,ipack_apply_of_internal (locInt l),ipack_apply_of_internal projInt]
private theorem sameAt (f g:Arr X A):∃ s:IPred X,∀ i,i∈s↔f i=g i:=by
 obtain ⟨j,U,a⟩:=exists_rep_hy X
 obtain ⟨r,V,b⟩:=(rep_std j Type).exists_rep A
 obtain ⟨t,F,h⟩:=(rep_arr (a.reidx r) b).exists_rep f
 obtain ⟨u,G,k⟩:=((rep_arr (a.reidx r) b).reidx t).exists_rep g
 have c:=((a.reidx r).reidx t).reidx u
 obtain ⟨m,d⟩:=(rep_arr c (rep_std u.stage Prop)).exists_represented (fun j i=>F (u j) i=G j i)
 refine ⟨m,fun i=>?_⟩
 obtain ⟨w,Y,e⟩:=c.exists_rep i
 have y:=((b.reidx t).reidx u).reidx w
 exact (rep_truth (rep_ieval (c.reidx w) (rep_std w.stage Prop) (d.reidx w) e)).trans
  ((rep_ieval (c.reidx w) y ((h.reidx u).reidx w) e).eq_iff (rep_ieval (c.reidx w) y (k.reidx w) e)).symm
set_option maxHeartbeats 1500000 in
private theorem liftAxes (l:HEquiv X (ProdObj A B)):
 ∃ b:Arr (HPerm A) (HPerm X),∀ (α:HPerm A) (i:X),
 ifst (l (b α i))=α (ifst (l i))∧isnd (l (b α i))=isnd (l i):=by
 obtain ⟨j,T,x⟩:=exists_rep_hy X
 obtain ⟨r,U,a⟩:=(rep_std j Type).exists_rep A
 obtain ⟨w,V,d⟩:=(rep_std r.stage Type).exists_rep B
 obtain ⟨t,L,h⟩:=(rep_equiv ((x.reidx r).reidx w) (rep_prod (a.reidx w) d)).exists_rep l
 have u:=(a.reidx w).reidx t
 have v:=d.reidx t
 have m:=((x.reidx r).reidx w).reidx t
 obtain ⟨b,g⟩:=(rep_arr (rep_equiv u u) (rep_equiv m m)).exists_represented
  (fun k p=>(L k).symm.permCongr (p.prodCongr (Equiv.refl _)))
 refine ⟨b,fun α i=>?_⟩
 obtain ⟨y,P,f⟩:=(rep_equiv u u).exists_rep α
 obtain ⟨z,Y,e⟩:=(m.reidx y).exists_rep i
 have s:=(u.reidx y).reidx z
 have q:=(v.reidx y).reidx z
 have n:=(m.reidx y).reidx z
 have k:=(h.reidx y).reidx z
 have o:=rep_hevalEq n (rep_prod s q) k e
 have c:=rep_ieval (rep_equiv s s) (rep_equiv n n) ((g.reidx y).reidx z) (f.reidx z)
 have p:=rep_hevalEq n (rep_prod s q) k (rep_hevalEq n n c e)
 refine ⟨((rep_ifst s q p).eq_iff (rep_hevalEq s s (f.reidx z) (rep_ifst s q o))).mpr ?_,
  ((rep_isnd s q p).eq_iff (rep_isnd s q o)).mpr ?_⟩
 all_goals exact Eventually.of_forall fun _=>by simp
set_option maxHeartbeats 1800000 in
private theorem carryPerm (f:Arr D A) (g:Arr A D) (inv:∀ i,g (f i)=i):
 ∃ b:Arr (HPerm D) (HPerm A),(∀ p q,b (p*q)=b p*b q)∧∀ p i,b p (f i)=f (p i):=by
 obtain ⟨j,U,d⟩:=exists_rep_hy D
 obtain ⟨r,V,a⟩:=(rep_std j Type).exists_rep A
 obtain ⟨s,F,h⟩:=(rep_arr (d.reidx r) a).exists_rep f
 obtain ⟨t,G,k⟩:=(rep_arr (a.reidx s) ((d.reidx r).reidx s)).exists_rep g
 have n:=((d.reidx r).reidx s).reidx t
 have m:=(a.reidx s).reidx t
 have p:Tr t.stage (∀ i,g (f i)=i) (fun l=>∀ i,G l (F (t l) i)=i):=by
  refine tr_all _ _ _ _ n ?_
  intro x w X y
  have b:=rep_ieval (n.reidx w) (m.reidx w) ((h.reidx t).reidx w) y
  exact (rep_ieval (m.reidx w) (n.reidx w) (k.reidx w) b).eq_iff y
 obtain ⟨l,_,w⟩:=reindex_of_eventually (p.mp inv)
 have u:=n.reidx l
 have v:=m.reidx l
 let E (i:Sample):U (r (s (t (l i)))) ↪ V (s (t (l i))):=⟨F (t (l i)),Function.LeftInverse.injective (w i)⟩
 obtain ⟨b,B⟩:=(rep_arr (rep_equiv u u) (rep_equiv v v)).exists_represented
  (fun i=>Equiv.Perm.viaEmbeddingHom (E i))
 refine ⟨b,?_,?_⟩
 · intro α β
   obtain ⟨q,P,c⟩:=(rep_equiv u u).exists_rep α
   obtain ⟨z,Q,e⟩:=((rep_equiv u u).reidx q).exists_rep β
   have x:=(u.reidx q).reidx z
   have y:=(v.reidx q).reidx z
   refine ((rep_ieval (rep_equiv x x) (rep_equiv y y) ((B.reidx q).reidx z) (rep_hetrans x x x e (c.reidx z))).eq_iff
    (rep_hetrans y y y (rep_ieval (rep_equiv x x) (rep_equiv y y) ((B.reidx q).reidx z) e) (rep_ieval (rep_equiv x x) (rep_equiv y y) ((B.reidx q).reidx z) (c.reidx z)))).mpr ?_
   exact Eventually.of_forall fun i=>map_mul (Equiv.Perm.viaEmbeddingHom (E (q (z i)))) (P (z i)) (Q i)
 · intro α i
   obtain ⟨q,P,c⟩:=(rep_equiv u u).exists_rep α
   obtain ⟨z,Y,e⟩:=(u.reidx q).exists_rep i
   have x:=(u.reidx q).reidx z
   have y:=(v.reidx q).reidx z
   have H:=rep_ieval (rep_equiv x x) (rep_equiv y y) ((B.reidx q).reidx z) (c.reidx z)
   refine ((rep_hevalEq y y H (rep_ieval x y ((((h.reidx t).reidx l).reidx q).reidx z) e)).eq_iff (rep_ieval x y ((((h.reidx t).reidx l).reidx q).reidx z) (rep_hevalEq x x (c.reidx z) e))).mpr ?_
   exact Eventually.of_forall fun j=>Equiv.Perm.viaEmbedding_apply (P (z j)) (E (q (z j))) (Y j)
end
theorem ext_coord {i j} (e:r.addr i=r.addr j) (g:r.guest i=r.guest j):i=j:=by
 apply (HEquiv.equiv r.loc).injective
 change r.loc i=r.loc j
 unfold addr at e
 unfold guest at g
 rw[← ipair_eta (r.loc i),← ipair_eta (r.loc j),e,g]
def code:(NSA.Arr (z.coords) (Dice n)):=icomp r.back (along r.loc)
def quay:IPred z.coords:=(sameAt (icomp r.send r.code) (along r.loc)).choose
theorem code_read (i):r.code i=r.back (r.addr i):=by
 rw[code,icomp_apply,alongAt,addr]
theorem quay_mem (i):i∈r.quay↔r.send (r.code i)=r.addr i:=by
 simpa only [quay,icomp_apply,alongAt,addr] using
  (sameAt (icomp r.send r.code) (along r.loc)).choose_spec i
theorem hit {i x} (e:r.addr i=r.send x) :
 i∈r.quay∧r.code i=x:=by simp [quay_mem,code_read,e,r.read_send]
theorem solid [HFinite A] [HFinite B] (p:z.Scope):p.Solid r.quay:=
 solid_chunk r.loc r.send r.send_inj r.dense fun _ ⟨_,e⟩=>(r.hit e.symm).1
def extendBits:(NSA.Arr (HPerm (Dice n)) (HPerm A)):=
 (carryPerm r.send r.back r.read_send).choose
theorem extendBits_mul (β γ) :
  r.extendBits (β*γ)=r.extendBits β*r.extendBits γ:=
 (carryPerm r.send r.back r.read_send).choose_spec.1 β γ
theorem extendBits_send (β x):r.extendBits β (r.send x)=r.send (β x):=
 (carryPerm r.send r.back r.read_send).choose_spec.2 β x
def boost:(NSA.Arr (HPerm A) (HPerm z.coords)):=(liftAxes r.loc).choose
theorem addr_boost (α i):r.addr (r.boost α i)=α (r.addr i):=
 ((liftAxes r.loc).choose_spec α i).1
theorem guest_boost (α i):r.guest (r.boost α i)=r.guest i:=
 ((liftAxes r.loc).choose_spec α i).2
@[simp] theorem boost_one:r.boost 1=1:=by
 exact HEquiv.ext fun i=>r.ext_coord (by simp [addr_boost]) (by simp [guest_boost])
theorem boost_mul (α δ):r.boost (α*δ)=r.boost α*r.boost δ:=
 HEquiv.ext fun _=>r.ext_coord (by simp [addr_boost]) (by simp [guest_boost])
def board:(NSA.Arr (HPerm (Dice n)) (HPerm z.coords)):=icomp r.boost r.extendBits
theorem board_eq (β):r.board β=r.boost (r.extendBits β):=icomp_apply ..
theorem board_mul (β γ):r.board (β*γ)=r.board β*r.board γ:=by
 simp only [board_eq,extendBits_mul,boost_mul]
@[simp] theorem board_one:r.board 1=1:=
 let e:=r.board_mul 1 1
 mul_left_cancel (e.symm.trans (by rw[mul_one,mul_one]))
theorem board_addr (β) {i} (a:i∈r.quay) :
  r.addr (r.board β i)=r.send (β (r.code i)):=by
 rw[board_eq,addr_boost,← (r.quay_mem i).mp a,extendBits_send]
def wing [HFinite A] [HFinite B] (p:z.Scope):Wing p n where
 short:=r.short
 key:=r.code
 core:=r.quay
 solid:=r.solid p
 hoist:=r.board
 hoist_mul:=r.board_mul
 key_eq β i a:=(r.hit (r.board_addr β a)).2
 core_eq β i:=by
  refine ⟨fun h => ?_,fun h=>(r.hit (r.board_addr β h)).1⟩
  have a:=(r.hit (r.board_addr β⁻¹ h)).1
  rwa [← HPerm.mul_apply,← board_mul,inv_mul_cancel,board_one,HPerm.one_apply] at a
 key_local β γ i a e:=
  r.ext_coord (by rw[r.board_addr _ a,r.board_addr _ a,e])
   (by simp [board_eq,guest_boost])
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
private theorem patchPerm {A D:NSA.Obj.{0}} [HFinite D] (u:Arr D A) (hu:Function.Injective u) (α:HPerm A):
 ∃ β:HPerm D,∀ x y,α (u x)=u y→β x=y:=by
 obtain ⟨j,X,d⟩:=exists_rep_hy D
 obtain ⟨r,Y,a⟩:=(rep_std j Type).exists_rep A
 obtain ⟨s,F,h⟩:=(rep_arr (d.reidx r) a).exists_rep u
 obtain ⟨t,L,k⟩:=(rep_equiv (a.reidx s) (a.reidx s)).exists_rep α
 have m:=((d.reidx r).reidx s).reidx t
 have n:=(a.reidx s).reidx t
 have q:=h.reidx t
 have l:Tr t.stage (∀ x y,u x=u y→x=y) (fun i=>∀ x y,F (t i) x=F (t i) y→x=y):=by
  refine tr_all _ _ _ _ m fun x b _ hx=>tr_all _ _ _ _ (m.reidx b) fun y c _ hy=>?_
  have e:=((rep_ieval (m.reidx b) (n.reidx b) (q.reidx b) hx).reidx c).eq_iff
   (rep_ieval ((m.reidx b).reidx c) ((n.reidx b).reidx c) ((q.reidx b).reidx c) hy)
  exact tr_arrow _ _ _ _ e ((hx.reidx c).eq_iff hy)
 refine (tr_ex _ _ _ (fun i β=>∀ x y,L i (F (t i) x)=F (t i) y→β x=y) (rep_equiv m m) ?_).mpr ?_
 · intro β b _ v
   refine tr_all _ _ _ _ (m.reidx b) fun x c _ e=>tr_all _ _ _ _ ((m.reidx b).reidx c) fun y f _ g=>?_
   have w:=(m.reidx b).reidx c
   have z:=(n.reidx b).reidx c
   have p:=(q.reidx b).reidx c
   exact tr_arrow _ _ _ _ (((rep_hevalEq z z ((k.reidx b).reidx c) (rep_ieval w z p e)).reidx f).eq_iff
    (rep_ieval (w.reidx f) (z.reidx f) (p.reidx f) g)) (((rep_hevalEq w w (v.reidx c) e).reidx f).eq_iff g)
 · filter_upwards [l.mp (fun _ _=>@hu _ _),(rep_finite m).mp (Fact.out (p:=IsHFinite D))] with i h z
   let u:=F (t i)
   have h:Function.Injective u:=fun {_ _}=>h _ _
   let α:=L i
   let D:=X (r (s (t i)))
   let S:= {p:D×D // α (u p.1)=u p.2}
   let l (p:S):=p.val.1
   let g (p:S):=p.val.2
   have e (p):α (u (l p))=u (g p):=p.property
   have il:Function.Injective l:=by
     intro p q v
     have:g p=g q:=h (by rw[← e,← e,v])
     exact Subtype.ext (Prod.ext v this)
   have ig:Function.Injective g:=by
     intro p q v
     have:l p=l q:=h (α.injective (by rw[e,e,v]))
     exact Subtype.ext (Prod.ext this v)
   exact (Equiv.Perm.exists_extending_pair l g il ig).imp fun _ b x y a=>b ⟨(x,y),a⟩
theorem patch (α:HPerm A) :
  ∃ β:HPerm (Dice n),∀ x y,α (r.send x)=r.send y→β x=y:=by
 exact patchPerm r.send r.send_inj α
end Pier
end OAI.NumberTheory.RankCircuits.Butterfly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
open scoped Classical
variable {z:Station} {p:z.Scope} {n:(NSA.fixed ℕ)}
namespace Dice
def dest (x:Dice n) (k:(NSA.fixed ℕ)):(NSA.Arr (Dice n) (Dice n)):=(destFn x k).choose
theorem dest_eq (x y:Dice n) (k):dest x k y=turn (turn x y) (fore y k):=
 (destFn x k).choose_spec y
private theorem dstP {I:Probe} {k:I→fixed ℕ} {x:I→Dice n} (a:Plot k) (h:Plot x):
 Plot (fun i=>dest (x i) (k i)):=by
 have e (i):dest (x i) (k i)=(dstT n).choose (k i) (x i):=arr_ext fun y=>
  (dest_eq ..).trans ((dstT n).choose_spec _ _ _).symm
 rw [funext e]
 exact (((legal_ieval.map (legal_auto (Dice n) I)).app (legal_auto (Arr (Dice n) (Dice n)) I)).app
  ((legal_ieval_const (dstT n).choose).map a)).app h
@[simp] theorem dest_zero (x y:Dice n):dest x 0 y=turn x y:=by
 rw[dest_eq,fore_zero,turn_comm,turn_blank]
@[simp] theorem dest_end (x y:Dice n):dest x n y=x:=by
 rw[dest_eq,fore_end,turn_assoc,turn_self,turn_comm,turn_blank]
theorem dest_lo (x y:Dice n) (k) (e:plain y k) :
 dest x (k+1) y=dest x k y:=by rw[dest_eq,fore_plain _ _ e,dest_eq]
theorem dest_hi (x y:Dice n) (k) (e: ¬ plain y k) :
  dest x (k+1) y=dest (switch k x) k y:=by
 rw[dest_eq,fore_busy _ _ e,dest_eq]
 unfold switch
 rw[← turn_assoc,turn_comm (turn x y),← turn_assoc]
open NSA.Transfer NSA.ShelfModel Filter
private theorem routePath (β:HPerm (Dice n)) (path:∀ (m:ℕ) (p:Equiv.Perm (Fin m→Bool)),
 ∃ a:ℕ→Equiv.Perm (Fin m→Bool),a 0=1∧a (2*m)=p ∧ ∀ j<2*m,∃ g,
 (∃ z:Fin m→Bool,∀ x,g x=x∨g x=fun i=>z i ^^ x i)∧a (j+1)=g*a j):
 ∃ s:Arr (fixed ℕ) (HPerm (Dice n)),s 0=1∧s (2*n)=β ∧
 ∀ j<2*n,∃ γ:HPerm (Dice n),(∃ x,∀ y,γ y=y∨γ y=turn x y)∧s (j+1)=γ*s j:=by
 obtain ⟨t,N,h⟩:=exists_rep_hy n
 obtain ⟨r,P,l⟩:=(rep_equiv (die h) (die h)).exists_rep β
 have u:=h.reidx r
 have b:=die u
 have v:=rep_equiv b b
 have a:=rep_std r.stage ℕ
 let m:=fun i=>N (r i)
 refine (tr_ex _ _ _ (fun i (s:ℕ→Equiv.Perm (Fin (m i)→Bool))=>s 0=1∧s (2*m i)=P i ∧
   ∀ j<2*m i,∃ g,(∃ z:Fin (m i)→Bool,∀ x,g x=x∨g x=fun k=>z k ^^ x k)∧s (j+1)=g*s j)
   (rep_arr a v) ?_).mpr (Eventually.of_forall fun _=>path _ _)
 intro s d _ f
 have w:=b.reidx d
 have o:=a.reidx d
 have q:=v.reidx d
 have p:=pm (rep_std _ (2:ℕ)) (u.reidx d)
 refine tr_and _ _ _ _ ((rep_ieval o q f (pz _)).eq_iff (rep_heRefl w))
  (tr_and _ _ _ _ ((rep_ieval o q f p).eq_iff (l.reidx d)) (tr_all _ _ _ _ o ?_))
 intro j e _ k
 have z:=w.reidx e
 refine tr_arrow _ _ _ _ (plt k (p.reidx e)) (tr_ex _ _ _ _ (q.reidx e) ?_)
 intro γ i _ g
 have c:=z.reidx i
 have y:=(o.reidx e).reidx i
 have B:=(q.reidx e).reidx i
 have F:=(f.reidx e).reidx i
 have h:=k.reidx i
 refine tr_and _ _ _ _ (tr_ex _ _ _ _ c ?_) ((rep_ieval y B F (pa h (po _))).eq_iff
  (rep_hetrans c c c (rep_ieval y B F h) g))
 intro x b _ hx
 refine tr_all _ _ _ _ (c.reidx b) ?_
 intro y l _ hy
 have C:=(c.reidx b).reidx l
 have G:=rep_hevalEq C C ((g.reidx b).reidx l) hy
 exact tr_or _ _ _ _ (G.eq_iff hy) (G.eq_iff (rTurn (((((u.reidx d).reidx e).reidx i).reidx b).reidx l) (hx.reidx l) hy))
end Dice
namespace Wing
variable (w:Wing p n)
open Square Square.Params NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
private theorem cellR {z:Square.Params} {t:Stage} {X:Sample→Type} (a:Rep t z.coords X)
 {M:z.intGrid} {m:∀ i,Matrix (X i) (X i) ℤ} (b:Rep t M m)
 {x y:z.coords} {u v:∀ i,X i} (c:Rep t x u) (d:Rep t y v):
 Rep t (M x y) (fun i=>m i (u i) (v i)):=
 zr (zp (zp
  (zp (zp zm a) b) c) d)
private theorem rowT {z:Square.Params} (M:z.intGrid):
 ∃ T:Arr (Arr z.coords (HPerm z.coords)) z.intGrid,∀ f i j,T f i j=M (f i i) (f i j):=by
 obtain ⟨t,X,a⟩:=exists_rep_hy z.coords
 obtain ⟨r,m,b⟩:=(rep_gridAt (α:=ℤ) a).exists_rep M
 have d:=a.reidx r
 obtain ⟨T,u⟩:=(rep_arr (rep_arr d (rep_equiv d d)) (rep_gridAt (α:=ℤ) d)).exists_represented
  (fun i g=>Matrix.of fun x y=>m i (g x x) (g x y))
 refine ⟨T,fun f x y=>?_⟩
 obtain ⟨s,g,c⟩:=(rep_arr d (rep_equiv d d)).exists_rep f
 have e:=d.reidx s
 have h:=rep_ieval (rep_arr e (rep_equiv e e)) (rep_gridAt (α:=ℤ) e) (u.reidx s) c
 obtain ⟨u,p,v⟩:=e.exists_rep x
 obtain ⟨w,q,l⟩:=(e.reidx u).exists_rep y
 have n:=(e.reidx u).reidx w
 have j:=rep_ieval n (rep_equiv n n) ((c.reidx u).reidx w) (v.reidx w)
 exact (cellR n ((h.reidx u).reidx w) (v.reidx w) l).unique
   (cellR n (((b.reidx s).reidx u).reidx w) (rep_hevalEq n n j (v.reidx w)) (rep_hevalEq n n j l))
private theorem byRows {z:Square.Params} (M:z.intGrid) (f:Arr z.coords (HPerm z.coords)):
 ∃ N:z.intGrid,∀ i j,N i j=M (f i i) (f i j):=
 ⟨(rowT M).choose f,(rowT M).choose_spec f⟩
private theorem rowL {z:Square.Params} (M:z.intGrid):
 Legal (fun f=>(byRows M f).choose):=by
 have e (f):(byRows M f).choose=(rowT M).choose f:=z.grid_ext fun i j=>
  ((byRows M f).choose_spec i j).trans ((rowT M).choose_spec f i j).symm
 rw [funext e]
 exact legal_ieval_const _
private theorem cmpP {I:Probe} {A B C:NSA.Obj.{0}} {f:I→Arr A B} {g:I→Arr B C}
 (h:Plot g) (e:Plot f):Plot (fun i=>icomp (g i) (f i)):=by
 refine plot_read _ _ _ ?_
 repeat' first | assumption | exact (legal_auto _).plot | refine plot_push _ _ ?_ ?_
private theorem rowV {z:Square.Params} {n:fixed ℕ}
 (key:Arr z.coords (Dice n)) (hoist:Arr (HPerm (Dice n)) (HPerm z.coords)) (M:z.intGrid)
 {Y:Type*} {S:Space} [Law Y S] {d:z.intGrid→Y} (l:Legal d):
 Legal (fun k x=>d (byRows M (icomp hoist (icomp (turns n).choose (icomp (dest x k) key)))).choose):=by
 refine legal_fun fun I k a=>plot_fun fun J r x h=>l.map ((rowL M).map ?_)
 exact cmpP (legal_auto hoist J) (cmpP (legal_auto (turns n).choose J)
  (cmpP (dstP (a.reindex r) h) (legal_auto key J)))
private theorem sc {z:Square.Params} {p:Hy ℝ} {t:Stage} {X:Sample→Type} {P:Sample→ℝ} {m:∀ i,Matrix (X i) (X i) ℤ} {M:z.intGrid}
 (a:Rep t z.coords X) (g:Rep t p P) (h:Rep t M m):
 Tr t (z.Scoped p (z.gloss M)) (fun i=>Glaze.Guard (P i) (Glaze.pushZ (m i))):=by
 have v:Rep t (z.gloss M) (fun i=>Glaze.pushZ (m i)):=zr (zp (zp zm a) h)
 exact tr_readProp _ _ _ _ (zp (zp
  (zp zm a) g)
  v)
set_option maxHeartbeats 500000 in
private theorem safeRows {z:Square.Params} {M:z.intGrid} {p:Hy ℝ}
 (r:∀ i,∃ N:z.intGrid,z.Scoped p (z.gloss N) ∧ ∀ j,M i j=N i j):z.Scoped p (z.gloss M):=by
 obtain ⟨t,X,a⟩:=exists_rep_hy z.coords
 obtain ⟨b,P,g⟩:=(rep_std t ℝ).exists_rep p
 obtain ⟨c,m,h⟩:=(rep_gridAt (α:=ℤ) (a.reidx b)).exists_rep M
 have u:=(a.reidx b).reidx c
 apply (sc u (g.reidx c) h).mpr
 suffices v:Tr c.stage (∀ i,∃ N:z.intGrid,z.Scoped p (z.gloss N) ∧ ∀ j,M i j=N i j)
   (fun i=>∀ x,∃ N:Matrix (X (b (c i))) (X (b (c i))) ℤ,Glaze.Guard (P (c i)) (Glaze.pushZ N) ∧ ∀ y,m i x y=N x y) by
  filter_upwards [v.mp r] with i k
  intro x
  obtain ⟨N,l,f⟩:=k x
  simpa only [Glaze.pushZ,Matrix.map_apply,f] using l x
 refine tr_all _ _ _ _ u fun x d _ hx=>tr_ex _ _ _ _ (rep_gridAt (α:=ℤ) (u.reidx d)) fun N s _ n=>?_
 have y:=(u.reidx d).reidx s
 refine tr_and _ _ _ _ (sc y (((g.reidx c).reidx d).reidx s) n) (tr_all _ _ _ _ y ?_)
 intro j k _ l
 have e:=(hx.reidx s).reidx k
 exact (cellR (y.reidx k) (((h.reidx d).reidx s).reidx k) e l).eq_iff
  (cellR (y.reidx k) (n.reidx k) e l)
def warp (M:z.intGrid) (k:(NSA.fixed ℕ)) (x:Dice n):z.intGrid:=
 (byRows (z:=z.toParams) M (icomp w.hoist (icomp (turns n).choose (icomp (dest x k) w.key)))).choose
variable {M:z.intGrid}
theorem warp_val (k x i j) :
  w.warp M k x i j =
   tuneGrid z (w.hoist (tumbler (dest x k (w.key i)))) M i j:=by
 rw[tuneGrid_val]
 simpa only [warp,icomp_apply,tumbler] using! (byRows (z:=z.toParams) M (icomp w.hoist (icomp (turns n).choose (icomp (dest x k) w.key)))).choose_spec i j
theorem warp_price (a:p.Affordable M) (k x):p.Affordable (w.warp M k x):=by
 have r: ∀ i,∃ N,p.Affordable N ∧ ∀ j,w.warp M k x i j=N i j:=
  fun _=>⟨_,a.tune _,fun _=>w.warp_val ..⟩
 exact safeRows (z:=z.toParams) (p:=2*p.pay) r
theorem warp_last (x):w.warp M n x=tuneGrid z (w.hoist (tumbler x)) M:=
 z.grid_ext fun i j=>by rw[warp_val,dest_end]
def Cable (R:Dice n→Prop) (M:z.intGrid):=
 ∀ i j,M i j≠0→w.key i=w.key j∧i∈w.core∧j∈w.core∧R (w.key i)
variable {R:Dice n→Prop}
theorem warp_key (c:w.Cable R M) (k x i j) (e:w.warp M k x i j≠0) :
  w.key i=w.key j∧R (turn (dest x k (w.key i)) (w.key i)):=by
 rw[warp_val,tuneGrid_val] at e
 obtain ⟨q,h,g,l⟩:=c _ _ e
 rw[w.core_eq] at h g
 rw[w.key_eq _ _ h,tumbler_apply] at q l
 rw[w.key_eq _ _ g,tumbler_apply] at q
 exact ⟨(turn_inv _).injective q,l⟩
theorem warp_comm (c:w.Cable R M) (a:p.Affordable M)
   (s:IPred z.coords) (split: ∀ i j,w.key i=w.key j →(i∈s↔j∈s))
   (b k x) :
   p.digit b (w.warp M k x)*p.shade s=p.shade s*p.digit b (w.warp M k x):=by
 have q:=w.warp_price a k x
 rw[shade,p.digit_left (z.slat_thin _) q,p.digit_right q (z.slat_thin _)]
 refine congrArg _ (z.grid_ext fun i j => ?_)
 rw[z.slat_left,z.slat_right]
 by_cases e:w.warp M k x i j=0
 · simp [e]
 rw[split i j (w.warp_key c k x i j e).1]
theorem warp_match (c:w.Cable R M) (a:p.Affordable M)
  (s:IPred z.coords) (split: ∀ i j,w.key i=w.key j →(i∈s↔j∈s))
  (b k x y) (e: ∀ i,i∈s→dest x (k+1) (w.key i)=dest y k (w.key i)) :
  p.digit b (w.warp M (k+1) x)*p.shade s=p.digit b (w.warp M k y)*p.shade s:=by
 rw[w.warp_comm c a s split,w.warp_comm c a s split _ k]
 simp only [shade,p.digit_left (z.slat_thin _) (w.warp_price a _ _)]
 refine congrArg _ (z.grid_ext fun i j => ?_)
 rw[z.slat_left,z.slat_left]
 split
 next h=>rw[warp_val,warp_val,e i h]
 rfl
abbrev Win (A:Seed p n) (U:p.tape.Sub):=w.rig.Impression A.val U
variable [Testable (Dice n)] {A B:Seed p n} {U V:p.tape.Sub}
theorem carry (h:w.Win A U) (g:w.Win B V) (c:w.Cable R M)
   (e: ∀ x,R x→A.val.val x≤B.val.val x)
   (a:p.Affordable M) (b) :
   (p.digit b M).image U≤V:=by
 have t (k i j) (q:w.key i=w.key j):i∈w.tag k↔j∈w.tag k:=by
   rw[mem_tag,mem_tag,q]
 have m:=rowV w.key w.hoist M (p.legal_digit b)
 refine Rig.Impression.route h g _ (fun k=>⟨fun x=>p.digit b (w.warp M k x),m.app (legal_auto k)⟩)
   (legal_fun fun _ _ a=>plot_subtype_mk (m.map a))
   (fun k x=>w.warp_comm c a _ (t k) b k x)
   (fun k x=>w.warp_match c a _ (t k) b k x x fun i r=>dest_lo _ _ _ ((w.mem_tag ..).mp r))
   ?_ ?_ ?_
 · intro k x
   have d:=w.warp_match c a (otherSide (w.tag k))
     (fun i j q=>by simp only [other_mem,t k i j q])
     b k x (switch k x) (fun i r=>dest_hi _ _ _ (by rwa [other_mem,mem_tag] at r))
   rw[shade_other] at d
   exact d
 · intro x
   change p.digit b M*(w.belt (tumbler x)).hom=_*p.digit b (w.warp M n x)
   rw[warp_last]
   exact digit_tune a _ b
 · intro x
   change (p.digit b (w.warp M 0 x)).image _≤_
   by_cases good:R x
   · exact (A.property x _ (w.warp_price a _ _) (fun _ _ _=>rfl) b).trans (e x good)
   have v:w.warp M 0 x=0:=z.grid_ext fun i j=>by
     rw[z.intGrid_zero]
     by_contra q
     have r:=(w.warp_key c 0 x i j q).2
     rw[dest_zero,turn_assoc,turn_self,turn_comm,turn_blank] at r
     exact good r
   rw[v,digit_zero]
   refine Hom.image_le_iff.mpr fun _ _ => ?_
   simp
theorem button (h:w.Win A U):p.Buttoned w.key U:=
 w.solid.test fun _ a q=>w.carry h h (R:=fun _=>True)
  (fun i j n=>let ⟨v,g,r⟩:=q i j n; ⟨v,g,r,trivial⟩) (fun _ _=>le_rfl) a
open NSA.HFinset in
private theorem meetMask {I:NSA.Obj} [HFinite I] (s t:IPred I) :
  ∃ u:IPred I,∀ i,i∈u↔i∈s∧i∈t:=by
 refine ⟨pred (HFinset.filter s (HFinset.filter t (univ I))),fun i => ?_⟩
 rw[mem_pred,mem_filter,mem_filter,and_iff_right (mem_univ _),and_comm]
theorem shade_rel (h:w.Win A U) (g:w.Win B V) (s:IPred z.coords)
  (e: ∀ i,i∈s→i∈w.core→A.val.val (w.key i)≤B.val.val (w.key i)) :
  (p.shade s).image U≤V:=by
 obtain ⟨t,r⟩:=meetMask s w.core
 have v:p.shade s=p.shade t:=
  w.solid.shade_eq fun i q=>by simp [r,q]
 rw[v]
 refine w.carry h g (R:=fun x=>A.val.val x≤B.val.val x) ?_ (fun _ l=>l)
  (p.thin_affordable (z.slat_thin t)) false
 intro i j n
 rw[z.slat_val,r] at n
 split at n
 next q =>
  obtain ⟨rfl,a,b⟩:=q
  exact ⟨rfl,b,b,e _ a b⟩
 exact (n rfl).elim
end Wing
end OAI.NumberTheory.RankCircuits.Butterfly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Set Complex Moments Filter DirSeries
variable {K:Type*} [Field K] [NumberField K]
def Spectrum.signal (w:Spectrum K) (x:ℝ):=
 ((((x:ℂ)^w.z+(x:ℂ)^(1-w.z))-1)-x)/(2*w.z*(1-w.z))
def waves (K:Type*) [Field K] [NumberField K] (x:ℝ):=
 ∑' w:Spectrum K,w.signal x
lemma cpow_le {z:ℂ} (hz:0<z.re) {x:ℝ} (hx:x∈Moments.I) :
   ‖(x:ℂ)^z‖ ≤ 1:=by
 rcases hx.1.eq_or_lt with e | hp
 · have hn:z≠0:=by intro he; simp [he] at hz
   rw[← e,ofReal_zero,zero_cpow hn,norm_zero]
   exact zero_le_one
 rw[norm_cpow_eq_rpow_re_of_pos hp]
 exact Real.rpow_le_one hx.1 hx.2 hz.le
variable [IsGalois ℚ K]
namespace Spectrum
variable (w:Spectrum K)
lemma strip':0<(1-w.z).re:=by rw[sub_re,one_re]; exact sub_pos.mpr w.strip.2
lemma norm_signal {x:ℝ} (hx:x∈Moments.I): ‖w.signal x‖ ≤ 2*w.mass:=by
 rw[signal,mass,norm_div,norm_mul,norm_mul,norm_ofNat,mul_assoc,div_mul_eq_div_div_swap,
  ← mul_div_assoc]
 have hp:=norm_pos_iff.mpr w.ne
 have hq:=norm_pos_iff.mpr w.one_sub_ne
 have hj:=norm_sub_le (((x:ℂ)^w.z+(x:ℂ)^(1-w.z))-1) (x:ℂ)
 rw[norm_real,Real.norm_of_nonneg hx.1] at hj
 have hk:=norm_sub_le ((x:ℂ)^w.z+(x:ℂ)^(1-w.z)) 1
 rw[norm_one] at hk
 field_simp
 linarith only [cpow_le w.strip.1 hx,cpow_le w.strip' hx,hx.2,hj,hk,
  norm_add_le ((x:ℂ)^w.z) ((x:ℂ)^(1-w.z))]
lemma signal_moment (n:ℕ) :
  Moment n w.signal (-w.fraction (n+2)):=by
 have u:=(unit n).cast
 have v:=(linear n).cast
 push_cast at u v
 refine (((((Moments.cpow n w.strip.1).add (Moments.cpow n w.strip')).sub u).sub v).div _).reval ?_
 rw[fraction,show (n:ℂ)+w.z+1 = -(1-(n+2)-w.z) by ring,
  show (n:ℂ)+(1-w.z)+1=n+2-w.z by ring]
 have ha:1-((n:ℂ)+2)-w.z≠0:=by
  intro e; apply_fun Complex.re at e; simp at e; linarith only [e,w.strip.1,Nat.cast_nonneg (α:=ℝ) n]
 have hb:(n:ℂ)+2-w.z≠0:=by
  intro e; apply_fun Complex.re at e; simp at e; linarith only [e,w.strip.2,Nat.cast_nonneg (α:=ℝ) n]
 field_simp [w.ne,w.one_sub_ne]
 ring
end Spectrum
variable (K)
lemma waves_sum {x:ℝ} (hx:x∈Moments.I) :
  HasSum (fun w:Spectrum K ↦ w.signal x) (waves K x):=
 ((summable_mass K).mul_left 2 |>.of_norm_bounded (fun w ↦ w.norm_signal hx)).hasSum
lemma wave_moment (n:ℕ):Moment n (waves K) (-formGrad K (n+2)):=by
 have:=countable_spectrum K
 have hm:=Moment.tsum_both (fun w:Spectrum K ↦ w.signal_moment n)
  ((summable_mass K).mul_left 2) (by
   intro w x hx
   rw[RCLike.ofReal_eq_complex_ofReal,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hx.1]
   exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
    (w.norm_signal hx))
 refine hm.1.reval (tendsto_nhds_unique (hm.2.hasSum.comp (packet_top K)) ?_)
 simp only [Function.comp_def,Finset.sum_neg_distrib]
 exact (partial_limit K (by simp; linarith only [Nat.cast_nonneg (α:=ℝ) n])).neg
def ramps (x:ℝ):= ∑' q:PP,von K q*max (Real.exp (-q.y)-x) 0
omit [NumberField K] [IsGalois ℚ K] in
lemma ramps_cut (x t:ℝ) (hx:Real.exp (-t)≤x) :
  ramps K x = ∑ q∈through t,von K q*max (Real.exp (-q.y)-x) 0:=by
 refine tsum_eq_sum (fun q hq ↦ ?_)
 rw[mem_through,not_le] at hq
 rw[max_eq_right (sub_nonpos.mpr ((Real.exp_le_exp.mpr (neg_le_neg hq.le)).trans hx)),
  mul_zero]
private lemma bound {x c:ℝ} (hx:x∈Moments.I) (hc:0≤c)
   (n:ℕ) (hn:0<n) (m:ℝ) (hm:0≤ m) :
   ‖x^n*(m*max (c-x) 0)‖ ≤ m*c^2:=by
 by_cases h:x≤c
 · have hp:x^n≤x:=by
    cases n with
    | zero=>cases hn
    | succ n=>rw[pow_succ]; exact mul_le_of_le_one_left hx.1 (pow_le_one₀ hx.1 hx.2)
   rw[max_eq_left (sub_nonneg.mpr h),mul_left_comm,
    Real.norm_of_nonneg (mul_nonneg hm (mul_nonneg (pow_nonneg hx.1 _) (sub_nonneg.mpr h)))]
   apply mul_le_mul_of_nonneg_left _ hm
   rw[sq]
   exact mul_le_mul (hp.trans h) (sub_le_self c hx.1) (sub_nonneg.mpr h) hc
 rw[max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),mul_zero,mul_zero,norm_zero]
 exact mul_nonneg hm (sq_nonneg _)
lemma ramps_moment (n:ℕ) (hn:0<n) :
  Moment n (fun x ↦ (ramps K x:ℂ)) (pitch K (n+2)):=by
 have hc (q:PP):Real.exp (-q.y)∈Moments.I:=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr q.y_pos.le)⟩
 have hm:=Moment.tsum_both
  (fun q ↦ (ramp n (hc q)).smul (von K q)) (abs_von K (σ:=2) (by norm_num))
  (fun q x hx ↦ by
    rw[norm_real,Real.norm_of_nonneg (von_nonneg K q),
     show -2*q.y=(2:ℕ)* -q.y by push_cast; ring,Real.exp_nat_mul]
    exact bound hx (hc q).1 n hn _ (von_nonneg K q))
 refine hm.1.cast.reval ?_
 rw[pitch,total,Complex.ofReal_tsum]
 refine tsum_congr fun q ↦ ?_
 rw[term,← Real.exp_nat_mul]
 push_cast
 ring_nf
def offsetTerm:=d K/2*Real.eulerMascheroniConstant-C K
lemma explicit {x:ℝ} (hx:x∈Ioc 0 1) :
  waves K x=(( (1-x)*Real.log x+offsetTerm K*(1-x) +
   d K/2*arch (k K) x+ramps K x:ℝ):ℂ):=by
 refine moment_unique (g:=fun x ↦ (( (1-x)*Real.log x+offsetTerm K*(1-x) +
  d K/2*arch (k K) x+ramps K x:ℝ):ℂ)) ?_ hx
 intro j
 let n:=2*j+2
 have hn:0<n:=by omega
 refine ⟨_,wave_moment K n,?_⟩
 obtain ⟨m,hm⟩:k K∣n+2:=by rcases k_cases K with h|h<;>rw[h]<;>omega
 have h:=((((poleTerm n hn).add ((line n).smul (offsetTerm K))).cast.add
  ((arch_moment (k K) n m (by rcases k_cases K with h|h<;>omega) hm).smul
   ((d K:ℂ)/2))).add (ramps_moment K n hn))
 change Moment n _ _
 push_cast at h ⊢
 refine h.reval ?_
 rw[offsetTerm,formGrad]
 push_cast
 ring
end OAI.NumberTheory.RankCircuits.Zeta
end
end
section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y:Type} {W:Finset S→ℝ} {L:Layout S X} {M:Layout S Y}
 {w w':X→ℝ} {T:X→K}
open Filter
namespace OAI.NumberTheory.RankCircuits.ScoreSector
lemma soft_le_of_types [Fintype X] {d:ℝ} (hd:0≤d) (w:X→ℝ) {z:EReal}
  (h: ∀ (n:ℕ),0<n → ∀ (c:X→Fin (n+1)) (x:Fin n→X),wordType x=c →
   ↑(((∑ i,w (x i))+d*Real.log (Nat.card {y:Fin n→X // wordType y=c}))/n)≤z) :
  embedBot (soft d (fun x => ↑(w x)))≤z:=by
 cases he:soft d (fun x => ↑(w x)) with
 | bot=>exact bot_le
 | coe r =>
  rw[embedBot_coe]
  by_contra! hn
  obtain ⟨p,hp,hpr⟩:=EReal.exists_between_coe_real hn
  obtain ⟨q,hq,hqp⟩:=EReal.exists_between_coe_real hp
  obtain ⟨n,hn,hcost⟩:=((eventually_gt_atTop 0).and
   (eventually_log_types X hd (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hqp)))).exists
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have hi:(n:ℝ)*r≤(n:ℝ)*q+d*Real.log (Nat.card (X→Fin (n+1))):=by
   rw[← WithBot.coe_le_coe,← nsmul_eq_mul,WithBot.coe_nsmul,← he,
    nsmul_soft,soft_fiberwise _ wordType,WithBot.coe_add,
    Nat.card_eq_fintype_card]
   refine soft_le_add_log_card hd fun c => ?_
   let m:=Fintype.card {y:Fin n→X // wordType y=c}
   rw[← sub_add_cancel ((n:ℝ)*q) (d*Real.log m),WithBot.coe_add]
   refine soft_le_add_log_card hd fun x => ?_
   have hx:=EReal.coe_le_coe_iff.mp ((h n hn c x x.property).trans hq.le)
   rw[div_le_iff₀ hn',mul_comm q,Nat.card_eq_fintype_card] at hx
   rw[← WithBot.coe_sum,WithBot.coe_le_coe,le_sub_iff_add_le]
   exact hx
  have hc:=mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hpr) hn'
  linarith
end OAI.NumberTheory.RankCircuits.ScoreSector
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
variable [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
 [DecidableEq S] (a b:S)
open Trial
private abbrev wireTrial (a b:S) [Finite X] {n:ℕ} [NeZero n] (c:X→Fin (n+1)) :
  Trial (Layout.wire a b X) where
 I:=Fin n
 A:= {x // wordType x=c} × {x // wordType x=c}
 M:=Layout.wire a b _
 word p i:=(p.1.val i,p.2.val i)
 loc i _ _ _ h:=
  ⟨fun e=>congrArg (fun x=>x.val i) (h.1 e),fun e=>congrArg (fun x=>x.val i) (h.2 e)⟩
lemma sector_wire [Fintype X] (w:X→ℝ) :
   P.sector (Layout.wire a b X) (fun p=>w p.1) (wire X K) =
     embedBot (soft (W {a,b}) (fun x => ↑(w x))):=by
 have hs:({a,b}:Finset S).Nonempty:=by simp
 apply le_antisymm
 · have hw:(Layout.wire a b X).IsScore (fun p=>w p.1):=
     (Layout.isScore_atom a w).pull (Layout.local_fst _ _)
   rw[show wire X K = ∑ x,fun p=>if p=(x,x) then 1 else 0 by
     funext ⟨x,y⟩; simp [wire,ite_and,eq_comm]]
   refine P.sector_sum_le_soft hs ?_ hw (fun x => ?_)
   · exact (Layout.supp_prod _ _).trans (Set.union_subset
       ((Layout.supp_atom _ _).trans (by simp))
       ((Layout.supp_atom _ _).trans (by simp)))
   · rw[P.sector_delta hw,embedBot_coe]
 · refine soft_le_of_types (P.width_nonneg _ hs) _ fun n hn c x hx => ?_
   have:NeZero n:=⟨hn.ne'⟩
   let A:= {y:Fin n→X // wordType y=c}
   let z:A:=⟨x,hx⟩
   have:Nonempty A:=⟨z⟩
   let t:=wireTrial a b c
   have ht:t.Flat (fun p=>w p.1):=fun u v=>by
     obtain ⟨σ,hσ⟩:=perm_of_wordType_eq (u.1.property.trans v.1.property.symm)
     exact Fintype.sum_equiv σ _ _ fun i=>congrArg w (hσ i).symm
   have he:t.read (wire X K)=wire A K:=by
     funext ⟨u,v⟩
     change (∏ i,wire X K (u.val i,v.val i))=_
     by_cases e:u=v
     · subst v
       simp [wire]
     obtain ⟨i,hi⟩:=Function.ne_iff.mp (fun h=>e (Subtype.ext h))
     simp only [wire,ite_eq_right e]
     exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
   have hz:t.read (wire X K) (z,z)≠0:=by rw[he]; simp [wire]
   have hp:P.real t.M (t.read (wire X K))=W {a,b}*Real.log (Nat.card A):=by
     rw[← WithBot.coe_eq_coe,← P.val_eq_real _ (fun e=>hz (congrFun e _)),he]
     exact P.val_wire a b A
   have hl:=P.payoff_le_sector ht hz
   rw[payoff,hp,add_comm,show t.len=n from Fintype.card_fin n] at hl
   exact hl
set_option maxHeartbeats 800000 in
lemma sector_wire_iSup (w:X→ℝ) :
   P.sector (Layout.wire a b X) (fun p=>w p.1) (wire X K) =
     ⨆ s:Finset X,embedBot (soft (W {a,b}) (fun x:s => ↑(w x))):=by
 let f (s:Finset X) (p: ↥s × ↥s):X×X:=(p.1,p.2)
 have hf (s:Finset X):(Layout.wire a b s).Local (Layout.wire a b X) (f s):=
   fun _ _ _ h=>⟨fun e=>congrArg Subtype.val (h.1 e),fun e=>congrArg Subtype.val (h.2 e)⟩
 have he (s:Finset X):(fun p=>wire X K (f s p))=wire s K:=by
   funext p; simp [wire,f]
 apply le_antisymm
 · refine P.sector_le_of_cofinal fun t ht _ => ?_
   let s:=((ht.image Prod.fst).union (ht.image Prod.snd)).toFinset
   refine ⟨_,_,_,hf s,?_,le_iSup_of_le s ?_⟩
   · intro p hp
     exact ⟨(⟨p.1,Set.Finite.mem_toFinset _ |>.mpr (.inl ⟨p,hp,rfl⟩)⟩,
      ⟨p.2,Set.Finite.mem_toFinset _ |>.mpr (.inr ⟨p,hp,rfl⟩)⟩),rfl⟩
   · rw[he]
     exact (P.sector_wire a b (fun x:s=>w x)).le
 · refine iSup_le fun s => ?_
   rw[← P.sector_wire a b (fun x:s=>w x),← he]
   exact P.sector_pull_le (fun p=>w p.1) _ (hf s)
lemma sector_wire_zero (w:X→ℝ) (hd:W {a,b}=0) :
   P.sector (Layout.wire a b X) (fun p=>w p.1) (wire X K) = ⨆ x,(w x:EReal):=by
 apply le_antisymm
 · rw[sector_wire_iSup,hd]
   refine iSup_le fun s => ?_
   by_contra! h
   obtain ⟨y,hy,hy'⟩:=EReal.exists_between_coe_real h
   apply hy'.not_ge
   rw[← embedBot_coe,embedBot_le,soft_zero]
   exact Finset.sup_le fun x _ =>
    WithBot.coe_le_coe.mpr (EReal.coe_le_coe_iff.mp ((le_iSup (fun x=>(w x:EReal)) x).trans hy.le))
 · refine iSup_le fun x => ?_
   simpa [wire] using P.entry_le_sector (Layout.wire a b X) (fun p=>w p.1)
    (T:=wire X K) (x:=(x,x)) (by simp [wire])
lemma sector_wire_le_iff (w:X→ℝ) (hd:0<W {a,b}) (y:ℝ) :
  P.sector (Layout.wire a b X) (fun p=>w p.1) (wire X K)≤y ↔
   ∀ s:Finset X,∑ x∈s,Real.exp (w x/W {a,b})≤Real.exp (y/W {a,b}):=by
 rw[sector_wire_iSup,iSup_le_iff]
 refine forall_congr' fun s => ?_
 rw[← embedBot_coe,embedBot_le,← scaleBot_le_scaleBot (inv_pos.mpr hd),
  ← expBot_le_expBot,expBot_soft hd.ne']
 simp only [scaleBot_coe,expBot_coe,div_eq_inv_mul]
 rw[Finset.sum_coe_sort s (fun x=>Real.exp ((W {a,b})⁻¹*w x))]
lemma sector_wire_log (hd:0<W {a,b}) {r:ℝ} (hr:0<r)
   (h:HasSum (fun x=>Real.exp (w x/W {a,b})) r) :
   P.sector (Layout.wire a b X) (fun p=>w p.1) (wire X K) = ↑(W {a,b}*Real.log r):=by
 apply le_antisymm
 · rw[P.sector_wire_le_iff a b _ hd,mul_div_cancel_left₀ _ hd.ne',Real.exp_log hr]
   exact fun s=>sum_le_hasSum s (fun _ _=>(Real.exp_pos _).le) h
 · by_contra! hn
   obtain ⟨y,hy,hy'⟩:=EReal.exists_between_coe_real hn
   have hub:=(P.sector_wire_le_iff a b w hd y).mp hy.le
   have hir:=le_of_tendsto h (Eventually.of_forall hub)
   rw[← Real.log_le_iff_le_exp hr,le_div_iff₀ hd,mul_comm] at hir
   exact hy'.not_ge (EReal.coe_le_coe_iff.mpr hir)
lemma sector_wire_geometric {c:ℝ} (hc:0<c) :
   P.sector (Layout.wire a b ℕ) (fun p => -c*p.1) (wire ℕ K) =
     ↑(W {a,b} * -Real.log (1-Real.exp (-c/W {a,b}))):=by
 rcases (P.width_nonneg {a,b} (by simp)).eq_or_lt with he | hd
 · rw[P.sector_wire_zero a b (fun x:ℕ => -c*x) he.symm,← he,zero_mul]
   apply le_antisymm
   · exact iSup_le fun x=>EReal.coe_le_coe_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _))
   · exact le_iSup_of_le 0 (by simp)
 · have he:Real.exp (-c/W {a,b})<1:=
     Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hd)
   rw[← Real.log_inv]
   refine P.sector_wire_log a b (w:=fun x:ℕ => -c*x) hd
     (inv_pos.mpr (sub_pos.mpr he)) ?_
   refine (hasSum_geometric_of_lt_one (Real.exp_pos _).le he).congr_fun fun x => ?_
   rw[← Real.exp_nat_mul,mul_comm (-c),← mul_div_assoc]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
structure Rig (P:Setup F S) (A I V:Type) where
 β:Type
 y:Desk P β
 Y:β→A
 M:Type
 mail:β→M
 ticket:Ticket F β
 postage:ℝ
 sensor:I→β→V
 refundable:Refundable P mail ticket postage
 clears {γ:Type} (z:Desk P γ) (p:γ→β) :
  y.Carries id z p→z.Vanish (mail ∘ p) →
  (∀ i,z.Vanish (sensor i ∘ p))→z.Vanish p
variable {I V:Type} [Fintype I]
def Rig.test (g:Rig P A I V) (D:ℝ) (d:I→ℝ):Exact g.β:=
 Test.exact D g.mail + ∑ i,Test.exact (d i) (g.sensor i)
structure Rig.Standby (g:Rig P A I V) (z:Desk P γ) (p:γ→ g.β):Prop where
 holds:Holds g.y z p
 gone:z.Vanish (g.mail ∘ p)
variable [Laws P] [AddCommGroup A]
structure Swap (x:Desk P α) (X:α→A) (g:Rig P A I V) where
 sum:Reveal (x.pair g.y) (join X g.Y)
 note:Receipt sum.k (g.mail ∘ Prod.snd) (prior g.ticket Prod.snd) g.postage
 tape:Tape note.k Finset.univ (fun i=>g.sensor i ∘ Prod.snd)
 inj:Function.Injective X
namespace Swap
variable {x:Desk P α} {X:α→A} {g:Rig P A I V}
variable (s:Swap x X g)
abbrev shot:=s.tape.atIndex
theorem make (x:Desk P α) (j:Function.Injective X) (g:Rig P A I V) :
  Nonempty (Swap x X g):=by
 let r:=(x.pair g.y).reveal (join X g.Y)
 obtain ⟨t⟩:=g.refundable r.k Prod.snd
 obtain ⟨u⟩:=Tape.make t.k Finset.univ (fun i=>g.sensor i ∘ Prod.snd)
 exact ⟨r,t,u,j⟩
theorem receipt:Holds g.y s.sum.k Prod.snd:=
 (Holds.snd x g.y).comp s.sum.holds
theorem standby (i):g.Standby (s.shot i).pre Prod.snd:=
 ⟨s.receipt.comp (s.note.holds.comp (s.tape.step i)),(s.tape.step i).gone s.note.gone⟩
theorem stopped:s.tape.k.e=0:=by
 have q:=s.note.holds.comp s.tape.holds
 have e:s.tape.k.Vanish Prod.snd:=
  g.clears _ _ (s.receipt.comp q).carry (s.tape.holds.gone s.note.gone)
   (fun i=>s.tape.gone i (Finset.mem_univ _))
 have j:s.tape.k.Vanish (join X g.Y):=q.gone s.sum.kernel.vanish
 apply Desk.Vanish.e_zero
 apply (e.prod j).entails
 rintro ⟨a,b⟩ ⟨c,d⟩ h
 simp only [join,Prod.mk.injEq] at h
 obtain ⟨rfl,h⟩:=h
 obtain rfl:=s.inj (add_right_cancel h)
 rfl
theorem mail_cap:s.note.income≤g.y.H g.mail:=
 s.note.cap.trans (s.receipt.bound _)
theorem total :
  combine x X g.y g.Y+s.note.income + ∑ i,(s.shot i).e=x.e+g.y.e:=by
 rw[←Desk.e_pair,add_assoc,add_comm s.note.income]
 have h:=s.tape.income
 rw[s.stopped,zero_add] at h
 rw[show ∑ i,(s.shot i).e=s.note.k.e from h,s.note.balance,s.sum.kernel.e]
 unfold combine
 ring
theorem expense :
  s.sum.r+g.postage*s.note.income + ∑ i,(s.shot i).r ≤
   x.ht+g.y.liquid g.ticket:=by
 let t:=prior g.ticket (Prod.snd (α:=α))
 have cap:(x.pair g.y).liquid t≤x.ht+g.y.liquid g.ticket:=by
  simpa using! x.liquid_pair g.y 0 g.ticket
 have h:s.note.k.ht+g.postage*s.note.income≤ s.sum.k.liquid t:=
  s.note.refund
 unfold shot
 linarith only [cap,s.sum.kernel.liquid' t,h,s.tape.cost,s.tape.k.ht_nonneg]
theorem paid {D h:ℝ} {d:I→ℝ} (m:0≤h) (p:0≤D) (u: ∀ i,0≤d i) :
  h*combine x X g.y g.Y+D*s.note.income + ∑ i,d i*(s.shot i).e ≤
  cold (x.pair g.y) ((g.test D d).pull Prod.snd+Test.exact h (join X g.Y)):=by
 rw[add_assoc]
 apply le_trans _ (s.sum.kernel.subgradient _ m _)
 apply add_le_add le_rfl
 rw[Rig.test,Test.add_pull,Test.sum_pull]
 simp_rw [Test.exact_pull]
 rw[add_comm (Test.exact ..),add_comm (D*_)]
 apply le_trans _ (s.note.paid _ _ p)
 apply add_le_add_left
 simpa only [cold_zero,zero_add] using s.tape.paid 0 d u
theorem warm {D h:ℝ} {d:I→ℝ} (m:0≤h) (p:0≤D) (u: ∀ i,0≤d i)
  (free:Encoder.Free g.y (g.test D d) g.Y h) :
  h*combine x X g.y g.Y+D*s.note.income + ∑ i,d i*(s.shot i).e ≤
  cold g.y (g.test D d)+h*x.e:=by
 let b:=((g.test D d).pull Prod.snd:Exact (α×g.β))
 let t:=b+Test.exact h (X ∘ Prod.fst)
 have ub:cold (x.pair g.y) t≤cold g.y (g.test D d)+h*x.e:=by
  rw[←cold_snd x g.y,←x.H_inj s.inj,←x.H_fst g.y X]
  exact cold_add _ _ m _
 apply (s.paid m p u).trans
 apply le_trans _ ub
 apply le_trans _ (free _ _ (x.carry_snd _) t Test.fst_le)
 refine cold_mono _ (Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le,Test.exact_le.mpr ?_⟩)
 intro a b agree
 exact congrArg₂ (· + ·) (agree.eq (Test.snd_le.trans Test.fst_le)) (agree.eq Test.snd_le)
end Swap
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
open scoped Classical
variable {z:Station} {p:z.Scope} {n:(NSA.fixed ℕ)}
theorem follow_image {G:Scale} {kx:Sig G} {C:HX G kx} {X:C.Obj} {m:(NSA.fixed ℕ)}
  (hm:G.Mod m) (A:(NSA.fixed ℕ)→X.Aut) (V:(NSA.fixed ℕ)→X.Sub)
  (zero:A 0=1)
  (step: ∀ j< m,∃ g:X.Aut,A (j+1)=g*A j∧g.image (V j)≤V (j+1))
  (l:Legal A:=by first | assumption | exact legal_fun fun _ _ h=>(legal_tint _).map ((legal_ieval_const _).map h))
  (r:Legal V:=by first | assumption | exact legal_fun fun _ _ _=>(legal_auto _).plot) :
  (A m).image (V 0)≤V m:=by
 have e:=Legal.descend (f:=fun j=>((A j).image (V 0)).leak (V j)) (by
  refine legal_fun fun Z _ h=>?_
  have x:=(legal_auto X).plot (I:=Z)
  have f:=((Iso.legal_hom.map x).app x).app (l.map h)
  exact ((Sub.legal_leak.map x).app ((((Hom.legal_image.map x).app x).app f).app (legal_auto (V 0)).plot)).app (r.map h)) hm fun j h=>by
  obtain ⟨g,a,b⟩:=step j h
  rw[a,Iso.image_mul]
  exact (Sub.leak_anti_right _ b).trans_eq (g.leak_image ..)
 rw[zero,Iso.image_one,Sub.leak_self] at e
 exact Sub.leak_eq_zero.mp (le_antisymm e (Sub.leak_nonneg ..))
namespace Wing
structure Press (w:Wing p n) where
 cut:Seed p n→p.tape.Sub
 legal_cut:Legal cut
 win A:w.Win A (cut A)
open NSA.Transfer.Prog in
private theorem invGo {I:NSA.Obj}:Legal (fun (b:HPerm I) (i:I)=>b⁻¹ i):=by
 refine legal_fun fun _ _ h=>plot_fun fun _ r _ k=>?_
 have t:=h.reindex r
 have u:Legal (fun b:HPerm I=>b⁻¹):=by
  refine legal_fun fun _ _ e=>?_
  refine plot_read _ _ _ ?_
  repeat' first | assumption | exact (legal_auto _).plot | refine plot_push _ _ ?_ ?_
 have p:=u.map t
 refine plot_read _ _ _ ?_
 repeat' first | assumption | exact (legal_auto _).plot | refine plot_push _ _ ?_ ?_
def arrange (A:Seed p n) (β:HPerm (Dice n)):Seed p n:=
 ⟨⟨fun x=>A.val.val (β⁻¹ x),legal_fun fun _ _ h=>A.val.property.map ((invGo.app (legal_auto β)).map h)⟩,fun _=>A.property _⟩
theorem legal_arrange:Legal (arrange (p:=p) (n:=n)):=by
 refine legal_fun fun _ F h=>plot_fun fun _ r b k=>?_
 change Plot (fun i x=>(F (ieval r i)).val.val ((b i)⁻¹ x))
 refine plot_fun fun _ q _ l=>((plot_val (plot_val h)).reindex r |>.reindex q).app ?_
 exact (invGo.map (k.reindex q)).app l
@[simp] theorem arrange_one (A:Seed p n):arrange A 1=A:=
 Subtype.ext (Swatch.ext fun _=>by simp [arrange])
variable (w:Wing p n) [Testable (Dice n)]
private theorem segment {A B:Seed p n} {U V}
  (a:w.Win A U) (b:w.Win B V)
  (β:HPerm (Dice n)) (e: ∀ y,A.val.val y≤B.val.val (β y))
  (x:Dice n) (t:IPred z.coords)
  (pat: ∀ i,i∈t→β (w.key i)=turn x (w.key i)) :
  (w.belt β).image ((p.shade t).image U)≤V:=by
 rw[belt,w.solid.slice _ (w.hoist (tumbler x)) t (fun i g r =>
  w.key_local _ _ _ r (by rw[pat i g,tumbler_apply]))]
 let T:=w.belt (tumbler x)
 have tt:T*T=1:=by
  change w.rig.xorLane x*w.rig.xorLane x=_
  rw[← w.rig.xor_mul,turn_self,Rig.xor_blank]
 have c:w.Win ⟨B.val.roll (turn x),fun _=>B.property _⟩ (T.image V):=
  Rig.Impression.turn_roll b x
 have d:=w.shade_rel a c t fun i g _=>by
  change _≤B.val.val (turn x (w.key i))
  rw[← pat i g]
  exact e _
 calc
  _≤T.image (T.image V):=T.hom.image_mono d
  _=V:=by rw[← Iso.image_mul,tt,Iso.image_one]
private theorem layer {A B:Seed p n} {U V} (a:w.Win A U) (b:w.Win B V)
  (β:HPerm (Dice n)) (e: ∀ y,A.val.val y≤B.val.val (β y))
  (x:Dice n) (pat: ∀ y,β y=y∨β y=turn x y) :
  (w.belt β).image U≤V:=by
 obtain ⟨f,hf⟩:=Pier.locInt β
 obtain ⟨t,h⟩:=Pier.sameAt (icomp f w.key) w.key
 have q (i):i∈t↔β (w.key i)=w.key i:=by rw[h,icomp_apply,congrFun hf (w.key i)]
 refine split_test t (w.segment a b β e blank t fun i g=>by rw[turn_blank]; exact (q i).mp g)
  (w.segment a b β e x _ fun i g=>(pat _).resolve_left (by rwa [other_mem,q] at g))
namespace Press
variable {w} (P:Press w)
theorem route_le (A:Seed p n) (β:HPerm (Dice n)) :
  (w.belt β).image (P.cut A)≤P.cut (arrange A β):=by
 obtain ⟨s,a,b,h⟩: ∃ s:(NSA.Arr ((NSA.fixed ℕ)) (HPerm (Dice n))),s 0=1∧s (2*n)=β ∧
   ∀ j<2*n,∃ γ:HPerm (Dice n),(∃ x,∀ y,γ y=y∨γ y=turn x y)∧s (j+1)=γ*s j:=by
  exact Dice.routePath β fun m p=>Benes.path m le_rfl p (fun _ i g=>(i.isLt.not_ge g).elim)
 have g:=follow_image (m:=2*n)
  (l:=legal_fun fun _ _ h=>w.legal_belt.map ((legal_ieval_const s).map h))
  (r:=legal_fun fun _ _ h=>P.legal_cut.map (((legal_arrange (p:=p)).app (legal_auto A)).map ((legal_ieval_const s).map h))) (by
   rw[show ((2*n:(NSA.fixed ℕ)):(NSA.fixed ℝ))=2*n by rw[hnatCast_mul,hnatCast_ofNat]]
   exact (show z.G.Mod 2 by simpa only [one_add_one_eq_two] using z.G.mod_one.add z.G.mod_one).mul w.short)
  (fun j=>w.belt (s j)) (fun j=>P.cut (arrange A (s j)))
  (by rw[a,belt_one]) fun j l=>by
   obtain ⟨γ,⟨x,t⟩,r⟩:=h j l
   refine ⟨w.belt γ,by rw[r,belt_mul],w.layer (P.win _) (P.win _) γ (fun y => ?_) x t⟩
   rw[r]; simp [arrange]
 rwa [a,arrange_one,b] at g
theorem transport {A B:Seed p n} (β:HPerm (Dice n))
  (e: ∀ y,A.val.val y=B.val.val (β y)) :
  (w.belt β).image (P.cut A)=P.cut B:=by
 have g:=P.route_le A β
 have r:=P.route_le B β⁻¹
 rw[show arrange A β=B from Subtype.ext (Swatch.ext fun i=>by simp [arrange,e])] at g
 rw[show arrange B β⁻¹=A from Subtype.ext (Swatch.ext fun i=>by simp [arrange,e])] at r
 have v:=(w.belt β).hom.image_mono r
 rw[← Iso.image_mul,← belt_mul,mul_inv_cancel,belt_one,Iso.image_one] at v
 exact le_antisymm g v
end Press
end Wing
end OAI.NumberTheory.RankCircuits.Butterfly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
open Butterfly ScaleSeq
theorem dice_card:hcard (Dice addrBits)=addrPow:=Dice.card _
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel Filter
private theorem fromReal {x y:fixed ℕ} (h:(x:fixed ℝ)≤y):x≤y:=by
 exact hnatCast_le.mp h
private theorem subcard {D A:NSA.Obj.{0}} [HFinite D] [Nonempty D] (e:hcard D≤hcard A):
 ∃ (f:Arr D A) (g:Arr A D),∀ x,g (f x)=x:=by
 obtain ⟨j,U,d⟩:=exists_rep_hy D
 obtain ⟨r,V,a⟩:=(rep_std j Type).exists_rep A
 have u:=d.reidx r
 have v:=(rep_truth (Lift.rep_map₂ (fun x y:ℕ=>x≤y) (rep_hcard u) (rep_hcard a))).mp e
 have w:=(rep_finite u).mp (Fact.out (p:=IsHFinite D))
 have n:=(tr_nonempty _ _ u).mp (by assumption)
 refine (tr_ex _ _ _ (fun i f=>∃ (g:V i→U (r i)),∀ x,g (f x)=x) (rep_arr u a) ?_).mpr ?_
 · intro f q F h
   refine tr_ex _ _ _ _ ((rep_arr a u).reidx q) ?_
   intro g t G k
   have x:=(u.reidx q).reidx t
   have y:=(a.reidx q).reidx t
   refine tr_all _ _ _ _ x ?_
   intro z l Z m
   have b:=rep_ieval (x.reidx l) (y.reidx l) ((h.reidx t).reidx l) m
   exact (rep_ieval (y.reidx l) (x.reidx l) (k.reidx l) b).eq_iff m
 · filter_upwards [v,w,n] with i h g t
   have:Finite (V i):=Nat.finite_of_card_ne_zero (Ne.symm (ne_of_lt (Nat.card_pos.trans_le h)))
   let :=Fintype.ofFinite (U (r i))
   let :=Fintype.ofFinite (V i)
   simp only [Nat.card_eq_fintype_card] at h
   obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le h
   exact ⟨f,Function.invFun f,Function.leftInverse_invFun f.injective⟩
private theorem gapMod {i j:ℕ} (h:i<j):(SlackS i).Mod (SlackN j):=
 (Grow.base_of_le ((Grow.trans_much (Grow.base_of_le le_rfl) (Slack_gap h)).abs_lt.le)).change (SlackS_cmp i).2
private theorem portBound {x y g:Hy ℝ} (p:0≤x) (l:x≤y):Grow g x y:=
 Grow.of_abs_le (by rw[abs_of_nonneg p,abs_of_nonneg (p.trans l)];exact l)
private theorem cBase (i:ℕ):Grow (Cloud i) (SlackS 600000000).v 1:=by
 have a:=Slack_growth 600000000
 have b:Grow (Q 510000000) (Slack 600000000) 1:=
  Grow.base_of_le (by rw[←a.2.2.2,abs_of_pos a.1,abs_of_pos (Slack_positive _)];exact a.2.2.1)
 exact ((SlackS_cmp _).1.change b).change (Grow.base_of_le
  ((Grow.trans_much (Grow.base_of_le le_rfl) (Q_Cloud_gap _ i)).abs_lt.le))
private theorem viaGap {x y g:Hy ℝ} (h:Much g x y):Much g (x/y) 1:=by
 intro e
 have k:=e.mul (Grow.refl y)
 rw[one_mul,div_mul_cancel₀ _ h.nonzero] at k
 exact h k
set_option maxHeartbeats 1200000 in
private theorem portBounds {A P B F S:Hy ℝ}
 (e:P≤A∧A≤P+B*F) (p:Cloud 649999998≤P∧P≤Cloud 649999997)
 (b:1≤B∧B≤Cloud 680000000) (f:1≤F∧F≤Cloud 680000000)
 (h:Cloud 649999996-1<S):
 AlmostEq (SlackS 600000000).v (P/A) 1∧Much (SlackS 600000000).v A S:=by
 have l:=(Cloud_pos _).trans_le p.1
 have a:=l.trans_le e.1
 have m:Grow (Cloud 680000000) (A-P) 1:=by
  refine (portBound (sub_nonneg.mpr e.1) (sub_le_iff_le_add'.mpr e.2)).trans ?_
  have v:Grow (Cloud 680000000) B 1:=Grow.base_of_le (by rw[abs_of_pos (by linarith [b.1]),abs_of_pos (Cloud_pos _)];exact b.2)
  have w:Grow (Cloud 680000000) F 1:=Grow.base_of_le (by rw[abs_of_pos (by linarith [f.1]),abs_of_pos (Cloud_pos _)];exact f.2)
  simpa only [one_mul] using v.mul w
 constructor
 · rw[←div_self a.ne',AlmostEq,←sub_div]
   refine viaGap (x:=P-A) (y:=A) (g:=(SlackS 600000000).v) ?_
   intro r
   exact Cloud_gap (show 649999998<680000000 by decide)
    ((portBound (Cloud_pos _).le (p.1.trans e.1)).trans ((Grow.change r (cBase 680000000)).trans ((Grow.of_abs_le (abs_sub_comm P A).le).trans m)))
 · have u:Grow (Cloud 649999997) P 1:=Grow.base_of_le (by rw[abs_of_pos l,abs_of_pos (Cloud_pos _)];exact p.2)
   have v:Grow (Cloud 649999997) A 1:=by
    rw[←sub_add_cancel A P]
    exact (m.change (Grow.base_of_le
     ((Grow.trans_much (Grow.base_of_le le_rfl) (Cloud_gap (show 649999997<680000000 by decide))).abs_lt.le))).add u
   intro r
   exact Cloud_gap (show 649999996<649999997 by decide)
    ((portBound (Cloud_pos _).le (sub_lt_iff_lt_add.mp h).le).trans
     (((r.change (cBase _)).trans v).add (Grow.refl 1)))
private theorem slackExp {i j:ℕ} (h:i<j):Slack j≤(SlackN i:Hy ℝ)*hlog 2:=by
 have b:Grow (Slack j) (Slack j) 1:=Grow.base_of_le le_rfl
 have v:=(le_abs_self _).trans_lt (((b.add b).trans_much (Slack_gap h)).abs_lt.trans_eq (abs_of_pos (Slack_positive _)))
 rw[SlackN_cast]
 linarith [mul_le_mul_of_nonneg_left hlog_two.1 (Slack_positive i).le]
private theorem portSmall {a:Hy ℝ} (p:0≤a) (u:a≤Cloud 649999997):Grow horizonH a 1:=
 Grow.base_of_le (by rw[abs_of_nonneg p,abs_of_pos horizon_inf.1];exact u.trans ((le_abs_self _).trans
  (((Grow.base_of_le le_rfl).trans_much (Cloud_below (i:=649999997) (by decide))).abs_lt.le.trans_eq (abs_of_pos horizon_inf.1))))
instance:Testable (Dice addrBits):=by rw[testable_iff_card,dice_card]; exact portSmall (trop_hnatCast _) addrPow_bounds.2
variable (z:Archive)
theorem addr_dense :
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.v) ((hcard (Dice addrBits):(NSA.fixed ℝ))/(hcard (Addr z.E):(NSA.fixed ℝ))) (1)):=by
 rw[dice_card]
 exact (portBounds (addrExact z.E) addrPow_bounds (active_card z.E) (arch_card z.E) scratchCopies_bounds.1).1
theorem marina_wide :
   hcard (Addr z.E)≤ scratchCopies ∧
   (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (z.main.G.v) ((hcard (Addr z.E):(NSA.fixed ℝ))/scratchCopies) (0)):=by
 have l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (z.main.G.v) ((hcard (Addr z.E):(NSA.fixed ℝ))) (scratchCopies)):=by
   exact (portBounds (addrExact z.E) addrPow_bounds (active_card z.E) (arch_card z.E) scratchCopies_bounds.1).2
 refine ⟨fromReal ?_,?_⟩
 · simpa only [abs_of_nonneg (trop_hnatCast _)] using (Much.abs_lt l).le
 · rw[OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq,sub_zero]
   exact viaGap l
private theorem toPowTwo (n:Hy ℕ):hexp ((n:Hy ℝ)*hlog 2)=((2^n:Hy ℕ):Hy ℝ):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy n
 apply ((Lift.rep_map Real.exp (pm (phnat (α:=ℝ) h) (Lift.rep_map Real.log (rep_std j (2:ℝ))))).eq_iff
  (phnat (α:=ℝ) (ppow (rep_std j (2:ℕ)) h))).mpr
 apply Eventually.of_forall
 intro i
 rw[Real.exp_nat_mul,Real.exp_log (by norm_num)]
 norm_cast
theorem marina_short :
  ∃ d:(NSA.fixed ℕ),z.main.G.Mod d∧scratchCopies≤2^d:=by
 refine ⟨SlackN 649999995,gapMod (show 600000000<649999995 by decide),?_⟩
 have a:Slack 649999996≤(SlackN 649999995:(NSA.fixed ℝ))*hlog 2:=slackExp (by decide)
 have b:(scratchCopies:(NSA.fixed ℝ))≤hexp (Slack 649999996):=scratchCopies_bounds.2
 apply fromReal
 rw[←toPowTwo]
 refine b.trans ?_
 obtain ⟨t,x,y,h,l⟩:=pair_rep_hy (Slack 649999996) ((SlackN 649999995:Hy ℝ)*hlog 2)
 exact (ple (Lift.rep_map Real.exp h) (Lift.rep_map Real.exp l)).mpr (((ple h l).mp a).mono fun _ q=>Real.exp_le_exp.mpr q)
theorem hasInclusion :
  ∃ (f:(NSA.Arr (Dice addrBits) (Addr z.E))) (g:(NSA.Arr (Addr z.E) (Dice addrBits))),
   ∀ x,g (f x)=x:=by
 have e:(hcard (Dice addrBits):(NSA.fixed ℝ))≤(hcard (Addr z.E):(NSA.fixed ℝ)):=by
  rw[dice_card]; exact (addrExact z.E).1
 exact subcard (fromReal e)
abbrev Outer:=(NSA.ProdObj (z.Spect) ((NSA.ProdObj (Radix) (Facade z.E))))
private def berthMap (V U B W S D:NSA.Obj.{0}):HEquiv (ProdObj (ProdObj V (ProdObj U (ProdObj (ProdObj B (ProdObj W S)) D))) B) (ProdObj (ProdObj U (ProdObj B W)) (ProdObj S (ProdObj V (ProdObj D B)))):=
 Prog.read ((_:((_:((_:((_:((_:((_:Unit)×Type))×Type))×Type))×Type))×Type))×Type) (fun ρ=>Equiv ((ρ.1.1.1.1.1.2×ρ.1.1.1.1.2×(ρ.1.1.1.2×ρ.1.1.2×ρ.1.2)×ρ.2)×ρ.1.1.1.2) ((ρ.1.1.1.1.2×ρ.1.1.1.2×ρ.1.1.2)×ρ.1.2×ρ.1.1.1.1.1.2×ρ.2×ρ.1.1.1.2)) (fun _=>⟨fun ((v,u,((b,w,s),d)),a)=>((u,b,w),s,v,d,a),fun ((u,b,w),s,v,d,a)=>((v,u,((b,w,s),d)),a),fun _=>rfl,fun _=>rfl⟩) (push _ (fun _=>Type) (fixed Type) (push _ (fun _=>Type) (fixed Type) (push _ (fun _=>Type) (fixed Type) (push _ (fun _=>Type) (fixed Type) (push _ (fun _=>Type) (fixed Type) (push _ (fun _=>Type) (fixed Type) empty V) U) B) W) S) D) _ (by
  obtain ⟨r0,_,h0⟩:=(rep_std .first Type).exists_rep V
  obtain ⟨r1,_,h1⟩:=(rep_std r0.stage Type).exists_rep U
  obtain ⟨r2,_,h2⟩:=(rep_std r1.stage Type).exists_rep B
  obtain ⟨r3,_,h3⟩:=(rep_std r2.stage Type).exists_rep W
  obtain ⟨r4,_,h4⟩:=(rep_std r3.stage Type).exists_rep S
  obtain ⟨r5,_,h5⟩:=(rep_std r4.stage Type).exists_rep D
  have a0:=(((((h0.reidx r1).reidx r2).reidx r3).reidx r4).reidx r5)
  have a1:=((((h1.reidx r2).reidx r3).reidx r4).reidx r5)
  have a2:=(((h2.reidx r3).reidx r4).reidx r5)
  have a3:=((h3.reidx r4).reidx r5)
  have a4:=(h4.reidx r5)
  have a5:=h5
  exact fits _ _ _ _ _ _ (zp (zp (zp (zp (zp (zp zm a0) a1) a2) a3) a4) a5) (rep_equiv (rep_prod (rep_prod a0 (rep_prod a1 (rep_prod (rep_prod a2 (rep_prod a3 a4)) a5))) a2) (rep_prod (rep_prod a1 (rep_prod a2 a3)) (rep_prod a4 (rep_prod a0 (rep_prod a5 a2))))))
def berth:HEquiv z.main.coords ((NSA.ProdObj (Addr z.E) ((NSA.ProdObj (Scratch) (z.Outer))))):=
 berthMap z.Spect (Active z.E) (Facade z.E) (Extra z.E) Scratch Radix
def marina:Pier z.main addrBits (Addr z.E) ((NSA.ProdObj (Scratch) (z.Outer))) where
 loc:=z.berth
 send:=z.hasInclusion.choose
 back:=z.hasInclusion.choose_spec.choose
 read_send:=z.hasInclusion.choose_spec.choose_spec
 short:=gapMod (show 600000000<649999997 by decide)
 dense:=z.addr_dense
end OAI.NumberTheory.RankCircuits.Archive
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Set Filter
variable {K:Type*} [Field K] [NumberField K]
def RH (K:Type*) [Field K] [NumberField K]:= ∀ w:Spectrum K,w.z.re=1/2
variable [IsGalois ℚ K]
lemma waves_cont:ContinuousOn (waves K) Moments.I:=by
 refine continuousOn_tsum ?_ ((summable_mass K).mul_left 2) (fun w _ hx ↦ w.norm_signal hx)
 intro w
 exact ((((Complex.continuous_ofReal_cpow_const w.strip.1).add
  (Complex.continuous_ofReal_cpow_const w.strip')).sub continuous_const |>.sub
  Complex.continuous_ofReal).div_const _).continuousOn
open Complex in
lemma phase_eq (z:ℂ) (t:ℝ) :
  (Real.exp t:ℂ)^z=exp (t*z):=by
 rw[cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
  ← ofReal_log (Real.exp_pos _).le,Real.log_exp]
open Real
lemma phase_mod {z:ℂ} (hp:0≤z.re) (hq:z.re≤1)
   (u:ℝ) (hu: |u| ≤ 1) :
   ‖Complex.exp (u*z)-1‖ ≤ 4*min 1 (|u| * ‖z‖):=by
 rw[← Real.norm_eq_abs,← Complex.norm_real,← norm_mul]
 set v:=(u:ℂ)*z
 rcases le_total ‖v‖ 1 with h | h
 · rw[min_eq_right h]
   linarith only [Complex.norm_exp_sub_one_le h,norm_nonneg v]
 · rw[min_eq_left h]
   apply (norm_sub_le ..).trans
   rw[Complex.norm_exp,norm_one]
   have hv:v.re≤1:=by
    rw[show v=(u:ℂ)*z by rfl,Complex.re_ofReal_mul]
    exact mul_le_one₀ (abs_le.mp hu).2 hp hq
   linarith only [exp_le_exp.mpr hv,exp_one_lt_d9]
lemma phase_sub (z:ℂ) (hp:0≤z.re) (hq:z.re≤1)
  (t u:ℝ) (hu: |u| ≤ 1) :
  ‖(exp (t+u):ℂ)^z-(exp t:ℂ)^z‖ ≤ exp (t*z.re)*(4*min 1 (|u| * ‖z‖)):=by
 rw[phase_eq,phase_eq,Complex.ofReal_add,add_mul,Complex.exp_add,
  ← mul_sub_one]
 rw[norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
 exact mul_le_mul_of_nonneg_left (phase_mod hp hq u hu) (exp_pos _).le
lemma signal_sub (rh:RH K) (w:Spectrum K) {t u:ℝ} (ht:t≤0) (hu: |u| ≤ 1) :
  ‖w.signal (exp (t+u))-w.signal (exp t)‖ ≤
   6*exp (t/2)*(w.mass*min 1 (|u| * w.h)):=by
 let r:=min 1 (|u| * w.h)
 have he (z:ℂ) (hp:1/2≤z.re) (hq:z.re≤1) (hz: ‖z‖ ≤ w.h) :
   ‖(exp (t+u):ℂ)^z-(exp t:ℂ)^z‖ ≤ exp (t/2)*(4*r):=by
  refine (phase_sub z (by linarith only [hp]) hq t u hu).trans ?_
  unfold r
  gcongr
  linarith only [mul_le_mul_of_nonpos_left hp ht]
 have h₁:=he w.z (rh w).ge w.strip.2.le (by unfold Spectrum.h; linarith)
 have h₂:=he (1-w.z) (by rw[Complex.sub_re,Complex.one_re,rh w]; norm_num)
  (by rw[Complex.sub_re,Complex.one_re,rh w]; norm_num)
  (by simpa [Spectrum.h] using norm_sub_le 1 w.z)
 have h₃:=he 1 (by norm_num) (by norm_num) (by simpa using w.h_one)
 simp only [Complex.cpow_one] at h₃
 rw[Spectrum.signal,Spectrum.signal,← sub_div,norm_div,
  sub_sub_sub_comm,sub_sub_sub_cancel_right,add_sub_add_comm,
  norm_mul,norm_mul,Complex.norm_ofNat]
 have hp:=norm_pos_iff.mpr w.ne
 have hq:=norm_pos_iff.mpr w.one_sub_ne
 refine (div_le_div_of_nonneg_right (le_trans (norm_sub_le ..)
  (add_le_add (le_trans (norm_add_le ..) (add_le_add h₁ h₂)) h₃)) (by positivity)).trans ?_
 apply le_of_eq
 unfold r Spectrum.mass
 field_simp
 ring
lemma waves_sub (rh:RH K) :
  ∃ C:ℝ,0<C ∧ ∀ (t u:ℝ),1≤t → |u| ≤ exp (-t/2) →
   ‖waves K (exp (-t+u))-waves K (exp (-t))‖ ≤ C*exp (-t)*(1+t)^2:=by
 obtain ⟨D,hD,h⟩:=weighted_mass K
 refine ⟨6*exp 1*D,by positivity,fun t u ht hu ↦ ?_⟩
 let a:=1/(1+t)
 have ht0:0<t:=zero_lt_one.trans_le ht
 have ha:0<a:=by unfold a; positivity
 have ha':a≤1:=div_le_one_of_le₀ (by linarith only [ht]) (by positivity)
 let r:=exp (-t/2)
 have hr:0<r:=exp_pos _
 have hr': |u| ≤ 1:=hu.trans (exp_le_one_iff.mpr (by linarith only [ht]))
 have hx (x:ℝ) (hp:0<x) :
   min 1 (|u| * x)≤r*exp 1*x^(1-a):=by
  calc
   _≤ min 1 (r*x):=by gcongr
   _≤(r*x)^(1-a):=by
    rcases le_total 1 (r*x) with hl | hl
    · exact le_trans (min_le_left ..) (one_le_rpow hl (sub_nonneg.mpr ha'))
    · exact le_trans (min_le_right ..) (self_le_rpow_of_le_one (by positivity) hl
       (sub_le_self _ ha.le))
   _≤_:=by
    rw[mul_rpow hr.le hp.le]
    gcongr
    unfold r
    rw[← exp_add,← exp_mul,exp_le_exp]
    have he:a*(1+t)=1:=div_mul_cancel₀ _ (by positivity:(1:ℝ)+t≠0)
    linarith only [he,ha]
 have hsum {v:ℝ} (hv:v≤0):=waves_sum K ⟨(exp_pos v).le,exp_le_one_iff.mpr hv⟩
 refine le_of_tendsto ((hsum (v:= -t+u) (by linarith only [ht,(abs_le.mp hr').2])).sub (hsum (v:= -t) (neg_nonpos.mpr ht0.le))).norm ?_
 filter_upwards with S
 apply le_trans (norm_sum_le ..)
 calc
  _ ≤ ∑ w∈S,(6*r*(r*exp 1))*(w.mass*w.h^(1-a)):=by
   refine Finset.sum_le_sum fun w _ ↦ (signal_sub rh w (neg_nonpos.mpr ht0.le) hr').trans ?_
   exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hx _ w.h_pos) w.mass_pos.le)
    (by positivity)).trans (le_of_eq (by unfold r; ring))
  _≤_:=by
   rw[← Finset.mul_sum]
   refine (mul_le_mul_of_nonneg_left (h a ha ha' S) (by positivity)).trans (le_of_eq ?_)
   rw[show exp (-t)=r*r by unfold r; rw[← exp_add,add_halves]]
   simp only [a,div_pow,one_pow,div_one,div_div_eq_mul_div]
   ring
end OAI.NumberTheory.RankCircuits.Zeta
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {I V:Type} [Fintype I]
structure Bid (g:Rig P A I V) (u w q D L E C:ℝ) where
 M:ℝ
 v:I→ℝ
 θ:ℝ
 p:I→ℝ
 r:I→ℝ
 units:0<u∧0<w∧0≤D∧0≤L
 postage:w*g.postage=u*θ
 spread:θ≤L
 prices (i):p i≤D
 mail:u*g.y.H g.mail≤M
 sensors (i:I) {γ:Type} {z:Desk P γ} {f:γ→ g.β} :
  g.Standby z f→u*z.H (g.sensor i ∘ f)≤v i
 entropy:M + ∑ i,v i≤u*g.y.e+E
 liquid:w*g.y.liquid g.ticket≤θ*M + ∑ i,(r i+p i*v i)+C
 free:q=D ∨
  let t:=g.test D (fun i=>D-p i)
  q≤D∧Encoder.Free g.y t g.Y (D-q) ∧
  u*cold g.y t≤D*M + ∑ i,(D-p i)*v i
namespace Bid
variable {g:Rig P A I V} {u w q D L E C:ℝ} (b:Bid g u w q D L E C)
def credit (i:I) {f:γ→ g.β} (t:Shot P (g.sensor i ∘ f)):=
 w*t.r-b.p i*(u*t.e)-b.r i+L*(b.v i-u*t.e)
def Settled:=
 ∀ (i:I) {γ:Type} (f:γ→ g.β) (t:Shot P (g.sensor i ∘ f)),
  g.Standby t.pre f→0≤b.credit i t
variable [Laws P] [AddCommGroup A] {x:Desk P α} {X:α→A}
 (s:Swap x X g)
def mailLoss:=b.M-u*s.note.income
def loss (i):=b.v i-u*(s.shot i).e
theorem mm:0≤b.mailLoss s:=
 sub_nonneg.mpr ((mul_le_mul_of_nonneg_left s.mail_cap b.units.1.le).trans b.mail)
theorem nn (i):0≤b.loss s i:=
 sub_nonneg.mpr (b.sensors i (s.standby i))
variable {Δ:ℝ} (h:u*combine x X g.y g.Y=u*x.e+Δ)
include h
theorem total:b.mailLoss s + ∑ i,b.loss s i≤Δ+E:=by
 unfold mailLoss loss
 rw[Finset.sum_sub_distrib,←Finset.mul_sum]
 linarith only [h,b.entropy,congrArg (u * ·) s.total]
theorem cap (i):b.loss s i≤Δ+E:=
 (Finset.single_le_sum (f:=b.loss s) (fun j _=>b.nn s j) (Finset.mem_univ i)).trans
  ((le_add_of_nonneg_left (b.mm s)).trans (b.total s h))
theorem recovered :
   (D-q)*Δ≤D*b.mailLoss s + ∑ i,(D-b.p i)*b.loss s i:=by
 have d:0≤D:=b.units.2.2.1
 have cheap (i):=sub_nonneg.mpr (b.prices i)
 rcases b.free with e | ⟨le,free,price⟩
 · rw[show D-q=0 from sub_eq_zero.mpr e.symm,zero_mul]
   exact add_nonneg (mul_nonneg d (b.mm s))
    (Finset.sum_nonneg fun i _=>mul_nonneg (cheap i) (b.nn s i))
 have paid:=mul_le_mul_of_nonneg_left (s.warm (sub_nonneg.mpr le) d cheap free) b.units.1.le
 have eq (i):(D-b.p i)*b.loss s i =
    (D-b.p i)*b.v i-u*((D-b.p i)*(s.shot i).e):=by
   unfold loss; ring
 unfold mailLoss
 simp_rw [eq,Finset.sum_sub_distrib,←Finset.mul_sum]
 linarith only [price,paid,congrArg ((D-q) * ·) h]
theorem recovery :
  ∑ i,b.p i*b.loss s i≤q*Δ+D*E:=by
 have r:=b.recovered s h
 simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at r
 linarith only [r,mul_le_mul_of_nonneg_left (b.total s h) b.units.2.2.1]
theorem payout :
  w*s.sum.r + ∑ i,b.credit i (s.shot i) ≤
   w*x.ht+C+q*Δ+D*E+L*(Δ+E):=by
 have eq (i):b.credit i (s.shot i) =
   w*(s.shot i).r-(b.r i+b.p i*b.v i)
    + b.p i*b.loss s i+L*b.loss s i:=by
  unfold credit loss; ring
 simp_rw [eq]
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
  ←Finset.mul_sum,←Finset.mul_sum]
 have sr:b.θ*b.mailLoss s+L * ∑ i,b.loss s i≤L*(Δ+E):=by
  linarith only [mul_le_mul_of_nonneg_right b.spread (b.mm s),
   mul_le_mul_of_nonneg_left (b.total s h) b.units.2.2.2]
 unfold mailLoss at sr
 linarith only [sr,b.recovery s h,b.liquid,mul_le_mul_of_nonneg_left s.expense b.units.2.1.le,
  congrArg (· * s.note.income) b.postage]
theorem payout_settled (ok:b.Settled) :
  w*s.sum.r≤w*x.ht+C+q*Δ+D*E+L*(Δ+E):=
 (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
  ok i _ (s.shot i) (s.standby i))).trans (b.payout s h)
end Bid
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable [Laws P]
variable {x:Desk P α} {y:Desk P β} {p:β→α} {loss:ℝ}
theorem full_signal {X:α→A}
  (test: ∀ z:Desk P α,x.Carries id z id→z.Vanish X→z.e=0) :
  x.H X=x.e:=by
 let r:=x.reveal X
 linarith only [test _ r.kernel.carry r.kernel.vanish,r.kernel.e]
theorem upgrade_holds (h:Encoder.Upgrade x y p loss):Holds x y p:=
 .of_dom h.carry h.dom
variable {I V:Type}
abbrev equip (h:Encoder.Upgrade x y p loss) (Y:β→A)
  {mail:α→B} {ticket:Ticket F α} {postage:ℝ}
  (r:Refundable P mail ticket postage)
  (sensor:I→α→V)
  (inj:Function.Injective fun a=>(mail a,fun i=>sensor i a)) :
  Rig P A I V where
 β:=β
 y:=y
 Y:=Y
 M:=B
 mail:=mail ∘ p
 ticket:=prior ticket p
 postage:=postage
 sensor i:=sensor i ∘ p
 refundable:=r.comp p
 clears z f carry m s:=by
  apply h.clear z f carry
  have k:z.Vanish (fun b i=>sensor i (p (f b))):=Desk.vanish_pi s
  exact (m.prod k).entails (fun _ _ e=>inj e)
theorem cold_cap [Fintype I] {D:ℝ} (hd:0≤D) {d:I→ℝ} (h: ∀ i,0≤d i)
  {u M:ℝ} (pos:0≤u)
  {mail:α→B} (m:u*x.H mail≤M)
  {v:I→ℝ} {X:I→α→V} (c: ∀ i,u*x.H (X i)≤v i)
  {t:Exact α}
  (e:t≤Test.exact D mail + ∑ i,Test.exact (d i) (X i)) :
  u*cold x t≤D*M + ∑ i,d i*v i:=by
 have i:=cold_add x 0 hd mail
 rw[zero_add,cold_zero,zero_add] at i
 refine (mul_le_mul_of_nonneg_left ((cold_mono x e).trans
  ((cold_sum _ _ _ h _).trans (add_le_add i le_rfl))) pos).trans ?_
 rw[mul_add,mul_left_comm,Finset.mul_sum]
 exact add_le_add (mul_le_mul_of_nonneg_left m hd) (Finset.sum_le_sum fun i _=>by
  rw[mul_left_comm]
  exact mul_le_mul_of_nonneg_left (c i) (h i))
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
open scoped Classical
variable {z:Station} {p:z.Scope} {n:(NSA.fixed ℕ)}
abbrev Inkpot (p:z.Scope) (A:NSA.Obj.{0}):=
 {F:Swatch A p.tape // ∀ x,p.Tight (F.val x)}
def Inkpot.flat (A:NSA.Obj.{0}) (U:p.tape.Sub) (h:p.Tight U):Inkpot p A:=
 ⟨Swatch.flat A U,fun _=>h⟩
namespace Pier
variable {A B:NSA.Obj.{0}} (r:Pier z n A B)
def castOff (F:Inkpot p A):Wing.Seed p n:=
 ⟨⟨fun x=>F.val.val (r.send x),legal_fun fun _ _ h=>F.val.property.map ((legal_ieval_const r.send).map h)⟩,fun _=>F.property _⟩
theorem legal_castOff:Legal (r.castOff (p:=p)) :=by
 refine legal_fun fun _ F h=>?_
 change Plot (fun i x=>(F i).val.val (r.send x))
 exact plot_fun fun _ a _ k=>((plot_val (plot_val h)).reindex a).app ((legal_ieval_const r.send).map k)
variable [HFinite A] [HFinite B]
abbrev Loom (p:z.Scope):=Wing.Press (r.wing p)
def pave (P:r.Loom p) (F:Inkpot p A):p.tape.Sub:=P.cut (r.castOff F)
theorem legal_pave (P:r.Loom p):Legal (r.pave P):=legal_fun fun _ _ h=>P.legal_cut.map (r.legal_castOff.map h)
variable [Testable (Dice n)] (P:r.Loom p)
theorem pave_flat (U) (h:p.Tight U) :
  r.pave P (Inkpot.flat A U h)=U:=
 Rig.Impression.unique (P.win _)
  (Rig.Impression.of_flat (fun _=>h.shade_le _) (fun _=>h.tint_fix _ (fun _=>rfl)))
section
variable [Nonempty A] [Testable A]
theorem pave_dim (F:Inkpot p A):(r.pave P F).dim=F.val.vol:=by
 rw[pave,Rig.Impression.dim (P.win _)]
 simp only [vol,castOff]
 exact ravg_sample r.send r.send_inj r.dense (f:=fun x=>(F.val.val x).dim) (legal_fun fun _ _ h=>(Sub.legal_dim.map (legal_auto p.tape).plot).app (F.val.property.map h))
theorem pave_leak (F H:Inkpot p A) :
  (r.pave P F).leak (r.pave P H)=F.val.loss H.val:=by
 unfold pave
 rw[Rig.Impression.leak (P.win _) (P.win _)]
 simp only [loss,castOff]
 exact ravg_sample r.send r.send_inj r.dense
  (f:=fun x=>(F.val.val x).leak (H.val.val x)) (legal_fun fun _ _ h=>((Sub.legal_leak.map (legal_auto p.tape).plot).app (F.val.property.map h)).app (H.val.property.map h))
end
theorem pave_addr (F:Inkpot p A):p.Buttoned r.addr (r.pave P F):=
 ((r.wing p).button (P.win (r.castOff F))).refineKey fun i j q=>by
  change r.code i=r.code j
  rw[code_read,code_read,q]
private theorem overlap {F H:Wing.Seed p n}
  {s} (g:p.Solid s) (e: ∀ i,i∈s→F.val.val (r.code i)=H.val.val (r.code i)) :
  P.cut F=P.cut H:=by
 have a:=(r.wing p).shade_rel (P.win F) (P.win H) s (fun i u _=>(e i u).le)
 have b:=(r.wing p).shade_rel (P.win H) (P.win F) s (fun i u _=>(e i u).ge)
 unfold Solid at g
 rw[g,← Iso.hom_one,Iso.image_one] at a b
 exact le_antisymm a b
theorem pave_boost {F H:Inkpot p A} (α:HPerm A)
  (c: ∀ x,F.val.val x=H.val.val (α x)) :
  (p.tint (r.boost α)).image (r.pave P F)=r.pave P H:=by
 obtain ⟨β,b⟩:=r.patch α
 obtain ⟨f,hf⟩:=locInt (r.boost α)
 let t:=icomp r.quay f
 have mt (i):i∈t↔r.boost α i∈r.quay:=by
  change Truth (ieval (icomp r.quay f) i)↔_
  rw[icomp_apply,congrFun hf i]
  rfl
 obtain ⟨u,mu⟩:=Wing.meetMask r.quay t
 have qu:=(r.solid p).inter ((r.solid p).pull (r.boost α) mt) mu
 have hit (i) (h:i∈u):α (r.send (r.code i))=r.send (β (r.code i)):=by
  obtain ⟨a,e⟩:=(mu i).mp h
  have g:=((r.quay_mem _).mp ((mt i).mp e)).symm
  rw[addr_boost,← (r.quay_mem i).mp a] at g
  rw[b _ _ g]; exact g
 have tintEq:p.tint (r.boost α)=(r.wing p).belt β:=by
  change _=p.tint (r.board β)
  refine qu.tint_eq fun i h=>r.ext_coord ?_ ?_
  · have a:=((mu i).mp h).1
    rw[addr_boost,r.board_addr β a,← hit i h,(r.quay_mem i).mp a]
  · rw[board_eq,guest_boost,guest_boost]
 let K:=Wing.arrange (r.castOff H) β⁻¹
 have reads (x):K.val.val x=H.val.val (r.send (β x)):=by
  change H.val.val (r.send (β⁻¹⁻¹ x))=_; rw[inv_inv]
 have e:r.pave P F=P.cut K:=
  r.overlap P qu (F:=r.castOff F) (fun i h=>by
    rw[reads,← hit i h,← c]; rfl)
 rw[tintEq,e]
 exact Wing.Press.transport P (B:=r.castOff H) β reads
end Pier
end OAI.NumberTheory.RankCircuits.Butterfly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open Square Station.Scope NSA Growth HX HX.Obj HX.Swatch Dice
open scoped Classical
variable {z:Station} {p:z.Scope} {n:(NSA.fixed ℕ)}
namespace Wing
variable [Testable (Dice n)] [z.C.FullStock]
theorem has_press (w:Wing p n):Nonempty (Press w):=by
 choose u h using fun A=>Rig.print_one (w.ink A)
 refine ⟨u,legal_fun fun I F l => ?_,h⟩
 have lf:=plot_iff_legal.mp l
 obtain ⟨v,m,g⟩:=w.rig.print_family (I:=I) (A:=fun i=>(F i).val) (plot_iff_legal.mp (plot_val l)) (fun i=>w.ink _)
 rw[show (fun i=>u (F i))=v from funext fun i=>(h _).unique (g i)]
 exact plot_iff_legal.mpr m
end Wing
end OAI.NumberTheory.RankCircuits.Butterfly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Zeta
open Filter Set DirSeries Real
open scoped Topology
variable (K:Type*) [Field K]
def psi (t:ℝ):= ∑ q∈through t,von K q
def err (t:ℝ):=ramps K (exp (-t))-t
lemma psi_nonneg (t):0≤psi K t:=
 Finset.sum_nonneg fun _ _ ↦ von_nonneg ..
lemma psi_mono:Monotone (psi K):=by
 intro t u h
 refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ von_nonneg ..)
 exact fun _ hq ↦ mem_through.mpr ((mem_through.mp hq).trans h)
lemma support (t u:ℝ) :
  exp (-t)*psi K t*(1-exp (-u))≤u+(err K (t+u)-err K t):=by
 let S:=through (max t (t+u))
 have hs:through t⊆S:=fun _ hq ↦ mem_through.mpr ((mem_through.mp hq).trans
  (le_max_left ..))
 have h :
   psi K t*(exp (-t)-exp (-(t+u)))+ramps K (exp (-t)) ≤
    ramps K (exp (-(t+u))):=by
  rw[psi,Finset.sum_mul,ramps_cut K _ t le_rfl,
   ramps_cut K _ (max t (t+u)) (by gcongr; exact le_max_right ..),
   ← Finset.sum_add_distrib]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦
   mul_nonneg (von_nonneg K q) (le_max_right ..)))
  refine Finset.sum_le_sum fun q hq ↦ ?_
  rw[← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (von_nonneg K q)
  rw[max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg (mem_through.mp hq))))]
  apply le_trans (le_of_eq _) (le_max_left _ _)
  ring
 have he:exp (-(t+u))=exp (-t)*exp (-u):=by rw[neg_add_rev,exp_add,mul_comm]
 rw[he] at h
 unfold err; rw[he]; linarith only [h]
lemma quotient {t h δ:ℝ} (hp:0<h) (hs:h≤1/2)
   (hu: |err K (t+h)-err K t| ≤ δ)
   (hl: |err K (t+ -h)-err K t| ≤ δ) :
   |exp (-t)*psi K t-1| * h≤2*(h^2+δ):=by
 have u:=support K t h
 have l:=support K t (-h)
 rw[neg_neg] at l
 have hu':=Real.norm_exp_sub_one_sub_id_le (by rw[norm_neg,Real.norm_of_nonneg hp.le]; linarith only [hs]: ‖-h‖ ≤ 1)
 have hl':=Real.norm_exp_sub_one_sub_id_le (by rw[Real.norm_of_nonneg hp.le]; linarith only [hs]: ‖h‖ ≤ 1)
 simp only [norm_neg,Real.norm_eq_abs,sq_abs] at hu' hl'
 generalize exp (-t)*psi K t=y at *
 rcases le_total 1 y with hy | hy
 · rw[abs_of_nonneg (sub_nonneg.mpr hy)]
   have hx:(y-1)*(1-exp (-h))≤h^2+δ:=by linarith only [u,(abs_le.mp hu).2,(abs_le.mp hu').2]
   have he:h≤2*(1-exp (-h)):=by linarith only [(abs_le.mp hu').2,mul_le_mul_of_nonneg_left hs hp.le]
   linarith only [hx,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hy)]
 · rw[abs_of_nonpos (sub_nonpos.mpr hy)]
   have hx:(1-y)*(exp h-1)≤h^2+δ:=by linarith only [l,(abs_le.mp hl).2,(abs_le.mp hl').2]
   have he:h≤2*(exp h-1):=by linarith only [(abs_le.mp hl').1,mul_le_mul_of_nonneg_left hs hp.le]
   linarith only [hx,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hy)]
variable [NumberField K] [IsGalois ℚ K]
lemma err_wave :
  ∃ C M:ℝ,0<C ∧ ∀ t:ℝ,0≤t →
  |err K t-((waves K (exp (-t))).re+M)| ≤ C*exp (-t)*(1+t):=by
 have hd:0<d K/2:=half_pos (d_pos K)
 obtain ⟨A,hA,h⟩:=arch_small (k:=k K) (by rcases k_cases K with e|e<;>omega)
 refine ⟨1 + |offsetTerm K| + d K/2*A,
  -(offsetTerm K+d K/2*arch (k K) 0),by positivity,fun t ht ↦ ?_⟩
 have hx:exp (-t)∈Ioc 0 1:=⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
 rw[explicit K hx,Complex.ofReal_re,log_exp]
 have he:=h _ (Ioc_subset_Icc_self hx)
 rw[log_exp,abs_neg,abs_of_nonneg ht] at he
 have hm:=(abs_le.mp he)
 rw[abs_le]
 have a:=mul_le_mul_of_nonneg_left hm.1 hd.le
 have b:=mul_le_mul_of_nonneg_left hm.2 hd.le
 have c:=mul_le_mul_of_nonneg_right (le_abs_self (offsetTerm K)) hx.1.le
 have f:=mul_le_mul_of_nonneg_right (neg_le_abs (offsetTerm K)) hx.1.le
 have r:=mul_nonneg (mul_nonneg (abs_nonneg (offsetTerm K)) hx.1.le) ht
 unfold err
 constructor<;>linarith only [a,b,c,f,r,hx.1,mul_nonneg hx.1.le ht]
lemma err_limit: ∃ L,Tendsto (err K) atTop (𝓝 L):=by
 obtain ⟨C,M,_,h⟩:=err_wave K
 have hv:=Real.tendsto_exp_neg_atTop_nhds_zero
 have ht:Tendsto (fun t ↦ exp (-t)) atTop (𝓝[Moments.I] 0):=
  tendsto_nhdsWithin_iff.mpr ⟨hv,by
   filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
   exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩⟩
 have hw:=(waves_cont (K:=K) 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp ht
 refine ⟨_,((Complex.continuous_re.tendsto _).comp hw |>.add_const M).congr_dist ?_⟩
 have ha:=(hv.add (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_mul C
 simp only [add_zero,mul_zero,pow_one] at ha
 refine squeeze_zero' (Eventually.of_forall (fun _ ↦ dist_nonneg)) ?_ ha
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 rw[dist_comm,Real.dist_eq]
 exact (h t ht).trans (le_of_eq (by ring))
lemma psi_limit:Tendsto (fun t ↦ exp (-t)*psi K t) atTop (𝓝 1):=by
 rw[Metric.tendsto_nhds]
 intro ε hε
 let h:=min (ε/5) (1/2)
 have hp:0<h:=lt_min (by positivity) (by norm_num)
 obtain ⟨L,hL⟩:=err_limit K
 have hs (u:ℝ): ∀ᶠ t in atTop,|err K (t+u)-err K t| ≤ h^2:=by
  have ht:=(hL.comp (tendsto_atTop_add_const_right _ u tendsto_id)).sub hL
  rw[sub_self] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht (h^2) (by positivity)] with t ht
  exact le_of_lt (by simpa [Real.dist_eq] using ht)
 filter_upwards [hs h,hs (-h)] with t hr hl
 rw[Real.dist_eq]
 apply lt_of_mul_lt_mul_right _ hp.le
 exact (quotient K hp (min_le_right ..) hr hl).trans_lt (by
  have a:h≤ε/5:=min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_right a hp.le,pow_pos hp 2])
lemma err_diff (rh:RH K) :
  ∃ C:ℝ,0<C ∧ ∀ (t u:ℝ),1≤t → |u| ≤ exp (-t/2) →
   |err K (t+u)-err K t| ≤ C*exp (-t)*(1+t)^2:=by
 obtain ⟨A,M,hA,h⟩:=err_wave K
 obtain ⟨B,hB,hw⟩:=waves_sub rh
 refine ⟨4*A+B,by positivity,fun t u ht hu ↦ ?_⟩
 have hu': |u| ≤ 1:=hu.trans (exp_le_one_iff.mpr (by linarith only [ht]))
 have he:exp (-(t+u))≤3*exp (-t):=by
  rw[neg_add_rev,exp_add]
  gcongr
  linarith only [exp_le_exp.mpr (show -u≤1 by linarith only [(abs_le.mp hu').1]),exp_one_lt_d9]
 have h₁:=(h t (by linarith only [ht])).trans (show _≤A*exp (-t)*(1+t)^2 by
  gcongr<;>nlinarith only [ht])
 have ht0:0≤t+u:=by linarith only [ht,(abs_le.mp hu').1]
 have h₂:=(h (t+u) ht0).trans (show _≤A*(3*exp (-t))*(1+t)^2 by
  gcongr<;>nlinarith only [ht,(abs_le.mp hu').2])
 have h₃:=(Complex.abs_re_le_norm _).trans (hw t (-u) ht (by rwa [abs_neg]))
 rw[show -t + -u = -(t+u) by ring,Complex.sub_re] at h₃
 rw[abs_le] at h₁ h₂ h₃ ⊢
 constructor<;>linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
lemma psi_effective (rh:RH K) :
   ∃ C:ℝ,0<C ∧ ∀ t:ℝ,0≤t →
    |psi K t-exp t| ≤ C*exp (t/2)*(1+t)^2:=by
 obtain ⟨D,hD,h⟩:=err_diff K rh
 have hp:=psi_nonneg K 1
 let C:=4*(D+1)+psi K 1+exp 1
 have hC:0<C:=by unfold C; positivity
 refine ⟨C,hC,fun t ht ↦ ?_⟩
 rcases le_total t 1 with hl | hl
 · calc
    _≤C:=by
     unfold C
     rw[abs_le]
     constructor<;>linarith only [hp,hD,psi_nonneg K t,psi_mono K hl,exp_pos t,exp_le_exp.mpr hl]
    _≤_:=
      le_trans (le_mul_of_one_le_right hC.le (one_le_exp_iff.mpr (by positivity)))
       (le_mul_of_one_le_right (by positivity) (by nlinarith only [ht]))
 let u:=exp (-t/2)/2
 have hx:=exp_pos (-t/2)
 have hy:0<u:=by positivity
 have hu: |u| ≤ exp (-t/2):=by rw[abs_of_pos hy]; exact half_le_self hx.le
 have hu':u≤1/2:=by
   unfold u
   exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith only [ht])) (by norm_num)
 have hq:=quotient K hy hu' (h t u hl hu) (h t (-u) hl (by rwa [abs_neg]))
 have hu2:u^2=exp (-t)/4:=by
   rw[div_pow,pow_two (exp _),← exp_add,add_halves]
   norm_num
 have he:exp (-t)*psi K t-1=exp (-t)*(psi K t-exp t):=by
   rw[mul_sub,← exp_add]; simp
 rw[hu2,he,abs_mul,abs_of_pos (exp_pos _)] at hq
 have hq': |psi K t-exp t| * u≤2*(1/4+D*(1+t)^2):=by
   apply le_of_mul_le_mul_left _ (exp_pos (-t))
   linarith only [hq]
 apply le_of_mul_le_mul_right _ hy
 refine hq'.trans ?_
 have hcc:4*(D+1)≤C:=by unfold C; linarith only [hp,exp_pos 1]
 rw[mul_right_comm _ ((1+t)^2),mul_assoc C _ u,
   show exp (t/2)*u=1/2 by unfold u; rw[← mul_div_assoc,← exp_add,neg_div,add_neg_cancel,
    exp_zero]]
 have b:1≤(1+t)^2:=by nlinarith only [ht]
 linarith only [b,mul_le_mul_of_nonneg_right hcc (sq_nonneg (1+t))]
end OAI.NumberTheory.RankCircuits.Zeta
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B C K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
structure Device (S A:Type) where
 X:Type
 loc:Layout S X
 w:X→ℝ
 isScore:loc.IsScore w
 val:X→A
abbrev Reader (S K A:Type) [Field K] [AddCommMonoid A] [Module K A]:=
 Device S (A→ₗ[K] K)
namespace Device
abbrev map (D:Device S A) (f:A→B):Device S B:=
 { D with val:=fun x=>f (D.val x) }
@[simp] theorem map_val (D:Device S A) (f:A→B) (x:D.X) :
 (D.map f).val x=f (D.val x):=rfl
abbrev pure (a:A):Device S A where
 X:=Unit
 loc:= .subsingle S Unit
 w:=fun _=>0
 isScore:= .const _ _
 val:=fun _=>a
abbrev atom {X:Type} (s:S) (w:X→ℝ) (f:X→A):Device S A where
 X:=X
 loc:= .atom s X
 w:=w
 isScore:=Layout.isScore_atom s w
 val:=f
abbrev join (D:Device S A) (E:Device S B) (f:A→B→C):Device S C where
 X:=D.X×E.X
 loc:=D.loc.prod E.loc
 w:=fun p=>D.w p.1+E.w p.2
 isScore:=D.isScore.prod E.isScore
 val:=fun p=>f (D.val p.1) (E.val p.2)
abbrev prod [Mul A] (D E:Device S A):Device S A:=D.join E (· * ·)
abbrev pi [CommMonoid A] {I:Type} [Fintype I] (D:I→Device S A) :
  Device S A where
 X:= ∀ i,(D i).X
 loc:= .pi fun i=>(D i).loc
 w:=fun x => ∑ i,(D i).w (x i)
 isScore:= .pi fun i=>(D i).isScore
 val:=fun x => ∏ i,(D i).val (x i)
@[simp] theorem pi_val [CommMonoid A] {I:Type} [Fintype I] (D:I→Device S A)
 (x: ∀ i,(D i).X):(pi D).val x = ∏ i,(D i).val (x i):=rfl
abbrev bonus (D:Device S A) (c:ℝ):Device S A:=
 { D with
   w:=fun x=>D.w x+c
   isScore:=D.isScore.add (.const _ _) }
def price (D:Device S K):EReal:=
 P.sector D.loc D.w D.val
lemma price_eq {D E:Device S K} (e:D.X ≃ E.X)
  (hl:D.loc.Local E.loc e)
  (he: ∀ x,D.val x=E.val (e x))
  (hw: ∀ x,D.w x=E.w (e x)) :
  D.price P=E.price P:=
 P.sector_equiv e hl he hw
lemma price_prod (D E:Device S K) :
  (D.prod E).price P=D.price P+E.price P:=
 P.sector_tmul D.isScore E.isScore D.val E.val
lemma price_bonus (D:Device S K) (c:ℝ) :
  (D.bonus c).price P=D.price P+c:=
 P.sector_add_const ..
section Read
variable [AddCommMonoid A] [Module K A]
abbrev read (R:Reader S K A) (D:Device S A):Device S K:=
 R.join D (fun l x=>l x)
def bill (R:Reader S K A) (D:Device S A):EReal:=
 (read R D).price P
structure Le (D E:Device S A):Prop where
 test: ∀ R,bill P R D≤bill P R E
structure Same (D E:Device S A):Prop where
 test: ∀ R,bill P R D=bill P R E
variable {P} {D E F:Device S A}
lemma Le.refl (D:Device S A):Le P D D:=⟨fun _=>le_rfl⟩
lemma Le.trans (h:Le P D E) (i:Le P E F):Le P D F:=
 ⟨fun r=>(h.test r).trans (i.test r)⟩
lemma Le.antisymm (h:Le P D E) (i:Le P E D):Same P D E:=
 ⟨fun r=>(h.test r).antisymm (i.test r)⟩
lemma Same.le (h:Same P D E):Le P D E:=⟨fun r=>(h.test r).le⟩
lemma Same.ge (h:Same P D E):Le P E D:=⟨fun r=>(h.test r).ge⟩
lemma Same.refl (D:Device S A):Same P D D:=⟨fun _=>rfl⟩
lemma Same.trans (h:Same P D E) (i:Same P E F):Same P D F:=
 ⟨fun r=>(h.test r).trans (i.test r)⟩
lemma Same.symm (h:Same P D E):Same P E D:=⟨fun r=>(h.test r).symm⟩
lemma Le.map [AddCommMonoid B] [Module K B] (h:Le P D E)
  {H:Type*} [FunLike H A B] [LinearMapClass H K A B] (f:H) :
  Le P (D.map f) (E.map f):=by
 refine ⟨fun r => ?_⟩
 exact h.test (r.map fun l=>l.comp (LinearMap.ofClass f))
lemma Same.map [AddCommMonoid B] [Module K B] (h:Same P D E)
  {H:Type*} [FunLike H A B] [LinearMapClass H K A B] (f:H) :
  Same P (D.map f) (E.map f):=
 (h.le.map f).antisymm (h.ge.map f)
lemma bill_bonus (R:Reader S K A) (D:Device S A) (c:ℝ) :
  bill P R (D.bonus c)=bill P R D+c:=by
 unfold bill
 rw[← price_bonus]
 refine price_eq P (.refl (R.X×D.X)) (fun _ _ _ h=>h) (fun _=>rfl) ?_
 simp [add_assoc]
lemma Le.bonus (h:Le P D E) (c:ℝ):Le P (D.bonus c) (E.bonus c):=by
 refine ⟨fun r => ?_⟩
 rw[bill_bonus,bill_bonus]
 exact add_le_add (h.test r) le_rfl
lemma same_equiv (e:D.X ≃ E.X) (hl:D.loc.Local E.loc e)
   (he: ∀ x,D.val x=E.val (e x))
   (hw: ∀ x,D.w x=E.w (e x)) :
   Same P D E:=by
 refine ⟨fun r => ?_⟩
 unfold bill
 refine price_eq P (Equiv.prodCongr (.refl _) e) (fun s _ _ h=>⟨h.1,hl s h.2⟩) ?_ ?_
 · simp [he]
 · simp [hw]
lemma le_mul (f:D.X→E.X) (g:D.X→K) (hl:D.loc.Local E.loc f)
   (hg:D.loc.Pure g)
   (he: ∀ x,D.val x=g x•E.val (f x))
   (hw: ∀ x,g x≠0→D.w x+Real.log (v (g x))≤E.w (f x)) :
   Le P D E:=by
 refine ⟨fun r => ?_⟩
 unfold bill price
 refine P.sector_le_of_pull_mul (read r E).isScore
   (f:=fun p=>(p.1,f p.2)) (fun s _ _ h=>⟨h.1,hl s h.2⟩)
   (hg.pull (r.loc.local_snd D.loc)) ?_ ?_
 · simp [he,mul_comm]
 · rintro ⟨i,x⟩ h
   simp only [add_assoc]
   exact add_le_add le_rfl (hw _ (fun hz=>h (by simp [he,hz])))
lemma le_of (f:D.X→E.X) (hl:D.loc.Local E.loc f)
  (he: ∀ x,D.val x=E.val (f x))
  (hw: ∀ x,D.w x≤E.w (f x)) :
  Le P D E:=
 le_mul f (fun _=>1) hl (D.loc.pure_const _) (by simpa) (by simpa)
lemma le_sum {Y:Type} {L:Layout S Y} (hfin:L.supp.Finite)
   (f:D.X×Y→E.X) (g:D.X×Y→K) (hl:(D.loc.prod L).Local E.loc f)
   (hg:(D.loc.prod L).Pure g)
   (s:D.X→Finset Y)
   (hz: ∀ x y,y∉s x→ g (x,y)=0∨E.val (f (x,y))=0)
   (he: ∀ x,D.val x = ∑ y∈s x,g (x,y)•E.val (f (x,y)))
   (hw: ∀ x,g x≠0→E.val (f x)≠0→D.w x.1+Real.log (v (g x))≤E.w (f x)) :
   Le P D E:=by
 refine ⟨fun r => ?_⟩
 unfold bill price
 have hs (p:(read r D).X) :
    (Function.support fun y=>(read r E).val (p.1,f (p.2,y))*g (p.2,y)) ⊆ ↑(s p.2):=
   by
    intro y hy
    by_contra h
    apply hy
    rcases hz _ _ h with h0 | h0<;>simp [h0]
 refine P.sector_le_of_pull_contract_finsum hfin
   (fun p=>(p.1.1,f (p.1.2,p.2))) (fun p=>g (p.1.2,p.2))
   (read r E).isScore
   (fun i _ _ h=>⟨h.1.1,hl i ⟨h.1.2,h.2⟩⟩)
   ?_ ?_ ?_ ?_
 · exact hg.pull (fun i _ _ h=>⟨h.1.2,h.2⟩)
 · intro p
   exact (s p.2).finite_toSet.subset (hs p)
 · intro p
   rw[finsum_eq_sum_of_support_subset _ (hs p)]
   simp [he,mul_comm]
 · intro i hv hi
   have hn:E.val (f (i.1.2,i.2))≠0:=fun h=>hv (by simp [h])
   simpa [add_assoc] using add_le_add (le_refl (r.w i.1.1)) (hw _ hi hn)
end Read
variable [CommSemiring A] [Algebra K A]
abbrev extend (R:Reader S K A) (D:Device S A):Reader S K A:=
 R.join D fun l x=>l.comp (LinearMap.mulLeft K x)
lemma bill_prod (R:Reader S K A) (D E:Device S A) :
  bill P R (D.prod E)=bill P (extend R D) E:=by
 unfold bill
 refine price_eq P (Equiv.prodAssoc ..).symm
  (fun _ _ _ h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩) (fun _=>rfl)
  (fun _=>(add_assoc ..).symm)
lemma prod_comm (D E:Device S A):Same P (D.prod E) (E.prod D):=
 same_equiv (.prodComm ..) (fun _ _ _ h=>⟨h.2,h.1⟩)
  (fun _=>mul_comm ..) (fun _=>add_comm ..)
lemma prod_assoc (D E F:Device S A) :
  Same P ((D.prod E).prod F) (D.prod (E.prod F)):=
 same_equiv (.prodAssoc ..) (fun _ _ _ h=>⟨h.1.1,h.1.2,h.2⟩)
  (fun _=>mul_assoc ..) (fun _=>add_assoc ..)
lemma prod_one (D:Device S A):Same P (D.prod (pure 1)) D:=
 same_equiv (.prodPUnit _) (fun _ _ _ h=>h.1)
  (fun _=>mul_one _) (fun _=>add_zero _)
lemma one_prod (D:Device S A):Same P ((pure 1).prod D) D:=
 (prod_comm ..).trans (prod_one ..)
lemma prod_bonus (D E:Device S A) (c:ℝ) :
  Same P (D.prod (E.bonus c)) ((D.prod E).bonus c):=
 same_equiv (.refl _) (fun _ _ _ h=>h)
  (fun _=>rfl) (fun _=>(add_assoc ..).symm)
lemma bonus_prod (D E:Device S A) (c:ℝ) :
  Same P ((D.bonus c).prod E) ((D.prod E).bonus c):=
 same_equiv (.refl _) (fun _ _ _ h=>h)
  (fun _=>rfl) (fun _=>add_right_comm ..)
variable {P} {D E D' E':Device S A}
lemma Le.prod_right (h:Le P E E') (D:Device S A):Le P (D.prod E) (D.prod E'):=by
 refine ⟨fun r => ?_⟩
 rw[bill_prod,bill_prod]
 exact h.test _
lemma Le.prod_left (h:Le P D D') (E:Device S A):Le P (D.prod E) (D'.prod E):=
 (prod_comm ..).le.trans ((h.prod_right _).trans (prod_comm ..).le)
lemma Le.prod (h:Le P D D') (i:Le P E E'):Le P (D.prod E) (D'.prod E'):=
 (h.prod_left E).trans (i.prod_right _)
lemma Same.prod (h:Same P D D') (i:Same P E E'):Same P (D.prod E) (D'.prod E'):=
 (h.le.prod i.le).antisymm (h.ge.prod i.ge)
end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
end
section
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev zj:= @Models.reidx j G e s
private abbrev tr67 {P:G→Prop}:= @tr_readProp j G P e s
private abbrev Y {B:Unit→Type v} {w:Sample→B ()}:= @models_push j Unit B I Prog.empty x (fun _=>()) w models_empty
private abbrev Z:= @models_push j G A I e x s y
private abbrev O:= @rep_readType j G A e s
private abbrev zr {h:Fits G A f e I}:= @rep_read j G A f e I h s
private abbrev zf:= @Prog.fits j G A f e I s
private abbrev zd (w:I) (a:Sample→Type v):= @discharge j b p I w a
private abbrev zx (w:I) (a:Type v):= @dischargeFixed j b p I w a
private abbrev zb:=doneBase j p
private abbrev zc:=doneClose b p
private abbrev zs {C:Type u}:= @rep_std j C
private abbrev T {C:Sample→Type v} {w: ∀ i,C i}:= @Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G) (F:G→Type v) {J:Obj.{v}} (w:J):=Prog.push G F J u w
private abbrev za (u:Prog.Env G) (P:G→Prop) {p:Prop} (h:p):=Prog.assumeProof G P p u h
private abbrev zv (u:Prog.Env G) (A:G→Type v) (f: ∀ t,A t) (I:Obj.{v})
 (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev zn (u:Prog.Env G) (F:G→Type v):=Prog.readType G F u
private abbrev zw (u:Prog.Env G) (P:G→Prop):=Prog.readProp G P u
end
noncomputable section
open OAI.NumberTheory.EllipticRank in
private abbrev zF (z:FQ.Input):=zu OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog.empty (fun _=>FQ.Frame) z.2
end
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA.Transfer
open NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF, legal_ieval_const → lI
open NSA.Legal renaming app → lB
open NSA.Plot renaming app → pA
namespace OAI.NumberTheory.EllipticRank
section
noncomputable section
namespace FQ
open Gems NSA HX Growth
structure Yield (z:Input) extends Plant z where
 compiler:Low.Pairing C H (@red) (@ht)
 budget:compiler.cold.A=z.A
structure Delivery where
 gives (z):Yield z
 chute {z} (r:Zoom z):Chute r (gives z).toMill (gives r.high).toMill
end FQ
end
end
end OAI.NumberTheory.EllipticRank
end
