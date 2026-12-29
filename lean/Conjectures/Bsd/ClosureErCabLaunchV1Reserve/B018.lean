import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B017
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA renaming legal_fun → lF, plot_fun → pF, legal_auto → lA, plot_proof → pP, legal_all → lL, legal_ieval_const → lC
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdGet.{u} {I:Obj.{u}} (x:I) (j:Stage) (a:Sample→Type u)
    (h:Rep j I a:=by solve_by_elim (maxDepth:=32) [rep_std,rep_readType,models_push,models_empty,rep_read,Rep.reidx]) :
    ∃ r:Reidx j,∃ y:∀ i,a (r i),Rep r.stage x y:=h.exists_rep x
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdHave {q:Prop} (h:q) (j:Stage) (a:Sample→Prop)
    (t:Tr j q a:=by solve_by_elim (maxDepth:=32) [tr_readProp,tr_nonempty,rep_readType,models_push,models_empty,rep_read,rep_std,Rep.reidx]) :
    ∃ r:Reidx j,∀ i,a (r i):=by
  obtain ⟨r,_,g⟩:=reindex_of_eventually (t.mp h)
  exact ⟨r,g⟩
-- OAI.NumberTheory.EllipticRank.XTR.Whole
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
namespace NSA
open ShelfModel Filter
private theorem rep_whole {j:Stage} {x:Hy ℝ} {X:Sample→ℝ} (h:Rep j x X) :
    Rep j (hceil x) (fun i => ⌈X i⌉):=by
  unfold hceil
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
set_option synthInstance.maxSize 2048 in
theorem hceil_le {t:(fixed ℝ)} {z:(fixed ℤ)}:hceil t≤z↔t≤z:=by
  obtain ⟨j,u,v,h,k⟩:=pair_rep_hy t z
  exact (ple (rep_whole h) k).trans ((eventually_congr (.of_forall fun _=>Int.ceil_le)).trans
    (ple h (phint (α:=ℝ) k)).symm)
set_option synthInstance.maxSize 2048 in
theorem le_hceil (t:(fixed ℝ)):t≤hceil t:=hceil_le.mp le_rfl
set_option synthInstance.maxSize 2048 in
@[simp] theorem hceil_coe (z:(fixed ℤ)):hceil z=z:=by
  obtain ⟨j,u,h⟩:=exists_rep_hy z
  exact ((rep_whole (phint (α:=ℝ) h)).eq_iff h).mpr (.of_forall fun _=>by simp)
set_option synthInstance.maxSize 2048 in
def ZSeg (a b:(fixed ℤ)):Obj:=(readType _ (fun η => ↥(Finset.Icc η.1.2 η.2)) (push _ (fun _=>ℤ) _ (push _ (fun _=>ℤ) _ empty a) b))
namespace ZSeg
variable {a b:(fixed ℤ)}
variable {j:Stage} {A B:Sample→ℤ}
set_option maxHeartbeats 800000 in
private theorem seg_rep (ha:Rep j a A) (hb:Rep j b B) :
    Rep j (ZSeg a b) (fun i => ↥(Finset.Icc (A i) (B i))):=by
  unfold ZSeg
  exact rep_readType ((_:(_:PUnit.{1}) × ℤ) × ℤ) (fun η => ↥(Finset.Icc η.1.2 η.2)) _ (fun i=>⟨⟨PUnit.unit,A i⟩,B i⟩)
    (models_push _ (fun _=>ℤ) (fixed ℤ) _ b _ B
      (models_push _ (fun _=>ℤ) (fixed ℤ) _ a _ A models_empty ha) hb)
set_option synthInstance.maxSize 2048 in
def val (i:ZSeg a b):(fixed ℤ):=(read _ (fun _=>ℤ) (fun η=>η.2.1) (push _ (fun η => ↥(Finset.Icc η.1.2 η.2)) _ (push _ (fun _=>ℤ) _ (push _ (fun _=>ℤ) _ empty a) b) i) _ (by
  obtain ⟨j,A,B,ha,hb⟩:=pair_rep_hy a b
  obtain ⟨w,u,hu⟩:=(seg_rep ha hb).exists_rep i
  exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty (ha.reidx w))
      (hb.reidx w)) hu) (rep_std w.stage ℤ)))
private theorem val_rep (ha:Rep j a A) (hb:Rep j b B)
    {i:ZSeg a b} {I:∀ k, ↥(Finset.Icc (A k) (B k))} (hi:Rep j i I) :
    Rep j (val i) (fun k=>(I k).val):=by
  unfold val
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty ha) hb) hi)
private theorem coords {x:fixed ℤ} (l:a≤x) (r:x≤b) :
    ∃ (j:Stage) (u v w:Sample→ℤ), Rep j a u ∧ Rep j b v ∧ Rep j x w ∧
      (∀ i, u i≤w i) ∧ (∀ i, w i≤v i):=by
  obtain ⟨j,A,B,ha,hb⟩:=pair_rep_hy a b
  obtain ⟨s,X,hx⟩:=(rep_std j ℤ).exists_rep x
  obtain ⟨p,_,e⟩:=reindex_of_eventually
    (((ple (ha.reidx s) hx).mp l).and ((ple hx (hb.reidx s)).mp r))
  exact ⟨_,_,_,_,(ha.reidx s).reidx p,(hb.reidx s).reidx p,hx.reidx p,
    fun i=>(e i).1,fun i=>(e i).2⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
def mk (x:(fixed ℤ)) (l:a≤x) (r:x≤b):ZSeg a b:=
  (read _ (fun η => ↥(Finset.Icc η.1.1.1.1.2 η.1.1.1.2)) (fun η=>⟨η.1.1.2,Finset.mem_Icc.mpr ⟨η.1.2,η.2⟩⟩) (assumeProof _ (fun η=>η.1.2≤η.1.1.2) _ (assumeProof _ (fun η=>η.1.1.2≤η.2) _ (push _ (fun _=>ℤ) _ (push _ (fun _=>ℤ) _ (push _ (fun _=>ℤ) _ empty a) b) x) l) r) _ (by
    obtain ⟨j,A,B,X,ha,hb,hx,hl,hr⟩:=coords l r
    exact fits _ _ _ _ _ _ (models_assumeProof ({p:((_:((_:(_:PUnit.{1}) × ℤ) × ℤ)) × ℤ) // p.1.1.2≤p.2}) (fun η=>η.1.2≤η.1.1.2) (x≤b) _ r
      (fun i=>⟨⟨⟨⟨PUnit.unit,A i⟩,B i⟩,X i⟩,hl i⟩) hr
      (models_assumeProof ((_:((_:(_:PUnit.{1}) × ℤ) × ℤ)) × ℤ) (fun η=>η.1.1.2≤η.2) (a≤x) _ l
        (fun i=>⟨⟨⟨PUnit.unit,A i⟩,B i⟩,X i⟩) hl (models_push _ (fun _=>ℤ) (fixed ℤ) _ x _ X
          (models_push _ (fun _=>ℤ) (fixed ℤ) _ b _ B
            (models_push _ (fun _=>ℤ) (fixed ℤ) _ a _ A models_empty ha) hb) hx))) (seg_rep ha hb)))
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
@[simp] theorem val_mk (x:(fixed ℤ)) (l:a≤x) (r:x≤b) :
    val (mk x l r)=x:=by
  obtain ⟨j,A,B,X,ha,hb,hx,hl,hr⟩:=coords l r
  have hi:Rep j (mk x l r) (fun i=>(⟨X i,Finset.mem_Icc.mpr ⟨hl i,hr i⟩⟩ :
      ↥(Finset.Icc (A i) (B i)))):=by
    unfold mk
    exact rep_read ({p:({p:((_:((_:(_:PUnit.{1}) × ℤ) × ℤ)) × ℤ) // p.1.1.2≤p.2}) // p.1.2≤p.1.1.2}) (fun η => ↥(Finset.Icc η.1.1.1.1.2 η.1.1.1.2)) (fun η=>⟨η.1.1.2,Finset.mem_Icc.mpr ⟨η.1.2,η.2⟩⟩) _ _ _
      (fun i=>⟨⟨⟨⟨⟨PUnit.unit,A i⟩,B i⟩,X i⟩,hl i⟩,hr i⟩) (models_assumeProof ({p:((_:((_:(_:PUnit.{1}) × ℤ) × ℤ)) × ℤ) // p.1.1.2≤p.2}) (fun η=>η.1.2≤η.1.1.2) (x≤b) _ r
      (fun i=>⟨⟨⟨⟨PUnit.unit,A i⟩,B i⟩,X i⟩,hl i⟩) hr
      (models_assumeProof ((_:((_:(_:PUnit.{1}) × ℤ) × ℤ)) × ℤ) (fun η=>η.1.1.2≤η.2) (a≤x) _ l
        (fun i=>⟨⟨⟨PUnit.unit,A i⟩,B i⟩,X i⟩) hl (models_push _ (fun _=>ℤ) (fixed ℤ) _ x _ X
          (models_push _ (fun _=>ℤ) (fixed ℤ) _ b _ B
            (models_push _ (fun _=>ℤ) (fixed ℤ) _ a _ A models_empty ha) hb) hx)))
  exact (val_rep ha hb hi).unique hx
set_option synthInstance.maxSize 2048 in
theorem lo (i:ZSeg a b):a≤val i:=by
  obtain ⟨j,A,B,ha,hb⟩:=pair_rep_hy a b
  obtain ⟨w,I,hu⟩:=(seg_rep ha hb).exists_rep i
  exact (ple (ha.reidx w) (val_rep (ha.reidx w) (hb.reidx w) hu)).mpr
    (.of_forall fun i=>(Finset.mem_Icc.mp (I i).property).1)
set_option synthInstance.maxSize 2048 in
theorem hi (i:ZSeg a b):val i≤b:=by
  obtain ⟨j,A,B,ha,hb⟩:=pair_rep_hy a b
  obtain ⟨w,I,hu⟩:=(seg_rep ha hb).exists_rep i
  exact (ple (val_rep (ha.reidx w) (hb.reidx w) hu) (hb.reidx w)).mpr
    (.of_forall fun i=>(Finset.mem_Icc.mp (I i).property).2)
set_option synthInstance.maxSize 2048 in
@[simp] theorem eta (i:ZSeg a b):mk (val i) (lo i) (hi i)=i:=by
  obtain ⟨j,A,B,ha,hb⟩:=pair_rep_hy a b
  obtain ⟨s,I,hI⟩:=(seg_rep ha hb).exists_rep i
  obtain ⟨t,U,hu⟩:=(seg_rep (ha.reidx s) (hb.reidx s)).exists_rep (mk (val i) (lo i) (hi i))
  have e:=((val_rep ((ha.reidx s).reidx t) ((hb.reidx s).reidx t) hu).eq_iff
    ((val_rep (ha.reidx s) (hb.reidx s) hI).reidx t)).mp (val_mk ..)
  exact (hu.eq_iff (hI.reidx t)).mpr (e.mono fun _ h=>Subtype.ext h)
set_option synthInstance.maxSize 2048 in
theorem val_injective:Function.Injective (@val a b):=by
  intro i j h
  rw [← eta i,← eta j]
  congr
set_option synthInstance.maxSize 2048 in
instance:HFinite (ZSeg a b):=by
  obtain ⟨j,A,B,ha,hb⟩:=pair_rep_hy a b
  exact ⟨(rep_finite (seg_rep ha hb)).mpr (.of_forall fun _=>inferInstance)⟩
set_option synthInstance.maxSize 2048 in
theorem card (a b:(fixed ℤ)):(hcard (ZSeg a b):(fixed ℝ))=max ((b:(fixed ℝ)) + 1 - a) 0:=by
  obtain ⟨j,A,B,ha,hb⟩:=pair_rep_hy a b
  apply ((phnat (α:=ℝ) (rep_hcard (seg_rep ha hb))).eq_iff
    (pmax (ps (pa (phint hb) (po j)) (phint ha)) (pz j))).mpr
  refine .of_forall fun i => ?_
  let a:=A i
  let b:=B i
  change (Nat.card ↥(Finset.Icc a b):ℝ)=max ((b:ℝ) + 1 - a) 0
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]
  exact_mod_cast (show ((b+1-a).toNat:ℤ)=max (b+1-a) 0 by omega)
set_option synthInstance.maxSize 2048 in
theorem small {G:Scale} (a b:(fixed ℤ)) (ma:G.Mod a) (mb:G.Mod b) :
    G.Small (ZSeg a b):=⟨inferInstance,by rw [card]; exact ((mb.add G.mod_one).sub ma).max G.mod_zero⟩
set_option synthInstance.maxSize 2048 in
def grain (G:Scale) (a b:(fixed ℤ)) (le:a≤b)
    (ma:G.Mod a:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) (mb:G.Mod b:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]):Grain G:=
  letI:=small a b ma mb
  letI:Nonempty (ZSeg a b):=⟨mk a le_rfl le⟩
  Grain.image (fun i:ZSeg a b=>(val i:(fixed ℝ))) (by
    intro i
    have l:(a:(fixed ℝ))≤val i:=hintCast_le.mpr (lo i)
    have r:(val i:(fixed ℝ))≤b:=hintCast_le.mpr (hi i)
    by_cases h:0≤(val i:fixed ℝ)
    · exact mb.of_between h r
    have u:=ma.neg.of_between (neg_nonneg.mpr (le_of_not_ge h)) (neg_le_neg l)
    simpa only [neg_neg] using u.neg)
    (lF fun I x hx=>Lift.plot_map (fun n:ℤ=>(n:ℝ))
      (show Plot (fun i=>val (x i)) by
        unfold val
        exact plot_read _ _ _ (plot_push _ _
          (plot_push _ _ (plot_push _ _ (lA empty I) (lA a I)) (lA b I)) hx)))
set_option maxHeartbeats 800000 in
theorem legal_grain (G:Scale):Legal (@grain G):=by
  refine lF fun _ a ha=>pF fun _ r b hb=>pF fun _ s e _ =>
    pF fun _ t m _=>pF fun P u n _ => ?_
  have x:=(((ha.reindex r).reindex s).reindex t).reindex u
  have y:=((hb.reindex s).reindex t).reindex u
  let A:=fun i:P=>a (r (s (t (u i))))
  let B:=fun i:P=>b (s (t (u i)))
  have w:Plot (fun i=>ZSeg (A i) (B i)):=by
    unfold ZSeg
    exact plot_readType _ _ (plot_push _ _ (plot_push _ _ (lA empty P) x) y)
  have v:Plot (fun i=>fun j:ZSeg (A i) (B i)=>(val j:fixed ℝ)):=by
    refine pF fun Q k j hj=>Lift.plot_map (fun n:ℤ=>(n:ℝ)) ?_
    unfold val
    exact plot_read _ _ _ (plot_push _ _
      (plot_push _ _ (plot_push _ _ (lA empty Q) (x.reindex k)) (y.reindex k)) hj)
  unfold grain
  exact (((((Grain.legal_image.map w).app (pP _)).app (pP _)).app v).app
    (pP _)).app (pP _)
theorem mem_grain {G:Scale} {le ma mb} {x:(fixed ℝ)} :
    x∈grain G a b le ma mb↔∃ z:(fixed ℤ),a≤z ∧ z≤b ∧ (z:(fixed ℝ))=x:=by
  let:=small a b ma mb
  let:Nonempty (ZSeg a b):=⟨mk a le_rfl le⟩
  rw [grain,Grain.mem_image]
  exact ⟨fun ⟨i,h⟩=>⟨_,lo i,hi i,h⟩,fun ⟨z,l,r,h⟩=>⟨mk z l r,by simpa⟩⟩
end ZSeg
end NSA
namespace HX.Obj.Flag
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj} {X Y:V.Flag} {a b c d:(fixed ℤ)}
def Integral (X:V.Flag):=∀ t,X.cut (hceil t)=X.cut t
structure ZOn (X:V.Flag) (a b:(fixed ℤ)):Prop where
  integral:X.Integral
  within:X.Within a b
structure StepCuts (f:(fixed ℤ)→V.Sub) (a b:(fixed ℤ)):Prop where
  anti:Antitone f
  full:f a = ⊤
  empty:∀ z,b<z→f z = ⊥
namespace StepCuts
variable {f:(fixed ℤ)→V.Sub} (h:StepCuts f a b)
include h
theorem below {z} (l:z≤a):f z = ⊤ :=
  top_unique (h.full ▸ h.anti l)
theorem grained (l:a≤b) (ma:G.Mod a) (mb:G.Mod b) :
    Grained (fun t=>f (hceil t)) (ZSeg.grain G a b l ma mb) where
  full k:=h.below (hceil_le.mpr (k _ (ZSeg.mem_grain.mpr ⟨_,le_rfl,l,rfl⟩)))
  empty k:=h.empty _ (not_le.mp (hceil_le.not.mpr (not_le.mpr
    (k _ (ZSeg.mem_grain.mpr ⟨_,l,le_rfl,rfl⟩)))))
  le {t u} k:=by
    rcases le_total (hceil t) a with ha|ha
    · have hu:=k _ (ZSeg.mem_grain.mpr ⟨_,le_rfl,l,rfl⟩) (hceil_le.mp ha)
      rw [h.below ha,h.below (hceil_le.mpr hu)]
    · rcases le_or_gt (hceil t) b with hb|hb
      · exact h.anti (hceil_le.mpr
          (k _ (ZSeg.mem_grain.mpr ⟨_,ha,hb,rfl⟩) (le_hceil t)))
      · rw [h.empty _ hb]; exact bot_le
omit h in
private theorem lceil:Legal hceil:=lF fun I t ht=>by
  unfold hceil
  exact plot_read _ _ _ (plot_push _ _ (lA Transfer.Prog.empty I) ht)
def flag (l:a≤b) (ma:G.Mod a) (mb:G.Mod b) (lf:Legal f):V.Flag:=
  Flag.make _ _ (h.grained l ma mb) (lF fun _ _ u=>lf.map (lceil.map u))
omit h in
theorem legal_flag:Legal (@flag G κ C):=by
  refine lF fun _ _ v=>pF fun _ r _ x=>pF fun _ s _ y =>
    pF fun _ u _ f=>pF fun _ w _ _=>pF fun _ i l _ =>
    pF fun _ j m _=>pF fun _ k n _=>pF fun P d _ _ => ?_
  have V:=(((((((v.reindex r).reindex s).reindex u).reindex w).reindex i).reindex j).reindex k).reindex d
  have a:=((((((x.reindex s).reindex u).reindex w).reindex i).reindex j).reindex k).reindex d
  have b:=(((((y.reindex u).reindex w).reindex i).reindex j).reindex k).reindex d
  have F:=((((f.reindex w).reindex i).reindex j).reindex k).reindex d
  have g:=((((ZSeg.legal_grain G).map a).app b).app (pP fun q=>l (j (k (d q)))))
  have z:=(g.app (pP fun q=>m (k (d q)))).app (pP fun q=>n (d q))
  unfold flag
  exact ((((Flag.legal_make.map V).app z).app
    (pF fun _ e _ h=>(F.reindex e).app (lceil.map h))).app (pP _)).app (pP _)
variable {l:a≤b} {ma:G.Mod a} {mb:G.Mod b} {lf:Legal f}
theorem cut (t):(h.flag l ma mb lf).cut t=f (hceil t):=rfl
@[simp] theorem cut_int (z:(fixed ℤ)):(h.flag l ma mb lf).cut z=f z:=by
  rw [h.cut,hceil_coe]
theorem zOn:(h.flag l ma mb lf).ZOn a b where
  integral t:=by rw [h.cut_int,h.cut]
  within:={
    low t:=h.below (hceil_le.mpr t)
    high t:=h.empty _ (not_le.mp (hceil_le.not.mpr (not_le.mpr t))) }
end StepCuts
theorem ZOn.steps (h:X.ZOn a b):StepCuts (fun z:(fixed ℤ)=>X.cut z) a b where
  anti _ _ l:=X.antitone (hintCast_le.mpr l)
  full:=h.within.low le_rfl
  empty _ l:=h.within.high (hintCast_lt.mpr l)
theorem ZOn.on (h:X.ZOn a b) (l:a≤b)
    (ma:G.Mod a:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) (mb:G.Mod b:=by solve_by_elim [Scale.mod_one,Scale.mod_zero,Scale.Mod.mul,Scale.Mod.add,Scale.Mod.sub,Scale.Mod.pow,Scale.Mod.abs,Scale.Tiny.mod]) :
    X.On (ZSeg.grain G a b l ma mb):=by
  have e:=h.steps.grained l ma mb
  rwa [show (fun t=>X.cut ↑(hceil t))=X.cut from funext h.integral] at e
theorem ZOn.mono (h:X.ZOn a b) (l:c≤a) (r:b≤d) :
    X.ZOn c d:=
  ⟨h.integral,h.within.mono (hintCast_le.mpr l) (hintCast_le.mpr r)⟩
theorem Integral.ext (h:X.Integral) (k:Y.Integral)
    (e:∀ t:(fixed ℤ),X.cut t=Y.cut t):X=Y:=
  Flag.ext fun t=>by rw [←h t,←k t,e]
theorem zOn_const (a:(fixed ℤ)) (m:G.Mod a):(V.const a m).ZOn a a:=by
  refine ⟨fun t => ?_,⟨?_,?_⟩⟩
  · simp [cut_const,hceil_le]
  · intro t h; simp [cut_const,h]
  · intro t h; simp [cut_const,not_le.mpr h]
theorem zOn_zero:(0:V.Flag).ZOn 0 0:=by
  simpa using zOn_const (V:=V) 0 (by rw [hintCast_zero]; exact G.mod_zero)
theorem Integral.add (h:X.Integral) (k:Y.Integral):(X+Y).Integral:=by
  intro t
  apply le_antisymm ((X+Y).antitone (le_hceil t))
  apply cut_add_le.mpr
  intro u v l
  rw [← h u,← k v]
  apply le_cut_add
  rw [← hintCast_add]
  apply hintCast_le.mpr
  apply hceil_le.mpr
  rw [hintCast_add]
  exact l.trans (add_le_add (le_hceil u) (le_hceil v))
theorem ZOn.add (h:X.ZOn a b) (k:Y.ZOn c d):(X+Y).ZOn (a+c) (b+d):=
  ⟨h.integral.add k.integral,by rw [hintCast_add,hintCast_add]; exact h.within.add k.within⟩
theorem ZOn.add_cut (h:X.ZOn a b) [G.Small (ZSeg a b)] (l:a≤b) (Y:V.Flag)
    (t:(fixed ℤ)) :
    (X+Y).cut t=(OAI.NumberTheory.RankCircuits.HX.Obj.Sub.join (fun i:ZSeg a b=>X.cut (ZSeg.val i) ⊓ Y.cut (t - ZSeg.val i:(fixed ℤ)))):=by
  apply le_antisymm
  · apply cut_add_le.mpr
    intro u v e
    by_cases high:(b:(fixed ℝ))<u
    · rw [h.within.high high,bot_inf_eq]
      exact bot_le
    let i:=ZSeg.mk (max a (hceil u)) (le_max_left ..)
      (max_le l (hceil_le.mpr (le_of_not_gt high)))
    refine le_trans ?_ (Sub.le_join _ i)
    simp only [i,ZSeg.val_mk]
    apply inf_le_inf
    · rcases le_total a (hceil u) with ha|ha
      · rw [max_eq_right ha,h.integral u]
      · rw [max_eq_left ha,h.within.low le_rfl]; exact le_top
    · apply Y.antitone
      rw [hintCast_sub,sub_le_iff_le_add']
      exact e.trans (add_le_add (hceil_le.mp (le_max_right ..)) le_rfl)
  · refine Sub.join_le (fun i => ?_) ?_
    · apply le_cut_add
      rw [hintCast_sub]; exact le_of_eq (by ring)
    · refine lF fun I u hu => ?_
      have w:Plot (fun i=>ZSeg.val (u i)):=by
        unfold ZSeg.val
        exact plot_read _ _ _ (plot_push _ _ (plot_push _ _
          (plot_push _ _ (lA empty I) (lA a I)) (lA b I)) hu)
      have y:Plot (fun i=>t - ZSeg.val (u i)):=Lift.plot_map₂ (fun x y:ℤ=>x-y) (lA t I) w
      exact (((Sub.legal_inf.map (lA V I)).app (X.legal.map (Lift.plot_map (fun z:ℤ=>(z:ℝ)) w))).app
        (Y.legal.map (Lift.plot_map (fun z:ℤ=>(z:ℝ)) y)))
open ShelfModel Filter
private theorem repFloor {j:Stage} {x:Hy ℝ} {X:Sample→ℝ} (h:NSA.Rep j x X) :
    NSA.Rep j (hfloor x) (fun i => ⌊X i⌋):=by
  unfold hfloor
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty h)
private theorem leFloor {z:fixed ℤ} {x:fixed ℝ}:z≤hfloor x↔(z:fixed ℝ)≤x:=by
  obtain ⟨j,u,v,h,k⟩:=pair_rep_hy z x
  exact (ple h (repFloor k)).trans ((eventually_congr (.of_forall fun _=>Int.le_floor)).trans
    (ple (phint (α:=ℝ) h) k).symm)
private theorem lflo:Legal (fun x=>(hfloor x:fixed ℝ)):=
  lF fun I x hx=>Lift.plot_map (fun z:ℤ=>(z:ℝ)) (show Plot (fun i=>hfloor (x i)) by
    unfold hfloor
    exact plot_read _ _ _ (plot_push _ _ (lA empty I) hx))
def zfloor (X:V.Flag):V.Flag:=
  X.rescore (fun t=>hfloor t)
    (fun _ _ h=>hintCast_le.mpr (leFloor.mpr ((leFloor.mp le_rfl).trans h)))
    (by
      intro t h
      by_cases w:0≤(hfloor t:fixed ℝ)
      · exact h.of_between w (leFloor.mp le_rfl)
      have e:t<(hfloor t:fixed ℝ) + 1:=by
        obtain ⟨j,u,p⟩:=exists_rep_hy t
        exact (plt p (pa (phint (repFloor p)) (po j))).mpr (.of_forall fun _=>Int.lt_floor_add_one _)
      have v:=(h.neg.add G.mod_one).of_between (neg_nonneg.mpr (le_of_not_ge w)) (by linarith only [e])
      simpa only [neg_neg] using v.neg) lflo
theorem legal_zfloor:Legal (@zfloor G κ C):=by
  refine lF fun _ _ v=>pF fun _ r X x => ?_
  unfold zfloor
  exact (((((legal_rescore.map (v.reindex r)).app x).app lflo.plot).app
    (pP _)).app (pP _)).app (pP _)
theorem cut_zfloor (X:V.Flag) (t:(fixed ℝ)) :
    X.zfloor.cut t=X.cut (hceil t):=by
  apply cut_rescore_of
  intro u
  rw [← leFloor,hceil_le]
theorem integral_zfloor (X:V.Flag):X.zfloor.Integral:=by
  intro t; rw [cut_zfloor,cut_zfloor,hceil_coe]
theorem zOn_zfloor (h:X.Within a b):X.zfloor.ZOn a b where
  integral:=integral_zfloor X
  within:={
    low {t} l:=by rw [cut_zfloor]; exact h.low (hintCast_le.mpr (hceil_le.mpr l))
    high {t} l:=by rw [cut_zfloor]; exact h.high (l.trans_le (le_hceil t)) }
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Batch
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena
open NSA
variable {g:Scale} {A:Arena g} {V:A.Obj} {I:NSA.Obj.{0}}
namespace Batch
structure Arr (V:A.Obj) (I:NSA.Obj.{0}) where
  val:I→V.Pt
  legal:Legal val
instance:Law (Arr V I) ((internalSpace Dyn.{0}).hom A.ptSpace):=Law.pull Arr.val
instance:AllLegal (Arr V I):=⟨fun x=>x.legal⟩
theorem legal_mk:Legal (fun (V:A.Obj) f h=>(⟨f,h⟩:Arr V I)):=by
  (apply lF; intro α v _hv; apply pF; intro wdI2 wdR2 x hx; have _hv:=_hv.reindex wdR2; let v:=fun i=>v (wdR2 i); apply pF; intro wdI4 wdR4 h _hh; have _hv:=_hv.reindex wdR4; let v:=fun i=>v (wdR4 i); have hx:=hx.reindex wdR4; let x:=fun i=>x (wdR4 i))
  exact hx
theorem legal_val:Legal (fun (V:A.Obj) (x:Arr V I)=>x.val):=by
  (apply lF; intro α v _hv; apply pF; intro wdI2 wdR2 x hx; have _hv:=_hv.reindex wdR2; let v:=fun i=>v (wdR2 i))
  exact hx
instance:Add (Arr V I):=⟨fun x y=>⟨fun i=>x.val i + y.val i,lF fun _ _ h=>((A.legal_add.app (lL V)).map (x.legal.map h)).app (y.legal.map h)⟩⟩
instance:SMul g.R (Arr V I):=⟨fun a x=>⟨fun i=>a • x.val i,lF fun _ _ h=>((A.legal_smul.app (lL V)).app (lL a)).map (x.legal.map h)⟩⟩
instance:Max (Arr V I):=⟨fun x y=>⟨fun i=>x.val i ⊔ y.val i,lF fun _ _ h=>((A.legal_sup.app (lL V)).map (x.legal.map h)).app (y.legal.map h)⟩⟩
instance:Min (Arr V I):=⟨fun x y=>⟨fun i=>x.val i ⊓ y.val i,lF fun _ _ h=>((A.legal_inf.app (lL V)).map (x.legal.map h)).app (y.legal.map h)⟩⟩
instance:LE (Arr V I):=⟨fun x y=>x.val≤y.val⟩
instance:LT (Arr V I):=⟨fun x y=>x.val<y.val⟩
theorem val_inj:Function.Injective (fun x:Arr V I=>x.val):=by
  rintro ⟨⟩ ⟨⟩ h
  cases h
  rfl
instance:Lattice (Arr V I):=
  val_inj.lattice _ Iff.rfl Iff.rfl (fun _ _=>rfl) (fun _ _=>rfl)
def const (V:A.Obj) (a:g.R):Arr V I:=⟨fun _=>V.const a,lF fun _ _ _=>(lL (V.const a)).plot⟩
variable [HFinite I] [Nonempty I] [g.Small I]
def pair (X Y:Arr V I):g.R:=ravg (fun i=>(X.val i).pair (Y.val i))
def joint (X Y:Arr V I):Joint V.mass (const V) pair X Y:=
  letI:=Scale.Small.testable g I
  {
    Rep Z f:=∀ i,((X.val i).joint (Y.val i)).Rep (Z.val i) f
    AE p:=∀ i,((X.val i).joint (Y.val i)).AE p
    Stat a f:=∃ z:I→ g.R,Legal z ∧ a=ravg z ∧
      ∀ i,((X.val i).joint (Y.val i)).Stat (z i) f
    of_all h _:=Joint.of_all _ h
    mp hp hq i:=Joint.mp _ (hp i) (hq i)
    rep_X _:=Joint.rep_X _
    rep_Y _:=Joint.rep_Y _
    rep_const t i:=((X.val i).joint (Y.val i)).rep_const t
    rep_inf hz hu i:=Joint.rep_inf _ (hz i) (hu i)
    rep_sup hz hu i:=Joint.rep_sup _ (hz i) (hu i)
    rep_add hz hu i:=Joint.rep_add _ (hz i) (hu i)
    rep_smul t _ _ hz i:=Joint.rep_smul _ t (hz i)
    rep_le hz hu:=forall_congr' fun i=>Joint.rep_le _ (hz i) (hu i)
    stat_pair {Z f U k} hz hu:=⟨fun i=>(Z.val i).pair (U.val i),
      lF fun _ _ h=>((A.legal_pairing.app (lL V)).map (Z.legal.map h)).app (U.legal.map h),rfl,fun i=>Joint.stat_pair _ (hz i) (hu i)⟩
    stat_mass:=⟨fun _=>V.mass,lF fun _ _ _=>(lL V.mass).plot,(ravg_const (I:=I) V.mass).symm,fun _=>Joint.stat_mass _⟩
    stat_add:=by
      rintro _ _ _ _ ⟨x,lx,rfl,hx⟩ ⟨y,ly,rfl,hy⟩
      exact ⟨_,lF fun _ _ h=>((Scale.legal_add (G:=g)).map (lx.map h)).app (ly.map h),(ravg_add (I:=I) lx ly).symm,fun i=>Joint.stat_add _ (hx i) (hy i)⟩
    stat_mul:=by
      rintro a _ _ ⟨x,lx,rfl,hx⟩
      exact ⟨_,lF fun _ _ h=>((Scale.legal_mul (G:=g)).app (lL a)).map (lx.map h),(ravg_mul (I:=I) _ lx).symm,fun i=>Joint.stat_mul _ a (hx i)⟩
    stat_le:=by
      rintro _ _ _ _ ⟨x,lx,rfl,hx⟩ ⟨y,ly,rfl,hy⟩ h
      apply ravg_mono lx ly
      intro i
      exact Joint.stat_le _ (hx i) (hy i) (h i)
    strict:=by
      rintro _ _ _ _ ⟨x,lx,rfl,hx⟩ ⟨y,ly,rfl,hy⟩ h b i
      have q (j:I):x j≤y j:=Joint.stat_le _ (hx j) (hy j) (h j)
      exact Joint.strict _ (hx i) (hy i) (h i)
        (le_of_not_gt (fun f=>b.not_gt (ravg_lt (I:=I) lx ly q ⟨i,f⟩)))
  }
end Batch
instance:RLaw (Batch.Arr V I) A.rSpace.tuple:=RLaw.pull Batch.Arr.val
section
variable {J:NSA.Obj.{3}} {v:J→A.Obj} {x:∀ j,Batch.Arr (v j) I}
theorem Batch.rich_val (hx:Richly x):Richly (fun j=>(x j).val):=
  ⟨hx.legal,hx.live⟩
theorem Batch.rich_arr (hx:Richly (fun j=>(x j).val)):Richly x:=
  ⟨hx.legal,hx.live⟩
end
private theorem Batch.Arr.val_pair (x y:Batch.Arr V I) :
    Legal (fun i=>(x.val i).pair (y.val i)):=
  lF fun _ _ h=>((A.legal_pairing.app (lL V)).map (x.legal.map h)).app (y.legal.map h)
private theorem Batch.Arr.val_sum (x y u v:Batch.Arr V I) :
    Legal (fun i=>(x.val i).pair (y.val i)+(u.val i).pair (v.val i)):=
  lF fun _ _ h=>(Scale.legal_add.map ((x.val_pair y).map h)).app ((u.val_pair v).map h)
private theorem Batch.petitVal {J:NSA.Obj.{3}} {v:J→A.Obj}
    {x:∀ i,Batch.Arr (v i) I} {k:J→I} (hv:Petit v) (hx:Petit x) (hk:Petit k) :
    Petit (fun i=>(x i).val (k i)):=by
  refine ⟨lF fun _ _ h=>((Batch.legal_val.map (hv.legal.map h)).app
    (hx.legal.map h)).app (hk.legal.map h),?_⟩
  refine (hv.small.and (hx.small.and hk.small)).mp ?_
  intro i j h
  have d:∀ {V W:A.Obj} {a:Batch.Arr V I} {b:Batch.Arr W I} {s t:I},
      V=W→HEq a b→HEq s t→HEq (a.val s) (b.val t):=by
    rintro _ _ _ _ _ _ rfl e b
    rw [eq_of_heq e,eq_of_heq b]
  exact d (eq_of_heq h.1) h.2.1 h.2.2
set_option maxHeartbeats 1400000 in
def batch (A:Arena g) (I:NSA.Obj.{0}) [HFinite I] [Nonempty I] [g.Small I] :
    Arena g:=
  letI:=Scale.Small.testable g I
  {
    Obj:=A.Obj
    Pt V:=Batch.Arr V I
    objSpace:=A.objSpace
    ptSpace:=(internalSpace Dyn.{0}).hom A.ptSpace
    weight:=A.weight
    constant:=Batch.const
    pairing:=Batch.pair
    legal_weight:=A.legal_weight
    legal_constant:=by
      change Legal (fun (V:A.Obj) (a:g.R) (_:I)=>V.const a)
      exact lF fun _ _ v=>pF fun _ r _ a =>
        pF fun _ s _ _=>((A.legal_constant.map (v.reindex r)).app a).reindex s
    legal_pairing:=by
      refine lF fun _ _ v=>pF fun _ r _ x=>pF fun P t _ y => ?_
      have k:=((v.reindex r).reindex t)
      have l:=(Batch.legal_val.map k).app (x.reindex t)
      have m:=(Batch.legal_val.map k).app y
      have u:=(((legal_ravg (g:=g)).map (lA I P)).app
        (lA (inferInstance:Testable I) P)).app (lA (inferInstance:HFinite I) P)
      unfold Batch.pair
      refine (u.app (lA (inferInstance:Nonempty I) P)).app ?_
      exact pF fun _ d _ i=>((A.legal_pairing.map (k.reindex d)).app
        ((l.reindex d).app i)).app ((m.reindex d).app i)
    legal_sup:=by
      change Legal (fun (V:A.Obj) (x y:Batch.Arr V I) i=>x.val i ⊔ y.val i)
      refine lF fun _ _ v=>pF fun _ r _ x=>pF fun _ t _ y =>
        pF fun _ d _ i => ?_
      exact ((A.legal_sup.map (((v.reindex r).reindex t).reindex d)).app
        (((x.reindex t).reindex d).app i)).app ((y.reindex d).app i)
    legal_inf:=by
      change Legal (fun (V:A.Obj) (x y:Batch.Arr V I) i=>x.val i ⊓ y.val i)
      refine lF fun _ _ v=>pF fun _ r _ x=>pF fun _ t _ y =>
        pF fun _ d _ i => ?_
      exact ((A.legal_inf.map (((v.reindex r).reindex t).reindex d)).app
        (((x.reindex t).reindex d).app i)).app ((y.reindex d).app i)
    legal_add:=by
      change Legal (fun (V:A.Obj) (x y:Batch.Arr V I) i=>x.val i + y.val i)
      refine lF fun _ _ v=>pF fun _ r _ x=>pF fun _ t _ y =>
        pF fun _ d _ i => ?_
      exact ((A.legal_add.map (((v.reindex r).reindex t).reindex d)).app
        (((x.reindex t).reindex d).app i)).app ((y.reindex d).app i)
    legal_smul:=by
      change Legal (fun (V:A.Obj) (a:g.R) (x:Batch.Arr V I) i=>a • x.val i)
      refine lF fun _ _ v=>pF fun _ r _ a=>pF fun _ t _ x =>
        pF fun _ d _ i => ?_
      exact ((A.legal_smul.map (((v.reindex r).reindex t).reindex d)).app
        ((a.reindex t).reindex d)).app ((x.reindex d).app i)
    joint_nonempty x y:=⟨Batch.joint x y⟩,add_mono h k i:=A.add_mono (h i) (k i)
    superadd X Y Z:=by
      unfold Batch.pair
      rw [← ravg_add (X.val_pair Z) (Y.val_pair Z)]
      exact ravg_mono (X.val_sum Z Y Z) ((X+Y).val_pair Z) (fun i=>A.superadd ..)
    sort_mono X Y Z U:=by
      unfold Batch.pair
      rw [← ravg_add (X.val_pair Y) (Z.val_pair U),
        ← ravg_add ((X ⊓ Z).val_pair (Y ⊓ U)) ((X ⊔ Z).val_pair (Y ⊔ U))]
      exact ravg_mono (X.val_sum Y Z U) ((X ⊓ Z).val_sum (Y ⊓ U) (X ⊔ Z) (Y ⊔ U))
        (fun i=>A.sort_mono ..)
    rSpace:=A.rSpace.tuple
    petit_ambient hx:=
      A.petit_ambient ((Batch.rich_val hx).eval (k:=fun _=>(inferInstance:Nonempty I).some)
        (Petit.of_knotted (Knotted.const _) (legalK _)))
    rich_petit {_ _ x} hv hx:=by
      apply Batch.rich_arr
      change Richly (fun j k=>(x j).val k)
      refine Richly.tuple (Petit.of_knotted (Knotted.const I) (legalK _)) fun _ r hr k hk => ?_
      exact A.rich_petit (hv.pull r hr) (Batch.petitVal (hv.pull r hr) (hx.pull r hr) hk)
    rich_add {_ _ x y} hx hy:=by
      apply Batch.rich_arr
      change Richly (fun j k=>(x j).val k + (y j).val k)
      refine Richly.tuple (Batch.rich_val hx).petit_index fun _ r hr k hk => ?_
      exact A.rich_add (((Batch.rich_val hx).pull r hr).eval hk) (((Batch.rich_val hy).pull r hr).eval hk)
    rich_sup {_ _ x y} hx hy:=by
      apply Batch.rich_arr
      change Richly (fun j k=>(x j).val k ⊔ (y j).val k)
      refine Richly.tuple (Batch.rich_val hx).petit_index fun _ r hr k hk => ?_
      exact A.rich_sup (((Batch.rich_val hx).pull r hr).eval hk) (((Batch.rich_val hy).pull r hr).eval hk)
    rich_inf {_ _ x y} hx hy:=by
      apply Batch.rich_arr
      change Richly (fun j k=>(x j).val k ⊓ (y j).val k)
      refine Richly.tuple (Batch.rich_val hx).petit_index fun _ r hr k hk => ?_
      exact A.rich_inf (((Batch.rich_val hx).pull r hr).eval hk) (((Batch.rich_val hy).pull r hr).eval hk)
    rich_smul {_ _ x a} ha hx:=by
      apply Batch.rich_arr
      change Richly (fun j k=>a j • (x j).val k)
      refine Richly.tuple (Batch.rich_val hx).petit_index fun _ r hr k hk => ?_
      exact A.rich_smul (ha.pull r hr) (((Batch.rich_val hx).pull r hr).eval hk)
    twoway_pairing {J v x y} hx hy:=by
      unfold Batch.pair ravg Pt.pair
      refine RichRules.rexpect_twoway (D:=fun _:J=>I) (isInternal_const _ _)
        (isInternal_const _ (HDist.unif I)).boxed ?_
      intro L r hr k hk
      have z:=hk.petit (Knotted.const I)
      exact A.twoway_pairing (((Batch.rich_val hx).pull r hr).eval z) (((Batch.rich_val hy).pull r hr).eval z)
    bounded:=by
      intro P v X lv lx
      obtain ⟨b,p,h⟩:=Pt.bounded (v:=fun k:((OAI.NumberTheory.RankCircuits.NSA.ProdObj P I))=>v (ifst k))
        (x:=fun k=>(X (ifst k)).val (isnd k)) (lF fun _ _ h=>lv.map (legal_ifst.map h))
        (by
          refine lF fun _ _ h => ?_
          have p:=legal_ifst.map h
          exact ((Batch.legal_val.map (lv.map p)).app (lx.map p)).app (legal_isnd.map h))
      have t (j:P) (i:I):((X j).val i).box b:=by
        specialize h (ipair j i)
        rwa [ifst_ipair,isnd_ipair] at h
      exact ⟨b,p,fun j=>⟨fun i=>(t j i).1,fun i=>(t j i).2⟩⟩ }
def Obj.batch (V:A.Obj) (I:NSA.Obj.{0}) [HFinite I] [Nonempty I] [g.Small I] :
    (A.batch I).Obj:=V
variable [HFinite I] [Nonempty I] [g.Small I]
@[simp] theorem Obj.mass_batch:(V.batch I).mass=V.mass:=rfl
def Pt.atIdx (X:(V.batch I).Pt):I→V.Pt:=Batch.Arr.val X
def Obj.pack (V:A.Obj) (Y:I→V.Pt) (h:Legal Y):(V.batch I).Pt:=⟨Y,h⟩
theorem Obj.legal_pack :
    Legal (fun (V:A.Obj) (Y:I→V.Pt) h=>V.pack Y h):=
  Batch.legal_mk
theorem Obj.legal_batch:Legal (fun (V:A.Obj)=>V.batch I):=by
  (apply lF; intro p v hv)
  exact hv
namespace Pt
theorem legal_atIdx :
    Legal (fun (V:A.Obj) (X:(V.batch I).Pt)=>X.atIdx):=
  Batch.legal_val
section
variable {J:NSA.Obj.{3}} {v:J→A.Obj}
theorem rich_atIdx {x:∀ j,((v j).batch I).Pt} (hx:Richly x) :
    Richly (fun j=>(x j).atIdx):=
  Batch.rich_val (x:=x) hx
theorem rich_pack {y:∀ j,I→(v j).Pt}
    (hy:Richly (fun j k=>y j k)) (h:∀ j,Legal (y j)) :
    Richly (fun j=>(v j).pack (y j) (h j)):=
  ⟨hy.legal,hy.live⟩
end
@[simp] theorem atIdx_pack (Y:I→V.Pt) (h:Legal Y) :
    (V.pack Y h).atIdx=Y:=rfl
variable (X Y:(V.batch I).Pt) (a:g.R) (i:I)
theorem batch_ext (h:∀ i,X.atIdx i=Y.atIdx i):X=Y:=
  Batch.val_inj (funext h)
@[simp] theorem atIdx_const:((V.batch I).const a).atIdx i=V.const a:=rfl
@[simp] theorem atIdx_zero:(0:(V.batch I).Pt).atIdx i=0:=rfl
@[simp] theorem atIdx_add:(X+Y).atIdx i=X.atIdx i + Y.atIdx i:=rfl
@[simp] theorem atIdx_sup:(X ⊔ Y).atIdx i=X.atIdx i ⊔ Y.atIdx i:=rfl
@[simp] theorem atIdx_inf:(X ⊓ Y).atIdx i=X.atIdx i ⊓ Y.atIdx i:=rfl
@[simp] theorem atIdx_smul:(a • X).atIdx i=a • X.atIdx i:=rfl
@[simp] theorem atIdx_shift:(X.shift a).atIdx i=(X.atIdx i).shift a:=rfl
@[simp] theorem atIdx_clip:(X.clip a).atIdx i=(X.atIdx i).clip a:=rfl
@[simp] theorem atIdx_seg:(X.seg Y a).atIdx i=(X.atIdx i).seg (Y.atIdx i) a:=rfl
theorem batch_le_iff:X≤Y↔∀ i,X.atIdx i≤Y.atIdx i:=Iff.rfl
theorem batch_box_iff:X.box a↔∀ i,(X.atIdx i).box a:=
  forall_and.symm
theorem batch_pair:X.pair Y=ravg fun i=>(X.atIdx i).pair (Y.atIdx i):=rfl
end Pt
end OAI.NumberTheory.RankCircuits.Arena
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Pi
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
namespace NSA.Grain
variable {G:Scale} {κ:HX.Sig G} {I:Obj.{0}} [G.Small I]
open ShelfModel Filter
set_option maxHeartbeats 800000 in
def gatherPoints (s:I→Grain G):HFinset (fixed ℝ):=
  letI:=G.small_hFinite I
  Prog.read ((e:((e:((_:PUnit.{1}) × Type)) × Finset e.2)) × (e.1.2→Finset ℝ))
    (fun _=>Finset ℝ) (fun e=>e.1.2.biUnion e.2)
    (push ((e:((_:PUnit.{1}) × Type)) × Finset e.2) (fun e=>e.1.2→Finset ℝ) (Arr I (HFinset (fixed ℝ)))
      (push ((_:PUnit.{1}) × Type) (fun e=>Finset e.2) (HFinset I)
        (push _ (fun _=>Type) (fixed Type) empty I) (HFinset.univ I))
      (opack (fun i=>(s i).points))) (HFinset (fixed ℝ)) (by
        obtain ⟨j,A,u⟩:=exists_rep_hy I
        obtain ⟨r,U,h⟩:=(rep_hFinset u).exists_rep (HFinset.univ I)
        obtain ⟨w,F,q⟩:=(rep_arr (u.reidx r) (rep_hFinset (rep_std r.stage ℝ))).exists_rep
          (opack (fun i=>(s i).points))
        exact fits _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
          (models_push _ _ _ _ _ _ _ models_empty ((u.reidx r).reidx w)) (h.reidx w)) q)
          (rep_hFinset (rep_std w.stage ℝ)))
private theorem repGather (s:I→Grain G) {j:Stage} {a:Sample→Type} (h:Rep j I a)
    {u:∀ i,Finset (a i)} (v:Rep j (HFinset.allS I (G.small_hFinite I).out) u)
    {f:∀ i,a i→Finset ℝ} (w:Rep j (opack fun i=>(s i).points) f) :
    Rep j (gatherPoints s) (fun i=>(u i).biUnion (f i)):=by
  unfold gatherPoints
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty h) v) w)
set_option maxHeartbeats 800000 in
theorem mem_gatherPoints {s:I→Grain G} (l:Legal s) {x:(fixed ℝ)} :
    x∈gatherPoints s↔∃ i,x∈s i:=by
  letI:=G.small_hFinite I
  letI:=Scale.Small.testable G I
  let f:=opack fun i=>(s i).points
  have e:∀ i,f i=(s i).points:=opack_apply (lF fun _ _ h=>legal_points.map (l.map h))
  change _↔∃ i,x∈(s i).points
  simp only [← e]
  obtain ⟨j,A,ha⟩:=exists_rep_hy I
  obtain ⟨r,F,hf⟩:=(rep_arr ha (rep_hFinset (rep_std j ℝ))).exists_rep f
  obtain ⟨t,X,hx⟩:=(rep_std r.stage ℝ).exists_rep x
  obtain ⟨w,_,hw⟩:=reindex_of_eventually ((rep_finite ((ha.reidx r).reidx t)).mp (G.small_hFinite I).out)
  have a:=((ha.reidx r).reidx t).reidx w
  have fp:=(hf.reidx t).reidx w
  have xp:=hx.reidx w
  have g:=repGather s a (HFinset.rep_allS a (G.small_hFinite I).out hw) fp
  have m:=tr_ex _ _ (fun i:I=>x∈f i) (fun j i=>X (w j)∈F (t (w j)) i) a
    (fun _ u _ hi=>HFinset.rep_mem (rep_std u.stage ℝ)
      (rep_ieval (a.reidx u) (rep_hFinset (rep_std u.stage ℝ)) (fp.reidx u) hi) (xp.reidx u))
  refine (HFinset.rep_mem (rep_std w.stage ℝ) g xp).trans (Iff.trans ?_ m.symm)
  exact Filter.eventually_congr (.of_forall fun i=>by
    letI:=hw i
    letI:=Fintype.ofFinite (A (r (t (w i))))
    simp [Finset.mem_biUnion])
set_option maxHeartbeats 1000000 in
theorem gatherLight {s:I→Grain G} (l:Legal s):G.Light (gatherPoints s):=by
  letI:=G.small_hFinite I
  letI:=Scale.Small.testable G I
  let f:=opack fun i=>(s i).points
  have e:∀ i,f i=(s i).points:=opack_apply (lF fun _ _ h=>legal_points.map (l.map h))
  constructor
  have m:G.Mod (hsum fun i=>HFinset.card (f i)):=by
    refine heval_mod.{0} _ ?_ (fun i _=>by rw [e]; exact (s i).light.1)
    refine lF fun P _ h => ?_
    exact Lift.plot_map (fun n:ℕ=>(n:ℝ)) (plot_read _ _ _
      (plot_push _ _ (plot_push _ _ (lA empty P) (lA (fixed ℝ) P))
        ((lC f).map h)))
  obtain ⟨j,A,ha⟩:=exists_rep_hy I
  obtain ⟨r,F,hf⟩:=(rep_arr ha (rep_hFinset (rep_std j ℝ))).exists_rep f
  obtain ⟨t,_,ht⟩:=reindex_of_eventually ((rep_finite (ha.reidx r)).mp (G.small_hFinite I).out)
  have a:=(ha.reidx r).reidx t
  have fp:=hf.reidx t
  have u:=HFinset.rep_allS a (G.small_hFinite I).out ht
  have g:=phnat (α:=ℝ) (HFinset.rep_card (rep_std t.stage ℝ) (repGather s a u fp))
  have k:=rep_heval a (HMeasure.rep_count a u) (fun i=>(HFinset.card (f i):fixed ℝ))
    (fun j i=>((F (t j) i).card:ℝ)) (fun _ w _ h =>
      phnat (HFinset.rep_card (rep_std w.stage ℝ)
        (rep_ieval (a.reidx w) (rep_hFinset (rep_std w.stage ℝ)) (fp.reidx w) h)))
  exact m.of_between ((ple (pz _) g).mpr (.of_forall fun i=>by positivity))
    ((ple g k).mpr (.of_forall fun i=>by
      rw [FMeasure.eval_count]
      exact_mod_cast Finset.card_biUnion_le))
def gather (s:I→Grain G) (l:Legal s:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]):Grain G:=
  have:=gatherLight l
  ⟨gatherPoints s ∪ {0},inferInstance,
    ⟨0,HFinset.mem_union.mpr (.inr (by simp))⟩,
    fun {x} h=>by
      rcases HFinset.mem_union.mp h with h|h
      · obtain ⟨i,k⟩:=(mem_gatherPoints l).mp h
        exact (s i).mod k
      · rw [HFinset.mem_singleton.mp h]; exact G.mod_zero⟩
set_option maxHeartbeats 350000 in
theorem legal_gather:Legal (@gather G):=by
  refine lF fun _ J h=>pF fun _ r d _=>pF fun _ t x hx =>
    pF fun P w _ _ => ?_
  let K:=fun i=>J (r (t (w i)))
  letI:∀ i, G.Small (K i):=fun i=>d (t (w i))
  letI:∀ i, HFinite (K i):=fun i=>G.small_hFinite (K i)
  letI:∀ i, Testable (K i):=fun i=>Scale.Small.testable G (K i)
  have k:Plot K:=((h.reindex r).reindex t).reindex w
  have o:Plot (fun i=>opack (fun j=>(x (w i) j).points)):=plot_opack k (lA (HFinset (fixed ℝ)) P)
    (pF fun _ a _ m=>legal_points.map (((hx.reindex w).reindex a).app m))
  have b:Plot (fun i=>gatherPoints (x (w i))):=by
    unfold gatherPoints
    exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
      (lA empty P) k) (Scale.plot_univ k)) o)
  change Plot (fun i=>gatherPoints (x (w i)) ∪ ({0}:HFinset (fixed ℝ)))
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (lA empty P) (lA (fixed ℝ) P)) b) (lA ({0}:HFinset (fixed ℝ)) P))
theorem subset_gather (s:I→Grain G) (i:I) (l:Legal s:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]) :
    s i ⊆ gather s l:=
  fun _ h=>HFinset.mem_union.mpr (.inl ((mem_gatherPoints l).mpr ⟨i,h⟩))
end NSA.Grain
namespace HX.Obj.Flag
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {I:NSA.Obj.{0}} [G.Small I] {A:I→C.Obj}
theorem shared {x:∀ i,(A i).Flag} (l:Legal x) :
    ∃ s,∀ i,(x i).On s:=
  letI:=Scale.Small.testable G I
  let ⟨s,ls,h⟩:=grains l
  ⟨_,fun i=>(h i).mono (Grain.subset_gather s i ls)⟩
private theorem piCuts {x:∀ i,(A i).Flag} (l:Legal A) (k:Legal x) (t:fixed ℝ) :
    Legal (fun i=>(x i).cut t):=
  lF fun P _ h=>((legal_cut.map (l.map h)).app (k.map h)).app (lA t P)
theorem grained_pi {x:∀ i,(A i).Flag} {s:Grain G} (h:∀ i,(x i).On s)
    (l:Legal A) (lx:Legal x) :
    Grained (fun t=>Sub.pi (fun i=>(x i).cut t)) s where
  le k:=Sub.pi_mono (fun i=>(h i).le k) l (piCuts l lx _)
  full k:=by rw [funext fun i=>(h i).full k,Sub.pi_top l]
  empty k:=by rw [funext fun i=>(h i).empty k,Sub.pi_bot]
def pi (x:∀ i,(A i).Flag) (l:Legal A:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]) (lx:Legal x:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]) :
    ((OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun i=>A i))).Flag where
  cut t:=Sub.pi fun i=>(x i).cut t
  legal:=by
    refine lF fun P _ h => ?_
    exact (((Sub.legal_pi.map (lA I P)).app (pP _)).app (l P)).app
      (pF fun _ r _ a=>((legal_cut.map (l.map a)).app (lx.map a)).app (h.reindex r))
  support:=let ⟨_,h⟩:=shared lx; ⟨_,grained_pi h l lx⟩
variable {x y:∀ i,(A i).Flag} {l:Legal A} {lx:Legal x} {ly:Legal y}
@[simp] theorem cut_pi (t):(pi x l lx).cut t=Sub.pi fun i=>(x i).cut t:=rfl
theorem on_pi {s} (h:∀ i,(x i).On s):(pi x l lx).On s:=grained_pi h l lx
theorem within_pi {a b} (h:∀ i,(x i).Within a b):(pi x l lx).Within a b where
  low k:=by rw [cut_pi,funext fun i=>(h i).low k,Sub.pi_top l]
  high k:=by rw [cut_pi,funext fun i=>(h i).high k,Sub.pi_bot]
set_option maxHeartbeats 650000 in
theorem legal_pi:Legal (@pi G κ C):=by
  refine lF fun _ J j=>pF fun _ r d _=>pF fun _ t Y b =>
    pF fun _ v z c=>pF fun _ u l _=>pF fun P w k _ => ?_
  let I:=fun i=>J (r (t (v (u (w i)))))
  letI:∀ i,G.Small (I i):=fun i=>d (t (v (u (w i))))
  letI:∀ i, Testable (I i):=fun i=>Scale.Small.testable G (I i)
  have a:Plot I:=((((j.reindex r).reindex t).reindex v).reindex u).reindex w
  have y:=((b.reindex v).reindex u).reindex w
  have p:=(c.reindex u).reindex w
  obtain ⟨s,ls,h⟩:=select2 a.asLegal (fun i m q=>(z (u (w i)) m).On q)
    (fun _ _ _ lt _ li=>grains (lF fun _ _ g =>
      (p.asLegal.map (lt.map g)).app (li.map g)))
  have q:=plot_iff_legal.mpr ls
  refine plot_of (fun i=>Grain.gather (s i) (q.legal i)) (fun i => ?_) ?_ ?_
  · exact on_pi fun m=>(h i m).mono (Grain.subset_gather _ m (q.legal i))
  · refine pF fun _ e _ o => ?_
    exact (((Sub.legal_pi.map (a.reindex e)).app (pP _)).app (y.reindex e)).app
      (pF fun _ f _ m=>((legal_cut.map (((y.reindex e).reindex f).app m)).app
        (((p.reindex e).reindex f).app m)).app (o.reindex f))
  · exact lF fun _ _ m=>(((Grain.legal_gather.map (a.asLegal.map m)).app
      (pP _)).app (ls.map m)).app (pP _)
theorem over_pi:(pi x l lx).over (pi y l ly)=Scale.sum fun i=>(x i).over (y i):=by
  letI:=G.small_hFinite I
  letI:=Scale.Small.testable G I
  have d:Legal (fun i=>(x i).overDensity (y i)):=
    lF fun _ _ a=>((legal_overDensity.map (l.map a)).app (lx.map a)).app (ly.map a)
  rw [over_layer,funext fun i=>over_layer (x i) (y i)]
  refine Eq.trans ?_ (Piece.integral_mix (HMeasure.count (HFinset.univ I)) _ d)
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [overDensity_val,cut_pi,Piece.Layer.mix_val]
  exact Sub.leak_pi _ _ l (piCuts l lx t) (piCuts l ly t)
set_option maxHeartbeats 750000 in
theorem lift_pi (h:(Obj.pi A).Sub→G.R) (f:∀ i,(A i).Sub→G.R)
    (e:∀ u:∀ i,(A i).Sub,Legal u→ h (Sub.pi u)=Scale.sum (fun i=>f i (u i)))
    (lh:Legal h:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]) (lf:Legal f:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]) :
    (pi x l lx).lift h=Scale.sum fun i=>(x i).lift (f i):=by
  letI:=G.small_hFinite I
  letI:=Scale.Small.testable G I
  have k (i:I):=lf.app (lA i)
  have d:Legal (fun i=>(x i).density (f i) (k i)):=
    lF fun _ _ a=>(((legal_density.map (l.map a)).app (lx.map a)).app
      (lf.map a)).app (pP _)
  rw [lift_layer _ _ lh,funext (fun i=>lift_layer (x i) (f i) (k i))]
  let μ:=HMeasure.count (HFinset.univ I)
  refine Eq.trans ?_ (Piece.integral_mix μ _ d)
  apply congrArg Piece.integral
  apply Piece.ext
  intro t
  simp only [density_val,cut_pi,cut_zero,Piece.Layer.mix_val]
  have law:Legal (fun i=>f i (if t≤0 then ⊤ else ⊥)):=by
    by_cases v:t≤0
    · simp only [if_pos v]
      exact lF fun _ _ a=>(lf.map a).app (Sub.legal_top.map (l.map a))
    · simp only [if_neg v]
      exact lF fun _ _ a=>(lf.map a).app (Sub.legal_bot.map (l.map a))
  rw [reval_sub μ (lF fun _ _ a=>(lf.map a).app ((piCuts l lx t).map a)) law,
    e _ (piCuts l lx t)]
  congr 1
  split
  · rw [← Sub.pi_top l]
    exact e _ (lF fun _ _ a=>Sub.legal_top.map (l.map a))
  · rw [← Sub.pi_bot (A:=A)]
    exact e _ (lF fun _ _ a=>Sub.legal_bot.map (l.map a))
theorem tr_pi:(pi x l lx).tr=Scale.sum fun i=>(x i).tr:=
  lift_pi _ _ (fun u h=>Sub.dim_pi u l h) (Sub.legal_dim.app (lA _))
    (lF fun _ _ a=>Sub.legal_dim.map (l.map a))
theorem moment_pi (u:∀ i,(A i).Sub) (lu:Legal u:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]) :
    (pi x l lx).moment (Sub.pi u)=Scale.sum fun i=>(x i).moment (u i):=by
  unfold moment
  refine lift_pi _ _ (fun w hw => ?_) ?_ ?_
  · rw [← Sub.pi_inf (U:=u) (V:=w) l lu hw]
    exact Sub.dim_pi _ l (lF fun _ _ a =>
      ((Sub.legal_inf.map (l.map a)).app (lu.map a)).app (hw.map a))
  · exact lF fun P _ a=>(Sub.legal_dim.map (lA _ P)).app
      (((Sub.legal_inf.map (lA _ P)).app (lA (Sub.pi u) P)).app a)
  · exact lF fun _ _ a=>pF fun _ r _ w =>
      (Sub.legal_dim.map ((l.map a).reindex r)).app
        (((Sub.legal_inf.map ((l.map a).reindex r)).app ((lu.map a).reindex r)).app w)
theorem pair_pi:(pi x l lx).pair (pi y l ly)=Scale.sum fun i=>(x i).pair (y i):=by
  unfold pair
  exact lift_pi _ _ (fun u h=>moment_pi u h) (legal_moment_at _)
    (lF fun _ _ a=>(legal_moment.map (l.map a)).app (ly.map a))
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.Bisq.Halves
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Flag
open ShelfModel Filter
private theorem bisMod (G:Scale):G.Mod (1/2):=
  G.mod_one.of_between (by norm_num) (by norm_num)
private theorem bisRes (G:Scale):G.res (1/2)=1/2:=by
  have e:=G.res_add (bisMod G) (bisMod G)
  rw [show (1/2+1/2:Hy ℝ)=1 by norm_num,G.res_one] at e
  linarith
private theorem bisRep (j:Stage):NSA.Rep j (1/2:Hy ℝ) (fun _=>(1/2:ℝ)):=
  pd (po (α:=ℝ) j) (rep_std j (2:ℝ))
def halve (X Y:V.Flag) (u:fixed Bool):V.Flag:=
  (((X + Y).scale (1/2) (bisMod G)).shift (if u=std true then 1/2 else 0)
    (by split; exact bisMod G; exact G.mod_zero)).zfloor
theorem legal_halve:Legal (halve (V:=V)):=by
  refine lF fun _ _ x=>pF fun _ r _ y=>pF fun P w _ z => ?_
  have v:=lA V P
  have a:=((legal_add.map v).app ((x.reindex r).reindex w)).app (y.reindex w)
  have b:=(((legal_scale.map v).app a).app (lA (1/2:Hy ℝ) P)).app
    (pP fun _=>bisMod G)
  have m:=((legal_internal_eq.map (lA (fixed Bool) P)).app z).app (lA (std true) P)
  exact (legal_zfloor.map v).app ((((legal_shift.map v).app b).app
    (plot_ite m (lA (1/2:Hy ℝ) P) (lA 0 P))).app (pP _))
variable {X Y:V.Flag} {a b:(fixed ℤ)}
set_option maxHeartbeats 490000 in
theorem ZOn.halve (hx:X.ZOn a b) (hy:Y.ZOn a b) (u) :
    (X.halve Y u).ZOn a b:=by
  have t:((X + Y).scale (1/2) (bisMod G)).Within a b:=
    ((hx.within.add hy.within).scale (1/2) (bisMod G)).mono
      (by rw [max_eq_left (by norm_num)]; linarith)
      (by rw [max_eq_left (by norm_num)]; linarith)
  refine ⟨integral_zfloor _,⟨?_,?_⟩⟩
  · intro r l; rw [Flag.halve,cut_zfloor,cut_shift]
    refine t.low ?_
    have w:=hceil_le.mpr l
    have:(hceil r:Hy ℝ)≤a:=hintCast_le.mpr w
    split <;> linarith
  · intro r l; rw [Flag.halve,cut_zfloor,cut_shift]
    refine t.high ?_
    have w:=hint_lt.mp (lt_of_not_ge (fun h=>l.not_ge (hceil_le.mp h)))
    have p:(b:Hy ℝ)+1≤hceil r:=by simpa only [hintCast_add,hintCast_one] using (hintCast_le (α:=ℝ)).mpr w
    split <;> linarith
private theorem turnR (t:ℝ) :
    let a:= ⌈(⌈t - 1/2⌉:ℝ) / (1/2)⌉
    let b:= ⌈((⌈t⌉:ℝ) - 1/2) / (1/2)⌉
    let c:= ⌈t / (1/2)⌉
    let d:= ⌈(t - 1/2) / (1/2)⌉
    (a=c ∧ b=d) ∨ (a=d ∧ b=c):=by
  dsimp only
  obtain ⟨n,h⟩:∃ n:ℤ,⌈t⌉ = n:=⟨_,rfl⟩
  have e:=Int.ceil_eq_iff.mp h
  by_cases g:(n:ℝ) - 1/2<t
  · left
    rw [h,show ⌈t - 1 / 2⌉ = n by rw [Int.ceil_eq_iff]; constructor <;> linarith]
    refine ⟨Eq.trans (b:=2*n) ?_ (Eq.symm ?_),Eq.trans (b:=2*n-1) ?_ (Eq.symm ?_)⟩
    all_goals rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  · right
    rw [h,show ⌈t - 1 / 2⌉ = n-1 by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith]
    refine ⟨Eq.trans (b:=2*n-2) ?_ (Eq.symm ?_),Eq.trans (b:=2*n-1) ?_ (Eq.symm ?_)⟩
    all_goals rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
private theorem turn (t:(fixed ℝ)) :
    let a:=hceil ((hceil (t - 1/2):(fixed ℝ)) / (1/2))
    let b:=hceil (((hceil t:(fixed ℝ)) - 1/2) / (1/2))
    let c:=hceil (t / (1/2))
    let d:=hceil ((t - 1/2) / (1/2))
    (a=c ∧ b=d) ∨ (a=d ∧ b=c):=by
  obtain ⟨j,T,h⟩:=exists_rep_hy t
  have k:=bisRep j
  have a:=rep_whole (pd (phint (α:=ℝ) (rep_whole (ps h k))) k)
  have b:=rep_whole (pd (ps (phint (α:=ℝ) (rep_whole h)) k) k)
  have c:=rep_whole (pd h k)
  have d:=rep_whole (pd (ps h k) k)
  exact (tr_or _ _ _ _ (tr_and _ _ _ _ (a.eq_iff c) (b.eq_iff d))
    (tr_and _ _ _ _ (a.eq_iff d) (b.eq_iff c))).mpr (.of_forall fun i=>turnR (T i))
def selfLeak (X:V.Flag) (f:V.End):=X.leak f X
theorem legal_selfLeak:Legal (selfLeak (V:=V)):=by
  refine lF fun _ _ x=>pF fun P r _ f => ?_
  have v:=lA V P
  exact ((((legal_leak.map v).app v).app (x.reindex r)).app f).app (x.reindex r)
set_option maxHeartbeats 650000 in
theorem Integral.halve_loss (hx:X.Integral) (hy:Y.Integral) (f:V.End) :
    (X.halve Y (std false)).selfLeak f + (X.halve Y (std true)).selfLeak f ≤
      X.selfLeak f + Y.selfLeak f:=by
  let M:=(X+Y).scale (1/2) (bisMod G)
  apply le_trans (b:=M.selfLeak f + (M.shift (1/2) (bisMod G)).selfLeak f)
  · unfold selfLeak
    rw [← leak_shift (a:=1/2) (ma:=bisMod G)]
    apply le_of_eq
    simp only [leak_layer,← Piece.integral_add]
    apply congrArg Piece.integral
    apply Piece.ext
    intro t
    simp only [Piece.add_val,leakDensity_val,M,halve,cut_shift,cut_zfloor,
      cut_scale (by norm_num:(0:Hy ℝ)<1/2),
      ite_eq_right (show std false ≠ std true from fun e=>Bool.false_ne_true (std_inj.mp e)),
      ite_true,sub_zero]
    rw [← funext (hx.add hy)]
    dsimp only
    rcases turn t with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
    exact add_comm ..
  unfold selfLeak M
  apply le_trans _ (leak_add_add ..)
  rw [leak_shift,leak_scale,bisRes,max_eq_left (by norm_num)]
  linarith
private theorem ceilBis (n:Hy ℤ):hceil ((n:Hy ℝ)-1/2)=n:=by
  obtain ⟨j,N,h⟩:=exists_rep_hy n
  exact ((rep_whole (ps (phint (α:=ℝ) h) (bisRep j))).eq_iff h).mpr
    (.of_forall fun _=>by rw [Int.ceil_eq_iff]; constructor <;> linarith)
theorem Integral.free (hx:X.Integral) (f:V.End) :
    X.selfLeak f=0↔∀ t,f.image (X.cut t)≤X.cut t:=by
  refine ⟨fun h t => ?_,leak_eq_zero _ _ _⟩
  rw [← hx]
  generalize hceil t=n
  obtain ⟨g,k⟩:=X.grain
  rcases le_or_gt (n:(fixed ℝ)) g.lo with l | l
  · rw [On.low k l]; exact le_top
  rcases lt_or_ge g.hi (n:(fixed ℝ)) with u | u
  · simp [On.high k u]
  have m:G.Mod (n:Hy ℝ):=by
    have j:=(g.hi_mod.sub g.lo_mod).of_between (sub_nonneg.mpr l.le) (sub_le_sub u (le_refl g.lo))
    simpa using j.add g.lo_mod
  have p:=X.cut_le_leak f X (n - 1/2) n (m.sub (bisMod G)) m
  unfold selfLeak at h
  rw [h,← hx ((n:Hy ℝ)-1/2),ceilBis,G.res_sub m (bisMod G),bisRes,
    sub_sub_cancel,max_eq_left (by norm_num)] at p
  exact Sub.leak_eq_zero.mp (le_antisymm (by linarith only [p]) (Sub.leak_nonneg ..))
end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end
-- OAI.NumberTheory.EllipticRank.XTR.Metric
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally Arena
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
theorem Frame.Code.d_sq {F:V.Frame} {X Y:V.Flag} (x:F.Code X) (y:F.Code Y) :
    X.d Y ^ 2=Scale.sum (fun i=>(x.res i - y.res i)^2 * F.mass i):=by
  rw [Flag.d_sq_pair,x.pair x,y.pair y,x.pair y]
  have u:=legal_bin Scale.legal_mul (legal_bin Scale.legal_mul x.legal_res x.legal_res) F.legal_mass
  have v:=legal_bin Scale.legal_mul (legal_bin Scale.legal_mul y.legal_res y.legal_res) F.legal_mass
  have w:=legal_bin Scale.legal_mul (legal_bin Scale.legal_mul x.legal_res y.legal_res) F.legal_mass
  rw [← Scale.sum_add u v,← Scale.sum_mul 2 w,
    ← Scale.sum_sub (legal_bin Scale.legal_add u v) (lF fun P _ z =>
      (Scale.legal_mul.map (lA 2 P)).app (w.map z))]
  apply congrArg Scale.sum
  funext i
  ring
namespace Flag
variable (X Y Z W:V.Flag)
theorem d_triangle:X.d Z≤X.d Y + Y.d Z:=Pt.d_triangle ..
theorem d_nonneg:0≤X.d Y:=Pt.d_nonneg ..
theorem d_comm:X.d Y=Y.d X:=Pt.d_comm ..
@[simp] theorem d_self:X.d X=0:=Pt.d_self ..
theorem pair_diff_cs :
    X.pair Z + Y.pair W - X.pair W - Y.pair Z≤X.d Y * Z.d W:=by
  simpa only [pair_finePt] using X.finePt.pair_diff_cs Y.finePt Z.finePt W.finePt
theorem d_add:(X+Z).d (Y+W)≤X.d Y + Z.d W:=by
  simp only [d,finePt_add]; exact Pt.d_add ..
theorem d_scale (a:(fixed ℝ)) (m:G.Mod a) :
    (X.scale a m).d (Y.scale a m)=max (G.res a) 0 * X.d Y:=by
  simp only [d,finePt_scale,Pt.d_smul]
theorem d_shift (a:(fixed ℝ)) (m:G.Mod a) :
    (X.shift a m).d (Y.shift a m)=X.d Y:=by
  simp only [d,finePt_shift,Pt.d_shift_shift]
def mid:V.Flag:=(X+Y).scale (1/2) (bisMod G)
theorem legal_mid:Legal (@mid G κ C):=by
  refine lF fun _ _ a=>pF fun _ r _ x=>pF fun P w _ y => ?_
  have v:=(a.reindex r).reindex w
  exact (((legal_scale.map v).app (((legal_add.map v).app (x.reindex w)).app y)).app
    (lA (1/2:Hy ℝ) P)).app (pP _)
theorem mid_comm:X.mid Y=Y.mid X:=by rw [mid,mid,X.plus_comm]
theorem finePt_mid :
    (X.mid Y).finePt=X.finePt.seg Y.finePt (1/2):=by
  rw [mid,scale_add,finePt_add,finePt_scale,finePt_scale,
    Pt.seg_eq _ _ (by norm_num) (by norm_num),
    bisRes,show (1:G.R)-1/2=1/2 by ring]
theorem d_mid_sq :
    (X.mid Y).d Z ^ 2≤(X.d Z ^ 2 + Y.d Z ^ 2)/2 - X.d Y ^ 2/4:=by
  simp only [d,finePt_mid]
  exact le_trans (Pt.d_seg_sq _ _ _ (by norm_num) (by norm_num)) (by apply le_of_eq; ring)
theorem d_mid_diag_sq :
    (X.mid Y).d (Z.mid W) ^ 2≤(X.d Z ^ 2 + Y.d W ^ 2)/2:=by
  simp only [d,finePt_mid]
  exact le_trans (Pt.d_seg_diag_sq _ _ _ _ (by norm_num) (by norm_num))
    (by apply le_of_eq; ring)
theorem mid_pair :
    (X.pair Z + Y.pair Z)/2≤(X.mid Y).pair Z:=by
  rw [mid,scale_pair,bisRes,max_eq_left (by norm_num)]
  linarith only [X.pair_superadd Y Z]
def quadGap:=
  X.d Y^2 + Y.d Z^2 + Z.d W^2 + W.d X^2 - X.d Z^2 - Y.d W^2
private theorem sqLaw {P:Probe} {U:P→C.Obj} {x y:∀ i,(U i).Flag}
    (u:Plot U) (a:Plot x) (b:Plot y):Plot (fun i=>(x i).d (y i) ^ 2):=by
  simp only [d_sq_pair]
  exact (Scale.legal_sub.map ((Scale.legal_add.map (((legal_pair.map u).app a).app a)).app
    (((legal_pair.map u).app b).app b))).app
    ((Scale.legal_mul.map (lA 2 P)).app (((legal_pair.map u).app a).app b))
theorem legal_quadGap:Legal (@quadGap G κ C):=by
  refine lF fun _ _ v=>pF fun _ r _ a=>pF fun _ t _ b =>
    pF fun _ u _ c=>pF fun P w _ h => ?_
  have e:=(((v.reindex r).reindex t).reindex u).reindex w
  have x:=((a.reindex t).reindex u).reindex w
  have y:=(b.reindex u).reindex w
  have z:=c.reindex w
  have l:=(Scale.legal_add.map (sqLaw e x y)).app (sqLaw e y z)
  have m:=(Scale.legal_add.map ((Scale.legal_add.map l).app (sqLaw e z h))).app (sqLaw e h x)
  exact (Scale.legal_sub.map ((Scale.legal_sub.map m).app (sqLaw e x z))).app (sqLaw e y h)
private lemma d_mid_aux {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c d e f u v t:K)
    (h:t≤(u + v)/2 - f/4) (k:u≤(a+b)/2-e/4) (m:v≤(d+c)/2-e/4) :
    t≤(a+b+c+d-e-f)/4:=by linarith
theorem d_mid_quad :
    (X.mid Z).d (Y.mid W)^2≤X.quadGap Y Z W / 4:=by
  have h:=Y.d_mid_sq W (X.mid Z)
  have k:=X.d_mid_sq Z W
  have m:=X.d_mid_sq Z Y
  unfold quadGap
  rw [d_comm (Y.mid W),d_comm Y (X.mid Z),d_comm W (X.mid Z)] at h
  rw [d_comm X W] at k
  rw [d_comm Z Y] at m
  exact d_mid_aux _ _ _ _ _ _ _ _ _ h m k
theorem quadGap_nonneg:0≤X.quadGap Y Z W:=
  by linarith only [X.d_mid_quad Y Z W,sq_nonneg ((X.mid Z).d (Y.mid W))]
end Flag
namespace Frame.Code
variable {F:V.Frame} {X Y:V.Flag} (x:F.Code X) (y:F.Code Y)
def zfloor:F.Code X.zfloor:=x.rescore _ _ _ _
@[simp] theorem val_zfloor (i):x.zfloor.val i=(hfloor (x.val i):(fixed ℝ)):=rfl
theorem d_sq_bound (b:(fixed ℝ)) (m:G.Mod b)
    (h:∀ i,|x.val i - y.val i| ≤ b) :
    X.d Y ^ 2≤G.res b ^ 2 * V.dim:=by
  rw [x.d_sq y,← F.sum_mass]
  have u:=legal_bin Scale.legal_sub x.legal_res y.legal_res
  have w:Legal (fun i=>(x.res i - y.res i)^2):=by
    simp only [sq]
    exact legal_bin Scale.legal_mul u u
  rw [← Scale.sum_mul _ F.legal_mass]
  refine Scale.sum_mono (legal_bin Scale.legal_mul w F.legal_mass)
    (lF fun P _ z=>(Scale.legal_mul.map (lA _ P)).app (F.legal_mass.map z)) ?_
  intro i
  apply mul_le_mul_of_nonneg_right _ (F.mass_nonneg i)
  rw [res_eq,res_eq]
  have p: |G.res (x.val i) - G.res (y.val i)| ≤ G.res b:=by
    rw [← G.res_sub (x.mod i) (y.mod i),← G.res_abs ((x.mod i).sub (y.mod i))]
    exact (G.res_le_iff ((x.mod i).sub (y.mod i)).abs m).mpr (AlmostLE.of_le (h i))
  exact sq_le_sq.mpr (p.trans (le_abs_self _))
end Frame.Code
theorem Flag.zfloor_bound (X:V.Flag) :
    X.zfloor.d X ^ 2≤V.dim:=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  have h (i): |x.zfloor.val i - x.val i| ≤ 1:=by
    rw [x.val_zfloor]
    generalize x.val i=t
    obtain ⟨j,T,p⟩:=exists_rep_hy t
    have b:NSA.Rep j (hfloor t) (fun i => ⌊T i⌋):=by
      unfold hfloor
      exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty p)
    rw [internal_abs]
    apply (ple (Lift.rep_map (fun x:ℝ => |x|) (ps (phint (α:=ℝ) b) p)) (po j)).mpr
    exact .of_forall fun i=>by
      rw [abs_le]
      constructor <;> linarith only [Int.floor_le (T i),Int.lt_floor_add_one (T i)]
  simpa using x.zfloor.d_sq_bound x 1 G.mod_one h
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Loom
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ}
open HX.Obj
variable (V W:(C.views g).Obj) (I:NSA.Obj.{0}) [G.Small I]
structure Loom where
  iso:(OAI.NumberTheory.RankCircuits.HX.Obj.Iso ((OAI.NumberTheory.RankCircuits.HX.Obj.pi (fun _:I=>V.carrier))) W.carrier)
  unit:W.unit=G.res (hcard I) * V.unit
variable {V W I}
namespace Loom
variable (D:V.Loom W I)
def raw (x:I→V.carrier.Flag) (lx:Legal x:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]):W.carrier.Flag:=
  D.iso.move (Flag.pi x (legalK _) lx)
theorem legal_raw:Legal (@raw G g κ C V W I _ D):=by
  refine lF fun _ _ x=>pF fun P r _ y => ?_
  have a:=(((((Flag.legal_pi.map (lA I P)).app (pP fun _=>(inferInstance:G.Small I))).app
    ((legalK V.carrier:Legal (fun _:I=>V.carrier)) P)).app (x.reindex r)).app
    (pP fun _=>(legalK V.carrier:Legal (fun _:I=>V.carrier)))).app y
  exact (((Iso.legal_move.map (lA _ P)).app (lA W.carrier P)).app
    (lA D.iso P)).app a
theorem within_raw {x:I→V.carrier.Flag} {a b} (h:∀ i,(x i).Within a b)
    (lx:Legal x:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]):(D.raw x lx).Within a b:=
  (Flag.within_pi h).move _
variable [HFinite I] [Nonempty I]
include D in
theorem reads_sum (f:I→G.R) (p:I→ g.R) (h:∀ i,V.Reads (f i) (p i))
    (l:Legal f:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]) :
    W.Reads (Scale.sum f) (ravg p):=by
  letI:=Scale.Small.testable G I
  let b i:=V.rel (f i)
  have lb:Legal b:=lF fun _ _ x =>
    (Chart.legal_rel.app (lL (show C.Chart g from V))).map (l.map x)
  have e:W.rel (Scale.sum f)=ravg b:=by
    change Scale.sum f / W.unit=ravg b
    rw [D.unit,ravg,rexpect_unif lb]
    change Scale.sum f / _=Scale.sum (fun i=>f i / V.unit) / _
    simp only [div_eq_inv_mul]
    rw [Scale.sum_mul.{0} _ l]
    ring
  rw [reads_iff,e]
  obtain ⟨a,k⟩:=lb.approxRes
  have j (i:I):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq g.v (a i) ((p i).val)):=by
    have e:g.Tiny ((b i).val - (p i).val):=V.reads_iff.mp (h i)
    exact Growth.AlmostEq.trans (Scale.Tiny.mono (G:=G) (k i) V.le) e
  have u:=reval_approx (HDist.measure (HDist.unif I)) (lC a) k
  have v:=reval_approx (HDist.measure (HDist.unif I)) (lC a) j
  exact Growth.AlmostEq.trans (Growth.AlmostEq.symm (Scale.Tiny.mono (G:=G) u V.le)) v
variable [g.Small I]
def Relation (p:(V.batch I).Pt) (q:W.Pt):Prop:=
  ∃ x:I→V.carrier.Flag,∃ l:Legal x,
    (∀ i,V.Projects (x i) (p.atIdx i)) ∧ W.Projects (D.raw x l) q
set_option maxHeartbeats 800000 in
theorem select {J:Probe} (p:J→(V.batch I).Pt) (l:Plot p) :
    ∃ q,Plot q ∧ ∀ j,D.Relation (p j) (q j):=by
  letI:=Scale.Small.testable g I
  obtain ⟨a,n,b⟩:=Pt.bounded (legalK (V.batch I)) l.asLegal
  let t:=max 0 a.val
  have et:g.Mod t ∧ 0≤t ∧ g.res t=a:=
    ⟨g.mod_zero.max a.mod,le_max_left ..,by rw [show t=max 0 a.val from rfl,g.res_max g.mod_zero a.mod,
      g.res_zero,g.res_val,max_eq_right n]⟩
  obtain ⟨x,lx,h⟩:=select2 (J:=fun _:J=>I) (legalK I)
    (fun j i y=>V.Projects y ((p j).atIdx i) ∧ y.box t) (by
      intro K _ j lj i li
      obtain ⟨x,lx,bx,fx,e⟩:=projects_box (v:=fun _=>V) (r:=fun _=>t)
        (p:=fun k=>(p (j k)).atIdx (i k)) (fun _=>et.1) (fun _=>et.2.1)
        (fun k=>by rw [et.2.2]; exact (Pt.batch_box_iff ..).mp (b _) _)
        (lF fun P _ m=>((Pt.legal_atIdx.map (lA V P)).app
          (l.asLegal.map (lj.map m))).app (li.map m)) (legalK _) (legalK _)
      exact ⟨x,lx,fun k=>⟨⟨fx k,congrFun e.symm k⟩,bx k⟩⟩)
  have hx:=plot_iff_legal.mpr lx
  have fit (j:J):(D.raw (x j) (hx.legal j)).Fits g:=
    ⟨_,et.1,D.within_raw (fun i=>(h j i).2) (hx.legal j)⟩
  exact ⟨fun j=>W.project _ (fit j),((legal_project.map (lA W J)).app
    ((D.legal_raw.map hx).app (pP _))).app (pP _),
    fun j=>⟨_,_,fun i=>(h j i).1,W.projects_project ..⟩⟩
theorem total (p):∃ q,D.Relation p q:=by
  obtain ⟨q,_,h⟩:=D.select (J:=Probe.solo) (fun _=>p) (lA _ _)
  exact ⟨_,h (std .unit)⟩
def map (p):=(D.total p).choose
theorem spec (p):D.Relation p (D.map p):=(D.total p).choose_spec
variable {D} {p p' :(V.batch I).Pt} {q q' :W.Pt}
namespace Relation
set_option maxHeartbeats 800000 in
theorem mono (h:D.Relation p q) (k:D.Relation p' q') (e:p≤p'):q≤q' :=by
  obtain ⟨x,lx,hx,h⟩:=h
  obtain ⟨y,ly,hy,k⟩:=k
  letI:=Scale.Small.testable g I
  rw [h.le_iff k,← W.reads_zero_iff,raw,raw,Iso.over_move,Flag.over_pi,
    ← ravg_const (I:=I) 0]
  exact D.reads_sum _ _ (fun i=>V.reads_zero_iff.mpr (((hx i).le_iff (hy i)).mp (e i)))
    (lF fun P _ t=>((Flag.legal_over.map (lA V.carrier P)).app (lx.map t)).app (ly.map t))
set_option maxHeartbeats 800000 in
theorem pair (h:D.Relation p q) (k:D.Relation p' q') :
    q.pair q' = p.pair p' :=by
  obtain ⟨x,lx,hx,h⟩:=h
  obtain ⟨y,ly,hy,k⟩:=k
  rw [← (h.pair k).2,raw,raw,Iso.pair_move,Flag.pair_pi]
  exact (D.reads_sum _ _ (fun i=>(hx i).pair (hy i))
    (lF fun P _ t=>((Flag.legal_pair.map (lA V.carrier P)).app (lx.map t)).app (ly.map t))).2
theorem eq (h:D.Relation p q):D.map p=q:=
  le_antisymm ((D.spec p).mono h le_rfl) (h.mono (D.spec p) le_rfl)
end Relation
variable (D)
theorem legal_map:Legal D.map:=by
  (apply lF; intro J p l)
  obtain ⟨q,k,h⟩:=D.select p l
  rw [funext fun j=>(h j).eq]
  exact k
theorem embeds:Embeds D.map where
  d p q:=by
    rw [Pt.d,Pt.d,(D.spec p).pair (D.spec p),(D.spec p).pair (D.spec q),
      (D.spec q).pair (D.spec q)]
  mono:=fun {_ _}=>(D.spec _).mono (D.spec _)
  const a:=by
    have m:=V.up_val a
    have k:g.Tiny (a.val - a.val):=by rw [sub_self]; exact g.tiny_zero
    refine Relation.eq ⟨fun _=>V.carrier.const a.val m,legalK _,
      fun _=>Projects.const V k m,?_⟩
    convert Projects.const W (a:=a) k m using 1
    rw [raw,← D.iso.move_const,D.iso.move_inj]
    apply HX.Obj.Flag.ext
    intro t
    simp only [Flag.cut_pi,Flag.cut_const]
    split <;> simp [Sub.pi_top (legalK V.carrier)]
theorem projects (x:I→V.carrier.Flag) (h:∀ i,V.Projects (x i) (p.atIdx i))
    {b} (m:g.Mod b) (bx:∀ i,(x i).box b) (lx:Legal x:=by solve_by_elim [lL,lC,Legal.app,Legal.map,Legal.plot,Plot.app,lF,pF]) :
    W.Projects (D.raw x lx) (D.map p):=
  have fit:(D.raw x lx).Fits g:=⟨_,m,D.within_raw bx lx⟩
  ⟨fit,(Relation.eq ⟨x,lx,h,W.projects_project ..⟩).symm⟩
end Loom
end OAI.NumberTheory.RankCircuits.Arena.Obj
end
end
-- OAI.NumberTheory.RankCircuits.Flags.Flash
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj
namespace HX.Obj.Sub
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
theorem flag_box (u:V.Sub):u.flag.box 1:=
  u.flag_within.mono (by norm_num) le_rfl
theorem flag_fits (u:V.Sub) (g:Scale):u.flag.Fits g:=
  ⟨1,g.mod_one,u.flag_box⟩
end HX.Obj.Sub
namespace Arena.Obj
variable {G g:Scale} {κ:HX.Sig G} {C:HX G κ} (V W:(C.views g).Obj)
def flashFlag (u:V.carrier.Sub):V.Pt:=
  V.project u.flag (u.flag_fits _)
theorem legal_flashFlag:Legal (@flashFlag G g κ C):=by
  refine lF fun _ _ v=>pF fun _ r _ h => ?_
  have q:=v.reindex r
  exact ((legal_project.map q).app ((Sub.legal_flag.map (Chart.legal_carrier.map q)).app h)).app (pP _)
theorem projects_flashFlag (u):V.Projects u.flag (V.flashFlag u):=
  V.projects_project ..
theorem flashFlag_box (u):(V.flashFlag u).box 1:=
  (V.projects_flashFlag u).box (by simpa using g.tiny_zero) u.flag_box
variable {V W} {I:NSA.Obj.{0}} [G.Small I]
theorem Loom.raw_flag (D:V.Loom W I) (u:I→V.carrier.Sub) (l:Legal u) :
    D.raw (fun i=>(u i).flag) (lF fun P _ h =>
      (Sub.legal_flag.map (lA V.carrier P)).app (l.map h))=(D.iso.image (Sub.pi u)).flag:=by
  apply HX.Obj.Flag.ext
  intro t
  simp only [raw,Iso.cut_move,Flag.cut_pi,Sub.cut_flag]
  split_ifs <;> simp [Sub.pi_top (legalK V.carrier)]
theorem Loom.map_flashFlag [HFinite I] [Nonempty I] [g.Small I] (D:V.Loom W I)
    (u:I→V.carrier.Sub) (p:(V.batch I).Pt)
    (h:∀ i,p.atIdx i=V.flashFlag (u i)) (l:Legal u) :
    D.map p=W.flashFlag (D.iso.image (Sub.pi u)):=by
  refine Loom.Relation.eq ⟨fun i=>(u i).flag,lF fun P _ k =>
    (Sub.legal_flag.map (lA V.carrier P)).app (l.map k),
    fun i=>by rw [h]; exact V.projects_flashFlag _,?_⟩
  rw [D.raw_flag _ l]
  exact W.projects_flashFlag _
end Arena.Obj
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.EllipticRank.Bisq.Shims
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
namespace Shim
def width (n:(fixed ℕ)):(fixed ℤ):=(hmap (fun n=>(2:ℤ)^n) n)
def atLevel (n:(fixed ℕ)) (a:(fixed ℤ)) (t:(fixed ℝ)):=
  min (max ((t - a)/width n) 0) 1
private theorem bt (n a t):0≤atLevel n a t ∧ atLevel n a t≤1:=by
  unfold atLevel
  exact ⟨le_min (le_max_right ..) zero_le_one,min_le_right ..⟩
open Lift
private theorem widthPos (n:Hy ℕ):0<(width n:Hy ℝ):=by
  obtain ⟨j,N,h⟩:=exists_rep_hy n
  exact (plt (pz j) (phint (α:=ℝ) (rep_map (fun n:ℕ=>(2:ℤ)^n) h))).mpr
    (.of_forall fun _=>by positivity)
private theorem widthNext (n:Hy ℕ):(width (n+1):Hy ℝ)=(width n:Hy ℝ)*2:=by
  obtain ⟨j,N,h⟩:=exists_rep_hy n
  have e:=phint (α:=ℝ) (rep_map (fun n:ℕ=>(2:ℤ)^n) (pa h (po j)))
  have b:=phint (α:=ℝ) (rep_map (fun n:ℕ=>(2:ℤ)^n) h)
  exact (e.eq_iff (pm b (rep_std j (2:ℝ)))).mpr (.of_forall fun i=>by simp [pow_succ])
theorem mon (n a):Monotone (atLevel n a):=
  fun _ _ h=>min_le_min (max_le_max (div_le_div_of_nonneg_right
    (sub_le_sub h le_rfl) (widthPos n).le) le_rfl) le_rfl
theorem mod (n a) {t} (_:G.Mod t):G.Mod (atLevel n a t):=
  G.mod_one.of_between (bt n a t).1 (bt n a t).2
private theorem legalLevel:Legal atLevel:=by
  refine lF fun _ _ n=>pF fun _ r _ a=>pF fun P w _ h => ?_
  have d:=plot_map (fun z:ℤ=>(z:ℝ)) (plot_map (fun k:ℕ=>(2:ℤ)^k) ((n.reindex r).reindex w))
  have m:=plot_map₂ (· - · :ℝ→ℝ→ℝ) h (plot_map (fun z:ℤ=>(z:ℝ)) (a.reindex w))
  exact plot_map₂ min (plot_map₂ max (plot_map₂ (· / · :ℝ→ℝ→ℝ) m d)
    (lA (0:Hy ℝ) P)) (lA (1:Hy ℝ) P)
def part (X:V.Flag) (n:(fixed ℕ)) (a:(fixed ℤ)):=
  X.rescore (atLevel n a) (mon ..) (fun _ h=>mod _ _ h) ((legalLevel.app (lA n)).app (lA a))
theorem legal_part:Legal (part (V:=V)):=by
  refine lF fun _ _ x=>pF fun _ r _ n=>pF fun P w _ a => ?_
  exact (((((Flag.legal_rescore.map (lA V P)).app ((x.reindex r).reindex w)).app
    ((legalLevel.map (n.reindex w)).app a)).app (pP _)).app (pP _)).app (pP _)
private def code {X:V.Flag} {F:V.Frame} (x:F.Code X) (n a) :
    F.Code (part X n a):=x.rescore (atLevel n a) (mon ..) (fun _ h=>mod _ _ h) ((legalLevel.app (lA n)).app (lA a))
variable (X:V.Flag)
theorem bounds (n a):(part X n a).Within 0 1:=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  exact ((code x n a).within_iff ..).mpr fun _ _=>bt ..
private theorem foldLaw {K:Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (t:K) :
    min (max (t/2) 0) 1 =
      (1-1/2) * min (max t 0) 1 + 1/2 * min (max (t-1) 0) 1:=by
  cases le_total t 1 with
  | inl h =>
    rw [max_eq_right (sub_nonpos.mpr h),min_eq_left zero_le_one,
      min_eq_left (max_le (by linarith) zero_le_one),min_eq_left (max_le h zero_le_one)]
    cases le_total t 0 <;> simp only [max_def] <;> split_ifs <;> linarith
  | inr h =>
    rw [max_eq_left (by linarith),max_eq_left (by linarith),min_eq_right h,
        max_eq_left (by linarith)]
    simp only [min_def]; split_ifs <;> linarith
private theorem fold (t:ℝ) :
    min (max (t/2) 0) 1 =
      (1-1/2) * min (max t 0) 1 + 1/2 * min (max (t-1) 0) 1:=by exact foldLaw t
theorem step (n a) :
    part X (n+1) a=(part X n a).seg (part X n (a+width n)) (1/2):=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  refine ((code x ..).eq_iff ((code x ..).seg (code x ..) _)).mpr fun i _ => ?_
  have w:=widthPos n
  rw [Frame.Code.val_seg]
  simp only [max_eq_left (by norm_num:(0:Hy ℝ)≤1/2),
    min_eq_left (by norm_num:(1:Hy ℝ)/2≤1),code,Frame.Code.val_rescore,atLevel,widthNext,hintCast_add]
  generalize x.val i=t
  rw [← div_div,foldLaw,show (t-((a:Hy ℝ)+width n))/width n=(t-a)/width n-1 by
    field_simp; ring]
theorem leaf (h:X.Integral) (a) :
    part X 0 a=(X.cut (a+1)).flag:=by
  apply Flag.ext
  intro t
  rw [Sub.cut_flag]
  split
  · exact (bounds ..).high ‹_›
  rename_i hh
  split
  · exact (bounds ..).low ‹_›
  rename_i hl
  have e:(part X 0 a).cut t=X.cut (t+a):=by
    unfold part
    apply Flag.cut_rescore_of
    intro v
    have w:(width 0:Hy ℝ)=1:=by
      change (hintCast (Lift.map (fun n:ℕ=>(2:ℤ)^n) (std 0)):Hy ℝ)=1
      have e : Lift.map (fun n:ℕ => (2:ℤ)^n) (std 0) = std (1:ℤ) :=
        ((Lift.rep_map (fun n:ℕ => (2:ℤ)^n) (NSA.rep_std .first (0:ℕ))).eq_iff
          (NSA.rep_std .first (1:ℤ))).mpr (Filter.Eventually.of_forall fun _ => pow_zero (2:ℤ))
      rw [e,std_one,hintCast_one]
    simp only [atLevel,w,div_one,le_min_iff,le_max_iff]
    constructor
    · exact fun l=>⟨Or.inl (by linarith),by linarith⟩
    · rintro ⟨l|l,_⟩ <;> linarith
  have e1:hceil (t+a)=a+1:=by
    apply le_antisymm
    · apply hceil_le.mpr
      rw [hintCast_add,hintCast_one]
      linarith
    · exact hint_lt.mp (lt_of_not_ge (fun q=>by have:=hceil_le.mp q; linarith))
  rw [e,← h,e1,hintCast_add,hintCast_one]
theorem openPart (n:(fixed ℕ)) (a:(fixed ℤ)) (b:X.Within a (a + (width n:(fixed ℝ))))
    (δ) (d:0≤δ) (m:G.Mod δ) (mw:G.Mod (δ * width n)) (ma:G.Mod (δ * a)) :
    ((part X n a).scale _ mw).shift _ ma=X.scale δ m:=by
  obtain ⟨F,x,_⟩:=X.ordered_frame
  refine ((((code x n a).scale _ mw).shift _ ma).eq_iff (x.scale δ m)).mpr fun i h => ?_
  have t:=(x.within_iff ..).mp b i h
  rw [Frame.Code.val_shift,Frame.Code.val_scale,Frame.Code.val_scale]
  simp only [max_eq_left d,
    code,Frame.Code.val_rescore]
  generalize x.val i=y at *
  have w:=widthPos n
  unfold atLevel
  rw [max_eq_left (mul_nonneg d w.le),max_eq_left (div_nonneg (sub_nonneg.mpr t.1) w.le),
    min_eq_left ((div_le_one w).mpr (by linarith [t.2]))]
  field_simp
  ring
end Shim
end OAI.NumberTheory.RankCircuits.HX.Obj
end
end
-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' S'' X Y Z:Type} {A B:Type*} {I:Sort*}
@[simp]
theorem rel_finset_sup {J:Type*} (t:Finset J) (V:J→View S X) (s:S) (x y:X) :
    (t.sup V).rel s x y↔∀ j∈t,(V j).rel s x y:=by
  classical
  induction t using Finset.induction_on with
  | empty=>simp
  | insert j t _ ih=>simp [ih]
@[simp]
theorem join_le_iff [Finite I] {V:I→View S X} {W:View S X} :
    join V≤W↔∀ i,V i≤W:=
  ⟨fun h i _ _ _ k=>h k i,fun h _ _ _ k i=>h i k⟩
theorem le_join [Finite I] (V:I→View S X) (i:I):V i≤join V:=
  fun _ _ _ h=>h i
theorem join_le [Finite I] {V:I→View S X} {W:View S X}
    (h:∀ i,V i≤W):join V≤W:=
  join_le_iff.mpr h
theorem join_mono [Finite I] {V W:I→View S X} (h:∀ i,V i≤W i) :
    join V≤join W:=
  join_le fun i=>(h i).trans (le_join _ i)
theorem join_eq_sup {J:Type*} [Fintype J] (V:J→View S X) :
    join V=Finset.univ.sup V:=by
  apply View.ext; intros; simp
@[simp]
theorem join_const [Finite I] [Nonempty I] (V:View S X) :
    join (fun _:I=>V)=V:=by
  apply View.ext; intros; simp
theorem join_surjective {J:Sort*} [Finite I] [Finite J] (V:I→View S X)
    (r:J→I) (hr:Function.Surjective r) :
    join (fun j=>V (r j))=join V:=by
  apply View.ext; intros
  simp only [rel_join,hr.forall]
theorem join_join_comm {J:Sort*} [Finite I] [Finite J] (V:I→J→View S X) :
    (join fun i=>join (V i))=join fun j=>join fun i=>V i j:=
  ext fun _ _ _=>forall_comm
theorem join_sup [Finite I] (V W:I→View S X) :
    (join fun i=>V i ⊔ W i)=join V ⊔ join W:=
  ext fun _ _ _=>forall_and
variable {V W:View S X} {s:S} {f:X→A} {g:X→B}
@[simp]
theorem copy_le_iff :
    copy s f≤V↔V.Has s f:=
  ⟨fun h _ _ k=>h k rfl,fun h _ _ _ k e=>h (e ▸ k)⟩
@[simp]
theorem copies_le_iff {t:Finset S} :
    copies t f≤V↔∀ s∈t,V.Has s f:=
  ⟨fun h _ hs _ _ k=>h k hs,fun h _ _ _ k e=>h _ e k⟩
@[simp]
theorem has_copy (s:S) (f:X→A):(copy s f).Has s f:=
  copy_le_iff.mp le_rfl
theorem has_copies {t:Finset S} (hs:s∈t) (f:X→A):(copies t f).Has s f:=
  copies_le_iff.mp le_rfl _ hs
@[simp]
theorem has_atom (s:S) (f:X→A):(atom s X).Has s f:=
  fun _ _ h=>congrArg f (h rfl)
@[simp]
theorem has_const (V:View S X) (s:S) (a:A):V.Has s (fun _=>a):=
  fun _ _ _=>rfl
theorem Has.copy_le (h:V.Has s f):copy s f≤V:=
  copy_le_iff.mpr h
theorem Has.mono (h:V.Has s f) (he:V≤W):W.Has s f:=
  fun _ _ k=>h (he k)
theorem Has.sup_left (h:V.Has s f):(V ⊔ W).Has s f:=
  h.mono le_sup_left
theorem Has.sup_right (h:W.Has s f):(V ⊔ W).Has s f:=
  h.mono le_sup_right
theorem Has.comp (h:V.Has s f) (a:A→B):V.Has s (fun x=>a (f x)):=
  fun _ _ k=>congrArg a (h k)
theorem Has.pair (hf:V.Has s f) (hg:V.Has s g):V.Has s (fun x=>(f x,g x)):=
  fun _ _ h=>Prod.ext (hf h) (hg h)
theorem has_pi {I:Type*} {D:I→Type*} {f:X→∀ i,D i}
    (h:∀ i,V.Has s (fun x=>f x i)):V.Has s f:=
  fun _ _ k=>funext fun i=>h i k
theorem Has.comap (h:V.Has s f) (r:Y→X):(V.comap r).Has s (fun y=>f (r y)):=
  fun _ _ k=>h k
theorem Has.map (h:V.Has s f) (r:S→S'):(V.map r).Has (r s) f:=
  fun _ _ k=>h (k s rfl)
theorem copies_mono {t u:Finset S} (htu:t ⊆ u) (f:X→A) :
    copies t f≤copies u f:=
  fun _ _ _ k hs=>k (htu hs)
theorem copies_eq_sup (t:Finset S) (f:X→A) :
    copies t f=t.sup (copy · f):=by
  apply View.ext; intro s x y
  simp only [rel_copies,rel_finset_sup,rel_copy]
  exact ⟨fun h _ hs e=>h (e ▸ hs),fun h hs=>h s hs rfl⟩
@[simp]
theorem copies_empty (f:X→A):copies (∅ :Finset S) f = ⊥ :=by
  apply View.ext; intros; simp
@[simp]
theorem copies_singleton (s:S) (f:X→A):copies {s} f=copy s f:=by
  apply View.ext; intros; simp
theorem copies_union [DecidableEq S] (t u:Finset S) (f:X→A) :
    copies (t ∪ u) f=copies t f ⊔ copies u f:=by
  simp [copies_eq_sup,Finset.sup_union]
theorem copy_injective (s:S) (f:X→A) (hf:Function.Injective f) :
    copy s f=atom s X:=by
  apply View.ext; intros; simp [hf.eq_iff]
@[simp]
theorem copy_const (s:S) (a:A):copy s (fun _:X=>a) = ⊥ :=by
  apply View.ext; intros; simp
theorem comap_mono (h:V≤W) (r:Y→X):V.comap r≤W.comap r:=
  fun _ _ _ k=>h k
@[simp]
theorem comap_id (V:View S X):V.comap id=V:=rfl
theorem comap_comap (V:View S X) (r:Y→X) (q:Z→Y) :
    (V.comap r).comap q=V.comap (r ∘ q):=rfl
@[simp]
theorem comap_bot (r:Y→X):(⊥ :View S X).comap r = ⊥ :=rfl
theorem comap_sup (V W:View S X) (r:Y→X) :
    (V ⊔ W).comap r=V.comap r ⊔ W.comap r:=rfl
theorem comap_join [Finite I] (V:I→View S X) (r:Y→X) :
    (join V).comap r=join fun i=>(V i).comap r:=rfl
theorem comap_finset_sup {J:Type*} (t:Finset J) (V:J→View S X) (r:Y→X) :
    (t.sup V).comap r=t.sup fun j=>(V j).comap r:=by
  apply View.ext; intros; simp
theorem comap_copy (s:S) (f:X→A) (r:Y→X) :
    (copy s f).comap r=copy s (f ∘ r):=rfl
theorem comap_copies (t:Finset S) (f:X→A) (r:Y→X) :
    (copies t f).comap r=copies t (f ∘ r):=rfl
theorem comap_atom (s:S) (r:Y→X):(atom s X).comap r=copy s r:=rfl
theorem comap_map (V:View S X) (p:S→S') (r:Y→X) :
    (V.map p).comap r=(V.comap r).map p:=rfl
theorem map_mono (h:V≤W) (p:S→S'):V.map p≤W.map p:=
  fun _ _ _ k s e=>h (k s e)
@[simp]
theorem map_id (V:View S X):V.map id=V:=by
  apply View.ext; intros; simp
theorem map_map (V:View S X) (p:S→S') (q:S' → S'') :
    (V.map p).map q=V.map (q ∘ p):=by
  apply View.ext; intro t x y
  exact ⟨fun h s e=>h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩
@[simp]
theorem map_bot (p:S→S'):(⊥ :View S X).map p = ⊥ :=by
  apply View.ext; intros; simp
theorem map_sup (V W:View S X) (p:S→S') :
    (V ⊔ W).map p=V.map p ⊔ W.map p:=by
  apply View.ext; intros; simp [forall_and]
theorem map_join [Finite I] (V:I→View S X) (p:S→S') :
    (join V).map p=join fun i=>(V i).map p:=
  ext fun _ _ _=>⟨fun h i s e=>h s e i,fun h s e i=>h i s e⟩
theorem map_finset_sup {J:Type*} (t:Finset J) (V:J→View S X) (p:S→S') :
    (t.sup V).map p=t.sup fun j=>(V j).map p:=by
  apply View.ext; intros
  simp only [rel_map,rel_finset_sup]
  exact ⟨fun h _ hj s e=>h s e _ hj,fun h s e _ hj=>h _ hj s e⟩
theorem map_copy (s:S) (f:X→A) (p:S→S') :
    (copy s f).map p=copy (p s) f:=
  ext fun _ _ _ =>
    ⟨fun h e=>h s e.symm rfl,
     fun h _ e es=>h (e.symm.trans (congrArg p es))⟩
theorem map_copies [DecidableEq S'] (t:Finset S) (f:X→A) (p:S→S') :
    (copies t f).map p=copies (t.image p) f:=by
  simp [copies_eq_sup,map_finset_sup,map_copy,Function.comp_def]
theorem map_atom (s:S) (X:Type) (p:S→S') :
    (atom s X).map p=atom (p s) X:=
  map_copy s _ p
theorem prod_mono (h:V≤W) {V' W' :View S Y} (h' :V' ≤ W') :
    V.prod V' ≤ W.prod W' :=
  sup_le_sup (comap_mono h _) (comap_mono h' _)
theorem map_prod (V:View S X) (W:View S Y) (p:S→S') :
    (V.prod W).map p=(V.map p).prod (W.map p):=
  map_sup _ _ _
theorem comap_prod (V:View S X) (W:View S Y) (r:Z→X × Y) :
    (V.prod W).comap r=V.comap (Prod.fst ∘ r) ⊔ W.comap (Prod.snd ∘ r):=rfl
section
variable {J:Type} [Finite J] {D:J→Type}
theorem pi_mono {V W:∀ j,View S (D j)} (h:∀ j,V j≤W j) :
    pi V≤pi W:=
  join_mono fun j=>comap_mono (h j) _
theorem map_pi (V:∀ j,View S (D j)) (p:S→S') :
    (pi V).map p=pi fun j=>(V j).map p:=
  map_join _ _
theorem comap_pi (V:∀ j,View S (D j)) (r:X→∀ j,D j) :
    (pi V).comap r=join fun j=>(V j).comap (fun x=>r x j):=rfl
end
theorem pow_mono (h:V≤W) (n:ℕ):V.pow n≤W.pow n:=
  pi_mono fun _=>h
theorem map_pow (V:View S X) (n:ℕ) (p:S→S') :
    (V.pow n).map p=(V.map p).pow n:=
  map_pi _ _
theorem comap_pow (V:View S X) (n:ℕ) (r:Y→Fin n→X) :
    (V.pow n).comap r=join fun i=>V.comap (fun y=>r y i):=rfl
section
variable [Zero S]
theorem le_center (V:View S X):V≤V.center:=le_sup_left
theorem atom_le_center (V:View S X):atom 0 X≤V.center:=le_sup_right
@[simp]
theorem has_center_zero (V:View S X) (f:X→A):V.center.Has 0 f:=
  (has_atom 0 f).mono V.atom_le_center
theorem Has.center (h:V.Has s f):V.center.Has s f:=
  h.mono V.le_center
theorem center_mono (h:V≤W):V.center≤W.center:=
  sup_le_sup_right h _
@[simp]
theorem center_bot:(⊥ :View S X).center=atom 0 X:=
  bot_sup_eq _
@[simp]
theorem center_center (V:View S X):V.center.center=V.center:=
  sup_eq_left.mpr V.atom_le_center
theorem center_sup (V W:View S X) :
    (V ⊔ W).center=V.center ⊔ W.center:=by
  simp only [center]
  rw [sup_sup_sup_comm V (atom 0 X) W,sup_idem]
theorem center_sup_left (V W:View S X) :
    (V ⊔ W).center=V.center ⊔ W:=
  sup_right_comm ..
theorem center_sup_right (V W:View S X) :
    (V ⊔ W).center=V ⊔ W.center:=
  sup_assoc ..
theorem comap_center_le (V:View S X) (r:Y→X) :
    V.center.comap r≤(V.comap r).center:=
  sup_le_sup le_rfl (has_atom 0 r).copy_le
theorem comap_center (V:View S X) (r:Y→X) (hr:Function.Injective r) :
    V.center.comap r=(V.comap r).center:=by
  rw [center,comap_sup,comap_atom,copy_injective _ _ hr]; rfl
@[simp]
theorem center_comap_center (V:View S X) (r:Y→X) :
    (V.center.comap r).center=(V.comap r).center:=
  le_antisymm (sup_le (comap_center_le _ _) (atom_le_center _))
    (center_mono (comap_mono V.le_center r))
theorem map_center [Zero S'] (V:View S X) (p:S→S') (hp:p 0=0) :
    V.center.map p=(V.map p).center:=by
  simp [center,map_sup,map_atom,hp]
theorem center_prod (V:View S X) (W:View S Y) :
    (V.prod W).center=V.center.prod W.center:=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l,r⟩,h⟩ =>
      ⟨⟨l,fun e=>congrArg Prod.fst (h e)⟩,⟨r,fun e=>congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l,hl⟩,⟨r,hr⟩⟩=>⟨⟨l,r⟩,fun e=>Prod.ext (hl e) (hr e)⟩⟩
theorem center_pi {J:Type} [Finite J] {D:J→Type}
    (V:∀ j,View S (D j)) :
    (pi V).center=pi fun j=>(V j).center:=
  ext fun _ _ _ =>
    ⟨fun h j=>⟨h.1 j,fun e=>congrFun (h.2 e) j⟩,
     fun h=>⟨fun j=>(h j).1,fun e=>funext fun j=>(h j).2 e⟩⟩
theorem center_pow (V:View S X) (n:ℕ) :
    (V.pow n).center=V.center.pow n:=
  center_pi _
end
theorem Separates.mono (h:V.Separates) (he:V≤W):W.Separates:=
  fun _ _ k=>h fun s=>he (k s)
@[simp]
theorem separates_atom (s:S) (X:Type):(atom s X).Separates:=
  fun _ _ h=>h s rfl
@[simp]
theorem separates_center [Zero S] (V:View S X):V.center.Separates:=
  (separates_atom _ _).mono V.atom_le_center
@[simp]
theorem separates_map_iff (V:View S X) (p:S→S') :
    (V.map p).Separates↔V.Separates:=
  ⟨fun h _ _ k=>h fun _ s _=>k s,fun h _ _ k=>h fun s=>k (p s) s rfl⟩
theorem Separates.map (h:V.Separates) (p:S→S'):(V.map p).Separates:=
  (separates_map_iff ..).mpr h
theorem Separates.comap (h:V.Separates) (r:Y→X) (hr:Function.Injective r) :
    (V.comap r).Separates:=
  fun _ _ k=>hr (h k)
theorem Separates.prod (h:V.Separates) {W:View S Y} (h' :W.Separates) :
    (V.prod W).Separates:=
  fun _ _ k=>Prod.ext (h fun s=>(k s).1) (h' fun s=>(k s).2)
theorem separates_pi {J:Type} [Finite J] {D:J→Type}
    {V:∀ j,View S (D j)} (h:∀ j,(V j).Separates) :
    (pi V).Separates:=
  fun _ _ k=>funext fun j=>h j fun s=>k s j
theorem Separates.pow (h:V.Separates) (n:ℕ):(V.pow n).Separates:=
  separates_pi fun _=>h
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y:Type} {A:Type*}
@[simp]
theorem supp_bot:(⊥ :View S X).supp = ∅ :=by
  simp [supp]
theorem supp_mono {V W:View S X} (h:V≤W):V.supp ⊆ W.supp:=by
  rintro s ⟨x,y,hn⟩
  exact ⟨x,y,fun k=>hn (h k)⟩
theorem supp_copy (s:S) (f:X→A) :
    (copy s f).supp ⊆ {s}:=by
  rintro t ⟨x,y,hn⟩
  exact (Classical.not_imp.mp hn).1
theorem supp_copies (t:Finset S) (f:X→A) :
    (copies t f).supp ⊆ t:=by
  rintro s ⟨x,y,hn⟩
  exact (Classical.not_imp.mp hn).1
theorem supp_atom (s:S) (X:Type) :
    (atom s X).supp ⊆ {s}:=
  supp_copy s _
@[simp]
theorem supp_sup (V W:View S X):(V ⊔ W).supp=V.supp ∪ W.supp:=by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x,y,hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x,y,hn⟩
  · exact Or.inr ⟨x,y,hn⟩
@[simp]
theorem supp_join {I:Sort*} [Finite I] (V:I→View S X) :
    (join V).supp = ⋃ i,(V i).supp:=by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i=>supp_mono (le_join V i))
  rintro s ⟨x,y,hn⟩
  obtain ⟨i,hn⟩:=not_forall.mp hn
  exact Set.mem_iUnion.mpr ⟨i,x,y,hn⟩
theorem supp_center [Zero S] (V:View S X) :
    V.center.supp ⊆ V.supp ∪ {0}:=by
  rw [center,supp_sup]
  exact Set.union_subset_union (Set.Subset.refl _) (supp_atom ..)
theorem supp_comap (V:View S X) (r:Y→X) :
    (V.comap r).supp ⊆ V.supp:=by
  rintro s ⟨x,y,hn⟩
  exact ⟨r x,r y,hn⟩
@[simp]
theorem supp_map (V:View S X) (p:S→S') :
    (V.map p).supp=p '' V.supp:=by
  ext s
  constructor
  · rintro ⟨x,y,hn⟩
    obtain ⟨s,hn⟩:=not_forall.mp hn
    obtain ⟨e,hn⟩:=Classical.not_imp.mp hn
    exact ⟨s,⟨x,y,hn⟩,e⟩
  · rintro ⟨s,⟨x,y,hn⟩,rfl⟩
    exact ⟨x,y,fun h=>hn (h s rfl)⟩
theorem supp_prod (V:View S X) (W:View S Y) :
    (V.prod W).supp ⊆ V.supp ∪ W.supp:=by
  rw [prod,supp_sup]
  exact Set.union_subset_union (supp_comap ..) (supp_comap ..)
theorem supp_pi {J:Type} [Finite J] {D:J→Type} (V:∀ j,View S (D j)) :
    (pi V).supp ⊆ ⋃ j,(V j).supp:=by
  rw [pi,supp_join]
  exact Set.iUnion_mono fun _=>supp_comap ..
theorem supp_pow (V:View S X) (n:ℕ) :
    (V.pow n).supp ⊆ V.supp:=
  (supp_pi _).trans (Set.iUnion_subset fun _=>Set.Subset.refl _)
theorem map_congr (V:View S X) {p q:S→S'} (h:Set.EqOn p q V.supp) :
    V.map p=V.map q:=by
  apply View.ext; intro t x y
  constructor <;> intro k s e
  · by_cases hs:s∈V.supp
    · exact k s ((h hs).trans e)
    · exact V.rel_of_notMem hs _ _
  · by_cases hs:s∈V.supp
    · exact k s ((h hs).symm.trans e)
    · exact V.rel_of_notMem hs _ _
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y:Type} [Finite X] [Finite Y]
@[simp]
theorem separates_view (L:Layout S X):L.view.Separates:=fun _ _=>L.separate
@[simp]
theorem supp_view (L:Layout S X):L.view.supp=L.supp:=rfl
theorem view_atom (s:S) (X:Type) [Finite X] :
    (atom s X).view=View.atom s X:=rfl
theorem view_subsingle (S X:Type) [Subsingleton X] :
    (subsingle S X).view = ⊥ :=rfl
theorem view_prod (L:Layout S X) (M:Layout S Y) :
    (L.prod M).view=L.view.prod M.view:=rfl
theorem view_pi {I:Type} [Finite I] {A:I→Type} [∀ i,Finite (A i)]
    (L:∀ i,Layout S (A i)) :
    (pi L).view=View.pi (fun i=>(L i).view):=rfl
theorem view_pow (L:Layout S X) (n:ℕ) :
    (L.pow n).view=L.view.pow n:=rfl
theorem view_comap (L:Layout S X) (e:Y ≃ X) :
    (L.comap e).view=L.view.comap e:=rfl
theorem view_map (L:Layout S X) (p:S→S') :
    (L.map p).view=L.view.map p:=rfl
theorem has_view_iff (L:Layout S X) (s:S) {A:Type} (f:X→A) :
    L.view.Has s f↔L.At s f:=Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
-- OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S X Y K:Type}
def push [AddCommMonoid K] (f:X→Y) (T:X→K) (y:Y):K:=
  ∑ᶠ x:{x // f x=y},T x
variable (V:View S X)
def setoid (s:S):Setoid X:=⟨V.rel s,V.equivalence s⟩
def Space:Type:=∀ s,Quotient (V.setoid s)
instance [Finite X]:Finite V.Space:=by
  let g:V.Space→(∀ s:V.supp,Quotient (V.setoid s)):=
    fun x s=>x s
  have:=V.finite_supp.fintype
  apply Finite.of_injective g
  intro x y h
  funext s
  by_cases hs:s∈V.supp
  · exact congrFun h ⟨s,hs⟩
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _=>Quotient.sound (V.rel_of_notMem hs _ _)
def encode (x:X):V.Space:=fun s=>Quotient.mk (V.setoid s) x
def layout:Layout S V.Space where
  rel s x y:=x s=y s
  equivalence _:=⟨fun _=>rfl,Eq.symm,Eq.trans⟩
  separate h:=funext h
  glue _ f:=⟨fun s=>f s s,fun _=>rfl⟩
@[simp]
theorem rel_layout_encode (s:S) (x y:X) :
    V.layout.rel s (V.encode x) (V.encode y)↔V.rel s x y:=
  ⟨Quotient.exact,@Quotient.sound X (V.setoid s) x y⟩
def expand [AddCommMonoid K] (T:X→K):V.Space→K:=
  push V.encode T
variable {V}
def IRes [CommRing K] (R:Subring K) (V:View S X) (T:X→K)
    (W:View S Y) (U:Y→K):Prop:=
  V.layout.IRes R (V.expand T) W.layout (W.expand U)
abbrev Res [CommRing K] (V:View S X) (T:X→K) (W:View S Y) (U:Y→K):Prop:=
  V.IRes ⊤ T W U
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end
-- OAI.NumberTheory.RankCircuits.Modular.Mixture
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z:Type} {L:Layout S X} {M:Layout S Y} {N:Layout S Z}
  {t t' :X→ℚ} {u:Y→ℚ} {v:Z→ℚ} {b k r b' k' r' :ℕ}
namespace Pure
lemma mono (h:Pure k L t) (hk:k≤k'):Pure k' L t:=by
  obtain ⟨f,loc,sm,e⟩:=h
  exact ⟨f,loc,fun s x=>(sm s x).mono hk,e⟩
lemma pull {a:Y→X} (h:Pure k L t) (ha:M.Local L a) :
    Pure k M (fun y=>t (a y)):=by
  obtain ⟨f,loc,sm,e⟩:=h
  exact ⟨fun s y=>f s (a y),fun s=>(loc s).pull ha,
    fun s _=>sm s _,fun _=>e _⟩
lemma mix (h:Pure k L t):Mixture k 0 L t:=
  ⟨Unit,inferInstance,fun _=>t,by simp,fun _=>h,by simp⟩
variable [Fintype S]
lemma iff:Pure k L t ↔
    ∃ f:S→X→ℚ,(∀ s,L.At s (f s)) ∧ (∀ s x,Small k (f s x)) ∧
      ∀ x,t x = ∏ s,f s x:=by
  simp only [Pure,finprod_eq_prod_of_fintype]
lemma const [Nonempty S] (L:Layout S X) {a:ℚ} (h:Small k a) :
    Pure k L (fun _=>a):=by
  classical
  let s:=Classical.arbitrary S
  refine iff.mpr ⟨fun j _=>if s=j then a else 1,fun _ _ _ _=>rfl,
    fun j _ => ?_,fun x=>(Fintype.prod_ite_eq s (fun _=>a)).symm⟩
  dsimp only
  split
  · exact h
  · exact Small.one
lemma eq [DecidableEq Y] {a a' :X→Y} (ha:L.Local M a) (ha' :L.Local M a') :
    Pure 0 L (fun x=>if a x=a' x then 1 else 0):=by
  classical
  refine iff.mpr ⟨fun s x=>if M.rel s (a x) (a' x) then 1 else 0,?_,?_,?_⟩
  · intro s x y he
    exact if_congr
      ⟨fun h=>M.trans (M.symm (ha s he)) (M.trans h (ha' s he)),
       fun h=>M.trans (ha s he) (M.trans h (M.symm (ha' s he)))⟩ rfl rfl
  · intro s x
    dsimp only
    split
    · exact Small.one
    · exact Small.zero
  · intro x
    have h:a x=a' x↔∀ s,M.rel s (a x) (a' x):=
      ⟨fun e s=>by rw [e]; exact M.refl ..,fun e=>M.separate e⟩
    simp only [Finset.prod_boole,Finset.mem_univ,forall_true_left,h]
lemma entry (h:Pure k L t) (x:X):Small (k * Fintype.card S) (t x):=by
  obtain ⟨f,_,sm,e⟩:=iff.mp h
  rw [e,← Finset.card_univ]
  exact Small.prod (fun s _=>sm s x)
lemma mul (h:Pure k L t) (h' :Pure k' L t') :
    Pure (k+k') L (fun x=>t x * t' x):=by
  obtain ⟨f,loc,sm,e⟩:=iff.mp h
  obtain ⟨g,loc',sm',e'⟩:=iff.mp h'
  exact iff.mpr ⟨fun s x=>f s x * g s x,
    fun s x y h=>congrArg₂ _ (loc s x y h) (loc' s x y h),
    fun s x=>(sm s x).mul (sm' s x),
    fun x=>by rw [e,e',Finset.prod_mul_distrib]⟩
lemma pow (h:Pure k L t) (n:ℕ):Pure (k*n) (L.pow n) (tpow t n):=by
  obtain ⟨f,loc,sm,e⟩:=iff.mp h
  exact iff.mpr ⟨fun s=>tpow (f s) n,
    fun s _ _ h=>Finset.prod_congr rfl (fun i _=>loc s _ _ (h i)),
    fun s=>Small.pow_entries (sm s),
    fun x=>by simp only [tpow_apply,e]; rw [Finset.prod_comm]⟩
lemma map [Fintype S'] (h:Pure k L t) (a:S→S') :
    Pure (k * Fintype.card S) (L.map a) t:=by
  classical
  obtain ⟨f,loc,sm,e⟩:=iff.mp h
  refine iff.mpr ⟨fun j x => ∏ s:{s // a s=j},f s x,
    fun j x y h=>Finset.prod_congr rfl (fun s _=>loc s x y (h s s.property)),
    fun j x => ?_,fun x=>(e x).trans (Fintype.prod_fiberwise a (fun s=>f s x)).symm⟩
  dsimp only
  refine Small.mono (Small.prod (k:=k) ?_) (Nat.mul_le_mul_left k ?_)
  · exact fun s _=>sm s x
  rw [Finset.card_univ]
  exact Fintype.card_subtype_le _
lemma contract [Nonempty S] [Fintype Y] {z:X × Y→ℚ}
    (h:Pure k (L.prod M) z) (hc:Fintype.card Y≤2 ^ b) :
    Pure (k+b) L (fun x => ∑ y,z (x,y)):=by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simpa using const (k:=k+b) L Small.zero
  obtain ⟨f,loc,sm,e⟩:=iff.mp h
  let (s:S):=Fintype.ofFinite (M.Leg s)
  refine iff.mpr ⟨fun s x => ∑ᶠ y:M.Leg s,f s (x,y.out),
    fun s _ _ h=>finsum_congr (fun y=>loc s _ _ ⟨h,M.refl ..⟩),?_,?_⟩
  · intro s x
    dsimp only
    rw [finsum_eq_sum_of_fintype]
    refine Small.sum (fun _ _=>sm _ _) ?_
    rw [Finset.card_univ]
    exact (Fintype.card_le_of_surjective (M.coord s)
      (fun y=>⟨_,M.coord_out s y⟩)).trans hc
  · intro x
    simp only [e]
    exact M.sum_factor _ (by simp) (fun s y=>f s (x,y))
      fun s _ _ h=>loc s _ _ ⟨L.refl ..,h⟩
end Pure
namespace Mixture
lemma mono (h:Mixture k r L t) (hk:k≤k') (hr:r≤r'):Mixture k' r' L t:=by
  obtain ⟨I,_,z,c,p,e⟩:=h
  exact ⟨I,inferInstance,z,c.trans (pow_le_pow_right₀ one_le_two hr),
    fun i=>(p i).mono hk,e⟩
lemma pull {a:Y→X} (h:Mixture k r L t) (ha:M.Local L a) :
    Mixture k r M (fun y=>t (a y)):=by
  obtain ⟨I,_,z,c,p,e⟩:=h
  exact ⟨I,inferInstance,_,c,fun i=>(p i).pull ha,fun _=>e _⟩
variable [Fintype S]
lemma entry (h:Mixture k r L t) (x:X) :
    Small (k * Fintype.card S + r) (t x):=by
  obtain ⟨I,_,z,c,p,e⟩:=h
  rw [e]
  exact Small.sum (fun i _=>(p i).entry x) (by simpa)
lemma mul (h:Mixture k r L t) (h' :Mixture k' r' L t') :
    Mixture (k+k') (r+r') L (fun x=>t x * t' x):=by
  obtain ⟨I,_,z,c,p,e⟩:=h
  obtain ⟨J,_,z',c',p',e'⟩:=h'
  refine ⟨I × J,inferInstance,_,?_,fun a=>(p a.1).mul (p' a.2),?_⟩
  · rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul c c'
  · intro x
    dsimp only
    rw [e,e',Finset.sum_mul]
    simp only [Finset.mul_sum,Fintype.sum_prod_type]
lemma map [Fintype S'] (h:Mixture k r L t) (a:S→S') :
    Mixture (k * Fintype.card S) r (L.map a) t:=by
  obtain ⟨I,_,z,c,p,e⟩:=h
  exact ⟨I,inferInstance,z,c,fun i=>(p i).map a,e⟩
variable [Nonempty S]
lemma contract [Fintype Y] {f:X × Y→ℚ} (h:Mixture k r (L.prod M) f)
    (hc:Fintype.card Y≤2 ^ b) :
    Mixture (k+b) r L (fun x => ∑ y,f (x,y)):=by
  obtain ⟨I,_,z,c,p,e⟩:=h
  refine ⟨I,inferInstance,_,c,fun i=>(p i).contract hc,fun x => ?_⟩
  simp only [e]
  exact Finset.sum_comm
lemma padded (h:Mixture k r L t) :
    ∃ z:Fin (2 ^ r)→X→ℚ,(∀ i,Pure k L (z i)) ∧ ∀ x,t x = ∑ i,z i x:=by
  obtain ⟨I,_,z,c,p,e⟩:=h
  obtain ⟨a⟩:Nonempty (I ↪ Fin (2 ^ r)):=
    Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨Function.extend a z (fun _ _=>0),fun i => ?_,?_⟩
  · by_cases hi:∃ j,a j=i
    · obtain ⟨j,rfl⟩:=hi
      rw [a.injective.extend_apply]
      exact p j
    · rw [Function.extend_apply' _ _ _ hi]
      exact Pure.const L Small.zero
  · intro x
    apply (e x).trans
    refine Fintype.sum_of_injective a a.injective _ _ ?_ ?_
    · intro i hi
      rw [Function.extend_apply' _ _ _ hi]
    · intro i
      rw [a.injective.extend_apply]
end Mixture
end OAI.NumberTheory.RankCircuits.Modular
end
end
-- OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y:Type} [Field K]
structure Raw (K S:Type) [Field K] where
  X:Type
  [finite:Finite X]
  lay:Layout S X
  val:X→K
instance cabLaunchInst1223x1:(fun {t:Sort _} (_:t)=>t) (@Raw.finite):= @Raw.finite
variable {r s t:Raw K S}
namespace Raw
abbrev of [Finite X] (L:Layout S X) (T:X→K):Raw K S:=⟨X,L,T⟩
def Iso (r s:Raw K S):Prop:=
  ∃ e:r.X ≃ s.X,r.lay.Local s.lay e ∧ ∀ x,r.val x=s.val (e x)
lemma Iso.refl (r:Raw K S):Iso r r:=⟨Equiv.refl _,r.lay.local_id,fun _=>rfl⟩
lemma Iso.symm (h:Iso r s):Iso s r:=
  let ⟨e,he,hv⟩:=h
  ⟨e.symm,he.symm,fun x=>by rw [hv,e.apply_symm_apply]⟩
lemma Iso.trans (h:Iso r s) (g:Iso s t):Iso r t:=
  let ⟨e,he,hv⟩:=h
  let ⟨f,hf,hw⟩:=g
  ⟨e.trans f,hf.comp he,fun x=>(hv x).trans (hw _)⟩
lemma Iso.zero (h:Iso r s) (z:s.val=0):r.val=0:=
  let ⟨_,_,hv⟩:=h
  funext fun x=>by rw [hv,z]; rfl
def Rel (r s:Raw K S):=Iso r s ∨ (r.val=0 ∧ s.val=0)
lemma Rel.zero (h:Rel r s) (z:s.val=0):r.val=0:=
  h.elim (fun i=>i.zero z) And.left
lemma Rel.refl (r:Raw K S):Rel r r:= .inl (.refl r)
lemma Rel.symm (h:Rel r s):Rel s r:=h.imp Iso.symm And.symm
lemma Rel.trans (h:Rel r s) (g:Rel s t):Rel r t:=by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i=>i.trans g) (fun zz=>⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩
def isoSetoid (K S:Type) [Field K]:Setoid (Raw K S):=
  ⟨Rel,Rel.refl,Rel.symm,Rel.trans⟩
end Raw
def Obj (K S:Type) [Field K]:=Quotient (Raw.isoSetoid K S)
def Raw.obj (r:Raw K S):Obj K S:=Quotient.mk _ r
lemma Raw.obj_eq:r.obj=s.obj↔Raw.Rel r s:=
  ⟨Quotient.exact,@Quotient.sound _ (Raw.isoSetoid K S) r s⟩
lemma Obj.induct {motive:Obj K S→Prop} (o:Obj K S) (mk:∀ r,motive (Raw.obj r)) :
    motive o:=
  Quotient.inductionOn o mk
lemma Obj.exists_rep (o:Obj K S):∃ r:Raw K S,r.obj=o:=
  Quotient.mk_surjective o
abbrev Raw.one (K S:Type) [Field K]:Raw K S:=
  .of (.subsingle S Unit) (fun _=>1)
abbrev Raw.prod (r s:Raw K S):Raw K S:=
  .of (r.lay.prod s.lay) (tmul r.val s.val)
lemma Raw.prod_zero_left (z:r.val=0):(r.prod s).val=0:=by
  funext x
  change r.val x.1 * _=0
  rw [z]
  exact zero_mul _
lemma Raw.prod_zero_right (z:s.val=0):(r.prod s).val=0:=by
  funext x
  change _ * s.val x.2=0
  rw [z]
  exact mul_zero _
instance:One (Obj K S):=⟨(Raw.one K S).obj⟩
instance:Mul (Obj K S) where
  mul:=Quotient.lift₂ (fun r s:Raw K S=>(r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f,fun i _ _ h=>⟨he i h.1,hf i h.2⟩,
          fun x=>congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a,Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a,Raw.prod_zero_left b⟩)
@[simp] lemma Raw.one_obj:(Raw.one K S).obj=1:=rfl
@[simp] lemma Raw.prod_obj (r s:Raw K S):(r.prod s).obj=r.obj * s.obj:=rfl
instance:CommMonoid (Obj K S) where
  one_mul x:=by
    obtain ⟨r,rfl⟩:=x.exists_rep
    rw [← Raw.one_obj,← Raw.prod_obj,Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit,fun _ _ _ h=>h.2,fun x=>one_mul (r.val x.2)⟩
  mul_one x:=by
    obtain ⟨r,rfl⟩:=x.exists_rep
    rw [← Raw.one_obj,← Raw.prod_obj,Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit,fun _ _ _ h=>h.1,fun x=>mul_one (r.val x.1)⟩
  mul_comm x y:=by
    obtain ⟨r,rfl⟩:=x.exists_rep
    obtain ⟨s,rfl⟩:=y.exists_rep
    rw [← Raw.prod_obj,← Raw.prod_obj,Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X,fun _ _ _ h=>⟨h.2,h.1⟩,
      fun x=>mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z:=by
    obtain ⟨r,rfl⟩:=x.exists_rep
    obtain ⟨s,rfl⟩:=y.exists_rep
    obtain ⟨t,rfl⟩:=z.exists_rep
    simp only [← Raw.prod_obj,Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X,fun _ _ _ h=>⟨h.1.1,h.1.2,h.2⟩,
      fun x=>mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩
namespace Raw
abbrev pi [Fintype I] (R:I→Raw K S):Raw K S:=
  .of (.pi fun i=>(R i).lay) (tpi fun i=>(R i).val)
@[simp] lemma pi_obj [Fintype I] (R:I→Raw K S) :
    (pi R).obj = ∏ i,(R i).obj:=by
  classical
  induction hn:Fintype.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty,← one_obj,obj_eq]
      exact .inl ⟨Equiv.ofUnique _ _,fun _ _ _ _=>trivial,
        fun x=>Fintype.prod_empty (f:=fun i=>(R i).val (x i))⟩
    · let T (j:{j // j ≠ i}):=R j
      have ht:(pi T).obj = ∏ j:{j // j ≠ i},(R j).obj:=
        ih _ (hn ▸ Fintype.card_subtype_lt (p:=(· ≠ i)) (x:=i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,← ht,← prod_obj,obj_eq]
      exact .inl ⟨Equiv.piSplitAt i (fun j=>(R j).X),fun _ _ _ h=>⟨h i,fun _=>h _⟩,
        fun x=>Fintype.prod_eq_mul_prod_subtype_ne (fun j=>(R j).val (x j)) i⟩
abbrev power (r:Raw K S) (n:ℕ):=pi (fun _:Fin n=>r)
@[simp] lemma power_obj (r:Raw K S) (n:ℕ):(r.power n).obj=r.obj ^ n:=by
  simp only [power,pi_obj,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
abbrev map (f:S→S') (r:Raw K S):Raw K S' :=
  .of (r.lay.map f) r.val
lemma map_prod (f:S→S') (r s:Raw K S) :
    map f (r.prod s)=(r.map f).prod (s.map f):=
  congrArg (fun L=>of L (r.prod s).val) (Layout.map_prod ..)
lemma map_one (f:S→S'):map f (one K S)=one K S' :=by
  refine congrArg (fun L=>of L (one K S).val)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  apply Layout.ext; intros
  simp
lemma map_map (f:S→S') (g:S' → S'') (r:Raw K S) :
    (r.map f).map g=r.map (g ∘ f):=
  congrArg (fun L=>of L r.val) (Layout.map_comp ..).symm
lemma map_id (r:Raw K S):r.map id=r:=
  congrArg (fun L=>of L r.val) (Layout.map_id _)
lemma Iso.map (h:Iso r s) (f:S→S'):Iso (r.map f) (s.map f):=
  let ⟨e,he,hv⟩:=h
  ⟨e,he.map f,hv⟩
end Raw
abbrev Raw.zero (K S:Type) [Field K]:Raw K S:=
  .of (.subsingle S Unit) 0
instance:Zero (Obj K S):=⟨(Raw.zero K S).obj⟩
@[simp] lemma Raw.zero_obj:(Raw.zero K S).obj=0:=rfl
lemma Raw.obj_zero:r.obj=0↔r.val=0:=by
  rw [← zero_obj,obj_eq]
  exact ⟨fun h=>h.zero rfl,fun z => .inr ⟨z,rfl⟩⟩
lemma Raw.obj_ne:r.obj ≠ 0↔r.val ≠ 0:=not_congr Raw.obj_zero
lemma Raw.exists_ne (h:r.obj ≠ 0):∃ i,r.val i ≠ 0:=by
  by_contra! g
  exact h (obj_zero.mpr (funext g))
lemma Raw.iso_of (h:r.obj=s.obj) (z:r.obj ≠ 0):r.Iso s:=
  (obj_eq.mp h).resolve_right fun hz=>z (obj_zero.mpr hz.1)
instance:CommMonoidWithZero (Obj K S) where
  zero_mul x:=by
    obtain ⟨r,rfl⟩:=x.exists_rep
    exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
  mul_zero x:=by
    obtain ⟨r,rfl⟩:=x.exists_rep
    exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)
instance:Nontrivial (Obj K S):=
  ⟨1,0,fun h=>one_ne_zero (congrFun ((Raw.obj_zero (r:= .one K S)).mp h) ())⟩
def Obj.map (f:S→S'):Obj K S →*₀ Obj K S' where
  map_zero' :=Raw.obj_zero.mpr rfl
  toFun:=Quotient.lift (fun r=>(r.map f).obj)
    (fun r s h=>Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i=>i.map f) id))
  map_one' :=congrArg Raw.obj (Raw.map_one f)
  map_mul' x y:=by
    obtain ⟨r,rfl⟩:=x.exists_rep
    obtain ⟨s,rfl⟩:=y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)
@[simp] lemma Raw.map_obj (f:S→S') (r:Raw K S) :
    (r.map f).obj=Obj.map f r.obj:=rfl
lemma Obj.map_map (f:S→S') (g:S' → S'') (x:Obj K S) :
    map g (map f x)=map (g ∘ f) x:=by
  obtain ⟨r,rfl⟩:=x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)
lemma Obj.map_id (x:Obj K S):map id x=x:=by
  obtain ⟨r,rfl⟩:=x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)
instance:NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h:=by
    obtain ⟨r,rfl⟩:=x.exists_rep
    obtain ⟨s,rfl⟩:=y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩:=Raw.exists_ne g.1
    obtain ⟨j,hj⟩:=Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))
@[simp] lemma Obj.map_eq_zero (f:S→S') (x:Obj K S):map f x=0↔x=0:=by
  obtain ⟨r,rfl⟩:=x.exists_rep
  rw [← Raw.map_obj,Raw.obj_zero,Raw.obj_zero]
lemma Raw.res_zero (r:Raw K S) (z:s.val=0):r.lay.Res r.val s.lay s.val:=by
  let:=Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay (fun _=>0)
  simpa using Layout.res_kernel r.val ((r.lay.prod s.lay).pure_const (0:K))
lemma Raw.Rel.res (h:Rel r s):r.lay.Res r.val s.lay s.val:=by
  rcases h with i|z
  · obtain ⟨e,a,h⟩:=i.symm
    rw [funext h]
    exact Layout.res_pull _ a
  · exact Raw.res_zero r z.2
namespace Obj
def Res:Obj K S→Obj K S→Prop:=
  Quotient.lift₂ (fun r s:Raw K S=>r.lay.Res r.val s.lay s.val) (by
    intro a b c d f g
    change a.Rel c at f
    change b.Rel d at g
    exact propext ⟨fun h=>(f.symm.res.trans h).trans g.res,
      fun h=>(f.res.trans h).trans g.symm.res⟩)
variable {x y z a b:Obj K S}
lemma res_obj:r.obj.Res s.obj↔r.lay.Res r.val s.lay s.val:=Iff.rfl
lemma Res.refl (x:Obj K S):x.Res x:=by
  induction x using Obj.induct
  exact res_obj.mpr (Layout.res_refl _ _)
lemma Res.trans (h:x.Res y) (g:y.Res z):x.Res z:=by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr ((res_obj.mp h).trans (res_obj.mp g))
lemma Res.zero (x:Obj K S):x.Res 0:=by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl
lemma Res.mul (h:x.Res y) (g:a.Res b):(x * a).Res (y * b):=by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj,← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)
lemma Res.ne (h:x.Res y) (hy:y ≠ 0):x ≠ 0:=by
  rintro rfl
  obtain ⟨r,rfl⟩:=y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩:=h
  exact hy (Raw.obj_zero.mpr (funext fun i=>by rw [e]; simp [Raw.zero,Raw.of]))
lemma Res.pure (hx:x ≠ 0) (h:r.lay.Pure r.val):x.Res r.obj:=by
  obtain ⟨s,rfl⟩:=x.exists_rep
  obtain ⟨i,hi⟩:=Raw.exists_ne hx
  rw [res_obj]
  have eq:r.val=fun j=>s.val i * ((s.val i)⁻¹ * r.val j):=by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f:=fun _=>i) s.val (fun k _ _ _=>s.lay.refl k i)
    ((r.lay.pure_const _).mul h)
lemma Res.one (hx:x ≠ 0):x.Res 1:=
  Res.pure (r:= .one K S) hx (Layout.pure_const _ 1)
lemma Res.map (h:x.Res y) (f:S→S'):(Obj.map f x).Res (Obj.map f y):=by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj,← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f
lemma Res.pow (h:x.Res y) (n:ℕ):(x^n).Res (y^n):=by
  induction n with
  | zero=>rw [pow_zero,pow_zero]; exact Res.refl _
  | succ n ih=>rw [pow_succ,pow_succ]; exact ih.mul h
lemma Res.prod {J:Type*} {s:Finset J} {f g:J→Obj K S}
    (h:∀ i∈s,(f i).Res (g i)) :
    (∏ i∈s,f i).Res (∏ i∈s,g i):=by
  induction s using Finset.induction_on with
  | empty=>simp only [Finset.prod_empty]; exact Res.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj=>h _ (Finset.mem_insert_of_mem hj))
def supp (x:Obj K S):Set S:=if x=0 then ∅ else (Quotient.out x).lay.supp
@[simp] lemma supp_zero:(0:Obj K S).supp = ∅ :=ite_eq_left rfl
lemma supp_obj (hr:r.obj ≠ 0):r.obj.supp=r.lay.supp:=by
  rw [supp,ite_eq_right hr]
  obtain ⟨e,he,_⟩:=Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x,e.symm y,fun g=>h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x,e y,fun g=>h ?_⟩
    simpa using he.symm i g
lemma supp_obj_le (r:Raw K S):r.obj.supp ⊆ r.lay.supp:=by
  by_cases h:r.obj=0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset
lemma finite_supp (x:Obj K S):x.supp.Finite:=by
  obtain ⟨r,rfl⟩:=x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)
lemma supp_mul (hx:x ≠ 0) (hy:y ≠ 0):(x*y).supp=x.supp ∪ y.supp:=by
  obtain ⟨r,rfl⟩:=x.exists_rep
  obtain ⟨s,rfl⟩:=y.exists_rep
  rw [← Raw.prod_obj,supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx,supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩:=Raw.exists_ne hx
  obtain ⟨j,_⟩:=Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j),fun a=>h a.1⟩
  · exact ⟨(i,u),(i,v),fun a=>h a.2⟩
lemma supp_of_dvd (hy:y ≠ 0) (h:x ∣ y):x.supp ⊆ y.supp:=by
  obtain ⟨z,rfl⟩:=h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left
lemma supp_map (f:S→S') (x:Obj K S):(map f x).supp=f '' x.supp:=by
  by_cases h:x=0
  · simp [h]
  · obtain ⟨r,rfl⟩:=x.exists_rep
    rw [supp_obj h,← Raw.map_obj,supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _
lemma map_congr {f g:S→S'} (h:Set.EqOn f g x.supp):map f x=map g x:=by
  by_cases z:x=0
  · simp [z]
  obtain ⟨r,rfl⟩:=x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L=>(Raw.of L r.val).obj) (r.lay.map_congr h)
end Obj
namespace Raw
variable (K)
abbrev edge (a b:S) (X:Type) [Finite X]:Raw K S:=
  .of (.wire a b X) (wire X K)
@[simp]
lemma edge_ne (a b:S) (X:Type) [Finite X] [Nonempty X]:(edge K a b X).obj ≠ 0:=by
  rw [obj_ne]
  intro h
  have g:=congrFun h (Classical.arbitrary X,Classical.arbitrary X)
  simp [wire] at g
variable (a b:S) [Finite X]
lemma map_edge (f:S→S'):(edge K a b X).map f=edge K (f a) (f b) X:=by
  refine congrArg (fun L=>of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]
lemma edge_equiv [Finite Y] (e:X ≃ Y) :
    (edge K a b X).obj=(edge K a b Y).obj:=by
  refine obj_eq.mpr (.inl ⟨e.prodCongr e,
    fun _ _ _ h=>⟨fun g=>congrArg e (h.1 g),fun g=>congrArg e (h.2 g)⟩,?_⟩)
  intro p
  change wire X K p=wire Y K (e p.1,e p.2)
  simp [wire]
lemma edge_pow (n:ℕ) :
    (edge K a b X).obj ^ n=(edge K a b (Fin n→X)).obj:=by
  rw [← power_obj,obj_eq]
  refine .inl ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _=>X) (fun _=>X),
    fun _ _ _ h=>⟨fun g=>funext (fun i=>(h i).1 g),
      fun g=>funext (fun i=>(h i).2 g)⟩,?_⟩
  intro p
  change ∏ i,wire X K (p i)=wire _ K (fun i=>(p i).1,fun i=>(p i).2)
  simp [wire,Finset.prod_boole,funext_iff]
variable [Finite I]
abbrev label (f:I→S) (X:Type) [Finite X]:Raw K S:=
  .of (.shared f X) (shared I X K)
@[simp] lemma label_ne (f:I→S) (X:Type) [Finite X] [Nonempty X] :
    (label K f X).obj ≠ 0:=by
  rw [obj_ne]
  intro h
  have g:=congrFun h (fun _=>Classical.arbitrary X)
  simp [shared] at g
lemma map_label (g:S→S') (f:I→S) :
    (label K f X).map g=label K (g ∘ f) X:=by
  refine congrArg (fun L=>of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]
lemma label_pow (f:I→S) (n:ℕ) :
    (label K f X).obj ^ n=(label K f (Fin n→X)).obj:=by
  rw [← power_obj,obj_eq]
  refine .inl ⟨Equiv.piComm (fun _ _=>X),
    fun _ _ _ h i g=>funext (fun j=>h j i g),?_⟩
  intro p
  change ∏ j,shared I X K (p j)=shared I _ K (fun i j=>p j i)
  simp [shared,Finset.prod_boole,funext_iff]
  exact if_congr (forall_comm.trans (forall_congr' fun _=>forall_comm)) rfl rfl
end Raw
variable {L:Type} [Field L]
abbrev Raw.base (f:K →+* L) (r:Raw K S):Raw L S:=
  .of r.lay (fun i=>f (r.val i))
lemma Raw.base_obj_zero (f:K →+* L):(r.base f).obj=0↔r.obj=0:=by
  rw [obj_zero,obj_zero,funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change f (r.val i)=0↔r.val i=0
  constructor
  · exact fun h=>of_not_not fun g=>((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
  · rintro h; rw [h,map_zero]
def Obj.base (f:K →+* L):Obj K S →*₀ Obj L S where
  toFun:=Quotient.lift (fun r=>(r.base f).obj) (by
    intro r s h
    rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
    · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i=>congrArg f (h i)⟩)
    · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
        ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
  map_zero' :=(Raw.base_obj_zero (r:= .zero K S) f).mpr rfl
  map_one' :=show ((Raw.one K S).base f).obj=(Raw.one L S).obj from
    congrArg (fun t=>(Raw.of (.subsingle S Unit) t).obj) (funext fun _=>map_one f)
  map_mul' x y:=by
    obtain ⟨r,rfl⟩:=x.exists_rep
    obtain ⟨s,rfl⟩:=y.exists_rep
    exact congrArg (fun t=>(Raw.of (r.lay.prod s.lay) t).obj)
      (funext fun i=>map_mul f (r.val i.1) (s.val i.2))
@[simp] lemma Raw.base_obj (f:K →+* L):(r.base f).obj=Obj.base f r.obj:=rfl
lemma Obj.Res.base {x y:Obj K S} (h:x.Res y) (f:K →+* L) :
    (Obj.base f x).Res (Obj.base f y):=by
  obtain ⟨r,rfl⟩:=x.exists_rep
  obtain ⟨s,rfl⟩:=y.exists_rep
  rw [← Raw.base_obj,← Raw.base_obj,Obj.res_obj]
  exact (Obj.res_obj.mp h).hom f
@[simp]
lemma Obj.base_eq_zero (f:K →+* L) (x:Obj K S):base f x=0↔x=0:=by
  obtain ⟨r,rfl⟩:=x.exists_rep
  exact Raw.base_obj_zero f
lemma Obj.map_base (g:S→S') (f:K →+* L) (x:Obj K S) :
    map g (base f x)=base f (map g x):=by
  obtain ⟨r,rfl⟩:=x.exists_rep
  rfl
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
-- OAI.NumberTheory.Transcendence.Tensor.Price.Basic
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z:Type}
theorem bits_nonneg (X:Type):0≤bits X:=by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
theorem bits_congr (e:X ≃ Y):bits X=bits Y:=by
  rw [bits,bits,Nat.card_congr e]
theorem bits_eq (X:Type) [Fintype X] :
    bits X=Real.logb 2 (Fintype.card X):=by rw [bits,Nat.card_eq_fintype_card]
theorem bits_le_iff (X:Type) [Fintype X] [Nonempty X] (r:ℝ) :
    bits X≤r↔(Fintype.card X:ℝ)≤(2:ℝ)^r:=by
  rw [bits_eq,Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem rpow_bits (X:Type) [Fintype X] [Nonempty X] :
    (2:ℝ)^(bits X)=Fintype.card X:=by
  rw [bits_eq,Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem card_le_rpow_bits (X:Type) [Fintype X] :
    (Fintype.card X:ℝ)≤(2:ℝ)^(bits X):=by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero,Nat.cast_zero]
    positivity
  rw [rpow_bits]
theorem bits_subsingleton (X:Type) [Subsingleton X]:bits X=0:=by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] theorem bits_bool:bits Bool=1:=by norm_num [bits_eq]
theorem bits_fun (X Y:Type) [Finite X] :
    bits (X→Y)=Nat.card X * bits Y:=by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
theorem bits_prod (X Y:Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y)=bits X + bits Y:=by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
theorem bits_pi {I:Type} [Fintype I] (X:I→Type)
    [∀ i,Finite (X i)] [∀ i,Nonempty (X i)] :
    bits (∀ i,X i) = ∑ i,bits (X i):=by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _=>Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
def map (W:Wires S) (f:S→S'):Wires S' where
  E:=W.E
  src:=fun i=>f (W.src i)
  dst:=fun i=>f (W.dst i)
  alphabet:=W.alphabet
theorem layout_map (W:Wires S) (f:S→S') :
    (W.map f).layout=W.layout.map f:=by
  simp [map,layout,Layout.wire]
theorem cost_map_le [Dist S] [Dist S'] (W:Wires S) (f:S→S') {c:ℝ}
    (hf:∀ s t,dist (f s) (f t)≤c * dist s t) :
    (W.map f).cost≤c * W.cost:=by
  simp only [map,cost,Finset.mul_sum,← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
def empty (S:Type):Wires S where
  E:=Empty
  src:=Empty.elim
  dst:=Empty.elim
  alphabet:=fun _=>Unit
def single (s t:S) (X:Type) [Finite X] [Nonempty X]:Wires S where
  E:=Unit
  src:=fun _=>s
  dst:=fun _=>t
  alphabet:=fun _=>X
  finA:=fun _=>Fintype.ofFinite X
def append (V W:Wires S):Wires S where
  E:=V.E ⊕ W.E
  src:=Sum.elim V.src W.src
  dst:=Sum.elim V.dst W.dst
  alphabet:=Sum.elim V.alphabet W.alphabet
  finA:=Sum.rec V.finA W.finA
  nonempty:=Sum.rec V.nonempty W.nonempty
theorem cost_append [Dist S] (V W:Wires S) :
    (V.append W).cost=V.cost + W.cost:=by
  exact Fintype.sum_sum_type (fun i:V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
def join (V W:Wires S) (p:V.Index × W.Index):(V.append W).Index:=
  Sum.rec p.1 p.2
theorem tensor_join (V W:Wires S) (p:V.Index × W.Index) (K:Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p)=tmul (V.tensor K) (W.tensor K) p:=by
  exact Fintype.prod_sum_type (fun i:V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
theorem local_join (V W:Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W):=by
  intro s x y h i
  cases i with
  | inl i=>exact h.1 i
  | inr i=>exact h.2 i
end Wires
variable [Dist S] {L:Layout S X} {M:Layout S Y}
variable {T T' :X→ℂ} {U:Y→ℂ} {p q r d:ℝ}
theorem Wires.supply (W:Wires S):Supply W.layout (W.tensor ℂ) W.cost:=
  ⟨W,le_rfl,W.layout.res_refl _⟩
theorem Supply.mono (h:Supply L T p) (hp:p≤q):Supply L T q:=by
  obtain ⟨W,hw,e⟩:=h
  exact ⟨W,hw.trans hp,e⟩
theorem Supply.res [Finite X] (h:Supply L T p) (hr:L.Res T M U) :
    Supply M U p:=by
  obtain ⟨W,hw,e⟩:=h
  exact ⟨W,hw,e.trans hr⟩
theorem Supply.pull [Finite X] (h:Supply L T p)
    {f:Y→X} (hf:M.Local L f):Supply M (fun y=>T (f y)) p:=
  h.res (Layout.res_pull T hf)
theorem Supply.map [Dist S'] (h:Supply L T p) (f:S→S') {c:ℝ}
    (hc:0≤c) (hf:∀ s t,dist (f s) (f t)≤c * dist s t) :
    Supply (L.map f) T (c * p):=by
  obtain ⟨W,hw,e⟩:=h
  refine ⟨W.map f,(W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc),?_⟩
  rw [W.layout_map f]
  exact e.map f
theorem Supply.tmul (h:Supply L T p) (k:Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q):=by
  obtain ⟨V,hv,e⟩:=h
  obtain ⟨W,hw,e'⟩:=k
  have z:=(V.append W).supply.pull (V.local_join W)
  rw [funext (fun p=>V.tensor_join W p ℂ),Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
theorem Layout.Pure.supply (h:L.Pure T):Supply L T 0:=by
  let W:=Wires.empty S
  let a:W.Index:=fun i=>Empty.elim i
  have hc:W.cost=0:=by
    have:IsEmpty W.E:=show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he:W.tensor ℂ a=1:=by
    have:IsEmpty W.E:=show IsEmpty Empty from inferInstance
    simp [Wires.tensor,tpi]
  have z:=W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
theorem supply_wire (s t:S) (X:Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X):=by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton,mul_zero]
    have e:wire X ℂ=fun _=>1:=funext fun p=>isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W:=Wires.single s t X
  let a (p:X × X):W.Index:=fun _=>p
  have ha:(Layout.wire s t X).Local W.layout a:=fun _ _ _ h _=>h
  have hc:W.cost=dist s t * bits X:=by
    have hcard: @Fintype.card W.E W.finE=1:=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _:W.E,dist s t * bits X)=_
    rw [Finset.sum_const,Finset.card_univ,hcard,one_nsmul]
  have he (p):W.tensor ℂ (a p)=wire X ℂ p:=by
    have hcard: @Fintype.card W.E W.finE=1:=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _:W.E,wire X ℂ p)=_
    rw [Finset.prod_const,Finset.card_univ,hcard,pow_one]
  simpa only [hc,he] using W.supply.pull ha
theorem Supply.mul [Finite X] (h:Supply L T p) (k:Supply L T' q) :
    Supply L (fun x=>T x * T' x) (p + q):=
  (h.tmul k).pull (L.local_id.prod L.local_id)
theorem supply_prod [Finite X] {I:Type*} {s:Finset I} {T:I→X→ℂ} {p:I→ℝ}
    (h:∀ i∈s,Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i∈s,T i x) (∑ i∈s,p i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (L.pure_const (1:ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his,Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
theorem supply_tpi {I:Type} [Fintype I] {X:I→Type} [∀ i,Finite (X i)]
    {L:∀ i,Layout S (X i)} {T:∀ i,X i→ℂ} {p:I→ℝ}
    (h:∀ i,Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i,p i):=
  supply_prod (fun i _=>(h i).pull (Layout.local_eval L i))
theorem Supply.tpow [Finite X] (h:Supply L T p) (n:ℕ) :
    Supply (L.pow n) (tpow T n) (n * p):=by
  simpa using supply_tpi (fun _:Fin n=>h)
theorem Supply.short (h:Supply L T p):ShortSupply L T p 0:=
  ⟨Unit,inferInstance,fun _=>T,by simp,fun _=>h,by simp⟩
namespace ShortSupply
theorem zero (L:Layout S X) (p r:ℝ):ShortSupply L 0 p r:=
  ⟨Empty,inferInstance,Empty.elim,
    by simp only [Fintype.card_empty,Nat.cast_zero]; positivity,fun i=>i.elim,by simp⟩
theorem mono (h:ShortSupply L T p r) (hp:p≤q) (hr:r≤d) :
    ShortSupply L T q d:=by
  obtain ⟨I,inst,W,hc,hw,e⟩:=h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i=>(hw i).mono hp,e⟩
theorem map [Dist S'] (h:ShortSupply L T p r) (f:S→S') {c:ℝ}
    (hc:0≤c) (hf:∀ s t,dist (f s) (f t)≤c * dist s t) :
    ShortSupply (L.map f) T (c * p) r:=by
  obtain ⟨I,inst,W,hI,hw,e⟩:=h
  exact ⟨I,inst,W,hI,fun i=>(hw i).map f hc hf,e⟩
theorem res [Finite X] (h:ShortSupply L T p r) (hr:L.Res T M U) :
    ShortSupply M U p r:=by
  let:=Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩:=hr
  obtain ⟨I,inst,W,hI,hw,he⟩:=h
  refine ⟨I,inst,fun i y => ∑ x,W i x * f (x,y),hI,
    fun i=>(hw i).res (Layout.res_kernel (W i) hf),?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pull [Finite X] (h:ShortSupply L T p r)
    {f:Y→X} (hf:M.Local L f):ShortSupply M (fun y=>T (f y)) p r:=
  h.res (Layout.res_pull T hf)
theorem tmul (h:ShortSupply L T p r) (k:ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d):=by
  obtain ⟨I,inst,V,hI,hv,rfl⟩:=h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩:=k
  refine ⟨I × J,inferInstance,fun a=>Tensor.tmul (V a.1) (W a.2),?_,
    fun a=>(hv a.1).tmul (hw a.2),?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,Real.rpow_add (by norm_num:(0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type,tmul_apply,Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
theorem mul [Finite X] (h:ShortSupply L T p r) (k:ShortSupply L T' q d) :
    ShortSupply L (fun x=>T x * T' x) (p + q) (r + d):=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
theorem Supply.tp [Finite X] (h:Supply L T p):TP L T p:=
  fun ε hε=>Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
theorem Layout.Pure.tp [Finite X] (h:L.Pure T):TP L T 0:=h.supply.tp
theorem Layout.At.tp [Finite X] {s:S} (h:L.At s T):TP L T 0:=h.pure.tp
theorem Wires.tp (W:Wires S):TP W.layout (W.tensor ℂ) W.cost:=W.supply.tp
theorem tp_wire (s t:S) (X:Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X):=
  (supply_wire ..).tp
namespace TP
theorem mono (h:TP L T p) (hp:p≤q):TP L T q:=by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
theorem congr (h:TP L T p) (e:∀ x,T x=T' x):TP L T' p:=funext e ▸ h
theorem of_forall_lt (h:∀ q,p<q→TP L T q):TP L T p:=by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
theorem zero (L:Layout S X) (p:ℝ):TP L 0 p:=by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e:tpow (0:X→ℂ) n=0:=by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..
theorem const (L:Layout S X) [Finite X] (c:ℂ):TP L (fun _=>c) 0:=
  (L.pure_const c).tp
theorem res [Finite X] (h:TP L T p) (hr:L.Res T M U):TP M U p:=by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
theorem pull [Finite X] (h:TP L T p) {f:Y→X} (hf:M.Local L f) :
    TP M (fun y=>T (f y)) p:=h.res (Layout.res_pull T hf)
theorem map [Dist S'] (h:TP L T p) (f:S→S') {c:ℝ}
    (hc:0≤c) (hf:∀ s t,dist (f s) (f t)≤c * dist s t) :
    TP (L.map f) T (c * p):=by
  intro ε hε
  let δ:=ε / (c+1)
  have hδ:0<δ:=by unfold δ; positivity
  have he:c * δ + δ=ε:=by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn:=hn.map f hc hf
  rw [Layout.pow,Layout.map_pi,← mul_assoc,mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
theorem mul [Finite X] (h:TP L T p) (k:TP L T' q) :
    TP L (fun x=>T x * T' x) (p + q):=by
  intro ε hε
  filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with n hn kn
  have e:tpow (fun x=>T x * T' x) n=fun x=>tpow T n x * tpow T' n x:=by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
theorem tmul [Finite X] [Finite Y] (h:TP L T p) (k:TP M U q) :
    TP (L.prod M) (tmul T U) (p + q):=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem smul [Finite X] (h:TP L T p) (c:ℂ):TP L (c • T) p:=
  ((const L c).mul h).mono (zero_add p).le
theorem prod [Finite X] {I:Type*} {s:Finset I} {T:I→X→ℂ} {p:I→ℝ}
    (h:∀ i∈s,TP L (T i) (p i)) :
    TP L (fun x => ∏ i∈s,T i x) (∑ i∈s,p i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his,Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
theorem tpi {I:Type} [Fintype I] {X:I→Type} [∀ i,Finite (X i)]
    {L:∀ i,Layout S (X i)} {T:∀ i,X i→ℂ} {p:I→ℝ}
    (h:∀ i,TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i,p i):=
  prod (fun i _=>(h i).pull (Layout.local_eval L i))
theorem tpow [Finite X] (h:TP L T p) (n:ℕ) :
    TP (L.pow n) (tpow T n) (n * p):=by
  simpa using tpi (fun _:Fin n=>h)
theorem contract [Finite X] [Fintype Y] {V:X × Y→ℂ} (h:TP (L.prod M) V p) :
    TP L (fun x => ∑ y,V (x,y)) p:=
  h.res (L.res_contract M V)
theorem trace [Finite X] [Fintype Y] {s t:S} {V:X × Y × Y→ℂ}
    (h:TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y,V (x,y,y)) (p + dist s t * bits Y):=by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
theorem send [Finite X] [Finite Y] {s t:S} {V:X × Y→ℂ}
    (h:TP (L.prod (Layout.atom t Y)) V p) {g:X→Y} (hg:L.At s g) :
    TP L (fun x=>V (x,g x)) (p + dist s t * bits Y):=by
  let:=Fintype.ofFinite Y
  have hf:(L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u=>(g u.1,u.2)):=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
theorem move [Finite X] [Finite Y] {t:S} {V:X × Y→ℂ}
    (h:TP (L.prod (Layout.atom t Y)) V p) (s:S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y):=by
  let M:=L.prod (Layout.atom s Y)
  have hf:(M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u=>(u.1.1,u.2)):=fun _ _ _ h=>⟨h.1.1,h.2⟩
  have hg:M.At s Prod.snd:=fun _ _ h=>h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B:Set S}
theorem mono (h:Width A p) (hp:p≤q):Width A q where
  nonneg:=h.nonneg.trans hp
  tp f hf X:=(h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
theorem subset (h:Width A p) (hB:B ⊆ A):Width B p where
  nonneg:=h.nonneg
  tp f hf X:=h.tp f (fun i=>hB (hf i)) X
end Width
theorem TP.sum_res [Finite X] [Finite Y] (h:TP L T p)
    {I:Type} [Fintype I] {U:I→Y→ℂ} {w:ℝ}
    (hw:Width (L.supp ∪ M.supp) w)
    (hr:∀ i,L.Res T M (U i)) :
    TP M (fun y => ∑ i,U i y) (p + w * bits I):=by
  let s:=(L.finite_supp.union M.finite_supp).toFinset
  have he:(s:Set S)=L.supp ∪ M.supp:=by simp [s]
  have hw' :=hw.tp (fun i:s=>(i:S))
    (by rw [← he]; exact fun i=>i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAI.NumberTheory.Transcendence.Tensor
end
end
-- OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open scoped Classical
def blockTensor (s:Finset Plane) {I X:Type} [Fintype I] (t:I→X→ℂ)
    (p:X × (↥s→I)):ℂ:=
  ∑ i,if p.2=(fun _=>i) then t i p.1 else 0
structure FlatTest where
  ρ {X:Type} (L:Layout Plane X) (t:X→ℂ):ℝ
  nonneg {X} [Finite X] [Nonempty X] (L:Layout Plane X) (t):0≤ρ L t
  zero {X} [Finite X] [Nonempty X] (L:Layout Plane X):ρ L 0=0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L:Layout Plane X} {M:Layout Plane Y} {t u} :
    L.Res t M u→ρ M u≤ρ L t
  prod {I} [Fintype I] {X:I→Type} [∀ i,Finite (X i)] [∀ i,Nonempty (X i)]
    (L:∀ i,Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i,ρ (L i) (t i)
  directSum (s:Finset Plane) (hs:2≤ s.card) :
    ∃ a:ℝ,0<a ∧ ∀ {X} [Finite X] [Nonempty X] (L:Layout Plane X),
      L.supp ⊆ s→∀ {I:Type} [Fintype I] [Nonempty I] (t:I→X→ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i,ρ L (t i) ^ a⁻¹
  bit (x y:Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ)=(2:ℝ) ^ dist x y
def FlatBound:Prop:=
  ∀ (p:Levels),p.Valid→∀ (s:Shape p) (h:FlatTest),
    h.ρ (Layout.pi fun I =>
      Layout.shared (fun i:Leg I=>point p.γ i.val) (s.Symbol I))
      s.Y≤2 ^ s.price
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end
end
