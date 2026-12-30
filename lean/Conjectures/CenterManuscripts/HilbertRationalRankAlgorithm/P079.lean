import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P078
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Square
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle
variable {D:Script} {S:Square D} [TapeTheory]
variable {s:S.menu} {X Y:S.tape.Cut} {f:D.R}
variable {d w w' r:ℝ} {u:FinPlace D.K}
variable (S)
omit [TapeTheory] in
lemma eventually_lo (s:S.menu) (p:Nat.Primes) (r:ℝ) :
  ∀ᶠ d in atTop,r <= s.val.lo p d:=by
 filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop ((r+s.val.err p)*s.val.b)]
  with d hd h
 rw [s.val.lo_pos p hd,le_sub_iff_add_le,le_div_iff₀ s.val.pos']
 exact h
lemma exists_gap_small (hx:S.tape.Small X) (hy:S.tape.Small Y) (hf:f.Good D.n)
  {ε:ℝ} (hε:0<ε) :
  let I:=(S.tape.act f).map X⊔Y
  ∃ p, ∀ d,gap (S.tape.read p d I)
   ((S.tape.digAct p d f).map (S.tape.read p d X)⊔S.tape.read p d Y)<=ε:=by
 intro I
 by_contra! h
 choose d hd using h
 have k:Summable (λp =>
   gap (S.tape.read p (d p) I)
    ((S.tape.digAct p (d p) f).map (S.tape.read p (d p) X)⊔S.tape.read p (d p) Y)) :=
  summable_of_sum_le (λp=>gap_nonneg ..) (λs=>S.tape.read_rebate s hf hx hy d)
 obtain ⟨p,hp⟩:=(k.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)).exists
 exact (hd p).not_ge hp.le
lemma pic_image (s) (hx:S.tape.Small X) (hy:S.tape.Small Y) (hf:f.Good D.n) :
  S.pic s ((S.tape.act f).map X⊔Y) =
   ((S.slot s).vert f).map (S.pic s X)⊔S.pic s Y:=by
 refine le_antisymm ?_ (sup_le (S.vert_pic s hf le_sup_left) (S.pic_mono s le_sup_right))
 have sub:(S.still s).Substantial
   (((S.slot s).vert f).map (S.pic s X)⊔S.pic s Y) :=
  (((S.full s).fee_vert hf 0 0).rational.map_substantial
   (S.substantial_pic s 0 X)).sup (S.substantial_pic s 0 Y)
 refine iSup_le λw =>
  gap_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add λε hε => ?_) (gap_nonneg ..))
 obtain ⟨p,hp⟩:=S.exists_gap_small hx hy hf hε
 let u:FinPlace D.K:=⟨p,Classical.ofNonempty⟩
 rw [zero_add]
 refine detect (S.still_rational s w) (S.still_spec s w u)
  (S.tape.neutral_sat _ w).good.substantial sub ?_
 intro r hr
 obtain ⟨d,hd,hlo⟩:=((eventually_ge_atTop 0).and (S.eventually_lo s p r)).exists
 exact (S.gap_shoot_image (u:=u) hd hr.le hlo hx hy hf w).trans
  (mul_le_mul_of_nonneg_right (hp d) hr.le)
end Square
namespace Tape
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D}
variable (t:Tape S) [t.Register] (q:Nat.Primes) (p:ℝ) {d d':ℝ}
def band (a d:ℝ):t.Cut :=
 (t.act (D.pow q a)).map (t.train q p (d:=d) ⊤)
lemma band_period (a d):t.band q p (a+p) d=t.band q p a d:=by
 rw [band,D.pow_add,t.act_mul (D.rat_pow ..) (D.rat_pow ..),Hom.mul_map,t.train_shift]
 rfl
lemma band_shift (a b d) :
  (t.act (D.pow q b)).map (t.band q p a d)=t.band q p (a+b) d:=by
 rw [band, <- Hom.mul_map, <- t.act_mul (D.rat_pow ..) (D.rat_pow ..), <- D.pow_add,add_comm b]
 rfl
lemma band_spread (a) {f:D.R} (hf:f.Good D.n) (hw:d+f.cost D.n<=d') :
  (t.act f).map (t.band q p a d)<=t.band q p a d':=by
 rw [band, <- Hom.mul_map,(t.act_commute hf.rat (D.rat_pow ..)
  ((D.scalar_pow ..).commute _).symm).eq,Hom.mul_map, <- t.train_send _ _ _ hf hw]
 exact Hom.map_mono _ (t.train_mono q p le_top)
lemma band_zero (a):t.band q p a 0 = ⊥ := by
 rw [band,S.bot_V le_rfl ⊤, train_bot,Hom.map_bot]
lemma band_split (a) (hd:0<=d) (hd':0<=d') :
  t.band q p a (d+d')=t.band q p a d⊔t.band q p (a+d) d':=by
 rw [band, <- S.radix_sup q hd hd' rfl,train_sup,Hom.map_sup, <- Hom.map_top, <- Hom.map_top,
  t.train_send _ _ _ Op.good_one (D.wc_one (by simpa)),t.act_one,Hom.one_map,
  t.train_send _ _ _ (D.good_pow q hd) (D.wc_pow q hd (add_comm ..).le), <- Hom.mul_map,
  <- t.act_mul (D.rat_pow ..) (D.rat_pow ..), <- D.pow_add]
 rfl
lemma band_bound {a} (hd:0<=d) {k:ℕ} {X}
    (h:∀ i:ℕ,i<k->t.band q p (a+i*d) d<=X) :
    t.band q p a (k*d)<=X:=by
  induction k with
  | zero=>simp [band_zero]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,t.band_split q p _ (by positivity) hd]
    exact sup_le (ih (λi hi=>h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))
variable {p}
lemma len_band (a) (hp:0<p) (h:d<=p) (hd:0<=d) :
  len (t.band q p a d)=d/p:=by
 rw [band,t.len_act_pow,t.len_train q hp h]
 exact congrArg (· / p) (S.V_vol_eq hd)
lemma band_full (a) (hp:0<p):t.band q p a p = ⊤ :=
 eq_of_len_eq le_top (((t.len_band q a hp le_rfl hp.le).trans
  (div_self hp.ne')).trans t.total_cut.symm)
lemma band_inf_cheap [t.Saturation] (a) (hp:0<p) (h:d<=p) (hd:0<=d)
  {X} (hX:t.Cheap X) :
  len (t.band q p a d)*len X<=len (t.band q p a d⊓X):=by
 have sub:=(t.train_le_generic q hp h (t.module_sat X) le_rfl).trans (t.generic_sat_le X)
 have e:(t.act (D.pow q a)).map (t.train q p (t.sat X d))<=t.band q p a d⊓X :=
  le_inf (Hom.map_mono _ (t.train_mono q p le_top)) ((Hom.map_mono _ sub).trans
   (t.stable_scalar (D.rat_pow ..) (D.scalar_pow ..) hX.adm))
 simpa only [t.len_act_pow,t.len_train q hp h,t.len_sat_cheap hX hd,
  t.len_band q a hp h hd,div_mul_eq_mul_div] using len_mono e
end Tape
open Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} {S:Square D}
namespace Square
variable (S) (q:Nat.Primes)
def testLow (U:S.Sections):S.Sections :=
 λw => ⨅ d,(S.low q d w).comap (S.sample q d U)
lemma le_testLow_iff (T U:S.Sections) :
  T<=S.testLow q U ↔ ∀ d,S.sample q d T<=S.sample q d U:=by
 change (∀ w,T w<=_)↔_
 simp only [testLow,le_iInf_iff,sample,iSup_le_iff]
 rw [forall_comm]
 exact forall_congr' λ _=>forall_congr' λ _=>(Hom.gc ..).symm
lemma le_testLow (U):U<=S.testLow q U:=(S.le_testLow_iff ..).mpr λ _=>le_rfl
lemma testLow_le (U w):S.testLow q U w<=S.sample q w U:=by
 refine (iInf_le (λd=>(S.low q d w).comap (S.sample q d U)) w).trans ?_
 rw [S.low_self]
 exact le_rfl
variable {S} {U:S.Sections}
lemma Neutral.testLow (h:S.Neutral U):S.Neutral (S.testLow q U) :=
 λw=>(S.neutral w).iInf λd =>
  (S.neutral w).comap (S.neutral d) (S.low_integral q d w) (h.sample q d)
lemma Module.testLow (h:S.Module U):S.Module (S.testLow q U):=by
 intro f hf hsc v w hw
 refine le_iInf λd => ?_
 rw [Hom.gc, <- Hom.comp_comap,S.low_send q d hf hw,Hom.comp_comap]
 refine (iInf_le _ d).trans ?_
 exact Hom.comap_mono _ ((Hom.gc ..).mp (h.stable_sample q d hf hsc))
end Square
namespace Tape
variable (t:Tape S) [t.Register] (q:Nat.Primes)
variable {T:S.Sections}
lemma generic_testLow (h:S.Module T):t.generic (S.testLow q T)=t.generic T :=
 (rank_eq (t.generic_mono (S.le_testLow q T)) (t.len_generic_le (h.testLow q) λ _ hw =>
  (len_mono (S.testLow_le ..)).trans (t.len_sample_le q hw h))).symm
lemma testLow_sat (X):S.testLow q (t.sat X)=t.sat X:=by
 refine le_antisymm (t.le_sat_of_neutral ((t.sat_module X).testLow q)
  ((t.neutral_sat X).testLow q) ?_) (S.le_testLow q _)
 rw [t.generic_testLow q (t.sat_module X)]
 exact t.generic_sat_le' _
lemma le_sat_iff_generic (h:S.Module T) (X) :
   T<=t.sat X↔t.generic T<=t.generic (t.sat X):=by
 refine ⟨λH=>t.generic_mono H,λH => ?_⟩
 let q:Nat.Primes:=⟨2,Nat.prime_two⟩
 rw [← t.testLow_sat q X,S.le_testLow_iff]
 intro d
 rcases le_total d 0 with hd|hd
 · rw [S.bot_V hd (S.sample q d T)]
   exact bot_le
 refine (S.sample_mono q d (show T<=T⊔t.sat X from le_sup_left)).trans
   (rank_eq (S.sample_mono q d le_sup_right)
    ((t.len_sample_le q hd (h.sup (t.sat_module X))).trans ?_)).ge
 rw [t.generic_sup',sup_eq_right.mpr H,t.len_sample_sat q hd]
namespace Proof
scoped instance saturation:t.Saturation where
 generic_inf:=t.generic_inf'
 generic_sup:=t.generic_sup'
 len_le_generic:=t.len_le_generic'
 tendsto_generic h:=(t.slope_generic h).tendsto
 module_sat:=t.sat_module
 deg_sat:=t.neutral_sat
 sat_inf:=t.sat_inf'
 generic_sat_le:=t.generic_sat_le'
 generic_sat:=t.generic_sat'
 le_sat:=t.le_sat_of_neutral
 le_sat_of_small h hX k:=(t.le_sat_iff_generic h _).mpr (k.trans_eq (t.generic_sat' hX).symm)
 sat_act:=t.sat_act'
 comap_sat_scalar:=t.comap_sat_scalar'
 stable_scalar:=t.stable_scalar'
 generic_map_le hf _ _ h _ hc:=t.generic_map_le' hf h hc
end Proof
end Tape
end RFS
namespace RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum
variable {S:FinSum D} {s t:S.menu}
namespace Mask
structure Tissue (S:FinSum D) where
 cut:D.Br->S.tape.Cut
 fine (σ):S.Fine (cut σ)
namespace Tissue
variable (X Y:Tissue S) {T:D.Bop}
def realize (s):=(S.slot s).patch λσ=>S.view s (X.cut σ)
lemma branch (s σ):(S.slot s).branch σ (X.realize s) =
  (S.slot s).branch σ (S.view s (X.cut σ)) :=
 (S.slot s).branch_patch ..
lemma split (s):(S.slot s).Split (X.realize s):=(S.slot s).split_patch _
def diag {A} (h:S.Fine A):Tissue S:=⟨λ _=>A,λ _=>h⟩
@[simp] theorem realize_diag {A} (h:S.Fine A) (s) :
  (diag h).realize s=S.view s A :=
 (S.tie.split s h.good).iSup_branch
lemma res (h:t.val.Thin s.val):(S.res s t).map (X.realize s)=X.realize t:=by
 unfold realize BAction.patch
 rw [Stage.Obj.Hom.map_iSup]
 simp_rw [S.res_branch h,(X.fine _).res_view h]
def ker (h:T.Rat):Tissue S where
 cut σ:=X.cut σ⊓(S.tape.act (T σ)).comap (Y.cut σ)
 fine σ:=(X.fine σ).inf ((Y.fine σ).comap (h σ))
def img (h:T.Rat):Tissue S where
 cut σ:=(S.tape.act (T σ)).map (X.cut σ)⊔Y.cut σ
 fine σ:=((X.fine σ).map (h σ)).sup (Y.fine σ)
lemma realize_ker (s) (h:T.Rat):(X.ker Y h).realize s =
  X.realize s⊓((S.slot s).act T).comap (Y.realize s):=by
 apply ((X.ker Y h).split s).eq_of_branch_eq ((X.split s).inf ((Y.split s).comap h))
 intro σ
 rw [branch,(S.slot s).branch_K σ (X.split s) (Y.split s) h,X.branch,Y.branch]
 have hx:=(X.fine σ).good
 have hy:=(Y.fine σ).good
 dsimp only [ker]
 rw [S.tie.view_inf s hx (hy.comap (h σ)),S.tie.view_comap s hy (h σ)]
 exact (S.slot s).branch_K σ (S.tie.split s hx) (S.tie.split s hy)
  (D.rat_lift (h σ))
lemma realize_img (s) (h:T.Rat):(X.img Y h).realize s =
  ((S.slot s).act T).map (X.realize s)⊔Y.realize s:=by
 apply ((X.img Y h).split s).eq_of_branch_eq (((X.split s).map h).sup (Y.split s))
 intro σ
 rw [branch,(S.slot s).branch_I σ h,X.branch,Y.branch]
 have hx:=(X.fine σ).good
 have hy:=(Y.fine σ).good
 dsimp only [img]
 rw [S.tie.view_sup s (hx.map (h σ)) hy,S.tie.view_map s hx (h σ)]
 exact (S.slot s).branch_I σ (D.rat_lift (h σ)) _ _
end Tissue
def Sheet (s:S.menu) (ts:List S.menu):Prop :=
 (s :: ts).Pairwise λa b=>b.val.Thin a.val
lemma Sheet.tail {l} (h:Sheet s (t :: l)):Sheet t l:=(List.pairwise_cons.mp h).2
lemma Sheet.thin {l} (h:Sheet s (t :: l)):t.val.Thin s.val :=
 (List.pairwise_cons.mp h).1 _ (List.mem_cons_self ..)
def Layers (s:S.menu):List S.menu->(S.slot s).obj.Cut->Prop
  | [],A=>∃ X:Tissue S,X.realize s=A
  | t :: ts,A=>∃ (X:Tissue S) (B:_),Layers t ts B/\B<=X.realize t ∧
      X.realize s⊓(S.res s t).comap B=A
namespace Layers
open Stage.Obj
section
variable {C:Stage} {X Y:C.Obj} {r:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Y)}
omit [TapeTheory] in
private lemma img_lift (h:r.comp f=g.comp r) {A B:X.Cut}
   (k:r.map (A⊓f.comap B)=r.map A⊓g.comap (r.map B))
   {U V:Y.Cut} (hu:U<=r.map A) (hv:V<=r.map B) :
   (f.map A⊔B)⊓r.comap (g.map U⊔V) =
     f.map (A⊓r.comap U)⊔(B⊓r.comap V):=by
 refine le_antisymm ?_ (le_inf (sup_le_sup (f.map_mono inf_le_left) inf_le_left) ?_)
 · have comm x:r (f x)=g (r x):=DFunLike.congr_fun h x
   intro x hx
   obtain ⟨p,q⟩:=Cut.mem_inf.mp hx
   obtain ⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩:=Cut.mem_sup.mp p
   obtain ⟨_,⟨u,hu',rfl⟩,v,hv',e⟩:=Cut.mem_sup.mp (Hom.mem_comap.mp q)
   change g u+v=r (f a+b) at e
   rw [map_add,comm] at e
   have e':g (u - r a)=r b - v:=by rw [map_sub];linear_combination (norm:=abel) e
   obtain ⟨c,⟨hc,hc'⟩,rc⟩:u - r a∈r.map (A⊓f.comap B):=by
     rw [k]
     refine ⟨(r.map A).sub_mem (hu hu') (r.map_mem ha), ?_⟩
     change g _∈r.map B
     rw [e']
     exact (r.map B).sub_mem (r.map_mem hb) (hv hv')
   change r c=_ at rc
   refine Cut.mem_sup.mpr ⟨_,⟨a+c,⟨A.add_mem ha hc,?_⟩,rfl⟩,b - f c,
     ⟨B.sub_mem hb hc',?_⟩,?_⟩
   · change r (a+c)∈U
     rwa [map_add,rc,add_sub_cancel]
   · change r (b-f c)∈V
     rwa [map_sub,comm,rc,e',sub_sub_cancel]
   · change f (a+c)+(b - f c)=f a+b
     rw [map_add]
     abel
 · rw [← r.gc,r.map_sup, <- Hom.comp_map,h,Hom.comp_map,
     r.map_inf_comap,r.map_inf_comap]
   exact sup_le_sup (g.map_mono inf_le_right) inf_le_right
end
variable {l:List S.menu}
lemma grade {X Y} (hx:Layers s l X) (hy:Layers s l Y) (h:Sheet s l)
    {T:D.Bop} (r:T.Rat) :
    Layers s l (X⊓((S.slot s).act T).comap Y) ∧
      Layers s l (((S.slot s).act T).map X⊔Y):=by
  induction l generalizing s with
  | nil =>
    rw [Layers] at hx hy
    rw [Layers,Layers]
    obtain ⟨A,rfl⟩:=hx
    obtain ⟨B,rfl⟩:=hy
    exact ⟨⟨_,A.realize_ker B _ r⟩,⟨_,A.realize_img B _ r⟩⟩
  | cons t l ih =>
    rw [Layers] at hx hy
    rw [Layers,Layers]
    obtain ⟨A,U,hU,hu,rfl⟩:=hx
    obtain ⟨B,V,hV,hv,rfl⟩:=hy
    obtain ⟨k,i⟩:=ih hU hV h.tail
    refine ⟨⟨A.ker B r,_,k,?_,?_⟩,⟨A.img B r,_,i,?_,?_⟩⟩
    · rw [A.realize_ker]
      exact inf_le_inf hu (Hom.comap_mono _ hv)
    · rw [A.realize_ker,Hom.comap_inf,Hom.comap_inf, <- Hom.comp_comap, <- S.res_act h.thin r,
        Hom.comp_comap]
      exact inf_inf_inf_comm ..
    · rw [A.realize_img]
      exact sup_le_sup (Hom.map_mono _ hu) hv
    · rw [A.realize_img]
      rw [← A.res h.thin] at hu
      rw [← B.res h.thin] at hv
      refine img_lift (S.res_act h.thin r) ?_ hu hv
      rw [← A.realize_ker B s r,Tissue.res _ h.thin,A.realize_ker,
        A.res h.thin,B.res h.thin]
lemma tissue (X:Tissue S) (h:Sheet s l):Layers s l (X.realize s):=by
  induction l generalizing s with
  | nil=>rw [Layers];exact ⟨_,rfl⟩
  | cons t l ih =>
    rw [Layers]
    refine ⟨X,_,ih h.tail,le_rfl,inf_eq_left.mpr ?_⟩
    rw [← (S.res s t).gc,X.res h.thin]
lemma view {X} (k:S.Fine X) (h:Sheet s l):Layers s l (S.view s X):=by
 simpa using tissue (.diag k) h
lemma bot (h:Sheet s l):Layers s l ⊥ := by simpa using view S.fine_bot h
lemma top (h:Sheet s l):Layers s l ⊤ := by simpa using view S.fine_top h
lemma suffix (ht:t∈l) (h:Sheet s l):Layers s l (S.res s t).ker:=by
  induction l generalizing s with
  | nil=>simp at ht
  | cons u l ih =>
    rw [Layers]
    use Tissue.diag S.fine_top
    simp only [Tissue.realize_diag,view_top,le_top,top_inf_eq,true_and]
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,bot h.tail,rfl⟩
    · refine ⟨_,ih ht h.tail,?_⟩
      rw [← S.res_comp ((List.pairwise_cons.mp h.tail).1 t ht) h.thin]
      rfl
end Layers
variable {X:(S.slot s).obj.Cut}
lemma eventually_layers (h:S.Mask s X) :
    ∀ᶠ ts:Finset S.menu in atTop,
      ∀ l:List S.menu,Sheet s l →
        (∀ t∈ts,t.val.Thin s.val->t∈l)->Layers s l X:=by
  classical
  induction h with
  | bot=>exact Eventually.of_forall λ _ _ k _ => .bot k
  | top=>exact Eventually.of_forall λ _ _ k _ => .top k
  | view h=>exact Eventually.of_forall λ _ _ k _ => .view h k
  | ker t h =>
    filter_upwards [eventually_finset_mem_atTop t] with ts ht l k sub
    exact .suffix (sub t ht h) k
  | inf _ _ hx hy =>
    filter_upwards [hx,hy] with ts hx hy l k sub
    simpa [(S.slot s).act_one] using ((hx l k sub).grade (hy l k sub) k D.rat_one).1
  | sup _ _ hx hy =>
    filter_upwards [hx,hy] with ts hx hy l k sub
    simpa [(S.slot s).act_one] using ((hx l k sub).grade (hy l k sub) k D.rat_one).2
  | map _ r ih =>
    filter_upwards [ih] with ts ih l k sub
    simpa using ((ih l k sub).grade (.bot k) k r).2
  | comap _ r ih =>
    filter_upwards [ih] with ts ih l k sub
    simpa using ((Layers.top k).grade (ih l k sub) k r).1
lemma layers (h:S.Mask s X):∃ l,Sheet s l/\Layers s l X:=by
 classical
 obtain ⟨ts,hts⟩:=h.eventually_layers.exists
 let r (a b:S.menu):=b.val.t<=a.val.t
 have:Std.Total r:=⟨λ _ _=>le_total ..⟩
 have:IsTrans _ r:=⟨λ _ _ _ h k=>le_trans k h⟩
 let l:=(ts.filter λt=>t.val.Thin s.val).toList.insertionSort r
 have mem t:t∈l↔t∈ts/\t.val.Thin s.val:=by simp [l]
 have thin t (ht:t∈l):=((mem t).mp ht).2
 have sheet:Sheet s l:=by
  refine List.pairwise_cons.mpr ⟨thin,?_⟩
  refine (List.pairwise_insertionSort r _).imp_of_mem ?_
  intro a b ha hb hab
  exact ⟨(thin b hb).1.trans (thin a ha).1.symm,hab⟩
 exact ⟨l,sheet,hts l sheet λt i j=>(mem t).mpr ⟨i,j⟩⟩
end Mask
end FinSum
namespace FinSum
variable {S:FinSum D} {B:S.tape.Hist} {X:S.tape.Cut} {a w:ℝ}
variable {s t:S.menu}
lemma res_guard (h:t.val.Thin s.val) {m:Move D.K S.tape.Cut} (hm:S.Good m.X) (u) :
  (S.res s t).map (S.guard S.view s m u)=S.guard S.view t m u:=by
 unfold Square.guard BAction.pr Stage.Obj.Hom.range
 rw [Stage.Obj.Hom.map_sup,hm.res_view h, <- Stage.Obj.Hom.comp_map,
  S.res_act h (D.rat_proj _),Stage.Obj.Hom.comp_map,Stage.Obj.Hom.map_top,
  Stage.Obj.Hom.range_eq_top.mpr (S.res_surjective h)]
namespace Valid
variable (H:S.Valid B) (h:t.val.Thin s.val)
include H h
lemma rhot_bases (u):(S.rhot s t u).Sends (S.bases B s u) (S.bases B t u) :=
 S.sends_adjust S.view (S.inter_res h) (S.rsync h 0 0 u)
  (λm hm=>(S.res_guard h (H.good m hm) u).le) (S.rhot_base h u)
lemma rhot_enfs (u):(S.rhot s t u).Sends (S.enfs B s u) (S.enfs B t u) :=
 S.sends_adjust S.view (S.inter_res h) (S.rsync h 0 0 u)
  (λm hm=>(S.res_guard h (H.good m hm) u).le) (S.rhot_enf h u)
lemma spec_res_charged (w w' u) :
  (S.charged B s w).Spec (S.charged B t w') (S.res s t) u (S.rhot s t u) :=
 ⟨S.rsync h w w' u,H.rhot_bases h u⟩
end Valid
end FinSum
end RFS
namespace RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Stage.Obj WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
abbrev denom (w:ℝ):=S.tape.sec b.H b.lo (b.a+w)
abbrev numer (w:ℝ):=S.tape.sec b.H b.hi (b.a+w)
lemma denom_le (w):b.denom w<=b.numer w :=
 S.tape.sec_mono _ b.le _
lemma neutral_denom (w):(S.V (b.a+w)).Neutral (b.denom w) :=
 S.tape.neutral_sec _ _ _
lemma neutral_numer (w):(S.V (b.a+w)).Neutral (b.numer w) :=
 S.tape.neutral_sec _ _ _
abbrev stockObj (w:ℝ):=(b.denom w).interval (b.numer w)
abbrev stock (w:ℝ) :=
 (S.V (b.a+w)).interval (b.denom w) (b.numer w) (b.denom_le w)
  (b.neutral_denom w).good (b.neutral_numer w).good
lemma semistable_stock (w):(b.stock w).Semistable :=
 (S.neutral (b.a+w)).interval (b.denom_le w) (b.neutral_denom w) (b.neutral_numer w)
lemma vol_stock (w):(b.stockObj w).vol=b.value [] w:=by
 rw [stockObj,Cut.vol_interval,gap,inf_eq_right.mpr (b.denom_le w)]
 rfl
def sect (B:S.tape.Hist) (X:S.tape.Cut) (w:ℝ):(b.stockObj w).Cut :=
 (b.denom w).part (b.numer w) (S.tape.sec (B ++ b.H) X (b.a+w))
lemma sect_mono (B) {X Y} (h:X<=Y) (w):b.sect B X w<=b.sect B Y w :=
 Cut.part_mono _ _ (S.tape.sec_mono _ h _)
variable {b} {X Y:S.tape.Cut} {B:S.tape.Hist} {m:Move D.K S.tape.Cut}
lemma sec_le_numer (h:X<=b.hi) (B:S.tape.Hist) (w) :
    S.tape.sec (B ++ b.H) X (b.a+w)<=b.numer w:=by
  induction B with
  | nil=>exact S.tape.sec_mono _ h _
  | cons m B ih =>
    rw [List.cons_append]
    exact le_trans (inf_le_inf (S.tape.sol_anti m _ _) le_rfl) ih
namespace Valid
variable (k:b.Valid B)
include k
lemma denom_le_sec (hx:b.lo<=X) (w) :
  b.denom w<=S.tape.sec (B ++ b.H) X (b.a+w):=by
 rw [denom,← k.sec_lo]
 exact S.tape.sec_mono _ hx _
lemma pre_sect (hx:b.Fine X) (w) :
  (b.denom w).pre (b.numer w) (b.sect B X w)=S.tape.sec (B ++ b.H) X (b.a+w) :=
 Cut.pre_part_of_le _ _ (k.denom_le_sec hx.lo _) (sec_le_numer hx.hi _ _)
lemma len_sect (hx:b.Fine X) (w):len (b.sect B X w)=b.count B X w:=by
 rw [count,k.sec_lo,← k.pre_sect hx,Cut.len_pre,inf_eq_right.mpr (b.denom_le w),add_sub_cancel_right]
lemma neutral_sect (hx:b.Fine X) (w):(b.stock w).Neutral (b.sect B X w):=by
 rw [Bundle.Neutral,Bundle.deg_interval,k.pre_sect hx,(b.neutral_denom w).price,
  neg_zero,WithBot.coe_zero,add_zero]
 exact S.tape.neutral_sec _ _ _
lemma sect_le (hx:b.Fine X) {C} (k':b.Valid C) (hy:b.Fine Y) (w) :
  b.sect B X w<=b.sect C Y w ↔
   S.tape.sec (B ++ b.H) X (b.a+w)<=S.tape.sec (C ++ b.H) Y (b.a+w):=by
 rw [← Cut.pre_le_pre,k.pre_sect hx,k'.pre_sect hy]
end Valid
lemma Valid.anchor (k:b.Valid (m :: B)) (w) :
  b.sect B m.X w<=b.sect (m :: B) b.hi w:=by
 rw [k.tail.sect_le k.head k b.fine_high,List.cons_append]
 exact le_inf (S.tape.sol_cons k.head.cut.small _ _)
  ((S.tape.sec_le_sat ..).trans (S.tape.sat_mono k.head.hi _))
variable (b) in
lemma sect_top (w):b.sect [] b.hi w = ⊤ := by
 apply Cut.pre_injective
 rw [Cut.pre_top,b.valid_nil.pre_sect b.fine_high]
 rfl
end FinSum.Bin
end OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.EllipticRank.Low
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
lemma topSmall {G:Scale} {I:NSA.Obj} [h:G.Small I]:(⊤ : Obs G).q.Small I:=h
local instance rinst57079495:rankInstanceType (@topSmall) := @topSmall
namespace Cable
variable {r:Reel}
def force (a:Cable r) (w:r.K.Wire) (e:a.w=w):Cable r :=
 ⟨w,a.J,e ▸ a.plug⟩
lemma force_eq (a:Cable r) (w) (e:a.w=w):a.force w e=a:=by
 subst w;rfl
lemma legal_force:Legal (@force r):=by
 refine legal_fun λ _ bX0 bH0=>plot_fun λ _ bR1 bX1 bH1=>plot_fun λP bR2 e he => ?_;let a:=λj=>bX0 (bR1 (bR2 j));have ha:Plot a:=((bH0.reindex bR1).reindex bR2);let w:=λj=>bX1 (bR2 j);have hw:Plot w:=(bH1.reindex bR2)
 simpa only [force_eq] using ha
def icast (A B:NSA.Obj.{0}) (e:A=B) (x:A):B :=
 cast (congrArg (λJ:NSA.Obj.{0} => ↥J) e) x
lemma icast_back {A B:NSA.Obj.{0}} (e:A=B) (x:A) :
  icast B A e.symm (icast A B e x)=x:=by
 subst B;rfl
private lemma transferCastPlotR {P:Probe} {A B:P->NSA.Obj.{0}} (e:∀ i,A i=B i)
  {v:∀ i,A i} (hv:Plot v):Plot (λi=>icast (A i) (B i) (e i) (v i)):=by
 have E:A=B:=funext e
 subst B
 exact hv
variable {I:NSA.Obj.{0}} (a:I->Cable r)
section Valid
variable [r.L.Small I]
abbrev strips:(Arr I (fixed (Type))) :=
 opack (λi=>(a i).J)
lemma strips_eq (ha:Legal a) (i:I):strips a i=(a i).J :=
 letI:Testable I:=Scale.Small.testable r.L I
 opack_apply (by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›)) i
def fabric (_ha:Legal a):NSA.Obj.{0}:=ISigma (strips a)
instance fabric_small (ha:Legal a):r.L.Small (fabric a ha):=by
 have (i:I):r.L.Small (strips a i):=strips_eq a ha i ▸ (a i).small
 unfold fabric
 infer_instance
lemma legal_fabric :
 Legal (λI [r.L.Small I] => @fabric r I):=by unfold fabric strips;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>plot_fun λJ_2 r_3 x_2 a=>plot_fun λJ_3 r_4 x_3 a=>have:∀ j,Testable (x (ieval r_2 (ieval r_3 (ieval r_4 j)))):=λj => @Scale.Small.testable r.L _ (x_1 (ieval r_3 (ieval r_4 j)));Transfer.Prog.plot_readType _ _ (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _ (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (plot_opack (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (legal_auto (fixed Type) J_3) (plot_fun λJ_4 r_5 x_4 a=>Plot.app (legal_J J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))) ‹Plot x_4›))))
def locate (ha:Legal a) (i:I) (j:(a i).J):fabric a ha :=
 ISigma.mk i (icast _ _ (strips_eq a ha i).symm j)
set_option synthInstance.maxSize 2048 in
lemma legal_locate:Legal (@locate r):=by unfold locate strips;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>plot_fun λJ_2 r_3 x_2 a=>plot_fun λJ_3 r_4 x_3 a=>plot_fun λJ_4 r_5 x_4 a=>plot_fun λJ_5 r_6 x_5 a=>have:∀ j,Testable (x (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j)))))):=λj => @Scale.Small.testable r.L _ (x_2 (ieval r_4 (ieval r_5 (ieval r_6 j))));Transfer.Prog.plot_read ((ρ:(ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2->Type))×ρ.1.2)×ρ.1.2 ρ.2) (λρ=>Sigma ρ.1.1.2) (λρ=>⟨ρ.1.2,ρ.2⟩) (Transfer.Prog.plot_push ((ρ:(ρ:(_:PUnit.{1})×Type)×(ρ.2->Type))×ρ.1.2) (λρ=>ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ:(_:PUnit.{1})×Type)×(ρ.2->Type)) (λρ=>ρ.1.2) (Transfer.Prog.plot_push ((_:PUnit.{1})×Type) (λρ=>ρ.2->Type) (Transfer.Prog.plot_push PUnit.{1} (λρ=>Type) (legal_auto Transfer.Prog.empty J_5) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) r_5) r_6)) (plot_opack (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) r_4) r_5) r_6) (legal_auto (fixed Type) J_5) (plot_fun λJ_6 r_7 x_6 a=>Plot.app (legal_J J_6) (Plot.app (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_3) r_4) r_5) r_6) r_7) ‹Plot x_6›)))) (Plot.reindex ‹Plot x_4› r_6)) (transferCastPlotR _ ‹Plot x_5›))
def comb (ha:Legal a) (i:I) :
  r.K.Arr (Knobs.pi λ _:fabric a ha=>r.tape.wire)
   (Knobs.pi λ _:(a i).J=>r.tape.wire) :=
 Knobs.tuple λj=>Knobs.eval _ (locate a ha i j)
set_option synthInstance.maxSize 2048 in
lemma legal_comb:Legal (@comb r):=by unfold comb;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>plot_fun λJ_2 r_3 x_2 a=>plot_fun λJ_3 r_4 x_3 a=>plot_fun λJ_4 r_5 x_4 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_tuple J_4) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fabric J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (plot_proof λi=>x_2 (ieval r_4 (ieval r_5 i)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (plot_proof λi=>x_3 (ieval r_5 i)))) (plot_proof λi=>r.K.arity)) (plot_fun λJ_5 r_6 x_5 a=>legal_auto r.tape.wire J_5))) (Plot.app (legal_J J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›))) (plot_proof λi=>r.K.arity)) (plot_fun λJ r_6 x a=>legal_auto r.tape.wire J)) (plot_fun λJ_5 r_6 x_5 a=>Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J_5) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fabric J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5)))))))) (plot_proof λi=>x_2 (ieval r_4 (ieval r_5 (ieval r_6 i))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5))))))) (plot_proof λi=>x_3 (ieval r_5 (ieval r_6 i))))) (plot_proof λi=>r.K.arity)) (plot_fun λJ_6 r_7 x_6 a=>legal_auto r.tape.wire J_6)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_locate J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (Plot.app (legal_ieval_const r_5 J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5))))))) (plot_proof λi=>x_2 (ieval r_4 (ieval r_5 (ieval r_6 i))))) (plot_proof λi=>x_3 (ieval r_5 (ieval r_6 i)))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_6 J_5) (plot_id J_5)))) ‹Plot x_5›))
def stitched (ha:Legal a):Cable r :=
 ⟨Knobs.pi (λi=>(a i).w),fabric a ha,
  Knobs.tuple λi=>(a i).plug.comp (comb a ha i)⟩
set_option synthInstance.maxSize 2048 in
lemma legal_stitched:Legal (@stitched r):=by unfold stitched;exact λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>plot_fun λJ_2 r_3 x_2 a=>plot_fun λJ_3 r_4 x_3 a=>Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_3) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (plot_proof λi=>r.K.arity)) (plot_fun λJ_4 r_5 x_4 a=>Plot.app (legal_w J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fabric J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (plot_proof λi=>x_2 (ieval r_4 i))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (plot_proof λi=>x_3 i))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_tuple J_3) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_3) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fabric J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (plot_proof λi=>x_2 (ieval r_4 i))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) (plot_proof λi=>x_3 i))) (plot_proof λi=>r.K.arity)) (plot_fun λJ_4 r_5 x_4 a=>legal_auto r.tape.wire J_4))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (plot_proof λi=>r.K.arity)) (plot_fun λJ_4 r_5 x_4 a=>Plot.app (legal_w J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›))) (plot_fun λJ_4 r_5 x_4 a=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J_4) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_4) (Plot.app (Plot.app (Plot.app (Plot.app (legal_fabric J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (plot_proof λi=>x_2 (ieval r_4 (ieval r_5 i)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (plot_proof λi=>x_3 (ieval r_5 i)))) (plot_proof λi=>r.K.arity)) (plot_fun λJ_5 r_6 x_5 a=>legal_auto r.tape.wire J_5))) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_4) (Plot.app (legal_J J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›))) (plot_proof λi=>r.K.arity)) (plot_fun λJ r_6 x a=>legal_auto r.tape.wire J))) (Plot.app (legal_w J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›))) (Plot.app (legal_plug J_4) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))) ‹Plot x_4›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comb J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_3 J_4) (Plot.app (legal_ieval_const r_4 J_4) (Plot.app (legal_ieval_const r_5 J_4) (plot_id J_4)))))) (plot_proof λi=>x_2 (ieval r_4 (ieval r_5 i)))) (plot_proof λi=>x_3 (ieval r_5 i))) ‹Plot x_4›)))) (plot_proof λi=>fabric_small (x_1 (ieval r_3 (ieval r_4 i))) (x_3 i))
set_option synthInstance.maxSize 2048 in
lemma stitched_edge (ha:Legal a) (Z) :
   (stitched a ha).edge Z=Zone.pi (λi=>(a i).edge Z):=by
 dsimp only [edge,stitched]
 apply Zone.ext;intro y
 rw [Zone.mem_image,Zone.mem_pi (hW:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))
   (hU:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof
               λi=>r.K.arity)) (plot_fun λJ_1 r_2 x_1 a=>legal_auto r.tape.wire J_1))) (Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (Plot.app (legal_J J) (Plot.app
               (ha J) ‹Plot x›))) (plot_proof λi=>edge._proof_1 (a (x i)))) (plot_fun λJ_1 r_2 x_1 a=>legal_auto r.tape.wire J_1)) (plot_fun λJ_1 r_2 x_1 a=>legal_auto Z J_1))) (Plot.app (legal_plug J) (Plot.app
   (ha J) ‹Plot x›)))]
 constructor
 · rintro ⟨x,hx,rfl⟩ i
   rw [Pin.eval_act_tuple (hW:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))
     (hf:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J) (legal_auto (Knobs.pi λx=>r.tape.wire) J)) (Plot.app (Plot.app (Plot.app
                 (Knobs.Coherent.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof λi=>r.K.arity)) (plot_fun λJ_1 r_2 x_1 a=>legal_auto r.tape.wire J_1))) (Plot.app (legal_w J) (Plot.app
                 (ha J) ‹Plot x›))) (Plot.app (legal_plug J) (Plot.app (ha J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comb J) (legal_auto I J)) (ha J)) (plot_proof λi => ‹Scale.Small r.L I›)) (plot_proof
     λi=>ha)) ‹Plot x›)),HX.act_comp,Zone.mem_image]
   refine ⟨_, ?_,rfl⟩
   rw [Zone.mem_pi (hW:=by exact λI=>plot_fun λJ r_1 x a=>legal_auto r.tape.wire J) (hU:=by exact λI=>plot_fun λJ r_1 x a=>legal_auto Z J)]
   intro j
   rw [comb,Pin.eval_act_tuple (hW:=by exact λI=>plot_fun λJ r_1 x a=>legal_auto r.tape.wire J)
     (hf:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J) (legal_auto (fabric a ha) J)) (plot_proof λi=>r.K.arity)) (plot_fun λJ_1 r_2 x a =>
                 legal_auto r.tape.wire J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_locate J) (legal_auto I J)) (ha J)) (plot_proof λi => ‹Scale.Small r.L I›)) (plot_proof λi=>ha))
     (legal_auto i J)) ‹Plot x›)),Pin.act_eval]
   exact Zone.eval_mem hx _
 · intro h
   letI:Testable I:=Scale.Small.testable r.L I
   obtain ⟨x,hx,b⟩:=Zone.lift_image (hA:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof λi=>r.K.arity))
                                                  (plot_fun λJ_1 r_2 x_1 a=>legal_auto r.tape.wire J_1)) (hB:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))
     (hU:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof λi=>reelSmall)) (plot_fun λJ_1 r_2 x_1 a =>
                 legal_auto r.tape.wire J_1)) (plot_fun λJ_1 r_2 x_1 a=>legal_auto Z J_1)) (hf:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (legal_plug J) (Plot.app (ha J) ‹Plot x›))
     (hy:=by exact λI_1=>Plot.app (Plot.app (Plot.app (Plot.app (Pin.legal_eval I_1) (legal_auto I I_1)) (plot_proof λi=>r.K.arity)) (plot_fun λJ r_1 x a_1=>Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›)))
                 (legal_auto y I_1)) (λi=>Zone.pi (λ _=>Z))
     (λi=>(a i).plug) y.eval h
   let read i j:=(x i).eval (icast _ _ (strips_eq a ha i) j)
   let z (p:fabric a ha):=read (ISigma.fst p) (ISigma.snd p)
   have hz:Legal z:=by
     refine legal_fun λJ p hp => ?_
     have hq:Plot (λj=>ISigma.fst (p j)) :=
       Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
         (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
         (legal_auto Transfer.Prog.empty J) (legal_auto I J)) (legal_auto (strips a) J)) hp)
     have hr:Plot (λj=>ISigma.snd (p j)) :=
       Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
         (Transfer.Prog.plot_push _ _ (Transfer.Prog.plot_push _ _
         (legal_auto Transfer.Prog.empty J) (legal_auto I J)) (legal_auto (strips a) J)) hp)
     exact Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Pin.legal_eval J)
       (Plot.app (legal_J J) (Plot.app (ha J) hq))) (plot_proof λ _=>r.K.arity))
       (plot_fun λK _ _ _=>legal_auto r.tape.wire K))
       (Plot.app (hx J) hq)) (transferCastPlotR (λj=>strips_eq a ha _) hr)
   refine ⟨Pin.pi z,?_,?_⟩
   · rw [Zone.mem_pi (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>legal_auto r.tape.wire J) (hU:=by exact λI_1=>plot_fun λJ r_1 x a=>legal_auto Z J)]
     intro k
     rw [Pin.eval_pi (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>legal_auto r.tape.wire J) (hp:=by exact λI=>hz I)]
     exact Zone.eval_mem (b _).1 _
   · refine Pin.pi_ext (hW:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›)) ?_
     intro i
     rw [Pin.eval_act_tuple (hW:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (legal_w J) (Plot.app (ha J) ‹Plot x›))
       (hf:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_comp J) (legal_auto (Knobs.pi λx=>r.tape.wire) J)) (Plot.app (Plot.app (Plot.app
                   (Knobs.Coherent.legal_pi J) (Plot.app (legal_J J) (Plot.app (ha J) ‹Plot x›))) (plot_proof λi=>r.K.arity)) (plot_fun λJ_1 r_2 x_1 a=>legal_auto r.tape.wire J_1))) (Plot.app (legal_w J) (Plot.app
                   (ha J) ‹Plot x›))) (Plot.app (legal_plug J) (Plot.app (ha J) ‹Plot x›))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comb J) (legal_auto I J)) (ha J)) (plot_proof λi => ‹Scale.Small r.L I›)) (plot_proof
       λi=>ha)) ‹Plot x›)),HX.act_comp, <- (b i).2]
     congr 1
     refine Pin.pi_ext (hW:=by exact λI=>plot_fun λJ r_1 x a=>legal_auto r.tape.wire J) ?_
     intro j
     rw [comb,Pin.eval_act_tuple (hW:=by exact λI=>plot_fun λJ r_1 x a=>legal_auto r.tape.wire J)
       (hf:=by exact λI_1=>plot_fun λJ r_1 x a_1=>Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_eval J) (legal_auto (fabric a ha) J)) (plot_proof λi=>r.K.arity)) (plot_fun λJ_1 r_2 x a =>
                   legal_auto r.tape.wire J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_locate J) (legal_auto I J)) (ha J)) (plot_proof λi => ‹Scale.Small r.L I›)) (plot_proof λi=>ha))
       (legal_auto i J)) ‹Plot x›)),Pin.act_eval,Pin.eval_pi (hW:=by exact λI_1=>plot_fun λJ r_1 x a=>legal_auto r.tape.wire J) (hp:=by exact λI=>hz I)]
     unfold z locate
     rw [ISigma.apply_mk read]
     exact congrArg (x i).eval (icast_back (strips_eq a ha i).symm _)
end Valid
open Classical in
def draft:Cable r :=
 if h:r.L.Small I/\Legal a then
  letI:=h.1
  stitched a h.2
 else ⟨Knobs.pi (λi=>(a i).w),fixed Unit,0⟩
lemma draft_w:(draft a).w=Knobs.pi (λi=>(a i).w):=by
 unfold draft;split <;> rfl
def pi:Cable r :=
 (draft a).force _ (draft_w a)
lemma pi_eq [r.L.Small I] (ha:Legal a) :
  pi a=stitched a ha:=by
 rw [pi,force_eq,draft,dite_eq_left ⟨inferInstance,ha⟩]
lemma legal_pi:Legal (λI [r.L.Small I] => @pi r I):=by
 suffices h:∀ (I:Probe) (x:NSA.Obj.El ↑I->Obj),Plot x -> ∀ (x_1:∀ (i:NSA.Obj.El ↑I),Scale.Small r.L (x i)),Plot x_1 -> ∀ (x_2:(i:NSA.Obj.El ↑I)->NSA.Obj.El (x i)->Cable r),Plot x_2->Plot λi=>pi (x_2 i) from
  λI=>plot_fun λJ r_1 x a=>plot_fun λJ_1 r_2 x_1 a=>plot_fun λJ_2 r_3 x_2 a=>h J_2 (λj=>x (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex ‹Plot x› r_2) r_3) (λj=>x_1 (ieval r_3 j))
  (Plot.reindex ‹Plot x_1› r_3) x_2 ‹Plot x_2›
 refine λP I hI hsm _hsm a ha=>(?_:Plot λi=>pi (a i))
 simp only [pi_eq _ (ha.legal _)]
 exact Plot.app (Plot.app (Plot.app (Plot.app (legal_stitched P) hI) ha) (plot_proof λi=>hsm i))
   (plot_proof λi=>Plot.legal ha i)
lemma edge_congr (x y:Cable r) (e:x=y) (Z) :
 HEq (x.edge Z) (y.edge Z):=by cases e;rfl
lemma pi_edge [r.L.Small I] (ha:Legal a) (Z) :
  (pi a).edge Z=Zone.pi (λi=>(a i).edge Z) :=
 (eq_of_heq (edge_congr _ _ (pi_eq a ha) Z)).trans (stitched_edge a ha Z)
end Cable
end Low
end EllipticRank
end NumberTheory
end OAI
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA HX
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {s:Obs G}
variable {S A:Obj.{0}}
lemma hrotate_symm (σ:HPerm S) (f:(Arr S A)) :
 hrotate σ⁻¹ (hrotate σ f)=f:=by (refine (ask (ad (ad (ad (ad start S) A) f) σ) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,A⟩,f⟩,σ⟩);change (λi=>f (σ (σ.symm i)))=f;funext i;simp
lemma hsplice_twice (c:Swatch S) (f g:(Arr S A)) :
  hsplice c (hsplice c f g) (hsplice c g f)=f:=by
 apply arr_ext
 intro i
 simp only [hsplice_apply]
 split <;> rfl
variable [HIdx S]
lemma fits_hrotate (σ:HPerm S) (f:(Arr S A)) :
  Fits (zRot σ) f (hrotate σ f):=by
 intro i j h
 revert h
 refine (ask (ad (ad (ad (ad (ad (ad (ad start S) σ) (idxDec (I:=S))) A) f) i) j) _).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,σ⟩,dec⟩,A⟩,f⟩,i⟩,j⟩ h
 letI:=dec
 change (if σ i=j then (1:ℤ) else 0)≠0 at h
 change f j=f (σ i)
 split at h
 · subst j;rfl
 · contradiction
lemma fits_splice (c:Swatch S) (f g:(Arr S A)) :
  Fits (zMask c) g (hsplice c f g):=by
 apply fits_mask;intro i h;rw [hsplice_apply,ite_eq_left h]
lemma fits_toggle (c:Swatch S) (f g:(Arr S A)) :
  Fits (zMask (toggle c)) f (hsplice c f g):=by
 apply fits_mask;intro i h;rw [hsplice_apply,ite_eq_right]
 (revert h;refine (ask (ad (ad (ad start S) c) i) _).use ?_;rintro ⟨⟨⟨_,S⟩,c⟩,i⟩ h);change (!c i)=true at h;change ¬ c i=true;simpa using h
namespace Board
def switch (b:Board S X) (c:Swatch S):((HX.Obj.prod X X)).End :=
 ((b.mask (toggle c)).copair (b.mask c)).pair
  ((b.mask c).copair (b.mask (toggle c)))
lemma switch_apply (b:Board S X) (c:Swatch S) (v:((HX.Obj.prod X X)).El s) :
 b.switch c v =
  (b.mask (toggle c) v.fst+b.mask c v.snd).pair
   (b.mask c v.fst+b.mask (toggle c) v.snd):=by simp [switch]
namespace Covers
variable {b:Board S X} {ok} (h:b.Covers ok)
include h
lemma switch_comp (c:Swatch S) :
  (b.switch c).comp (b.switch c)=Hom.id _:=by
 have e (x:X.El ⊤):b.mask c x+b.mask (toggle c) x=x:=by
  rw [← Hom.add_apply,h.mask_add_toggle,Hom.one_apply]
 apply Hom.ext
 intro v
 rw [Hom.comp_apply,switch_apply,switch_apply,Hom.id_apply]
 simp only [Obj.El.fst_pair,Obj.El.snd_pair,Hom.apply_add, <- Hom.mul_apply,
  h.toggle_mask,h.mask_toggle,h.mask_idem,Hom.zero_apply,add_zero,zero_add]
 rw [add_comm _ (b.mask c v.fst),e,e,Obj.El.eta]
lemma switch_twice (c:Swatch S) (v:((HX.Obj.prod X X)).El s) :
  b.switch c (b.switch c v)=v:=by
 rw [← Hom.comp_apply,h.switch_comp,Hom.id_apply]
def switchIso (c:Swatch S):((HX.Obj.prod X X)).Aut :=
 ⟨b.switch c,Hom.bijective_of_inverse _ (h.switch_twice c) (h.switch_twice c)⟩
lemma pack_sub [Testable S] [Nonempty S] (hl:G.Mod (hlog (hcard S)))
   {U:((Arr S A))->X.Sub} (hu:Legal U)
   (hc:∀ ⦃P f g⦄, zHt P=0->Fits P f g->(b.seat P).image (U f)<=U g)
   (f:(Arr S A)) :
   (U f).dim=rexpect (HDist.unif S) (λs=>(U (iconst S (f s))).dim):=by
 refine pack_exact (F:=λg=>(U g).dim) hl (legal_fun λJ _ p=>Plot.app (Plot.app (Obj.Sub.legal_dim J) (legal_auto X J)) (hu.map p)) ?_ ?_ f
 · have hp (σ:HPerm S) (g:(Arr S A)) :
     (U g).dim<=(U (hrotate σ g)).dim:=by
    rw [← (b.rot σ).dim_image (U g),h.rot_hom]
    exact Obj.Sub.dim_mono (hc (zHt_rot _) (fits_hrotate σ g))
   intro σ g
   exact le_antisymm ((hp σ⁻¹ _).trans_eq (by rw [hrotate_symm])) (hp σ g)
 · intro c
   have hp (g k:(Arr S A)) :
     (U g).dim+(U k).dim ≤
      (U (hsplice c g k)).dim+(U (hsplice c k g)).dim:=by
    rw [← Obj.Sub.dim_prod, <- Obj.Sub.dim_prod,
     <- (h.switchIso c).dim_image ((U g).prod (U k))]
    apply Obj.Sub.dim_mono
    rw [Hom.image_le_iff]
    intro v hv
    change Obj.Sub.contains _ (b.switch c v)
    rw [switch_apply,Obj.Sub.mem_prod,Obj.El.fst_pair,Obj.El.snd_pair]
    rw [Obj.Sub.mem_prod] at hv
    exact ⟨Obj.Sub.add_mem _
     (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_toggle c g k)) hv.1)
     (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_splice c g k)) hv.2),
     Obj.Sub.add_mem _
     (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_splice c k g)) hv.1)
     (Hom.image_le_iff.mp (hc (zHt_mask _) (fits_toggle c k g)) hv.2)⟩
   intro g k
   exact le_antisymm ((hp _ _).trans_eq (by rw [hsplice_twice,hsplice_twice])) (hp g k)
end Covers
end Board
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA HX Growth
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {X:C.Obj} {S:Obj.{0}}
open scoped BigOperators
def lastRows (m k:(fixed ℕ)):Swatch (HFin m) :=
 (by refine (im (ad (ad start m) k) _).pick ?_;exact (λρ i=>decide (ρ.1.2 - ρ.2 <= i.val)))
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
end
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
open OAI.NumberTheory.RankCircuits.Growth
namespace OAI.NumberTheory.RankCircuits
namespace HX.Hom
open NSA Growth
variable {G:Scale} {κ:Sig G} {C:HX G κ} {X:C.Obj} {f g:(HX.Hom X X)}
lemma Bijective.of_comp_outer (h:(f.comp g).Bijective):f.Bijective:=by
 apply Surjective.bijective _ le_rfl
 rw [surjective_iff];intro y
 obtain ⟨x,hx⟩:=surjective_iff.mp h.2 y
 exact ⟨g x,by rwa [comp_apply] at hx⟩
lemma Bijective.of_comp_inner (h:(f.comp g).Bijective):g.Bijective:=by
 apply Injective.bijective _ le_rfl
 intro _ x y e
 apply h.1
 rw [comp_apply,comp_apply,e]
end HX.Hom
namespace Square.Plates
open NSA.Tiny NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
open NSA Growth HX Params
def hdigit (p:HPrime) (n:(fixed ℕ)):(fixed ℕ):=(by refine (im (ad (ad start p) n) _).pick ?_;exact (λρ=>padicValNat ρ.1.2.val ρ.2))
private lemma decPart (p:Nat.Primes) (n:ℕ) (hn:0<n) :
  p.val^padicValNat p.val n*(n/p.val^padicValNat p.val n)=n ∧
   ¬p.val ∣ n/p.val^padicValNat p.val n:=by
 rw [Nat.padicValNat_def]
 have e:=Nat.mul_div_cancel' (pow_multiplicity_dvd p.val n)
 refine ⟨e,λv=>pow_succ_multiplicity_not_dvd (p:=p.val) hn.ne' ?_⟩
 rw [pow_succ]
 exact dvd_trans (mul_dvd_mul_left _ v) (dvd_of_eq e)
lemma split_digit (p:HPrime) {n:(fixed ℕ)} (hn:0<n) :
   ∃ k:(fixed ℕ),p.nat^hdigit p n*k=n /\ ¬p.nat ∣ k:=by
 let k:fixed ℕ:=by
   refine (im (ad (ad start p) n) _).pick ?_
   exact λt=>t.2/t.1.2.val^padicValNat t.1.2.val t.2
 refine ⟨k, ?_, ?_⟩
 · unfold k;revert hn
   refine (ask (ad (ad start p) n) _).use ?_
   rintro ⟨⟨_,p⟩,n⟩ hn
   exact (decPart p n hn).1
 · rintro ⟨v,h⟩
   unfold k at h
   revert hn h
   refine (ask (ad (ad (ad start p) n) v) _).use ?_
   rintro ⟨⟨⟨_,p⟩,n⟩,v⟩ hn h
   exact (decPart p n hn).2 ⟨v,h⟩
variable {plain:Bool} (z:Plates plain)
lemma digit_inverse (p:HPrime) {n:(fixed ℕ)} (hn:0<n) :
   ∃ A:z.mat,z.k.IntegralAt p A ∧
    z.natMat n*A=z.powMat p (hdigit p n):=by
 obtain ⟨k,hk,hu⟩:=split_digit p hn
 refine ⟨z.scalar (z.k.nn k)⁻¹, ?_, ?_⟩
 · have u:k≠p.nat*(k/p.nat):=λh=>hu ⟨_,h⟩
   revert u
   refine zc λ _=>zx z.k (zs StationField) λa ha =>
    zx z.L (zs Type) λb hb=>zx p (zs Nat.Primes) λr hr=>zx k (zs ℕ) λt ht =>
    zb (zf (zh (zn (ze ht (pm (Lift.rep_map (λx:Nat.Primes=>x.val) hr)
     (pd ht (Lift.rep_map (λx:Nat.Primes=>x.val) hr)))))
     (zq (zm (zm (zm (zm (zm zk ha) hr) hb) hb)
      (NF.rep_matrixSMul ha hb hb (NF.rep_fieldInv ha (NF.rep_nn ha ht))
       (NF.rep_matrixOne ha hb))))) ?_)
   classical
   intro w u σ i j
   have h:¬ (r w).val ∣ t w:=λh=>u (Nat.mul_div_cancel' h).symm
   dsimp only
   rw [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
   split
   · rw [mul_one,map_inv₀,map_natCast,norm_inv,cp_norm_nat_unit.mpr h,inv_one]
   · simp
 · generalize hdigit p n=e at hk ⊢
   rw [powMat_ofNat, <- hk]
   unfold natMat
   rw [← z.toParams.scalar_mul]
   apply congrArg
   have u:k≠0:=λh=>hu ⟨0,by rw [h,mul_zero]⟩
   revert u
   refine (ask (ad (ad (ad (ad start z.k) p) k) e) _).use ?_
   rintro ⟨⟨⟨⟨_,K⟩,p⟩,k⟩,e⟩ k0
   change k≠0 at k0
   change (↑(p.val^e*k):K.K)*(k:K.K)⁻¹ = ↑(p.val^e)
   rw [Nat.cast_mul,mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k0),mul_one]
variable [FlightPage z] [HotPage z]
variable {s:Slot} {p:HPrime} {m:Mode}
variable (hs:z.Live s) (hp:z.Has p) (hm:z.Valid m)
include hs hp hm
lemma powY_bij {e:(fixed ℕ)} (he:(Much z.G.v (z.fare p e) 1)) :
  (z.powY s p m e).Bijective:=by
 have dg:z.d<=z.G:=by
  have e:z.d<z.r:=by
   by_contra! l
   exact z.gaps_d.2 (Scale.Mod.mono z.on_r.2 l)
  exact (e.trans (z.on_h.2.trans z.on_G.2.1)).le
 apply Hom.Surjective.bijective _ le_rfl
 rw [Hom.surjective_iff_dim_le_rank,Hom.rank,z.dim_powY hs hp hm (z.undo29 p (he.shrink dg).grow),
   (z.free_Y_mass hs hp hm).dim]
 have eq:z.G.res (z.fare p e*s.nu)=0:=by
  apply Scale.res_eq
  rw [Scale.R.val_zero]
  exact AlmostEq.ofTiny (he.mul_bounded ((z.nu29 hs).mono dg))
 rw [eq]
 exact le_of_eq (by ring)
lemma natY_bij_of_digit {n:(fixed ℕ)} (hn:0<n) (h:(Much z.G.v (z.fare p (hdigit p n)) 1)) :
  (z.verY s p m m (z.natMat n)).Bijective:=by
 obtain ⟨A,hA,eq⟩:=z.digit_inverse p hn
 apply Hom.Bijective.of_comp_outer (g:=z.verY s p m m A)
 rw [← z.verY_mul hs hp hm hm hm ((z.ok_natMat _).flies ..) (z.fliesV hA ..),eq]
 exact z.powY_bij hs hp hm h
end Square.Plates
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace Pack
variable (P:Pack D)
def scale:ScoreScale P.I where
 ultra:=hyperfilter ℕ
 round:=Sigma.fst
 row n:=Finset.univ.map ⟨Sigma.mk n,by intro x y;simp⟩
 mem_row:=by
  rintro ⟨n,x⟩ m
  simp only [Finset.mem_map,Finset.mem_univ,true_and,Function.Embedding.coeFn_mk]
  exact ⟨by rintro ⟨_,e⟩;exact congrArg Sigma.fst e.symm,
    by rintro rfl;exact ⟨_,rfl⟩⟩
 wt _:=P.m⁻¹
 pos _:=inv_pos.mpr P.pos
lemma free:P.scale.Free:=Nat.hyperfilter_le_atTop
lemma total (f n):P.scale.total f n=P.m⁻¹ * ∑ j,f ⟨n,j⟩:=by
 simp [ScoreScale.total,scale,Finset.mul_sum]
 rfl
lemma reads (f r):P.scale.Reads f r ↔
   Tendsto (λn => ∑ j,f ⟨n,j⟩) ultra (𝓝 (P.m*r)):=by
 constructor
 · intro h
   refine (h.tendsto.const_mul P.m).congr λn => ?_
   rw [P.total,mul_inv_cancel_left₀ P.pos.ne']
 · intro h
   have g:=h.const_mul P.m⁻¹
   rw [inv_mul_cancel_left₀ P.pos.ne'] at g
   exact g.congr λn=>(P.total f n).symm
lemma reads_mass:P.scale.Reads (λi=>(P.b i).mass) 1:=by
 rw [P.reads,mul_one];exact P.mass
lemma fine_mesh {ε:ℝ} (hε:0<ε):∀ᶠ i in P.scale.filter,(P.b i).δ<=ε :=
 (P.scale.tendsto_round.eventually (P.mesh ε hε)).mono λi hi=>hi i.2
lemma reads_mesh:P.scale.Reads (λi=>(P.b i).δ*(P.b i).mass) 0:=by
 have hm (i):=(P.b i).mass_nonneg
 have h0 i:=mul_nonneg (P.b i).δ_nonneg (hm i)
 have hub {ε} (he:0<ε) :=
  (P.fine_mesh he).mono (λi hi=>mul_le_mul_of_nonneg_right hi (hm i))
 have k:=(P.scale.bound_zero.between' (P.reads_mass.const_mul 1).bound
  (Eventually.of_forall h0) (hub one_pos)).reads
 refine (le_antisymm ?_ (k.nonneg h0)) ▸ k
 exact le_of_forall_gt_imp_ge_of_dense λε he =>
  (k.le' (P.reads_mass.const_mul ε) (hub he)).trans_eq (mul_one _)
lemma bound_of_upper {f g:P.I->ℝ} (hg:P.scale.Bound g) (hl:∀ i,g i<=f i)
  {C} (hu:∀ᶠ n in ultra, ∑ j,f ⟨n,j⟩<=C):P.scale.Bound f:=by
 obtain ⟨L,hL⟩:=hg
 refine ⟨max L (P.m⁻¹*C), ?_⟩
 filter_upwards [hu,hL] with n hn h
 refine abs_le.mpr ⟨(abs_le.mp (h.trans (le_max_left ..))).1.trans
  (P.scale.total_mono _ λi _=>hl i),le_max_of_le_right ?_⟩
 rw [P.total]
 exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr P.pos).le
lemma bound_iff_of_nonpos {f:P.I->ℝ} (hf:∀ i,f i<=0) :
   P.scale.Bound f ↔ ∃ C, ∀ᶠ n in ultra,C <= ∑ j,f ⟨n,j⟩:=by
 constructor
 · intro h
   exact ((P.reads ..).mp h.reads).isBoundedUnder_ge
 · rintro ⟨C,h⟩
   have h':=P.bound_of_upper (f:= λi => - f i) P.scale.bound_zero
    (λi=>neg_nonneg.mpr (hf i)) (C := -C)
    (h.mono λn hn=>by rw [Finset.sum_neg_distrib];exact neg_le_neg hn)
   exact h'.neg.congr λi=>neg_neg _
end Pack
end OAI.NumberTheory.RFS
end
namespace OAI.NumberTheory.RFS.Pack
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology
variable [TapeTheory] {D:Script} {P:Pack D}
lemma valid_rounds {p:Nat.Primes} (hp:Unram D.K p) (g:Levels)
  {a:VPlace D.K p->Fin g.n->P.Cuts} (h:∀ v i,P.Bounded (a v i)) :
  P.Valid (g.rounds a) where
 active:=(g.rounds_at a).imp λv e=>by rw [e];exact hp
 bounded:=(g.on_rounds ..).mpr h
namespace Transfer
variable {S:FinSum D} (r:P.Transfer S)
lemma lift_motion {X} (h:P.Good X) (g:Gate) :
  r.lift (λi=>(P.S i.1).tape.motion (P.e g) (X i)) =
   S.tape.motion g (r.lift X) :=
 r.lift_gate h g
lemma nice_lift {X} (h:P.Bounded X) (k:∀ i,(P.S i.1).tape.Sp (X i)) :
  S.Nice (r.lift X) :=
 ⟨r.fine h,r.sp h.good k⟩
lemma cheap_lift {X} (h:P.Bounded X) (k:Tendsto (P.score [] X) ultra (𝓝 0)) :
  S.tape.Cheap (r.lift X):=by
 have small:=(r.fine h).small
 obtain ⟨_,t,le⟩:=r.deg h P.valid_nil
 rw [tendsto_nhds_unique t k,History.instCut_nil,S.tape.deg_nil] at le
 exact ⟨small,le_antisymm (neg_nonneg.mp (nonneg_of_mul_nonneg_right le P.pos))
  small.ht_nonneg⟩
lemma opt_lift {B} (k:P.Valid B) {X} (h:P.Bounded X) (w:ℝ)
  (e:∀ n,P.score B X n+w*P.wt X n=P.value B w n) :
  S.tape.Opt (B.instCut r.lift) w (r.lift X):=by
 obtain ⟨c,t,le⟩:=r.deg h k
 have ev:=tendsto_nhds_unique (r.value k w)
  ((t.add ((r.len_lift h.good).const_mul w)).congr e)
 have small:=(r.fine h).small
 exact ⟨small,le_antisymm (S.tape.le_len_sol _ small _)
  ((mul_le_mul_iff_right₀ P.pos).mp (by rw [ev];linarith))⟩
lemma lift_rounds [FlagTheory.{1}] {p} (g:Levels) {a:VPlace D.K p->Fin g.n->P.Cuts}
  (Q:VPlace D.K p->S.State)
  (h:∀ v i,r.lift (a v i)=(cut (Q v) (g i.succ):S.states).val) :
  (g.rounds a).instCut r.lift=S.charges g Q:=by
 rw [g.instCut_rounds,S.charges_eq]
 simp_rw [h]
end Transfer
end OAI.NumberTheory.RFS.Pack
noncomputable section
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle
variable {D:Script} {S:Square D}
variable {s:S.menu} {f:D.R}
variable {d w w' r:ℝ} {u:FinPlace D.K}
variable (S)
lemma pr_spec (hu:D.Separates u) (s) (σ) :
  (S.still s).Spec (S.still s) ((S.slot s).pr {σ}) u ((S.slot s).hot u (D.proj {σ})) :=
 ⟨(S.slot s).sync (D.rat_proj _) 0 0 u,(S.full s).sends_proj _ hu.unram⟩
lemma lifted_spec (hu:D.Separates u) (s) (hf:f.Good D.n) :
  (S.still s).Spec (S.still s) ((S.slot s).vert f) u ((S.slot s).hot u (D.lift f)) :=
 ⟨(S.slot s).sync (D.rat_lift hf.rat) 0 0 u,
  (S.full s).sends_base_unram (D.rat_lift hf.rat) hu.unram
   ((D.good_lift hf).integralAt _)⟩
lemma imitate (hu:D.Separates u) (l:List S.menu) (σ) (r:ℝ) (hd:0<=d) :
  ∃ (f:D.R) (hf:f.Good D.n),f.Scalar ∧
    (1-f).DivAt D.n (D.emb u.2 σ) d ∧
    (∀ v:FinEmb D.K u.1,VPlace.mk v≠VPlace.mk (D.emb u.2 σ)->f.DivAt D.n v d) ∧
    ∀ s∈l,(S.pr_spec hu s σ).bar r=(S.lifted_spec hu s hf).bar r:=by
 classical
 have e:∀ᶠ t in atTop, ∀ s:l.toFinset,r <= s.val.val.lo u.1 t :=
  eventually_all.mpr (λs=>S.eventually_lo s.val u.1 r)
 obtain ⟨t,ht,hlo⟩:=((eventually_ge_atTop d).and e).exists
 obtain ⟨f,hs,hf, -, h1,h2⟩ :=
  Op.crt_one (S:=D.S) (G:=Gate) (D.emb u.2 σ) D.n (hd.trans ht)
 refine ⟨f,hf,hs,h1.mono ht,λv hv=>(h2 v hv).mono ht,λs h => ?_⟩
 have k:(D.proj {σ} - D.lift f).DivAt u.2 t:=by
  intro τ
  rw [Pi.sub_apply,D.proj_apply,D.lift_apply]
  by_cases h:τ=σ
  · subst τ;rwa [ite_eq_left (Set.mem_singleton σ)]
  · rw [ite_eq_right (show τ∉({σ}:Set D.Br) from h),zero_sub]
    exact (h2 _ (λhe=>h (hu.inj he))).neg
 apply Spec.bar_close
 rw [← (S.slot s).hot_sub (h:=D.rat_proj _) (k:=D.rat_lift hf.rat)]
 intro x hx
 exact Lat.down_anti _ (hlo ⟨s,List.mem_toFinset.mpr h⟩)
  ((S.full s).sends_lo_unram ((D.rat_proj _).sub (D.rat_lift hf.rat)) hu.unram k hx)
lemma split_pic [TapeTheory] (s) {X} (hx:S.tape.Adm X) :
  (S.slot s).Split (S.pic s X):=by
 obtain ⟨u,hu, -⟩:=D.exists_separates 0
 intro σ
 refine gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
 have q:(S.still s).Rational (S.still s) ((S.slot s).pr {σ}) :=
  (S.full s).rational_pr _ 0 0
 refine detect q (S.pr_spec hu s σ) (S.substantial_pic s 0 X) (S.substantial_pic s 0 X) ?_
 intro r _
 obtain ⟨f,hf,hs, -, -, e⟩:=S.imitate hu [s] σ r (le_refl 0)
 rw [e s (by simp),zero_mul]
 exact le_of_eq (gap_eq_zero.mpr ((S.lifted_spec hu s hf).bar_map_le _ (S.scalar_pic s hf hs hx)))
end Square
namespace Tape
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D}
variable (t:Tape S) [t.Register] (q:Nat.Primes) {w:ℝ}
private lemma cell_fits (hw:0<w) (m:ℕ) [NeZero m]:w <= m*w :=
 le_mul_of_one_le_left hw.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
lemma len_cell (hw:0<w) (m:ℕ) [NeZero m] (a) :
  len (t.band q (m*w) a w)=1/(m:ℝ):=by
 rw [t.len_band q a (hw.trans_le (cell_fits hw m)) (cell_fits hw m) hw.le]
 field_simp
def palette (hw:0<w) (m:ℕ) [NeZero m]:Blocks t.Cut (Fin m) where
 block i:=t.band q (m*w) (i.val*w) w
 cover:=by
  apply top_unique
  refine (t.band_full q 0 (p:=m*w) (hw.trans_le (cell_fits hw m))).ge.trans ?_
  apply t.band_bound _ _ hw.le
  intro i hi
  rw [zero_add]
  exact le_iSup (λi:Fin m=>t.band q (m*w) (i.val*w) w) ⟨i,hi⟩
 mass:=by
  simp [t.len_cell q hw m,t.total_cut,(show (m:ℝ)≠0 by exact_mod_cast NeZero.ne m)]
variable (hw:0<w) {m:ℕ} [NeZero m]
lemma palette_block (i:Fin m) :
 (t.palette q hw m).block i=t.band q (m*w) (i.val*w) w:=rfl
lemma palette_split [t.Saturation] {X} (hX:t.Cheap X):(t.palette q hw m).Split X:=by
 let b:=t.palette q hw m
 apply rank_eq (b.glue_le (λ _=>inf_le_right))
 rw [b.len_glue]
 have h:len X = ∑ i,len (b.block i)*len X:=by
  rw [← Finset.sum_mul,b.mass,t.total_cut,one_mul]
 exact h.le.trans (Finset.sum_le_sum λ _ _=>t.band_inf_cheap q _
  (hw.trans_le (cell_fits hw m)) (cell_fits hw m) hw.le hX)
lemma band_cell (n:ℕ) :
  t.band q (m*w) (n*w) w=(t.palette q hw m).block (Fin.ofNat m n):=by
 have e:Function.Periodic (λn:ℕ=>t.band q (m*w) (n*w) w) m:=λn=>by
  beta_reduce
  rw [Nat.cast_add,add_mul,band_period]
 exact (e.map_mod_nat n).symm
lemma palette_shift (i:Fin m) :
  (t.act (D.pow q w)).map ((t.palette q hw m).block i) =
   (t.palette q hw m).block (i+Fin.ofNat m 1):=by
 have h:i+Fin.ofNat m 1=Fin.ofNat m (i.val+1) :=
  Fin.ext (Nat.add_mod_mod ..)
 rw [h, <- band_cell,Nat.cast_add,Nat.cast_one,add_mul,one_mul,palette_block,band_shift]
lemma palette_speed {f:D.R} (hf:f.Good D.n) {k:ℕ} (hc:f.cost D.n<=k*w)
  (i:Fin m) {X}
  (h:∀ a:ℕ,a<=k->(t.palette q hw m).block (Fin.ofNat m (i.val+a))<=X) :
  (t.act f).map ((t.palette q hw m).block i)<=X:=by
 have h':w+f.cost D.n<=k.succ*w:=by rw [Nat.cast_succ];linarith
 refine (t.band_spread q _ _ hf h').trans (t.band_bound q _ hw.le ?_)
 intro a ha
 rw [← add_mul, <- Nat.cast_add,t.band_cell q hw]
 exact h a (Nat.le_of_lt_succ ha)
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Square
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle
variable {D:Script} {S:Square D} [TapeTheory]
variable {s:S.menu} {X Y:S.tape.Cut} {f:D.R}
variable {d w w' r:ℝ} {u:FinPlace D.K}
omit [TapeTheory] in
private lemma gap_list {C:Stage} [C.Full] {U:C.Obj} {ι:Type*}
    (X:U.Cut) (l:List ι) (K:ι->U.Cut) (c:ι->ℝ)
    (h:∀ i∈l,gap X (K i)<=c i) :
    gap X (⨅ i∈l,K i)<=(l.map c).sum:=by
  induction l with
  | nil=>simp [gap_of_le le_top]
  | cons i l ih =>
    rw [show (⨅ j∈i::l,K j)=K i⊓(⨅ j∈l,K j) by simp [iInf_or,iInf_inf_eq]]
    simp only [List.map_cons,List.sum_cons]
    exact (gap_add_target ..).trans (add_le_add (h i (by simp))
      (ih (λj hj=>h j (List.mem_cons_of_mem _ hj))))
open OAI.NumberTheory.RankCircuits.Square (Stamp)
private lemma shell_ker (h:S.Show) (u:FinPlace D.K)
  {l:List S.menu} {a t:ℝ} (ha:0<a)
  (hl:Stamp.Tiles t a (a*u.1.val) (l.map Subtype.val))
  (hd:0<d) (ht:d<t*Real.log u.1.val) :
  ∃ r>0, ∀ w≥d,
   (⨅ s∈l,(S.beam u s w r).ker)<=(S.tick u d w r).ker:=by
 obtain ⟨r,hr,k⟩:=h.shell S.tape u ha hl hd ht
 refine ⟨r,hr, ?_⟩
 intro w hw x hx
 obtain ⟨x,rfl⟩:=((S.V w).base u).cls_surj _ x
 refine Obj.Hom.mem_ker.mpr (((S.digit_spec ..).bar_cls_eq_zero ..).mpr
  (k w hw x x.2 (λs hs => ?_)))
 have le:(⨅ s∈l,(S.beam u s w r).ker)<=(S.beam u s w r).ker :=
  iInf₂_le s hs
 exact ((S.still_spec s w u).bar_cls_eq_zero r x).mp (Obj.Hom.mem_ker.mp (le hx))
private lemma shoot_imitate (hu:D.Separates u)
  (hf:f.Good D.n) (hw:w+f.cost D.n<=w') {σ}
  (he:(S.pr_spec hu s σ).bar r=(S.lifted_spec hu s hf).bar r) (hr:0<=r) :
  S.shoot u s w' r ((S.send f w w').map (S.tape.sat X w)) ≤
   (S.still s).trace u r ((S.slot s).branch σ (S.pic s X)):=by
 have e:(S.beam u s w' r).comp ((S.send_spec hf hw u).bar r)
   = ((S.pr_spec hu s σ).bar r).comp (S.beam u s w r):=by
  rw [he,beam,beam, <- Spec.bar_comp, <- Spec.bar_comp]
  exact Spec.bar_eq _ _ (S.ev_send s hf hw) _
 rw [shoot,(S.neutral w).trace_map (S.neutral w') (S.integral_send hf hw)
  (S.send_spec hf hw u) (S.tape.neutral_sat X w) hr, <- Obj.Hom.comp_map,e,Obj.Hom.comp_map]
 exact (Obj.Hom.map_mono _ ((S.still_spec s w u).bar_map_le r (S.ev_le_pic ..))).trans
  ((S.pr_spec hu s σ).bar_map_le _ le_rfl)
private lemma shell_short (h:S.Show) (hu:D.Separates u) (σ)
  {l:List S.menu} {a t:ℝ} (ha:0<a)
  (hl:Stamp.Tiles t a (a*u.1.val) (l.map Subtype.val))
  (hx:S.tape.Small X) (hd:0<d) (ht:d<t*Real.log u.1.val) :
  d*(len X/D.g)<=(l.map λs=>len ((S.slot s).branch σ (S.pic s X))).sum:=by
 obtain ⟨r,hr,hk⟩:=shell_ker h u ha hl hd ht
 obtain ⟨f,hf,hs,h1,h2,e⟩:=S.imitate hu l σ r hd.le
 have b:d*(len X/D.g) ≤
   len ((S.tape.digAct u.1 d f).map (S.tape.read u.1 d X)):=by
  rw [S.tape.len_digAct_map_read_crt hx hd.le hf hs h1 h2,
   show d*_=1/D.g*d*len X by ring]
  exact mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right (D.one_div_g_le_weight _) hd.le) (Cut.len_nonneg _)
 refine b.trans (le_of_tendsto (continuous_len.continuousAt.tendsto.comp
  ((S.tape.digAct u.1 d f).continuous_map.continuousAt.tendsto.comp
   (S.tendsto_digit u.1 d hx))) (Eventually.of_forall λw => ?_))
 simp only [Function.comp_apply]
 let w':=max (w+f.cost D.n) d
 have hw:w+f.cost D.n<=w':=le_max_left ..
 apply le_of_mul_le_mul_right _ hr
 rw [← Obj.Hom.comp_map, <- S.tape.digit_act u.1 d hf hw,Obj.Hom.comp_map,
  <- (S.V d).len_trace u hr.le,S.tick_image u d
   ((S.neutral w).map (S.neutral w') (S.integral_send hf hw) (S.tape.neutral_sat ..)) hr.le,
  Obj.Hom.len_map, <- List.sum_map_mul_right]
 refine (gap_anti_right _ (hk w' (le_max_right ..))).trans (gap_list _ _ _ _ ?_)
 intro s hls
 rw [← Obj.Hom.len_map, <- (S.still s).len_trace u hr.le]
 exact len_mono (shoot_imitate hu hf hw (e s hls) hr.le)
lemma Show.period (h:S.Show) (hu:D.Separates u) (σ)
  {l:List S.menu} {a t:ℝ} (ha:0<a) (ht:0<t)
  (hl:Stamp.Tiles t a (a*u.1.val) (l.map Subtype.val))
  (hx:S.tape.Small X) :
  t*Real.log u.1.val*(len X/D.g) ≤
   (l.map λs=>len ((S.slot s).branch σ (S.pic s X))).sum:=by
 have pos:0<t*Real.log u.1.val :=
  mul_pos ht (Real.log_pos (by exact_mod_cast u.1.prop.one_lt))
 exact le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _))
  (mem_of_superset (Ioo_mem_nhdsLT pos) (λ _ hz=>shell_short h hu σ ha hl hx hz.1 hz.2))
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory
namespace RFS.Area
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {D:Script} {S:Square D} [TapeTheory]
open Stage.Obj
lemma len_ev_sat_le (B:S.tape.Hist) (X:S.tape.Cut) (s:S.menu)
  {w v:ℝ} (hv:w+B.cost<=v) :
  len ((S.ev s w).map (S.tape.sat X w)) ≤
   len ((S.ev s v).map (S.tape.sec B X v)):=by
 obtain ⟨f,hf,hs,hn,hc,h⟩:=S.tape.clearing B
 have hc':w+f.cost D.n<=v:=by linarith
 have hi:=((S.slot s).vert_scalar_bijective hf.rat hs hn).1
 rw [← Hom.len_map_of_injective hi, <- Hom.comp_map, <- S.ev_send s hf hc',Hom.comp_map]
 exact len_mono ((S.ev s v).map_mono (le_inf
  (((S.send f w v).map_le_range _).trans (h hv))
  (S.tape.module_sat X hf hs hc')))
lemma ev_sol_top (B:S.tape.Hist) (s:S.menu) {w:ℝ}
  (hw:s.val.width+B.cost<=w) :
  (S.ev s w).map (S.tape.sol B w) = ⊤ := by
 apply eq_of_len_eq le_top
 have h:=len_ev_sat_le B ⊤ s hw
 rw [S.tape.sat_top,Pi.top_apply,Hom.map_top,
   Hom.range_eq_top.mpr (S.ev_bijective s).2,S.tape.sec_top] at h
 exact le_antisymm (len_mono le_top) h
structure Trial (S:Square D) [TapeTheory] where
 pnt:PNT.Basic
 showData:S.Show
 good:S.tape.Cut->Prop
 view:∀ s,S.tape.Cut->(S.slot s).obj.Cut
 B:S.tape.Hist
 test:S.menu
 ready:S.Ready good view B
namespace Trial
variable (T:Trial S)
abbrev mu:ℝ:=T.test.val.width
abbrev solutions:S.Sections:=S.tape.sol T.B
def zeroes:S.Sections :=
 T.solutions⊓(λw=>(S.ev T.test w).ker)
abbrev charged (s:S.menu) (w:ℝ) :=
 S.chargedWith T.view T.B s w
lemma sigma_module:S.Module T.solutions:=S.tape.module_sol _
lemma sigma_prefix:S.PrefixClosed T.solutions:=S.tape.prefixClosed_sol _
lemma zeroes_le_sol (w):T.zeroes w<=T.solutions w:=inf_le_left
lemma zeroes_le_ker (w):T.zeroes w<=(S.ev T.test w).ker:=inf_le_right
lemma zeroes_good (w):(S.V w).Good (T.zeroes w) :=
 (S.tape.neutral_sol T.B w).good.inf (S.integral_ev T.test w).rational.ker
lemma zeroes_module:S.Module T.zeroes:=by
 refine T.sigma_module.inf ?_
 intro f hf _ w w' hw
 rw [Hom.map_le]
 intro x hx
 rw [Hom.mem_ker,S.ev_send_apply T.test hf hw,Hom.mem_ker.mp hx,map_zero]
lemma zeroes_prefix:S.PrefixClosed T.zeroes:=by
 refine T.sigma_prefix.inf ?_
 intro w w' hw
 change ((S.ev T.test w').comp _).ker=_
 rw [S.ev_send_one T.test hw]
def pool (t:ℝ):S.Sections :=
 S.gen T.solutions t⊔S.gen T.zeroes (t+T.mu)
abbrev bank (t:ℝ):=S.tape.span T.solutions t⊔S.tape.span T.zeroes (t+T.mu)
lemma tendsto_bank (t:ℝ) :
  Tendsto (λW=>len (T.pool t W)/W) atTop (𝓝 (len (T.bank t))):=by
 unfold bank Tape.span
 rw [← S.tape.generic_sup]
 exact S.tape.tendsto_generic ((S.module_gen ..).sup (S.module_gen ..))
lemma pool_final {t W:ℝ} (ht:t<=W) (s:S.menu) (hs:s.val.width+T.B.cost<=t) :
  (S.ev s W).map (T.pool t W) = ⊤ := by
 have k:(S.send 1 t W).map (T.solutions t)<=T.pool t W :=
  (S.map_le_gen _ Op.good_one Op.scalar_one' (D.wc_one ht)).trans le_sup_left
 have h:=(S.ev s W).map_mono k
 rw [← Hom.comp_map,S.ev_send_one s ht,ev_sol_top T.B s hs] at h
 exact top_le_iff.mp h
end Trial
end OAI.NumberTheory.RFS.Area
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
section
open OAI.NumberTheory.RankCircuits.Growth
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open OAI.NumberTheory.RankCircuits EC ScaleSeq NSA Growth
private lemma dy {x:(fixed ℝ)} (h:1<=x):∃ m,PowTwo m/\x <= m/\(m:(fixed ℝ))<=2*x:=by
 let m:fixed ℕ:=by
   refine (im (ad start x) _).pick ?_
   exact λρ=>upDy ρ.2
 refine ⟨m, ?_, ?_, ?_⟩
 · (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩)
   simpa only [ask,im,upDy,Nat.cast_ofNat] using (upDySpec x).2.1
 · (refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩)
   exact (upDySpec x).2.2.1
 · (revert h;refine (ask (ad start x) _).use ?_;rintro ⟨_,x⟩ h)
   simpa [upDy,max_eq_right h] using (upDySpec x).2.2.2
lemma spectator:∃ sp:Spectator,sp.n=QN 1000000000 ∧
    (hcard sp.S:(fixed ℝ))<=Cloud 650000000:=by
  obtain ⟨m,d,h₁,h₂⟩:=dy (x:=Cloud 650000001) (by (exact Much.le_one (Cloud_growth 650000001).right.left (Cloud_growth 650000001).left))
  have h:(m:(fixed ℝ))<=Cloud 650000000 :=
    h₂.trans (((Cloud_gap (i:=650000000) (j:=650000001) (by decide)).lt_of_mod
      ((Grow.twoBound _).mulOne (Grow.selfBound _)) (Cloud_pos _).le).le)
  have f:Fits (HFin m) (QN 1000000000):=by
    constructor
    · (exact (Q_large 1000000000).right)
    rw [hcard_hFin]
    have l:=show 0<=hlog m/\hlog m<=hlog (Cloud 650000000) from by
      have o:(1:(fixed ℝ)) <= m:=((Cloud_growth _).2.1.le_one (Cloud_pos _)).trans h₁
      generalize Cloud 650000000=x at h ⊢
      (revert o h;refine (askSt (adB1 (adB1 start m) x) _).use ?_;rintro ⟨⟨_,m⟩,x⟩ o h)
      exact ⟨Real.log_nonneg o,Real.log_le_log (zero_lt_one.trans_le o) h⟩
    rw [hlog_Cloud] at l
    have s:=(Slack_gap (i:=0) (j:=650000000) (by decide)).scaleLess
    rw [Slack_zero] at s
    rw [QN_cast]
    exact (Grow.of_nonneg_le l.1 l.2).trans_much
      (s.trans (Q_gap (i:=510000000) (j:=1000000000) (by decide)).scaleLess)
  have r:Room (HFin m) (QN 1000000000):=by
    constructor
    · rwa [hcard_hFin]
    intro k
    rw [hcard_hFin]
    have hk:(Grow (Q 1000000000) (Q 1000000000^k) 1):=by
      induction k with
      | zero=>rw [pow_zero];(exact Grow.rfl)
      | succ k ih=>rw [pow_succ];(exact Grow.mulOne ih (Grow.selfBound (Q 1000000000)))
    apply (hnatCast_le (α:=ℝ)).mp
    rw [hnatCast_pow,QN_cast]
    exact ((Q_Cloud_gap 1000000000 650000001).lt_of_mod hk (Cloud_pos _).le).le.trans h₁
  have:=d.hfin_ne
  exact ⟨⟨_,_,r⟩,rfl,by simpa⟩
end Assembly
end OAI.NumberTheory.RFS
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open OAI.NumberTheory.RankCircuits EC Filter
lemma impossible [TapeTheory] [FlagTheory.{1}] [InitialTheory] [OpsTheory]
  [Tensorization.{3}] [EdgeCollision] [Access] (E:Geo) :
  ∀ᶠ u in large, ¬ SeedOutput E u:=by
 obtain ⟨C, -, hstart⟩:=InitialTheory.start
 filter_upwards [Param.tendsto_L.eventually (eventually_ge_atTop (1e30*C)),
  Access.activate E] with u hu hact
 rintro ⟨K,nf,gal,arena,q,hq⟩
 obtain ⟨sp,sp₁,sp₂⟩:=spectator
 let a:ActData E u:={ sp with K,arena }
 obtain ⟨S₀,hmenu,ho⟩:=hstart a.script ⟨arena.imag,sp₁,sp₂⟩ sp.room
 obtain ⟨ac,hactive⟩:=hact a
 have hi:∃ m:Requested a.script targetMenu, ∀ q,ac.bill q (here m.val).budget<=1:=by
  refine ⟨⟨S₀,by rw [hmenu];exact le_top⟩,λs => ?_⟩
  rw [bill_here]
  exact ac.opening hu ho s
 obtain ⟨m,T,approx⟩:=Tensorization.tensorize
  (OpsTheory.space (D:=a.script) a.arena.unram targetMenu_countable)
  ac.bill ac.isFee hi
 exact contradiction approx (hactive m.val m.prop T q hq)
end Assembly
end OAI.NumberTheory.RFS
end
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
open scoped Classical
variable {p:Stage}
set_option maxRecDepth 4096 in
instance basketShareFin (p:Stage):Fintype (Share p):=inferInstance
abbrev Basket (p:Stage):=Finset (Share p)
namespace Basket
def roof (s:Basket p):Scope p
  | .inl (_,v)=>v∈s
  | .inr _=>False
def load (M:Mask p):Basket p:=Finset.univ.filter (λv=>M v.1)
def density (s:Basket p):ℝ:=s.card/(2*(Fintype.card (Share p):ℝ))
set_option maxRecDepth 4096 in
lemma density_load (M:Mask p):density (load M)=stake M:=by
 rw [density,stake,shareCount,Fintype.card_subtype]
 congr 2
set_option maxRecDepth 4096 in
lemma density_bound (s:Basket p):0<=density s/\density s<=1:=by
 unfold density
 refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
 exact_mod_cast (Finset.card_le_univ s).trans (show _<=2*Fintype.card (Share p) by omega)
set_option maxRecDepth 4096 in
lemma density_all (p:Stage):density (Finset.univ:Basket p)=1/2:=by
 rw [density,Finset.card_univ]
 field_simp
set_option maxRecDepth 4096 in
lemma roof_load (M:Mask p) (x:Slot p) :
  roof (load M) x↔x.house=true/\M x.node:=by
 cases x <;> simp [load,roof,Slot.node,Slot.house]
set_option maxRecDepth 4096 in
lemma roof_all (x:Slot p):roof Finset.univ x↔x.house=true:=by
 cases x <;> simp [roof,Slot.house]
variable {s t:Basket p}
def Adds (s t u:Basket p):=Disjoint s t/\s ∪ t=u
set_option maxRecDepth 4096 in
lemma Adds.disj {u} (h:Adds s t u) (x):roof s x -> ¬ roof t x:=by
 cases x
 · exact λa b=>Finset.disjoint_left.mp h.1 a b
 · exact False.elim
set_option maxRecDepth 4096 in
lemma Adds.cover {u} (h:Adds s t u) (x):roof u x↔roof s x\/roof t x:=by
 rw [←h.2];cases x <;> simp [roof]
set_option maxRecDepth 4096 in
lemma Adds.sum {u} (h:Adds s t u):density u=density s+density t:=by
 rw [←h.2,density,Finset.card_union_of_disjoint h.1,Nat.cast_add,add_div]
 rfl
set_option maxRecDepth 4096 in
lemma adds_compl (s:Basket p):Adds s sᶜ Finset.univ:=⟨disjoint_compl_right,by simp⟩
def Advance (s t u:Basket p) :=
 (∃ v:Basket p,s.card=v.card/\Adds t v u) ∨
  ∃ v:Basket p,(tᶜ).card=v.card/\Adds u v s
set_option maxRecDepth 4096 in
lemma exists_advance (s t:Basket p):∃ u,Advance s t u:=by
  rcases le_total s.card (tᶜ).card with e | e
  · obtain ⟨v,hv,eq⟩:=Finset.exists_subset_card_eq e
    exact ⟨_,Or.inl ⟨v,eq.symm,disjoint_compl_right.mono_right hv,rfl⟩⟩
  · obtain ⟨v,hv,eq⟩:=Finset.exists_subset_card_eq e
    exact ⟨s \ v,Or.inr ⟨v,eq.symm,Finset.disjoint_sdiff.symm,Finset.sdiff_union_of_subset hv⟩⟩
private def send (e:s ≃ t):Slot p->Slot p
  | .inl (f,v)=>hub f (if h:v∈s then e ⟨v,h⟩ else v:Share p)
  | .inr u => .inr u
set_option maxRecDepth 4096 in
private lemma maps (e:s ≃ t) {x:Slot p} (h:roof s x):roof t (send e x):=by
 rcases x with ⟨f,v⟩|_
 · rw [send,dite_eq_left (show v∈s from h)]
   exact (e ⟨v,h⟩).property
 · exact h
set_option maxRecDepth 4096 in
private lemma back (e:s ≃ t) {x:Slot p} (h:roof s x) :
   send e.symm (send e x)=x:=by
 rcases x with ⟨f,v⟩|_
 · rw [send,dite_eq_left (show v∈s from h),hub,send,dite_eq_left (e ⟨v,h⟩).property]
   simp [hub]
 · rfl
set_option maxRecDepth 4096 in
lemma exchange (h:s.card=t.card) :
    ∃ S:Switch p,S.src=roof s/\S.dst=roof t:=by
  let e:s ≃ t:=Fintype.equivOfCardEq (by simpa)
  exact ⟨{
    toFun:=send e
    invFun:=send e.symm
    source:={x | roof s x}
    target:={x | roof t x}
    map_source' _ hx:=maps e hx
    map_target' _ hx:=maps e.symm hx
    left_inv' _ hx:=back e hx
    right_inv' _ hx:=back e.symm hx
    booth:=by rintro (_|_) <;> exact λ _=>rfl
  },rfl,rfl⟩
end Basket
end EllipticRank.Geo
end OAI.NumberTheory
end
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
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {z} {K L M N:z.soil p}
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {F G:∀ t,(Rod.InkChart (g t)).Land (i t)}
private abbrev Grid1:=(t:(_:Rod.InkHub)×Type)×(Rod.InkChart t.1).Land t.2
private abbrev Grid2:=(t:Grid1)×(Rod.InkChart t.1.1).Land t.1.2
private abbrev Grid3:=(t:Grid2)×(Rod.InkChart t.1.1.1).Land t.1.1.2
end
lemma Link.symm (h:z.Link K L):z.Link L K:=by
 let D:Context Grid2:=adLand (adLand (z.landAxis p z.L) K) L
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand selfModelLand))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2) (λt=>t.1.2):=here1
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1).Land t.1.1.2) (λt=>t.2):=here
 revert h
 refine Claim.use (C:=D) ⟨_,impV (linkVal hg hi hK hL) (linkVal hg hi hL hK)⟩ ?_
 exact λ _ h c=>(h c).symm
lemma Link.trans (h:z.Link K L) (k:z.Link L M):z.Link K M:=by
 let D:Context Grid3:=adLand (adLand (adLand (z.landAxis p z.L) K) L) M
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=prev here2
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1).Land t.1.1.1.2) (λt=>t.1.1.2):=here2
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1.1).Land t.1.1.1.2) (λt=>t.1.2):=here1
 have hM:Val D M (a:=λt=>(Rod.InkChart t.1.1.1.1).Land t.1.1.1.2) (λt=>t.2):=here
 revert h k
 refine Claim.use (C:=D) ⟨_,impV (linkVal hg hi hK hL) (impV (linkVal hg hi hL hM)
   (linkVal hg hi hK hM))⟩ ?_
 exact λ _ h k c=>(h c).trans (k c)
variable (z)
def debt (K L:z.soil p):=z.vol K L - z.vol L K
def delta (K L:z.soil p) (c):=z.density K L c - z.density L K c
lemma debt_eval (K L:z.soil p):z.debt K L=heval (z.cloud p) (z.delta K L) :=
 (eval_subNative _ (f:=z.density K L) (g:=z.density L K) (z.native_density K L) (z.native_density L K)).symm
lemma debt_eq (h:K<=L):z.debt K L=z.vol K L:=by rw[debt,z.vol_zero h,sub_zero]
lemma debt_nonneg (h:K<=L):0<=z.debt K L:=by rw[z.debt_eq h];exact z.vol_nonneg ..
lemma debt_neg (K L:z.soil p) : -z.debt K L=z.debt L K:=neg_sub ..
lemma debt_self (K:z.soil p):z.debt K K=0:=sub_self _
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {F G:∀ t,(Rod.InkChart (g t)).Land (i t)}
 {k:∀ t,Rod.InkCell (g t)} {c:z.Cell p}
variable {z}
def chipLen (K L:z.soil p) (c:z.Cell p):fixed ℝ :=
 (by refine (imLand (adLand (adLand (adLand (z.landAxis p z.L) K) L) c) (fixed ℝ)).pick ?_
     exact λt=>Atlas.len t.1.1.2 t.1.2 t.2)
lemma chipLenVal (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hK:Val D K (a:=λt=>(Rod.InkChart (g t)).Land (i t)) F)
   (hL:Val D L (a:=λt=>(Rod.InkChart (g t)).Land (i t)) G)
   (hc:Val D c (a:=λt=>Rod.InkCell (g t)) k) :
   Val D (chipLen K L c) (a:=λ _=>ℝ) (λt=>Atlas.len (F t) (G t) (k t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hK
     · exact hL
   · exact hc
 all_goals rfl
private abbrev Grid2Cell:=(t:Grid2)×Rod.InkCell t.1.1.1
private abbrev Grid3Cell:=(t:Grid3)×Rod.InkCell t.1.1.1.1
end
lemma chipLen_zero (h:K<=L) (c:z.Cell p):chipLen L K c=0:=by
 let D:Context Grid2Cell:=adLand (adLand (adLand (z.landAxis p z.L) K) L) c
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=prev here2
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1).Land t.1.1.1.2) (λt=>t.1.1.2):=here2
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1.1).Land t.1.1.1.2) (λt=>t.1.2):=here1
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.2):=here
 have hz:Val D (0:fixed ℝ) (a:=λ _=>ℝ) (λ _=>0):=constV
 revert h
 refine Claim.use (C:=D) ⟨_,impV (Rod.inkLE hg hi hK hL) (eqV (chipLenVal hg hi hL hK hc) hz)⟩ ?_
 exact λt h=>t.2.P.len_zero (h t.2)
lemma delta_eq (h:K<=L) (c):z.delta K L c=z.density K L c:=by
 change z.density K L c - chipLen L K c/c.freq/z.area=_
 rw[z.chipLen_zero h,zero_div,zero_div,sub_zero]
lemma native_delta (K L:z.soil p):Native (z.delta K L):=by
 have sub {U:NSA.Obj.{0}} {f g:U->fixed ℝ} (a:Native f) (b:Native g) :
   Native (λc=>f c - g c):=by
  obtain ⟨F,rfl⟩:=a.unpack
  obtain ⟨G,rfl⟩:=b.unpack
  refine (askMass (adLand (adLand (adLand start U) F) G) _).use ?_
  intro t
  exact ⟨λc=>t.1.2 c - t.2 c,λ _=>rfl⟩
 exact sub (z.native_density K L) (z.native_density L K)
set_option maxHeartbeats 350000 in
lemma debt_add (h:z.Link K L) (k:z.Link L M) :
  z.debt K L+z.debt L M=z.debt K M:=by
 rw [debt_eval,debt_eval,debt_eval,←eval_addNative _ (f:=z.delta K L) (g:=z.delta L M)
  (z.native_delta K L) (z.native_delta L M)]
 congr 1;funext c
 unfold delta density
 simp only [←sub_div,←add_div]
 congr 2
 let D:Context Grid3Cell:=adLand (adLand (adLand (adLand (z.landAxis p z.L) K) L) M) c
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand))))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=prev (prev here2)
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.1.1.2):=prev here2
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.1.2):=here2
 have hM:Val D M (a:=λt=>(Rod.InkChart t.1.1.1.1.1).Land t.1.1.1.1.2) (λt=>t.1.2):=here1
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1.1) (λt=>t.2):=here
 have lab:=mapV₂ (u:=λa b:ℝ=>a - b) (chipLenVal hg hi hK hL hc) (chipLenVal hg hi hL hK hc)
 have lbc:=mapV₂ (u:=λa b:ℝ=>a - b) (chipLenVal hg hi hL hM hc) (chipLenVal hg hi hM hL hc)
 have lac:=mapV₂ (u:=λa b:ℝ=>a - b) (chipLenVal hg hi hK hM hc) (chipLenVal hg hi hM hK hc)
 have leq:=eqV (mapV₂ (u:=λa b:ℝ=>a+b) lab lbc) lac
 revert h k
 refine Claim.use (C:=D) ⟨_,impV (linkVal hg hi hK hL) (impV (linkVal hg hi hL hM) leq)⟩ ?_
 exact λt h k=>t.2.P.gap_add (h t.2) (k t.2)
lemma debt_wind (u:z.Wind p) (K L):z.debt ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow u K)) ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow u L))=z.debt K L:=by
 rw[debt,u.vol,u.vol];rfl
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
namespace Chip
variable {A} (c:A.Chip)
def Lit (s:Stamp):=c.i∈A.g.active s.toBand
def index (s:Stamp):Shift A.J :=
 ⟨min (A.g.lap s.toBand c.i) A.J,min_le_right ..⟩
open Classical
def room (s:Stamp):Cabin c.P:=⟨c.index s,if c.Lit s then s.m n else 0⟩
def freq (s):=rho p (c.room s).j*c.cell.b
lemma freq_pos (s):0<c.freq s:=mul_pos (rho_pos ..) c.cell.pos'
lemma slim (p) (s:Stamp):Slim p s.toBand:=slim_two p s.b_le
variable {c} {s t:Stamp}
lemma fog_lit:A.Fog s.a s.b c↔c.Lit s:=fog_band s.toBand
lemma room_on (h:c.Lit s):(c.room s).m=s.m n:=ite_eq_left h
lemma room_off (h:¬ c.Lit s):(c.room s).m=0:=ite_eq_right h
lemma slot_lap (h:c.Lit s) (l:s.b<=b) :
  ((c.room s).j:ℤ)=A.g.lap s.toBand c.i :=
 min_eq_left ((Mesh.lap_at h).bound (l.trans A.window))
lemma at_slot (h:c.Lit s) (l:s.b<=b):A.g.At s.toBand c.i (c.room s).j:=by
 rw[slot_lap h l];exact Mesh.lap_at h
lemma freq_lit (h:c.Lit s) (l:s.b<=b):s.a<c.freq s/\c.freq s<s.b :=
 ⟨(at_slot h l).left.trans (mul_lt_mul_of_pos_left c.cell.lt (rho_pos ..)),(at_slot h l).right⟩
lemma lap_of_sub (l:t <= s) (h:c.Lit t) :
  A.g.lap s.toBand c.i=A.g.lap t.toBand c.i :=
 ((Mesh.lap_at h).mono l.1).lap (slim ..)
lemma room_part (c:A.Chip) (l:t <= s):(c.room t).Part (c.room s):=by
 by_cases h:c.Lit t
 · right
   constructor
   · apply Subtype.ext;simp [room,index,lap_of_sub l h]
   · rw [room_on h,room_on (A.g.active_mono l.1 h)]
     exact Nat.ceil_mono (mul_le_mul_of_nonneg_left l.2 (by positivity))
 · exact Or.inl (room_off h)
lemma fog_of_sub (l:t <= s) (h:c.Lit t) (x) :
  A.Fog s.a x c↔A.Fog t.a x c:=by
 rw[fog_prefix (slim ..) (A.g.active_mono l.1 h),fog_prefix (slim ..) h,lap_of_sub l h]
end Chip
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
namespace Cell
variable {z}
def Lit (c:z.Cell p) (s:Slot):Prop:=(by refine (pred (adLand (adLand (z.landSpace p) c) s) ?_);exact (λρ=>Atlas.Chip.Lit ρ.1.2 ρ.2))
def pitch (c:z.Cell p) (s:Slot):fixed ℝ:=(by refine (imLand (adLand (adLand (z.landSpace p) c) s) _).pick ?_;exact (λρ=>Atlas.Chip.freq ρ.1.2 ρ.2))
def panes (c:z.Cell p) (s:Slot):fixed ℕ:=(by refine (imLand (adLand (adLand (z.landSpace p) c) s) _).pick ?_;exact (λρ=>(Atlas.Chip.room ρ.1.2 ρ.2).m))
lemma pitch_pos (c:z.Cell p) (s):0<c.pitch s:=by
 refine (askMass (adLand (adLand (z.landSpace p) c) s) _).use ?_
 exact λt=>t.1.2.freq_pos t.2
variable {c:z.Cell p} {s t:Slot}
lemma Lit.panes (h:c.Lit s):c.panes s=s.m z.n:=by
 revert h
 refine (askMass (adLand (adLand (z.landSpace p) c) s) _).use ?_
 exact λ _ h=>Atlas.Chip.room_on h
lemma panes_off (h:¬ c.Lit s):c.panes s=0:=by
 revert h
 refine (askMass (adLand (adLand (z.landSpace p) c) s) _).use ?_
 exact λ _ h=>Atlas.Chip.room_off h
lemma Lit.pitch (h:c.Lit s) (hs:z.Live s) :
  s.a<c.pitch s/\c.pitch s<s.b:=by
 have l:s.b<=z.bar :=
  s.b_le.trans (B35.far ((B35.twoMod z.d).mul hs.mod.1) z.gaps_d.2 z.gaps.2.2.1).le
 revert h l
 refine (askMass (adLand (adLand (z.landSpace p) c) s) _).use ?_
 exact λ _ h l=>Atlas.Chip.freq_lit h l
lemma fog_lit:c∈z.fog s.a s.b↔c.Lit s:=by
 (refine (askMass (adLand (adLand (z.landSpace p) s) c) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,cap0⟩,p⟩,cap2⟩,cap3⟩,cap4⟩,s⟩,c⟩);exact Atlas.Chip.fog_lit
lemma Lit.fog (h:c.Lit t) (l:t <= s) (x) :
  c∈z.fog s.a x↔c∈z.fog t.a x:=by
 revert h l
 refine (askMass (adLand (adLand (adLand (adLand (z.landSpace p) c) t) s) x) _).use ?_
 exact λt h l=>Atlas.Chip.fog_of_sub l h t.2
end Cell
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {A} {I:Type}
def pointLe (c:A.Chip) (X Y:A.Land I):=X c<=Y c
variable (c:A.Chip)
lemma send_apply (r:A.Rod I I) (X) :
 Rod.send r X c=(X c).map (r c):=rfl
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {z} {K L M N:z.soil p}
def pointLe (c:z.Cell p) (K L:z.soil p):Prop :=
 (by refine (pred (adLand (adLand (adLand (z.landAxis p z.L) c) K) L) ?_);exact (λρ=>Atlas.pointLe ρ.1.1.2 ρ.1.2 ρ.2))
section
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {F G:∀ t,(Rod.InkChart (g t)).Land (i t)}
 {k:∀ t,Rod.InkCell (g t)} {c:z.Cell p}
lemma pointLeVal (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hc:Val D c (a:=λt=>Rod.InkCell (g t)) k)
   (hK:Val D K (a:=λt=>(Rod.InkChart (g t)).Land (i t)) F)
   (hL:Val D L (a:=λt=>(Rod.InkChart (g t)).Land (i t)) G) :
   Pin21.Rel D (pointLe c K L) (λt=>Atlas.pointLe (k t) (F t) (G t)):=by
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact hg
         · exact hi
       · exact hc
     · exact hK
   · exact hL
 all_goals rfl
private lemma pointClaim (hg:Model D (z.landSpace p).e g)
  (hi:Val D z.L (a:=λ _=>Type) i)
  (hc:Val D c (a:=λt=>Rod.InkCell (g t)) k)
  (hK:Val D K (a:=λt=>(Rod.InkChart (g t)).Land (i t)) F)
  (hL:Val D L (a:=λt=>(Rod.InkChart (g t)).Land (i t)) G) :
  Pin21.Rel D (∀ x:z.yarn c,Land.Holds K x->Land.Holds L x)
   (λt=>Atlas.pointLe (k t) (F t) (G t)):=by
 have ht:=Rod.inkVecTy hg hi hc
 refine everyV (C:=D) (a:=λt=>(k t).Vec (i t))
  (p:=λx:z.yarn c=>Land.Holds K x->Land.Holds L x)
  (q:=λt=>Atlas.landHas (F t.1) t.2->Atlas.landHas (G t.1) t.2) ht ?_
 intro x
 have gx:=modelStepLand (x:=x) (h:=ht) hg
 exact impV (Rod.inkHolds gx (prev hi) (prev hc) (prev hK) here)
  (Rod.inkHolds gx (prev hi) (prev hc) (prev hL) here)
end
lemma point_mem (c:z.Cell p) :
  pointLe c K L ↔ ∀ x:z.yarn c,Land.Holds K x->Land.Holds L x:=by
 let D:Context Grid2Cell:=adLand (adLand (adLand (z.landAxis p z.L) K) L) c
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=prev here2
 have hK:Val D K (a:=λt=>(Rod.InkChart t.1.1.1.1).Land t.1.1.1.2) (λt=>t.1.1.2):=here2
 have hL:Val D L (a:=λt=>(Rod.InkChart t.1.1.1.1).Land t.1.1.1.2) (λt=>t.1.2):=here1
 have hc:Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.2):=here
 exact Claim.use (C:=D) ⟨_,iffV (pointLeVal hg hi hc hK hL) (pointClaim hg hi hc hK hL)⟩ (λ _=>Iff.rfl)
lemma pointwise:K<=L ↔ ∀ c,pointLe c K L:=by
 constructor
 · exact λh c=>(point_mem c).mpr λ _ e=>e.mono h
 · exact λh=>Land.le_iff.mpr λc x e=>(point_mem c).mp (h c) x e
variable (z)
lemma cratesVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {j:fixed ℕ} {f:∀ t:Γ,ℕ}
   (hg:Model D (z.landSpace p).e g)
   (hI:Val D z.L (a:=λ _=>Type) i)
   (hj:Val D j (a:=λt=>ℕ) f)
   : Val D (z.crates (p:=p) (I:=z.L) j) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
      (λt=>Atlas.crates (Rod.InkChart (g t)) (f t) (i t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hj
   · exact hI
 all_goals rfl
lemma earthVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   (hg:Model D (z.landSpace p).e g)
   (hI:Val D z.L (a:=λ _=>Type) i)
   : Val D (z.earth (p:=p) (I:=z.L)) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
    (λt=>Atlas.earth (Rod.InkChart (g t)) (i t)):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hI
 all_goals rfl
lemma seaVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   (hg:Model D (z.landSpace p).e g)
   (hI:Val D z.L (a:=λ _=>Type) i)
   : Val D (z.sea (p:=p) (I:=z.L)) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
    (λt=>Atlas.sea (Rod.InkChart (g t)) (i t)):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hI
 all_goals rfl
lemma landSupVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {X:z.soil p} {F:∀ t:Γ,(Rod.InkChart (g t)).Land (i t)}
   {Y:z.soil p} {G:∀ t:Γ,(Rod.InkChart (g t)).Land (i t)}
   (hg:Model D (z.landSpace p).e g)
   (hI:Val D z.L (a:=λ _=>Type) i)
   (hX:Val D X (a:=λt=>(Rod.InkChart (g t)).Land (i t)) F)
   (hY:Val D Y (a:=λt=>(Rod.InkChart (g t)).Land (i t)) G)
   : Val D (X⊔Y) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
       (λt=>F t⊔G t):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hI
     · exact hX
   · exact hY
 all_goals rfl
lemma landInfVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {X:z.soil p} {F:∀ t:Γ,(Rod.InkChart (g t)).Land (i t)}
   {Y:z.soil p} {G:∀ t:Γ,(Rod.InkChart (g t)).Land (i t)}
   (hg:Model D (z.landSpace p).e g)
   (hI:Val D z.L (a:=λ _=>Type) i)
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
private abbrev CrateAxis:=(_:(_:Rod.InkHub)×Type)×ℕ
lemma crates_formula (j:(fixed ℕ)) :
  (z.crates j:z.soil p)=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast j) z.earth)⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) z.earth):=by
 let D:Context CrateAxis:=adLand (z.landAxis p z.L) j
 have hg:Model D (z.landSpace p).e (λt=>t.1.1):=modelStepLand (modelStepLand selfModelLand)
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.2):=here1
 have hj:Val D j (a:=λ _=>ℕ) (λt=>t.2):=here
 have h8:Val D (8:fixed ℕ) (a:=λ _=>ℕ) (λ _=>8):=constV
 have hX:=z.earthVal hg hi
 have hb:=z.ballastVal hg (mapV (u:=λn:ℕ=>(n:ℤ)) hj)
 have hw:=z.gustVal hg (z.rhythmVal hg h8)
 have hB:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hb) hX
 have hW:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hw) hX
 refine Claim.use (C:=D) ⟨_,eqV (z.cratesVal hg hi hj) (z.landSupVal hg hi hB hW)⟩ ?_
 intro t
 funext c
 simp only [Atlas.crates,Atlas.earth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,zpow_natCast]
 rfl
lemma sea_formula :
  (z.sea:z.soil p) =
   (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast (z.countMaster p)) z.earth)⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 8) z.earth):=by
 rw[← z.crates_master,z.crates_formula]
end Params
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
structure LensMatch (_:Atlas k₀ p n b) (s t:Stamp) (k:ℕ):Prop where
 small:s.b<=b
 tall:t.b<=b
 pos:0<k
 pair:t.toBand=s.toBand.scale (rho p k)
namespace LensMatch
variable {A} {s t:Stamp} {k:ℕ} (h:A.LensMatch s t k)
include h
lemma lit (c:A.Chip):c.Lit s↔c.Lit t:=by
 rw[Chip.Lit,Chip.Lit,h.pair,Mesh.active_scale]
variable {c:A.Chip}
lemma step (l:c.Lit t) :
  (c.room t).j.val=(c.room s).j.val+k:=by
 apply (Chip.at_slot l h.tall).unique _ (Chip.slim ..)
 rw [h.pair,Mesh.at_scale]
 exact Chip.at_slot ((h.lit _).mpr l) h.small
lemma lt (l:c.Lit t):(c.room s).j<(c.room t).j:=by
 change (c.room s).j.val<(c.room t).j.val
 rw [h.step l]
 have:=h.pos;omega
lemma on (l:c.Lit t) :
  (c.room s).j<(c.room t).j ∧
  (c.room s).m=s.m n/\(c.room t).m=t.m n :=
 ⟨h.lt l,Chip.room_on ((h.lit _).mpr l),Chip.room_on l⟩
lemma off (l:¬ c.Lit t) :
  (c.room s).m=0/\(c.room t).m=0 :=
 ⟨Chip.room_off ((h.lit _).not.mpr l),Chip.room_off l⟩
end LensMatch
variable {A}
open Chip in
lemma Chip.same {c:A.Chip} {s w:Stamp} (l:c.Lit s)
  (e:w.toBand=s.toBand) :
  (c.room w).j=(c.room s).j/\(c.room w).m=w.m n:=by
 refine ⟨?_,room_on (by rw [Lit,e];exact l)⟩
 simp[room,index,e]
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def LensMatch (s t:Slot) (p:HPrime) (k:(fixed ℕ)):Prop :=
 (by refine (pred (adLand (adLand (adLand (z.landSpace p) s) t) k) ?_);exact (λρ=>Atlas.LensMatch (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.2 ρ.2))
variable {z} {s t:Slot} {k:(fixed ℕ)}
lemma Pairing.fit (h:z.Pairing s t p k):z.LensMatch s t p k:=by
 have hs:=h.low;have ht:=h.high
 have i:s.b<=z.bar :=
  s.b_le.trans (B35.far ((B35.twoMod z.d).mul hs.mod.1) z.gaps_d.2 z.gaps.2.2.1).le
 have j:t.b<=z.bar :=
  t.b_le.trans (B35.far ((B35.twoMod z.d).mul ht.mod.1) z.gaps_d.2 z.gaps.2.2.1).le
 have l:=h.pos;have a:=h.left;have b:=h.right
 revert i j l a b
 refine (askMass (adLand (adLand (adLand (z.landSpace p) s) t) k) _).use ?_
 intro ρ i j l a b
 refine ⟨i,j,l,Band.ext ?_ ?_⟩
 · rw [Band.a_scale _ (rho_pos ..),a,rho,zpow_natCast]
 · rw[Band.b_scale _ (rho_pos ..),b,rho,zpow_natCast]
lemma LensMatch.lit (h:z.LensMatch s t p k) (c:z.Cell p) :
  c.Lit s↔c.Lit t:=by
 revert h
 refine (askMass (adLand (adLand (adLand (adLand (z.landSpace p) s) t) k) c) _).use ?_
 exact λρ h=>h.lit ρ.2
end Params
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def wall (j r:(fixed ℕ)):z.soil p :=
 (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast j) z.earth)⊔(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke r) z.earth)
lemma wall_8 (j):z.wall j 8=z.crates (p:=p) j :=
 (z.crates_formula j).symm
lemma wall_sea:z.wall (p:=p) (z.countMaster p) 8=z.sea:=by
 rw[wall_8,crates_master]
lemma wall_anti {i j r s} (l:i<=j) (u:r <= s) :
  z.wall (p:=p) j s<=z.wall i r :=
 sup_le_sup (z.ballast_anti (by (revert l;refine (askMass (adLand (adLand start i) j) _).use ?_;rintro ⟨⟨_,i⟩,j⟩ l);exact_mod_cast l) _) (z.stroke_anti u _)
lemma sea_wall {j r} (l:j<=z.countMaster p) (u:r<=8) :
  z.sea<=z.wall (p:=p) j r:=by
 rw[← z.wall_sea];exact z.wall_anti l u
lemma wall_earth (j r):z.wall (p:=p) j r<=z.earth :=
 sup_le (z.ballast_le_nat ..) (z.gust_le ..)
private abbrev WallGrid:=(_:(_:CrateAxis)×ℕ)×ℕ
lemma wall_cross (j r s) :
  z.wall j (r+s)⊓((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke r) z.earth)) =
   (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke r) (z.wall (p:=p) j s)):=by
 let D:Context WallGrid:=adLand (adLand (adLand (z.landAxis p z.L) j) r) s
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi:Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=prev here2
 have hj:Val D j (a:=λ _=>ℕ) (λt=>t.1.1.2):=here2
 have hr:Val D r (a:=λ _=>ℕ) (λt=>t.1.2):=here1
 have hs:Val D s (a:=λ _=>ℕ) (λt=>t.2):=here
 have hX:=z.earthVal hg hi
 have hb:=z.ballastVal hg (mapV (u:=λn:ℕ=>(n:ℤ)) hj)
 have hB:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hb) hX
 have hR:=Wind.inkPen hg hi (z.gustVal hg (z.rhythmVal hg hr))
 have hS:=Wind.inkPen hg hi (z.gustVal hg (z.rhythmVal hg hs))
 have hT:=Wind.inkPen hg hi (z.gustVal hg (z.rhythmVal hg (mapV₂ (u:=λx y:ℕ=>x+y) hr hs)))
 have h₁:=z.landInfVal hg hi (z.landSupVal hg hi hB (Rod.inkValSend hg hi hi hT hX))
  (Rod.inkValSend hg hi hi hR hX)
 have h₂:=Rod.inkValSend hg hi hi hR (z.landSupVal hg hi hB (Rod.inkValSend hg hi hi hS hX))
 refine Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ ?_
 intro t
 funext c
 simp only [Atlas.crates,Atlas.earth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,zpow_natCast,add_mul]
 exact congrArg (lanes t.1.1.1.2) (c.P.crate_cross ..)
lemma wall_2 (j) :
  z.wall j 8⊔((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) z.earth))=z.wall (p:=p) j 2:=by
 rw[wall,sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)];rfl
lemma wall_6 (j) :
  z.wall j 8⊔((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 4) (z.wall j 2)))=z.wall (p:=p) j 6:=by
 rw [wall,wall,Wind.sup, <- Wind.mul _ (z.stroke 2), <- z.stroke_add,
  <- sup_assoc,sup_of_le_left ((z.gust_le ..).trans le_sup_left),
  sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
 norm_num;rfl
def raise (K:z.soil p):z.soil p:=z.sea⊔((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.stroke 2) K))
lemma raise_mono:Monotone (z.raise (p:=p)) :=
 λ _ _ l=>sup_le_sup le_rfl ((z.stroke 2).mono l)
lemma raise_earth:z.raise (p:=p) z.earth=z.wall (z.countMaster p) 2:=by
 rw[raise,← z.wall_sea,z.wall_2]
lemma cross_6 {j} (l:j<=z.countMaster p) :
   z.wall j 6⊓z.raise z.earth=z.raise (p:=p) (z.wall j 4):=by
 rw [raise,inf_comm,sup_inf_assoc_of_le _ (z.sea_wall l (by norm_num)),inf_comm,
   show (6:(fixed ℕ))=2+4 by norm_num,z.wall_cross]
 rfl
end Params
open Flow HX DeskTheory
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def jib (q:Nat.Primes) (e:ℤ):A.Wind:=λc=>c.P.mast q e
variable {I:Type} [Fintype I]
def nib (M:Matrix I I k₀.K):A.Rod I I :=
 λc=>penNib (c.P.float M)
lemma nib_le (M:Matrix I I k₀.K) (h:Integral M) (c:A.Chip) (X:c.P.Lattice) :
  lanes I X<=(lanes I X).comap (A.nib M c):=by
 refine (penNib_le ..).mpr (λi j => ?_)
 change (OAI.NumberTheory.RankCircuits.WPrism.scale (c.P.κ (M i j)) X)<=X
 have v:∃ x:𝓞 k₀.K,(x:k₀.K)=M i j:=⟨⟨_,h i j⟩,rfl⟩
 obtain ⟨x,e⟩:=v;rw[← e,c.P.κ_of];exact scale_ι _ _
end Atlas
end
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def jib (q:HPrime) (e:(fixed ℤ)):z.Wind p :=
 (by refine (imLand (adLand (adLand (z.landSpace p) q) e) _).pick ?_;exact (λρ=>Atlas.jib (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2))
open Classical
def nibChecked {k:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  (A:Atlas k p n b) {I:Type} (M:Matrix I I k.K):A.Rod I I :=
 if h:Finite I then
  letI := @Fintype.ofFinite I h
  Atlas.nib A M
 else Atlas.Rod.zero
lemma nibChecked_eq {k:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
  (A:Atlas k p n b) {I:Type} [f:Finite I] (M:Matrix I I k.K) :
  nibChecked A M = @Atlas.nib k p n b A I (Fintype.ofFinite I) M:=by
 unfold nibChecked
 rw[dif_pos f]
def nib (M:z.mat):z.Pen p :=
 (by refine (imLand (adLand (z.landAxis p z.L) M) _).pick ?_
     exact λt=>nibChecked (Rod.InkChart t.1.1) t.2)
lemma jibVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub}
   {q:HPrime} {Q:Γ->Nat.Primes} {a:fixed ℤ} {A:Γ->ℤ}
   (hg:Model D (z.landSpace p).e g)
   (hq:Val D q (a:=λ _=>Nat.Primes) Q)
   (ha:Val D a (a:=λ _=>ℤ) A) :
   Val D (z.jib (p:=p) q a) (a:=λt=>Wind.WindLift (g t))
     (λt=>Atlas.jib (Rod.InkChart (g t)) (Q t) (A t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hq
   · exact ha
 all_goals rfl
private abbrev JibGrid:=(_:(_:(_:Rod.InkHub)×Nat.Primes)×ℤ)×ℤ
lemma jib_add (q e f):z.jib (p:=p) q (e+f)=z.jib q e*z.jib q f:=by
 let D:Context JibGrid:=adLand (adLand (adLand (z.landSpace p) q) e) f
 have hg:Model D (z.landSpace p).e (λt=>t.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand selfModelLand))
 have hq:Val D q (a:=λ _=>Nat.Primes) (λt=>t.1.1.2):=here2
 have he:Val D e (a:=λ _=>ℤ) (λt=>t.1.2):=here1
 have hf:Val D f (a:=λ _=>ℤ) (λt=>t.2):=here
 have h₁:=z.jibVal hg hq (mapV₂ (u:=λx y:ℤ=>x+y) he hf)
 have h₂:=Wind.inkMul hg (z.jibVal hg hq he) (z.jibVal hg hq hf)
 refine Claim.use (C:=D) ⟨_,eqV h₁ h₂⟩ ?_
 intro t
 funext c
 exact mast_add ..
lemma jib_p (e):z.jib (p:=p) p e=z.ballast e:=by
 let D:Context ((_:Rod.InkHub)×ℤ):=adLand (z.landSpace p) e
 have hg:Model D (z.landSpace p).e (λt=>t.1):=modelStepLand selfModelLand
 have hp:Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.2):=prev (prev here2)
 have he:Val D e (a:=λ _=>ℤ) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,eqV (z.jibVal hg hp he) (z.ballastVal hg he)⟩ ?_
 intro t
 funext c
 exact mast_p ..
open Classical
section
abbrev FieldAt (x:Rod.InkHub):=x.1.1.1.1.2
abbrev MatrixAt (x:Rod.InkHub) (I:Type):=Matrix I I (FieldAt x).K
variable {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
 {M:z.mat} {m:∀ t,MatrixAt (g t) (i t)}
lemma nibVal (hg:Model D (z.landSpace p).e g)
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hm:Val D M (a:=λt=>MatrixAt (g t) (i t)) m) :
   Val D (z.nib (p:=p) M) (a:=λt=>(Rod.InkChart (g t)).Rod (i t) (i t))
     (λt=>nibChecked (Rod.InkChart (g t)) (m t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hi
   · exact hm
 all_goals rfl
lemma matrixOneVal (hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hi:Val D z.L (a:=λ _=>Type) i) :
   Val D (1:z.mat) (a:=λt=>MatrixAt (g t) (i t))
     (λ _=>1):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact emptyV
     · exact hk
   · exact hi
 all_goals rfl
lemma okVal (hk:Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
   (hi:Val D z.L (a:=λ _=>Type) i)
   (hm:Val D M (a:=λt=>MatrixAt (g t) (i t)) m) :
   Pin21.Rel D (z.OK M) (λt=>Integral (m t)):=by
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · apply pushV
       · apply pushV
         · exact emptyV
         · exact hk
       · exact hi
     · exact hi
   · exact hm
 all_goals rfl
end
end OAI.NumberTheory.RankCircuits.Square.Params
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.Square
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle
variable {D:Script} {S:Square D} [TapeTheory]
variable {s:S.menu} {X Y:S.tape.Cut} {f:D.R}
variable {d w w' r:ℝ} {u:FinPlace D.K}
namespace Show
variable (h:S.Show)
variable {t z:ℝ}
omit [TapeTheory] in
private lemma tariff (D:Script) (w m:ℝ) :
  (∑ _:D.Br,w*(m/D.g))=w*m:=by
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,D.card_br]
 field_simp [D.g_pos.ne']
private lemma total (hx:S.tape.Small X) (l:List S.menu) :
    (∑ σ,(l.map (λs=>len ((S.slot s).branch σ (S.pic s X)))).sum) =
      (l.map (λs=>len (S.pic s X))).sum:=by
  induction l with
  | nil=>simp
  | cons s l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    rw [← (S.split_pic s hx.adm).len,ih]
section
variable (hx:S.tape.Small X) (hy:S.tape.Small Y)
variable (bound:∀ s,len (S.pic s X)+len (S.pic s Y) <= s.val.width*(len X+len Y))
include h hx hy bound
private lemma exact_price (hu:D.Separates u) (ht:0<t) (σ) :
  Menu.Exact t (λs=>len ((S.slot s).branch σ (S.pic s X)))
   (len X/D.g) (Real.log u.1.val):=by
 intro x l hl
 have width:=hl.width
 rw [add_sub_cancel_left] at width
 rw [Menu.Path,Real.exp_add,Real.exp_log (by exact_mod_cast u.1.prop.pos)] at hl
 let w:=t*Real.log u.1.val
 have low {Z} (hz:S.tape.Small Z) (τ) (_:τ∈Finset.univ) :
   w*(len Z/D.g)<=(l.map (λs=>len ((S.slot s).branch τ (S.pic s Z)))).sum :=
  h.period hu τ (Real.exp_pos x) ht hl hz
 symm
 refine (Finset.sum_eq_sum_iff_of_le (low hx)).mp
  (le_antisymm (Finset.sum_le_sum (low hx)) ?_) σ (Finset.mem_univ _)
 have k:=Finset.sum_le_sum (low hy)
 rw [tariff,total hx]
 rw [tariff,total hy] at k
 apply le_of_add_le_add_right (a:=w*len Y)
 refine (add_le_add le_rfl k).trans ?_
 change _=w at width
 rw [← List.sum_map_add, <- mul_add, <- width, <- List.sum_map_mul_right]
 exact List.sum_le_sum (λs _=>bound s)
private lemma uniform (s σ) :
   len ((S.slot s).branch σ (S.pic s X))=s.val.width*(len X/D.g):=by
 refine Menu.lock h.all s (λs=>len ((S.slot s).branch σ (S.pic s X)))
   (λ _=>Cut.len_nonneg _) ?_ _ ?_
 · intro s
   exact (len_mono le_top).trans_eq ((Obj.len_top _).trans (S.slot_vol s))
 · intro n
   obtain ⟨u,hu,hn⟩:=D.exists_separates n
   exact ⟨u.1,hn,h.exact_price hx hy bound hu s.val.t_pos σ⟩
private lemma len_pic_pair (s) :
  len (S.pic s X)=s.val.width*len X:=by
 rw [(S.split_pic s hx.adm).len, <- tariff D]
 exact Finset.sum_congr rfl (λσ _=>h.uniform hx hy bound s σ)
lemma frugal_pair:S.Frugal S.tape X/\S.Frugal S.tape Y:=by
 refine ⟨⟨hx,λs=>(h.len_pic_pair hx hy bound s).le⟩,
  hy,λs=>(h.len_pic_pair hy hx ?_ s).le⟩
 intro z
 rw [add_comm,add_comm (len Y)]
 exact bound z
end
private lemma twice (hx:S.Frugal S.tape X) (s) :
  len (S.pic s X)+len (S.pic s X) <= s.val.width*(len X+len X):=by
 rw [mul_add]
 exact add_le_add (hx.2 s) (hx.2 s)
include h
lemma len_branch (hx:S.Frugal S.tape X) (s σ) :
  len ((S.slot s).branch σ (S.pic s X))=s.val.width*(len X/D.g) :=
 h.uniform hx.1 hx.1 (twice hx) s σ
lemma len_pic (hx:S.Frugal S.tape X) (s) :
  len (S.pic s X)=s.val.width*len X :=
 h.len_pic_pair hx.1 hx.1 (twice hx) s
end Show
end OAI.NumberTheory.RFS.Square
end
section
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
def ghost {I:Type} (s:Stamp):A.Land I :=
 λc=>lanes I (c.room s).ghost
def berth {I:Type} (s:Stamp) (a:Gauge):A.Land I :=
 λc=>lanes I ((c.room s).berth a)
end Atlas
end
def Mode.tare (a:Mode):Mode:=Lift.map (λx:Gauge=>{ shape:=x.shape,shift:=0 }) a
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
def ghost (s:Slot):z.soil p:=(by refine (imLand (adLand (z.landAxis p z.L) s) _).pick ?_;exact (λρ=>Atlas.ghost (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.2))
def berth (s:Slot) (a:Mode):z.soil p:=(by refine (imLand (adLand (adLand (z.landAxis p z.L) s) a) _).pick ?_;exact (λρ=>Atlas.berth (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2))
abbrev plain (s:Slot):z.soil p:=z.berth s .canon
abbrev BerthAxis:=(_:Rod.InkHub)×Type
lemma ghostVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {s:Slot} {S:∀ t:Γ,Stamp}
   (hg: Model D (z.landSpace p).e g)
   (hI: Val D z.L (a:=λ _=>Type) i)
   (hs: Val D s (a:=λt=>Stamp) S)
  : Val D (z.ghost (p:=p) s) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
      (λt=>(Rod.InkChart (g t)).ghost (I:=i t) (S t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hI
   · exact hs
 all_goals rfl
lemma berthVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {i:Γ->Type}
   {s:Slot} {S:∀ t:Γ,Stamp}
   {a:Mode} {A:∀ t:Γ,Gauge}
   (hg: Model D (z.landSpace p).e g)
   (hI: Val D z.L (a:=λ _=>Type) i)
   (hs: Val D s (a:=λt=>Stamp) S)
   (ha: Val D a (a:=λt=>Gauge) A)
  : Val D (z.berth (p:=p) s a) (a:=λt=>(Rod.InkChart (g t)).Land (i t))
       (λt=>(Rod.InkChart (g t)).berth (I:=i t) (S t) (A t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · apply pushV
       · exact hg
       · exact hI
     · exact hs
   · exact ha
 all_goals rfl
lemma litVal {Γ:Type*} {D:Context Γ} {g:Γ->Rod.InkHub} {c:z.Cell p} {k:∀ t,Rod.InkCell (g t)}
   {s:Slot} {S:Γ->Stamp}
   (hg: Model D (z.landSpace p).e g)
   (hc: Val D c (a:=λt=>Rod.InkCell (g t)) k)
   (hs: Val D s (a:=λ _=>Stamp) S) :
   Pin21.Rel D (c.Lit s) (λt=>(k t).Lit (S t)):=by
 apply Rod.inkPropD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hc
   · exact hs
 all_goals rfl
private abbrev Ftghostwind0:=(_:BerthAxis)×Stamp
private abbrev Ftghostwind1:=(a:Ftghostwind0)×Wind.WindLift a.1.1
lemma ghost_wind (s) (u:z.Wind p):(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow u (z.ghost s))=z.ghost s:=by
 let D:Context Ftghostwind1:=adLand (adLand (z.landAxis p z.L) s) u
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have hu: Val D u (a:=λt=>Wind.WindLift t.1.1.1) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,eqV (Rod.inkValSend hg hi hi (Wind.inkPen hg hi hu) (z.ghostVal hg hi hs)) (z.ghostVal hg hi hs)⟩ ?_
 rintro ⟨⟨_,s⟩,u⟩
 funext c;simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,Cabin.ghost_shift]
private abbrev Ftghostmono0:=(_:BerthAxis)×Stamp
private abbrev Ftghostmono1:=(_:Ftghostmono0)×Stamp
lemma ghost_mono {s t} (l:t <= s):z.ghost (p:=p) s<=z.ghost t:=by
 let D:Context Ftghostmono1:=adLand (adLand (z.landAxis p z.L) s) t
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.2):=here
 revert l
 refine Claim.use (C:=D) ⟨_,impV (leAt ht hs) (Rod.inkLE hg hi (z.ghostVal hg hi hs) (z.ghostVal hg hi ht))⟩ ?_
 rintro ⟨⟨_,s⟩,t⟩ l
 intro c;exact lanes_mono _ (c.room_part l).ghost
private abbrev GhostInput:=(t:(_:BerthAxis)×Stamp)×Rod.InkCell t.1.1
private abbrev GhostYarn:=(t:GhostInput)×t.2.Vec t.1.1.2
lemma ghost_all {s} {c:z.Cell p} (h:¬ c.Lit s) (x:z.yarn c):(Land.Holds (z.ghost s) x):=by
 let D:Context GhostYarn:=adLand (adLand (adLand (z.landAxis p z.L) s) c) x
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1) :=
  modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=prev here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have hc: Val D c (a:=λt=>Rod.InkCell t.1.1.1.1) (λt=>t.1.2):=here1
 have hx: Val D x (a:=λt=>t.1.2.Vec t.1.1.1.2) (λt=>t.2):=here
 revert h
 refine Claim.use (C:=D) ⟨_,impV (negV (z.litVal hg hc hs))
  (Rod.inkHolds hg hi hc (z.ghostVal hg hi hs) hx)⟩ ?_
 rintro ⟨⟨⟨_,s⟩,c⟩,x⟩ h
 change x∈lanes _ (c.room s).ghost
 rw [(c.room s).ghost_off (Atlas.Chip.room_off h)]
 exact mem_lanes.mpr (λ _=>Submodule.mem_top)
lemma ghost_off {s} {c:z.Cell p} (h:¬ c.Lit s) (K):(OAI.NumberTheory.RankCircuits.Square.Params.pointLe c K (z.ghost s)):=by
 exact (point_mem c).mpr (λx _=>z.ghost_all h x)
private abbrev Ftghostsends0:=(a:BerthAxis)×(Rod.InkChart a.1).Rod a.2 a.2
private abbrev Ftghostsends1:=(_:Ftghostsends0)×Stamp
lemma ghost_sends (r:z.Pen p) (s):r.Sends (z.ghost s) (z.ghost s):=by
 rw [←Rod.pull_iff]
 let D:Context Ftghostsends1:=adLand (adLand (z.landAxis p z.L) r) s
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hr: Val D r (a:=λt=>(Rod.InkChart t.1.1.1).Rod t.1.1.2 t.1.1.2) (λt=>t.1.2):=here1
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi (z.ghostVal hg hi hs) (Rod.inkValPull hg hi hi hr (z.ghostVal hg hi hs))⟩ ?_
 rintro ⟨⟨_,r⟩,s⟩
 intro c x hx
 change r c x∈lanes _ (c.room s).ghost
 let a:=(c.room s).code
 have:∃ y,x=a•y:=by
  have d (i):c.P.ι a ∣ x i:=Ideal.mem_span_singleton.mp (mem_lanes.mp hx i)
  choose y e using d
  exact ⟨y,funext (λi=>(e i).trans (Algebra.smul_def a _).symm)⟩
 obtain ⟨y,rfl⟩:=this
 rw [map_smul]
 exact mem_lanes.mpr (λi=>Ideal.mem_span_singleton.mpr ⟨(r c y) i,Algebra.smul_def a _⟩)
private abbrev Ftghostle0:=(_:BerthAxis)×Stamp
private abbrev Ftghostle1:=(_:Ftghostle0)×Gauge
lemma ghost_le (s a):z.ghost (p:=p) s<=z.berth s a:=by
 let D:Context Ftghostle1:=adLand (adLand (z.landAxis p z.L) s) a
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi (z.ghostVal hg hi hs) (z.berthVal hg hi hs ha)⟩ ?_
 rintro ⟨⟨_,s⟩,a⟩
 intro c;exact lanes_mono _ ((c.room s).on_berth a)
private abbrev Ftberthpad0:=(_:BerthAxis)×Stamp
private abbrev Ftberthpad1:=(_:Ftberthpad0)×Stamp
private abbrev Ftberthpad2:=(_:Ftberthpad1)×Gauge
lemma berth_pad {s t} (l:t <= s) (a) :
  z.berth s a⊔z.ghost t=z.berth (p:=p) t a:=by
 let D:Context Ftberthpad2:=adLand (adLand (adLand (z.landAxis p z.L) s) t) a
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=(prev here2)
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have ht: Val D t (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.2):=here
 revert l
 refine Claim.use (C:=D) ⟨_,impV (leAt ht hs) (eqV (z.landSupVal hg hi (z.berthVal hg hi hs ha) (z.ghostVal hg hi ht)) (z.berthVal hg hi ht ha))⟩ ?_
 rintro ⟨⟨⟨_,s⟩,t⟩,a⟩ l
 funext c;simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,(c.room_part l).berth]
lemma berth_mono {s t} (l:t <= s) (a) :
  z.berth (p:=p) s a<=z.berth t a :=
 le_sup_left.trans_eq (z.berth_pad l a)
private abbrev Ftplaineq0:=(_:BerthAxis)×Stamp
lemma plain_eq (s):z.plain (p:=p) s=z.earth⊔z.ghost s:=by
 let D:Context Ftplaineq0:=adLand (z.landAxis p z.L) s
 have hg: Model D (z.landSpace p).e (λt=>t.1.1):=(modelStepLand (modelStepLand selfModelLand))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.2):=here1
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,eqV (z.berthVal hg hi hs (constV (x:=(⟨0,0⟩:Gauge)))) (z.landSupVal hg hi (z.earthVal hg hi) (z.ghostVal hg hi hs))⟩ ?_
 rintro ⟨_,s⟩
 funext c;simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero];rfl
private abbrev Ftberthtwist0:=(_:BerthAxis)×Stamp
private abbrev Ftberthtwist1:=(_:Ftberthtwist0)×Gauge
private abbrev Ftberthtwist2:=(_:Ftberthtwist1)×ℤ
lemma berth_twist (s a e) :
  z.berth s (a.twist e)=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast e) (z.berth (p:=p) s a)):=by
 let D:Context Ftberthtwist2:=adLand (adLand (adLand (z.landAxis p z.L) s) a) e
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=(prev here2)
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.1.2):=here1
 have he: Val D e (a:=λ _=>ℤ) (λt=>t.2):=here
 refine Claim.use (C:=D) ⟨_,eqV (z.berthVal hg hi hs (mapV₂ (u:=Mode.shiftGauge) ha he)) (Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.ballastVal hg he)) (z.berthVal hg hi hs ha))⟩ ?_
 rintro ⟨⟨⟨_,s⟩,a⟩,e⟩
 funext c;simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero];exact congrArg (lanes _) ((c.room s).berth_twist a e)
private abbrev Ftjiboffberth0:=(_:BerthAxis)×Nat.Primes
private abbrev Ftjiboffberth1:=(_:Ftjiboffberth0)×Stamp
private abbrev Ftjiboffberth2:=(_:Ftjiboffberth1)×Gauge
private abbrev Ftjiboffberth3:=(_:Ftjiboffberth2)×ℤ
lemma jib_off_berth {q} (h:q≠p) (s a e) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.jib q e) (z.berth s a))=z.berth (p:=p) s a:=by
 let D:Context Ftjiboffberth3:=adLand (adLand (adLand (adLand (z.landAxis p z.L) q) s) a) e
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand)))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.1.2):=(prev (prev here2))
 have hq: Val D q (a:=λt=>Nat.Primes) (λt=>t.1.1.1.2):=(prev here2)
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.1.2):=here1
 have he: Val D e (a:=λ _=>ℤ) (λt=>t.2):=here
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.1.1.1.2):=(prev (prev (prev (prev (prev (prev here2))))))
 revert h
 refine Claim.use (C:=D) ⟨_,impV (negV (eqV hq hp)) (eqV (Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.jibVal hg hq he)) (z.berthVal hg hi hs ha)) (z.berthVal hg hi hs ha))⟩ ?_
 rintro ⟨⟨⟨⟨_,q⟩,s⟩,a⟩,e⟩ h
 funext c;simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,mast_off _ h]
lemma berth_tare (s a) :
  z.berth (p:=p) s a=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast a.shift) (z.berth s a.tare)):=by
 rw [← berth_twist,show a.tare.twist a.shift=a by (refine (askMass (adLand start a) _).use ?_;rintro ⟨_,a⟩);simp [Mode.shiftGauge]]
private abbrev Ftberthshape0:=(_:BerthAxis)×Gauge
private abbrev Ftberthshape1:=(_:Ftberthshape0)×Gauge
private abbrev Ftberthshape2:=(_:Ftberthshape1)×Stamp
lemma berth_shape {a b:Mode} (h:a.shape<=b.shape) (l:b.shift<=a.shift) (s) :
  z.berth (p:=p) s a<=z.berth s b:=by
 rw [z.berth_tare s a,z.berth_tare s b]
 refine (z.ballast_anti l _).trans ((z.ballast b.shift).mono ?_)
 let D:Context Ftberthshape2:=adLand (adLand (adLand (z.landAxis p z.L) a) b) s
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=(prev here2)
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.1.1.2):=here2
 have hb: Val D b (a:=λ _=>Gauge) (λt=>t.1.2):=here1
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.2):=here
 revert h
 refine Claim.use (C:=D) ⟨_,impV (leAt (mapV (u:=Gauge.shape) ha) (mapV (u:=Gauge.shape) hb)) (Rod.inkLE hg hi (z.berthVal hg hi hs (mapV (u:=λx:Gauge=>(⟨x.shape,0⟩:Gauge)) ha)) (z.berthVal hg hi hs (mapV (u:=λx:Gauge=>(⟨x.shape,0⟩:Gauge)) hb)))⟩ ?_
 rintro ⟨⟨⟨_,a⟩,b⟩,s⟩ h
 intro c;apply lanes_mono;simp only [Cabin.berth_zero];exact (c.room s).rack_mono h
private abbrev Ftsep0:=(_:BerthAxis)×Stamp
lemma berth_sep (s) :
   z.berth (p:=p) s (Mode.sep.twist (z.sepBill s p))<=z.berth s .canon:=by
 rw [berth_twist]
 let D:Context Ftsep0:=adLand (z.landAxis p z.L) s
 have hg: Model D (z.landSpace p).e (λt=>t.1.1):=(modelStepLand (modelStepLand selfModelLand))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.2):=here1
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.2):=here
 have hn: Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.2):=prev (prev here2)
 have hm:=mapV₂ (u:=Stamp.m) hs hn
 have hp: Val D p (a:=λ _=>Nat.Primes) (λt=>t.1.1.1.1.1.2):=prev (prev (prev here2))
 have hk: Val D z.k (a:=λ _=>StationField) (λt=>t.1.1.1.1.1.1.2):=prev (prev (prev (prev here2)))
 have htwo: Val D (2:fixed ℕ) (a:=λ _=>ℕ) (λ _=>2):=constV
 have hsBill: Val D (z.sepBill s p) (a:=λ _=>ℕ)
     (λt=>2*t.2.m t.1.1.1.1.2*clearance t.1.1.1.1.1.1.2.K t.1.1.1.1.1.2):=by
   refine mapV₂ (u:=λx y:ℕ=>x*y) (mapV₂ (u:=λx y:ℕ=>x*y) htwo hm) ?_
   apply dataD
   · apply pushV
     · apply pushV
       · exact emptyV
       · exact hk
     · exact hp
   all_goals rfl
 have hB:=z.ballastVal hg (mapV (u:=λx:ℕ=>(x:ℤ)) hsBill)
 have hX:=z.berthVal hg hi hs (constV (x:=(⟨1,0⟩:Gauge)))
 have hY:=z.berthVal hg hi hs (constV (x:=(⟨0,0⟩:Gauge)))
 have hT:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hB) hX
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi hT hY⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,L⟩,s⟩
 intro c
 simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,zpow_natCast]
 apply lanes_mono
 by_cases h:c.Lit s
 · change (OAI.NumberTheory.RankCircuits.WPrism.move (c.P.pp^(2*s.m n*clearance fld.K p)) (c.room s).sep)<=(c.room s).lat
   rw [← Atlas.Chip.room_on h]
   exact c.P.conduct ..
 · rw [(c.room s).top_off (Atlas.Chip.room_off h) ((c.room s).on 0)]
   exact le_top
private abbrev Ftratio0:=(_:BerthAxis)×Stamp
lemma berth_ratio (s) :
   z.berth (p:=p) s (Mode.ratio.twist (z.ratioBill s))<=z.berth s .sep:=by
 rw [berth_twist]
 let D:Context Ftratio0:=adLand (z.landAxis p z.L) s
 have hg: Model D (z.landSpace p).e (λt=>t.1.1):=(modelStepLand (modelStepLand selfModelLand))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.2):=here1
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.2):=here
 have hn: Val D z.n (a:=λ _=>ℕ) (λt=>t.1.1.1.1.2):=prev (prev here2)
 have hm:=mapV₂ (u:=Stamp.m) hs hn
 have hsBill:=hm
 have hB:=z.ballastVal hg (mapV (u:=λx:ℕ=>(x:ℤ)) hsBill)
 have hX:=z.berthVal hg hi hs (constV (x:=(⟨2,0⟩:Gauge)))
 have hY:=z.berthVal hg hi hs (constV (x:=(⟨1,0⟩:Gauge)))
 have hT:=Rod.inkValSend hg hi hi (Wind.inkPen hg hi hB) hX
 refine Claim.use (C:=D) ⟨_,Rod.inkLE hg hi hT hY⟩ ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,fld⟩,p⟩,n⟩,bar⟩,maps⟩,L⟩,s⟩
 intro c
 simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero,zpow_natCast]
 apply lanes_mono
 by_cases h:c.Lit s
 · rw [← Atlas.Chip.room_on h];exact c.P.ratio_clear ..
 · rw [(c.room s).top_off (Atlas.Chip.room_off h) ((c.room s).on 1)]
   exact le_top
def fullBill (s:Slot) (p:HPrime):(fixed ℤ) :=
 (z.sepBill s p:(fixed ℤ))+z.ratioBill s
lemma fullBill_ratio (s) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast (z.fullBill s p)) (z.berth (p:=p) s .ratio))<=z.plain s:=by
 rw [fullBill,ballast_add,Wind.mul,← berth_twist]
 refine ((z.ballast _).mono (z.berth_ratio s)).trans ?_
 rw [← berth_twist];exact z.berth_sep s
lemma berth_low (s) (a:Mode) :
  (OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast a.shift) (z.plain s))<=z.berth (p:=p) s a:=by
 rw [plain,← berth_twist]
 exact z.berth_shape (by simpa using a.shape_min) (by simp) s
lemma berth_high (s) (a:Mode) :
   z.berth (p:=p) s a<=(OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.ballast (a.shift - z.fullBill s p)) (z.plain s)):=by
 refine le_trans (z.berth_shape (b:=Mode.ratio.twist a.shift) (by simpa using a.shape_max)
   (by simp) s) ?_
 rw [berth_twist,Wind.le_right,←Wind.mul,←ballast_neg,←ballast_add,
   neg_sub,sub_add_cancel]
 exact z.fullBill_ratio s
end Params
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
 {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
lemma gap_lanes (I:Type) [Finite I] (X Y:P.Lattice) :
  P.gap (lanes I X) (lanes I Y)=Nat.card I*P.gap X Y:=by
 rw [gap,gap,P.len_lanes,P.len_lanes,mul_sub]
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
private abbrev Ftlinkroom0:=(_:BerthAxis)×Stamp
private abbrev Ftlinkroom1:=(_:Ftlinkroom0)×Gauge
lemma link_room (s a):z.Link (z.plain (p:=p) s) (z.berth s a):=by
 let D:Context Ftlinkroom1:=adLand (adLand (z.landAxis p z.L) s) a
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1):=(modelStepLand (modelStepLand (modelStepLand selfModelLand)))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.2):=here2
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.2):=here1
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.2):=here
 have fin:=z.finite.out
 revert fin
 refine Claim.use (C:=D) ⟨_,impV (finiteAt hi) (linkVal hg hi (z.berthVal hg hi hs (constV (x:=(⟨0,0⟩:Gauge)))) (z.berthVal hg hi hs ha))⟩ ?_
 rintro ⟨⟨_,s⟩,a⟩ fin
 letI:=fin
 intro c;simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero]
 exact ((c.room s).link a).lanes _
lemma link_berth (s a b):z.Link (z.berth (p:=p) s a) (z.berth s b) :=
 (z.link_room s a).symm.trans (z.link_room s b)
private abbrev Ftlinkgust0:=(_:BerthAxis)×Stamp
private abbrev Ftlinkgust1:=(_:Ftlinkgust0)×Gauge
private abbrev Ftlinkgust2:=(a:Ftlinkgust1)×(Rod.InkCell a.1.1.1->ℕ)
lemma link_gust (s a) (d:z.Pulse p) :
  z.Link ((OAI.NumberTheory.RankCircuits.Square.Params.Wind.blow (z.gust d) (z.berth s a))) (z.berth s a):=by
 let D:Context Ftlinkgust2:=adLand (adLand (adLand (z.landAxis p z.L) s) a) d
 have hg: Model D (z.landSpace p).e (λt=>t.1.1.1.1):=(modelStepLand (modelStepLand (modelStepLand (modelStepLand selfModelLand))))
 have hi: Val D z.L (a:=λ _=>Type) (λt=>t.1.1.1.2):=(prev here2)
 have hs: Val D s (a:=λ _=>Stamp) (λt=>t.1.1.2):=here2
 have ha: Val D a (a:=λ _=>Gauge) (λt=>t.1.2):=here1
 have hd: Val D d (a:=λt=>(Rod.InkCell t.1.1.1.1->ℕ)) (λt=>t.2):=here
 have fin:=z.finite.out
 revert fin
 refine Claim.use (C:=D) ⟨_,impV (finiteAt hi) (linkVal hg hi (Rod.inkValSend hg hi hi (Wind.inkPen hg hi (z.gustVal hg hd)) (z.berthVal hg hi hs ha)) (z.berthVal hg hi hs ha))⟩ ?_
 rintro ⟨⟨⟨_,s⟩,a⟩,d⟩ fin
 letI:=fin
 intro c;simp only [Atlas.earth,Atlas.ghost,Atlas.berth,Atlas.Rod.send,Atlas.Wind.pen,Atlas.gust,Atlas.jib,Atlas.ballast,Pi.sup_apply,Pi.inf_apply,lanes_shift,lanes_sup,lanes_inf,Cabin.berth_zero]
 exact (((c.room s).fee_U.of_link ((c.room s).link a)).pow _).1.lanes _
section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
universe u
variable {Γ:Type u}
lemma axisAreaVal {g:Γ->Rod.InkHub} {i:Γ->Type} {D:Context Γ}
  (hk: Val D z.k (a:=λ _=>StationField) (λt=>FieldAt (g t)))
  (hn: Val D z.n (a:=λ _=>ℕ) (λt=>(g t).1.1.2))
  (hi: Val D z.L (a:=λ _=>Type) i) :
  Val D z.area (a:=λ _=>ℝ)
    (λt=>(Module.finrank ℚ (FieldAt (g t)).K:ℝ)*Nat.card (i t)*(g t).1.1.2*(g t).1.1.2):=by
 have hc: Val D (hcard z.L) (a:=λ _=>ℕ) (λt=>Nat.card (i t)):=by
  apply dataD
  · apply pushV
    · exact emptyV
    · exact hi
  all_goals rfl
 have hd:=mapV (u:=λk:StationField=>(Module.finrank ℚ k.K:ℝ)) hk
 have ha:=mapV (u:=λn:ℕ=>(n:ℝ)) hn
 have hb:=mapV (u:=λn:ℕ=>(n:ℝ)) hc
 exact mapV₂ (u:=λx y:ℝ=>x*y)
  (mapV₂ (u:=λx y:ℝ=>x*y) (mapV₂ (u:=λx y:ℝ=>x*y) hd hb) ha) ha
variable {g:Γ->Rod.InkHub} {D:Context Γ}
 {c:z.Cell p} {k:∀ t,Rod.InkCell (g t)} {s:Slot} {S:Γ->Stamp}
lemma cellFreqVal (hg: Model D (z.landSpace p).e g)
   (hc: Val D c (a:=λt=>Rod.InkCell (g t)) k) :
   Val D c.freq (a:=λ _=>ℝ) (λt=>(k t).cell.b):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hc
 all_goals rfl
lemma cellTickVal (hg: Model D (z.landSpace p).e g)
   (hc: Val D c (a:=λt=>Rod.InkCell (g t)) k) :
   Val D c.tick (a:=λ _=>ℝ) (λt=>(k t).P.μ):=by
 apply dataD
 · apply pushV
   · exact hg
   · exact hc
 all_goals rfl
lemma cellPitchVal (hg: Model D (z.landSpace p).e g)
   (hc: Val D c (a:=λt=>Rod.InkCell (g t)) k)
   (hs: Val D s (a:=λ _=>Stamp) S) :
   Val D (c.pitch s) (a:=λ _=>ℝ) (λt=>(k t).freq (S t)):=by
 apply dataD
 · apply pushV
   · apply pushV
     · exact hg
     · exact hc
   · exact hs
 all_goals rfl
end
end Params
end Square
end RankCircuits
end NumberTheory
end OAI
end
end
