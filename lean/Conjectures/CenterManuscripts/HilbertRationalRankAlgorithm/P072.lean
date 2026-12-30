import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Rectangle_TensorLift
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P071
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
lemma FinSum.Valid.current {S:FinSum D} {B} (H:S.Valid B):S.Current S.Good S.view B :=
  ⟨S.tie.toCore,H.active,H.good⟩
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} [TapeTheory]
namespace FinSum.Bin
variable {S:FinSum D} (b:S.Bin)
lemma mass_nonneg:0≤b.mass:=sub_nonneg.mpr (len_mono b.le)
@[simp] theorem wt_lo:b.wt b.lo=0:=sub_self _
lemma fine_low:b.Fine b.lo:=⟨le_rfl,b.le,b.fine_lo⟩
lemma fine_high:b.Fine b.hi:=⟨b.le,le_rfl,b.fine_hi⟩
@[simp] theorem valid_nil:b.Valid []:=⟨History.at_nil _,History.on_nil _⟩
variable {b} {X Y:S.tape.Cut} {B:S.tape.Hist} {m:Move D.K S.tape.Cut}
lemma Fine.good (h:b.Fine X):b.Good X:=⟨h.lo,h.hi,h.cut.good⟩
variable (b) in
lemma good_lo:b.Good b.lo:=b.fine_low.good
variable (b) in
lemma good_hi:b.Good b.hi:=b.fine_high.good
lemma Good.wt_nonneg (h:b.Good X):0≤b.wt X :=
  sub_nonneg.mpr (len_mono h.lo)
lemma Good.wt_le (h:b.Good X):b.wt X≤b.mass :=
  sub_le_sub (len_mono h.hi) le_rfl
lemma Good.inf (h:b.Good X) (k:b.Good Y):b.Good (X⊓Y) :=
  ⟨le_inf h.lo k.lo,inf_le_left.trans h.hi,h.cut.inf k.cut⟩
lemma Good.sup (h:b.Good X) (k:b.Good Y):b.Good (X⊔Y) :=
  ⟨h.lo.trans le_sup_left,sup_le h.hi k.hi,h.cut.sup k.cut⟩
lemma Fine.inf (h:b.Fine X) (k:b.Fine Y):b.Fine (X⊓Y) :=
  ⟨le_inf h.lo k.lo,inf_le_left.trans h.hi,h.cut.inf k.cut⟩
lemma Fine.sup (h:b.Fine X) (k:b.Fine Y):b.Fine (X⊔Y) :=
  ⟨h.lo.trans le_sup_left,sup_le h.hi k.hi,h.cut.sup k.cut⟩
namespace Valid
lemma cons (k:b.Valid B) (hm:b.Fine m.X) (ha:Unram D.K m.v.1) :
    b.Valid (m :: B) :=
  ⟨k.active.cons ha,k.fine.cons hm⟩
lemma head (k:b.Valid (m :: B)):b.Fine m.X:=k.fine.head
lemma tail (k:b.Valid (m :: B)):b.Valid B:=⟨k.active.tail,k.fine.tail⟩
lemma append (k:b.Valid B):S.Valid (B ++ b.H) :=
  ⟨(History.at_append ..).mpr ⟨k.active,b.valid.active⟩,
   (History.on_append ..).mpr ⟨k.fine.imp fun _=>Fine.cut,b.valid.fine⟩⟩
end Valid
end FinSum.Bin
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Model
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script} [TapeTheory] [FlagTheory.{1}]
    (S:Model D) (e:ℕ ↪ ℕ)
structure Grading where
  out:Bool→FinSum D
  wt:Bool→ℝ
  pos (i):0<wt i
  sum_one : ∑ i,wt i=1
  g (i:Bool):S.states→(out i).states
  mono (i):Monotone (g i)
  top (i):g i ⊤ = ⊤
  len_eq (a) : ∑ i,wt i*len (g i a)=len a
  gate (i k a):g i (S.motion (Gate.rename e k) a)=(out i).motion k (g i a)
  cheap (i) {a} (ha:S.meter.Level (Set.range e) a):(out i).Cheap (g i a)
  len_level (i) {a} (ha:S.meter.Level (Set.range e) a) :
    len (g i a)=len a
  cover (i) {a b} (ha:S.meter.Level (Set.range e) a)
      (hb:S.meter.Level (Set.range e) b) (c:IsCompl a b) :
    g i a⊔g i b = ⊤
namespace Grading
variable {S e} (f:S.Grading e)
def weights (i:Bool):{r:ℝ // 0<r}:=⟨f.wt i,f.pos i⟩
abbrev L:=WProd (fun i=>(f.out i).states) f.weights
abbrev X:=F f.L
def both (a:S.states):f.L:=WProd.mk fun i=>f.g i a
lemma grade:Grade 1 f.both where
  nonneg:=zero_le_one
  top:=WProd.ext f.top
  mono _ _ h i:=f.mono i h
  len_eq a:=(f.len_eq a).trans (one_mul _).symm
lemma g_push (i):Push (f.wt i)⁻¹ (f.g i):=by
  rw [← mul_one (f.wt i)⁻¹]
  exact (WProd.push_eval i).comp f.grade.toPush
def G (i):S.State→(f.out i).State:=pushF (f.g i)
lemma cut_G (i x t):cut (f.G i x) t=f.g i (cut x t):=(f.g_push i).cut_push ..
lemma G_indic (i a):f.G i (indic a)=indic (f.g i a):=(f.g_push i).push_ind _
lemma continuous_G (i):Continuous (f.G i):=(f.g_push i).continuous_push
def allG:S.State→f.X:=pushF f.both
lemma cut_allG (x t):cut (f.allG x) t=f.both (cut x t) :=
  f.grade.toPush.cut_push ..
lemma get_allG (x i):WProd.get (f.allG x) i=f.G i x:=by
  exact cut_ext fun t=>by rw [WProd.cut_get,cut_allG,cut_G];rfl
lemma continuous_allG:Continuous f.allG:=f.grade.toPush.continuous_push
lemma len_allG (x):len (f.allG x)=len x :=
  (f.grade.len_push x).trans (one_mul _)
lemma size_allG (x):size (f.allG x)=size x :=
  (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
    ((f.grade.size_push_sq x).trans (one_mul _))
lemma le_pair (x y):pair x y≤pair (f.allG x) (f.allG y) :=
  (one_mul _).symm.trans_le (f.grade.le_pair_push x y)
lemma len_G (x) : ∑ i,f.wt i*len (f.G i x)=len x:=by
  have h:=WProd.len_get (f.allG x)
  simp_rw [get_allG,len_allG] at h
  exact h.symm
lemma size_G (x) : ∑ i,f.wt i*size (f.G i x)^2=size x^2:=by
  have h:=WProd.size_sq_get (f.allG x)
  simp_rw [get_allG,size_allG] at h
  exact h.symm
lemma law_level (i) {x} (hx:∀ t,S.meter.Level (Set.range e) (cut x t)) :
    displ 0 (f.G i x)=displ 0 x:=by
  have h (t):len (cut (f.G i x) t)=1*len (cut x t):=by
    rw [cut_G,one_mul]
    exact f.len_level i (hx t)
  simpa using marginal_scale zero_le_one h
lemma G_act (i k x):f.G i ((S.meter.rename e).act k x) =
    gateAct (f.out i).motion k (f.G i x):=by
  change f.G i (gateAct S.meter.action _ x)=_
  rw [S.action]
  exact (f.g_push i).push_gateAct (f.gate i k) x
private lemma both_inf {a b} (ha:S.meter.Level (Set.range e) a)
    (hb:S.meter.Level (Set.range e) b) (c:IsCompl a b) :
    f.both a⊓f.both b = ⊥ := by
  have top:f.both a⊔f.both b=f.both ⊤ := by
    rw [f.grade.top]
    exact WProd.ext fun i=>f.cover i ha hb c
  apply len_eq_zero.mp
  have h:=len_val (f.both a) (f.both b)
  rw [top,f.grade.len_eq,f.grade.len_eq,f.grade.len_eq, ← mul_add, ← len_val,
    c.inf_eq_bot,c.sup_eq_top,len_bot,zero_add] at h
  exact (add_eq_right.mp h)
lemma preserves_opp {x y} (hx:S.meter.Ch (Set.range e) x)
    (hy:S.meter.Ch (Set.range e) y) (h:cadd x y=0) :
    cadd (f.allG x) (f.allG y)=0:=by
  by_cases hx0:x=0
  · subst x
    simp [show f.allG 0=0 from f.grade.toPush.push_zero,show y=0 by simpa using h]
  refine eq_of_len_eq ?_ (by rw [len_cadd,len_allG,len_allG, ← len_cadd,h,len_zero,len_zero])
  rw [le_iff_cut]
  intro t;rw [cut_zero]
  split
  · exact le_top
  next ht =>
    rw [cut_cadd]
    refine iInf₂_le_of_le 0 (not_le.mp ht) (iSup_le fun s => ?_)
    rw [cut_allG,cut_allG,zero_sub]
    exact (f.both_inf (hx.level _) (hy.level _) (isCompl_cut h (hx.displ_singleton hx0 s))).le
variable (S e) in
lemma ch_renamed_dial (a):S.meter.Ch (Set.range e) (((S.meter.rename e)).dial a) :=
  ⟨_,(Chamber.mk 1 a).rename_range e,(S.meter.eval_rename e _).symm.trans (((S.meter.rename e)).eval_one a)⟩
lemma pair_dial (a b) :
    pair (f.allG (((S.meter.rename e)).dial a)) (f.allG (((S.meter.rename e)).dial b))=pair (((S.meter.rename e)).dial a) (((S.meter.rename e)).dial b):=by
  refine le_antisymm ?_ (f.le_pair ..)
  have h:=f.preserves_opp (ch_renamed_dial S e a) (ch_renamed_dial S e (-a))
    (by rw [← ((S.meter.rename e)).dial_add,add_neg_cancel,((S.meter.rename e)).dial_zero])
  have w:=pair_cadd (f.allG (((S.meter.rename e)).dial a)) (f.allG (((S.meter.rename e)).dial (-a))) (f.allG (((S.meter.rename e)).dial b))
  rw [h,pair_zero_left] at w
  have z:=((S.meter.rename e)).pair_dial_add a (-a) b
  rw [add_neg_cancel,((S.meter.rename e)).dial_zero,pair_zero_left] at z
  linarith [f.le_pair (((S.meter.rename e)).dial (-a)) (((S.meter.rename e)).dial b)]
lemma add_dial (i a b) :
    f.G i (((S.meter.rename e)).dial (a+b))=cadd (f.G i (((S.meter.rename e)).dial a)) (f.G i (((S.meter.rename e)).dial b)):=by
  rw [← get_allG, ← get_allG, ← get_allG, ← WProd.get_cadd,((S.meter.rename e)).dial_add]
  congr 2
  apply f.grade.toPush.push_cadd
  change dist (f.allG _) (f.allG _)^2=_
  rw [dist_sq_eq,dist_sq_eq,pair_dial,size_allG,size_allG,one_mul]
lemma size_dial (i a):size (f.G i (((S.meter.rename e)).dial a))^2=size (((S.meter.rename e)).dial a)^2:=by
  have h:=f.law_level i (ch_renamed_dial S e a).level
  have k:dist (0:(f.out i).State) (f.G i (((S.meter.rename e)).dial a))^2 =
      1*dist 0 (((S.meter.rename e)).dial a)^2 :=
    dist_sq_of_displ zero_le_one (by simpa)
  rwa [dist_comm,dist_comm 0,one_mul] at k
lemma dist_dial (i a b) :
    dist (f.G i (((S.meter.rename e)).dial a)) (f.G i (((S.meter.rename e)).dial b))^2 =
      rate (f.out i).State*varianceBits (a-b):=by
  conv_lhs=>rw [← sub_add_cancel a b]
  rw [add_dial,dist_cadd_right,size_dial,((S.meter.rename e)).size_dial_sq,S.rate_state,
    (f.out i).rate_state]
def model (i:Bool):Model D where
  toFinSum:=f.out i
  meter:={
    action:=(f.out i).motion
    dial a:=f.G i (((S.meter.rename e)).dial a)
    dial_zero:=by rw [((S.meter.rename e)).dial_zero];exact (f.g_push i).push_zero
    dial_dist_sq:=f.dist_dial i
    dial_law a:=by
      rw [f.law_level i (ch_renamed_dial S e a).level,((S.meter.rename e)).dial_law,S.rate_state,(f.out i).rate_state]
    pos A B g h:=by rw [← G_act,Meter.act,((S.meter.rename e)).pos A B g h]
    neg A B g h:=by rw [← G_act,Meter.act,((S.meter.rename e)).neg A B g h]
  }
  action:=rfl
  cheap_dial a t:=by
    change (f.out i).Cheap (cut (f.G i (((S.meter.rename e)).dial a)) t)
    rw [cut_G]
    exact f.cheap i ((ch_renamed_dial S e a).level t)
lemma eval_model (i c) :
    (f.model i).meter.eval c=f.G i (S.meter.eval (c.rename e)) :=
  (f.G_act i c.gate (((S.meter.rename e)).dial c.vec)).symm
end Grading
end OAI.NumberTheory.RFS.Model
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
variable {p:Stage}
variable (s:Board p)
set_option maxRecDepth 4096 in
lemma Stage.signalMin (p:Stage):1/p.N^41≤p.signal:=by
  have l:(1:ℝ)/2≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
  have c:=pow_le_pow_left₀ (by norm_num) l 3
  rw [p.signal_eq]
  have:=p.N_pos
  field_simp
  linarith only [mul_le_mul c p.Nbig (by norm_num) (pow_nonneg (by linarith only [l]:0≤Real.log 2) 3)]
set_option maxRecDepth 4096 in
lemma Stage.streakMin (p:Stage):p.coin*(1/p.N^42)≤p.streak/p.N:=by
  rw [p.streak_eq,show (42:ℕ)=41+1 from rfl,pow_succ,←div_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p.signalMin p.coin_pos.le) p.N_pos.le
set_option maxRecDepth 4096 in
lemma stake_rough : |stake (scene s) - p.coin| ≤ p.streak*p.N^2:=by
  have a:10^7/p.N^40≤1/p.N^39/2:=by
    have h:=p.NScale (by norm_num:(2*10^7:ℝ)≤2^40) (by decide:39<40)
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  apply ((value_near s).abs (b:=1/p.N^39) (one_div_pos.mpr (pow_pos p.N_pos _)).le (p.nInv _) a).trans
  rw [p.streak_eq,mul_comm _ p.coin,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p.coin_pos.le
  apply le_trans _ (mul_le_mul_of_nonneg_right p.signalMin (sq_nonneg p.N))
  have:=p.N_pos
  field_simp
  exact le_rfl
set_option maxRecDepth 4096 in
lemma stake_clear (h0:s.n .fog=0) :
    |stake (scene s) - p.coin| ≤ p.streak/p.N:=by
  have h:Close (1/p.N^57) (stake (scene s)) p.coin :=
    ((valuation s).trans ((s.near_clear h0).mul_left p.scale_pos.le)).widen (by
      linarith only [p.sN (by decide:58≤500) (by decide:0<450),
        p.NScale (by norm_num:(2:ℝ)≤2^40) (by decide:57<58)])
  exact (h.abs (b:=1/p.N^56) (one_div_pos.mpr (pow_pos p.N_pos _)).le (p.nInv _)
    (by linarith only [p.NScale (by norm_num:(2:ℝ)≤2^40) (by decide:56<57)])).trans
    (by rw [mul_comm];exact (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (pow_pos p.N_pos _) (pow_le_pow_right₀ p.N1 (by decide:42≤56))) p.coin_pos.le).trans p.streakMin)
set_option maxRecDepth 4096 in
lemma stake_mist (hf:s.n .fog=p.spec) :
    |stake (scene s) - (p.coin - p.streak*s.count)| ≤ p.streak/p.N:=by
  have e:stake (scene s) - (p.coin - p.streak*s.count) =
      (stake (scene s) - p.scale*s.price) -
      p.coin*(1 - s.price/p.unit - p.signal*s.count):=by
    unfold Stage.streak Stage.coin
    field_simp [p.unit_pos.ne']
    ring
  rw [e]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos p.coin_pos]
  apply (add_le_add ((valuation s).abs (b:=p.e.s^400) (pow_pos p.s_rule.1 _).le (p.sPow _)
    (by linarith only [p.sPay (by norm_num:(2:ℝ)≤2^40) (by decide:400<450)]))
    (mul_le_mul_of_nonneg_left (s.lead_fog hf) p.coin_pos.le)).trans
  have a:=(((valuation s).symm).coarse (p.sHalf (by decide))).2
  have b:=(coin_comp s).2
  have c:=p.sN (by decide:43≤500) (by decide:0<400)
  have u:=mul_le_mul c (by linarith only [a,b]:p.scale*s.price≤4*p.coin)
    (mul_pos p.scale_pos s.price_pos).le (one_div_pos.mpr (pow_pos p.N_pos _)).le
  apply le_trans _ p.streakMin
  linarith only [u,mul_le_mul_of_nonneg_left (p.NScale (by norm_num:(5:ℝ)≤2^40)
    (by decide:42<43)) p.coin_pos.le]
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
open scoped Classical
variable {p:Stage}
open Finset
namespace Slot
set_option maxRecDepth 4096 in
private lemma payload_formula {d} (z w:ℝ) (t:Tags) (c:Point d) :
    (Cell.payload ⟨z,t,⟨c,fun _=>w⟩⟩)=w^d/z^(d+8):=by
  simp [Cell.payload,Rect.vol]
set_option maxRecDepth 4096 in
private lemma scale (j:Layer p) {w z:ℝ} (t:Tags) (c:Point p.e.d)
    {w' z'} (hw:w=j.lift*w') (hz:z=j.lift*z') :
    j.echo*(Cell.payload ⟨z,t,⟨c,fun _=>w⟩⟩)=w'^p.e.d/z'^(p.e.d+8):=by
  have nz:j.lift≠0:=(zero_lt_one.trans_le j.lift_rule.1).ne'
  rw [payload_formula,hw,hz,j.echo_eq,mul_pow,mul_pow,pow_add]
  field_simp
private def hubLoad (p:Stage):=(p.dust*p.mesh)^p.e.d/p.e.zmin^(p.e.d+8)
private def slotLoad (x:Node p) :=
  (p.dust*x.s.B/x.s.gridN)^p.e.d/(p.e.zmin*x.s.P)^(p.e.d+8)
set_option maxRecDepth 4096 in
private lemma hub_scale (j:Layer p) :
    j.echo*j.booth.payload=hubLoad p :=
  scale j _ _ (by rw [Layer.width,Layer.W,mul_assoc]) rfl
set_option maxRecDepth 4096 in
lemma slot_scale (j:Layer p) (x:Node p) :
    j.echo*(x.s.booth j x.grid).payload=slotLoad x :=
  scale j _ _ (by rw [Shape.width,Shape.total,Layer.W,mul_assoc,mul_div_assoc])
    (by rw [Shape.level,Layer.Q,mul_assoc])
private def quota (p:Stage) :=
  (∑ _:Share p,hubLoad p) +
    ∑ _:Fin p.copies, ∑ x:Node p,slotLoad x
set_option maxRecDepth 4096 in
private lemma sum_layers (g:Layer p→ℝ) :
    (∑ x:Slot p,g x.layer*x.booth.payload) = ∑ j,g j*quota p:=by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]
  conv_lhs =>
    rhs
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_sigma]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [quota,mul_add]
  congr 1
  · change (∑ _:Fin j.echo, ∑ _:Share p,g j*j.booth.payload)=_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,hub_scale]
  · change (∑ _:Fin j.echo, ∑ _:Fin p.copies, ∑ x:Node p,
      g j*(x.s.booth j x.grid).payload)=_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,slot_scale]
set_option maxRecDepth 4096 in
private lemma full :
    p.stock.weight Set.univ=p.height*quota p:=by
  rw [Stock.weight_univ]
  change (∑ᶠ x:Slot p,x.booth.payload)=_
  rw [finsum_eq_sum_of_fintype]
  simpa [Layer] using sum_layers (p:=p) (fun _=>1)
private def last (p:Stage):Layer p :=
  ⟨p.height-1,by have:=NeZero.pos p.height;omega⟩
set_option maxRecDepth 4096 in
private lemma last_open (j:Layer p):j.Open↔j≠last p:=by
  simp only [Layer.Open,last,Ne,Fin.ext_iff]
  omega
set_option maxRecDepth 4096 in
private lemma base:p.stock.weight {x:Slot p | x.layer.Open} =
    (p.height - 1:ℝ)*quota p:=by
  let g (j:Layer p):=1 - (if j=last p then (1:ℝ) else 0)
  change (∑ᶠ x:Slot p,_)=_
  rw [finsum_eq_sum_of_fintype]
  apply Eq.trans (b := ∑ x:Slot p,g x.layer*x.booth.payload)
  · refine sum_congr rfl fun x _ => ?_
    simp only [Set.indicator,Set.mem_ofPred,last_open,stock_place,g]
    split_ifs <;> simp_all
  rw [sum_layers, ← sum_mul]
  simp [g,sum_sub_distrib,Layer]
set_option maxRecDepth 4096 in
lemma bridge_ready {P:Piece p.stock} (pack:P.Packed p.e)
    (inc:∀ x:Slot p,x.layer.Open→x∈P.xs) :
    Ready p.e p.stock p.L⁻¹ P.table:=by
  apply pack.ready p.valid p.fits (by simpa only [pow_one,one_div] using p.s_rule_any 1 (by norm_num))
  apply Up.trans_le _ (p.fits.weight_mono p.valid (show {x:Slot p | x.layer.Open} ⊆ P.xs
    from fun x=>inc x))
  apply Up.of_linear (p.fits.weight_nonneg p.valid _) (p.fits.weight_nonneg p.valid _)
  have nn:=p.fits.weight_nonneg p.valid Set.univ
  rw [full] at nn ⊢
  rw [base,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _
    (nonneg_of_mul_nonneg_right nn (Nat.cast_pos.mpr (NeZero.pos _)))
  have a:1≤p.L:=p.L1
  have hp:=p.L_pos
  field_simp
  linarith only [a,p.height_rule.1]
end Slot
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
open scoped Classical
variable {p:Stage}
def Seat (X:Mask p) (x:Slot p):=x.house=false∧X x.node
structure Parade (p:Stage) where
  X:Mask p
  Z:Mask p
  balanced:Close (p.e.s^10) (shareCount X) (shareCount Z)
  star:Piece p.stock
  packed:star.Packed p.e
  xs (x:Slot p):x∈star.xs↔Seat X x
  zs (x:Slot p):x∈star.zs→Seat Z x
  dark (y:Cable p):Sum.inl y∉star.ys
namespace Parade
variable (r:Parade p)
inductive Key (p:Stage)
| star
| down (j:Layer p) (u:Node p)
| up (j:Layer p) (u:Node p)
| upOver (j:Layer p)
deriving Fintype
def Good:Key p→Prop
| .star=>True
| .down _ u=>¬ r.Z u
| .up j u=>j.Open ∧ ¬ r.X u
| .upOver j=>j.Open
def event:(k:Key p) → r.Good k→Piece p.stock
| .star,_=>r.star
| .down j u,_=>(j.attic (· = u)).line (j.hall u) 1
| .up j u,g=>(j.hall u).line ((j.next g.1).attic (· = u)) 1
| .upOver j,h=>(j.attic r.Z).line ((j.next h).attic r.X) Hue.red.tag
set_option maxRecDepth 4096 in
lemma event_pack (k h):(r.event k h).Packed p.e:=by
  cases k with
  | star=>exact r.packed
  | down j u=>exact (j.descend u).packed
  | up j u=>exact (j.ascend h.1 u).packed
  | upOver j=>exact (j.forward h _ _ r.balanced).packed
def xKey (x:Slot p):Key p :=
  if x.house then
    if r.Z x.node then .upOver x.layer else .down x.layer x.node
  else if r.X x.node then .star else .up x.layer x.node
private def prev (j:Layer p):Layer p:=⟨j.val-1,by have:=j.isLt;omega⟩
@[simp] private theorem prev_next (j:Layer p) (h):prev (j.next h)=j :=
  Fin.ext (Nat.add_sub_cancel ..)
private def zKey (x:Slot p):Key p :=
  if x.house then
    if r.X x.node then .upOver (prev x.layer) else .up (prev x.layer) x.node
  else if r.Z x.node then .star else .down x.layer x.node
private def yKey:Label p→Key p:=Sum.elim (fun y=>r.xKey y.1) (fun _ => .star)
set_option maxRecDepth 4096 in
lemma x_decode {k h} {x:Slot p} (hx:x∈(r.event k h).xs):r.xKey x=k:=by
  cases k with
  | star =>
    obtain ⟨e,g⟩:=(r.xs x).mp hx
    simp [xKey,e,g]
  | down j u =>
    change x∈j.roof (· = u) at hx
    change ¬ r.Z u at h
    simp [xKey,hx.1,hx.2.1,hx.2.2,h]
  | up j u =>
    change x∈j.ground u at hx
    simp [xKey,hx.1,hx.2.1,hx.2.2,h.2]
  | upOver j =>
    change x∈j.roof r.Z at hx
    simp [xKey,hx.1,hx.2.1,hx.2.2]
set_option maxRecDepth 4096 in
private lemma z_decode {k h} {z:Slot p} (hz:z∈(r.event k h).zs):r.zKey z=k:=by
  cases k with
  | star =>
    obtain ⟨e,g⟩:=r.zs z hz
    simp [zKey,e,g]
  | down j u =>
    change z∈j.ground u at hz
    change ¬ r.Z u at h
    simp [zKey,hz.1,hz.2.1,hz.2.2,h]
  | up j u =>
    change z∈(j.next h.1).roof (· = u) at hz
    simp [zKey,hz.1,hz.2.1,hz.2.2,h.2]
  | upOver j =>
    change z∈(j.next h).roof r.X at hz
    simp [zKey,hz.1,hz.2.1,hz.2.2]
    exact prev_next j h
set_option maxRecDepth 4096 in
private lemma y_decode {k h} {y:Label p} (hy:y∈(r.event k h).ys):r.yKey y=k:=by
  cases k with
  | star =>
    cases y with
    | inl b=>exact (r.dark b hy).elim
    | inr=>rfl
  | _ =>
    rcases hy with ⟨x,hx,z,-,rfl⟩
    exact r.x_decode (h:=h) (x:=x) hx
def out:=Piece.union (fun k:{k // r.Good k}=>r.event k.val k.property)
set_option maxRecDepth 4096 in
private lemma out_pack:r.out.Packed p.e :=
  Piece.Packed.union (fun k=>r.event_pack k.val k.property) {
    x:=fun h g=>Subtype.ext ((r.x_decode h).symm.trans (r.x_decode g))
    y:=fun h g=>Subtype.ext ((r.y_decode h).symm.trans (r.y_decode g))
    z:=fun h g=>Subtype.ext ((r.z_decode h).symm.trans (r.z_decode g))
  }
set_option maxRecDepth 4096 in
lemma ready:Ready p.e p.stock p.L⁻¹ r.out.table:=by
  refine Slot.bridge_ready r.out_pack (fun x h=>Set.mem_iUnion.mpr ?_)
  cases e:x.house with
  | false =>
    by_cases g:r.X x.node
    · exact ⟨⟨.star,trivial⟩,(r.xs x).mpr ⟨e,g⟩⟩
    · exact ⟨⟨.up x.layer x.node,h,g⟩,rfl,e,rfl⟩
  | true =>
    by_cases g:r.Z x.node
    · exact ⟨⟨.upOver x.layer,h⟩,rfl,e,g⟩
    · exact ⟨⟨.down x.layer x.node,g⟩,rfl,e,rfl⟩
set_option maxRecDepth 4096 in
lemma seat_edge {x y z} (hx:Seat r.X x) :
    r.out.edge x y z↔r.star.edge x y z:=by
  constructor
  · rintro ⟨⟨k,h⟩,e⟩
    have t:=r.x_decode ((r.event_pack k h).good.x e)
    have s:r.xKey x = .star:=by simp [xKey,hx.1,hx.2]
    have:k = .star:=t.symm.trans s
    clear t
    subst k
    exact e
  · exact fun e=>⟨⟨.star,trivial⟩,e⟩
set_option maxRecDepth 4096 in
lemma seat_table {x y z} (hx:Seat r.X x) :
    r.out.table z x y=r.star.table z x y:=by
  simp [Piece.table,r.seat_edge hx]
end Parade
end OAI.NumberTheory.EllipticRank.Geo
end
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v w
variable {Γ:Type u}
lemma selfModelLand {C:Context Γ}:Model C C.e (fun z=>z):=⟨fun g=>C.sound g⟩
lemma modelStepLand {C:Context Γ} {I:Obj.{v}} {a:Γ→Type v} {x:I} {h:Val C I a}
    {Δ:Type w} {e:Env Δ} {f:Γ→Δ} (s:Model C e f) :
    Model (extend C x h) e (fun z=>f z.1):=⟨fun g=>s.get g.1⟩
abbrev imLand (C:Context Γ) (I:Obj.{v})
   (d:Image C I:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (solve | repeat' first | apply selfModelLand | apply modelStepLand | rfl)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp only;rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try (solve | exact here1 | exact here2 | exact prev here | exact prev (prev here))
     all_goals try rfl):=d
abbrev askLand (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (solve | repeat' first | apply selfModelLand | apply modelStepLand | rfl)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [imLand,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try (solve | exact here1 | exact here2 | exact prev here | exact prev (prev here))
     all_goals try rfl):=d
noncomputable abbrev adLand (C:Context Γ) {I:Obj.{v}} (x:I)
   (d:Image C I:=by exact imLand _ _):=extend C x d.val
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v
variable {Γ:Type u}
lemma selfModelFast {C:Context Γ}:Model C C.e (fun z=>z):=⟨fun g=>C.sound g⟩
abbrev imFast (C:Context Γ) (I:Obj.{v})
   (d:Image C I:=by
     constructor
     repeat' first
       | rfl
       | (with_reducible apply here) | (with_reducible apply hereD) | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelFast)
       | (solve | repeat' first | rfl | (with_reducible apply here) | (with_reducible apply hereD) | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp only;rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
abbrev askFast (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | rfl
       | (with_reducible apply here) | (with_reducible apply hereD) | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelFast)
       | (solve | repeat' first | rfl | (with_reducible apply here) | (with_reducible apply hereD) | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [imFast,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
noncomputable abbrev adFast (C:Context Γ) {I:Obj.{v}} (x:I)
   (d:Image C I:=by exact imFast _ _):=extend C x d.val
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
open Spectrum DeskTheory WPrism.Ray
variable {S:Scene} {α:Type}
namespace Cabin
variable {P} (X:Cabin P)
variable {L:Type}
variable {X} [Fintype L]
variable {r:(L→P.F) →ₗ[P.T] (L→P.F)} {A:Gal(K/ℚ)→Matrix L L K}
lemma Letter.offset (letter:X.Letter r A) (int:∀ σ,Integral (A σ)) (x y:L→𝓞 K)
    {K₁:P.Rack L} (base:lanes L X.lat≤K₁) (maps:lanes L X.lat≤K₁.comap r) :
    (fun i:(Gal(K/ℚ)×L)=>Over.ofR P.R (Track.act (A i.1) x i.2 - y i.2))∈X.weave K₁:=by
  refine X.weave_in ((lanes_mono _ (P.on_lat X.code)).trans base)
    (y:=r (cast P x) - cast P y)
    (sub_mem (maps (X.cast_lat x)) (base (X.cast_lat y))) (fun σ i => ?_)
  rw [← P.κ_of,Pi.sub_apply]
  push_cast
  rw [map_sub,map_sub,map_sub]
  congr 1
  simpa using letter.label (d:=1) (σ:=σ) (by simpa using int σ) x i
lemma Letter.value [Finite α] (letter:X.Letter r A) (int:∀ σ,Integral (A σ))
    (D:P.Pane)
    {K₁:P.Rack L} (base:lanes L X.lat≤K₁) (maps:lanes L X.lat≤K₁.comap r)
    (pk:∀ u∈lanes L X.sep,(↑(P.pp^D.k):P.F)•u∈K₁)
    (ud:∀ u∈lanes L X.sep,(↑(P.uu^D.d):P.F)•u∈K₁)
    (w:World S p α) (E:Frame S) (c:Band)
    (z:α→(Gal(K/ℚ)×L)→𝓞 K) (x y:α→L→𝓞 K)
    (tag:∀ σ i,P.overMap w.M.A (X.beta σ) ∣
      wave w E c (fun a=>z a (σ,i)+y a i - Track.act (A σ) (x a) i)) :
    Value D w E c z (P.len K₁ (lanes L X.sep)):=by
  classical
  have g:lanes L X.ghost≤K₁:=(lanes_mono _ (P.on_lat X.code)).trans base
  refine ⟨_,X.weave_floor D pk ud, ?_,(X.weave_cost g).ge⟩
  let R:Ray P S:=⟨D,E,c⟩
  refine R.salvage w (y:=fun a i=>Track.act (A i.1) (x a) i.2 - y a i.2)
    (fun a=>letter.offset int _ _ base maps) (X.warp g) ?_
  rintro ⟨σ,i⟩;simp only [sub_sub_eq_add_sub];exact tag σ i
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
section
section
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Build
open Polynomial Computable
def jet (g:A):A×A :=
  g.foldr (fun q t=>(q :: t.1,addA t.1 (mulA gen t.2))) ([],[])
lemma jetC:Computable jet:=by
  have h:Computable fun t:A×ℚ×A×A =>
      (t.2.1 :: t.2.2.1,addA t.2.2.1 (mulA gen t.2.2.2)) :=
    (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd))).pair
      (addAC.comp (fst.comp (snd.comp snd)) (mulAC.comp (const gen) (snd.comp (snd.comp snd))))
  exact foldC Computable.id (const ([],[])) h.to₂
lemma jet_spec (g:A):(jet g).1=g∧pol (jet g).2=derivative (pol g):=by
  induction g with
  | nil=>simp [jet,pol]
  | cons q g ih =>
    change q :: (jet g).1=q :: g∧pol (addA (jet g).1 (mulA gen (jet g).2))=_
    rw [ih.1,pol_addA,pol_mulA,ih.2,pol_gen,pol_cons]
    simp [derivative_mul,add_comm,mul_comm]
variable (T:Ops)
def discCheck (g:A) (d:ℕ):=denom T g [T.inv g (jet g).2] d
lemma discC:Computable₂ (discCheck T) :=
  (denomC T fst (list_cons.comp (T.invC.comp fst (snd.comp (jetC.comp fst))) (const [])) snd).to₂
variable {T} {F:Type} [Field F] [NumberField F] {g:A} {a:F}
lemma disc_exists (T:Ops) (ha:valid a g):∃ d,discCheck T g d=true :=
  denom_exists T ha _
lemma discr_bound (ha:valid a g) (ht:IsIntegral ℤ a) {d:ℕ}
    (hd:discCheck T g d=true) :
    (discr F).natAbs≤d^(T.deg g):=by
  obtain ⟨hd,hx⟩:=(denom_iff ha).mp hd
  have hi:=hx _ List.mem_cons_self
  rw [T.inv_spec a ha,val,(jet_spec g).2,← div_eq_mul_inv] at hi
  let pb:=RankPlane.genBasis a ha
  have hw:=(RankPlane.gen_weight pb ht).2
  have he:RankPlane.weight pb=aeval a (derivative (pol g)):=by
    rw [RankPlane.weight,show pb.gen=a by rfl,ha.1]
  have h:=RankPlane.disc_bound pb ht hw d hd (by rw [he];exact hi)
  rw [T.deg_eq,← show Module.finrank ℚ F=(pol g).natDegree from RankPlane.dim_eq ha]
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h
end Build
end
end PRank
end
end
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v
variable {Γ:Type u}
lemma selfModelPath {C:Context Γ}:Model C C.e (fun z=>z):=⟨fun g=>C.sound g⟩
abbrev imPath (C:Context Γ) (I:Obj.{v})
   (d:Image C I:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelPath)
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
abbrev askPath (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelPath)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [imPath,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
noncomputable abbrev adPath (C:Context Γ) {I:Obj.{v}} (x:I)
   (d:Image C I:=by exact imPath _ _):=extend C x d.val
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Classical
variable {n:(fixed ℕ)} {I J:NSA.Obj.{0}}
namespace Tree
def Path (n:(fixed ℕ)) (J:NSA.Obj.{0}):NSA.Obj.{0} :=
  obj (adPath (adPath start J) n) (fun ρ=>{ l:List (ρ.1.2×Bool) // l.length≤ρ.2 })
lemma small {n} {J:NSA.Obj.{0}} [HFinite J]
    (m:G.Mod (((hcard J*2+1)^n:(fixed ℕ)):(fixed ℝ))):G.Small (Path n J):=by
  have f:IsHFinite J:=Fact.out
  obtain ⟨fi,h⟩:IsHFinite (Path n J)∧hcard (Path n J)≤(hcard J*2+1)^n:=by
    (revert f;refine (askPath (adPath (adPath start J) n) _).use ?_;rintro ⟨⟨_,J⟩,n⟩ f)
    let E (l:{l:List (J×Bool) // l.length≤n}) (i:Fin n):=l.val[i.val]?
    have inj:Function.Injective E:=by
      intro x y h;apply Subtype.ext;apply List.ext_getElem?; intro i
      by_cases a:i<n
      · exact congrFun h ⟨i,a⟩
      · have:n ≤ i:=le_of_not_gt a
        rw [List.getElem?_eq_none (x.2.trans this),List.getElem?_eq_none (y.2.trans this)]
    refine ⟨Finite.of_injective E inj,(Nat.card_le_card_of_injective E inj).trans ?_⟩
    simp [Nat.card_fun,Nat.card_prod]
  exact ⟨⟨fi⟩,Scale.Mod.of_between m (trop_hnatCast _) ((hnatCast_le (α:=ℝ)).mpr h)⟩
def nil:Path n J:=(by refine (imPath (adPath (adPath start J) n) _).pick ?_;exact (fun ρ=>⟨[],by simp⟩))
def len (p:Path n J):(fixed ℕ):=(by refine (imPath (adPath (adPath (adPath start J) n) p) _).pick ?_;exact (fun ρ=>(ρ.2.1).length))
def cons (j:J) (b:fixed Bool) (p:Path n J):Path n J :=
  (by refine (imPath (adPath (adPath (adPath (adPath (adPath start J) n) p) j) b) _).pick ?_;exact (fun ρ=>if h:(ρ.1.1.2.1).length<ρ.1.1.1.2 then ⟨(ρ.1.2,ρ.2) :: ρ.1.1.2.1,by simpa only [List.length_cons,List.length_append,List.length_singleton,List.length_nil] using Nat.succ_le_of_lt h⟩ else ρ.1.1.2))
def snoc (p:Path n J) (j:J) (b:fixed Bool):Path n J :=
  (by refine (imPath (adPath (adPath (adPath (adPath (adPath start J) n) p) j) b) _).pick ?_;exact (fun ρ=>if h:(ρ.1.1.2.1).length<ρ.1.1.1.2 then ⟨ρ.1.1.2.1 ++ [(ρ.1.2,ρ.2)],by simpa only [List.length_cons,List.length_append,List.length_singleton,List.length_nil] using Nat.succ_le_of_lt h⟩ else ρ.1.1.2))
def lft:fixed Bool:=(std false)
def rgt:fixed Bool:=(std true)
def tail (p:Path n J):Path n J:=(by refine (imPath (adPath (adPath (adPath start J) n) p) _).pick ?_;exact (fun ρ=>⟨(ρ.2.1).tail,by simp only [List.length_tail];exact (Nat.sub_le _ _).trans ρ.2.2⟩))
def head (p:Path n J) (j:J):J:=(by refine (imPath (adPath (adPath (adPath (adPath start J) n) p) j) _).pick ?_;exact (fun ρ=>((ρ.1.2.1).headD (ρ.2,false)).1))
def bit (p:Path n J):fixed Bool:=(by refine (imPath (adPath (adPath (adPath start J) n) p) _).pick ?_;exact (fun ρ=>(List.map Prod.snd ρ.2.1).headD false))
@[simp] theorem len_nil:len (nil:Path n J)=0:=by (refine (askPath (adPath (adPath start J) n) _).use ?_;intro t);rfl
@[simp] theorem zero_iff {p:Path n J}:len p=0↔p=nil:=by (refine (askPath (adPath (adPath (adPath start J) n) p) _).use ?_;intro t);simp only [Subtype.ext_iff,List.length_eq_zero_iff]
lemma cons_props {p:Path n J} (h:len p<n) (j k:J) (b:fixed Bool) :
    len (cons j b p)=len p+1∧tail (cons j b p)=p ∧
    head (cons j b p) k=j∧bit (cons j b p)=b:=by
  (revert h;refine (askPath (adPath (adPath (adPath (adPath (adPath (adPath start J) n) p) j) b) k) _).use ?_;intro t h)
  change t.1.1.1.2.val.length<t.1.1.1.1.2 at h
  dsimp only
  simp only [dif_pos h]
  exact ⟨rfl,rfl,rfl,rfl⟩
set_option maxHeartbeats 500000 in
lemma cases_path (p:Path n J) :
    p=nil ∨ ∃ (q:Path n J) (j:J) (b:fixed Bool),len q<n∧p=cons j b q:=by
  by_cases h:Nonempty J
  · obtain ⟨j⟩:=h
    have r:p=nil∨len (tail p)<n∧p=cons (head p j) (bit p) (tail p):=by
      refine (askPath (adPath (adPath (adPath (adPath start J) n) p) j) _).use ?_
      rintro ⟨⟨⟨⟨_,J⟩,n⟩,⟨l,u⟩⟩,j⟩
      dsimp only
      cases l with
      | nil=>exact Or.inl rfl
      | cons v l =>
        obtain ⟨k,b⟩:=v
        simp only [List.length_cons] at u
        right
        dsimp only
        refine ⟨u,?_⟩
        simp only [List.tail_cons]
        exact (dif_pos (show l.length<n from u)).symm
    rcases r with r|r
    · exact Or.inl r
    · exact Or.inr ⟨tail p,head p j,bit p,r⟩
  · left
    revert h
    refine (askPath (adPath (adPath (adPath start J) n) p) _).use ?_
    rintro ⟨⟨⟨_,J⟩,n⟩,⟨l,u⟩⟩ h
    cases l with
    | nil=>rfl
    | cons v _=>exact False.elim (h ⟨v.1⟩)
lemma len_cons {p:Path n J} (h:len p<n) (j:J) (b:fixed Bool) :
    len (cons j b p)=len p+1:=(cons_props h j j b).1
lemma len_snoc {p:Path n J} (h:len p<n) (j:J) (b:fixed Bool) :
    len (snoc p j b)=len p+1:=by (revert h;refine (askPath (adPath (adPath (adPath (adPath (adPath start J) n) p) j) b) _).use ?_;rintro ⟨⟨⟨⟨⟨_,J⟩,n⟩,p⟩,j⟩,b⟩ h);dsimp only at h ⊢; simp only [dif_pos h,List.length_append,List.length_cons,List.length_nil]
@[simp] theorem snoc_nil (j:J) (b:fixed Bool):snoc (nil:Path n J) j b=cons j b nil :=
  by (refine (askPath (adPath (adPath (adPath (adPath start J) n) j) b) _).use ?_;rintro ⟨⟨⟨⟨_,J⟩,n⟩,j⟩,b⟩);rfl
lemma snoc_cons {p:Path n J} (h:len p+1<n) (j:J) (b:fixed Bool)
    (k:J) (c:fixed Bool) :
    snoc (cons j b p) k c=cons j b (snoc p k c):=by
  (revert h;refine (askPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath start J) n) p) j) b) k) c) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,J⟩,n⟩,p⟩,j⟩,b⟩,k⟩,c⟩ h)
  dsimp only at h ⊢
  have h₀:p.val.length<n:=by omega
  simp only [dif_pos h₀,List.length_cons,List.length_append,List.length_nil,dif_pos h];rfl
abbrev Rule (I J:NSA.Obj.{0}):=(Arr (fixed ℕ) ((Arr I ((Arr J ((Arr (fixed Bool) I)))))))
def target' {α β:Type} (r:ℕ→α→β→Bool→α):List (β×Bool)→α→α
  | [],i=>i
  | (j,b)::q,i=>target' r q (r q.length i j b)
def target (r:Rule I J) (p:Path n J) (i:I):I:=(by refine (imPath (adPath (adPath (adPath (adPath (adPath (adPath start I) J) r) n) p) i) _).pick ?_;exact (fun ρ=>target' ρ.1.1.1.2 ρ.1.2.1 ρ.2))
lemma target_cons (r:Rule I J) {p:Path n J} (h:len p<n) (j b i) :
    target r (cons j b p) i=target r p (r (len p) i j b):=by
  (revert h;refine (askPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath start J) n) p) I) r) j) b) i) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,J⟩,n⟩,p⟩,I⟩,r⟩,j⟩,b⟩,i⟩ h);dsimp only at h ⊢; simp [h,target']
private def pathCtx {W:Probe} {Γ:Type*} (ctx:W → Context Γ) :
    Prop:=Plot (fun i=>(ctx i).e)
private lemma pathStart {W:Probe}:pathCtx (fun _:W=>start):=legal_auto Transfer.Prog.empty W
private lemma pathExtend {W:Probe} {Γ:Type*} {ctx:W → Context Γ}
    {A:W→NSA.Obj} {D:Γ→Type*} {v:∀ i,Val (ctx i) (A i) D}
    {x:∀ i,A i} (c:pathCtx ctx) (a:Plot x) :
    pathCtx (fun i=>extend (ctx i) (x i) (v i)) :=
  plot_push Γ D (show Plot (fun i=>(ctx i).e) from c) a
private lemma pathRead {W:Probe} {Γ:Type*} {ctx:W → Context Γ}
    {A:W→NSA.Obj.{0}} {D:Γ→Type} {v:∀ i,Val (ctx i) (A i) D}
    {f:∀ l,D l} (c:pathCtx ctx) :
    Plot (fun i=>(Image.mk D (v i)).pick f) :=
  plot_read Γ D f (show Plot (fun i=>(ctx i).e) from c)
set_option maxHeartbeats 480000 in
private lemma pathPlot {W:Probe} {A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    (a:Plot A) (m:Plot n):Plot (fun i=>Path (n i) (A i)):=by
  dsimp only [Path,obj,adPath,imPath,extend,start]
  refine plot_readType _ _ ?_
  exact (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty W) a) m)
set_option maxHeartbeats 480000 in
private lemma nilPlot {W:Probe} {A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    (a:Plot A) (m:Plot n):Plot (fun i=>(nil:Path (n i) (A i))):=by
  let Δ:=Σ l:(Σ _:Unit,Type),ℕ
  let U:Δ→Type:=fun t=>{z:List (t.1.2×Bool) // z.length≤t.2}
  let f:∀ t,U t:=fun ρ=>⟨[],by simp⟩
  let c:W → Context Δ:=fun i=>(adPath (adPath start (A i)) (n i))
  have v:∀ i,Val (c i) (Path (n i) (A i)) U:=fun i=>(imPath (adPath (adPath start (A i)) (n i)) (Path (n i) (A i))).val
  have hc:pathCtx c:=by
    exact (pathExtend (pathExtend pathStart a) m)
  exact pathRead (ctx:=c) (A:=fun i=>Path (n i) (A i)) (D:=U) (f:=f) (v:=v) hc
set_option maxHeartbeats 480000 in
private lemma lengthPlot {W:Probe} {A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    {p:∀ i,Path (n i) (A i)}
    (a:Plot A) (m:Plot n) (x:Plot p):Plot (fun i=>len (p i)):=by
  dsimp only [len,obj,Image.pick,adPath,imPath,extend,start]
  refine plot_read _ _ _ ?_
  exact (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto Transfer.Prog.empty W) a) m) x)
set_option maxHeartbeats 480000 in
private lemma appendPlot {W:Probe} {A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    {p:∀ i,Path (n i) (A i)} {j:∀ i,A i}
    (a:Plot A) (m:Plot n) (x:Plot p) (y:Plot j) (b:fixed Bool) :
    Plot (fun i=>snoc (p i) (j i) b):=by
  let Δ:=Σ _:(Σ t:(Σ t:(Σ l:(Σ _:Unit,Type),ℕ), {z:List (t.1.2×Bool) // z.length≤t.2}),t.1.1.2),Bool
  let U:Δ→Type:=fun t=>{z:List (t.1.1.1.1.2×Bool) // z.length≤t.1.1.1.2}
  let f:∀ t,U t:=fun ρ=>if h:(ρ.1.1.2.1).length<ρ.1.1.1.2 then ⟨ρ.1.1.2.1 ++ [(ρ.1.2,ρ.2)],by simpa only [List.length_cons,List.length_append,List.length_singleton,List.length_nil] using Nat.succ_le_of_lt h⟩ else ρ.1.1.2
  let c:W → Context Δ:=fun i=>(adPath (adPath (adPath (adPath (adPath start (A i)) (n i)) (p i)) (j i)) b)
  have v:∀ i,Val (c i) (Path (n i) (A i)) U:=fun i=>(imPath (adPath (adPath (adPath (adPath (adPath start (A i)) (n i)) (p i)) (j i)) b) (Path (n i) (A i))).val
  have hc:pathCtx c:=by
    exact (pathExtend (pathExtend (pathExtend (pathExtend (pathExtend
    pathStart a) m) x) y) (legal_auto b W))
  exact pathRead (ctx:=c) (A:=fun i=>Path (n i) (A i)) (D:=U) (f:=f) (v:=v) hc
set_option maxHeartbeats 480000 in
private lemma consPlot {W:Probe} {A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    {p:∀ i,Path (n i) (A i)} {j:∀ i,A i}
    (a:Plot A) (m:Plot n) (x:Plot p) (y:Plot j) (b:fixed Bool) :
    Plot (fun i=>cons (j i) b (p i)):=by
  let Δ:=Σ _:(Σ t:(Σ t:(Σ l:(Σ _:Unit,Type),ℕ), {z:List (t.1.2×Bool) // z.length≤t.2}),t.1.1.2),Bool
  let U:Δ→Type:=fun t=>{z:List (t.1.1.1.1.2×Bool) // z.length≤t.1.1.1.2}
  let f:∀ t,U t:=fun ρ=>if h:(ρ.1.1.2.1).length<ρ.1.1.1.2 then ⟨(ρ.1.2,ρ.2) :: ρ.1.1.2.1,by simpa only [List.length_cons,List.length_append,List.length_singleton,List.length_nil] using Nat.succ_le_of_lt h⟩ else ρ.1.1.2
  let c:W → Context Δ:=fun i=>(adPath (adPath (adPath (adPath (adPath start (A i)) (n i)) (p i)) (j i)) b)
  have v:∀ i,Val (c i) (Path (n i) (A i)) U:=fun i=>(imPath (adPath (adPath (adPath (adPath (adPath start (A i)) (n i)) (p i)) (j i)) b) (Path (n i) (A i))).val
  have hc:pathCtx c:=by
    exact (pathExtend (pathExtend (pathExtend (pathExtend (pathExtend
    pathStart a) m) x) y) (legal_auto b W))
  exact pathRead (ctx:=c) (A:=fun i=>Path (n i) (A i)) (D:=U) (f:=f) (v:=v) hc
set_option maxHeartbeats 480000 in
private lemma tailPlot {W:Probe} {A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    {p:∀ i,Path (n i) (A i)}
    (a:Plot A) (m:Plot n) (x:Plot p):Plot (fun i=>tail (p i)):=by
  let Δ:=Σ t:(Σ l:(Σ _:Unit,Type),ℕ), {z:List (t.1.2×Bool) // z.length≤t.2}
  let U:Δ→Type:=fun t=>{z:List (t.1.1.2×Bool) // z.length≤t.1.2}
  let f:∀ t,U t:=fun ρ=>⟨(ρ.2.1).tail,by simp only [List.length_tail];exact (Nat.sub_le _ _).trans ρ.2.2⟩
  let c:W → Context Δ:=fun i=>(adPath (adPath (adPath start (A i)) (n i)) (p i))
  have v:∀ i,Val (c i) (Path (n i) (A i)) U:=fun i=>(imPath (adPath (adPath (adPath start (A i)) (n i)) (p i)) (Path (n i) (A i))).val
  have hc:pathCtx c:=by
    exact (pathExtend (pathExtend (pathExtend
    pathStart a) m) x)
  exact pathRead (ctx:=c) (A:=fun i=>Path (n i) (A i)) (D:=U) (f:=f) (v:=v) hc
set_option maxHeartbeats 480000 in
private lemma bitPlot {W:Probe} {A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    {p:∀ i,Path (n i) (A i)}
    (a:Plot A) (m:Plot n) (x:Plot p):Plot (fun i=>bit (p i)):=by
  dsimp only [bit,obj,Image.pick,adPath,imPath,extend,start]
  refine plot_read _ _ _ ?_
  exact (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto Transfer.Prog.empty W) a) m) x)
set_option maxHeartbeats 480000 in
private lemma headPlot {W:Probe} {A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    {p:∀ i,Path (n i) (A i)} {j:∀ i,A i}
    (a:Plot A) (m:Plot n) (x:Plot p) (y:Plot j) :
    Plot (fun i=>head (p i) (j i)):=by
  dsimp only [head,obj,Image.pick,adPath,imPath,extend,start]
  refine plot_read _ _ _ ?_
  exact (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (legal_auto Transfer.Prog.empty W) a) m) x) y)
set_option maxHeartbeats 480000 in
private lemma targetPlot {W:Probe} {D A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    {p:∀ i,Path (n i) (A i)} {r:∀ i,Rule (D i) (A i)} {j:∀ i,D i}
    (d:Plot D) (a:Plot A) (l:Plot r) (m:Plot n) (x:Plot p) (y:Plot j) :
    Plot (fun i=>target (r i) (p i) (j i)):=by
  dsimp only [target,obj,Image.pick,adPath,imPath,extend,start]
  refine plot_read _ _ _ ?_
  exact (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _
    (plot_push _ _ (legal_auto Transfer.Prog.empty W) d) a) l) m) x) y)
variable (n) [G.Small (Path n J)] [G.Small J] (r:Rule I J) (X:I→V.Sub)
def rel (t:fixed ℕ) (i:I):(Obj.pi fun _:Path n J=>V).Sub :=
  let e:=Hom.eval (fun _:Path n J=>V)
  Sub.meet (fun p=>if len p=t then (e p).preimage (X (target r p i)) else ⊤) ⊓
    Sub.meet (fun p=>if len p<t then
      (Hom.sum (fun j=>e (snoc p j lft)) - e p).ker ⊓
        Sub.meet (fun j=>(e (snoc p j lft) - e (snoc p j rgt)).ker)
      else ⊤)
def game (t:(fixed ℕ)) (i:I):V.Sub :=
  (Hom.eval (fun _:Path n J=>V) nil).image (rel n r X t i)
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
lemma legal_rel:Legal (@rel G kx C):=by unfold rel;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun _ w22 _ _=>(plot_fun (fun _ w26 _ w28=>(plot_fun (fun _ w30 _ w32=>(plot_fun (fun _ w34 _ w36=>(plot_fun (fun w37 w38 _ w40 =>
    let hold0:=((((((w16.reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38);
    let hold1:=((((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38);
    let hold2:=(((((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38);
    (Plot.app (Plot.app (Plot.app (Sub.legal_inf w37) (Plot.app (Plot.app (Plot.app (legal_pi w37) (pathPlot hold0 hold1)) (plot_proof _)) (plot_fun (fun w41 w42 w43 _=>(hold2.reindex w42))))) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_meet w37) (pathPlot hold0 hold1)) (plot_proof _)) (Plot.app (Plot.app (Plot.app (legal_pi w37) (pathPlot hold0 hold1)) (plot_proof _)) (plot_fun (fun w41 w42 w43 _=>(hold2.reindex w42))))) (plot_fun (fun w41 w42 w43 w44=>(plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq w41) (legal_auto _ w41)) (lengthPlot (hold0.reindex w42) (hold1.reindex w42) w44)) ((w36.reindex w38).reindex w42)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage w41) (Plot.app (Plot.app (Plot.app (legal_pi w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46))))) (hold2.reindex w42)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46)))) w44)) (Plot.app (((w32.reindex w34).reindex w38).reindex w42) (targetPlot ((((((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38).reindex w42) (hold0.reindex w42) ((((w28.reindex w30).reindex w34).reindex w38).reindex w42) (hold1.reindex w42) w44 (w40.reindex w42)))) (Plot.app (Sub.legal_top w41) (Plot.app (Plot.app (Plot.app (legal_pi w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46)))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_meet w37) (pathPlot hold0 hold1)) (plot_proof _)) (Plot.app (Plot.app (Plot.app (legal_pi w37) (pathPlot hold0 hold1)) (plot_proof _)) (plot_fun (fun w41 w42 w43 _=>(hold2.reindex w42))))) (plot_fun (fun w41 w42 w43 w44=>(plot_ite (Plot.app (legal_truth _) (Lift.plot_map₂ (· < ·) (lengthPlot (hold0.reindex w42) (hold1.reindex w42) w44) ((w36.reindex w38).reindex w42))) (Plot.app (Plot.app (Plot.app (Sub.legal_inf w41) (Plot.app (Plot.app (Plot.app (legal_pi w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46))))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker w41) (Plot.app (Plot.app (Plot.app (legal_pi w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46))))) (hold2.reindex w42)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_sub w41) (Plot.app (Plot.app (Plot.app (legal_pi w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46))))) (hold2.reindex w42)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_sum w41) (hold0.reindex w42)) (plot_proof _)) (Plot.app (Plot.app (Plot.app (legal_pi w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46))))) (hold2.reindex w42)) (plot_fun (fun w45 w46 w47 w48=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval w45) (pathPlot ((hold0.reindex w42).reindex w46) ((hold1.reindex w42).reindex w46))) (plot_proof _)) (plot_fun (fun w49 w50 w51 _=>(((hold2.reindex w42).reindex w46).reindex w50)))) (appendPlot ((hold0.reindex w42).reindex w46) ((hold1.reindex w42).reindex w46) (w44.reindex w46) w48 lft)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46)))) w44)))) (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_meet w41) (hold0.reindex w42)) (plot_proof _)) (Plot.app (Plot.app (Plot.app (legal_pi w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46))))) (plot_fun (fun w45 w46 w47 w48=>(Plot.app (Plot.app (Plot.app (Hom.legal_ker w45) (Plot.app (Plot.app (Plot.app (legal_pi w45) (pathPlot ((hold0.reindex w42).reindex w46) ((hold1.reindex w42).reindex w46))) (plot_proof _)) (plot_fun (fun w49 w50 w51 _=>(((hold2.reindex w42).reindex w46).reindex w50))))) ((hold2.reindex w42).reindex w46)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_sub w45) (Plot.app (Plot.app (Plot.app (legal_pi w45) (pathPlot ((hold0.reindex w42).reindex w46) ((hold1.reindex w42).reindex w46))) (plot_proof _)) (plot_fun (fun w49 w50 w51 _=>(((hold2.reindex w42).reindex w46).reindex w50))))) ((hold2.reindex w42).reindex w46)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval w45) (pathPlot ((hold0.reindex w42).reindex w46) ((hold1.reindex w42).reindex w46))) (plot_proof _)) (plot_fun (fun w49 w50 w51 _=>(((hold2.reindex w42).reindex w46).reindex w50)))) (appendPlot ((hold0.reindex w42).reindex w46) ((hold1.reindex w42).reindex w46) (w44.reindex w46) w48 lft))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval w45) (pathPlot ((hold0.reindex w42).reindex w46) ((hold1.reindex w42).reindex w46))) (plot_proof _)) (plot_fun (fun w49 w50 w51 _=>(((hold2.reindex w42).reindex w46).reindex w50)))) (appendPlot ((hold0.reindex w42).reindex w46) ((hold1.reindex w42).reindex w46) (w44.reindex w46) w48 rgt)))))))) (Plot.app (Sub.legal_top w41) (Plot.app (Plot.app (Plot.app (legal_pi w41) (pathPlot (hold0.reindex w42) (hold1.reindex w42))) (plot_proof _)) (plot_fun (fun w45 w46 w47 _=>((hold2.reindex w42).reindex w46)))))))))))))))))))))))))))))))
set_option maxHeartbeats 560000 in
set_option synthInstance.maxSize 2048 in
lemma legal_game:Legal (@game G kx C):=by unfold game;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun _ w14 _ w16=>(plot_fun (fun _ w18 _ _=>(plot_fun (fun _ w22 _ _=>(plot_fun (fun _ w26 _ w28=>(plot_fun (fun _ w30 _ w32=>(plot_fun (fun _ w34 _ w36=>(plot_fun (fun w37 w38 _ w40 =>
    let hold0:=((((((w16.reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38);
    let hold1:=((((((((w8.reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38);
    let hold2:=(((((((((w4.reindex w6).reindex w10).reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38);
    (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image w37) (Plot.app (Plot.app (Plot.app (legal_pi w37) (pathPlot hold0 hold1)) (plot_proof _)) (plot_fun (fun w41 w42 w43 _=>(hold2.reindex w42))))) hold2) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval w37) (pathPlot hold0 hold1)) (plot_proof _)) (plot_fun (fun w41 w42 w43 _=>(hold2.reindex w42)))) (nilPlot hold0 hold1))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_rel w37) hold2) hold1) (((((((w12.reindex w14).reindex w18).reindex w22).reindex w26).reindex w30).reindex w34).reindex w38)) hold0) (plot_proof _)) (plot_proof _)) (((w28.reindex w30).reindex w34).reindex w38)) ((w32.reindex w34).reindex w38)) (w36.reindex w38)) w40)))))))))))))))))))))))
structure Win (t:(fixed ℕ)) (i:I) (x:V.El ⊤) (y:Path n J→V.El ⊤):Prop where
  lic:Legal y
  nil:y nil=x
  leaf (p):len p=t→(X (target r p i)).contains (y p)
  sum (p):len p<t→El.sum (fun j=>y (snoc p j lft))=y p
  fork (p):len p<t → ∀ j,y (snoc p j lft)=y (snoc p j rgt)
private lemma mem_if (p:Prop) [Decidable p] (x:V.El ⊤) (Y:V.Sub) :
    (if p then Y else ⊤).contains x↔(p→Y.contains x):=by by_cases p <;> simp [*]
set_option maxHeartbeats 760000 in
lemma mem_game (lX:Legal X) {t i} {x:V.El ⊤} :
    (game n r X t i).contains x ↔ ∃ y,Win n r X t i x y:=by
  let Z:=Obj.pi fun _:Path n J=>V
  let e:=Hom.eval fun _:Path n J=>V
  have lv:Legal (fun _:Path n J=>V):=legalK _
  have le:Legal e:=((Hom.legal_eval.app (legal_auto (Path n J))).app
    (fun _=>plot_proof (fun _=>(inferInstance:G.Small (Path n J))))).app lv
  have ln:Legal (fun p:Path n J=>len p):=legal_fun fun P _ h =>
    lengthPlot (legal_auto J P) (legal_auto n P) h
  have ls (b:fixed Bool):Legal (fun p:Path n J=>fun j=>e (snoc p j b)) :=
    legal_fun fun _ _ h=>plot_fun fun P r _ k =>
      le.map (appendPlot (legal_auto J P) (legal_auto n P) (h.reindex r) k b)
  have lk {D:NSA.Obj} {f g:D→Hom Z V} (lf:Legal f) (lg:Legal g) :
      Legal (fun d=>(f d - g d).ker) :=
    legal_fun fun P _ h=>(((Hom.legal_ker P).app (legal_auto Z P)).app (legal_auto V P)).app
      (((((Hom.legal_sub P).app (legal_auto Z P)).app (legal_auto V P)).app (lf.map h)).app (lg.map h))
  have lp:Legal (fun p:Path n J=>fun j =>
      (e (snoc p j lft) - e (snoc p j rgt)).ker):=by
    refine legal_fun fun _ _ h=>plot_fun fun P r _ k => ?_
    have u:=(ls lft).map (h.reindex r)
    have v:=(ls rgt).map (h.reindex r)
    exact (((Hom.legal_ker P).app (legal_auto Z P)).app (legal_auto V P)).app
      (((((Hom.legal_sub P).app (legal_auto Z P)).app (legal_auto V P)).app (u.app k)).app (v.app k))
  have lsum:Legal (fun p=>Hom.sum (fun j=>e (snoc p j lft))) :=
    legal_fun fun P _ h=>(((((Hom.legal_sum P).app (legal_auto J P)).app
      (plot_proof _)).app (legal_auto Z P)).app (legal_auto V P)).app ((ls lft).map h)
  have u:Legal (fun p=>if len p=t then (e p).preimage (X (target r p i)) else ⊤) :=
    legal_fun fun P _ h=>plot_ite
      ((((legal_internal_eq P).app (legal_auto (fixed ℕ) P)).app (ln.map h)).app (legal_auto t P))
      (((((Hom.legal_preimage P).app (legal_auto Z P)).app (legal_auto V P)).app (le.map h)).app
        (lX.map (targetPlot (legal_auto I P) (legal_auto J P) (legal_auto r P) (legal_auto n P) h (legal_auto i P))))
      ((Sub.legal_top P).app (legal_auto Z P))
  have v:Legal (fun p=>if len p<t then
      (Hom.sum (fun j=>e (snoc p j lft)) - e p).ker ⊓
        Sub.meet (fun j=>(e (snoc p j lft) - e (snoc p j rgt)).ker)
      else ⊤) :=
    legal_fun fun P _ h=>plot_ite
      (legal_truth.map (Lift.plot_map₂ (· < ·) (ln.map h) (legal_auto t P)))
      ((((Sub.legal_inf P).app (legal_auto Z P)).app ((lk lsum le).map h)).app
        (((((Sub.legal_meet P).app (legal_auto J P)).app (plot_proof _)).app
          (legal_auto Z P)).app (lp.map h)))
      ((Sub.legal_top P).app (legal_auto Z P))
  have leaves (y:Z.El ⊤) :
      (rel n r X t i).contains y ↔
        (∀ p:Path n J,len p=t→(X (target r p i)).contains (y.eval p)) ∧
        (∀ p:Path n J,len p<t →
          El.sum (fun j=>y.eval (snoc p j lft))=y.eval p ∧
          ∀ j,y.eval (snoc p j lft)=y.eval (snoc p j rgt)):=by
    dsimp only [rel]
    rw [Sub.mem_inf,Sub.mem_meet u,Sub.mem_meet v]
    apply and_congr
    · refine forall_congr' fun p => ?_
      rw [mem_if,Hom.mem_preimage,Hom.eval_apply]
    · refine forall_congr' fun p => ?_
      rw [mem_if,Sub.mem_inf,Hom.mem_ker,Hom.sub_apply,Hom.sum_apply ((ls lft).app (legal_auto p)),
        Sub.mem_meet (lp.app (legal_auto p))]
      simp only [e,Hom.mem_ker,Hom.sub_apply,sub_eq_zero,Hom.eval_apply]
  simp only [game,Hom.mem_image,leaves,Hom.eval_apply]
  constructor
  · rintro ⟨y,⟨h,k⟩,e⟩
    exact ⟨y.eval,by exact (fun w0=>(Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval w0) (legal_auto _ w0)) (plot_proof _)) (plot_fun (fun w1 _ w3 _=>(legal_auto V w1)))) (legal_auto y w0))),e,h,fun p l=>(k p l).1,fun p l=>(k p l).2⟩
  · rintro ⟨y,l,e,h,s,k⟩
    refine ⟨El.pi y, ?_⟩
    simp only [El.eval_pi (legalK V) l]
    exact ⟨⟨h,fun p l=>⟨s p l,k p l⟩⟩,e⟩
@[simp] theorem target_nil (i:I):target r (nil:Path n J) i=i:=by
  (refine (askPath (adPath (adPath (adPath (adPath (adPath start I) J) r) n) i) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,r⟩,n⟩,i⟩);rfl
lemma game_zero (lX:Legal X) (i:I):game n r X 0 i=X i:=by
  apply Sub.ext;intro x
  rw [mem_game n r X lX]
  constructor
  · rintro ⟨y,h⟩
    simpa [h.nil] using h.leaf nil len_nil
  · intro h
    refine ⟨fun _=>x,by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(legal_auto x w1)))),rfl,?_,?_,?_⟩
    · simpa
    all_goals intro p l;exact (not_lt_of_ge (by (refine (askPath (adPath (adPath (adPath start J) n) p) _).use ?_;rintro ⟨⟨⟨_,J⟩,n⟩,p⟩);omega) l).elim
set_option maxHeartbeats 840000 in
set_option synthInstance.maxSize 2048 in
lemma game_succ (lX:Legal X) (i:I) {t:(fixed ℕ)} (tn:t<n) :
    game n r X (t+1) i=Sub.join (fun j =>
      (game n r X t (r t i j lft)⊓game n r X t (r t i j rgt))):=by
  have m := @mem_game _ _ _ _ n I J _ _ r X lX
  have tn':0<t+1:=by (refine (askPath (adPath start t) _).use ?_;rintro ⟨_,t⟩);omega
  have nn:0<n:=by (revert tn;refine (askPath (adPath (adPath start t) n) _).use ?_;rintro ⟨⟨_,t⟩,n⟩ tn);omega
  have lyS {y:Path n J→V.El ⊤} (h:Legal y) (p:Path n J) :
      Legal (fun j=>y (snoc p j lft)) :=
    legal_fun fun P _ k=>h.map (appendPlot (legal_auto J P) (legal_auto n P) (legal_auto p P) k lft)
  have lg:Legal (game n r X t) :=
    ((((((((legal_game.app (legal_auto V)).app (legal_auto n)).app (legal_auto I)).app
      (legal_auto J)).app (fun _=>plot_proof (fun _=>(inferInstance:G.Small (Path n J))))).app
      (fun _=>plot_proof (fun _=>(inferInstance:G.Small J)))).app
      (legal_auto r)).app lX).app (legal_auto t)
  have lr (b:fixed Bool):Legal (fun j=>game n r X t (r t i j b)) :=
    legal_fun fun P _ h=>lg.map (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ P)
      ((legal_ieval_const (r t i)).map h)) (legal_auto b P)))
  apply le_antisymm
  · rw [←leAt_top]
    intro x hx;obtain ⟨y,h⟩:=m.mp hx
    have ly:=h.lic
    have k:len (nil:Path n J)<t+1:=len_nil ▸ tn'
    rw [←h.nil,←h.sum nil k]
    refine Sub.sum_mem_join ?_ (lyS ly nil)
    intro j
    suffices ∀ b,(game n r X t (r t i j b)).contains (y (snoc nil j b)) from
      Sub.mem_inf.mpr ⟨this _,h.fork nil k j ▸ this _⟩
    intro b
    rw [snoc_nil,m]
    refine ⟨fun p=>y (cons j b p),by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (ly w1) (consPlot (legal_auto J w1) (legal_auto n w1) w4 (legal_auto j w1) b))))),rfl,?_,?_,?_⟩
    · rintro p rfl
      rw [←target_cons r tn]
      exact h.leaf _ (len_cons tn _ _)
    all_goals
      intro p l
      have u:len p+1<n:=by
        revert tn l;(refine (askPath (adPath (adPath (adPath (adPath start t) n) J) p) _).use ?_;rintro ⟨⟨⟨⟨_,t⟩,n⟩,J⟩,p⟩);omega
      have a:len (cons j b p)<t+1:=(len_cons (l.trans tn) _ _) ▸ by
        revert l;(refine (askPath (adPath (adPath (adPath (adPath start J) n) p) t) _).use ?_;rintro ⟨⟨⟨⟨_,J⟩,n⟩,p⟩,t⟩);omega
    · simpa only [snoc_cons u] using h.sum _ a
    · simpa only [snoc_cons u] using h.fork _ a
  · refine Sub.join_le ?_ (legal_fun fun P _ h =>
      (((Sub.legal_inf P).app (legal_auto V P)).app ((lr lft).map h)).app ((lr rgt).map h))
    intro j;rw [←leAt_top];intro x hx
    rw [Sub.mem_inf,m,m] at hx
    obtain ⟨⟨y,hy⟩,z,hz⟩:=hx
    have ly:=hy.lic;have lz:=hz.lic
    let w (k:J) (b:fixed Bool) (p:Path n J) :=
      if k=j then (if b=lft then y p else z p) else 0
    have hw k b:Win n r X t (r t i k b) (if k=j then x else 0) (w k b):=by
      unfold w
      by_cases e:k=j
      · subst k;simp only [ite_true]
        by_cases e:b=lft
        · subst b;simpa using hy
        · have:b=rgt:=by (revert e;refine (askPath (adPath start b) _).use ?_;rintro ⟨_,b⟩ e);cases b <;> simp_all
          subst b;simp only [ite_eq_right e];exact hz
      simp only [ite_eq_right e]
      refine ⟨by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(legal_auto _ w1)))),rfl,?_,?_,?_⟩ <;> simp
    let a (p:Path n J):=if len p=0 then x else w (head p j) (bit p) (tail p)
    have a0:a nil=x:=ite_eq_left len_nil
    have ac {p:Path n J} (u:len p<n) k b:a (cons k b p)=w k b p:=by
      obtain ⟨l,h,g,e⟩:=cons_props u k j b
      have:len p+1≠0:=by (refine (askPath (adPath (adPath (adPath start J) n) p) _).use ?_;rintro ⟨⟨⟨_,J⟩,n⟩,p⟩);omega
      unfold a;rw [l,ite_eq_right this,g,e,h]
    rw [m]
    suffices ∀ p,len p<t+1 →
        El.sum (fun j=>a (snoc p j lft))=a p ∧ ∀ j,a (snoc p j lft)=a (snoc p j rgt) by
      refine ⟨a,by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq w1) (legal_auto _ w1)) (lengthPlot (legal_auto J w1) (legal_auto n w1) w4)) (legal_auto _ w1)) (legal_auto x w1) (plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq w1) (legal_auto J w1)) (headPlot (legal_auto J w1) (legal_auto n w1) w4 (legal_auto j w1))) (legal_auto j w1)) (plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq w1) (legal_auto _ w1)) (bitPlot (legal_auto J w1) (legal_auto n w1) w4)) (legal_auto _ w1)) (Plot.app (ly w1) (tailPlot (legal_auto J w1) (legal_auto n w1) w4)) (Plot.app (lz w1) (tailPlot (legal_auto J w1) (legal_auto n w1) w4))) (legal_auto _ w1)))))),a0,?_,fun p l=>(this p l).1,fun p l=>(this p l).2⟩
      intro p l
      rcases cases_path p with rfl|⟨q,k,b,u,rfl⟩
      · rw [len_nil] at l;exact (tn'.ne l).elim
      rw [len_cons u] at l;rw [ac u,target_cons r u]
      obtain rfl:=add_right_cancel l
      exact (hw k b).leaf q rfl
    intro p l
    rcases cases_path p with rfl|⟨q,k,b,u,rfl⟩
    · have:len (nil:Path n J)<n:=len_nil ▸ nn
      simp only [snoc_nil,ac this,(hw _ _).nil,a0]
      rw [El.sum_eq_single j];all_goals simp
      intro a ne eq;contradiction
    rw [len_cons u] at l
    have lt:len q<t:=by (revert l;refine (askPath (adPath (adPath (adPath (adPath start J) n) q) t) _).use ?_;rintro ⟨⟨⟨⟨_,J⟩,n⟩,q⟩,t⟩ l);omega
    have un:len q+1<n:=by (revert lt tn;refine (askPath (adPath (adPath (adPath (adPath start J) n) q) t) _).use ?_;rintro ⟨⟨⟨⟨_,J⟩,n⟩,q⟩,t⟩ lt tn);omega
    have cs k' b':len (snoc q k' b')<n:=len_snoc u k' b' ▸ un
    simp only [snoc_cons un,ac u,ac (cs _ _)]
    exact ⟨(hw k b).sum _ lt,(hw k b).fork _ lt⟩
lemma game_mono (lX:Legal X) (t:(fixed ℕ)) (i k:I)
    (h:∀ p:Path n J,len p=t→X (target r p i)≤X (target r p k)) :
    game n r X t i≤game n r X t k:=by
  rw [←leAt_top]
  intro x a;rw [mem_game n r X lX] at a ⊢
  obtain ⟨y,w⟩:=a
  exact ⟨y,w.lic,w.nil,fun p l=>h p l (w.leaf p l),w.sum,w.fork⟩
set_option maxHeartbeats 480000 in
lemma game_stable (lX:Legal X) (t:(fixed ℕ)) (i:I) (g:Hom V V)
    (h:∀ j,g.image (X j)≤X j) :
    g.image (game n r X t i)≤game n r X t i:=by
  simp only [Hom.image_le] at h ⊢
  rw [←leAt_top]
  intro x a;rw [Hom.mem_preimage]
  rw [mem_game n r X lX] at a ⊢
  obtain ⟨y,w⟩:=a
  have ly:=w.lic
  refine ⟨fun p=>g (y p),by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply w1) (legal_auto V w1)) (legal_auto V w1)) (legal_auto g w1)) (Plot.app (ly w1) w4))))),congrArg _ w.nil,?_,?_,?_⟩
  · exact fun p l=>Hom.mem_preimage.mp (h _ (w.leaf p l))
  · intro p l
    have k:Legal (fun j=>y (snoc p j lft)) :=
      legal_fun fun P _ h=>ly.map (appendPlot (legal_auto J P) (legal_auto n P) (legal_auto p P) h lft)
    rw [←g.apply_sum k,w.sum p l]
  · exact fun p l j=>congrArg _ (w.fork p l j)
def single (j:J) (p:Path n J):Prop:=by
  refine pred (adPath (adPath (adPath (adPath start J) n) p) j) ?_
  exact (fun ρ=>∀ x∈ρ.1.2.1,x.1=ρ.2)
private lemma singlePlot {W:Probe} {A:W→NSA.Obj.{0}} {n:W→fixed ℕ}
    {p:∀ i,Path (n i) (A i)} {j:∀ i,A i}
    (a:Plot A) (m:Plot n) (x:Plot p) (y:Plot j) :
    Plot (fun i=>single (n i) (j i) (p i)):=by
  let Δ:=Σ t:(Σ t:(Σ _:(Σ _:Unit,Type),ℕ), {z:List (t.1.2×Bool) // z.length≤t.2}),t.1.1.2
  let U:Δ→Prop:=fun ρ=>∀ x∈ρ.1.2.1,x.1=ρ.2
  let c:W → Context Δ:=fun i=>adPath (adPath (adPath (adPath start (A i)) (n i)) (p i)) (j i)
  have hc:pathCtx c:=by
    exact (pathExtend (pathExtend (pathExtend (pathExtend pathStart a) m) x) y)
  exact plot_readProp Δ U (e:=fun i=>(c i).e) hc
set_option maxHeartbeats 440000 in
lemma game_full [Nonempty J] (lX:Legal X) (t:(fixed ℕ)) (tn:t≤n) (i:I)
    (h:∀ p:Path n J,len p=t→X (target r p i) = ⊤) :
    game n r X t i = ⊤ := by
  rw [eq_top_iff, ←leAt_top]
  intro x _
  let j:J:=Classical.ofNonempty
  have e (p:Path n J) (l:len p<t) k b:single n j (snoc p k b)↔single n j p∧k=j:=by
    have u:=l.trans_le tn
    generalize j=s
    (revert u;refine (askPath (adPath (adPath (adPath (adPath (adPath (adPath start J) n) p) k) b) s) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,J⟩,n⟩,p⟩,k⟩,b⟩,s⟩ u)
    dsimp only at u ⊢
    simp [u,or_imp,forall_and]
  rw [mem_game n r X lX]
  refine ⟨fun p=>if single n j p then x else 0,by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(plot_ite (singlePlot (legal_auto J w1) (legal_auto n w1) w4 (legal_auto j w1)) (legal_auto x w1) (legal_auto _ w1))))),ite_eq_left ?_,?_,?_,?_⟩
  · generalize j=s;(refine (askPath (adPath (adPath (adPath start J) n) s) _).use ?_;rintro ⟨⟨⟨_,J⟩,n⟩,s⟩);simp
  · intro p l;simp [h p l]
  · intro p l;simp only [e p l]
    rw [El.sum_eq_single j];simp
    intro k ne;simp [ne]
  · intro p l k;simp only [e p l]
end Tree
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {I:NSA.Obj.{0}}
structure Trace (c:Clock G) (n:(fixed ℕ)) (a b:(fixed ℕ)→I→I)
    (X:I→V.Flag) (Y:(fixed ℕ)→I→V.Flag):Prop where
  lic:Legal Y
  within (t i):(Y t i).Within 0 1
  holds {g}:(∀ i,Holds g (X i)) → ∀ t i,Holds g (Y t i)
  zero (i):(Much c.d ((Y 0 i).d (X i)^2) 1) ∧
    (n=c.L→(Much (G.res c.S) ((Y 0 i).d (X i)^2) 1))
  step (t):t<n → ∀ i,Y (t+1) i=(Y t (a t i)).mid (Y t (b t i))
namespace Trace
open OAI.NumberTheory.EllipticRank.SAM.Tree Marks
abbrev Link (I:NSA.Obj.{0}):=(Arr (fixed ℕ) ((Arr I I)))
def rule (a b:Link I) (s M:(fixed ℕ)):Rule ((ProdObj I (fixed ℕ))) (Rung M) :=
  (by refine (imPath (adPath (adPath (adPath (adPath (ad start I) M) s) b) a) _).pick ?_;exact (fun ρ t ik j d=>let m:=ρ.1.1.2*2^t;let k:=ik.2;let l:=max (k - m) (min k (min m ↑j));if d=true then (ρ.1.2 t ik.1,k - l) else (ρ.2 t ik.1,l)))
private def tRule {D:Type} {m:ℕ} (a b:ℕ→D→D) (s:ℕ) :
    ℕ→(D×ℕ)→Fin (m+1)→Bool→D×ℕ :=
  fun t ik j d =>
    let r:=s*2^t
    let k:=ik.2
    let l:=max (k - r) (min k (min r j.val))
    if d=true then (b t ik.1,k - l) else (a t ik.1,l)
private lemma tStep {D:Type} {m:ℕ} (a b:ℕ→D→D) (s:ℕ)
    (q:List (Fin (m+1)×Bool)) (i:D) (k l:ℕ) (h:k≤l) :
    let x:=target' (tRule a b s) q (i,k)
    let y:=target' (tRule a b s) q (i,l)
    x.1=y.1∧x.2≤y.2∧(k=0→x.2=0):=by
  dsimp only
  induction q generalizing i k l with
  | nil=>exact ⟨rfl,h,id⟩
  | cons z q ih =>
    rcases z with ⟨j,d⟩
    cases d <;> simp only [target',tRule,Bool.false_eq_true, ↓reduceIte] <;>
      refine (fun e=>⟨e.1,e.2.1,fun k0=>e.2.2 ?_⟩) (ih _ _ _ (by omega)) <;> omega
private lemma tRep {Γ:Type*} {ctx:Context Γ}
    {D:Γ→Type} (hI:Val ctx I D)
    {M:fixed ℕ} {R:Γ→ℕ} (hM:Val ctx M R)
    {s:fixed ℕ} {S:Γ→ℕ} (hs:Val ctx s S)
    {b:Link I} {B:∀ z,ℕ→D z→D z} (hb:Val ctx b B)
    {a:Link I} {A:∀ z,ℕ→D z→D z} (ha:Val ctx a A)
    {n:fixed ℕ} {N:Γ→ℕ} (hn:Val ctx n N)
    {p:Path n (Rung M)} {P:∀ z, { l:List (Fin (R z+1)×Bool) // l.length≤N z }}
    (hp:Val ctx p P) {i:I} {E:∀ z,D z} (hi:Val ctx i E)
    {k:fixed ℕ} {K:Γ→ℕ} (hk:Val ctx k K) :
    Val ctx (target (rule a b s M) p (ipair i k)) (a:=fun z=>D z×ℕ)
      (fun z=>target' (tRule (A z) (B z) (S z)) (P z).val (E z,K z)):=by
  constructor
  intro j x h
  have hl:Rep j (rule a b s M) (α:=fun z=>ℕ→(D (x z)×ℕ)→Fin (R (x z)+1)→Bool→D (x z)×ℕ)
      (fun z=>tRule (A (x z)) (B (x z)) (S (x z))) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty (hI.get h)) (hM.get h)) (hs.get h)) (hb.get h)) (ha.get h))
  exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ models_empty (rep_prod (hI.get h) (rep_std _ ℕ)))
    (rep_hfin (Lift.rep_map₂ (· + ·) (hM.get h) (rep_std _ (1:ℕ))))) hl)
    (hn.get h)) (hp.get h)) (rep_ipair (hI.get h) (rep_std _ ℕ) (hi.get h) (hk.get h)))
private lemma tFst {Γ:Type*} {ctx:Context Γ} {D:Γ→Type}
    (hi:Val ctx I D) {z:ProdObj I (fixed ℕ)} {E:∀ t,D t×ℕ} (hz:Val ctx z E) :
    Val ctx (ifst z) (fun t=>(E t).1):=⟨fun h=>rep_ifst (hi.get h) (rep_std _ ℕ) (hz.get h)⟩
private lemma tSnd {Γ:Type*} {ctx:Context Γ} {D:Γ→Type}
    (hi:Val ctx I D) {z:ProdObj I (fixed ℕ)} {E:∀ t,D t×ℕ} (hz:Val ctx z E) :
    Val ctx (isnd z) (fun t=>(E t).2):=⟨fun h=>rep_isnd (hi.get h) (rep_std _ ℕ) (hz.get h)⟩
private lemma tLe {Γ:Type*} {ctx:Context Γ}
    {k l:fixed ℕ} {K L:Γ→ℕ} (hk:Val ctx k K) (hl:Val ctx l L) :
    Rel ctx (k≤l) (fun t=>K t≤L t) :=
  ⟨fun h=>rep_truth (Lift.rep_map₂ (· ≤ ·) (hk.get h) (hl.get h))⟩
set_option maxHeartbeats 720000 in
lemma target_properties (a b:Link I) (s M n:(fixed ℕ)) (p:Path n (Rung M))
    (i:I) (k l:(fixed ℕ)) (h:k≤l) :
    let x:=target (rule a b s M) p (ipair i k)
    let y:=target (rule a b s M) p (ipair i l)
    ifst x=ifst y∧isnd x ≤ isnd y∧(k=0→isnd x=0):=by
  dsimp
  revert h
  let ctx:=(adPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath start I) M) s) b) a) n) p) i) k) l)
  have hI:Val ctx I (fun z=>z.1.1.1.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.1.1.1.2⟩
  have hM:Val ctx M (fun z=>z.1.1.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.1.1.2⟩
  have hs:Val ctx s (fun z=>z.1.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.1.2⟩
  have hb:Val ctx b (fun z=>z.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.2⟩
  have ha:Val ctx a (fun z=>z.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.2⟩
  have hn:Val ctx n (fun z=>z.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.2⟩
  have hp:Val ctx p (fun z=>z.1.1.1.2):=⟨fun h=>h.1.1.1.2⟩
  have hi:Val ctx i (fun z=>z.1.1.2):=⟨fun h=>h.1.1.2⟩
  have hk:Val ctx k (fun z=>z.1.2):=⟨fun h=>h.1.2⟩
  have hl:Val ctx l (fun z=>z.2):=⟨fun h=>h.2⟩
  have x:=tRep hI hM hs hb ha hn hp hi hk
  have y:=tRep hI hM hs hb ha hn hp hi hl
  refine (askPath ctx _ ⟨_,impV (tLe hk hl) (andV (eqV (tFst hI x) (tFst hI y))
    (andV (tLe (tSnd hI x) (tSnd hI y)) (impV (eqV hk (constV (x:=(0:ℕ))))
    (eqV (tSnd hI x) (constV (x:=(0:ℕ)))))) )⟩).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,M⟩,s⟩,b⟩,a⟩,n⟩,p⟩,i⟩,k⟩,l⟩ h
  exact tStep (m:=M) a b s p.val i k l h
set_option maxHeartbeats 450000 in
private lemma tBranch {Γ:Type*} {ctx:Context Γ}
    {D:Γ→Type} (hI:Val ctx I D)
    {M:fixed ℕ} {R:Γ→ℕ} (hM:Val ctx M R)
    {s:fixed ℕ} {S:Γ→ℕ} (hs:Val ctx s S)
    {b:Link I} {B:∀ z,ℕ→D z→D z} (hb:Val ctx b B)
    {a:Link I} {A:∀ z,ℕ→D z→D z} (ha:Val ctx a A)
    {t:fixed ℕ} {T:Γ→ℕ} (ht:Val ctx t T)
    {i:I} {E:∀ z,D z} (hi:Val ctx i E)
    {k:fixed ℕ} {K:Γ→ℕ} (hk:Val ctx k K)
    {u:Rung M} {U:∀ z,Fin (R z+1)} (hu:Val ctx u U) :
    rule a b s M t (ipair i k) u lft=ipair (a t i) (left (s*2^t) k (hval u)) ∧
    rule a b s M t (ipair i k) u rgt=ipair (b t i) (right (s*2^t) k (hval u)):=by
  obtain ⟨j,x,h⟩:=ctx.ok
  have hl:Rep j (rule a b s M) (α:=fun z=>ℕ→(D (x z)×ℕ)→Fin (R (x z)+1)→Bool→D (x z)×ℕ)
      (fun z=>tRule (A (x z)) (B (x z)) (S (x z))) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty (hI.get h)) (hM.get h)) (hs.get h)) (hb.get h)) (ha.get h))
  have hn:=rep_std j ℕ
  have h₁:=hI.get h
  have h₂:=rep_prod h₁ hn
  have hr:=Lift.rep_map₂ (· + ·) (hM.get h) (rep_std j (1:ℕ))
  have hf:=rep_hfin hr
  have h₃:=rep_arr (rep_std j Bool) h₂
  have h₄:=rep_arr hf h₃
  have h₅:=rep_ieval hn (rep_arr h₂ h₄) hl (ht.get h)
  have h₆:=rep_ieval h₂ h₄ h₅ (rep_ipair h₁ hn (hi.get h) (hk.get h))
  have h₇:=rep_ieval hf h₃ h₆ (hu.get h)
  have htk:=Lift.rep_map₂ (· * ·) (hs.get h)
    (Lift.rep_map₂ (fun a b:ℕ=>a^b) (rep_std j (2:ℕ)) (ht.get h))
  have hv:=rep_hval hr (hu.get h)
  have hleft:=Lift.rep_map₂ max (Lift.rep_map₂ (· - ·) (hk.get h) htk)
    (Lift.rep_map₂ min (hk.get h) (Lift.rep_map₂ min htk hv))
  have hright:=Lift.rep_map₂ (· - ·) (hk.get h) hleft
  have ha₁:=rep_ieval h₁ h₁ (rep_ieval hn (rep_arr h₁ h₁) (ha.get h) (ht.get h)) (hi.get h)
  have hb₁:=rep_ieval h₁ h₁ (rep_ieval hn (rep_arr h₁ h₁) (hb.get h) (ht.get h)) (hi.get h)
  constructor
  · exact ((rep_ieval (rep_std j Bool) h₂ h₇ (rep_std j false)).eq_iff
      (rep_ipair h₁ hn ha₁ hleft)).mpr (Filter.Eventually.of_forall fun _=>rfl)
  · exact ((rep_ieval (rep_std j Bool) h₂ h₇ (rep_std j true)).eq_iff
      (rep_ipair h₁ hn hb₁ hright)).mpr (Filter.Eventually.of_forall fun _=>rfl)
private lemma rule_step (a b:Link I) (s M t:fixed ℕ) (i:I) (k:fixed ℕ) (j:Rung M) :
    rule a b s M t (ipair i k) j lft=ipair (a t i) (left (s*2^t) k (hval j)) ∧
    rule a b s M t (ipair i k) j rgt=ipair (b t i) (right (s*2^t) k (hval j)):=by
  let ctx:=(adPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath start I) M) s) b) a) t) i) k) j)
  have hI:Val ctx I (fun z=>z.1.1.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.1.1.2⟩
  have hM:Val ctx M (fun z=>z.1.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.1.2⟩
  have hs:Val ctx s (fun z=>z.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.2⟩
  have hb:Val ctx b (fun z=>z.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.2⟩
  have ha:Val ctx a (fun z=>z.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.2⟩
  have ht:Val ctx t (fun z=>z.1.1.1.2):=⟨fun h=>h.1.1.1.2⟩
  have hi:Val ctx i (fun z=>z.1.1.2):=⟨fun h=>h.1.1.2⟩
  have hk:Val ctx k (fun z=>z.1.2):=⟨fun h=>h.1.2⟩
  have hj:Val ctx j (fun z=>z.2):=⟨fun h=>h.2⟩
  exact tBranch hI hM hs hb ha ht hi hk hj
variable (c:Clock G)
private lemma oneL:1≤(c.L:fixed ℝ) :=
  (c.L_trigger.1.lt_of_mod (Grow.refl _) (trop_hnatCast _)).le
private lemma oneT:1≤(c.t:fixed ℝ):=by
  rw [c.t_trigger]
  exact one_le_mul_of_one_le_of_one_le (oneL c)
    (c.g_inf.lt_of_mod (Grow.refl _) (trop_hnatCast _)).le
private lemma cmpT:Grow 2 (c.t:fixed ℝ) ((c.t:fixed ℝ)^2) :=
  Grow.of_nonneg_le (trop_hnatCast _) (by
    rw [sq];exact le_mul_of_one_le_left (trop_hnatCast _) (oneT c))
set_option maxHeartbeats 420000 in
private lemma size [c.Fast] (n:(fixed ℕ)) (w:(Grow 2 ((n:(fixed ℝ))) c.t))
    (t:(fixed ℕ)) (h1:(Grow 2 ((t:(fixed ℝ))) ((c.t:(fixed ℝ))^2)))
    (h2:(Grow 2 ((t:(fixed ℝ))*n) ((c.t:(fixed ℝ))^2))) :
    let M:=((2:(fixed ℕ))^t)*2^n
    G.Small (Rung M)∧G.Small (Path n (Rung M)):=by
  let M:=((2:(fixed ℕ))^t)*2^n
  have e:M=2^(t+n):=by unfold M;(refine (askPath (adPath (ad start t) n) _).use ?_;rintro ⟨⟨_,t⟩,n⟩);exact (Nat.pow_add _ _ _).symm
  change G.Small (Rung M)∧G.Small (Path n (Rung M))
  have m:G.Mod M:=by
    rw [e]
    apply c.depth
    rw [hnatCast_add]
    exact h1.add (w.trans (cmpT c))
  constructor
  · apply Scale.small_hFin
    rw [hnatCast_add,hnatCast_one];exact m.add G.mod_one
  apply small
  rw [hcard_hFin]
  have h:((M+1)*2+1)^n≤2^((t+n+3)*n):=by
    rw [e];generalize t+n=a
    (refine (askPath (adPath (ad start a) n) _).use ?_;rintro ⟨⟨_,a⟩,n⟩)
    change ((2^a+1)*2+1)^n≤2^((a+3)*n)
    rw [pow_mul,pow_add]
    apply Nat.pow_le_pow_left
    have:0<2^a:=by positivity
    norm_num;omega
  have z:Grow 2 (3:Hy ℝ) 1:=by simpa using nat_bdd 3
  have d:=c.depth ((t+n+3)*n) (by
    rw [hnatCast_mul,hnatCast_add,hnatCast_add,hnatCast_ofNat,add_mul,add_mul,←sq]
    exact (h2.add (w.pow 2)).add ((z.leftOne _).trans (w.trans (cmpT c))))
  exact Scale.Mod.of_between d (trop_hnatCast _) ((hnatCast_le (α:=ℝ)).mpr h)
private lemma large {x y:Hy ℝ} (mx:G.Mod x) (my:G.Mod y) (h:Much x 1 y) :
    Much (G.res x) 1 (G.res y):=by
  intro e
  change Grow (G.res x).val (G.res y).val 1 at e
  have u:=((Scale.res_approx mx).shrink mx).grow (Grow.selfBound _)
  exact h (((Scale.res_approx my).shrink mx).symm.grow (e.expand u))
private lemma drop {x:G.R} {y:Hy ℝ} {z v:G.R} (m:G.Mod y)
    (h:Much x 1 (G.res y)) (b:Grow x v 1) (hz:0≤z)
    (l:z≤G.res y⁻¹^2*v):Much x z 1:=by
  have u:¬ G.Tiny y:=by
    intro e
    have a:G.res y=0:=by
      rw [← G.res_zero]
      exact (Scale.res_eq_iff m G.mod_zero).mpr (by
        change Much G.v (y-0) 1
        simpa [Scale.Tiny] using e)
    exact h.nonzero a
  rw [Scale.res_inv m u] at l
  have e:=h.mul_cancel_right (inv_ne_zero h.nonzero)
  rw [one_mul,mul_inv_cancel₀ h.nonzero] at e
  have q:=e.mul_bounded (e.grow.mulOne b)
  rw [←mul_assoc,←sq] at q
  exact (Grow.of_nonneg_le hz l).trans_much q
set_option maxHeartbeats 1450000 in
set_option synthInstance.maxSize 2048 in
lemma run [c.Fast] (n:(fixed ℕ)) (w:(Grow 2 ((n:(fixed ℝ))) c.t))
    (a b:Link I) (X:I→V.Flag) (lX:Legal X) (bX:∀ i,(X i).Within 0 1)
    (vol:(Grow c.d V.dim 1)) :
    ∃ Y,Trace c n (fun t i=>a t i) (fun t i=>b t i) X Y:=by
  obtain ⟨s,light,kind⟩ :
      ∃ s,(G.Small (Rung (s*2^n))∧G.Small (Path n (Rung (s*2^n)))) ∧
        (s=c.M∨s=c.S∧n≠c.L):=by
    by_cases h:n=c.L
    · subst n
      refine ⟨c.M,size c _ w (c.L*c.g^2) ?_ ?_,Or.inl rfl⟩
      · rw [hnatCast_mul,hnatCast_pow,c.t_trigger,mul_pow]
        exact Grow.of_nonneg_le (mul_nonneg (trop_hnatCast _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (by
            rw [sq];exact le_mul_of_one_le_left (trop_hnatCast _) (oneL c)) (sq_nonneg _))
      · rw [hnatCast_mul,hnatCast_pow,c.t_trigger]
        exact Grow.of_abs_le (by rw [show (c.L:Hy ℝ)*(c.g:Hy ℝ)^2*c.L=((c.L:Hy ℝ)*c.g)^2 by ring])
    · refine ⟨c.S,size c _ w c.t (cmpT c) ?_,Or.inr ⟨rfl,h⟩⟩
      rw [sq]
      exact (Grow.refl _).mul w
  let m (t:(fixed ℕ)):=s*2^(min t n)
  let M:=s*2^n
  have sp:0<s:=by
    apply (hnatCast_lt (α:=ℝ)).mp
    rw [hnatCast_zero]
    rcases kind with rfl|⟨rfl,_⟩
    · exact c.posM
    · exact zero_lt_one.trans (c.S_trigger.2.lt_of_mod (Grow.refl _) (trop_hnatCast _))
  have m0:m 0=s:=by unfold m;(refine (askPath (adPath (ad start s) n) _).use ?_;rintro ⟨⟨_,s⟩,n⟩);simp
  have bound t:m t≤M:=by unfold m M;(refine (askPath (adPath (adPath (ad start s) t) n) _).use ?_;rintro ⟨⟨⟨_,s⟩,t⟩,n⟩);gcongr ; simp
  have:G.Small (Rung M):=light.1
  have:G.Small (Path n (Rung M)):=light.2
  let U (q:(ProdObj I (fixed ℕ))):=(X (ifst q)).cut (tick s (isnd q))
  have lU:Legal U:=legal_fun fun P _ h =>
    (((Flag.legal_cut P).app (legal_auto V P)).app (lX.map (legal_ifst.map h))).app
      ((tickLegal.map (legal_auto s P)).app (legal_isnd.map h))
  let r:=rule a b s M
  let A t i k:=game n r U (min t n) (ipair i k)
  have prop:=target_properties a b s M n
  have lg:Legal (game n r U) :=
    (((((((legal_game.app (legal_auto V)).app (legal_auto n)).app (legal_auto (ProdObj I (fixed ℕ)))).app
      (legal_auto (Rung M))).app (fun _=>plot_proof (fun _=>(inferInstance:G.Small (Path n (Rung M)))))).app
      (fun _=>plot_proof (fun _=>(inferInstance:G.Small (Rung M))))).app
      (legal_auto r)).app lU
  have la:Legal A:=by
    refine legal_fun fun _ _ ht=>plot_fun fun _ u _ hi=>plot_fun fun P v _ hk => ?_
    exact (lg.map (Lift.plot_map₂ min ((ht.reindex u).reindex v) (legal_auto n P))).app
      ((legal_ipair.map (hi.reindex v)).app hk)
  have lm:Legal m:=legal_fun fun P _ ht =>
    Lift.plot_map₂ (· * ·) (legal_auto s P)
      (Lift.plot_map₂ (fun a b:ℕ=>a^b) (legal_auto (2:fixed ℕ) P)
        (Lift.plot_map₂ min ht (legal_auto n P)))
  have mk t i:Marks (m t) (A t i):=by
    refine ⟨?_,(la.app (legal_auto t)).app (legal_auto i),?_,?_⟩
    · unfold m;(revert sp;refine (askPath (adPath (adPath (ad start s) t) n) _).use ?_;rintro ⟨⟨⟨_,s⟩,t⟩,n⟩ sp);positivity
    · intro k l h;apply game_mono _ _ _ lU
      intro p _
      obtain ⟨e,g,_⟩:=prop p i k l h
      unfold U;rw [e]
      apply Flag.antitone
      have hmon:Monotone (tick s):=by
        intro u v h
        revert h
        refine (askPath (adPath (adPath (ad start s) u) v) _).use ?_
        rintro ⟨⟨⟨_,s⟩,u⟩,v⟩ h
        gcongr
      exact hmon g
    · apply game_full _ _ _ lU _ (min_le_right ..)
      intro p _;unfold U
      apply (bX _).low
      rw [(prop p i 0 0 le_rfl).2.2 rfl]
      (refine (askPath (ad start s) _).use ?_;rintro ⟨_,s⟩);simp
  let Y t i:=(mk t i).flag M
  have y t i:Shows (m t) (A t i) (Y t i):=(mk t i).shows M (bound _)
  have lY:Legal Y:=by
    refine legal_fun fun _ _ ht=>plot_fun fun P u _ hi => ?_
    exact ((((((Marks.legal_flag P).app (legal_auto V P)).app (legal_auto M P)).app
       (lm.map (ht.reindex u))).app ((la.map (ht.reindex u)).app hi)).app
       (plot_proof _)).app (plot_proof _)
  refine ⟨Y,lY,fun t i=>(y t i).within,?_,?_,?_⟩
  · intro g hx t i
    apply (y t i).holds
    intro k;apply game_stable _ _ _ lU
    intro q;exact hx _ _
  · intro i
    have u:=y 0 i
    rw [m0] at u
    have h k:A 0 i k=(X i).cut (tick s k):=by
      unfold A;rw [min_eq_left (by (refine (askPath (ad start n) _).use ?_;rintro ⟨_,n⟩);omega),game_zero n r U lU];simp [U]
    have l:=u.round (bX i) h
    have mq:=Grow.of_not_flip c.q_trigger.1
    have ms:=Grow.of_not_flip c.S_trigger.1
    have qs:Much c.d 1 (G.res c.S):=large mq ms c.S_trigger.2
    have sm:=large ms c.modM c.M_trigger.2
    rcases kind with rfl|⟨rfl,ne⟩
    · constructor
      · exact drop c.modM (sm.shrink (Grow.of_not_flip qs)) vol (sq_nonneg _) l
      intro;exact drop c.modM sm (vol.expand (Grow.of_not_flip qs)) (sq_nonneg _) l
    · exact ⟨drop ms qs vol (sq_nonneg _) l,fun h=>(ne h).elim⟩
  · intro t tn i
    have mt:m t=s*2^t:=by unfold m;rw [min_eq_left tn.le]
    have tn':t+1≤n:=by (revert tn;refine (askPath (adPath (ad start t) n) _).use ?_;rintro ⟨⟨_,t⟩,n⟩ tn);omega
    have j:m (t+1)=2*m t:=by
      rw [mt];unfold m;rw [min_eq_left tn'];(refine (askPath (adPath (ad start s) t) _).use ?_;rintro ⟨⟨_,s⟩,t⟩)
      change s*2^(t+1)=2*(s*2^t)
      rw [pow_succ];ring
    have z:=y (t+1) i
    rw [j] at z
    apply (y t _).merge M (y t _) z (bound t)
    intro k
    unfold A
    rw [min_eq_left tn',min_eq_left tn.le,game_succ n r U lU _ tn,mt]
    apply congrArg Sub.join
    funext j
    unfold r
    rw [(rule_step a b s M t i k j).1,(rule_step a b s M t i k j).2]
end Trace
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {I J:NSA.Obj.{0}}
variable {n:(fixed ℕ)}
open Deck
abbrev Policy (n:(fixed ℕ)) (I J:NSA.Obj.{0}) :=
  (Arr (fixed ℕ) ((Arr (Deck n J) ((Arr J ((Arr I I)))))))
structure Cast (c:Clock G) (j₀:J)
    (a b:(fixed ℕ)→Deck n J→J→I→I)
    (X:I→V.Flag) (Y:(fixed ℕ)→Deck n J→I→V.Flag):Prop where
  lic:Legal Y
  within (t x i):(Y t x i).Within 0 1
  holds {g}:(∀ i,Holds g (X i)) → ∀ t x i,Holds g (Y t x i)
  zero (x i):(Much c.d ((Y 0 x i).d (X i)^2) 1)
  sharp (x i):n=c.L→(Much (G.res c.S) ((Y 0 x i).d (X i)^2) 1)
  base (x y):Y 0 x=Y 0 y
  step (t):t<n → ∀ x j i,
    Y (t+1) (write x t j) i =
      (Y t x (a t (cap j₀ x t) j i)).mid (Y t x (b t (cap j₀ x t) j i))
namespace Cast
def link (j₀:J) (a:Policy n I J):Trace.Link ((ProdObj (Deck n J) I)) :=
  (by refine (imPath (adPath (adPath (adPath (adPath (ad start n) J) I) j₀) a) _).pick ?_;exact (fun ρ t p=>let x:=fun i:Fin ρ.1.1.1.1.2=>if i.val<t then p.1 i else ρ.1.2;(x,ρ.2 t x (if h:t<ρ.1.1.1.1.2 then p.1 ⟨t,h⟩ else ρ.1.2) p.2)))
set_option maxHeartbeats 640000 in
lemma run (c:Clock G) [c.Fast] (w:(Grow 2 ((n:(fixed ℝ))) c.t))
    (j₀:J) (a b:Policy n I J) (X:I→V.Flag)
    (lX:Legal X) (bX:∀ i,(X i).Within 0 1) (vol:(Grow c.d V.dim 1)) :
    ∃ Y,Cast c j₀ (fun t x j i=>a t x j i) (fun t x j i=>b t x j i) X Y:=by
  obtain ⟨y,h⟩:=Trace.run c n w (link j₀ a) (link j₀ b) (fun p=>X (isnd p))
    (legal_fun fun _ _ h=>lX.map (legal_isnd.map h)) (fun p=>bX _) vol
  have:=h.lic
  have lc:Legal (fun t x=>cap j₀ (n:=n) x t):=by
    refine legal_fun fun _ _ ht=>plot_fun fun P u _ hx => ?_
    unfold cap
    refine plot_read _ _ _ ?_
    exact plot_push _ _ (plot_push _ _ (plot_push _ _
      (legal_auto _ P) (ht.reindex u)) hx) (legal_auto j₀ P)
  refine ⟨fun t x i=>y t (ipair (cap j₀ x t) i), ?_,fun _ _ _=>h.within ..,
    fun {g} hx _ _ _=>h.holds (fun p=>hx _) _ _,fun x i => ?_,fun x i => ?_, ?_, ?_⟩
  · refine legal_fun fun _ _ ht=>plot_fun fun _ u _ hx=>plot_fun fun P v _ hi => ?_
    have d:=(ht.reindex u).reindex v
    exact (this.map d).app ((legal_ipair.map ((lc.map d).app (hx.reindex v))).app hi)
  · simpa using (h.zero (ipair (cap j₀ x 0) i)).1
  · simpa using (h.zero (ipair (cap j₀ x 0) i)).2
  · intro x z;funext i
    have e:cap j₀ x 0=cap j₀ z 0:=by (refine (askPath (adPath (adPath (adPath (adPath (ad start n) J) x) j₀) z) _).use ?_;rintro ⟨⟨⟨⟨⟨_,n⟩,J⟩,x⟩,j₀⟩,z⟩);simp
    rw [e]
  intro t tn x j i
  have e (p:Policy n I J) z:link j₀ p t (ipair z i) =
      ipair (cap j₀ z t) (p t (cap j₀ z t) (get j₀ z t) i):=by (refine (askPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath (ad start n) J) I) j₀) p) t) z) i) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,n⟩,J⟩,I⟩,j₀⟩,p⟩,t⟩,z⟩,i⟩);rfl
  have l:t<t+1:=by (refine (askPath (ad start t) _).use ?_;rintro ⟨_,t⟩);omega
  rw [h.step t tn,e,e,cap_cap _ _ l.le,get_cap _ _ l,cap_write,get_write _ _ tn]
end Cast
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
open Deck
lemma mid_self (X:V.Flag):X.mid X=X:=by
  apply HX.Obj.Flag.ext;intro t
  rw [Flag.mid,Flag.cut_scale (by norm_num)]
  apply le_antisymm
  · rw [Flag.cut_add_le]
    intro a b l
    rcases le_total a b with h|h
    · exact inf_le_right.trans (X.antitone (by linarith only [l,h]))
    · exact inf_le_left.trans (X.antitone (by linarith only [l,h]))
  · simpa using Flag.le_cut_add (X:=X) (Y:=X) (show t/(1/2)≤t+t by linarith)
set_option maxHeartbeats 440000 in
lemma flag_const (F:(fixed ℕ)→V.Flag) (lF:Legal F)
    {a b:(fixed ℕ)} (h:a≤b) (m:G.Mod b)
    (st:∀ i,a ≤ i→i<b→F (i+1)=F i):F b=F a:=by
  apply HX.Obj.Flag.ext;intro t
  have k (U:V.Sub):((F b).cut t⊓U).dim=((F a).cut t⊓U).dim:=by
    let f (i:(fixed ℕ)):=((F (a+i)).cut t⊓U).dim
    have l:Legal f:=by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Sub.legal_dim w1) (legal_auto V w1)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf w1) (legal_auto V w1)) (Plot.app (Plot.app (Plot.app (Flag.legal_cut w1) (legal_auto V w1)) (Plot.app (lF w1) (Lift.plot_map₂ (· + ·) (legal_auto a w1) w4))) (legal_auto t w1))) (legal_auto U w1))))))
    have s (i:(fixed ℕ)) (r:i<b-a):f (i+1)=f i:=by
      unfold f
      rw [← add_assoc,st _ (by (refine (askPath (adPath (ad start a) i) _).use ?_;rintro ⟨⟨_,a⟩,i⟩);omega) (by (revert r;refine (askPath (adPath (adPath (ad start i) b) a) _).use ?_;rintro ⟨⟨⟨_,i⟩,b⟩,a⟩ r);omega)]
    have mm:G.Mod (b-a:(fixed ℕ)):=by
      have:b-a≤b:=by (refine (askPath (adPath (ad start b) a) _).use ?_;rintro ⟨⟨_,b⟩,a⟩);omega
      exact Scale.Mod.of_between m (trop_hnatCast _) ((hnatCast_le (α:=ℝ)).mpr this)
    have e:=(l.descend mm (fun i r=>(s i r).le)).antisymm (l.ascend mm (fun i r=>(s i r).ge))
    simpa [f,show a+(b-a)=b by (revert h;refine (askPath (adPath (ad start a) b) _).use ?_;rintro ⟨⟨_,a⟩,b⟩ h);omega] using e
  trans (F b).cut t⊓(F a).cut t
  · symm;apply Sub.eq_of_le_of_dim_ge inf_le_left;rw [inf_comm,←k,inf_idem]
  · apply Sub.eq_of_le_of_dim_ge inf_le_right;rw [k,inf_idem]
variable {n:(fixed ℕ)} {I J:NSA.Obj.{0}}
abbrev Op (I J:NSA.Obj.{0}):=(Arr I ((Arr J I)))
structure DAG (c:Clock G) (r:(Arr I (fixed ℕ))) (a b:Op I J)
    (X:I→V.Flag) (Y:Deck n J→I→V.Flag):Prop where
  lic:Legal Y
  within (x i):(Y x i).Within 0 1
  zero (x i):r i=0→(Much c.d ((Y x i).d (X i)^2) 1)
  fresh (x t j i):t<n → r i≤t→Y (write x t j) i=Y x i
  step (x t j i):t<n → r i=t+1 → r (a i j)≤t → r (b i j)≤t →
    Y (write x t j) i=(Y x (a i j)).mid (Y x (b i j))
def DAG.policy (n:(fixed ℕ)) (r:(Arr I (fixed ℕ))) (a:Op I J):Policy n I J :=
  (by refine (imPath (adPath (adPath (adPath (adPath (ad start n) J) I) r) a) _).pick ?_;exact (fun ρ t x j i=>if ρ.1.2 i=t+1 then ρ.2 i j else i))
lemma Clock.modT (c:Clock G):G.Mod c.t:=by
  have h (u:fixed ℕ):u≤2^u:=by
    refine (askPath (ad start u) _).use ?_
    rintro ⟨_,u⟩
    exact (Nat.lt_two_pow_self (n:=u)).le
  exact Scale.Mod.of_between (Grow.of_not_flip c.S_trigger.1)
    (trop_hnatCast _) (hnatCast_le.mpr (h _))
set_option maxHeartbeats 550000 in
private lemma policyCore {Γ:Type*} {ctx:Context Γ} {n:fixed ℕ}
    {N:Γ→ℕ} (hn:Val ctx n N) {B:Γ→Type} (hJ:Val ctx J B)
    {A:Γ→Type} (hI:Val ctx I A) {r:Arr I (fixed ℕ)} {R:∀ z,A z→ℕ}
    (hr:Val ctx r R) {d:Op I J} {D:∀ z,A z→B z→A z} (hd:Val ctx d D)
    {t:fixed ℕ} {T:Γ→ℕ} (ht:Val ctx t T)
    {x:Deck n J} {X:∀ z,Fin (N z)→B z} (hx:Val ctx x X)
    {j:J} {U:∀ z,B z} (hj:Val ctx j U)
    {i:I} {E:∀ z,A z} (hi:Val ctx i E) :
    DAG.policy n r d t x j i=if r i=t+1 then d i j else i:=by
  obtain ⟨w,Z,h⟩:=ctx.ok
  have c:=rep_std w ℕ
  have e:=hI.get h
  have f:=hJ.get h
  have k:=rep_arr f (rep_arr e e)
  have l:=rep_arr (rep_hfin (hn.get h)) f
  have p:Rep w (DAG.policy n r d)
      (α:=fun a=>ℕ→(Fin (N (Z a))→B (Z a)) →
        B (Z a)→A (Z a)→A (Z a))
      (fun a t _ j i=>if R (Z a) i=t+1 then D (Z a) i j else i) :=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty (hn.get h)) f) e) (hr.get h)) (hd.get h))
  have pt:=rep_ieval c (rep_arr l k) p (ht.get h)
  have px:=rep_ieval l k pt (hx.get h)
  have pj:=rep_ieval f (rep_arr e e) px (hj.get h)
  have pi:=rep_ieval e e pj (hi.get h)
  have u:=(rep_ieval e c (hr.get h) (hi.get h)).eq_iff
    (Lift.rep_map₂ (· + ·) (ht.get h) (rep_std w (1:ℕ)))
  by_cases q:r i=t+1
  · rw [ite_eq_left q]
    have v:=rep_ieval f e (rep_ieval e (rep_arr f e) (hd.get h) (hi.get h)) (hj.get h)
    exact (pi.eq_iff v).mpr ((u.mp q).mono fun _ r=>ite_eq_left r)
  · rw [ite_eq_right q]
    exact (pi.eq_iff (hi.get h)).mpr (((tr_not _ _ u).mp q).mono fun _ r=>ite_eq_right r)
private lemma policy_apply (n:fixed ℕ) (r:Arr I (fixed ℕ)) (d:Op I J) (t:fixed ℕ) (x:Deck n J) (j:J) (i:I) :
    DAG.policy n r d t x j i=if r i=t+1 then d i j else i:=by
  let ctx:=(adPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath start n) J) I) r) d) t) x) j) i)
  have hn:Val ctx n (fun z=>z.1.1.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.1.1.2⟩
  have hJ:Val ctx J (fun z=>z.1.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.1.2⟩
  have hI:Val ctx I (fun z=>z.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.2⟩
  have hr:Val ctx r (fun z=>z.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.2⟩
  have hd:Val ctx d (fun z=>z.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.2⟩
  have ht:Val ctx t (fun z=>z.1.1.1.2):=⟨fun h=>h.1.1.1.2⟩
  have hx:Val ctx x (fun z=>z.1.1.2):=⟨fun h=>h.1.1.2⟩
  have hj:Val ctx j (fun z=>z.1.2):=⟨fun h=>h.1.2⟩
  have hi:Val ctx i (fun z=>z.2):=⟨fun h=>h.2⟩
  exact policyCore hn hJ hI hr hd ht hx hj hi
set_option maxHeartbeats 680000 in
lemma DAG.run (c:Clock G) [c.Fast] [Nonempty J] (w:(Grow 2 ((n:(fixed ℝ))) c.t))
    (r:(Arr I (fixed ℕ))) (a b:Op I J) (X:I→V.Flag)
    (lX:Legal X) (bX:∀ i,(X i).Within 0 1) (vol:(Grow c.d V.dim 1)) :
    ∃ Y:Deck n J→I→V.Flag,DAG c r a b X Y:=by
  classical
  let z:J:=Classical.ofNonempty
  obtain ⟨y,h⟩:=Cast.run c w z (policy n r a) (policy n r b) X lX bX vol
  have:=h.lic
  have step:=h.step
  have p:=policy_apply (J:=J) n r
  simp only [p] at step
  have fixed x t j i (tn:t<n) (l:r i≤t) :
      y (t+1) (write x t j) i=y t x i:=by
    have:r i≠t+1:=by (revert l;refine (askPath (adPath (adPath (adPath (ad start I) r) i) t) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,r⟩,i⟩,t⟩ l);dsimp only at l ⊢; omega
    rw [step t tn,ite_eq_right this,ite_eq_right this,mid_self]
  have eq t x i (le:t≤n) (l:r i≤t):y n x i=y t x i:=by
    refine flag_const (fun s=>y s x i) (by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (this w1) w4) (legal_auto x w1)) (legal_auto i w1)))))) le ((w.expand (Grow.twoBound G.v)).trans c.modT) ?_
    intro s ts sn
    simpa only [write_get] using fixed x s (get z x s) i sn (l.trans ts)
  refine ⟨y n,by exact (fun w0=>(Plot.app (this w0) (legal_auto n w0))),h.within n,?_,?_,?_⟩
  · intro x i e
    rw [eq 0 x i (by (refine (askPath (ad start n) _).use ?_;rintro ⟨_,n⟩);omega) e.le]
    exact h.zero x i
  · intro x t j i tn l
    rw [eq (t+1) _ _ (by (revert tn;refine (askPath (adPath (ad start t) n) _).use ?_;rintro ⟨⟨_,t⟩,n⟩ tn);omega) (by (revert l;refine (askPath (adPath (adPath (adPath (ad start I) r) i) t) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,r⟩,i⟩,t⟩ l);dsimp only at l ⊢; omega),
      fixed x t j i tn l,eq t x i tn.le l]
  · intro x t j i tn e u v
    rw [eq (t+1) _ _ (by (revert tn;refine (askPath (adPath (ad start t) n) _).use ?_;rintro ⟨⟨_,t⟩,n⟩ tn);omega) e.le,
      step t tn,ite_eq_left e,ite_eq_left e,eq t x _ tn.le u,eq t x _ tn.le v]
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
namespace Keys
open scoped Classical
open Mask
variable (X:C.Obj) {k:(fixed ℕ)} [G.Small (HFin k)]
omit [G.Small (HFin k)] in
private lemma boardLeg (p:IPred (HFin k)) :
    Legal (fun i:HFin k=>if i∈p then (⊤ : X.Sub) else ⊥) :=
  legal_fun fun P _ h=>plot_ite (legal_truth.map ((legal_ieval_const p).map h))
    (legal_auto (⊤ : X.Sub) P) (legal_auto (⊥ : X.Sub) P)
def board:Screen (HFin k) (Stage X k) where
  atSet p:=Sub.pi fun i=>if i∈p then ⊤ else ⊥
  legal_atSet:=by exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi w1) (legal_auto _ w1)) (plot_proof _)) (plot_fun (fun w5 _ w7 _=>(legal_auto X w5)))) (plot_fun (fun w5 w6 w7 w8=>(plot_ite (Plot.app (legal_truth w5) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval w5) (legal_auto _ w5)) (legal_auto _ w5)) (Plot.app (Plot.asLegal w4 w5) (Plot.app (legal_ieval_const w6 w5) (plot_id w5)))) w8)) (legal_auto _ w5) (legal_auto _ w5))))))))
  full:=by simp;exact Sub.pi_top (by exact (fun w0=>(plot_fun (fun w1 _ w3 _=>(legal_auto X w1)))))
  empty:=by simp
  cap h:=by
    rw [←Sub.pi_inf (legalK X) (boardLeg X _) (boardLeg X _)]
    congr 1
    funext
    simp only [h];split_ifs <;> simp_all
  cup h:=by
    rw [←Sub.pi_sup (legalK X) (boardLeg X _) (boardLeg X _)]
    congr 1
    funext
    simp only [h];split_ifs <;> simp_all
lemma image_eval (p:IPred (HFin k)) (i:HFin k) :
    (Hom.eval _ i).image ((board X).atSet p)=if i∈p then ⊤ else ⊥ :=
  Hom.image_eval_pi (legalK X) (boardLeg X p)
def early (i:Stop k):IPred (HFin k):=(by refine (imPath (adPath (ad start k) i) _).pick ?_;exact (fun ρ a=>a.val<ρ.2.val))
omit [G.Small (HFin k)] in
@[simp] theorem mem_early (a:HFin k) (i:Stop k) :
    a∈early i↔hval a<hval i:=by (refine (askPath (adPath (adPath (ad start k) i) a) _).use ?_;rintro ⟨⟨⟨_,k⟩,i⟩,a⟩);rfl
def left (i:Stop k):=(board X).atSet (early i)
def right (i:Stop k):=(board X).atSet (Mask.inv (early i))
def band (j i:Stop k):=left X i⊓right X j
lemma legal_left:Legal (left X (k:=k)):=by unfold left;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Screen.legal_atSet _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))
lemma legal_right:Legal (right X (k:=k)):=by unfold right;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Screen.legal_atSet _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ w1) w4))))))))
lemma legal_band:Legal (band X (k:=k)):=by unfold band;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Plot.app (Sub.legal_inf w5) (legal_auto _ w5)) (Plot.app (legal_left X w5) w8)) (Plot.app (legal_right X w5) (w4.reindex w6))))))))
lemma mono {i j:Stop k} (le:hval j≤hval i):left X j≤left X i :=
  (board X).mono (by simp;exact fun _ h=>h.trans_le le)
lemma full:left X (finalStop k) = ⊤ :=
  (board X).all (by
    intro a;rw [mem_early,val_finalStop]
    refine (askPath (adPath (adPath start k) a) _).use ?_
    exact fun t=>t.2.isLt)
lemma empty {i:Stop k} (e:hval i=0):left X i = ⊥ :=
  (board X).none (by
    intro a;rw [mem_early,e]
    refine (askPath (adPath (adPath start k) a) _).use ?_
    exact fun t=>Nat.not_lt_zero _)
lemma apart (i:Stop k):left X i⊓right X i = ⊥ :=
  ((board X).cap (t:=IPred.emptyP) (by simp)).symm.trans (board X).empty
lemma cover (i:Stop k):left X i⊔right X i = ⊤ :=
  ((board X).cup (t:=IPred.fullP) (by simp;grind)).symm.trans (board X).full
set_option maxHeartbeats 610000 in
lemma left_dim (i:Stop k) :
    (left X i).dim=index G i*X.dim:=by
  let f (n:(fixed ℕ)):=G.res (min n (hval i):(fixed ℕ))*X.dim
  have m n:G.Mod (min n (hval i):(fixed ℕ)):=by
    exact Scale.Mod.of_between (stop_mod (G:=G) i) (trop_hnatCast _)
      (hnatCast_le.mpr (min_le_right ..))
  have lf:Legal f:=by
    let r:=fun n=>G.res (min n (hval i):(fixed ℕ))
    have:Legal r:=G.legal_res_of_mod (legal_fun fun P _ h =>
      Lift.plot_map (fun n:ℕ=>(n:ℝ)) (Lift.plot_map₂ min h (legal_auto (hval i) P))) m
    change Legal (fun n=>r n*X.dim)
    exact (fun w0=>(plot_fun (fun w1 _ w3 w4=>(Plot.app (Plot.app (Scale.legal_mul w1) (Plot.app (this w1) w4)) (legal_auto _ w1)))))
  rw [show index G i*X.dim=f k - f 0 by
    simp [index,f,min_eq_right (stop_le i)] , ←lf.sum_step]
  change (Sub.pi _).dim=_
  rw [Sub.dim_pi _ (legalK X) (boardLeg X _)]
  congr 1;funext j
  unfold f;simp only [mem_early];split
  · next h =>
      rw [min_eq_left (show hval j+1≤_ by (revert h;refine (askPath (adPath (adPath (ad start k) j) i) _).use ?_;rintro ⟨⟨⟨_,k⟩,j⟩,i⟩ h);omega),
        min_eq_left h.le,hnatCast_add,hnatCast_one,Scale.res_add]
      · rw [Sub.dim_top,Scale.res_one];ring
      · simpa [min_eq_left h.le] using m (hval j)
      · exact G.mod_one
  · next h =>
      rw [min_eq_right (show _≤hval j+1 by (revert h;refine (askPath (adPath (adPath (ad start k) j) i) _).use ?_;rintro ⟨⟨⟨_,k⟩,j⟩,i⟩ h);omega),
        min_eq_right (not_lt.mp h),sub_self,Sub.dim_bot]
variable {X}
def stock (U:(Stage X k).Sub) (i:Stop k):=(left X i⊓U).dim
lemma legal_stock:Legal (stock (X:=X) (k:=k)):=by unfold stock;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun w5 w6 _ w8=>(Plot.app (Plot.app (Sub.legal_dim w5) (legal_auto _ w5)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf w5) (legal_auto _ w5)) (Plot.app (legal_left X w5) w8)) (w4.reindex w6))))))))
variable (U:(Stage X k).Sub)
lemma diagonal (i:Stop k):band X i i = ⊥ := apart X i
lemma band_bound {i j:Stop k} (le:hval j≤hval i) :
    (band X j i⊓U).dim ≤ stock U i - stock U j:=by
  let A:=band X j i⊓U
  let B:=left X j⊓U
  have e:A⊓B = ⊥ := bot_unique (by
    rw [←apart X j]
    exact le_inf (inf_le_right.trans inf_le_left)
      (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  rw [le_sub_iff_add_le,stock,stock]
  change A.dim+B.dim≤_
  rw [←Sub.dim_inf_add_sup,e,Sub.dim_bot,zero_add]
  exact Sub.dim_mono (sup_le (inf_le_inf inf_le_left le_rfl)
    (inf_le_inf (mono X le) le_rfl))
variable (X)
lemma band_last (j:Stop k) :
    (band X j (finalStop k)).dim=(Stage X k).dim - index G j*X.dim:=by
  have h:=Sub.dim_inf_add_sup (left X j) (right X j)
  rw [apart,cover,Sub.dim_bot,Sub.dim_top,left_dim] at h
  rw [band,full,top_inf_eq];linarith only [h]
def key (j:HFin k):Hom X (Stage X k):=Hom.single (fun _=>X) j
lemma legal_key:Legal (key X (k:=k)):=by unfold key;exact (fun _=>(plot_fun (fun w1 _ _ w4=>(Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single w1) (legal_auto _ w1)) (plot_proof _)) (plot_fun (fun w5 _ _ _=>(legal_auto X w5)))) w4))))
lemma key_inj (j:HFin k):(key X j).Injective:=by
  intro _ _ _ h
  unfold key at h
  have z:=congrArg (fun x=>El.eval x j) h
  rwa [Hom.eval_single_self (legalK X),Hom.eval_single_self (legalK X)] at z
lemma band_key (i:Stop k) (j:HFin k) (e:hval i=hval j+1) :
    band X (prev i) i≤(key X j).range:=by
  rw [band,left,right,←(board X).cap (fun _=>mem_cap)]
  unfold board
  dsimp only
  rw [Sub.pi_eq_join (legalK X) (boardLeg X _)]
  refine Sub.join_le ?_ (legal_fun fun P _ h =>
    ((((Hom.legal_image P).app (legal_auto X P)).app (legal_auto (Stage X k) P)).app
      ((legal_key X).map h)).app ((boardLeg X _).map h))
  intro b
  split
  · next h =>
      have:b=j:=by
        simp only [mem_cap,mem_early,mem_inv,val_prev,e] at h
        revert h
        refine (askPath (adPath (adPath (adPath start k) b) j) _).use ?_
        rintro ⟨⟨⟨_,k⟩,b⟩,j⟩ h
        change b.val<j.val+1 ∧ ¬ b.val<(j.val+1) - 1 at h
        exact Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h.1)
          (Nat.le_of_not_lt (by simpa only [Nat.add_sub_cancel] using h.2)))
      subst b;exact le_rfl
  · simp
end Keys
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {c:Clock G} {P:(fixed ℝ)} {I:NSA.Obj.{0}}
structure OK (c:Clock G) (P:(fixed ℝ)):Prop where
  low:2≤P
  mod:(Grow ((c.q:(fixed ℝ))) P 1)
lemma OK.modG (v:OK c P):G.Mod P:=v.mod.expand (Grow.of_not_flip c.q_trigger.1)
lemma OK.res (v:OK c P):2≤G.res P∧(Grow c.d (G.res P) 1):=by
  constructor
  · simpa only [Scale.res_ofNat] using (Scale.res_le_iff (G:=G) (x:=2) (Grow.twoBound _) v.modG).mpr (.of_le v.low)
  · have m:G.Mod (c.q:fixed ℝ):=Grow.of_not_flip c.q_trigger.1
    have e:Grow c.d.val (c.q:fixed ℝ) 1 :=
      ((Scale.res_approx m).symm.shrink c.d.mod).grow (Grow.selfBound _)
    exact ((Scale.res_approx v.modG).shrink c.d.mod).grow (v.mod.expand e)
def initial (P:(fixed ℝ)):=10*P^2
lemma OK.initial_room (v:OK c P):Room c (initial P):=by
  refine ⟨?_,?_⟩
  unfold initial
  nlinarith only [v.low]
  · unfold initial
    have t:=Grow.twoBound (c.S:fixed ℝ)
    have ten:Grow (c.S:fixed ℝ) 10 1:=by
      convert (t.powOne 3).add t using 1
      norm_num
    exact ten.mulOne ((v.mod.expand (Grow.of_not_flip c.S_trigger.2)).powOne 2)
def readout (c:Clock G) (P:(fixed ℝ)) (i:I) (off:(fixed ℝ)):Meter I :=
  (by refine (imPath (adPath (adPath (adPath (adPath (ad start I) P) c.M) i) off) _).pick ?_;exact (fun ρ x => ⌊2*ρ.1.1.1.2 * ↑ρ.1.1.2*(x ρ.1.2+ρ.2)⌋₊))
def seedRay (c:Clock G) (P:(fixed ℝ)):(Arr I (Ray I)) :=
  (by refine (imPath (adPath (adPath (ad start I) P) c.M) _).pick ?_;exact (fun ρ i=>(fun x => ⌊2*ρ.1.2 * ↑ρ.2*(x i+2*ρ.1.2)⌋₊, fun x => ⌊2*ρ.1.2 * ↑ρ.2*(x i+ρ.1.2)⌋₊)))
lemma seed_eq (i:I) :
    seedRay c P i=ipair (readout c P i (2*P)) (readout c P i P):=by
  (refine (askPath (adPath (adPath (adPath (ad start I) P) c.M) i) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,P⟩,pc2⟩,i⟩);rfl
namespace OK
variable (v:OK c P) (i:I) {x y z:Page I} {off:(fixed ℝ)}
include v
lemma bills (hx:fits P x) (l:P≤off) (r:off≤2*P) :
    0≤2*P*c.M*(x i+off) - (readout c P i off x:(fixed ℝ)) ∧
    2*P*c.M*(x i+off) - (readout c P i off x:(fixed ℝ))≤1 ∧
    (readout c P i off x:(fixed ℝ)) ≤ initial P*c.M:=by
  have a:=abs_le.mp (fits_iff.mp hx i)
  have p:=v.low
  unfold initial
  (revert p a l r;refine (askPath (adPath (adPath (adPath (adPath (adPath (ad start P) I) x) i) off) c.M) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,P⟩,I⟩,x⟩,i⟩,off⟩,pc5⟩ p a l r)
  dsimp only
  push_cast at *
  have z:0≤P:=by linarith
  have n:0≤2*P*pc5*(x i+off) :=
    mul_nonneg (by positivity) (by linarith)
  refine ⟨sub_nonneg.mpr (Nat.floor_le n),sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le,
    (Nat.floor_le n).trans ?_⟩
  calc
    _≤2*P*pc5*(5*P):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _=_:=by ring
lemma pose:Pose c P (initial P) (seedRay c P i):=by
  rw [seed_eq]
  have p:=v.low
  have l:P≤2*P:=by linarith
  constructor
  · intro x hx;simpa using (v.bills i hx l le_rfl).2.2
  · intro x hx;simpa using (v.bills i hx le_rfl l).2.2
  intro x y z hx hy hz gap
  have hp:0<P:=by linarith
  have pm:0<2*P*c.M:=mul_pos (mul_pos two_pos hp) c.posM
  have e:=mul_le_mul_of_nonneg_left (gap i) pm.le
  rw [unit,mul_assoc (2*P) (c.M:(fixed ℝ)) (c.M:(fixed ℝ))⁻¹,
    mul_inv_cancel₀ c.posM.ne',mul_one,←abs_of_nonneg pm.le,
    ←abs_mul] at e
  have b:2*P+2 ≤ initial P:=by unfold initial;nlinarith only [p]
  simp
  rw [abs_le];constructor <;> linarith only [abs_le.mp e,b,
    v.bills i hx l le_rfl,v.bills i hy le_rfl l,v.bills i hz le_rfl l]
lemma resolution (hx:fits P x) (hy:fits P y)
    (e:ifst (seedRay c P i) x ≤ ifst (seedRay c P i) y+c.M) :
    x i - y i≤P⁻¹:=by
  rw [seed_eq] at e;simp at e
  have r:=(hnatCast_le (α:=ℝ)).mpr e
  rw [hnatCast_add] at r
  have p:=v.low
  have hp:0<P:=by linarith
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos two_pos hp) c.posM)).mp
  rw [mul_right_comm (2*P) _ P⁻¹,mul_assoc 2 P P⁻¹,mul_inv_cancel₀ hp.ne']
  have l:P≤2*P:=by linarith
  linarith only [r,v.bills i hx l le_rfl,v.bills i hy l le_rfl,
    c.oneM]
end OK
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
variable {c:Clock G} {I:NSA.Obj.{0}} {P B:(fixed ℝ)}
abbrev Rays (c:Clock G) (I:NSA.Obj.{0}):=Deck c.q (Ray I)
abbrev Coeff (c:Clock G) (n:(fixed ℕ)):=Deck c.q (HFin n)
def overlay (W:Rays c I) (b:Deck c.q (fixed ℕ)):Ray I :=
  (by refine (imPath (adPath (adPath (adPath (adPath (ad start I) c.q) c.S) b) W) _).pick ?_;exact (fun ρ=>(fun x => ∑ i,ρ.1.1.2*ρ.1.2 i*(ρ.2 i).1 x,fun x => ∑ i,ρ.1.1.2*ρ.1.2 i*(ρ.2 i).2 x)))
private def dotRay (c:Clock G) (b a:Deck c.q (fixed ℕ)):fixed ℕ:=by
  refine (imPath (adPath (adPath (adPath (adPath start c.q) c.S) b) a) _).pick ?_
  exact (fun z => ∑ i,z.1.1.2*z.1.2 i*z.2 i)
private def colL (W:Rays c I) (x:Page I):Deck c.q (fixed ℕ):=by
  refine (imPath (adPath (adPath (adPath (adPath start I) c.q) W) x) _).pick ?_
  exact (fun z i=>(z.1.2 i).1 z.2)
private def colR (W:Rays c I) (x:Page I):Deck c.q (fixed ℕ):=by
  refine (imPath (adPath (adPath (adPath (adPath start I) c.q) W) x) _).pick ?_
  exact (fun z i=>(z.1.2 i).2 z.2)
private lemma colL_read (W:Rays c I) (x:Page I) (i:HFin c.q) :
    colL W x i=ifst (W i) x:=by
  refine (askPath (adPath (adPath (adPath (adPath (adPath start I) c.q) W) x) i) _).use ?_
  intro;rfl
private lemma colR_read (W:Rays c I) (x:Page I) (i:HFin c.q) :
    colR W x i=isnd (W i) x:=by
  refine (askPath (adPath (adPath (adPath (adPath (adPath start I) c.q) W) x) i) _).use ?_
  intro;rfl
private lemma overlay_eval_L (W:Rays c I) (b:Deck c.q (fixed ℕ)) (x:Page I) :
    ifst (overlay W b) x=dotRay c b (colL W x):=by
  refine (askPath (adPath (adPath (adPath (adPath (adPath (adPath start I) c.q) c.S) b) W) x) _).use ?_
  intro;rfl
private lemma overlay_eval_R (W:Rays c I) (b:Deck c.q (fixed ℕ)) (x:Page I) :
    isnd (overlay W b) x=dotRay c b (colR W x):=by
  refine (askPath (adPath (adPath (adPath (adPath (adPath (adPath start I) c.q) c.S) b) W) x) _).use ?_
  intro;rfl
def bigger (c:Clock G) (n:(fixed ℕ)) (B:(fixed ℝ)) :=
  (c.q:(fixed ℝ))*(c.S*((n:(fixed ℝ))+1)*B)
lemma Room.bigger (r:Room c B) {n:(fixed ℕ)} (m:(Grow ((c.S:(fixed ℝ))) ((n:(fixed ℝ))) 1)) :
    Room c (bigger c n B):=by
  unfold OAI.NumberTheory.EllipticRank.SAM.bigger
  constructor
  · have hq:=(c.q_trigger.2.lt_of_mod (Grow.refl 1) (trop_hnatCast _)).le
    have hS:=(c.S_trigger.2.lt_of_mod (Grow.refl 1) (trop_hnatCast _)).le
    exact one_le_mul_of_one_le_of_one_le hq (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hS (le_add_of_nonneg_left (trop_hnatCast _))) r.low)
  · exact (Grow.of_not_flip c.S_trigger.2).mulOne
      (((Grow.selfBound _).mulOne (m.add (Grow.refl 1))).mulOne r.mod)
private lemma sum_uniform {n:ℕ} {f:Fin n→ℝ} {b:ℝ} (h:∀ i,f i≤b) :
    ∑ i,f i≤n*b:=by simpa using Finset.sum_le_card_nsmul Finset.univ f b (fun i _=>h i)
private lemma dotBoundStd {q s n:ℕ} {b u:Fin q→ℕ} {B:ℝ}
    (cap:∀ i,b i≤n+1) (h:∀ i,(u i:ℝ)≤B) :
    ((∑ i,s*b i*u i:ℕ):ℝ)≤q*(s*((n:ℝ)+1)*B):=by
  push_cast
  apply sum_uniform;intro i
  refine mul_le_mul ?_ (h i) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by positivity)
private lemma dotLawStd {q s n:ℕ} {b u v w:Fin q→ℕ} {B:ℝ}
    (cap:∀ i,b i≤n+1)
    (h:∀ i, |(u i:ℝ) - ((v i:ℝ)+(w i:ℝ))| ≤ B) :
    |((∑ i,s*b i*u i:ℕ):ℝ) - (((∑ i,s*b i*v i:ℕ):ℝ) +
      ((∑ i,s*b i*w i:ℕ):ℝ))| ≤ q*(s*((n:ℝ)+1)*B):=by
  push_cast
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_uniform;intro i
  rw [←mul_add,←mul_sub,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤(s:ℝ)*(b i:ℝ))]
  refine mul_le_mul ?_ (h i) (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by positivity)
private lemma dRep {p:NSA.ShelfModel.Stage}
    {Q S:Sample→ℕ} (hq:Rep p c.q Q) (hs:Rep p c.S S)
    {b u:Deck c.q (fixed ℕ)} {F U:∀ z,Fin (Q z)→ℕ}
    (hb:Rep p b F) (hu:Rep p u U) :
    Rep p (dotRay c b u) (fun z => ∑ i,S z*F z i*U z i) :=
  rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
    (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty hq) hs) hb) hu)
private lemma dCast {p:NSA.ShelfModel.Stage} {n:fixed ℕ}
    {N:Sample→ℕ} (hn:Rep p n N) :
    Rep p (n:fixed ℝ) (fun z=>(N z:ℝ)) :=
  Lift.rep_map (fun a:ℕ=>(a:ℝ)) hn
private lemma dBig {p:NSA.ShelfModel.Stage} {n:fixed ℕ}
    {Q S N:Sample→ℕ} (hq:Rep p c.q Q) (hs:Rep p c.S S)
    (hn:Rep p n N) {D:Sample→ℝ} (hB:Rep p B D) :
    Rep p (bigger c n B) (fun z=>(Q z:ℝ)*((S z:ℝ)*((N z:ℝ)+1)*D z)) :=
  Lift.rep_map₂ (· * ·) (dCast hq) (Lift.rep_map₂ (· * ·)
    (Lift.rep_map₂ (· * ·) (dCast hs) (Lift.rep_map₂ (· + ·) (dCast hn)
    (rep_std p (1:ℝ)))) hB)
private lemma dCap {p:NSA.ShelfModel.Stage} {q n:fixed ℕ}
    {Q N:Sample→ℕ} (hq:Rep p q Q) (hn:Rep p n N)
    {b:Deck q (fixed ℕ)} {F:∀ z,Fin (Q z)→ℕ} (hb:Rep p b F) :
    Tr p (∀ i,b i≤n+1) (fun z=>∀ i,F z i≤N z+1) :=
  tr_all _ _ _ (fun z i=>F z i≤N z+1) (rep_hfin hq) (fun _ r _ h =>
    rep_truth (Lift.rep_map₂ (· ≤ ·)
      (rep_ieval (rep_hfin (hq.reidx r)) (rep_std _ ℕ) (hb.reidx r) h)
      (Lift.rep_map₂ (· + ·) (hn.reidx r) (rep_std _ (1:ℕ)))))
private lemma dDev {p:NSA.ShelfModel.Stage} {u v w:fixed ℕ}
    {U V W:Sample→ℕ} (hu:Rep p u U) (hv:Rep p v V) (hw:Rep p w W) :
    Rep p (|(u:fixed ℝ) - ((v:fixed ℝ)+(w:fixed ℝ))| : fixed ℝ)
      (fun z => |(U z:ℝ) - ((V z:ℝ)+(W z:ℝ))|):=by
  simp only [abs_eq_max_neg]
  have h:=Lift.rep_map₂ (· - ·) (dCast hu) (Lift.rep_map₂ (· + ·) (dCast hv) (dCast hw))
  exact Lift.rep_map₂ max h (Lift.rep_map (fun z => -z) h)
private lemma dBound {p:NSA.ShelfModel.Stage} {q:fixed ℕ}
    {Q:Sample→ℕ} (hq:Rep p q Q) {D:Sample→ℝ} (hB:Rep p B D)
    {u:Deck q (fixed ℕ)} {U:∀ z,Fin (Q z)→ℕ}
    (hu:Rep p u U) :
    Tr p (∀ i,(u i:fixed ℝ)≤B) (fun z=>∀ i,(U z i:ℝ)≤D z) :=
  tr_all _ _ _ (fun z i=>(U z i:ℝ)≤D z) (rep_hfin hq) (fun _ r _ h =>
    rep_truth (Lift.rep_map₂ (· ≤ ·)
      (dCast (rep_ieval (rep_hfin (hq.reidx r)) (rep_std _ ℕ) (hu.reidx r) h))
      (hB.reidx r)))
private lemma dotBoundPrim {p:NSA.ShelfModel.Stage} {n:fixed ℕ} {b u:Deck c.q (fixed ℕ)}
    {Q S N:Sample→ℕ} {D:Sample→ℝ} {F U:∀ z,Fin (Q z)→ℕ}
    (q:Rep p c.q Q) (s:Rep p c.S S) (hn:Rep p n N) (hB:Rep p B D)
    (hb:Rep p b F) (hu:Rep p u U)
    (cap:∀ i,b i≤n+1) (h:∀ i,(u i:fixed ℝ)≤B) :
    (dotRay c b u:fixed ℝ)≤bigger c n B:=by
  have t:=dCast (dRep (c:=c) q s hb hu)
  apply (rep_truth (Lift.rep_map₂ (· ≤ ·) t (dBig (c:=c) q s hn hB))).mpr
  filter_upwards [(dCap q hn hb).mp cap,(dBound q hB hu).mp h] with a e f
  exact dotBoundStd e f
private lemma dotBound {n:fixed ℕ} {b u:Deck c.q (fixed ℕ)}
    (cap:∀ i,b i≤n+1) (h:∀ i,(u i:fixed ℝ)≤B) :
    (dotRay c b u:fixed ℝ)≤bigger c n B:=by
  let ctx:=(adPath (adPath (adPath (adPath (adPath (adPath start c.q) c.S) n) b) u) B)
  have hq₀:Val ctx c.q (fun z=>z.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.2⟩
  have hs₀:Val ctx c.S (fun z=>z.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.2⟩
  have hn₀:Val ctx n (fun z=>z.1.1.1.2):=⟨fun h=>h.1.1.1.2⟩
  have hb₀:Val ctx b (fun z=>z.1.1.2):=⟨fun h=>h.1.1.2⟩
  have hu₀:Val ctx u (fun z=>z.1.2):=⟨fun h=>h.1.2⟩
  have hB₀:Val ctx B (fun z=>z.2):=⟨fun h=>h.2⟩
  obtain ⟨p,Z,hZ⟩:=ctx.ok
  exact dotBoundPrim (c:=c) (hq₀.get hZ) (hs₀.get hZ) (hn₀.get hZ)
    (hB₀.get hZ) (hb₀.get hZ) (hu₀.get hZ) cap h
private lemma dLaw {p:NSA.ShelfModel.Stage} {q:fixed ℕ}
    {Q:Sample→ℕ} (hq:Rep p q Q) {D:Sample→ℝ} (hB:Rep p B D)
    {u v w:Deck q (fixed ℕ)} {U V W:∀ z,Fin (Q z)→ℕ}
    (hu:Rep p u U) (hv:Rep p v V) (hw:Rep p w W) :
    Tr p (∀ i, |(u i:fixed ℝ) - ((v i:fixed ℝ)+(w i:fixed ℝ))| ≤ B) (fun z=>∀ i, |(U z i:ℝ) - ((V z i:ℝ)+(W z i:ℝ))| ≤ D z) :=
  tr_all _ _ _ (fun z i => |(U z i:ℝ) - ((V z i:ℝ)+(W z i:ℝ))| ≤ D z) (rep_hfin hq) (fun _ r _ h =>
    rep_truth (Lift.rep_map₂ (· ≤ ·)
      (dDev (rep_ieval (rep_hfin (hq.reidx r)) (rep_std _ ℕ) (hu.reidx r) h)
        (rep_ieval (rep_hfin (hq.reidx r)) (rep_std _ ℕ) (hv.reidx r) h)
        (rep_ieval (rep_hfin (hq.reidx r)) (rep_std _ ℕ) (hw.reidx r) h))
      (hB.reidx r)))
private lemma dotLawPrim {p:NSA.ShelfModel.Stage} {n:fixed ℕ} {b u v w:Deck c.q (fixed ℕ)}
    {Q S N:Sample→ℕ} {D:Sample→ℝ} {F U V W:∀ z,Fin (Q z)→ℕ}
    (q:Rep p c.q Q) (s:Rep p c.S S) (hn:Rep p n N) (hB:Rep p B D)
    (hb:Rep p b F) (hu:Rep p u U) (hv:Rep p v V) (hw:Rep p w W)
    (cap:∀ i,b i≤n+1) (h:∀ i, |(u i:fixed ℝ) - ((v i:fixed ℝ)+(w i:fixed ℝ))| ≤ B) :
    |(dotRay c b u:fixed ℝ) - ((dotRay c b v:fixed ℝ)+(dotRay c b w:fixed ℝ))| ≤ bigger c n B:=by
  have t:=dDev (dRep (c:=c) q s hb hu) (dRep (c:=c) q s hb hv) (dRep (c:=c) q s hb hw)
  apply (rep_truth (Lift.rep_map₂ (· ≤ ·) t (dBig (c:=c) q s hn hB))).mpr
  filter_upwards [(dCap q hn hb).mp cap,(dLaw q hB hu hv hw).mp h] with a e f
  exact dotLawStd e f
private lemma dotLaw {n:fixed ℕ} {b u v w:Deck c.q (fixed ℕ)}
    (cap:∀ i,b i≤n+1) (h:∀ i, |(u i:fixed ℝ) - ((v i:fixed ℝ)+(w i:fixed ℝ))| ≤ B) :
    |(dotRay c b u:fixed ℝ) - ((dotRay c b v:fixed ℝ)+(dotRay c b w:fixed ℝ))| ≤ bigger c n B:=by
  let ctx:=(adPath (adPath (adPath (adPath (adPath (adPath (adPath (adPath start c.q) c.S) n) b) u) v) w) B)
  have hq₀:Val ctx c.q (fun z=>z.1.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.1.2⟩
  have hs₀:Val ctx c.S (fun z=>z.1.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.1.2⟩
  have hn₀:Val ctx n (fun z=>z.1.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.1.2⟩
  have hb₀:Val ctx b (fun z=>z.1.1.1.1.2):=⟨fun h=>h.1.1.1.1.2⟩
  have hu₀:Val ctx u (fun z=>z.1.1.1.2):=⟨fun h=>h.1.1.1.2⟩
  have hv₀:Val ctx v (fun z=>z.1.1.2):=⟨fun h=>h.1.1.2⟩
  have hw₀:Val ctx w (fun z=>z.1.2):=⟨fun h=>h.1.2⟩
  have hB₀:Val ctx B (fun z=>z.2):=⟨fun h=>h.2⟩
  obtain ⟨p,Z,hZ⟩:=ctx.ok
  exact dotLawPrim (c:=c) (hq₀.get hZ) (hs₀.get hZ) (hn₀.get hZ)
    (hB₀.get hZ) (hb₀.get hZ) (hu₀.get hZ) (hv₀.get hZ) (hw₀.get hZ) cap h
private lemma raw {W:Rays c I} (pose:∀ i,Pose c P B (W i))
    (n:(fixed ℕ)) (b:Deck c.q (fixed ℕ)) (cap:∀ i,b i≤n+1) :
    Pose c P (bigger c n B) (overlay W b):=by
  constructor
  · intro x hx
    rw [overlay_eval_L]
    have h:∀ i,(colL W x i:fixed ℝ)≤B*c.M:=by
      intro i;rw [colL_read];exact (pose i).left hx
    simpa only [bigger,mul_assoc] using (dotBound (c:=c) cap h)
  · intro x hx
    rw [overlay_eval_R]
    have h:∀ i,(colR W x i:fixed ℝ)≤B*c.M:=by
      intro i;rw [colR_read];exact (pose i).right hx
    simpa only [bigger,mul_assoc] using (dotBound (c:=c) cap h)
  · intro x y z hx hy hz e
    rw [overlay_eval_L,overlay_eval_R,overlay_eval_R]
    apply dotLaw (c:=c) cap
    intro i
    rw [colL_read,colR_read,colR_read]
    exact (pose i).law hx hy hz e
variable {n:(fixed ℕ)}
def charge (b:Coeff c n):Deck c.q (fixed ℕ):=(by refine (imPath (adPath (adPath (ad start c.q) n) b) _).pick ?_;exact (fun ρ i=>(ρ.2 i).val+1))
def merge (W:Rays c I) (b:Coeff c n):=overlay W (charge b)
def testRay (W:Rays c I) (b:Coeff c n) (j:HFin c.q) (t:(fixed ℕ)) :=
  overlay W (Deck.write (charge b) (hval j) t)
lemma merge_pose {W:Rays c I} (pose:∀ i,Pose c P B (W i)) (b:Coeff c n) :
    Pose c P (bigger c n B) (merge W b) :=
  raw pose _ _ (by
    intro i
    refine (askPath (adPath (adPath (adPath (adPath start c.q) n) b) i) _).use ?_
    rintro ⟨⟨⟨⟨_,q⟩,n⟩,b⟩,i⟩
    exact Nat.succ_le_succ (b i).isLt.le)
lemma test_pose {W:Rays c I} (pose:∀ i,Pose c P B (W i))
    (b:Coeff c n) (j:HFin c.q) {t:(fixed ℕ)} (ht:t≤n+1) :
    Pose c P (bigger c n B) (testRay W b j t) :=
  raw pose _ _ (by
    intro i
    revert ht
    refine (askPath (adPath (adPath (adPath (adPath (adPath (adPath start t) n) c.q) j) b) i) _).use ?_
    rintro ⟨⟨⟨⟨⟨⟨_,t⟩,n⟩,q⟩,j⟩,b⟩,i⟩ ht
    dsimp only
    split
    · exact ht
    · exact Nat.succ_le_succ (b i).isLt.le)
lemma merge_write (W:Rays c I) (b:Coeff c n) (j:HFin c.q) (t:HFin n) :
    merge W (Deck.write b (hval j) t)=testRay W b j (hval t+1):=by
  unfold merge testRay;congr 1
  (refine (askPath (adPath (adPath (adPath (adPath (ad start c.q) n) j) t) b) _).use ?_;rintro ⟨⟨⟨⟨⟨_,pc0⟩,n⟩,j⟩,t⟩,b⟩);funext;dsimp;split <;> rfl
private lemma delta_sum {k:ℕ} (j:Fin k) {f g:Fin k→ℕ} {d:ℕ}
    (h:∀ i,f i=g i+if i=j then d else 0) :
    ∑ i,f i=(∑ i,g i)+d:=by simp [h,Finset.sum_add_distrib]
lemma test_succ (W:Rays c I) (b:Coeff c n) (j:HFin c.q) (t:(fixed ℕ)) (x:Page I) :
    ifst (testRay W b j (t+1)) x =
    ifst (testRay W b j t) x+c.S*ifst (W j) x:=by
  unfold testRay
  rw [overlay_eval_L,overlay_eval_L,←colL_read W x j]
  generalize charge b=u
  generalize colL W x=a
  refine (askPath (adPath (adPath (adPath (adPath (adPath (adPath start c.q) c.S) j) t) u) a) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,q⟩,s⟩,j⟩,t⟩,u⟩,a⟩
  dsimp only
  apply delta_sum j;intro i;dsimp
  by_cases e:i=j
  · subst i;simp;ring
  · simp [e,Fin.val_inj]
end OAI.NumberTheory.EllipticRank.SAM
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open Pin21
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
abbrev Land (I:Type):=∀ c:A.Chip,c.P.Rack I
def earth (I):A.Land I:=fun c=>lanes I c.P.O
def sea (I):A.Land I:=fun c=>lanes I (c.P.crate c.D.k c.D.d)
variable {A} {I:Type} {c:A.Chip}
abbrev Chip.Vec (c:A.Chip) (I:Type):=I→c.P.F
def landLe (X Y:A.Land I):=X≤Y
def landInf (X Y:A.Land I):A.Land I:=X⊓Y
def landSup (X Y:A.Land I):A.Land I:=X⊔Y
def landHas (X:A.Land I) (x:c.Vec I):=x∈X c
def vecAdd (x y:c.Vec I):c.Vec I:=x+y
def vecSub (x y:c.Vec I):c.Vec I:=x-y
def vecNeg (x:c.Vec I):c.Vec I := -x
def vecZero:c.Vec I:=0
end Atlas
end OAI.NumberTheory.RankCircuits.Square
end
namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon
namespace Build
open Computable Polynomial
abbrev Data:=(A×A)×(ℕ×ℕ)×PtCode×List PtCode×List A
abbrev Data.g (w:Data):=w.1.1
abbrev Data.a (w:Data):=w.1.2
abbrev Data.d (w:Data):=w.2.1.1
abbrev Data.s (w:Data):=w.2.1.2
abbrev Data.r (w:Data):=w.2.2.1
abbrev Data.ps (w:Data):=w.2.2.2.1
abbrev Data.mu (w:Data):=w.2.2.2.2
def translate (g x:A) (t:Input):Input :=
 (g,subA x t.2.1,subA x t.2.2.1,subA x t.2.2.2.1,subA x t.2.2.2.2.1,subA x t.2.2.2.2.2)
def baseCheck (T:Ops) (l g x:A) :=
 T.legal g && T.integral g gen && eqA g (subA x l) []
def small (T:Ops) (t:Input) (m:ℕ) (w:Data) :=
 let s:=translate w.g w.a t
 baseCheck T t.1 w.g w.a &&
 discCheck T w.g w.d &&
 table T w.g (unity m) w.mu &&
 auxiliaryCheck T s w.r m &&
 checkPoints T s m w.ps &&
 denom T w.g (needed T s w.r w.ps) w.s
section
variable {X:Type} [Primcodable X]
lemma translateC {g x:X->A} {t:X->Input}
  (hg:Computable g) (hx:Computable x) (ht:Computable t) :
  Computable λu=>translate (g u) (x u) (t u):=by
 have c:=snd.comp ht
 have a:=snd.comp c
 have b:=snd.comp a
 have d:=snd.comp b
 exact hg.pair ((subAC.comp hx (fst.comp c)).pair ((subAC.comp hx (fst.comp a)).pair
  ((subAC.comp hx (fst.comp b)).pair
   ((subAC.comp hx (fst.comp d)).pair (subAC.comp hx (snd.comp d))))))
lemma baseCheckC (T:Ops) {l g x:X->A} (hl:Computable l)
  (hg:Computable g) (hx:Computable x) :
  Computable λu=>baseCheck T (l u) (g u) (x u):=by
 have h:=Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
  (T.legalC.comp hg) (T.integralC.comp hg (const gen)))
  (eqAC.comp (hg.pair ((subAC.comp hx hl).pair (const []))))
 refine h.of_eq ?_
 intro x;simp only[baseCheck]
lemma smallC (T:Ops) {t:X->Input} {m:X->ℕ} {w:X->Data}
  (ht:Computable t) (hm:Computable m) (hw:Computable w) :
  Computable λu=>small T (t u) (m u) (w u):=by
 have g:=fst.comp (fst.comp hw)
 have a:=snd.comp (fst.comp hw)
 have d:=fst.comp (snd.comp hw)
 have rr:=snd.comp (snd.comp hw)
 have r:=fst.comp rr
 have ps:=fst.comp (snd.comp rr)
 have mu:=snd.comp (snd.comp rr)
 have s:=translateC g a ht
 have e:=Primrec.and.to_comp
 have v:=e.comp (baseCheckC T (fst.comp ht) g a) ((discC T).comp g (fst.comp d))
 have u:=e.comp (e.comp v (tableC T g (unityC.comp hm) mu)) (auxiliaryC T s r hm)
 have h:=e.comp (e.comp u (checkPointsC T s hm ps))
  (denomC T g (neededC T s r ps) (snd.comp d))
 refine h.of_eq ?_
 intro x;simp only[small,Data.g,Data.a,Data.d,Data.s,Data.r,Data.ps,Data.mu]
end
variable {K:Type} [Field K] [NumberField K] {a:K} {l g x:A}
 {M:IntermediateField K (L K)} [NumberField M] {μ:M} {T:Ops} {m:ℕ}
lemma val_compat {F J:Type} [Field F] [NumberField F] [Field J] [NumberField J]
  (ψ:F →+* J) (b:F) (u:A):ψ (val b u)=val (ψ b) u :=
 RankPlane.val_map ψ b u
lemma val_curve (hx:val μ x=algebraMap K M a) (g b c d e f:A) :
  curve (val μ) (translate g x (l,b,c,d,e,f)) =
   (elliptic a b c d e f).toAffine.baseChange M:=by
 simp only[curve,translate,val_subA,hx,← val_compat];rfl
lemma read_curve (hx:val μ x=algebraMap K M a) (g b c d e f:A) :
  curve (readH μ) (translate g x (l,b,c,d,e,f)) =
   (elliptic a b c d e f).toAffine.baseChange (L K):=by
 have h (u:A):readH μ (subA x u)=algebraMap K (L K) (val a u):=by
  rw [readH,val_subA,hx,← val_compat];rfl
 simp only[curve,translate,h];rfl
lemma base_complete (T:Ops) (ha:valid a l) (hb:valid μ g) (hi:IsIntegral ℤ μ)
  (hx:val μ x=algebraMap K M a):baseCheck T l g x=true:=by
 simp only [baseCheck,Bool.and_eq_true,T.legal_iff,T.integral_iff μ hb,val_gen,
  eqA_iff μ hb.1,val_subA,hx,← val_compat,val_nil]
 refine ⟨⟨RankPlane.legal_of hb,hi⟩,?_⟩
 rw [val,← ha.1,minpoly.aeval,map_zero]
lemma base_sound {F:Type} [Field F] [NumberField F] {y:F} (hb:valid y g)
  (h:baseCheck T l g x=true):IsIntegral ℤ y/\val (val y x) l=0:=by
 simp only [baseCheck,Bool.and_eq_true,T.integral_iff y hb,val_gen,
  eqA_iff y hb.1,val_subA,val_nil] at h
 exact ⟨h.1.2,h.2⟩
lemma monic_unity (hm:2 <= m):(pol (unity m)).Monic:=by
 rw [pol_unity];exact monic_X_pow_sub_C _ (by omega)
omit [NumberField M] in
lemma holds_unity (hm:2 <= m):Holds M (unity m) ↔ ∀ x:L K,x^m=1->x∈M:=by
 constructor
 · intro h x hx
   exact h x (mem_aroots.mpr ⟨(monic_unity hm).ne_zero,by simp [pol_unity,hx]⟩)
 intro h x hx
 apply h x
 simpa [pol_unity,sub_eq_zero] using (mem_aroots.mp hx).2
end Build
end
end PRank
