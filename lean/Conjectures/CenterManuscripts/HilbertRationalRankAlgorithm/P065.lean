import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P053
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P063
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P064
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Logic.Equiv.PartialEquiv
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
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A B:W.Bundle)
variable {A B} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {k:ℝ}
variable {v} {g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
lemma Fee.test (hf:A.Fee B f k) (h:A.Spec B f v g) (X Y d) :
    A.deg X+B.deg Y + ↑(wt v*h.defect X Y d) ≤
      A.deg (X⊓f.comap Y)+B.deg (f.map X⊔Y) + ↑k:=by
  classical
  simpa using hf.rebate X Y {v} (fun _=>h.defect X Y d)
    (by simpa using (show ∃ g d', ∃ q:A.Spec B f v g,h.defect X Y d≤q.defect X Y d'
      from ⟨_,_,h,le_rfl⟩))
namespace Spec
variable (h:A.Spec B f v g) (X:A.obj.Cut) (Y:B.obj.Cut)
lemma pass_le (d) :
    (h.bar d).map (A.trace v d X)⊔B.trace v d Y≤B.trace v d (f.map X⊔Y) :=
  sup_le (h.bar_map_le _ le_sup_left) (B.trace_mono _ _ le_sup_right)
lemma le_stop (d) :
    A.trace v d (X⊓f.comap Y) ≤
      A.trace v d X⊓(h.bar d).comap (B.trace v d Y) :=
  le_inf (A.trace_mono _ _ inf_le_left)
    (((h.bar d).gc _ _).mp (h.bar_map_le _ ((f.gc _ _).mpr inf_le_right)))
lemma defect_nonneg (d):0≤h.defect X Y d :=
  sub_nonneg.mpr (len_mono (h.pass_le X Y d))
lemma defect_eq_gap {d} (hd:0≤d) :
    h.defect X Y d=gap (f.map X) Y*d -
      gap ((h.bar d).map (A.trace v d X)) (B.trace v d Y):=by
  rw [defect,gap_eq_sup,gap_eq_sup,B.len_trace v hd,B.len_trace v hd]
  ring
lemma defect_eq_stop {d} (hd:0≤d) :
    h.defect X Y d =
      len (A.trace v d X⊓(h.bar d).comap (B.trace v d Y)) -
      len (A.trace v d (X⊓f.comap Y)):=by
  rw [defect_eq_gap h X Y hd,Obj.Hom.gap_map,Obj.Hom.gap_map,
    gap_eq,gap_eq,A.len_trace v hd,A.len_trace v hd]
  ring
lemma exact_of_zero {d} (hd:0≤d) (h0:h.defect X Y d=0) :
    A.trace v d (X⊓f.comap Y) =
      A.trace v d X⊓(h.bar d).comap (B.trace v d Y) ∧
    B.trace v d (f.map X⊔Y) =
      (h.bar d).map (A.trace v d X)⊔B.trace v d Y:=by
  constructor
  · rw [h.defect_eq_stop _ _ hd,sub_eq_zero] at h0
    exact eq_of_len_eq (h.le_stop X Y d) h0.symm
  · rw [defect,sub_eq_zero] at h0
    exact (eq_of_len_eq (h.pass_le X Y d) h0.symm).symm
end OAI.NumberTheory.RFS.WC.Bundle.Spec
end
noncomputable section
namespace OAI.NumberTheory.RFS
instance tensorization:Tensorization where
  tensorize space:=(Tensor.select space).tensorize
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Assembly
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm
variable {u:Param} {n k:ℕ}
variable [FlagTheory.{1}] {V B:Type} [Fintype V] {w:V→ℝ}
namespace Code
variable {s:Site w B} (c:Code u k) (T:TensorModel s)
  {bill:ℚ→(B→ℝ)→ℝ} {q:V→Fin u.d→u.Γ}
lemma gain_bound (approx:T.Approx bill)
    (ready:Ready s q bill) (b:Batch u n k) (dim:Dimensions n k)
    {e} (he:IsEdge e) :
    1e64≤(c.schedule s b.l).gain (T.phi (testR s q b.l e)):=by
  obtain ⟨tree,close,many⟩:=approx (testR s q b.l e) 1 one_pos
  have hb:=fun v=>b.balanced (q v) e
  have sw:=(c.schedule s b.l).switching _ _
    (invariant_leaf s hb c.τ) (orthogonal_leaf hb T) (invariant_phi hb T c.τ)
    tree close many (show 0<target by norm_num [target]) (ready _ _ dim _ _ _ he hb)
  have sqrt_n : √(n:ℝ)=1e50 :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by rw [dim.blocks];norm_num)
  rw [sqrt_n,dim.blocks,dim.digits,target,tail] at sw
  linarith only [sw]
end Code
variable [EdgeCollision] {s:Site w B} {T:TensorModel s}
  {bill:ℚ→(B→ℝ)→ℝ} {q:V→Fin u.d→u.Γ}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma detection (approx:T.Approx bill) (ready:Ready s q bill)
    (p:Packet u) {e} (he:IsEdge e) :
    1/(1e50*u.P)≤T.digit q p e:=by
  obtain ⟨n,k,dim,⟨c⟩⟩:=exists_dimensions_code u
  obtain ⟨b⟩:=Batch.exists_batch u n k
  have g:=c.gain_bound T approx ready b dim he
  have low:1e64≤(multiplier u*(√u.g)⁻¹*(n*k))*T.digit q p e:=by
    rw [mul_assoc, ← c.identity T q e b p]
    exact g
  rw [multiplier,dim.blocks,dim.digits] at low
  exact le_of_mul_le_mul_left ((le_trans (by (have hh:=u.h_pos;have hp:=u.P_pos;rw [u.g_real,Real.sqrt_mul (by norm_num:(0:ℝ)≤4e10),show √(4e10:ℝ)=2e5 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num,Param.L];field_simp;rw [Real.sq_sqrt hh.le];linarith only [hh])) low)) (by (have:=u.P_pos;have:=u.L_pos;have:=u.h_pos;have:=u.g_pos;positivity))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 900000 in
lemma contradiction (approx:T.Approx bill) (ready:Ready s q bill):False:=by
  let p:=Classical.ofNonempty (α:=Packet u)
  obtain ⟨e,he,small⟩:=EdgeCollision.collision T q p
  have large:=detection approx ready p he
  have gap:1/u.P^4<1/(1e50*u.P):=by (have hp:=u.P_pos;apply one_div_lt_one_div_of_lt (by positivity);have h:=u.coefP (a:=1) (b:=4) (c:=2e50) (by decide) (by norm_num);rw [pow_one] at h;linarith only [h,hp])
  exact gap.not_ge (large.trans ((le_abs_self _).trans small))
end Assembly
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally Leaf
structure Amount (M:ℝ) (t:Finset ℝ) (m:ℕ) (f:ℝ→ℝ):Prop where
  pos:0 < m
  low:f 0=m
  high:∀ i∈t,2*exp (-i/10)≤f i∧f i≤1
  total:(∑ i∈insert 0 t,f i)≤M
def spinner (p:ℝ) (hp:p∈Set.Icc 0 1):Prob Bool where
  avg f:=p*f true+(1-p)*f false
  avg_const _:=by ring
  avg_add _ _:=by ring
  mul_avg _ _:=by ring
  avg_mono h:=by (gcongr <;> linarith [hp.1,hp.2,h true,h false])
def gain (i:ℝ) (n:ℕ):=n/exp (i/2)
lemma interpolate_one {i a:ℝ} (hi:0 < i) (ha:2*exp (-i/10)≤a∧a≤1) :
    ∃ (n:Bool→ℕ) (p:Prob Bool),
      (∀ b,Dyad i (n b))∧(∀ b,gain i (n b)≤2*a) ∧
      p.avg (fun b=>gain i (n b))=a:=by
  have ep:=exp_pos (i/2)
  have lo:1≤exp (0.4*i):=one_le_exp_iff.mpr (by positivity)
  have bound:2*exp (0.4*i)≤a*exp (i/2):=by
    rw [show 0.4*i = -i/10+i/2 by ring,exp_add]
    nlinarith
  obtain ⟨k,hk,hk'⟩:=exists_nat_pow_near (show 1≤a*exp (i/2) by linarith)
    (show (1:ℝ)<2 by norm_num)
  let p:=a*exp (i/2)/2^k - 1
  have hp:p∈Set.Icc 0 1:=⟨by (unfold p;exact sub_nonneg.mpr ((by rw [le_div_iff₀ (by positivity),one_mul];exact hk))),by (unfold p;rw [sub_le_iff_le_add,div_le_iff₀ (by positivity:0<(2:ℝ)^k)];rw [pow_succ] at hk';linarith)⟩
  refine ⟨fun b=>2^(k+b.toNat),spinner p hp, ?_, ?_, ?_⟩
  · intro b
    refine ⟨⟨_,rfl⟩,?_,?_⟩ <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> push_cast <;> (rw [pow_succ] at hk';simp only [pow_succ,Nat.add_zero];linarith [mul_le_mul_of_nonneg_right ha.2 ep.le])
  · intro b
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,gain] <;> push_cast <;> (simp only [pow_succ,Nat.add_zero];rw [div_le_iff₀ ep];linarith [mul_pos (show 0<a by linarith [ha.1,Real.exp_pos (-i/10)]) ep])
  · simp only [spinner,Bool.toNat_false,Bool.toNat_true,gain]
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,div_eq_iff ep.ne']
    grind
variable {M L:ℝ} {t:Finset ℝ} {m:ℕ} {f:ℝ→ℝ}
def chooseStock (n:ℝ→Bool→ℕ) (x:ℝ→Bool) (i:ℝ):=n i (x i)
lemma interpolation (g:Gaps L t) (h:Amount M t m f) :
    ∃ (n:ℝ→Bool→ℕ) (p:ℝ→Prob Bool),
    (∀ i∈insert 0 t,(p i).avg (fun b=>gain i (n i b))=f i) ∧
    (∀ i∉t, ∀ b,n i b=m) ∧
    ∀ x:ℝ→Bool,
      Stock (2*M) t (chooseStock n x) ∧
      energyFee t (amp (chooseStock n x))≤4*energyFee t f:=by
  have sel (i:ℝ) :
      ∃ (n:Bool→ℕ) (p:Prob Bool),
        (i∈insert 0 t→p.avg (fun b=>gain i (n b))=f i) ∧
        (i∉t → ∀ b,n b=m) ∧
        (i∈t → ∀ b,Dyad i (n b)) ∧
        (i∈insert 0 t → ∀ b,gain i (n b)≤2*f i):=by
    by_cases hi:i∈t
    · obtain ⟨n,p,h1,h2,h3⟩:=interpolate_one (g.pos i hi) (h.high i hi)
      exact ⟨n,p,fun _=>h3,fun k=>(k hi).elim,fun _=>h1,fun _=>h2⟩
    · refine ⟨fun _=>m,spinner 0 ⟨le_rfl,zero_le_one⟩,?_,fun _ _=>rfl,
        fun k=>(hi k).elim,?_⟩
      · intro i0
        rw [(Finset.mem_insert.mp i0).resolve_right hi]
        simp [gain,h.low]
      · intro i0 b
        rw [(Finset.mem_insert.mp i0).resolve_right hi,h.low,gain,zero_div,exp_zero,div_one]
        linarith
  choose n p avg low high small using sel
  refine ⟨n,p,avg,low,?_⟩
  intro x
  have fb (i) (hi:i∈insert 0 t):amp (chooseStock n x) i≤2*f i:=small i hi _
  refine ⟨⟨?_,fun i hi=>high i hi _, ?_⟩, ?_⟩
  · rw [chooseStock,low 0 g.no];exact h.pos
  · apply le_trans _ (mul_le_mul_of_nonneg_left h.total zero_le_two)
    refine Sums.along _ _ false (Sums.self _ _ True.intro) (Sums.mul_left _ _ (Sums.self _ _ True.intro)) True.intro ?_
    exact fb
  · unfold energyFee
    refine Sums.along _ _ false (Sums.self _ _ True.intro) (Sums.mul_left _ _ (Sums.self _ _ True.intro)) True.intro ?_
    intro i hi
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (amp_nn (chooseStock n x) i) (fb i (Finset.mem_insert_of_mem hi)) 2) (g.pos i hi).le]
variable {n:ℝ→Bool→ℕ}
lemma uniform_stock (low:∀ i∉t, ∀ b,n i b=m)
    (P:(ℝ→ℕ)→ℝ→Prop)
    (h:∀ x:ℝ→Bool, ∀ᶠ w in atTop,P (chooseStock n x) w) :
    ∀ᶠ w in atTop, ∀ x:ℝ→Bool,P (chooseStock n x) w:=by
  let extd (b:t→Bool) (i:ℝ):=if hi:i∈t then b ⟨i,hi⟩ else false
  have all:∀ᶠ w in atTop, ∀ b,P (chooseStock n (extd b)) w :=
    eventually_all.mpr fun b=>h _
  filter_upwards [all] with w a x
  have eq:chooseStock n x=chooseStock n (extd (fun i=>x i)):=by
    funext i
    by_cases hi:i∈t
    · simp [chooseStock,extd,hi]
    · simp [chooseStock,low i hi]
  rw [eq]
  exact a (fun i=>x i)
lemma pay_interp {p:ℝ→Prob Bool} (avg:∀ i∈insert 0 t,(p i).avg (fun b=>gain i (n i b))=f i)
    (r:ℝ→ℝ→ℝ) (c:ℝ)
    (h:∀ x:ℝ→Bool,c≤payPairs t (amp (chooseStock n x)) r) :
    c≤payPairs t f r:=by
  refine (mix_pairs _ p (fun i j b d=>gain i (n i b)*gain j (n j d)*r i j) h).trans_eq ?_
  unfold payPairs
  refine Sums.along _ _ false (Sums.self _ _ True.intro) (Sums.self _ _ True.intro) True.intro ?_
  rintro ⟨i,j⟩ hp
  obtain ⟨hi,hj,_⟩:=mem_pairs.mp hp
  simp only [← Prob.avg_mul, ← Prob.mul_avg,avg i hi,avg j hj]
variable {K F:Type} [Field K] [NumberField K] [Field F] [NumberField F]
  {S:Scene}
def Fade (P:Setup F S) (ι:K →+* F) :=
  ∀ D M η:ℝ,10≤D→0≤M→0<η →
    ∃ C L:ℝ,0≤C∧1≤L ∧
    ∀ {t m f},Gaps L t→ReadyRH K t→Amount M t m f →
      ∀ᶠ w in atTop,Tested P ι D C η t m f w
variable {P:Setup F S} {ι:K →+* F}
lemma fade [IsGalois ℚ K] [Laws P] [Harvest P] [Rebates P] [Spectrum.WAPI]
    (h:Coarse P ι):Fade P ι:=by
  intro D M η hd hm he
  obtain ⟨C,L,hc,hl,H⟩:=ideal_master h D (2*M) η hd (by positivity) he
  refine ⟨4*C,L,by positivity,hl,?_⟩
  intro t m f g r a
  obtain ⟨n,p,avg,low,s⟩:=interpolation g a
  filter_upwards [uniform_stock low (fun k=>Tested P ι D C η t (k 0) (amp k))
    (fun x=>H g r (s x).1)] with w hs A shelf z cube tag b hue
  rw [add_right_comm,← neg_le_iff_add_nonneg']
  apply pay_interp avg
  intro x
  specialize hs x
  rw [show chooseStock n x 0=m from low 0 g.no _] at hs
  specialize hs A shelf z cube tag b hue
  linarith [mul_le_mul_of_nonneg_left (s x).2 (mul_nonneg hc (zero_le_one.trans (dev_ge w z)))]
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Kit
variable {K:Kit wt} {F G:K.Face}
namespace Chart
lemma Arrow.congr {A:K.Chart F} {B:K.Chart G} {f f' g g'} (h:A.Arrow B f g)
    (cold:∀ x,f x=(f':(OAI.NumberTheory.RFS.Stage.Obj.Hom F.obj G.obj)) x)
    (hot:∀ v x,(g v) x=(g' v:(OAI.NumberTheory.RFS.Tower.Hom (F.loc v) (G.loc v))) x):A.Arrow B f' g':=by
  obtain rfl:=Obj.Hom.ext cold
  obtain rfl:g=g':=funext fun v=>Tower.Hom.ext (hot v)
  exact h
variable {ι:Type} [Finite ι] {D:ι→K.Face} (A:∀ i,K.Chart (D i))
section
variable [DecidableEq ι]
structure Block (s:Finset ι) where
  face:K.Face
  label:K.Chart face
  f:(OAI.NumberTheory.RFS.Stage.Obj.Hom face.obj (K.C.pi (fun i=>Skin.obj (Contour.skin (D i)))))
  g v:(OAI.NumberTheory.RFS.Tower.Hom (face.loc v) (Tower.pi (fun i=>Skin.loc (Contour.skin (D i)) v)))
  u:(OAI.NumberTheory.RFS.Stage.Obj.Hom (K.C.pi (fun i=>Skin.obj (Contour.skin (D i)))) face.obj)
  w v:(OAI.NumberTheory.RFS.Tower.Hom (Tower.pi (fun i=>Skin.loc (Contour.skin (D i)) v)) (face.loc v))
  f_inj:Function.Injective f
  g_inj v:Function.Injective (g v)
  f_eq x {i}:i∉s→f x i=0
  g_eq v x {i}:i∉s → g v x i=0
  fu x {i}:i∈s→f (u x) i=x i
  gw v x {i}:i∈s → g v (w v x) i=x i
  sends v:(w v).Sends (Lat.pi fun i=>Contour.base (D i) v) (face.base v)
  get i:label.Arrow (A i) ((Obj.eval (fun i=>Skin.obj (Contour.skin (D i))) i).comp f)
    (fun v=>(Tower.eval (fun i=>Skin.loc (Contour.skin (D i)) v) i).comp (g v))
  put i:(A i).Arrow label (u.comp (Obj.single (fun i=>Skin.obj (Contour.skin (D i))) i))
    (fun v=>(w v).comp (Tower.single (fun i=>Skin.loc (Contour.skin (D i)) v) i))
variable [K.Law]
lemma empty:Nonempty (Block A ∅):=by
  obtain ⟨F,⟨B⟩⟩:=K.has_chart
  exact ⟨{
    face:=F.sub ⊥
    label:=B.sub ⊥ (by rw [d_bot];simp)
    f:=0,g:=0,u:=0,w:=0
    f_inj:=by rintro x y _;exact Subtype.ext ((show x.1=0 from x.2).trans (Eq.symm y.2))
    g_inj v:=by
      have eq (x:(F.red v ⊥).sub):x.1=0 :=
        (B.red_bot v).le x.2
      intro x y _;exact Subtype.ext ((eq x).trans (eq y).symm)
    f_eq:=by intros;rfl
    g_eq:=by intros;rfl
    fu:=by simp
    gw:=by simp
    sends v _ _:=Lat.zero_mem _
    get _:=(Arrow.zero _ _).congr (fun _=>rfl) (fun _ _=>rfl)
    put _:=(Arrow.zero _ _).congr (fun _=>rfl) (fun _ _=>rfl)
  }⟩
variable {A}
lemma insert_block {s} (b:Block A s) (i) (hi:i∉s) :
    Nonempty (Block A (insert i s)):=by
  let f:=b.f.comp (b.face.obj.fst ((fun i=>Skin.obj (Contour.skin (D i))) i))+(Obj.single (fun i=>Skin.obj (Contour.skin (D i))) i).comp (b.face.obj.snd ((fun i=>Skin.obj (Contour.skin (D i))) i))
  let g v:=(b.g v).comp ((b.face.loc v).fst ((fun i=>Skin.loc (Contour.skin (D i)) v) i)) +
    (Tower.single (fun i=>Skin.loc (Contour.skin (D i)) v) i).comp ((b.face.loc v).snd ((fun i=>Skin.loc (Contour.skin (D i)) v) i))
  have fi x:f x i=x.2:=by
    change b.f x.1 i+Obj.single (fun i=>Skin.obj (Contour.skin (D i))) i x.2 i=_
    rw [b.f_eq _ hi,Obj.single_apply_same,zero_add]
  have fj {j} (h:j≠i) x:f x j=b.f x.1 j:=by
    change b.f x.1 j+Obj.single (fun i=>Skin.obj (Contour.skin (D i))) i x.2 j=_
    rw [Obj.single_apply_of_ne h,add_zero]
  have gi v x:g v x i=x.2:=by
    change b.g v x.1 i+Tower.single (fun i=>Skin.loc (Contour.skin (D i)) v) i x.2 i=_
    rw [b.g_eq _ _ hi,Tower.single_apply_same,zero_add]
  have gj {j} (h:j≠i) v x:g v x j=b.g v x.1 j:=by
    change b.g v x.1 j+Tower.single (fun i=>Skin.loc (Contour.skin (D i)) v) i x.2 j=_
    rw [Tower.single_apply_of_ne h,add_zero]
  refine ⟨{
    face:=_
    label:=(b.label.prod (A i)).label
    f:=f,g:=g
    u:=b.u.prod (Obj.eval (fun i=>Skin.obj (Contour.skin (D i))) i)
    w v:=(b.w v).prod (Tower.eval (fun i=>Skin.loc (Contour.skin (D i)) v) i)
    f_inj:=by
      intro x y e
      refine Prod.ext (b.f_inj (funext fun j => ?_)) (by rw [← fi,← fi,e])
      by_cases h:j=i
      · subst j;rw [b.f_eq _ hi,b.f_eq _ hi]
      · rw [← fj h,← fj h,e]
    g_inj v:=by
      intro x y e
      refine Prod.ext (b.g_inj v (funext fun j => ?_)) (by rw [← gi,← gi,e])
      by_cases h:j=i
      · subst j;rw [b.g_eq _ _ hi,b.g_eq _ _ hi]
      · rw [← gj h,← gj h,e]
    f_eq:=by
      intro x j h
      simp only [Finset.mem_insert,not_or] at h
      exact (fj h.1 x).trans (b.f_eq _ h.2)
    g_eq:=by
      intro v x j h
      simp only [Finset.mem_insert,not_or] at h
      exact (gj h.1 v x).trans (b.g_eq _ _ h.2)
    fu:=by
      intro x j h
      by_cases e:j=i
      · subst j;exact fi _
      · rw [fj e]
        exact b.fu x ((Finset.mem_insert.mp h).resolve_left e)
    gw:=by
      intro v x j h
      by_cases e:j=i
      · subst j;exact gi _ _
      · rw [gj e]
        exact b.gw v x ((Finset.mem_insert.mp h).resolve_left e)
    sends v _ hx:=⟨b.sends v hx,hx i trivial⟩
    get := ?_
    put := ?_
  }⟩
  · intro j
    by_cases h:j=i
    · subst j
      exact (b.label.snd (A i)).congr (fun x=>(fi x).symm) (fun v x=>(gi v x).symm)
    exact ((b.get j).comp (b.label.fst (A i))).congr
      (fun x=>(fj h x).symm) (fun v x=>(gj h v x).symm)
  · intro j
    have p:=(b.label.inl (A i)).comp (b.put j)
    by_cases h:i=j
    · subst j
      exact (p.add (b.label.inr (A i))).congr
        (fun x=>Prod.ext (add_zero _) ((zero_add x).trans (Obj.single_apply_same (A:=(fun i=>Skin.obj (Contour.skin (D i)))) i x).symm))
        (fun v x=>Prod.ext (add_zero _) ((zero_add x).trans (Tower.single_apply_same (A:=fun i=>Skin.loc (Contour.skin (D i)) v) i x).symm))
    exact p.congr (fun x=>Prod.ext rfl (Obj.single_apply_of_ne (A:=(fun i=>Skin.obj (Contour.skin (D i)))) h x).symm)
      (fun v x=>Prod.ext rfl (Tower.single_apply_of_ne (A:=fun i=>Skin.loc (Contour.skin (D i)) v) h x).symm)
variable (A)
lemma block (s):Nonempty (Block A s):=by
  induction s using Finset.induction_on with
  | empty=>exact empty A
  | insert _ _ hi ih=>exact insert_block ih.some _ hi
end
variable [K.Law]
lemma pi_exists:∃ z:Ink K.Chart (K.C.pi (fun i=>Skin.obj (Contour.skin (D i)))) (fun v=>Tower.pi (fun i=>Skin.loc (Contour.skin (D i)) v)) (fun v=>(Tower.Lat.pi fun i=>Contour.base (D i) v)),
    (∀ i,z.label.Arrow (A i) (Obj.eval (fun i=>Skin.obj (Contour.skin (D i))) i) (fun v=>Tower.eval (fun i=>Skin.loc (Contour.skin (D i)) v) i)) ∧
    (∀ [DecidableEq ι] i,(A i).Arrow z.label (Obj.single (fun i=>Skin.obj (Contour.skin (D i))) i) (fun v=>Tower.single (fun i=>Skin.loc (Contour.skin (D i)) v) i)):=by
  classical
  let:=Fintype.ofFinite ι
  let de:DecidableEq ι:=Classical.typeDecidableEq _
  obtain ⟨b⟩:=block A Finset.univ
  have fu x:b.f (b.u x)=x:=funext fun i=>b.fu x (Finset.mem_univ i)
  have gw v x:b.g v (b.w v x)=x:=funext fun i=>b.gw v x (Finset.mem_univ i)
  have wg v x:b.w v (b.g v x)=x:=b.g_inj v (gw ..)
  let e:(OAI.NumberTheory.RFS.Stage.Obj.Iso b.face.obj (K.C.pi (fun i=>Skin.obj (Contour.skin (D i))))):=⟨b.f,b.f_inj,fun x=>⟨_,fu x⟩⟩
  let j v:(OAI.NumberTheory.RFS.Tower.Iso (b.face.loc v) (Tower.pi (fun i=>Skin.loc (Contour.skin (D i)) v))):=⟨b.g v,b.w v,wg v,gw v⟩
  have bases v x:b.g v x∈(Tower.Lat.pi fun i=>Contour.base (D i) v)↔x∈b.face.base v:=by
    constructor
    · intro h;rw [← wg v x];exact b.sends v h
    · exact fun h=>Lat.mem_pi.mpr fun i=>(b.get i).sends v h
  obtain ⟨z,h,k⟩:=b.label.shift e j bases
  refine ⟨z,fun i=>((b.get i).comp k).congr
    (fun x=>congrFun (e.apply_symm_apply x) i)
    (fun v x=>congrFun (gw v x) i),?_⟩
  intro d i
  obtain rfl:de=d:=Subsingleton.elim _ _
  exact (h.comp (b.put i)).congr (fun _=>fu _) (fun v _=>gw v _)
abbrev pi:Ink K.Chart (K.C.pi (fun i=>Skin.obj (Contour.skin (D i)))) (fun v=>Tower.pi (fun i=>Skin.loc (Contour.skin (D i)) v)) (fun v=>(Tower.Lat.pi fun i=>Contour.base (D i) v)) :=
  (pi_exists A).choose
lemma eval (i):(pi A).label.Arrow (A i) (Obj.eval (fun i=>Skin.obj (Contour.skin (D i))) i) (fun v=>Tower.eval (fun i=>Skin.loc (Contour.skin (D i)) v) i) :=
  (pi_exists A).choose_spec.1 i
lemma single [DecidableEq ι] (i) :
    (A i).Arrow (pi A).label (Obj.single (fun i=>Skin.obj (Contour.skin (D i))) i) (fun v=>Tower.single (fun i=>Skin.loc (Contour.skin (D i)) v) i) :=
  (pi_exists A).choose_spec.2 i
end Chart
end Kit
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A B:W.Bundle)
variable (D N:A.obj.Cut) (dn:D≤N) (hd:A.Good D) (hn:A.Good N)
lemma red_interval (v) (X:(D.interval N).Cut) :
    (A.interval D N dn hd hn).red v X =
      (A.red v D).intervalSub (A.red v N) (A.red_mono v dn)
        (A.red v (D.pre N X))
        (A.red_mono v (D.le_pre N dn X)) (A.red_mono v (D.pre_le N X)):=by
  let Z:=D.proj.comap ((D.proj.map N).incl.map X)
  have hz:Z=D.pre N X:=D.comap_map_interval dn X
  change (A.red v D).intervalSub (A.red v N) (A.red_mono v dn)
    (A.red v Z) (A.red_mono v (by rw [hz];exact D.le_pre N dn X))
      (A.red_mono v (by rw [hz];exact D.pre_le N X))=_
  simp only [hz]
lemma integral_cls :
    (A.sub N hn).Integral (A.interval D N dn hd hn) (D.cls N) :=
  (A.integral_proj D hd).subMapWith N _ hn (A.span_good D N dn hd hn) le_rfl
variable {A B}
variable (E M:B.obj.Cut) (em:E≤M) (he:B.Good E) (hm:B.Good M)
variable {v} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
  (ld:f.map D≤E) (ln:f.map N≤M)
lemma Fee.intervalMap {k} (h:A.Fee B f k) :
    (A.interval D N dn hd hn).Fee (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) k:=by
  unfold Obj.Hom.intervalMap Bundle.interval
  exact (h.quotMap D E hd he ld).subMapWith _ _ _ _ _
lemma Integral.intervalMap (h:A.Integral B f) :
    (A.interval D N dn hd hn).Integral (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) :=
  Fee.intervalMap D N dn hd hn E M em he hm ld ln h
lemma Sync.intervalMap (h:A.Sync B f v g) :
    (A.interval D N dn hd hn).Sync (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) v
      (g.intervalMap _ _ (A.red_mono v dn) _ _ (B.red_mono v em)
        (h.carries ld) (h.carries ln)):=by
  unfold Obj.Hom.intervalMap Tower.Hom.intervalMap Bundle.interval
  exact (h.quotMap D E hd he ld).subMapWith _ _ _ _ _ _
lemma Spec.intervalMap (h:A.Spec B f v g) :
    (A.interval D N dn hd hn).Spec (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) v
      (g.intervalMap _ _ (A.red_mono v dn) _ _ (B.red_mono v em)
        (h.carries ld) (h.carries ln)) :=
  ⟨h.sync.intervalMap D N dn hd hn E M em he hm ld ln,
   h.sends.intervalMap _ _ _ _⟩
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Filter Activation
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A:W.Bundle) (L:A.Bases) (h:∀ᶠ v in cofinite,L v=A.base v)
def receipt (X:A.obj.Cut):=A.mass - (A.modify L h).price X
def tax (X:A.obj.Cut):=A.price X - (A.modify L h).price X
omit [W.Sound] in
lemma receipt_eq :
    A.receipt L h=fun X=>deficit A.debt X+A.tax L h X :=
  funext fun X=>by rw [← A.balance_eq,balance,tax,receipt];ring
omit [W.Sound] in
lemma price_modify_sum (I:Finset V) (hs:∀ v∉I,L v=A.base v)
    {X} (hx:A.Good X) :
    (A.modify L h).price X =
      A.price X + ∑ v∈I,wt v*(A.red v X).idx (L v) (A.base v):=by
  apply price_eq
  rw [A.deg_modify_sum _ _ I hs,hx.price,WithBot.coe_add]
omit [W.Sound] in
lemma price_modify_diff (N:A.Bases) (j:∀ᶠ v in cofinite,N v=A.base v)
    (I:Finset V) (hs:∀ v∉I,L v=N v) {X} (hx:A.Good X) :
    (A.modify L h).price X =
      (A.modify N j).price X + ∑ v∈I,wt v*(A.red v X).idx (L v) (N v) :=
  (A.modify N j).price_modify_sum L ((h.and j).mono (fun _ e=>e.1.trans e.2.symm)) I hs
    (A.good_modify.mpr hx)
omit [W.Sound] in
lemma tax_eq_sum (I:Finset V) (hs:∀ v∉I,L v=A.base v)
    {X} (hx:A.Good X) :
    A.tax L h X = ∑ v∈I,wt v*(A.red v X).idx (A.base v) (L v) :=
  sub_eq_iff_eq_add'.mpr <| A.price_modify_diff _ (Eventually.of_forall fun _=>rfl)
    L h I (fun v hv=>(hs v hv).symm) hx
omit [W.Sound] in
lemma tax_mono (hl:L≤A.base):MonotoneOn (A.tax L h) A.stock:=by
  intro X hx Y hy he
  let I:=(mem_cofinite.mp h).toFinset
  have hs:∀ v∉I,L v=A.base v:=by simp [I]
  rw [A.tax_eq_sum _ _ I hs hx,A.tax_eq_sum _ _ I hs hy]
  exact Finset.sum_le_sum fun v _=>mul_le_mul_of_nonneg_left
    (Tower.Sub.idx_mono (A.red_mono v he) (hl v)) (W.pos v).le
lemma tax_bot:A.tax L h ⊥ = 0:=by rw [tax,price_bot,price_bot,sub_self]
variable {A L h}
lemma Funded.receipt_nonneg (ha:A.Funded) (hl:L≤A.base) {X} (hx:A.Good X) :
    0≤A.receipt L h X:=by
  rw [receipt_eq, ← A.balance_eq]
  exact add_nonneg (ha.balance_nonneg hx)
    ((A.tax_bot L h).ge.trans (A.tax_mono L h hl A.good_bot hx bot_le))
lemma Funded.tally_receipt [FlagTheory.{1}]
    (ha:A.Funded) (hl:L≤A.base) {x y} {a b c d}
    (hx:SimpleOn A.stock x) (hy:SimpleOn A.stock y)
    (cx:InCap a b x) (cy:y≤anchor d)
    (hab:a≤b) (hcd:c≤d) :
    tally (A.receipt L h) (cadd x y) (b+c) (b+d) ≤
      tally A.balance x a b+tally (A.receipt L h) y c d:=by
  rw [receipt_eq,balance_eq]
  exact ha.goodCost.tally_cadd_tax hx hy cx cy hab hcd (A.tax_mono L h hl)
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
structure Quote (A:W.Bundle) (X:A.obj.Cut) (c:ℝ) (err:ℝ:=0):Prop where
  good:A.Good X
  le {Y}:Y≤X→A.Good Y→c*(len X - len Y) - err≤A.price X - A.price Y
variable {A B:W.Bundle} {X Y:A.obj.Cut} {c c' e e':ℝ}
omit [W.Sound] in
lemma Semistable.quote_err (h:A.Semistable) (hx:A.Good X) :
    A.Quote X 0 (-A.price X):=by
  refine ⟨hx,fun {Y} _ hy => ?_⟩
  have hY:=h.le Y
  rw [hy.price, ← WithBot.coe_zero,WithBot.coe_le_coe] at hY
  linarith
omit [W.Sound] in
lemma Semistable.quote (h:A.Semistable) (hx:A.Neutral X) :
    A.Quote X 0:=by simpa [hx.price] using h.quote_err hx.good
namespace Quote
omit [W.Sound] in
lemma mono_err (h:A.Quote X c e) (he:e≤e'):A.Quote X c e' :=
  ⟨h.good,fun h₁ h₂=>(sub_le_sub_left he _).trans (h.le h₁ h₂)⟩
omit [W.Sound] in
lemma mono (h:A.Quote X c e) (hc:c'≤c):A.Quote X c' e :=
  ⟨h.good,fun h₁ h₂=>(sub_le_sub_right (mul_le_mul_of_nonneg_right hc
    (sub_nonneg.mpr (len_mono h₁))) _).trans (h.le h₁ h₂)⟩
lemma price (h:A.Quote X c e):c*len X - e≤A.price X:=by
  simpa using h.le bot_le A.good_bot
omit [W.Sound] in
lemma err_nonneg (h:A.Quote X c e):0≤e:=by simpa using h.le le_rfl h.good
omit [W.Sound] in
lemma le_zero (h:A.Quote X c) (hle:Y≤X) (hy:A.Good Y) :
    c*(len X - len Y)≤A.price X - A.price Y:=by simpa using h.le hle hy
lemma add_le (h:A.Quote X c e) (hy:A.Good Y) :
    c*(len (Y⊔X) - len Y) - e≤A.price (Y⊔X) - A.price Y:=by
  have k:=A.supermod Y X
  rw [hy.price,h.good.price,(hy.inf h.good).price,(hy.sup h.good).price,
    ← WithBot.coe_add, ← WithBot.coe_add,WithBot.coe_le_coe] at k
  rw [show len (Y⊔X) - len Y=len X - len (Y⊓X) by linarith [len_val Y X]]
  exact (h.le inf_le_right (hy.inf h.good)).trans (by linarith)
lemma sup_err (h:A.Quote X c e) (k:A.Quote Y c e'):A.Quote (X⊔Y) c (e+e'):=by
  refine ⟨h.good.sup k.good,fun {Z} hz hg => ?_⟩
  have i:=k.add_le (hg.sup h.good)
  rw [sup_assoc,sup_eq_right.mpr hz] at i
  linarith [h.add_le hg]
lemma sup (h:A.Quote X c) (k:A.Quote Y c):A.Quote (X⊔Y) c:=by
  simpa using h.sup_err k
lemma map_fee (h:A.Quote X c e) {f k} (hf:A.Fee B f k) :
    B.Quote (f.map X) c (e+k):=by
  refine ⟨hf.rational.map h.good,fun {U} hu hg => ?_⟩
  obtain ⟨hs,hp⟩:=hf.rational.grade h.good hg
  have i:=hf.grade X U
  rw [h.good.price,hg.price,hs.price,hp.price,sup_eq_left.mpr hu,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,WithBot.coe_le_coe] at i
  have r:=f.len_grade X U
  rw [sup_eq_left.mpr hu] at r
  rw [show len (f.map X) - len U=len X - len (X⊓f.comap U) by linarith]
  linarith [h.le inf_le_left hs]
lemma map (h:A.Quote X c e) {f} (hf:A.Integral B f) :
    B.Quote (f.map X) c e:=by simpa using h.map_fee hf
lemma restore {L:A.Bases} {hl} (h:(A.modify L hl).Quote X c e)
    (F:Finset V) (hz:∀ v∉F,L v=A.base v)
    (d:V→ℝ) (hd:∀ v∈F,L v≤(A.base v).down (d v)) :
    A.Quote X (c + ∑ v∈F,wt v*d v) e:=by
  have hx:=(A.good_modify ..).mp h.good
  refine ⟨hx,fun {Y} hle hy => ?_⟩
  have p {U} (hu:A.Good U) :
      (A.modify L hl).price U=A.price U +
        ∑ v∈F,wt v*(A.red v U).idx (L v) (A.base v):=by
    apply Bundle.price_eq
    rw [deg_modify_sum A L hl F hz,hu.price,WithBot.coe_add]
  have i:=h.le hle ((A.good_modify ..).mpr hy)
  rw [p hx,p hy] at i
  have k:(∑ v∈F,wt v*d v)*(len X - len Y) ≤
        (∑ v∈F,wt v*(A.red v Y).idx (L v) (A.base v)) -
        (∑ v∈F,wt v*(A.red v X).idx (L v) (A.base v)):=by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← mul_sub,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (W.pos v).le
    have m:=Sub.idx_mono (A.red_mono v hle) (hd v hv)
    have e U :
        (A.red v U).idx (L v) (A.base v) =
          - (A.red v U).idx ((A.base v).down (d v)) (L v) - len U*d v:=by
      rw [Sub.idx_comm, ← (A.red v U).idx_add _ ((A.base v).down (d v)),
        Sub.idx_down,A.rank_red]
      ring
    rw [e,e]
    linarith
  linarith
end Quote
lemma quote_bot (A:W.Bundle) (c):A.Quote ⊥ c :=
  ⟨A.good_bot,fun h _=>by rw [le_bot_iff.mp h];simp⟩
lemma quote_top_sub {X} (h:A.Good X) (c e) :
    (A.sub X h).Quote ⊤ c e↔A.Quote X c e:=by
  constructor
  · intro hx
    simpa using hx.map (A.integral_incl X h)
  · intro hx
    refine ⟨(A.sub X h).good_top,fun {Y} _ hy => ?_⟩
    have g:=(A.good_sub X h _).mp hy
    have k:=hx.le (le_trans (X.incl.map_le_range _) (by simp)) g
    rw [Obj.Hom.len_map_of_injective X.incl_injective] at k
    have p:(A.sub X h).price Y=A.price (X.incl.map Y):=by
      apply Bundle.price_eq;rw [A.deg_sub,g.price]
    rw [p,Bundle.price_top,Bundle.mass_sub,
      show len (⊤ : (A.sub X h).obj.Cut)=len X from X.vol_sub]
    exact k
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A B:W.Bundle)
lemma deg_le_split (Z:((OAI.NumberTheory.RFS.Stage.Obj.prod A.obj B.obj)).Cut) :
    (A.prod B).deg Z ≤
      A.deg ((A.obj.inl B.obj).comap Z)+B.deg ((A.obj.snd B.obj).map Z):=by
  have e:Z⊓(A.obj.snd B.obj).ker=((A.obj.inl B.obj).comap Z).prod ⊥ := by
    apply Obj.Cut.ext;rintro ⟨x,y⟩
    change ((x,y)∈Z∧y=0)↔((x,0)∈Z∧y=0)
    constructor <;> rintro ⟨h,rfl⟩ <;> exact ⟨h,rfl⟩
  have t:=(A.integral_snd B).map Z
  rwa [e,deg_prod,deg_bot,add_zero] at t
variable {A B}
lemma Semistable.prod (ha:A.Semistable) (hb:B.Semistable):(A.prod B).Semistable where
  top:=by rw [Neutral,deg_top,mass_prod,ha.mass,hb.mass,add_zero,WithBot.coe_zero]
  le _:=(A.deg_le_split B _).trans
    ((add_le_add (ha.le _) (hb.le _)).trans (add_zero _).le)
lemma Neutral.prod {X Y} (hx:A.Neutral X) (hy:B.Neutral Y) :
    (A.prod B).Neutral (X.prod Y):=by rw [Neutral,deg_prod,hx,hy,add_zero]
lemma Semistable.sub (ha:A.Semistable) {X} (hx:A.Neutral X) :
    (A.sub X hx.good).Semistable where
  top:=by rw [Neutral,deg_top,mass_sub,hx.price,WithBot.coe_zero]
  le _:=by rw [deg_sub];exact ha.le _
lemma Semistable.quot (ha:A.Semistable) {X} (hx:A.Neutral X) :
    (A.quot X hx.good).Semistable where
  top:=by rw [Neutral,deg_top,mass_quot,ha.mass,hx.price,sub_zero,WithBot.coe_zero]
  le _:=by rw [deg_quot,hx.price,neg_zero,WithBot.coe_zero,add_zero];exact ha.le _
lemma Semistable.interval (ha:A.Semistable) {D N} (dn:D≤N)
    (hd:A.Neutral D) (hn:A.Neutral N) :
    (A.interval D N dn hd.good hn.good).Semistable where
  top:=by rw [Neutral,deg_top,mass_interval,hd.price,hn.price,sub_zero,WithBot.coe_zero]
  le _:=by rw [deg_interval,hd.price,neg_zero,WithBot.coe_zero,add_zero];exact ha.le _
lemma Semistable.isClosed_neutral (ha:A.Semistable):IsClosed {X | A.Neutral X}:=by
  have e:{X | A.Neutral X} = {X | 0≤A.deg X} :=
    Set.ext fun X=>⟨fun hx=>le_of_eq (Eq.symm hx),le_antisymm (ha.le X)⟩
  rw [e]
  exact A.usc 0
namespace Semistable
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {v} {g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
variable (ha:A.Semistable) (hb:B.Semistable) (hf:A.Integral B f)
include ha hb hf
variable {X:A.obj.Cut} {Y:B.obj.Cut}
lemma grade (hx:A.Neutral X) (hy:B.Neutral Y) :
    A.Neutral (X⊓f.comap Y)∧B.Neutral (f.map X⊔Y):=by
  have t:=hf.grade X Y
  rw [hx,hy,add_zero] at t
  exact ⟨le_antisymm (ha.le _) (t.trans (add_le_of_nonpos_right (hb.le _))),
         le_antisymm (hb.le _) (t.trans (add_le_of_nonpos_left (ha.le _)))⟩
lemma defect (p:A.Spec B f v g) (hx:A.Neutral X) (hy:B.Neutral Y) (d) :
    p.defect X Y d=0:=by
  obtain ⟨hs,hp⟩:=ha.grade hb hf hx hy
  have t:=hf.test p X Y d
  rw [hx,hy,hs,hp,add_zero,zero_add,zero_add,WithBot.coe_le_coe] at t
  exact le_antisymm (nonpos_of_mul_nonpos_right t (W.pos v)) (p.defect_nonneg ..)
lemma trace_grade (p:A.Spec B f v g) (hx:A.Neutral X) (hy:B.Neutral Y)
    {d} (hd:0≤d) :
    A.trace v d (X⊓f.comap Y) =
      A.trace v d X⊓(p.bar d).comap (B.trace v d Y) ∧
    B.trace v d (f.map X⊔Y) =
      (p.bar d).map (A.trace v d X)⊔B.trace v d Y :=
  p.exact_of_zero X Y hd (ha.defect hb hf p hx hy d)
lemma map (hx:A.Neutral X):B.Neutral (f.map X):=by
  simpa using (ha.grade hb hf hx B.neutral_bot).2
lemma comap (hy:B.Neutral Y):A.Neutral (f.comap Y):=by
  simpa using (ha.grade hb hf ha.top hy).1
lemma range:B.Neutral f.range:=ha.map hb hf ha.top
lemma ker:A.Neutral f.ker:=ha.comap hb hf B.neutral_bot
lemma trace_map (p:A.Spec B f v g) (hx:A.Neutral X) {d} (hd:0≤d) :
    B.trace v d (f.map X)=(p.bar d).map (A.trace v d X):=by
  simpa using (ha.trace_grade hb hf p hx B.neutral_bot hd).2
lemma trace_comap (p:A.Spec B f v g) (hy:B.Neutral Y) {d} (hd:0≤d) :
    A.trace v d (f.comap Y)=(p.bar d).comap (B.trace v d Y):=by
  simpa using (ha.trace_grade hb hf p ha.top hy hd).1
omit hb hf
variable {X':A.obj.Cut}
lemma inf (hx:A.Neutral X) (hy:A.Neutral X'):A.Neutral (X⊓X'):=by
  simpa using (ha.grade ha A.integral_id hx hy).1
lemma sup (hx:A.Neutral X) (hy:A.Neutral X'):A.Neutral (X⊔X'):=by
  simpa using (ha.grade ha A.integral_id hx hy).2
end OAI.NumberTheory.RFS.WC.Bundle.Semistable
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Stage Stage.Obj Tower WC WC.Bundle
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable (A B:W.Bundle)
def Substantial (X:A.obj.Cut):Prop :=
  X∈closure {x | A.Good x}
variable {A B} {X X':A.obj.Cut} {Y:B.obj.Cut}
variable {v:V} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
omit [W.Sound] in
lemma Good.substantial (hx:A.Good X):A.Substantial X:=subset_closure hx
lemma Rational.map_substantial (h:A.Rational B f) (hx:A.Substantial X) :
    B.Substantial (f.map X) :=
  Set.MapsTo.closure (fun _ hi=>h.map hi) f.continuous_map hx
lemma Substantial.sup (hx:A.Substantial X) (hx':A.Substantial X') :
    A.Substantial (X⊔X'):=by
  exact map_mem_closure₂ (f:=(· ⊔ ·)) (continuous_fst.sup continuous_snd) hx hx'
    (fun _ hi _ hj=>Good.sup hi hj)
variable (A) in
lemma gap_trace_le (v:V) {d:ℝ} (hd:0≤d) (X X':A.obj.Cut) :
    gap (A.trace v d X) (A.trace v d X')≤gap X X'*d:=by
  rw [gap_eq,gap_eq,sub_mul,A.len_trace v hd, ← A.len_trace v hd (X⊓X')]
  exact sub_le_sub_left (len_mono (le_inf
    (A.trace_mono _ _ inf_le_left) (A.trace_mono _ _ inf_le_right))) _
private lemma detect_good (h:A.Rational B f) (p:A.Spec B f v g)
    (hx:A.Good X) (hy:B.Good Y) {c:ℝ}
    (hb:∀ d>0,
      gap ((p.bar d).map (A.trace v d X)) (B.trace v d Y)≤c*d) :
    gap (f.map X) Y≤c:=by
  obtain ⟨HK,HI⟩:=h.grade hx hy
  obtain ⟨k,hk⟩:=h
  by_contra! he
  have hf:=mul_pos (W.pos v) (sub_pos.mpr he)
  obtain ⟨d,hd,hbig⟩:=((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_id.const_mul_atTop hf).eventually
      (eventually_gt_atTop (A.price (X⊓f.comap Y)+B.price (f.map X⊔Y)+k
        - (A.price X+B.price Y))))).exists
  simp only [id_eq] at hbig
  have e:=hk.test p X Y d
  simp only [hx.price,hy.price,HK.price,HI.price, ← WithBot.coe_add,WithBot.coe_le_coe,
    p.defect_eq_gap X Y hd.le] at e
  linarith only [e,hbig,mul_le_mul_of_nonneg_left (hb d hd) (W.pos v).le]
set_option maxHeartbeats 900000 in
lemma detect (h:A.Rational B f) (p:A.Spec B f v g)
    (hx:A.Substantial X) (hy:B.Substantial Y) {c:ℝ}
    (hb:∀ d>0,
      gap ((p.bar d).map (A.trace v d X)) (B.trace v d Y)≤c*d) :
    gap (f.map X) Y≤c:=by
  have hs:IsClosed {z:A.obj.Cut×B.obj.Cut |
      gap (f.map z.1) z.2≤gap z.1 X+(c+gap Y z.2)} :=
    isClosed_le (continuous_gap.comp ((f.continuous_map.comp continuous_fst).prodMk continuous_snd))
      ((continuous_fst.gap continuous_const).add
        (continuous_const.add (continuous_const.gap continuous_snd)))
  have k:(X,Y)∈closure ({x | A.Good x} ×ˢ {y | B.Good y}):=by
    rw [closure_prod_eq];exact ⟨hx,hy⟩
  refine (show gap (f.map X) Y≤gap X X+(c+gap Y Y) from
    closure_minimal ?_ hs k).trans_eq (by simp)
  rintro ⟨x,y⟩ ⟨hx',hy'⟩
  refine detect_good h p hx' hy' ?_
  intro d hd
  rw [add_mul,add_mul]
  exact (gap_triangle ..).trans (add_le_add
    (((p.bar d).gap_map_le_map ..).trans (A.gap_trace_le v hd.le x X))
    ((gap_triangle ..).trans (add_le_add (hb d hd) (B.gap_trace_le v hd.le Y y))))
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC.Bundle
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound] {v:V} {A B:W.Bundle}
lemma Spec.sum {ι:Type*} {s:Finset ι} {f:ι→(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)}
    {k:ι→(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
    (h:∀ i∈s,A.Spec B (f i) v (k i)) :
    A.Spec B (∑ i∈s,f i) v (∑ i∈s,k i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (A.spec_zero B v)
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact h.1.add (ih h.2)
variable {ι:Type} {D D':ι→W.Bundle}
lemma Spec.pi [Finite ι] {f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj ((D i).obj))}
    {g:∀ i,(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) ((D i).loc v))}
    (h:∀ i,A.Spec (D i) (f i) v (g i)) :
    A.Spec (Bundle.pi D) (Obj.Hom.pi f) v (Tower.Hom.pi g):=by
  classical
  let:=Fintype.ofFinite ι
  rw [Obj.Hom.pi_eq_sum,Tower.Hom.pi_eq_sum]
  exact Spec.sum fun i _=>Spec.comp (spec_single D i v) (h i)
lemma Spec.piMap [Finite ι] {f:∀ i,(OAI.NumberTheory.RFS.Stage.Obj.Hom ((D i).obj) ((D' i).obj))}
    {g:∀ i,(OAI.NumberTheory.RFS.Tower.Hom ((D i).loc v) ((D' i).loc v))}
    (h:∀ i,(D i).Spec (D' i) (f i) v (g i)) :
    (Bundle.pi D).Spec (Bundle.pi D') (Obj.Hom.piMap f) v (Tower.Hom.piMap g) :=
  Spec.pi fun i=>Spec.comp (h i) (spec_eval D i v)
lemma Spec.of_single [Finite ι] [DecidableEq ι]
    {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom ((Bundle.pi D).obj) B.obj)} {g:(OAI.NumberTheory.RFS.Tower.Hom ((Bundle.pi D).loc v) (B.loc v))}
    (h:∀ i,(D i).Spec B (f.comp (Obj.single (fun i=>(D i).obj) i)) v
      (g.comp (Tower.single (fun i=>(D i).loc v) i))) :
    (Bundle.pi D).Spec B f v g:=by
  let:=Fintype.ofFinite ι
  rw [← Obj.Hom.sum_comp_single f, ← Tower.Hom.sum_comp_single g]
  exact Spec.sum fun i _=>Spec.comp (h i) (spec_eval D i v)
end WC.Bundle
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta
open scoped Topology
def down (K:Type) [Field K] [NumberField K] (A:Band) (m:ℕ) :=
  (m:ℝ)^2*kernel K A A 0 0/2
structure Shadow (K:Type) [Field K] [NumberField K] (D:ℝ) (A:Band) (m:ℕ) (H:ℝ)
    : Prop where
  shelf:Shelf D A
  low:0 < m
  law:∀ M η:ℝ,0≤M→0<η →
    ∃ C L:ℝ,0≤C∧1≤L ∧
    ∀ {t f},Gaps L t→ReadyRH K t→Amount M t m f →
    ∀ a,(∀ i∈insert 0 t,Hue K (a i)) →
      0≤down K A m+H+C*energyFee t f+payPairs t f (ideal K A a)+η
variable {D:ℝ} {A B:Band}
def envelope (K:Type) [Field K] [NumberField K] (D:ℝ) :=
  (∑' w:Spectrum K,w.mass)*(2*D)^2
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
lemma envelope_bound (s:Shelf D A) (r:Shelf D B) {i j:ℝ} (h:i=j∨RH K) :
    |kernel K A B i j| ≤ envelope K D:=by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  refine (kernel_sum K A B i j).norm_le_of_bounded ((summable_mass K).hasSum.mul_right _) ?_
  intro w
  have e:(j-i)*(w.z.re-1/2)=0:=h.elim (fun g=>by grind) (fun g=>by rw [g w];norm_num)
  rw [norm_mul,norm_carrier,e,exp_zero,mul_one]
  exact norm_toll K s r w
lemma down_bound (s:Shelf D A) (m:ℕ) :
    |down K A m| ≤ (m:ℝ)^2*envelope K D/2:=by
  (rw [down,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num:(0:ℝ)<2)];exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (envelope_bound K s s (Or.inl (rfl:(0:ℝ)=0))) (sq_nonneg _)) (by norm_num))
structure Settle (D:ℝ) (x:ℕ→Band) (A:Band):Prop where
  shelf:∀ n,Shelf D (x n)
  left:Tendsto (fun n=>(x n).a) atTop (𝓝 A.a)
  right:Tendsto (fun n=>(x n).b) atTop (𝓝 A.b)
variable {x y:ℕ→Band}
lemma Settle.light (p:Settle D x A) (z:ℂ) :
    Tendsto (fun n=>flash (x n) z) atTop (𝓝 (flash A z)) :=
  ((((p.left.inv₀ A.pos.ne').log (up A).ne').ofReal.mul_const z).cexp).sub
    ((((p.right.inv₀ A.pos'.ne').log (vp A).ne').ofReal.mul_const z).cexp)
lemma settle_kernel (p:Settle D x A) (q:Settle D y B) (i j:ℝ) :
    Tendsto (fun n=>kernel K (x n) (y n) i j) atTop (𝓝 (kernel K A B i j)):=by
  suffices h:Tendsto (fun n=>(kernel K (x n) (y n) i j:ℂ)) atTop
      (𝓝 (kernel K A B i j:ℂ)) from (Complex.continuous_re.tendsto _).comp h
  rw [← (kernel_sum K A B i j).tsum_eq]
  refine Tendsto.congr (fun n=>(kernel_sum K (x n) (y n) i j).tsum_eq) ?_
  apply tendsto_tsum_of_dominated_convergence
    (((summable_mass K).mul_right ((2*D)^2)).mul_right (exp |j-i|))
  · intro w
    exact (((p.light _).const_mul _).mul (q.light _)).mul_const _
  · refine Eventually.of_forall (fun n w => ?_)
    rw [norm_mul,norm_carrier]
    have:=w.mass_pos
    gcongr
    · exact norm_toll K (p.shelf n) (q.shelf n) w
    · (simp only [max_def,min_def,abs_eq_max_neg] at *; split_ifs at * <;> nlinarith [w.strip.1,w.strip.2])
lemma Settle.above (p:Settle D x A) (i) :
    Settle D (fun n=>exactBand (x n) i) (exactBand A i):=by
  unfold exactBand
  by_cases h:i=0
  · simpa [h] using p
  · simp only [ite_eq_right h]
    exact ⟨fun n=>shelf_ref (p.shelf n).large,tendsto_const_nhds,tendsto_const_nhds⟩
local instance rinstb8ec8bd7:rankInstanceType (@ratGal) := @ratGal
lemma settle_bill (p:Settle D x A) (t f a) :
    Tendsto (fun n=>payPairs t f (ideal K (x n) a)) atTop (𝓝 (payPairs t f (ideal K A a))):=by
  apply tendsto_finsetSum
  intro pair _
  apply Tendsto.const_mul
  exact ((settle_kernel K (p.above _) (p.above _) _ _).const_mul _).add
    ((settle_kernel ℚ (p.above _) (p.above _) _ _).const_mul _)
lemma settle_subseq (s:∀ n,Shelf D (x n)) :
    ∃ (A:Band) (k:ℕ→ℕ),Shelf D A∧StrictMono k∧Settle D (x ∘ k) A:=by
  have compact:IsCompact (Set.Icc D⁻¹ D ×ˢ Set.Icc D⁻¹ D):=isCompact_Icc.prod isCompact_Icc
  have sub (n):((x n).a,(x n).b)∈Set.Icc D⁻¹ D ×ˢ Set.Icc D⁻¹ D :=
    ⟨⟨(s n).lo,(x n).lt.le.trans (s n).hi⟩,⟨(s n).lo.trans (x n).lt.le,(s n).hi⟩⟩
  obtain ⟨⟨a,b⟩,⟨⟨al,_⟩,⟨_,br⟩⟩,k,hk,lim⟩:=compact.tendsto_subseq sub
  have l:Tendsto (fun n=>(x (k n)).a) atTop (𝓝 a):=(continuous_fst.tendsto _).comp lim
  have r:Tendsto (fun n=>(x (k n)).b) atTop (𝓝 b):=(continuous_snd.tendsto _).comp lim
  have gap:D⁻¹≤b-a:=ge_of_tendsto' (r.sub l) (fun n=>(s _).gap)
  have ratio:=le_of_tendsto_of_tendsto' r (l.const_mul 2) (fun n=>(s _).ratio)
  have hd:=(s 0).large
  change D⁻¹≤a at al
  exact ⟨⟨a,b,by exact lt_of_lt_of_le (by positivity) al,by exact sub_pos.mp (lt_of_lt_of_le (by positivity) gap)⟩,k,⟨hd,al,br,gap,ratio⟩,hk,⟨fun n=>s _,l,r⟩⟩
lemma energy_nn {t:Finset ℝ} {L:ℝ} (g:Gaps L t) (f:ℝ→ℝ) :
    0≤energyFee t f :=
  Finset.sum_nonneg (fun i hi=>mul_nonneg (sq_nonneg _) (g.pos i hi).le)
variable {K}
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
    {ι:K →+* F} {m:ℕ} {H V:ℝ}
lemma Fade.project (h:Fade P ι) (low:0 < m)
    (freq:∃ᶠ w in atTop, ∃ (A:Band) (z:Batch P K),Shelf D A∧z.Cube w ∧
      z.Tagged ι A m∧d K*z.excess A m≤down K A m+H∧dev w z≤V) :
    ∃ A,Shadow K D A m H:=by
  obtain ⟨w,wide,hw⟩:=exists_seq_forall_of_frequently freq
  choose x z shelf cube tag upper bounded using hw
  obtain ⟨A,k,s,hk,settle⟩:=settle_subseq shelf
  have hv:=(dev_ge _ _).trans (bounded 0)
  refine ⟨A,s,low,?_⟩
  intro M η hm he
  obtain ⟨C,L,hc,hl,test⟩:=h D M η s.large hm he
  refine ⟨C*V,L,by positivity,hl,?_⟩
  intro t f g r amt a hue
  have dlim:Tendsto (fun n=>down K (x (k n)) m) atTop (𝓝 (down K A m)) :=
    ((settle_kernel K settle settle 0 0).const_mul _).div_const _
  apply ge_of_tendsto ((((dlim.add_const H).add_const _).add
    (settle_bill K settle t f a)).add_const η)
  filter_upwards [(wide.comp hk.tendsto_atTop).eventually (test g r amt)] with n ok
  refine (ok _ (shelf (k n)) _ (cube _) (tag _) a hue).trans
    (add_le_add (add_le_add (add_le_add (upper _) ?_) le_rfl) le_rfl)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bounded _) hc) (energy_nn g f)
omit [IsGalois ℚ K] in
lemma Fade.baseline (h:Fade P ι) (low:0 < m) (hd:10≤D) :
    ∀ᶠ w in atTop, ∀ A (z:Batch P K),Shelf D A→z.Cube w→z.Tagged ι A m →
      -1≤d K*z.excess A m:=by
  obtain ⟨C,L,_,_,test⟩:=h D m 1 hd (Nat.cast_nonneg _) zero_lt_one
  have g:Gaps L ∅ := ⟨by simp,by simp⟩
  have amt:Amount m ∅ m (fun _=>m):=⟨low,rfl,by simp,by simp⟩
  filter_upwards [test g (Or.inl (by simp)) amt] with w ok A z s cube tag
  have u:=ok A s z cube tag (fun _=>1) (fun _ _=>hue_one K)
  simpa [energyFee,payPairs,pairs,Finset.filter_singleton, ← neg_le_iff_add_nonneg] using u
lemma Fade.close [IsTotallyComplex K] (h:Fade P ι)
    (resolve:∀ D A m H,Shadow K D A m H→0≤H) :
    Calibrated P ι:=by
  intro m δ B ε low dp ep
  let D:=max 10 (max δ⁻¹ (2*B))
  have hd:10≤D:=le_max_left ..
  by_contra bad
  have fr:=(not_eventually.mp bad).and_eventually (h.baseline low hd)
  let H := -(d K*ε)
  let V:=((m:ℝ)^2*envelope K D/2+1)/(d K*ε)
  have dg:=d_pos K
  suffices sh:∃ A,Shadow K D A m H by
    obtain ⟨A,k⟩:=sh
    nlinarith [resolve D A m H k]
  apply h.project low (V:=V)
  apply fr.mono
  rintro w ⟨bad',base⟩
  push Not at bad'
  obtain ⟨A,lo,hi,ratio,gap,z,cube,tag,lt⟩:=bad'
  have s:Shelf D A:=⟨hd,by (have i:=inv_anti₀ (inv_pos.mpr dp) (show δ⁻¹≤D from (le_max_left _ _).trans (le_max_right _ _));rw [inv_inv] at i;exact i.trans lo),by grind,by (have i:=inv_anti₀ (inv_pos.mpr dp) (show δ⁻¹≤D from (le_max_left _ _).trans (le_max_right _ _));rw [inv_inv] at i;exact i.trans gap),ratio⟩
  change z.excess A m<_ - ε*dev w z at lt
  have lim:d K*z.excess A m≤down K A m - d K*ε*dev w z:=by
    rw [down,diagonal K A ratio]
    (rify at *; nlinarith )
  exact ⟨A,z,s,cube,tag,by (unfold H;linarith [mul_le_mul_of_nonneg_left (dev_ge w z) (mul_pos dg ep).le]),
    (le_div_iff₀ (mul_pos dg ep)).mpr (by linarith [(abs_le.mp (down_bound K s m)).2,base A z s cube tag])⟩
lemma shelf_high {i:ℝ} (hi:2 ≤ i) (h:Close A i) :
    Shelf (10*exp i) (shift A i):=by
  have ep:1≤exp i:=one_le_exp_iff.mpr (by positivity)
  have s:=h.shelf hi (le_refl 10)
  refine ⟨by linarith, ?_, ?_, ?_,s.shift_ratio i⟩
  · rw [shift_a];(field_simp;nlinarith [s.lo])
  · rw [shift_b];nlinarith [s.hi]
  · rw [shift_a,shift_b];(field_simp;nlinarith [s.gap])
omit [IsGalois ℚ K] in
lemma supplied_dev (z:Batch P K) {w T:ℝ} (w0:0≤w)
    (r:A.b≤2*A.a) (cube:z.Cube w) (tag:z.Tagged ι A m)
    (lo:baseW K w - m*A.ell - 1≤z.e)
    (ht:0≤T) (cap:Caps P ι m T) :
    dev w z≤2+m+d K*(T + |rdLog K|):=by
  have radius:=cap.cube z A r tag w cube
  change z.e≤d K*_ - _ at radius
  have lg:A.ell≤1:=by
    apply (log_le_sub_one_of_pos (div_pos A.pos' A.pos)).trans
    linarith [(div_le_iff₀ A.pos).mpr r]
  have e:exp (-w)≤1:=exp_le_one_iff.mpr (by linarith)
  (have p:=d_pos K;have k:=Nat.cast_nonneg (α:=ℝ) m;unfold dev;unfold baseW at lo;rw [← le_sub_iff_add_le',abs_le];constructor <;> linarith [mul_le_mul_of_nonneg_left lg k,mul_nonneg k A.ell_pos.le,mul_le_mul_of_nonneg_left (le_abs_self (rdLog K)) p.le,mul_le_mul_of_nonneg_left (neg_le_abs (rdLog K)) p.le,mul_nonneg p.le ht,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e ht) p.le,mul_nonneg p.le (abs_nonneg (rdLog K))])
lemma high_amt {i:ℝ} (hi:10 ≤ i):2*exp (-i/10)≤1:=by
  rw [neg_div,exp_neg]
  (field_simp;linarith [add_one_le_exp (i/10)])
lemma Fade.shadow [Laws P] [Rebates P] (h:Fade P ι) (coarse:Coarse P ι) :
    ∃ D A m H,Shadow K D A m H:=by
  obtain ⟨C,L,_,l,item⟩:=items coarse
  let i:=max 10 L
  have hi:L ≤ i:=le_max_right ..
  obtain ⟨n,_,good,_⟩:=interpolate_one (by positivity:0 < i) ⟨high_amt (le_max_left ..),le_rfl⟩
  let m:=n false
  have dy:Dyad i m:=good false
  let D:=10*exp i
  let H:=d K*(C*m^2*exp (-i)*i)+(m:ℝ)^2*envelope K D/2
  obtain ⟨T,ht,cap⟩:=caps P ι m
  let V:=2+m+d K*(T + |rdLog K|)
  suffices sh:∃ A,Shadow K D A m H from ⟨D,sh.imp (fun _ k=>⟨m,H,k⟩)⟩
  apply h.project dy.pos (V:=V)
  have width:Tendsto (fun w:ℝ=>w-i) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  apply Eventually.frequently
  filter_upwards [width.eventually (item i hi m dy),eventually_ge_atTop 0] with w supplied hw
  obtain ⟨A,z,close,cube,tag,lo,up⟩:=supplied
  rw [sub_add_cancel] at cube lo
  have s:Shelf D (shift A i):=shelf_high (l.trans hi) close
  exact ⟨_,z,s,cube,tag,by (unfold H;linarith [(abs_le.mp (down_bound K s m)).1,mul_le_mul_of_nonneg_left up (d_pos K).le]),
    supplied_dev z hw s.ratio cube tag (by linarith [Real.exp_le_one_iff.mpr (show -i≤0 by linarith)]) ht cap⟩
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Stage.Obj.Hom
variable {C:Stage} {X Y Z:C.Obj} (D N:X.Cut) (E M:Y.Cut) (K L:Z.Cut)
open Classical in
def patch (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)):(OAI.NumberTheory.RFS.Stage.Obj.Hom (D.interval N) (E.interval M)) :=
  if h:f.map D≤E∧f.map N≤M then f.intervalMap D N E M h.1 h.2 else 0
variable {D N E M K L} {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X Y)}
lemma patch_eq (hd:f.map D≤E) (hn:f.map N≤M) :
    f.patch D N E M=f.intervalMap D N E M hd hn :=
  dite_eq_left ⟨hd,hn⟩
@[simp] theorem patch_id:X.id.patch D N D N=(D.interval N).id:=by
  rw [patch_eq,intervalMap_id] <;> simp
@[simp] theorem patch_one:(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)).patch D N D N=1:=patch_id
lemma patch_add (hd:f.map D≤E) (hn:f.map N≤M)
    (kd:g.map D≤E) (kn:g.map N≤M) :
    (f+g).patch D N E M=f.patch D N E M+g.patch D N E M:=by
  rw [patch_eq hd hn,patch_eq kd kn,← intervalMap_add,patch_eq]
lemma comp_patch {t:(OAI.NumberTheory.RFS.Stage.Obj.Hom Y Z)} (hd:t.map E≤K) (hn:t.map M≤L)
    (kd:f.map D≤E) (kn:f.map N≤M) :
    (t.patch E M K L).comp (f.patch D N E M)=(t.comp f).patch D N K L:=by
  rw [patch_eq hd hn,patch_eq kd kn,intervalMap_comp,patch_eq]
lemma patch_mul {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom X X)} (hd:f.Stable D) (hn:f.Stable N)
    (kd:g.Stable D) (kn:g.Stable N) :
    (f*g).patch D N D N=f.patch D N D N*g.patch D N D N :=
  (comp_patch hd hn kd kn).symm
end Stage.Obj.Hom
namespace Tower.Hom
variable {H:Stage} {M:H.Motion} {T S:Tower M}
  (D N:T.Sub) (h:D≤N) (E P:S.Sub) (k:E≤P)
open Classical in
def patch (f:(OAI.NumberTheory.RFS.Tower.Hom T S)):(OAI.NumberTheory.RFS.Tower.Hom (D.interval N h) (E.interval P k)) :=
  if l:f.Carries D E∧f.Carries N P then f.intervalMap D N h E P k l.1 l.2 else 0
variable {D N E P} {f:(OAI.NumberTheory.RFS.Tower.Hom T S)}
lemma patch_eq (hd:f.Carries D E) (hn:f.Carries N P) :
    f.patch D N h E P k=f.intervalMap D N h E P k hd hn :=
  dite_eq_left ⟨hd,hn⟩
lemma Sends.patch (hd:f.Carries D E) (hn:f.Carries N P) {L K} (hs:f.Sends L K) :
    (f.patch D N h E P k).Sends (D.intervalLat N h L) (E.intervalLat P k K):=by
  rw [patch_eq h k hd hn]
  exact hs.intervalMap ..
end Tower.Hom
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage.Obj
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable {A B:W.Bundle}
variable (D N:A.obj.Cut) (dn:D≤N) (hd:A.Good D) (hn:A.Good N)
variable {k:ℝ}
lemma fee_cls_iff {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom (D.interval N) B.obj)} :
    (A.interval D N dn hd hn).Fee B f k ↔
      (A.sub N hn).Fee B (f.comp (D.cls N)) k:=by
  have hp:=A.integral_cls D N dn hd hn
  refine ⟨fun h=>h.comp_integral hp,fee_of_pre_epi hp (D.cls_surjective N) ?_⟩
  have e:N.incl.map (D.cls N).ker=D:=by
    change D.pre N ⊥ = D
    rw [D.pre_bot,inf_eq_right.mpr dn]
  rw [deg_sub,e,deg_top,deg_top,mass_interval,mass_sub,hd.price,← WithBot.coe_add,add_sub_cancel]
lemma fee_intervalMap_of_restrict (E M:B.obj.Cut) (em:E≤M)
    (he:B.Good E) (hm:B.Good M) {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)}
    (ld:f.map D≤E) (ln:f.map N≤M) (h:(A.sub N hn).Fee B (f.comp N.incl) k) :
    (A.interval D N dn hd hn).Fee (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) k:=by
  rw [fee_cls_iff D N dn hd hn]
  have comm:(f.intervalMap D N E M ld ln).comp (D.cls N) =
      (E.cls M).comp (f.subMap N M ln) :=
    Hom.ext fun x=>f.intervalMap_cls D N E M ld ln x
  rw [comm]
  have r:(A.sub N hn).Fee (B.sub M hm) (f.subMap N M ln) k :=
    (fee_incl_iff hm).mpr h
  exact (B.integral_cls E M em he hm).comp_fee r
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Obj Filter Activation MeasureTheory
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable {A:W.Bundle}
lemma Fee.price_comap {f k} (hf:A.Fee A f k) (hs:Function.Surjective f)
    {Y} (hy:A.Good Y) :
    A.price Y≤A.price (f.comap Y)+k:=by
  have h:=hf.grade ⊤ Y
  rw [top_inf_eq,Hom.map_top,Hom.range_eq_top.mpr hs,top_sup_eq,
    deg_top,hy.price,(hf.rational.comap hy).price,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,WithBot.coe_le_coe] at h
  linarith
variable {S:A.Bases} {s:∀ᶠ v in cofinite,S v=A.base v}
variable {L:A.Bases} {l:∀ᶠ v in cofinite,L v=A.base v}
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj A.obj)} {k:ℝ}
lemma balance_comap
    (hf:(A.modify S s).Fee (A.modify S s) f k)
    (hs:Function.Surjective f)
    (I:Finset V) (hI:∀ v∉I,S v=A.base v∧L v=A.base v)
    {X Y} (hy:A.Good Y) (he:f.comap Y=X) :
    A.balance X≤A.receipt L l Y+k +
      ∑ v∈I,wt v*((A.red v X).idx (S v) (A.base v) - (A.red v Y).idx (S v) (L v)):=by
  have hy':(A.modify S s).Good Y:=A.good_modify.mpr hy
  have hx:A.Good X:=he ▸ A.good_modify.mp (hf.rational.comap hy')
  have h:=hf.price_comap hs hy'
  rw [he,A.price_modify_diff S s L l I
      (fun v hv=>(hI v hv).1.trans (hI v hv).2.symm) hy,
    A.price_modify_sum S s I (fun v hv=>(hI v hv).1) hx] at h
  rw [balance,receipt]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  linarith
variable [FlagTheory.{1}]
lemma tally_transfer
    (hf:(A.modify S s).Fee (A.modify S s) f k)
    (hs:Function.Surjective f)
    (I:Finset V) (hI:∀ v∉I,S v=A.base v∧L v=A.base v)
    {x y} (hx:Simple x) (hy:SimpleOn A.stock y)
    (he:∀ t,f.comap (cut y t)=cut x t)
    {a b} (hab:a≤b)
    (e:V→ℝ)
    (hv:∀ v∈I,
      (∫ t in Set.Ioc a b,((A.red v (cut x t)).idx (S v) (A.base v) -
        (A.red v (cut y t)).idx (S v) (L v)))≤e v) :
    tally A.balance x a b≤tally (A.receipt L l) y a b+(b-a)*k +
      ∑ v∈I,wt v*e v:=by
  let e' (v:V) (t) :=
    (A.red v (cut x t)).idx (S v) (A.base v) - (A.red v (cut y t)).idx (S v) (L v)
  let μ:=volume.restrict (Set.Ioc a b)
  have he' (v):Integrable (fun t=>wt v*e' v t) μ :=
    ((hx.integrableOn (fun X=>(A.red v X).idx (S v) (A.base v))).sub
      (hy.simple.integrableOn (fun X=>(A.red v X).idx (S v) (L v)))).const_mul (wt v)
  have hsum:Integrable (fun t => ∑ v∈I,wt v*e' v t) μ :=
    integrable_finsetSum _ fun v _=>he' v
  have hy':Integrable (fun t=>A.receipt L l (cut y t)) μ:=hy.simple.integrableOn _
  have hk:Integrable (fun _=>k) μ:=integrable_const _
  rw [← tally_const y k hab]
  unfold tally
  refine (integral_mono (hx.integrableOn _) ((hy'.add hk).add hsum) (fun t =>
    balance_comap hf hs I hI (hy.mem t) (he t))).trans ?_
  rw [integral_add' (hy'.add hk) hsum,integral_add' hy' hk,
    integral_finsetSum I (fun v _=>he' v)]
  refine add_le_add le_rfl (Finset.sum_le_sum fun v h => ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hv v h) (W.pos v).le
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
variable {V I:Type} {wt:V→ℝ} {s:ScoreScale I} {W:I→WC wt}
namespace BundleFam
variable {A B:BundleFam W} {X U:A.obj.Cuts} {Y T:B.obj.Cuts} {r t:ℝ}
lemma Scores.le (hx:A.Scores s X r) {g:I→ℝ} (hg:s.Reads g t)
    (h:∀ᶠ i in s.filter,(A i).deg (X i) ≤ ↑(g i)):r≤t:=by
  refine hx.2.le' hg ?_
  filter_upwards [hx.1,h] with i hi h
  rwa [hi.price,WithBot.coe_le_coe] at h
lemma scores_of_deg {g:I→ℝ} (hg:s.Reads g t)
    (h:∀ᶠ i in s.filter,(A i).deg (X i) = ↑(g i)):A.Scores s X t:=by
  refine ⟨?_,hg.congr' (h.mono fun i hi=>((A i).price_eq hi).symm)⟩
  filter_upwards [h] with i hi
  rw [Bundle.Good,hi];simp
lemma exists_scores (ha:ScoreScale.FitsBundle s A) {f:I→ℝ} (hf:s.Bound f)
    (h:∀ᶠ i in s.filter, ↑(f i)≤(A i).deg (X i)) :
    ∃ t,A.Scores s X t:=by
  obtain ⟨g,hg,hu⟩:=ha.upper
  have hx:∀ᶠ i in s.filter,(A i).Good (X i) :=
    h.mono fun i hi=>((WithBot.bot_lt_coe _).trans_le hi).ne'
  refine ⟨_,hx,(hf.between' hg ?_ ?_).reads⟩
  · filter_upwards [hx,h] with i hi h
    rwa [hi.price,WithBot.coe_le_coe] at h
  · filter_upwards [hx,hu] with i hi hu
    specialize hu (X i)
    rwa [hi.price,WithBot.coe_le_coe] at hu
private lemma sub_le {x y:ℝ} {z:WithBot ℝ} (h : ↑x≤z + ↑y) :
    ↑(x - y)≤z:=by
  rw [sub_eq_add_neg,WithBot.coe_add]
  refine (add_le_add_left h _).trans ?_
  rw [add_assoc, ← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]
lemma exists_scores₂ (ha:ScoreScale.FitsBundle s A) (hb:ScoreScale.FitsBundle s B)
    {f:I→ℝ} (hf:s.Bound f)
    (h:∀ᶠ i in s.filter, ↑(f i)≤(A i).deg (X i)+(B i).deg (Y i)) :
    (∃ u,A.Scores s X u)∧(∃ v,B.Scores s Y v):=by
  obtain ⟨g,hg,hu⟩:=ha.upper
  obtain ⟨k,hk,hv⟩:=hb.upper
  constructor
  · apply exists_scores ha (hf.sub hk)
    filter_upwards [h,hv] with i hi hv
    exact sub_le (hi.trans (add_le_add_right (hv _) _))
  · apply exists_scores hb (hf.sub hg)
    filter_upwards [h,hu] with i hi hu
    rw [add_comm] at hi
    exact sub_le (hi.trans (add_le_add_right (hu _) _))
lemma Scores.two (ha:ScoreScale.FitsBundle s A) (hb:ScoreScale.FitsBundle s B)
    (hx:A.Scores s X r) (hy:B.Scores s Y t)
    {a b:ℝ} {f g:I→ℝ} (hf:s.Reads f a) (hg:s.Reads g b)
    (h:∀ᶠ i in s.filter,
      (A i).deg (X i)+(B i).deg (Y i) + ↑(f i) ≤
      (A i).deg (U i)+(B i).deg (T i) + ↑(g i)) :
    ∃ u v,A.Scores s U u∧B.Scores s T v∧r+t+a≤u+v+b:=by
  have l:=(hx.2.add hy.2).add hf
  have e:∀ᶠ i in s.filter,
      ↑((A i).price (X i)+(B i).price (Y i)+f i - g i) ≤
        (A i).deg (U i)+(B i).deg (T i):=by
    filter_upwards [h,hx.1,hy.1] with i hi hx hy
    rw [hx.price,hy.price, ← WithBot.coe_add, ← WithBot.coe_add] at hi
    exact sub_le hi
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩:=exists_scores₂ ha hb (l.sub hg).bound e
  refine ⟨u,v,hu,hv,sub_le_iff_le_add.mp ((l.sub hg).le' (hu.2.add hv.2) ?_)⟩
  filter_upwards [e,hu.1,hv.1] with i hi hu hv
  rwa [hu.price,hv.price, ← WithBot.coe_add,WithBot.coe_le_coe] at hi
variable {C:Stage} {P:StagePortal s (fun i=>(W i).C) C}
variable {x y:C.Obj}
lemma relax_grade (c:P.Link A.obj x) (d:P.Link B.obj y)
    (ha:ScoreScale.FitsBundle s A) (hb:ScoreScale.FitsBundle s B)
    {da:x.Cut→WithBot ℝ} {db:y.Cut→WithBot ℝ} {i j:ℝ}
    (ra:Relax (A.Cap c) da i) (rb:Relax (B.Cap d) db j)
    (F:A.obj.Arrow B.obj) (F':(OAI.NumberTheory.RFS.Stage.Obj.Hom x y)) (e:c.map d F=F')
    {a b:ℝ} (u v)
    (h:∀ X Y,c.cut X=u→d.cut Y=v →
      ∃ f g,s.Reads f a∧s.Reads g b ∧ ∀ᶠ i in s.filter,
      (A i).deg (X i)+(B i).deg (Y i) + ↑(f i) ≤
      (A i).deg (X i⊓(F i).comap (Y i)) +
        (B i).deg ((F i).map (X i)⊔Y i) + ↑(g i)) :
    da u+db v + ↑a≤da (u⊓F'.comap v)+db (F'.map u⊔v) + ↑b:=by
  subst F'
  apply ra.two rb
  rintro r t ⟨X,rfl,hx⟩ ⟨Y,rfl,hy⟩
  obtain ⟨f,g,hf,hg,hfg⟩:=h X Y rfl rfl
  obtain ⟨p,q,hp,hq,e⟩:=hx.two ha hb hy hf hg hfg
  refine ⟨p,q,⟨_,?_,hp⟩,⟨_,?_,hq⟩,e⟩
  · rw [c.cut_inf,c.cut_comap d]
  · rw [d.cut_sup,c.cut_map d]
end BundleFam
variable [∀ i,(W i).Sound]
namespace ScoreScale.FitsBundle
variable {A B:BundleFam W}
lemma prod (ha:ScoreScale.FitsBundle s A) (hb:ScoreScale.FitsBundle s B) :
    ScoreScale.FitsBundle s (A.prod B) where
  vol:=(ha.vol.add hb.vol).congr fun i=>(Obj.vol_prod _ _).symm
  mass:=(ha.mass.add hb.mass).congr fun i=>(Bundle.mass_prod _ _).symm
  upper:=by
    obtain ⟨f,hf,hu⟩:=ha.upper
    obtain ⟨g,hg,hv⟩:=hb.upper
    refine ⟨_,hf.add hg,?_⟩
    filter_upwards [hu,hv] with i hu hv X
    rw [WithBot.coe_add]
    exact (Bundle.deg_le_split _ _ X).trans (add_le_add (hu _) (hv _))
end ScoreScale.FitsBundle
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle.Semistable
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound] {A:W.Bundle}
variable (h:A.Semistable)
include h
def neutralLattice:CompleteSublattice A.obj.Cut :=
  .rankOfClosed {X | A.Neutral X} A.neutral_bot h.top
    (fun _ _=>h.sup) (fun _ _=>h.inf) h.isClosed_neutral
variable {ι:Sort*} {F:ι→A.obj.Cut}
lemma iSup (k:∀ i,A.Neutral (F i)):A.Neutral (⨆ i,F i) :=
  h.neutralLattice.iSup_mem k
lemma iInf (k:∀ i,A.Neutral (F i)):A.Neutral (⨅ i,F i) :=
  h.neutralLattice.iInf_mem k
end OAI.NumberTheory.RFS.WC.Bundle.Semistable
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Tower Stage Filter
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
section
variable (A:W.Bundle) (v:V) {T:Tower (W.motion v)}
  (g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) T)) (L:T.Lat)
def Pass (X:A.obj.Cut):Prop :=
  ∀ ⦃x⦄, x∈A.base v→x∈A.red v X → g x∈L
omit [W.Sound] in
lemma pass_iff {d M} (ha:g.Sends (A.base v) M) (hb:g.Sends ((A.base v).down d) L)
    (X) :
    A.Pass v g L X↔A.trace v d X≤(g.win ha hb).ker:=by
  constructor
  · intro h y hy
    obtain ⟨x,hx,rfl⟩:=Sub.mem_cut.mp hy
    rw [Obj.Hom.mem_ker,Hom.win_cls,Lat.cls_eq_zero]
    exact h x.property hx
  · intro h x hx hX
    have k:=h (Sub.mem_cut.mpr ⟨⟨x,hx⟩,hX,rfl⟩)
    rw [Obj.Hom.mem_ker,Hom.win_cls,Lat.cls_eq_zero] at k
    exact k
omit [W.Sound] in
private lemma window_for :
    ∃ d M,0≤d∧g.Sends (A.base v) M∧g.Sends ((A.base v).down d) L:=by
  obtain ⟨b,hb⟩:=g.sends_tail (A.base v)
  obtain ⟨d,hd,h⟩:=((eventually_ge_atTop 0).and ((T.tail b).ev_down_le L)).exists
  exact ⟨_,_,hd,hb,(hb.down d).mono le_rfl h⟩
lemma isClosed_pass:IsClosed {X | A.Pass v g L X}:=by
  obtain ⟨_,_,_,ha,hb⟩:=A.window_for v g L
  simp only [A.pass_iff v g L ha hb]
  exact isClosed_le (A.continuous_cut_red ..) continuous_const
lemma pass_bot:A.Pass v g L ⊥ := by
  obtain ⟨_,_,_,ha,hb⟩:=A.window_for v g L
  simp [A.pass_iff v g L ha hb]
end
variable {A B:W.Bundle} {v:V} {T:Tower (W.motion v)} {L:T.Lat}
  {g:(OAI.NumberTheory.RFS.Tower.Hom (B.loc v) T)} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {k:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
  {X:A.obj.Cut} {Y:B.obj.Cut}
lemma Pass.comp_spec (h:B.Pass v g L Y) (p:A.Spec B f v k) (hle:f.map X≤Y) :
    A.Pass v (g.comp k) L X :=
  fun _ hx hx'=>h (p.sends hx) (p.carries hle hx')
lemma Semistable.pass_grade
    (a:A.Semistable) (b:B.Semistable) (i:A.Integral B f) (p:A.Spec B f v k)
    (hx:A.Neutral X) (hy:B.Neutral Y)
    (h:A.Pass v (g.comp k) L X) (h':B.Pass v g L Y) :
    B.Pass v g L (f.map X⊔Y):=by
  obtain ⟨d,_,hd,ha,hb⟩:=B.window_for v g L
  rw [B.pass_iff v g L ha hb,(a.trace_grade b i p hx hy hd).2]
  refine sup_le ?_ ((B.pass_iff v g L ha hb Y).mp h')
  rw [Obj.Hom.map_le]
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Sub.mem_cut.mp hx
  rw [Obj.Hom.mem_ker,Spec.bar,Hom.win_cls,Hom.win_cls,Lat.cls_eq_zero]
  exact h y.property hy
lemma Semistable.pass_sup {Y':B.obj.Cut} (b:B.Semistable)
    (hy:B.Neutral Y) (hy':B.Neutral Y')
    (h:B.Pass v g L Y) (h':B.Pass v g L Y') :
    B.Pass v g L (Y⊔Y'):=by
  simpa using b.pass_grade b B.integral_id (B.spec_id v) hy hy' h h'
lemma Integral.pass_modify (i:A.Integral B f) (L:B.Bases)
    (h:∀ᶠ v in cofinite,L v=B.base v) (hx:A.Good X)
    (hp:∀ v,A.Pass v (A.hot B f v) (L v) X) :
    (A.sub X hx).Integral (B.modify L h) (f.comp X.incl):=by
  refine (i.comp (A.integral_incl X hx)).modify_right L h ?_
  intro v
  rw [((i.specialize v).comp (A.spec_incl X hx v)).hot]
  exact fun x k=>hp v k x.property
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Stage Stage.Obj Tower WC WC.Bundle
variable {V:Type} {wt:V→ℝ} {W:WC wt} {A B C:W.Bundle}
variable {v:V} {r:ℝ}
namespace Spec
variable {f f':(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {g g':(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
variable (p:A.Spec B f v g) (q:A.Spec B f' v g')
lemma bar_cls (r) (x) :
    p.bar r ((A.base v).cls _ x) =
      (B.base v).cls _ ⟨g x,p.sends x.2⟩:=Tower.Hom.win_cls ..
lemma bar_cls_eq_zero (r) (x) :
    p.bar r ((A.base v).cls _ x)=0↔g x∈(B.base v).down r:=by
  rw [p.bar_cls,Lat.cls_eq_zero]
lemma bar_zero (h:g.Sends (A.base v) ((B.base v).down r)) :
    p.bar r=0:=by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x,rfl⟩:=(A.base v).cls_surj _ x
  exact (p.bar_cls_eq_zero ..).mpr (h x.2)
lemma bar_close (h:(g-g').Sends (A.base v) ((B.base v).down r)) :
    p.bar r=q.bar r:=by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x,rfl⟩:=(A.base v).cls_surj _ x
  rw [p.bar_cls,q.bar_cls,Lat.cls_eq_cls]
  exact h x.2
lemma bar_eq (e:f=f') (r):p.bar r=q.bar r:=by
  obtain rfl:=e
  obtain rfl:=p.unique q
  rfl
variable [W.Sound]
lemma bar_comp {h:(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj C.obj)} {k}
    (t:B.Spec C h v k) (p:A.Spec B f v g) (r) :
    (t.comp p).bar r=(t.bar r).comp (p.bar r):=by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x,rfl⟩:=(A.base v).cls_surj _ x
  rw [bar_cls,Obj.Hom.comp_apply,bar_cls,bar_cls]
  rfl
end Spec
namespace Semistable
variable [W.Sound]
variable (ha:A.Semistable) (hb:B.Semistable)
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} (hf:A.Integral B f) {g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
include ha hb hf
lemma trace_ker (p:A.Spec B f v g) (hr:0≤r) :
    A.trace v r f.ker=(p.bar r).ker:=by
  unfold Obj.Hom.ker
  rw [ha.trace_comap hb hf p B.neutral_bot hr,trace_bot]
lemma trace_range (p:A.Spec B f v g) (hr:0≤r) :
    B.trace v r f.range=(p.bar r).range:=by
  unfold Obj.Hom.range
  rw [ha.trace_map hb hf p ha.top hr,trace_top]
end Semistable
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta PoleTest
private lemma find_disk (z:ℂ) (h:1/2<z.re) :
    ∃ x:ℝ,1<x ∧ ‖x - z‖ < x - 1/2:=by
  obtain ⟨x,hx,far⟩:=exists_gt (max (1:ℝ) (‖z‖^2/(2*z.re-1))) |>.imp
    (fun _ hx=>max_lt_iff.mp hx)
  rw [div_lt_iff₀ (by linarith)] at far
  refine ⟨x,hx,(sq_lt_sq₀ (norm_nonneg _) (by linarith)).mp ?_⟩
  rw [Complex.sq_norm,Complex.normSq_apply] at far ⊢
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  linarith
variable (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
private lemma finite_disk (x:ℝ) :
    Set.Finite {w:Spectrum K | ‖x - w.z‖ < x - 1/2}:=by
  obtain ⟨j,hj⟩:=pow_unbounded_of_one_lt (‖(x:ℂ)‖ + (x - 1/2)) (by norm_num:(1:ℝ)<2)
  refine (spectrum_finite K j).subset ?_
  intro w hw
  have h:=norm_sub_le (x:ℂ) (x - w.z)
  rw [sub_sub_cancel] at h
  exact h.trans ((add_le_add le_rfl (le_of_lt hw)).trans hj.le)
private lemma violator (h:¬ RH K) :
    ∃ (x:ℝ) (i:Spectrum K),1<x ∧ ‖x - i.z‖ < x - 1/2 ∧ ∀ w:Spectrum K, ‖x - i.z‖ ≤ ‖x - w.z‖ := by
  obtain ⟨w,right⟩:∃ w:Spectrum K,1/2<w.z.re:=by
    obtain ⟨w,ne⟩:=not_forall.mp h
    rcases lt_or_gt_of_ne ne with l|r
    · exact ⟨reflect K w,by rw [reflect_z,Complex.sub_re,Complex.one_re];linarith⟩
    · exact ⟨w,r⟩
  obtain ⟨x,hx,gap⟩:=find_disk _ right
  obtain ⟨i,hi,min⟩:=Set.exists_min_image _ (fun w:Spectrum K => ‖x - w.z‖) (finite_disk K x) ⟨w,gap⟩
  refine ⟨x,i,hx,hi,fun u => ?_⟩
  rcases lt_or_ge ‖x - u.z‖ (x - 1/2) with inside|outside
  · exact min u inside
  · exact (le_of_lt hi).trans outside
private lemma damp (A B:Band) (x r t:ℝ) :
    echo (fun w:Spectrum K=>toll A B w.z) (fun w=>x - w.z) r 0 t =
      (↑(kernel K A B 0 t*exp (-(t*(x-1/2)))):ℂ):=by
  rw [Complex.ofReal_mul,Complex.ofReal_exp]
  refine HasSum.tsum_eq (((kernel_sum K A B 0 t).mul_right _).congr_fun (fun w => ?_))
  rw [sample,pow_zero,mul_one,mul_assoc,carrier, ← Complex.exp_add,pulse]
  congr 2
  push_cast
  ring
lemma line_test (A B:Band) (σ C:ℝ)
    (obs:∀ᶠ t in atTop, |kernel K A B 0 t| ≤ σ*kernel K A B 0 t+C*t)
    (mode:σ=0 ∨ ∀ w:Spectrum K,w.z.im≠0) :
    RH K:=by
  by_contra bad
  obtain ⟨x,i,hx,gap,min⟩:=violator K bad
  let c (w:Spectrum K):=toll A B w.z
  let z (w:Spectrum K):=x - w.z
  have stable (w:Spectrum K):0<(z w).re:=by
    rw [Complex.sub_re,Complex.ofReal_re]
    linarith [w.strip.2]
  let r := ‖z i‖
  have hr:0<r:=(stable i).trans_le (Complex.re_le_norm _)
  have basis:PoleTest.Basis c z r:=⟨(corners_sum K A B).summable.norm,hr,stable,min⟩
  obtain ⟨b,hb,bl⟩:=exists_between gap
  let δ:=x - 1/2 - b
  obtain ⟨T,hT⟩:=eventually_atTop.mp ((eventually_gt_atTop 0).and obs)
  refine basis.impossible (σ:=σ) (M := |C| / δ) (hT T le_rfl).1 hb ?_ ?_
    (i:=i) rfl (toll_ne K A B i) ?_ ?_
  · intro t ht
    obtain ⟨tp,le⟩:=hT _ ht
    have bound:C*t ≤ |C| / δ*exp (t*δ):=by
      (have p:0<δ:=(by unfold δ;linarith);apply (mul_le_mul_of_nonneg_right (le_abs_self C) tp.le).trans;rw [div_mul_eq_mul_div,le_div_iff₀ p];linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*δ)) (abs_nonneg C),abs_nonneg C])
    unfold c z
    rw [damp,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),Complex.ofReal_re,
      show -(t*b)=t*δ + -(t*(x-1/2)) by ring,exp_add,
      ← mul_assoc (|C| / δ), ← mul_assoc σ,← add_mul]
    exact mul_le_mul_of_nonneg_right (le.trans (by gcongr)) (exp_pos _).le
  · refine mode.imp_right (fun h w e=>h w ?_)
    have:=congrArg Complex.im e
    simp [z] at this
    exact this
  · exact (finite_disk K x).subset (fun w (e:z w=z i) =>
      (congrArg (‖·‖) e).trans_lt gap)
  · intro w e
    exact congrArg (toll A B) (sub_right_inj.mp e)
lemma pairs_two {i:ℝ} (hi:0 < i):pairs {0,i} = {(0,i)}:=by
  ext ⟨x,y⟩
  simp [mem_pairs]
  constructor
  · rintro ⟨hx,hy,lt⟩;constructor <;> grind
  · rintro ⟨rfl,rfl⟩
    exact ⟨Or.inl rfl,Or.inr rfl,hi⟩
variable {K} {D H:ℝ} {A:Band} {m:ℕ}
omit [IsGalois ℚ K] in
lemma Shadow.listen (h:Shadow K D A m H) :
    ∃ B:ℝ,0≤B ∧ ∀ᶠ t in atTop, ∀ c,Hue K c →
      -(B*t)≤blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t):=by
  obtain ⟨C,L,hc,hl,test⟩:=h.law (m+1) 1 (by positivity) zero_lt_one
  refine ⟨C+|down K A m+H+1|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 10] with t gt high c hue
  have pos:0<t:=by positivity
  have g:Gaps L {t}:=by
    constructor
    · simpa
    · intro i hi j hj lt
      simp at hi hj;grind
  let f (i:ℝ):=if i=0 then (m:ℝ) else 1
  have amount:Amount (m+1) {t} m f :=
    ⟨h.low,ite_eq_left rfl,by simp [f,pos.ne',high_amt high],by simp [f,pos.ne,pos.ne']⟩
  specialize test g (Or.inl (by simp)) amount (fun i=>if i=0 then 1 else c)
    (fun _ _=>by split;exact hue_one K;exact hue)
  simp [energyFee,payPairs,pairs_two pos,f,pos.ne',ideal,ping,exactBand] at test
  (have m₁:(1:ℝ) ≤ m:=(by exact_mod_cast h.low);have u:=le_abs_self (down K A m+H+1);have p:=mul_le_mul_of_nonneg_left (show 1≤t by linarith) (abs_nonneg (down K A m+H+1));by_contra! bad;linarith [mul_le_mul_of_nonneg_right m₁ (show 0 ≤ -(blend c (kernel ℚ A refBand 0 t) (kernel K A refBand 0 t)) by linarith [mul_nonneg hc pos.le,mul_nonneg (abs_nonneg (down K A m+H+1)) pos.le])])
local instance rinst05fde00a:rankInstanceType (@ratGal) := @ratGal
lemma rat_frequency_ne (w:Spectrum ℚ):w.z.im≠0:=by
  intro e
  apply no_real_zero w.z.re
  have z:(w.z.re:ℂ)=w.z:=Complex.ext rfl e.symm
  rw [z]
  exact w.root
lemma Shadow.line (h:Shadow K D A m H):RH ℚ∧RH K:=by
  obtain ⟨B,hb,obs⟩:=h.listen
  have dg:=one_d K
  have rat:RH ℚ:=by
    apply line_test ℚ A refBand 1 (2*B) _ (.inr rat_frequency_ne)
    filter_upwards [obs,eventually_ge_atTop 0] with t g tp
    (have p:=g 0 ⟨neg_nonpos.mpr (inv_nonneg.mpr (zero_le_one.trans dg)),zero_le_one⟩;unfold blend at p;rw [abs_le];constructor <;> linarith [mul_nonneg hb tp])
  refine ⟨rat, ?_⟩
  let E:=envelope ℚ D
  apply line_test K A refBand 0 (d K*B+(d K+1)*E) _ (.inl rfl)
  filter_upwards [obs,eventually_ge_atTop 1] with t g tp
  set x:=kernel ℚ A refBand 0 t
  set y:=kernel K A refBand 0 t
  have q : |x| ≤ E:=envelope_bound ℚ h.shelf (shelf_ref h.shelf.large) (.inr rat)
  have lo : -(B*t)≤y:=by simpa [blend] using g 1 (hue_one K)
  have hi:y≤d K*B*t+(d K+1)*x:=by
    have a : -(B*t)≤blend (-(d K)⁻¹) x y:=g _ ⟨le_rfl,by (field_simp;linarith )⟩
    (unfold blend at a;have hp:=d_pos K;field_simp at a;linarith)
  (have u:0≤E:=(abs_nonneg _).trans q;have a:=mul_le_mul_of_nonneg_left tp u;rw [mul_one] at a;have b:=mul_le_mul_of_nonneg_left ((abs_le.mp q).2.trans a) (show 0≤d K+1 by linarith);have l:=mul_le_mul_of_nonneg_right dg (mul_nonneg hb (zero_le_one.trans tp));rw [abs_le];constructor <;> linarith [mul_nonneg (show 0≤d K+1 by linarith) (mul_nonneg u (zero_le_one.trans tp))])
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Tally
open scoped Topology
def tone (u t:ℝ):=Complex.exp (u*t*Complex.I)
lemma norm_tone (u t:ℝ) : ‖tone u t‖ = 1:=by
  rw [tone,Complex.norm_exp,← Complex.ofReal_mul,Complex.re_ofReal_mul,
    Complex.I_re,mul_zero,exp_zero]
lemma tone_zero (t:ℝ):tone 0 t=1:=by simp [tone]
lemma tone_add (u v t:ℝ):tone (u+v) t=tone u t*tone v t:=by
  simp [tone,add_mul,Complex.exp_add]
structure Stroke where
  times:Finset ℝ
  wt:ℝ→ℝ
  nn:∀ i∈times,0≤wt i
  total:(∑ i∈times,wt i)=1
def Stroke.probe (s:Stroke) (u:ℝ) :=
  ∑ i∈s.times,s.wt i*tone u i
def Stroke.Ready (s:Stroke) (L B:ℝ) :=
  Gaps L s.times ∧
  ∀ i∈s.times,2*exp (-i/10) ≤ s.wt i∧B*s.wt i≤1
structure Wash (L B:ℝ) where
  stroke:ℕ→Stroke
  ready:∀ᶠ n in atTop,(stroke n).Ready L B
  fee:Tendsto (fun n=>energyFee (stroke n).times (stroke n).wt) atTop (𝓝 0)
  probe (u:ℝ):Tendsto (fun n=>(stroke n).probe u) atTop (𝓝 (if u=0 then 1 else 0))
namespace Harm
def note (n:ℕ):=1/(n+1:ℝ)
lemma interval (n:ℕ):∃ m≥n,
    (∑ k∈Finset.Ico n m,note k)∈Set.Icc (n+1:ℝ) (n+2):=by
  have ex:∃ m,(n+1:ℝ) ≤ ∑ k∈Finset.Ico n m,note k:=by
    obtain ⟨m,mn,big⟩:=((eventually_ge_atTop n).and (tendsto_sum_range_one_div_nat_succ_atTop.eventually
      (eventually_ge_atTop (n+1 + ∑ k∈Finset.range n,note k)))).exists
    refine ⟨m,?_⟩
    rw [Finset.sum_Ico_eq_sub _ mn,le_sub_iff_add_le]
    exact big
  have h:=Nat.find_spec ex
  have gt:n<Nat.find ex:=by
    by_contra! le
    rw [Finset.Ico_eq_empty_of_le le,Finset.sum_empty] at h
    linarith
  refine ⟨_,gt.le,h,?_⟩
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (show Nat.find ex≠0 by omega)
  have small:=Nat.find_min ex (show k<Nat.find ex by omega)
  rw [hk,Finset.sum_Ico_succ_top (by omega)]
  have:note k≤1:=by (unfold note;exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
  linarith
def last (n):=(interval n).choose
def span (n):=Finset.Ico n (last n)
def mass (n) := ∑ k∈span n,note k
lemma last_ge (n):n≤last n:=(interval n).choose_spec.1
lemma mass_ge (n:ℕ):(n+1:ℝ) ≤ mass n:=(interval n).choose_spec.2.1
lemma mass_le (n):mass n≤n+2:=(interval n).choose_spec.2.2
def slot (a:ℝ) (k:ℕ):=a*(k+1)
variable {a:ℝ}
lemma slot_strict (ha:0<a):StrictMono (slot a) :=
  fun _ _ _=>by (rename_i i j h;exact mul_lt_mul_of_pos_left (add_lt_add_left (Nat.cast_lt.mpr h) _) ha)
def weight (a:ℝ) (n:ℕ) (i:ℝ):=a/mass n/i
lemma weight_slot (ha:0<a) (n k:ℕ) :
    weight a n (slot a k)=note k/mass n:=by
  rw [weight,slot,note]
  field_simp
def beat (ha:0<a) (n:ℕ):Stroke where
  times:=(span n).image (slot a)
  wt:=weight a n
  nn i hi:=by
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hi
    (rw [weight_slot ha];have h:0 < mass n:=(by linarith [mass_ge n,Nat.cast_nonneg (α:=ℝ) n]);unfold note;positivity)
  total:=by
    rw [Finset.sum_image (slot_strict ha).injective.injOn]
    simp_rw [weight_slot ha]
    rw [← Finset.sum_div]
    exact div_self (by change mass n≠0;linarith [mass_ge n])
lemma gaps (ha:0<a) (n:ℕ):Gaps a (beat ha n).times:=by
  constructor
  · intro i h
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp h
    (simp only [slot] at *; positivity)
  · intro i hi j hj lt
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · (simp only [slot] at *; nlinarith )
    obtain ⟨m,_,rfl⟩:=Finset.mem_image.mp hi
    (have t:m<k:=(slot_strict ha).lt_iff_lt.mp lt;have x:(m:ℝ)+1≤k:=(by exact_mod_cast (show m+1≤k from t));unfold slot;linarith [mul_le_mul_of_nonneg_left x ha.le])
lemma fee (ha:0<a) (n:ℕ) :
    energyFee (beat ha n).times (beat ha n).wt=a/mass n:=by
  refine Eq.trans ?_ ((congrArg (· * (a/mass n)) (beat ha n).total).trans (one_mul _))
  rw [energyFee,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [sq,mul_assoc]
  congr 1
  exact div_mul_cancel₀ _ ((gaps ha n).pos _ hi).ne'
lemma ready (B:ℝ) :
    ∀ᶠ n in atTop, ∀ a (ha:0<a),1≤a→(beat ha n).Ready a B:=by
  have t:=(tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.atTop_div_const (by positivity:(0:ℝ)<10))
  obtain ⟨R,h⟩:=eventually_atTop.mp (t.eventually (ge_mem_nhds (by positivity:(0:ℝ)<1/400)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max R B))]
    with n big a ha one
  refine ⟨gaps ha n,?_⟩
  intro i hi
  obtain ⟨k,hk,e⟩:=Finset.mem_image.mp hi
  have nk:=(Finset.mem_Ico.mp hk).1
  have ni:(n:ℝ)+1 ≤ i:=by (rw [← e,slot];exact (add_le_add_left (Nat.cast_le.mpr nk) _).trans (le_mul_of_one_le_left (by positivity) one))
  change _≤weight a n i∧B*weight a n i≤1
  rw [weight,div_div,← mul_div_assoc]
  have mn:=mass_ge n
  have p:0 < mass n*i:=by nlinarith
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor
  · have sm:(i/10)^2*exp (-(i/10))≤1/400:=h i (by grind)
    rw [neg_div]
    nlinarith [mass_le n,exp_pos (-(i/10)),2*i - mass n,2*i^2 - mass n*i]
  · (have x:a ≤ i:=(by rw [← e,slot];linarith [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) k)]);have y:B ≤ mass n:=(by linarith [(max_le_iff.mp big).2]);linarith [mul_le_mul y x ha.le (by linarith [Nat.cast_nonneg (α:=ℝ) n]:0 ≤ mass n)])
private lemma oscillation (f:ℕ→ℂ) (h:∀ k, ‖f k‖ = 1) (n m:ℕ) (le:n ≤ m) :
    ‖∑ k∈Finset.Ico n m,note k*(f k - f (k+1))‖ ≤ 2*note n:=by
  have part (j:ℕ) (nj:n≤j) :
      ‖(∑ k∈Finset.Ico n j,note k*(f k - f (k+1)))+note j*f j‖ ≤
        2*note n - note j:=by
    induction j,nj using Nat.le_induction with
    | base =>
      rw [Finset.Ico_self,Finset.sum_empty,zero_add,norm_mul,h,Complex.norm_real]
      (rw [Real.norm_eq_abs,abs_of_pos (show 0<note n by unfold note;positivity)];linarith)
    | succ j nj ih =>
      rw [Finset.sum_Ico_succ_top nj,mul_sub, ← add_sub_assoc,
        sub_add, ← sub_mul, ← Complex.ofReal_sub]
      apply (norm_sub_le ..).trans
      rw [norm_mul,h,Complex.norm_real]
      have d:note (j+1)≤note j:=by (unfold note;exact one_div_le_one_div_of_le (by positivity) (by push_cast;linarith))
      (rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr d)];linarith)
  set s := ∑ k∈Finset.Ico n m,note k*(f k - f (k+1))
  have up:=norm_sub_le (s+note m*f m) (note m*f m)
  rw [add_sub_cancel_right,norm_mul,h,Complex.norm_real] at up
  (rw [Real.norm_eq_abs,abs_of_pos (show 0<note m by unfold note;positivity)] at up;linarith [part m le])
lemma probe_bound (ha:0<a) (n:ℕ) (u:ℝ) :
    ‖(beat ha n).probe u‖ * mass n * ‖tone u a - 1‖ ≤ 2*note n:=by
  have mp:0 < mass n:=by linarith [mass_ge n]
  rw [norm_sub_rev,
    show ‖(beat ha n).probe u‖ * mass n = ‖(beat ha n).probe u*mass n‖ by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg mp.le],
    ← norm_mul]
  apply le_trans (b := ‖∑ k∈span n,
    note k*(tone u (slot a k) - tone u (slot a (k+1)))‖)
  · apply le_of_eq;congr 1
    rw [Stroke.probe,beat]
    dsimp
    rw [Finset.sum_image (slot_strict ha).injective.injOn,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have shift:tone u (slot a (k+1))=tone u (slot a k)*tone u a:=by
      rw [show slot a (k+1)=slot a k+a by (unfold slot;push_cast;ring)]
      simp only [tone,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
    rw [weight_slot ha,shift,mul_right_comm _ _ (mass n:ℂ),Complex.ofReal_div,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr mp.ne'),mul_assoc,mul_one_sub]
  exact oscillation (fun k=>tone u (slot a k)) (fun _=>norm_tone ..) _ _ (last_ge n)
lemma note_limit:Tendsto note atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
lemma note_pos (n:ℕ):0<note n:=by (simp only [note] at *; positivity)
lemma avoids_alias (L u:ℝ) :
    ∀ᶠ n in atTop, |u| / 2*note n ≤ ‖tone u (L+note n) - 1‖ := by
  by_cases h:tone u L=1
  · have t:=note_limit.const_mul |u|
    rw [mul_zero] at t
    filter_upwards [t.eventually (ge_mem_nhds (by positivity:(0:ℝ)<1/2))] with n sm
    let x:ℂ:=u*note n*Complex.I
    have eq : ‖x‖ = |u| * note n:=by simp [x,abs_of_pos (note_pos n)]
    have add:tone u (L+note n)=tone u L*Complex.exp x:=by
      simp only [tone,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add,x]
    rw [add,h,one_mul]
    have e:=Complex.norm_exp_sub_one_sub_id_le (show ‖x‖ ≤ 1 by linarith)
    nlinarith [norm_sub_norm_le x (Complex.exp x - 1),norm_sub_rev x (Complex.exp x - 1),norm_nonneg x]
  · have t:Tendsto (fun n=>tone u (L+note n)) atTop (𝓝 (tone u L)):=by
      unfold tone
      apply Tendsto.cexp
      have a:=note_limit.const_add L
      rw [add_zero] at a
      exact (a.ofReal.const_mul _).mul_const _
    exact ((note_limit.const_mul (|u| / 2)).eventually_lt (t.sub_const 1).norm
      (by rw [mul_zero];exact norm_pos_iff.mpr (sub_ne_zero.mpr h))).mono (fun _=>le_of_lt)
lemma mass_limit:Tendsto mass atTop atTop :=
  tendsto_atTop_mono (fun n=>by linarith [mass_ge n]) tendsto_natCast_atTop_atTop
end Harm
open Harm
lemma wash {L:ℝ} (h:1≤L) (B:ℝ):Nonempty (Wash L B):=by
  have hp (n):0<L+note n:=by linarith [note_pos n]
  refine ⟨fun n=>beat (hp n) n, ?_, ?_, ?_⟩
  · filter_upwards [ready B] with n hn
    obtain ⟨g,r⟩:=hn _ (hp n) (by linarith [note_pos n])
    exact ⟨g.mono (by linarith [note_pos n]),r⟩
  · simp_rw [fee]
    exact (note_limit.const_add L).div_atTop mass_limit
  · intro u
    split
    · subst u
      apply tendsto_const_nhds.congr
      intro n
      rw [Stroke.probe]
      simp_rw [tone_zero,mul_one, ← Complex.ofReal_sum,Stroke.total,Complex.ofReal_one]
    rename_i hu
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_
      ((tendsto_const_nhds (x:=4 / |u|)).div_atTop mass_limit)
    filter_upwards [avoids_alias L u] with n hn
    have m:=mass_ge n
    rw [le_div_iff₀ (by linarith),le_div_iff₀ (by positivity)]
    (apply le_of_mul_le_mul_right _ (note_pos n);have y:0 ≤ mass n:=(by linarith [Nat.cast_nonneg (α:=ℝ) n]);have z:=mul_le_mul_of_nonneg_left hn (mul_nonneg (norm_nonneg ((beat (hp n) n).probe u)) y);linarith [probe_bound (hp n) n u])
end OAI.NumberTheory.RankCircuits.DES
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage Stage.Obj Tower
namespace WC
variable {V:Type} {wt:V→ℝ}
namespace Anchor
variable {W:WC wt} (R:Anchor W) [R.Law] {A B C D E:W.Bundle}
variable {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)} {v:V} {g:(OAI.NumberTheory.RFS.Tower.Hom (A.loc v) (B.loc v))}
include R
lemma rank_loc (A:W.Bundle) (v):(A.loc v).rank=A.obj.vol:=by
  simpa [R.red_top] using R.rank_red A v ⊤
lemma sync_of_all (h:∀ x,(x,g x)∈(A.prod B).red v f.graph) :
    A.Sync B f v g:=by
  apply Bundle.sync_iff.mpr
  symm
  apply Tower.Sub.eq_of_rank
  · rintro ⟨x,y⟩ hxy
    obtain rfl:g x=y:=(Tower.Hom.mem_graph _).mp hxy
    exact h x
  · rw [R.rank_red,Obj.Hom.len_graph,Tower.Hom.rank_graph,R.rank_loc]
variable {R}
lemma Wire.spec {g} (h:R.Wire A B f g) (v) :
    A.Spec B f v (g v):=by
  refine ⟨R.sync_of_all ?_,h.sends v⟩
  have p:(A.obj.id.prod f).map ⊤ ≤ f.graph :=
    Obj.Hom.map_le.mpr fun _ _=>rfl
  intro x
  have hx:x∈A.red v ⊤ := by rw [R.red_top];trivial
  exact ((R.id A).prod h).carries v p hx
lemma attachSync (h:A.Sync B f v g) {w w'} (hw:R.Wire C A w w')
    (X x y) :
    (x,y)∈(C.prod B).red v ((f.comp w).graphOn X) ↔
    x∈C.red v X∧g (w' v x)=y:=by
  let U:=(C.prod B).red v ((f.comp w).graphOn X)
  let T:=(g.comp (w' v)).shear.sub ((C.prod B).red v (X.prod ⊥))
  have m a b:(a,b)∈T↔a∈C.red v X∧g (w' v a)=b:=by
    unfold T
    rw [R.red_prod,R.red_bot]
    change _∧b - g (w' v a)=0↔_
    rw [sub_eq_zero]
    exact and_congr Iff.rfl eq_comm
  suffices e:U=T by exact (show (x,y)∈U↔_ from e.symm ▸ m x y)
  apply Tower.Sub.eq_of_rank
  · rintro ⟨a,b⟩ hab
    rw [m]
    have p:((w.comp (C.obj.fst B.obj)).prod (C.obj.snd B.obj)).map
        ((f.comp w).graphOn X)≤f.graph :=
      Obj.Hom.map_le.mpr fun _ hx=>hx.2
    exact ⟨(R.fst C B).carries v ((f.comp w).fst_map_graphOn _).le hab,
      (h _ _).mp (((hw.comp (R.fst C B)).prod (R.snd C B)).carries v p hab)⟩
  · unfold T U
    rw [Tower.Iso.rank_sub,R.rank_red,R.rank_red,Cut.len_prod,Cut.len_bot,add_zero,Obj.Hom.len_graphOn]
private lemma combineSync {u u' w w' z z'} {r:(OAI.NumberTheory.RFS.Stage.Obj.Hom C.obj E.obj)}
    {s:(OAI.NumberTheory.RFS.Tower.Hom (C.loc v) (E.loc v))}
    (h:A.Sync B f v g) (hu:C.Sync D u v u')
    (hw:R.Wire (C.prod D) A w w')
    (hz:R.Wire ((C.prod D).prod B) E z z')
    (hr:∀ x,z ((x,u x),f (w (x,u x)))=r x)
    (hs:∀ x,z' v ((x,u' x),g (w' v (x,u' x)))=s x) :
    C.Sync E r v s:=by
  apply R.sync_of_all
  intro x
  have hp:=((R.fst C D).comp (R.fst (C.prod D) B)).prod hz
  rw [← hs x]
  refine hp.carries v ?_ ((attachSync h hw _ _ _).mpr
    ⟨(hu _ _).mpr rfl,rfl⟩)
  apply Obj.Hom.map_le.mpr
  rintro ⟨⟨x,y⟩,b⟩ hx
  obtain ⟨rfl,rfl⟩:u x=y∧(f.comp w) (x,y)=b:=Obj.Hom.mem_graphOn.mp hx
  exact (hr x).symm
variable (R)
lemma red_graphOn (h:A.Sync B f v g) (X x y) :
    (x,y)∈(A.prod B).red v (f.graphOn X) ↔
    x∈A.red v X∧g x=y:=attachSync h (R.id A) _ _ _
lemma carries (h:A.Sync B f v g) {X Y} (hl:f.map X≤Y) :
    g.Carries (A.red v X) (B.red v Y):=by
  intro x hx
  exact (R.snd A B).carries v ((f.snd_map_graphOn X).trans_le hl)
    ((R.red_graphOn h X _ _).mpr ⟨hx,rfl⟩)
lemma compSync (h:A.Sync B f v g) {u u'} (hu:C.Sync A u v u') :
    C.Sync B (f.comp u) v (g.comp u') :=
  combineSync h hu (R.snd C A) (R.snd (C.prod A) B) (fun _=>rfl) (fun _=>rfl)
lemma addSync (h:A.Sync B f v g) {u u'} (hu:A.Sync B u v u') :
    A.Sync B (f+u) v (g+u') :=
  combineSync h hu (R.fst A B)
    ((R.snd (A.prod B) B).add ((R.snd A B).comp (R.fst (A.prod B) B)))
    (fun _=>rfl) (fun _=>rfl)
lemma negSync (h:A.Sync B f v g):A.Sync B (-f) v (-g) :=
  R.compSync ((R.id B).neg.spec v).sync h
end Anchor
end WC
end OAI.NumberTheory.RFS
end
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS
open Stage WC
variable {V I:Type} {wt:V→ℝ} {s:ScoreScale I} {W:I→WC wt}
namespace BundleFam
variable {C:Stage} {P:StagePortal s (fun i=>(W i).C) C}
variable {A:BundleFam W} {x:C.Obj}
variable (c:P.Link A.obj x)
lemma closed_cap [C.Full] (hs:s.Free):IsClosed {p:x.Cut×ℝ | A.Cap c p.1 p.2}:=by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨u,r⟩ h
  obtain ⟨U,rfl⟩:=c.cut_surj u
  let f:Bool → ∀ i,(A i).obj.Cut→ℝ
    | false=>fun i X=>d1 (U i) X
    | true=>fun i X=>(A i).price X
  let t:=fun b:Bool=>if b then r else 0
  have hd (X:A.obj.Cuts) :
      s.Reads (fun i=>f false i (X i)) (dist (c.cut U) (c.cut X)):=by
    simp only [f,dist_eq_d1,d1_eq]
    exact (c.reads_gap U X).add (c.reads_gap X U)
  obtain ⟨X,hx,hX⟩:=s.diagonal hs f t (fun i=>(A i).Good) (by
    intro _ ε hε
    obtain ⟨⟨v,q⟩,hq,hd'⟩:=Metric.mem_closure_iff.mp h ε hε
    change A.Cap c v q at hq
    obtain ⟨Y,rfl,hy⟩:=hq
    rw [Prod.dist_eq,max_lt_iff] at hd'
    refine ⟨Y,hy.1,?_⟩
    rintro (_|_) -
    · exact ((hd Y).tendsto.dist tendsto_const_nhds).eventually_lt_const
        (by simpa [t,Real.dist_eq] using hd'.1)
    · exact (hy.2.tendsto.dist tendsto_const_nhds).eventually_lt_const
        (by rw [dist_comm];exact hd'.2))
  exact ⟨X,(dist_eq_zero.mp ((hd X).unique (hX false))).symm,hx,hX true⟩
lemma cap_bdd (ha:ScoreScale.FitsBundle s A):∃ t, ∀ u r,A.Cap c u r → r≤t:=by
  obtain ⟨g,hg,h⟩:=ha.upper
  refine ⟨s.score g,?_⟩
  rintro _ _ ⟨X,rfl,hx⟩
  exact hx.le hg.reads (h.mono fun _ hi=>hi _)
variable [∀ i,(W i).Sound]
lemma cap_bot:A.Cap c ⊥ 0 :=
  ⟨_,c.cut_bot,scores_of_deg s.reads_zero (.of_forall fun i=>by simp [(A i).deg_bot])⟩
lemma cap_top (ha:ScoreScale.FitsBundle s A):∃ t,A.Cap c ⊤ t :=
  ⟨_,_,c.cut_top,scores_of_deg ha.mass.reads (.of_forall fun i=>(A i).deg_top)⟩
end BundleFam
end OAI.NumberTheory.RFS
end
section
section
section
namespace OAI.NumberTheory.RFS.WC
open Bundle
variable {V:Type} {wt:V→ℝ} {W:WC wt} {F:W.Face}
structure Coat.Matches (c d:W.Coat F):Prop where
  integral:c.bundle.Integral d.bundle F.obj.id
  inv:d.bundle.Integral c.bundle F.obj.id
  sync (v):c.bundle.Sync d.bundle F.obj.id v (F.loc v).id
namespace Coat.Matches
variable [W.Sound] {c d e:W.Coat F}
lemma refl (c:W.Coat F):c.Matches c :=
  ⟨c.bundle.integral_id,c.bundle.integral_id,fun v=>(c.bundle.spec_id v).sync⟩
lemma symm (h:c.Matches d):d.Matches c :=
  ⟨h.inv,h.integral,fun v=>(h.sync v).inverse
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)⟩
lemma trans (h:c.Matches d) (k:d.Matches e):c.Matches e :=
  ⟨without_expected_type k.integral.comp h.integral,without_expected_type h.inv.comp k.inv,
   fun v=>without_expected_type (k.sync v).comp (h.sync v)⟩
lemma degree (h:c.Matches d) (X):c.bundle.deg X=d.bundle.deg X:=by
  symm
  have p:=h.integral.map_iso h.inv (fun _=>rfl) (fun _=>rfl) X
  erw [Stage.Obj.Hom.id_map] at p;exact p
end OAI.NumberTheory.RFS.WC.Coat.Matches
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Function
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound] {A B C D:W.Bundle}
abbrev Integral.barArrow {f} (hf:A.Integral B f) (v d) :=
  (hf.specialize v).bar d
variable {v:V}
lemma Spec.bar_square {f f' g g' t t' u u'}
    (hf:A.Spec B f v t) (hg:B.Spec D g v u)
    (hf':A.Spec C f' v t') (hg':C.Spec D g' v u')
    (h:g.comp f=g'.comp f') (d) :
    (hg.bar d).comp (hf.bar d)=(hg'.bar d).comp (hf'.bar d):=by
  have k:u.comp t=u'.comp t':=(hg.comp hf).unique (by rw [h];exact hg'.comp hf')
  refine Hom.ext fun z => ?_
  obtain ⟨x,rfl⟩:=(A.base v).cls_surj _ z
  rw [Hom.comp_apply,Hom.comp_apply,bar,bar,bar,bar,Tower.Hom.win_cls,Tower.Hom.win_cls,
    Tower.Hom.win_cls,Tower.Hom.win_cls]
  exact congrArg _ (Subtype.ext (DFunLike.congr_fun k x.val))
lemma Integral.barArrow_square {f f' g g'}
    (hf:A.Integral B f) (hg:B.Integral D g)
    (hf':A.Integral C f') (hg':C.Integral D g')
    (h:g.comp f=g'.comp f') (v d) :
    (hg.barArrow v d).comp (hf.barArrow v d)=(hg'.barArrow v d).comp (hf'.barArrow v d) :=
  Spec.bar_square _ _ _ _ h _
variable {d:ℝ}
lemma Integral.barArrow_endo {f} (hf:A.Integral A f) (hi:Injective f) (v) (hd:0≤d) :
    Bijective (hf.barArrow v d) ∧
    ∀ X,(hf.barArrow v d).map (A.trace v d X)=A.trace v d (f.map X):=by
  let e:(OAI.NumberTheory.RFS.Stage.Obj.Iso A.obj A.obj):=⟨f,hi,Hom.surjective_of_injective hi rfl⟩
  have hl:LeftInverse e.symm.hom f:=e.symm_apply_apply
  have k:A.Integral A e.symm.hom:=hf.inverse hl e.apply_symm_apply le_rfl
  have i:=((hf.specialize v).bar_leftInverse (k.specialize v) hl d).injective
  exact ⟨⟨i,Hom.surjective_of_injective i rfl⟩,(hf.specialize v).bar_map_eq (k.specialize v) hl hd⟩
lemma Integral.barArrow_ker {f} (hf:A.Integral B f)
    (ha:A.Semistable) (hb:B.Semistable) (v) (hd:0≤d) :
    (hf.barArrow v d).ker=A.trace v d f.ker:=by
  simpa using (ha.trace_comap hb hf (hf.specialize v) B.neutral_bot hd).symm
lemma Integral.barArrow_range {f} (hf:A.Integral B f)
    (ha:A.Semistable) (hb:B.Semistable) (v) (hd:0≤d) :
    (hf.barArrow v d).range=B.trace v d f.range:=by
  simpa using (ha.trace_map hb hf (hf.specialize v) ha.top hd).symm
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
namespace OAI.NumberTheory.RFS.WC.Bundle
open Stage Stage.Obj Tower Filter Function
variable {V:Type} {wt:V→ℝ} {W:WC wt} [W.Sound]
variable {A B:W.Bundle}
lemma iso_of_onto {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)}
    (hf:Bijective f)
    (hl:∀ v, ∃ g,A.Spec B f v g ∧ ∀ y∈B.base v, ∃ x∈A.base v,g x=y) :
    ∃ i:A.face.Iso B.face,i.cold.hom=f ∧ ∀ v,A.Sync B f v (i.hot v).hom:=by
  choose g hs ho using hl
  have hot (v):∃ e:(OAI.NumberTheory.RFS.Tower.Iso _ _),e.hom=g v :=
    Tower.Hom.iso_of_onto (hs v).sends (ho v)
      (by rw [A.rank_loc,B.rank_loc];exact Obj.Hom.vol_eq hf)
  choose e he using hot
  let i:(OAI.NumberTheory.RFS.Stage.Obj.Iso _ _):=⟨f,hf⟩
  refine ⟨⟨i,e,?_,?_⟩,rfl,fun v=>he v ▸ (hs v).sync⟩
  · intro v X x
    have s:A.Sync B f v (e v).hom:=he v ▸ (hs v).sync
    constructor
    · have t:B.Sync A i.symm.hom v (e v).inv :=
        s.inverse i.symm_apply_apply (e v).left (e v).right
      have m:i.symm.hom.map (i.hom.map X)≤X:=by
        rw [i.symm.hom.gc]
        rintro _ ⟨y,hy,rfl⟩
        change i.symm (i y)∈X
        rwa [Obj.Iso.symm_apply_apply]
      intro hx
      exact (e v).left x ▸ t.carries m hx
    · exact fun hx=>s.carries le_rfl hx
  · intro v x
    constructor
    · intro hx
      obtain ⟨y,hy,ey⟩:=ho v _ hx
      rw [← he] at ey
      have:y=x:=(e v).toEquiv.injective ey
      exact this ▸ hy
    · rw [he]
      exact fun hx=>(hs v).sends hx
lemma quot_iso_of_onto {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)}
    (hf:Surjective f)
    (hl:∀ v, ∃ g,A.Spec B f v g ∧ ∀ y∈B.base v, ∃ x∈A.base v,g x=y)
    (h:A.Good f.ker) :
    ∃ i:(A.quot f.ker h).face.Iso B.face,i.cold.hom.comp f.ker.proj=f ∧
      ∀ v,(A.quot f.ker h).Sync B i.cold.hom v (i.hot v).hom:=by
  let d:=f.descend f.ker le_rfl
  have dd (x):d (f.ker.proj x)=f x:=f.descend_proj _ _ _
  have cf:d.comp f.ker.proj=f:=Obj.Hom.ext dd
  have db:Bijective d:=by
    constructor
    · intro y z e
      obtain ⟨y,rfl⟩:=f.ker.proj_surjective y
      obtain ⟨z,rfl⟩:=f.ker.proj_surjective z
      rwa [Cut.proj_eq_proj,Obj.Hom.mem_ker,map_sub,sub_eq_zero, ← dd, ← dd]
    · intro y
      obtain ⟨x,rfl⟩:=hf y
      exact ⟨_,dd x⟩
  obtain ⟨i,hi,hs⟩:=iso_of_onto (A:=A.quot f.ker h) (B:=B) db (by
    intro v
    obtain ⟨g,s,ho⟩:=hl v
    have kg:∀ x∈A.red v f.ker,g x=0:=by
      have m:f.map f.ker ≤ ⊥ := (f.gc _ _).mpr le_rfl
      intro x hx
      simpa [B.red_bot] using s.carries m hx
    let j:=g.descend _ kg
    have jj (x):j ((A.red v f.ker).proj x)=g x:=g.descend_proj _ _ _
    refine ⟨j,⟨?_,?_⟩,?_⟩
    · apply (A.spec_proj _ h v).sync.of_comp_surjective (A.red v f.ker).proj_surjective
      rw [cf,Tower.Hom.ext (f:=j.comp _) jj]
      exact s.sync
    · intro _ h0
      obtain ⟨x,hx,rfl⟩:=(A.red v f.ker).mem_quotLat.mp h0
      rw [jj]
      exact s.sends hx
    · intro y hy
      obtain ⟨x,hx,rfl⟩:=ho y hy
      exact ⟨_,(A.spec_proj _ h v).sends hx,jj _⟩)
  exact ⟨i,by rwa [hi],by rwa [hi]⟩
structure Rebind (A B:W.Bundle) (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)) (c:W.Coat B.face):Prop where
  sync (v):c.bundle.Sync B B.obj.id v (B.loc v).id
  integral:A.Integral c.bundle f
  test {X:W.Bundle} {g:(OAI.NumberTheory.RFS.Stage.Obj.Hom B.obj X.obj)} {k}
    (hs:∀ v, ∃ l,c.bundle.Spec X g v l)
    (hf:A.Fee X (g.comp f) k):c.bundle.Fee X g k
lemma rebind_of_onto {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom A.obj B.obj)}
    (hf:Surjective f)
    (hl:∀ v, ∃ g,A.Spec B f v g ∧ ∀ y∈B.base v, ∃ x∈A.base v,g x=y)
    (hr:A.Rational B f) :
    ∃ c,Rebind A B f c:=by
  obtain ⟨i,hf',hs⟩:=quot_iso_of_onto hf hl hr.ker
  obtain ⟨c,e⟩:=WC.Sound.transport_ex _ i
  refine ⟨c,?_,?_,?_⟩
  · intro v
    apply (e.spec v).sync.of_comp_surjective
      (show RightInverse (i.hot v).inv _ from (i.hot v).right).surjective
    exact hs v
  · rw [← hf']
    exact e.integral.comp (A.integral_proj _ _)
  · intro X g k _ hg
    have t:(A.quot _ hr.ker).Fee X (g.comp i.cold.hom) k:=by
      apply (fee_proj_iff _).mpr
      rw [← hf'] at hg
      exact hg
    have eg:(g.comp i.cold.hom).comp i.cold.symm.hom=g :=
      Obj.Hom.ext fun x=>congrArg g (i.cold.apply_symm_apply x)
    exact eg ▸ t.comp_integral e.inv
end OAI.NumberTheory.RFS.WC.Bundle
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
open OAI.NumberTheory.EllipticRank Wind Apex ACT
def mutableAxes (d:ℕ):Finset (Option (Axis d)) :=
  (Finset.univ:Finset (Option Tag)).image (Option.map Sum.inr)
def actSpec (e:Env):Spec (Axis e.d) where
  q:=e.s^2
  h:=e.eps*e.s^10
  δ:=e.delta
  P:=1/e.s^100
  axes:=mutableAxes e.d
@[simp] theorem none_mem (e:Env):none∈(actSpec e).axes:=by
  simp [actSpec,mutableAxes]
@[simp] theorem tag_mem (e:Env) (i:Tag):some (.inr i)∈(actSpec e).axes:=by
  simp [actSpec,mutableAxes]
@[simp] theorem ball_not_mem (e:Env) (i:Fin e.d):some (.inl i)∉(actSpec e).axes:=by
  simp [actSpec,mutableAxes]
@[simp] theorem axes_card (e:Env):(actSpec e).axes.card=7:=by
  unfold actSpec mutableAxes
  dsimp
  rw [Finset.card_image_of_injective]
  · simp [Tag]
  · exact Option.map_injective Sum.inr_injective
variable {e:Env} {S:Stock e.d}
namespace Env.Valid
variable (v:e.Valid)
include v
set_option maxRecDepth 12000 in
lemma half_h:e.eps*e.s^10/2≤e.eps*e.s^9 :=
 (half_le_self (mul_pos v.eps_pos (pow_pos v.s_pos 10)).le).trans
    (mul_le_mul_of_nonneg_left (v.pw (by decide)) v.eps_pos.le)
set_option maxRecDepth 12000 in
lemma zv {x:ℝ} (h : |x-(1+e.delta)| ≤ e.eps*e.s^10/2) :
    |x-1| ≤ e.eps*e.s^9:=by
  have z:2*e.delta≤e.eps*e.s^9:=by
    unfold Env.delta
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (v.coeff (by decide) (by norm_num)) v.eps_pos.le
  have w:=mul_le_mul_of_nonneg_left (v.pw (by decide:9≤10)) v.eps_pos.le
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h,w,z,v.delta_pos]
set_option maxRecDepth 12000 in
lemma vert_w {x:ℝ} (h : |x-1| ≤ e.eps*e.s^9) : |x| ≤ 1/e.s:=by
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h,v.eps_bnd,v.pow1 4,v.inv_half]
set_option maxRecDepth 12000 in
lemma vthin {t:ℝ} (h:t≤e.eps) :
    6*t/(1/e.s^100)/2≤e.eps*e.s^50:=by
  rw [one_div,div_inv_eq_mul]
  have q:3*e.s^100≤e.s^50:=v.coeff (by decide) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left q v.eps_pos.le,
    mul_le_mul_of_nonneg_right h (pow_pos v.s_pos 100).le]
set_option maxRecDepth 12000 in
lemma delta_s:e.delta≤1:=mul_le_one₀ v.eps1 (pow_pos v.s_pos _).le (v.pow1 20)
set_option maxRecDepth 12000 in
lemma thin_l:6*(e.eps*e.s^10)/(1/e.s^100)/2≤e.eps*e.s^50 :=
  v.vthin (mul_le_of_le_one_right v.eps_pos.le (v.pow1 10))
set_option maxRecDepth 12000 in
lemma vert_n {x:ℝ} (h : |x-e.delta| ≤ e.eps*e.s^50) : |x| ≤ 1/e.s:=by
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h,v.delta_s,v.delta_pos,v.inv_half,
    mul_le_one₀ v.eps1 (pow_pos v.s_pos 50).le (v.pow1 50)]
set_option maxRecDepth 12000 in
lemma s4:4*e.s^4≤1:=by
  simpa only [pow_zero] using v.coeff (by decide:0<4) (by norm_num:(4:ℝ)≤1000000)
set_option maxRecDepth 12000 in
lemma thin_tag:e.eps*e.s^50≤(1-e.s^4)*e.eps/2:=by
  have h:4*e.s^50≤1:=by
    simpa only [pow_zero] using v.coeff (by decide:0<50) (by norm_num:(4:ℝ)≤1000000)
  linarith only [mul_le_mul_of_nonneg_right h v.eps_pos.le,
    mul_le_mul_of_nonneg_right v.s4 v.eps_pos.le,v.eps_pos]
set_option maxRecDepth 12000 in
lemma q1:e.s^2≤1/10^6:=by
  have h:=v.pw (by decide:1≤2)
  rw [pow_one] at h
  linarith only [h,v.s6]
set_option maxRecDepth 12000 in
lemma d_small (n:ℕ) (hn:n≤20):e.delta≤e.eps*e.s^n :=
  mul_le_mul_of_nonneg_left (v.pw hn) v.eps_pos.le
set_option maxRecDepth 12000 in
lemma h_small:e.eps*e.s^10≤e.s^2 :=
  (mul_le_of_le_one_left (pow_pos v.s_pos _).le v.eps1).trans (v.pw (by decide))
set_option maxRecDepth 12000 in
lemma cap_le {i j a b:ℝ} (hi:0 ≤ i) (ha:0≤a) (hb:1≤b)
    {m n p:ℕ} (hm:100*n+p ≤ m) (hx:j≤e.s^m*i) (hy:a*b≤1/e.s^p) :
    (1/e.s^100)^n*(j*a)*b ≤ i:=by
  rw [mul_assoc,mul_assoc j,div_pow,one_pow, ←pow_mul,one_div,inv_mul_le_iff₀ (pow_pos v.s_pos _)]
  have pos:=mul_nonneg ha (le_trans (by norm_num:(0:ℝ)≤1) hb)
  calc
    _≤(e.s^m*i)*(1/e.s^p):=mul_le_mul hx hy pos (mul_nonneg (pow_pos v.s_pos _).le hi)
    _=e.s^m*i/e.s^p:=by rw [mul_one_div]
    _≤_:=by
      rw [div_le_iff₀ (pow_pos v.s_pos _),mul_right_comm (e.s^(100*n)),← pow_add]
      exact mul_le_mul_of_nonneg_right (v.pw hm) hi
end Env.Valid
set_option maxRecDepth 12000 in
lemma valid_spec (v:e.Valid):(actSpec e).Valid:=by
  constructor
  all_goals try first | exact none_mem _ | rw [axes_card];decide
  all_goals dsimp [actSpec]
  · exact pow_pos v.s_pos _
  · exact v.q1
  · exact mul_pos v.eps_pos (pow_pos v.s_pos _)
  · exact v.h_small
  · exact v.delta_pos
  · rw [mul_left_comm, ←pow_add]
    exact v.d_small _ (by decide)
  · exact one_div_le_one_div_of_le (pow_pos v.s_pos _) (v.pw (by decide))
namespace Panel
variable (A:Panel e S)
def C (j:A.J) (H:ℝ):Momentum e.d
  | none=>1
  | some (.inl i)=>A.c j i
  | some (.inr i)=>A.tagH H i
def D (u:A.T):Momentum e.d
  | none=>e.delta
  | some (.inl i)=>A.b u i
  | some (.inr i)=>A.shift i
def width:Momentum e.d
  | none=>(actSpec e).h
  | some (.inl i)=>(1 - e.s^4)*A.w i
  | some (.inr _)=>(1 - e.s^4)*e.eps
def chi:Face (Axis e.d) :=
  A.shift A.active•coord (some (.inr A.active))
lemma thin_chi (v:e.Valid) {p:Momentum e.d} {u:A.T}
    (hp:Frame.Thin e p (A.ry u) A.shift) (hs : |A.shift A.active| = 1) :
    |A.chi p - 1| ≤ (actSpec e).h/8:=by
  rw [show A.chi p=p (some (.inr A.active))*A.shift A.active by simp [chi,mul_comm]]
  apply (hp.pin _ hs).trans
  dsimp [actSpec];(rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left (by linarith only [v.coeff (by decide:10<50) (by norm_num:(8:ℝ)≤1000000)]) v.eps_pos.le)
end Panel
namespace Pack
variable (M:Pack e S) {U:Type} [Finite U] (h:U→ℝ)
abbrev prob:=activation e S M.out.table h
abbrev grp:=Canon.group (M.prob h)
def gx (k:M.K) (i:(M.A k).I) (j:(M.A k).J) (d:U):(M.grp h).X :=
  ⋃ x∈(M.A k).X i j,Canon.x (M.prob h) (x,d)
def gy (k:M.K) (r:(M.A k).R) (i:(M.A k).I) (u:(M.A k).T):(M.grp h).Y :=
  ⋃ y∈(M.A k).Y r i u,Canon.y (M.prob h) y
def gz (k:M.K) (r:(M.A k).R) (j:(M.A k).J) (d:U):(M.grp h).Z :=
  ⋃ z∈(M.A k).Z r j,Canon.z (M.prob h) (z,d)
def block (k:M.K) (u:(M.A k).T):Block (M.grp h) where
  I:=(M.A k).I
  R:=(M.A k).R
  J:=(M.A k).Pairs u×U
  x i j:=M.gx h k i j.1.val j.2
  y r i:=M.gy h k r i u
  z r j:=M.gz h k r j.1.val j.2
  t:=(M.A k).t
  C j:=(M.A k).C j.1.val (h j.2)
  D:=(M.A k).D u
  w:=(M.A k).width
  Rx:=Frame.radius e (M.A k).z
  Ry:=Frame.radius e ((M.A k).t*(M.A k).z)
  χ:=(M.A k).chi
  fx _ j p:=(M.A k).fx j.1.val (ballast p)
  fy _ _ q:=(M.A k).fy u (ballast q)
  fz _ j p:=(M.A k).fz j.1.val (ballast p)
def cert:Cert (M.prob h) where
  G:=M.grp h
  s:=actSpec e
  Key:=(k:M.K)×(M.A k).T
  B i:=M.block h i.1 i.2
end Pack
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
namespace Pack
open OAI.NumberTheory.EllipticRank Wind Apex ACT
variable {e:Env} {S:Stock e.d} (M:Pack e S) {U:Type} [Finite U] (h:U→ℝ)
set_option maxRecDepth 12000 in
lemma edge_iff (x y z d d') :
    (M.prob h).edge (x,d) y (z,d')↔d=d'∧M.out.edge x y z:=by
  exact and_congr Iff.rfl (Piece.table_ne (P:=M.out) (x:=x) (y:=y) (z:=z))
set_option maxRecDepth 12000 in
private lemma group_aux {α β:Type} (f:α→Set β) {X:Set α} {a:α}
    (ha:a∈X) (hf:∀ b∈X,f b ⊆ f a):f a = ⋃ b∈X,f b :=
  Set.Subset.antisymm (Set.subset_biUnion_of_mem ha) (Set.iUnion₂_subset hf)
variable {k:M.K} {u:(M.A k).T}
set_option maxRecDepth 12000 in
lemma gx_eq {i j x} (d:U) (ha:x∈(M.A k).X i j) :
    (M.grp h).gx (x,d)=M.gx h k i j d:=by
  refine group_aux (fun x=>Canon.x (M.prob h) (x,d)) ha ?_
  rintro b hb ⟨y,z,d'⟩ he
  obtain ⟨hd,he⟩:=(M.edge_iff h ..).mp he
  exact (M.edge_iff h ..).mpr ⟨hd,k,(M.valid k).interchange_x i j hb ha
    ((M.out_iff_x ((M.valid k).inside_x i j hb)).mp he)⟩
set_option maxRecDepth 12000 in
lemma gy_eq {r i y} (ha:y∈(M.A k).Y r i u) :
    (M.grp h).gy y=M.gy h k r i u:=by
  refine group_aux (fun y=>Canon.y (M.prob h) y) ha ?_
  rintro b hb ⟨⟨x,d⟩,z,d'⟩ he
  obtain ⟨hd,he⟩:=(M.edge_iff h ..).mp he
  exact (M.edge_iff h ..).mpr ⟨hd,k,(M.valid k).interchange_y r i u hb ha
    ((M.out_iff_y ((M.valid k).inside_y r i u hb)).mp he)⟩
set_option maxRecDepth 12000 in
lemma gz_eq {r j z} (d:U) (ha:z∈(M.A k).Z r j) :
    (M.grp h).gz (z,d)=M.gz h k r j d:=by
  refine group_aux (fun z=>Canon.z (M.prob h) (z,d)) ha ?_
  rintro b hb ⟨⟨x,d'⟩,y⟩ he
  obtain ⟨hd,he⟩:=(M.edge_iff h ..).mp he
  exact (M.edge_iff h ..).mpr ⟨hd,k,(M.valid k).interchange_z r j hb ha
    ((M.out_iff_z ((M.valid k).inside_z r j hb)).mp he)⟩
set_option maxRecDepth 12000 in
abbrev J (k:M.K) (u:(M.A k).T) (U:Type):=(M.A k).Pairs u×U
variable (v:e.Valid) {j:M.J k u U} {p:Momentum e.d}
include v
set_option maxRecDepth 12000 in
lemma wide_x (hp:p∈(M.block h k u).bx j) :
    Frame.Wide e p ((M.A k).rx j.1.val) ((M.A k).tagH (h j.2)):=by
  have hn:=hp none
  dsimp [block,Panel.C,Panel.width,actSpec] at hn
  exact {
    ball i:=hp (some (.inl i))
    tags i:=hp (some (.inr i))
    height:=by (exact hn.trans v.half_h)
    vert:=by (exact v.vert_w (hn.trans v.half_h))
  }
set_option maxRecDepth 12000 in
lemma wide_z (hp:p∈(M.block h k u).bz (actSpec e) j) :
    Frame.Wide e p ((M.A k).rz j.1.val) ((M.A k).tagH (h j.2)+(M.A k).shift):=by
  have hn:=hp none
  simp only [Block.wz,none_mem,↓reduceIte] at hn
  dsimp [block,Panel.C,Panel.D,Panel.width,actSpec] at hn
  refine {
    ball i := ?_
    tags i := ?_
    height := ?_
    vert:=by (exact v.vert_w (v.zv hn))
  }
  · simpa only [Block.wz,tag_mem,↓reduceIte] using! hp (some (.inr i))
  · simpa only [Block.wz,ball_not_mem,↓reduceIte,block,Pi.add_apply,Panel.C,Panel.D,Panel.width,
      Panel.rz,j.1.prop,mul_left_comm] using! hp (some (.inl i))
  · exact v.zv hn
set_option maxRecDepth 12000 in
lemma thin (hp:p∈(M.block h k u).by' (actSpec e)) :
    Frame.Thin e p ((M.A k).ry u) (M.A k).shift:=by
  have hn:=hp none
  simp only [Block.wy,none_mem,↓reduceIte] at hn
  dsimp [block,Panel.D,Panel.width,actSpec] at hn
  have ht (i) : |p (some (.inr i)) - (M.A k).shift i| ≤ e.eps*e.s^50:=by
    have hi:=hp (some (.inr i))
    simp only [Block.wy,tag_mem,↓reduceIte] at hi
    dsimp [block,Panel.D,Panel.width,actSpec] at hi
    (exact hi.trans (v.vthin (mul_le_of_le_one_left v.eps_pos.le (sub_le_self _ (pow_pos v.s_pos 4).le))))
  refine {
    ball i := ?_
    tags i:=(ht i).trans (by (exact v.thin_tag))
    height:=by (exact hn.trans v.thin_l)
    vert:=by (exact v.vert_n (hn.trans v.thin_l))
    strict:=ht
  }
  simpa only [Block.wy,ball_not_mem,↓reduceIte,block,Panel.D,Panel.width,
    Panel.ry,mul_left_comm] using! hp (some (.inl i))
set_option maxRecDepth 12000 in
lemma block_valid (hf:Fits e S) (hh:∀ d, |h d| ≤ 1)
    {N:ℝ} (hN:1≤N) (hcap:Nat.card U*N≤e.repeatCap)
    (k:M.K) (u:(M.A k).T) :
    (M.block h k u).Valid (actSpec e) N:=by
  have ha:=M.valid k
  refine {
    match_edge := ?_
    t_pos:=ha.t_pos v
    t_le:=ha.t_hi.trans (by dsimp [actSpec];(rw [le_div_iff₀ (pow_pos v.s_pos _)];simpa only [pow_zero] using v.coeff (by decide:0<100) (by norm_num:(10:ℝ)≤1000000)))
    w_pos := ?_
    C_none:=fun _=>rfl
    D_none:=rfl
    w_none:=rfl
    Rx_pos:=Frame.radius_pos v (ha.z_pos v)
    Ry_pos:=Frame.radius_pos v (mul_pos (ha.t_pos v) (ha.z_pos v))
    radius_x := ?_
    radius_y := ?_
    χ_y:=fun _ hp=>Panel.thin_chi _ v (M.thin h v hp) ha.shift_step
    vert_y:=fun _ hp=>(M.thin h v hp).height.trans (by dsimp [actSpec];(unfold Env.delta;rw [mul_left_comm, ←pow_add];exact mul_le_mul_of_nonneg_left (v.pw (by decide)) v.eps_pos.le))
    cover_x := ?_
    cover_y := ?_
    cover_z := ?_
    cols := ?_
    rows := ?_
    fx_cont:=fun _ j=>(ha.fx_cont j.1.val).comp continuous_ballast
    fy_cont:=fun _ _=>(ha.fy_cont u).comp continuous_ballast
    fz_cont:=fun _ j=>(ha.fz_cont j.1.val).comp continuous_ballast
    score_eq := ?_
  }
  · intro i r j
    obtain ⟨x,hx⟩:=ha.x_nonempty v i j.1.val
    obtain ⟨y,hy⟩:=ha.y_nonempty v r i u
    obtain ⟨z,hz⟩:=ha.z_nonempty v r j.1.val
    dsimp only [block]
    rw [← M.gx_eq h _ hx, ← M.gy_eq h hy, ← M.gz_eq h _ hz]
    exact (Canon.valid _ _ _ _).mp ((M.edge_iff h ..).mpr
      ⟨rfl,k,ha.match_edge i r _ hx (by rw [j.1.prop];exact hy) hz⟩)
  · rintro (_|i)
    · exact (valid_spec v).h_pos
    rcases i with i | i
    · exact mul_pos (by (linarith only [v.s4])) (ha.w_pos v i)
    · exact mul_pos (by (linarith only [v.s4])) v.eps_pos
  · intro j p hp
    exact (M.wide_x h v hp).radius_le v (ha.gx v _) (ha.tagH_bdd v (hh j.2))
  · intro p hp
    exact (M.thin h v hp).radius_le v (ha.gy v _) (ha.shift_coarse v)
  · intro i j p hp
    obtain ⟨x,hx,hp⟩:=ha.wide_x v hf (hh j.2) (M.wide_x h v hp) i
    exact ⟨(x,j.2),M.gx_eq h _ hx,hp⟩
  · intro r i p hp
    obtain ⟨y,hy,hp⟩:=ha.thin v hf (M.thin h v hp) r i
    exact ⟨y,M.gy_eq h hy,hp⟩
  · intro r j p hp
    obtain ⟨z,hz,hp⟩:=ha.wide_z v hf (hh j.2) (M.wide_z h v hp) r
    exact ⟨(z,j.2),M.gz_eq h _ hz,hp⟩
  · dsimp [actSpec,block]
    rw [Nat.card_prod,Nat.cast_mul]
    (exact v.cap_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) hN (m:=21000) (p:=10) (by decide) (ha.cols u) hcap)
  · intro _
    rw [axes_card]
    dsimp [actSpec,block]
    rw [show Frame.radius e ((M.A k).t*(M.A k).z)/Frame.radius e (M.A k).z=(M.A k).t by
      apply (div_eq_iff (Frame.radius_pos v (ha.z_pos v)).ne').mpr
      unfold Frame.radius
      ring]
    rw [pow_succ' (M.A k).t,mul_div_cancel_right₀ _ (pow_ne_zero _ (ha.t_pos v).ne'),
      mul_assoc (_*(_:ℝ)),←pow_succ]
    exact ha.rows
  · intro i r j p _ q _ _
    have he:=ha.score_eq j.1.val (ballast p) (ballast q)
    rw [j.1.prop] at he
    exact he
end Pack
end OAI.NumberTheory.EllipticRank.Housing
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
variable {p:Stage}
open scoped Fin.CommRing in
def spin (a:ℤ) (x:Phase p):Phase p:=(((x.val:ℤ)+a:ℤ):Fin p.half)
def carry (a:ℤ) (x:Phase p):=(x.val+a)/p.half
def twist (a:ℤ) (x:Phase p):ℤ:=(carry a x).negOnePow
variable (a b:ℤ) (x:Phase p)
@[simp] theorem twist_ne:twist a x≠0:=Units.ne_zero _
@[simp] theorem twist_abs : |twist a x| = 1:=by
  rw [← Int.natCast_natAbs,twist,Int.units_natAbs];rfl
open scoped Fin.CommRing in
set_option maxRecDepth 4096 in
lemma spin_val:((spin a x).val:ℤ)=(x.val+a) % p.half:=by
  rw [spin,Fin.val_intCast]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by have:=x.isLt;omega))
set_option maxRecDepth 4096 in
lemma spin_carry:(spin a x).val+(p.half:ℤ)*carry a x=x.val+a:=by
  rw [spin_val];exact Int.emod_add_mul_ediv ..
set_option maxRecDepth 4096 in
lemma spun (y:Phase p) (k:ℤ) (e:y.val+(p.half:ℤ)*k=x.val+a) :
    spin a x=y∧twist a x=(k.negOnePow:ℤ):=by
  constructor
  · apply Fin.ext;apply Int.ofNat_inj.mp
    rw [spin_val,←e,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [twist,carry,←e,Int.add_mul_ediv_left _ _ (by have:=x.isLt;omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]
@[simp] theorem spin_zero:spin 0 x=x:=(spun _ _ _ 0 (by simp)).1
@[simp] theorem twist_zero:twist 0 x=1:=by
  rw [(spun _ _ x 0 (by simp)).2]
  simp
set_option maxRecDepth 4096 in
lemma spin_half :
    spin p.half x=x∧twist p.half x = -1:=by simpa using spun p.half x x 1 (by simp)
set_option maxRecDepth 4096 in
lemma spin_period :
    spin (2*p.half*a) x=x∧twist (2*p.half*a) x=1:=by
  simpa [Int.negOnePow_two_mul] using spun (2*p.half*a) x x (2*a) (by ring)
set_option maxRecDepth 4096 in
private lemma spin_add_twist :
    spin (a+b) x=spin a (spin b x) ∧
    twist (a+b) x=twist a (spin b x)*twist b x:=by
  simpa only [twist,Int.negOnePow_add,Units.val_mul] using
    spun (a+b) x (spin a (spin b x)) (carry a (spin b x)+carry b x) (by
      linarith only [spin_carry a (spin b x),spin_carry b x])
set_option maxRecDepth 4096 in
lemma spin_add:spin (a+b) x=spin a (spin b x):=(spin_add_twist ..).1
set_option maxRecDepth 4096 in
lemma twist_add:twist (a+b) x=twist a (spin b x)*twist b x:=(spin_add_twist ..).2
@[simp] theorem spin_neg_spin:spin (-a) (spin a x)=x:=by rw [←spin_add];simp
@[simp] theorem spin_spin_neg:spin a (spin (-a) x)=x:=by rw [←spin_add];simp
@[simp] theorem spin_inj (y):spin a x=spin a y↔x=y :=
  (Function.LeftInverse.injective (spin_neg_spin a)).eq_iff
def turn (a:Option ℤ) (x y:Phase p):ℤ :=
  a.elim 0 fun t=>if y=spin t x then twist t x else 0
variable {x y z:Phase p} {w v:Option ℤ}
@[simp] theorem turn_none:turn none x y=0:=rfl
@[simp] theorem turn_some:turn (some a) x y=if y=spin a x then twist a x else 0:=rfl
set_option maxRecDepth 4096 in
lemma turn_ne:turn w x y≠0 ↔ ∃ a,w=some a∧y=spin a x:=by
  cases w <;> simp [twist_ne]
set_option maxRecDepth 4096 in
lemma turn_single (h:turn w x y≠0) (g:turn w x z≠0):y=z:=by
  obtain ⟨a,rfl,rfl⟩:=turn_ne.mp h
  simp [twist_ne] at g
  exact g.symm
set_option maxRecDepth 4096 in
lemma turn_trit : |turn w x y| ≤ 1:=by
  cases w <;> simp
  split <;> simp
set_option maxRecDepth 4096 in
lemma turn_spin :
    turn (w.map (a + ·)) x (spin a y)=twist a y*turn w x y:=by
  cases w with
  | none=>simp
  | some t =>
    simp only [Option.map_some,turn_some,spin_add,spin_inj]
    split
    · subst y;rw [twist_add]
    · simp
set_option maxRecDepth 4096 in
lemma spin_turn :
    turn (w.map (a + ·)) x y=turn w (spin a x) y*twist a x:=by
  cases w with
  | none=>simp
  | some t =>
    simp only [Option.map_some,turn_some,add_comm a t,spin_add]
    split
    · rw [twist_add]
    · simp
def glue (w v:Option ℤ):=w.bind fun a=>v.map (a + ·)
set_option maxRecDepth 4096 in
lemma glue_comm (w v):glue w v=glue v w:=by
  cases w <;> cases v <;> simp [glue,add_comm]
set_option maxRecDepth 4096 in
lemma turn_glue (h:turn w x y≠0) :
    turn v y z*turn w x y=turn (glue w v) x z:=by
  obtain ⟨c,rfl,rfl⟩:=turn_ne.mp h
  rw [turn_some,ite_eq_left rfl, ←spin_turn]
  rfl
set_option maxRecDepth 4096 in
lemma turn_both (h:turn (glue w v) x z≠0) :
    ∃ y,turn w x y≠0∧turn v y z≠0:=by
  cases w with
  | none=>simp [glue] at h
  | some a =>
    have hw:turn (some a) x (spin a x)≠0:=by simp [twist_ne]
    rw [←turn_glue hw] at h
    exact ⟨_,hw,left_ne_zero_of_mul h⟩
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
variable {p:Stage}
open Apex
namespace Stage
variable (p:Stage)
set_option maxRecDepth 4096 in
lemma zM {n:ℕ} (h:n≤100000):p.e.zmin^n≤p.e.M :=
  (pow_le_pow_right₀ p.z1 h).trans p.M_rule
set_option maxRecDepth 4096 in
lemma invM {n:ℕ} (h:n≤100000):1/p.e.M≤1/p.e.zmin^n :=
  one_div_le_one_div_of_le (pow_pos p.zPos _) (p.zM h)
set_option maxRecDepth 4096 in
lemma sz {n:ℕ} (h:n≤100000):1/p.e.s^n≤p.e.zmin :=
  (one_div_le_one_div_of_le (pow_pos p.s_rule.1 _) (pow_le_pow_of_le_one p.s_rule.1.le p.s1 h)).trans p.zmin_rule
set_option maxRecDepth 4096 in
lemma zs {n:ℕ} (h:n≤100000):1/p.e.zmin≤p.e.s^n :=
  (one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos p.s_rule.1 _)) (p.sz h)).trans_eq (by rw [one_div_one_div])
set_option maxRecDepth 4096 in
lemma zDust {n:ℕ} (h:0<n):1/p.e.zmin^n≤p.e.dust:=by
  rw [p.dust_rule]
  exact (one_div_le_one_div_of_le p.zPos (le_self_pow₀ p.z1 h.ne')).trans (p.zs (by decide))
set_option maxRecDepth 4096 in
lemma invMul {x y:ℝ} {a b:ℕ}
    (hx:1/p.e.zmin^a≤x) (hy:1/p.e.zmin^b≤y) :
    1/p.e.zmin^(a+b)≤x*y:=by
  have u:=one_div_pos.mpr (pow_pos p.zPos a)
  have w:=one_div_pos.mpr (pow_pos p.zPos b)
  have v:=mul_le_mul hx hy w.le (u.le.trans hx)
  rw [div_mul_div_comm,one_mul,←pow_add] at v
  exact v
set_option maxRecDepth 4096 in
lemma invDiv {x y:ℝ} {a b:ℕ}
    (hx:1/p.e.zmin^a≤x) (hy:y≤p.e.zmin^b) (hy0:0<y) :
    1/p.e.zmin^(a+b)≤x/y:=by
  rw [pow_add,←div_div]
  exact div_le_div₀ ((one_div_pos.mpr (pow_pos p.zPos a)).le.trans hx) hx hy0 hy
end Stage
namespace Layer
variable (j:Layer p)
def width:=j.W*p.mesh
def booth:Cell p.e.d :=
  ⟨j.Q,j.paint,⟨fun _=>j.Q,fun _=>j.width⟩⟩
set_option maxRecDepth 4096 in
lemma width_eq:j.width=j.W*p.mesh:=rfl
set_option maxRecDepth 4096 in
lemma Qhi:j.Q≤p.e.zmin^41:=by
  rw [Q,show (41:ℕ)=40+1 from rfl,pow_succ]
  exact mul_le_mul_of_nonneg_right j.lift_rule.2 p.zPos.le
set_option maxRecDepth 4096 in
lemma Wlo:1/p.e.zmin^100≤j.W :=
  le_mul_of_one_le_left p.dustPos.le j.lift_rule.1
set_option maxRecDepth 4096 in
lemma Whi:j.W≤1/p.e.zmin^60:=by
  rw [W,p.dust_eq,←mul_div_assoc,mul_one,div_le_div_iff₀ (pow_pos p.zPos _) (pow_pos p.zPos _),one_mul]
  exact (mul_le_mul_of_nonneg_right j.lift_rule.2 (pow_pos p.zPos _).le).trans_eq (by rw [←pow_add])
set_option maxRecDepth 4096 in
lemma widthPos:0<j.width:=mul_pos j.Wpos p.meshPos
set_option maxRecDepth 4096 in
lemma widthLo:1/p.e.zmin^(100+1:ℕ)≤j.width:=by
  have a:1/p.e.zmin^1≤p.mesh:=by rw [pow_one,p.mesh_eq];exact p.zs (by decide)
  exact p.invMul j.Wlo a
set_option maxRecDepth 4096 in
lemma widthHi:j.width≤p.e.dust :=
  (mul_le_of_le_one_right j.Wpos.le (p.sPow 500)).trans (j.Whi.trans (p.zDust (by decide)))
set_option maxRecDepth 4096 in
lemma booth_good:GoodCell p.e j.booth where
  z_lo:=j.Q_ge
  z_hi:=by change j.Q≤_;exact j.Qhi.trans (p.zM (by decide))
  tag_bdd:=j.paint_bound
  near i:=by change |j.Q - j.Q| ≤ _;rw [sub_self,abs_zero,p.dust_rule];exact (pow_pos p.s_rule.1 _).le
  lo i:=by change _≤j.width;exact (p.invM (by decide:100+1≤100000)).trans j.widthLo
  hi i:=by change j.width≤_;exact j.widthHi
end Layer
namespace Shape
variable (s:Shape p) (j:Layer p)
def center (g:Pad p.e.d s.gridN) (i):=s.level j+knot (s.total j) (g i)
def booth (g:Pad p.e.d s.gridN):Cell p.e.d :=
  ⟨s.level j,s.paint,⟨s.center j g,fun _=>s.width j⟩⟩
set_option maxRecDepth 4096 in
lemma levelPos:0<s.level j:=p.zPos.trans_le (s.level_ge j)
set_option maxRecDepth 4096 in
lemma levelHi:s.level j≤p.e.zmin^42 :=
  p.zMul j.Qhi (p.zPow1 (by linarith only [s.P_rule.2,p.zBig]:s.P≤p.e.zmin)) s.P_pos.le (by decide)
set_option maxRecDepth 4096 in
lemma totalPos:0<s.total j:=mul_pos j.Wpos s.B_pos
set_option maxRecDepth 4096 in
lemma totalLo:1/p.e.zmin^100 ≤ s.total j :=
  j.Wlo.trans (le_mul_of_one_le_right j.Wpos.le (by linarith only [s.B_rule.1]))
set_option maxRecDepth 4096 in
lemma totalHi:s.total j≤1/p.e.zmin^59:=by
  apply (mul_le_mul j.Whi (by linarith only [s.B_rule.2,p.zBig]:s.B≤p.e.zmin) s.B_pos.le
    (one_div_pos.mpr (pow_pos p.zPos _)).le).trans
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (pow_pos p.zPos _) (pow_pos p.zPos _),one_mul,←pow_succ']
set_option maxRecDepth 4096 in
lemma widthPos:0<s.width j:=div_pos (s.totalPos j) (Nat.cast_pos.mpr (NeZero.pos _))
set_option maxRecDepth 4096 in
lemma widthLo:1/p.e.zmin^(100+1:ℕ) ≤ s.width j :=
  p.invDiv (s.totalLo j) (p.zPow1 ((Stage.gridScale s).trans (p.sz (by decide)))) (Nat.cast_pos.mpr (NeZero.pos _))
set_option maxRecDepth 4096 in
lemma widthHi:s.width j≤p.e.dust:=by
  have h:(1:ℝ) ≤ s.gridN:=by exact_mod_cast (NeZero.pos s.gridN)
  exact (div_le_self (s.totalPos j).le h).trans ((s.totalHi j).trans (p.zDust (by decide)))
set_option maxRecDepth 4096 in
lemma center_one (g i):s.center j g i=s.level j+s.total j*knot 1 (g i):=by
  rw [center, ←knot_mul,mul_one]
set_option maxRecDepth 4096 in
lemma center_bound (g i) :
    |s.center j g i - s.level j| + s.width j/2 ≤ s.total j/2:=by
  rw [center,add_sub_cancel_left]
  exact abs_knot_add (s.totalPos j) _
set_option maxRecDepth 4096 in
lemma booth_good (g):GoodCell p.e (s.booth j g) where
  z_lo:=s.level_ge j
  z_hi:=by change s.level j≤_;exact (s.levelHi j).trans (p.zM (by decide))
  tag_bdd:=s.paint_bound
  near i:=by
    exact (le_trans (le_add_of_nonneg_right (half_pos (s.widthPos j)).le) (s.center_bound j g i)).trans ((half_le_self (s.totalPos j).le).trans ((s.totalHi j).trans (p.zDust (by decide))))
  lo i:=by change _ ≤ s.width j;exact (p.invM (by decide:100+1≤100000)).trans (s.widthLo j)
  hi i:=by change s.width j≤_;exact s.widthHi j
set_option maxRecDepth 4096 in
lemma booth_apart {g h} (ne:g≠h):(s.booth j g).box.Apart (s.booth j h).box:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp ne
  refine ⟨i,?_⟩
  change (s.width j+s.width j)/2 ≤ |s.center j g i - s.center j h i|
  rw [center,center,add_sub_add_left_eq_sub,add_self_div_two]
  exact knot_separate hi
set_option maxRecDepth 4096 in
lemma booth_cover {q} (h:∀ i, |q i - s.level j| ≤ s.total j/2) :
    ∃ g,(s.booth j g).box.Mem q:=by
  choose g hg using fun i=>knot_cover (s.totalPos j) (NeZero.pos s.gridN) (h i)
  refine ⟨g,fun i => ?_⟩
  change |q i - s.center j g i| ≤ _
  rw [center, ←sub_sub]
  exact hg i
end Shape
namespace Slot
def booth:Slot p→Cell p.e.d
  | .inl (f,_)=>f.1.booth
  | .inr (b,x)=>x.s.booth b.1.1 x.grid
set_option maxRecDepth 4096 in
lemma booth_good:∀ x:Slot p,GoodCell p.e x.booth
  | .inl _=>Layer.booth_good _
  | .inr _=>Shape.booth_good ..
set_option maxRecDepth 4096 in
lemma booth_zero:∀ x:Slot p,x.booth.tag 0=0
  | .inl u=>u.1.1.paint_zero
  | .inr u=>u.2.s.paint_zero
end Slot
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing
namespace Pack
open OAI.NumberTheory.EllipticRank Wind Apex ACT
variable {e:Env} {S:Stock e.d} (M:Pack e S) {U:Type} [Finite U] (h:U→ℝ)
variable (v:e.Valid)
include v
lemma range (hf:Fits e S) (hh:∀ d, |h d| ≤ 1) :
    (M.prob h).Range ((1 - e.s^2)*e.delta) ((1+e.s^2)*e.delta):=by
  rintro ⟨x,d⟩ y ⟨z,d'⟩ ⟨hd,he⟩ p hp q hq hz hu
  change d=d' at hd
  subst d'
  obtain ⟨hl,hr⟩:=M.out_good.gate.range v hf (hh d) he hp hq hz hu
  have hs:e.s^8≤e.s^2:=by (exact v.pw (by decide))
  exact ⟨by nlinarith [v.delta_pos,hl,hs],by nlinarith [v.delta_pos,hr,hs]⟩
private lemma cross {a b c:M.K} {i j d r i' u r' j' d'}
    (he:(M.grp h).E (M.gx h a i j d) (M.gy h b r i' u) (M.gz h c r' j' d')) :
    a=c∧b=c∧d=d' ∧
    ∃ x∈(M.A a).X i j, ∃ y∈(M.A b).Y r i' u, ∃ z∈(M.A c).Z r' j',(M.P c).edge x y z:=by
  obtain ⟨x,hx⟩:=(M.valid a).x_nonempty v i j
  obtain ⟨y,hy⟩:=(M.valid b).y_nonempty v r i' u
  obtain ⟨z,hz⟩:=(M.valid c).z_nonempty v r' j'
  rw [← M.gx_eq h _ hx, ← M.gy_eq h hy, ← M.gz_eq h _ hz] at he
  obtain ⟨hd,he⟩:=(M.edge_iff h ..).mp ((Canon.valid _ _ _ _).mpr he)
  rw [M.out_iff_z ((M.valid c).inside_z _ _ hz)] at he
  exact ⟨M.split.x ((M.valid a).inside_x _ _ hx) ((M.good c).x he),
    M.split.y ((M.valid b).inside_y _ _ _ hy) ((M.good c).y he),hd,x,hx,y,hy,z,hz,he⟩
lemma cert_valid (hf:Fits e S) (hh:∀ d, |h d| ≤ 1)
    {N:ℝ} (hN:1≤N) (hcap:Nat.card U*N≤e.repeatCap) :
    (M.cert h).Valid N where
  range:=M.range h v hf hh
  spec:=valid_spec v
  grouping:=Canon.valid _
  block k:=M.block_valid h v hf hh hN hcap k.1 k.2
  chi:=by
    rintro ⟨a,u⟩ ⟨b,u'⟩ ⟨c,t⟩ i j r i' r' j' he
    obtain ⟨rfl,rfl,_⟩:=M.cross h v he
    exact ⟨rfl,rfl⟩
  select:=by
    rintro ⟨a,u⟩ ⟨b,u'⟩ ⟨c,t⟩ i j r i' r' j' he p hp q hq hz hs
    obtain ⟨ha,hb,hd,ht⟩:=M.cross h v he
    change a=c at ha
    change b=c at hb
    subst a b
    have hc:=M.valid c
    have hx:=(M.wide_x h v hp).core v (hc.gx v _)
    have hy:=(M.thin h v hq).core v (hc.gy v _)
    have hz':=(M.wide_z h v hz).core v (hc.gz v _)
    obtain ⟨hi,hr,hj,hu'⟩:=hc.select ht _ _ hx hy hz' hs
    have hu:u=t:=j.1.prop.symm.trans ((congrArg _ hj).trans j'.1.prop)
    have hu':u=u':=j.1.prop.symm.trans hu'
    subst t u'
    exact ⟨rfl,rfl,heq_of_eq hi,heq_of_eq hr,heq_of_eq (Prod.ext (Subtype.ext hj) hd)⟩
end Pack
end OAI.NumberTheory.EllipticRank.Housing
end
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
open ShelfModel Transfer Transfer.Prog
universe u v
variable {Γ:Type u}
lemma selfModelSelDi {C:Context Γ}:Model C C.e (fun z=>z):=⟨fun g=>C.sound g⟩
abbrev imSelDi (C:Context Γ) (I:Obj.{v})
   (d:Image C I:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelSelDi)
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
abbrev askSelDi (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | (with_reducible apply here1) | (with_reducible apply here2)
       | (with_reducible apply selfModelSelDi)
       | (solve | repeat' first | rfl | apply here | apply hereD | apply prev | apply backV)
       | apply emptyV | apply constV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [imSelDi,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try rfl):=d
noncomputable abbrev adSelDi (C:Context Γ) {I:Obj.{v}} (x:I)
   (d:Image C I:=by exact imSelDi _ _):=extend C x d.val
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
