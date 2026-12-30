import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Glaze_Column
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P003
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P043
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P062
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P067
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P068
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
/- SPDX-License-Identifier: Apache-2.0
Modified for this proof from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
CGandGameEngineLearner/goldbach-proofs@e1d01966a06688ad52742408695dc1c57c922722
and cadamcat/tate-shafarevich-finiteness-lean4@7f684fc5d47bc2c0db67b59a84d9485c237994bf.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
namespace OAI.NumberTheory.RFS.SpecAction
open OAI.NumberTheory.RankCircuits NSA Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S:NSA.Obj.{0}} [HIdx S] {K G:Type} [Field K] [Group G]
  [NumberField K] {C:Stage} {V:C.Obj}
  {n:(fixed ℕ)} {act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))} (h:SpecAction n act)
  {ι:Type} (b:(Arr S (fixed ι)))
include h
lemma ortho:Ortho (fun i=>act (block b i)) where
  sq i:=by rw [← h.mul (rat_block ..) (rat_block ..),block_idem]
  mul hij:=by
    classical
    rw [← h.mul (rat_block ..) (rat_block ..),block_mul,ite_eq_right hij,h.zero]
variable [Fits S n] [Fintype ι]
lemma sum_block : ∑ i,act (block b i)=1:=by
  rw [← h.sum (fun _ _=>rat_block ..),Op.sum_block,h.one]
variable [C.Full]
def blocks:Blocks V.Cut ι :=
  (h.ortho b).blocks (h.sum_block b)
lemma blocks_split (U) :
    (h.blocks b).Split U ↔ ∀ i,(act (block b i)).Stable U :=
  (h.ortho b).blocks_split _ U
lemma blocks_mask (s:Set ι) :
    (h.blocks b).mask s=(act (Op.blocks b s)).range:=by
  classical
  rw [← s.coe_toFinset,blocks,Ortho.blocks_mask,
    ← h.sum (fun _ _=>rat_block ..),finset_sum_block]
variable {ι':Type} [Fintype ι']
variable [FlagTheory.{1}]
lemma cut_blocks_flag (s:ι→ℝ) (t:ℝ) :
    cut ((h.blocks b).flag s) t=(act (Op.blocks b {i | t ≤ s i})).range:=by
  rw [Blocks.cut_flag,blocks_mask]
end OAI.NumberTheory.RFS.SpecAction
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits NSA Growth NumberField MW.StdFinite
namespace OAI.NumberTheory.RFS.Arch
private lemma round_exists (K:Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ b, ∀ z:InfinitePlace K→ℂ,
      ∃ a:K,IsIntegral ℤ a ∧ ∀ v, ‖z v - v.embedding a‖ ≤ Real.exp b:=by
  classical
  let B:=mixedEmbedding.latticeBasis K
  refine ⟨∑ i, ‖B i‖, fun z => ?_⟩
  let x:mixedEmbedding.mixedSpace K:=(0,fun v=>z v.val)
  obtain ⟨a,ha⟩:=(mixedEmbedding.mem_span_latticeBasis K).mp (ZSpan.floor B x).property
  refine ⟨a,a.property,fun v => ?_⟩
  change mixedEmbedding K a=(ZSpan.floor B x).val at ha
  have h:=ZSpan.norm_fract_le B x
  rw [ZSpan.fract_apply, ← ha] at h
  refine LE.le.trans ?_ (h.trans (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one)))
  refine le_trans ?_ (norm_snd_le _)
  exact norm_le_pi_norm (x - mixedEmbedding K a).2 ⟨v,IsTotallyComplex.isComplex v⟩
lemma pack {ι:Type*} [Finite ι] [Nonempty ι] {S:Obj} (f:ι→S) :
    ∃ g:(Arr (fixed ι) S), ∀ i,g (std i)=f i:=by
  cases nonempty_fintype ι
  obtain ⟨g,hg⟩:=(legal_fin (f ∘ back)).internal
  refine ⟨g,fun i => ?_⟩
  simpa using congrFun hg.symm (std i)
open Paint
variable {D:Script}
private def vb (v:Hy (InfinitePlace D.K)) (f:D.R):HMatrix D.S D.S ℂ :=
  (by refine (im (ad (ad (ad start D.5) f) v) _).pick ?_;exact (fun ρ => @Matrix.map ρ.1.1.2 ρ.1.1.2 D.K ℂ (@Matrix.map ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra D.K Gate) D.K ρ.1.2 (fun (a:MonoidAlgebra D.K Gate) => @DFunLike.coe (Gate →₀ D.K) Gate (fun x=>D.K) _ a.coeff (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne)))) (DFunLike.coe (InfinitePlace.embedding ρ.2))))
lemma Paint.Rate.good {f:D.R} (hp:f.Pure) (hi:f.Integral) {c:ℝ} (hc:0≤c)
    (h:Rate (wet D f) c):f.Good D.n∧f.cost D.n≤c:=by
  obtain ⟨x,hb,e⟩:=h.uniform
  refine Op.Bdd.good ?_ hp.supp hi e hc
  have hb':∀ v,Lip (vb v f) x:=by
    intro v;obtain ⟨v,rfl⟩:=surj v
    convert hb v using 2
    unfold wet;(refine (askSt (adB1 (adB1 start D.S) f) _).use ?_;rintro ⟨⟨_,cap0⟩,f⟩);rfl
  (revert hp hb';refine (askSt (adB1 (adB1 (adB1 start D.S) f) x) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,f⟩,x⟩ hp' hb')
  intro i j g v
  by_cases hg:g=1
  · subst g
    simpa [InfinitePlace.norm_embedding_eq] using hb' (InfinitePlace.mk v) i j
  · have hz:(f i j).coeff g=0:=by by_contra hne;exact hg (hp' i j g hne)
    simp [hz,Real.exp_nonneg]
lemma fill [IsTotallyComplex D.K] (M:Paint D) :
    ∃ f:D.R,f.Pure∧f.Integral∧Rate (M - wet D f) 0:=by
  obtain ⟨b,hb⟩:=round_exists D.K
  obtain ⟨P,hP⟩:=pack M
  obtain ⟨m,hi,h⟩:∃ m:HMatrix D.S D.S D.K,
      (Op.ofMatrix m:D.R).Integral ∧ ∀ v,Lip (P v - vb v (Op.ofMatrix m)) (std b):=by
    choose rnd mi me using hb
    let W:HMatrix D.S D.S D.K:=(imB1 (adB1 (adB1 start D.S) P) (HMatrix D.S D.S D.K)).pick
      (fun (ρ:(z:(_:Unit)×Type)×(InfinitePlace D.K→Matrix z.2 z.2 ℂ))=>Matrix.of fun i j=>rnd (fun v=>ρ.2 v i j))
    refine ⟨W,?_,fun v => ?_⟩
    · unfold W
      refine (askSt (adB1 (adB1 start D.S) P) _).use ?_
      rintro ⟨⟨_,T⟩,P⟩
      classical
      intro i j g
      simp only [Matrix.map_apply,Matrix.of_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
      split
      · exact mi ..
      · exact isIntegral_zero
    · unfold W
      refine (askSt (adB1 (adB1 (adB1 start D.S) P) v) _).use ?_
      rintro ⟨⟨⟨_,T⟩,P⟩,v⟩
      intro i j
      simpa using me (fun w=>P w i j) v
  refine ⟨_,Op.pure_ofMatrix m,hi,fun v=>⟨_, ?_,Op.st_std_div (Fits.large D.S) b⟩⟩
  rw [Pi.sub_apply, ← hP]
  convert h (std v) using 3
  unfold wet;(refine (askSt (adB1 (adB1 start D.S) m) _).use ?_;rintro ⟨⟨_,cap0⟩,m⟩);rfl
end OAI.NumberTheory.RFS.Arch
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits NSA Growth NumberField
namespace OAI.NumberTheory.RFS.Arch.Paint
variable {S:Obj.{0}} [HIdx S]
open Classical in
def veil (p:IPred S):HMatrix S S ℂ :=
  (by refine (im (ad (ad (ad start S) (idxDec (I:=S))) p) _).pick ?_;exact (fun ρ => @Matrix.diagonal ρ.1.1.2 ℂ ρ.1.2 _ (fun i=>if ρ.2 i then 1 else 0)))
def rk (m:HMatrix S S ℂ):(fixed ℕ):=(by refine (im (ad (ad (ad start S) (idxFin (I:=S))) m) _).pick ?_;exact (fun ρ => @Matrix.rank ρ.1.1.2 ρ.1.1.2 ℂ ρ.1.2 _ ρ.2))
open Classical in
private lemma singleAuxR {S:Type} [Fintype S] [DecidableEq S]
    {m:Matrix S S ℂ} (p:S→Prop)
    (hr:Matrix.rank m≤Nat.card { i // p i })
    {x:ℝ} (hp:0≤x) (hd:(Nat.card S:ℝ)≤Real.exp x)
    (h:∀ i j, ‖m i j‖ ≤ Real.exp x) :
    ∃ a b:Matrix S S ℂ,(∀ i j, ‖a i j‖ ≤ Real.exp (x+x+x)) ∧
      (∀ i j, ‖b i j‖ ≤ Real.exp (x+x+x)) ∧
      m=a*Matrix.diagonal (fun i=>if p i then 1 else 0)*b:=by
  classical
  obtain ⟨a,b,t,ha,hb,hz,ht,rfl⟩:=Glaze.compress hp hd m h
  obtain ⟨s,hs,he⟩:=Finset.le_card_iff_exists_subset_card.mp
    (show t.card≤(Finset.univ.filter p).card from by
      simpa [ht,Nat.card_eq_fintype_card,Fintype.card_subtype] using hr)
  obtain ⟨e,he⟩:=Equiv.Perm.exists_map_finset_eq t s he.symm
  refine ⟨a.submatrix id e.symm,b.submatrix e.symm id,fun i j=>ha.entry ..,
    fun i j=>hb.entry .., ?_⟩
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Fintype.sum_equiv e
  intro k
  simp only [Matrix.mul_diagonal,Matrix.submatrix_apply,id_eq,Equiv.symm_apply_apply]
  by_cases hk:k∈t
  · have:p (e k):=(Finset.mem_filter.mp
      (hs (by rw [← he];exact Finset.mem_map.mpr ⟨k,hk,rfl⟩))).2
    simp [this]
  · simp [hz k j hk]
open NSA.Tiny NSA.ShelfModel NSA.Transfer in
private lemma repMulR {j:NSA.ShelfModel.Stage} {T:Sample→Type}
    {F:∀ i,Fintype (T i)} {a b:HMatrix S S ℂ} {A B:∀ i,Matrix (T i) (T i) ℂ}
    (hs:NSA.Rep j S T) (hf:NSA.Rep j (idxFin (I:=S)) F)
    (ha:NSA.Rep j a A) (hb:NSA.Rep j b B) :
    NSA.Rep j (a*b) (fun i=>letI:=F i;A i*B i):=by
  exact zr (zm (zm (zm (zm (zm (zm zk hs) hs) hs) hf) ha) hb)
open NSA.Tiny NSA.ShelfModel NSA.Transfer in
private lemma repLipR {j:NSA.ShelfModel.Stage} {T:Sample→Type}
    {m:HMatrix S S ℂ} {M:∀ i,Matrix (T i) (T i) ℂ}
    {x:fixed ℝ} {X:Sample→ℝ}
    (hs:NSA.Rep j S T) (hm:NSA.Rep j m M) (hx:NSA.Rep j x X) :
    Tr j (Lip m x) (fun i=>∀ u v, ‖M i u v‖ ≤ Real.exp (X i)):=by
  exact zq (zm (zm (zm zk hs) hm) hx)
open NSA.Tiny NSA.ShelfModel NSA.Transfer Classical in
private lemma factor_single {m:HMatrix S S ℂ} (p:IPred S)
    (hr:rk m≤(by refine (im (ad (ad start S) p) _).pick ?_;exact (fun ρ=>Nat.card { i // ρ.2 i })))
    {x:(fixed ℝ)} (hp:0≤x) (hd:(hcard S:(fixed ℝ))≤hexp x) (h:Lip m x) :
    ∃ a b,Lip a (x+x+x)∧Lip b (x+x+x)∧m=a*veil p*b:=by
  suffices H:∀ {j:NSA.ShelfModel.Stage} {T:Sample→Type} {F:∀ i,Fintype (T i)}
      {M:∀ i,Matrix (T i) (T i) ℂ} {P:∀ i,T i→Prop} {X:Sample→ℝ}
      {D:∀ i,DecidableEq (T i)},NSA.Rep j S T→NSA.Rep j (idxFin (I:=S)) F →
      NSA.Rep j m M→NSA.Rep j p P→NSA.Rep j x X→NSA.Rep j (idxDec (I:=S)) D →
      ∃ a b,Lip a (x+x+x)∧Lip b (x+x+x)∧m=a*veil p*b by
    let C:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start S) (idxFin (I:=S))) m) p) x) (idxDec (I:=S))
    obtain ⟨j,u,w⟩:=C.ok
    exact H w.1.1.1.1.1.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
  intro j T F M P X D hs hf hm hP hx hD
  letI fi (i):Fintype (T i):=F i
  letI de (i):DecidableEq (T i):=D i
  have hrm:NSA.Rep j (rk m) (fun i=>Matrix.rank (M i)):=by
    exact zr (zm (zm (zm zk hs) hf) hm)
  have hrp:NSA.Rep j (by refine (im (ad (ad start S) p) (fixed ℕ)).pick ?_;exact (fun ρ=>Nat.card { i // ρ.2 i })) (fun i=>Nat.card { t // P i t }):=by
    exact zr (zm (zm zk hs) hP)
  have hV:NSA.Rep j (veil p) (fun i=>Matrix.diagonal (fun k=>if P i k then (1:ℂ) else 0)):=by
    exact zr (zm (zm (zm zk hs) hD) hP)
  have h₁:=(ple hrm hrp).mp hr
  have h₂:=(ple (rep_std _ (0:ℝ)) hx).mp hp
  have h₃:=(ple (phnat (α:=ℝ) (rep_hcard hs)) (Lift.rep_map Real.exp hx)).mp hd
  have h₄:=(repLipR hs hm hx).mp h
  have pick (i:Sample) :
      ∃ a b:Matrix (T i) (T i) ℂ,Matrix.rank (M i)≤Nat.card { t // P i t } →
        0≤X i→(Nat.card (T i):ℝ)≤Real.exp (X i) →
        (∀ u v, ‖M i u v‖ ≤ Real.exp (X i)) →
        (∀ u v, ‖a u v‖ ≤ Real.exp (X i+X i+X i)) ∧
        (∀ u v, ‖b u v‖ ≤ Real.exp (X i+X i+X i)) ∧
        M i=a*Matrix.diagonal (fun k=>if P i k then 1 else 0)*b:=by
    by_cases h0:Matrix.rank (M i)≤Nat.card { t // P i t } ∧
        0≤X i∧(Nat.card (T i):ℝ)≤Real.exp (X i)∧(∀ u v, ‖M i u v‖ ≤ Real.exp (X i))
    · obtain ⟨a,b,e⟩:=singleAuxR (P i) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2
      exact ⟨a,b,fun _ _ _ _=>e⟩
    · exact ⟨0,0,fun a b c d=>False.elim (h0 ⟨a,b,c,d⟩)⟩
  choose A B H using pick
  obtain ⟨a,ha⟩:=(repMatrix ℂ hs hs).exists_represented A
  obtain ⟨b,hb⟩:=(repMatrix ℂ hs hs).exists_represented B
  have hxxx:=pa (pa hx hx) hx
  refine ⟨a,b,(repLipR hs ha hxxx).mpr ?_,(repLipR hs hb hxxx).mpr ?_,
    (hm.eq_iff (repMulR hs hf (repMulR hs hf ha hV) hb)).mpr ?_⟩
  all_goals filter_upwards [h₁,h₂,h₃,h₄] with i u v w z
  · exact (H i u v w z).1
  · exact (H i u v w z).2.1
  · exact (H i u v w z).2.2
variable {D:Script}
lemma veil_eq (p:IPred D.S) (v:InfinitePlace D.K) :
    veil p=wet D (Op.mask p) v:=by
  unfold wet
  (refine (askSt (adB1 (adB1 (adB1 start D.S) (idxDec (I:=D.S))) p) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,cap1⟩,p⟩;letI:=cap1)
  ext i j
  simp [Matrix.diagonal_apply]
  split_ifs <;> simp [MonoidAlgebra.one_def]
def Thin (M:Paint D) (ε:ℝ):Prop :=
  ∀ v,(rk (M v):(fixed ℝ)) ≤ std ε*hcard D.S
open NSA.Tiny in
private lemma mask_of (m:HMatrix S S ℂ):∃ p:IPred S,(by refine (im (ad (ad start S) p) _).pick ?_;exact (fun ρ=>Nat.card { i // ρ.2 i }))=rk m:=by
  have chooseP {T:Type} [Fintype T] (M:Matrix T T ℂ) :
      ∃ p:T→Prop,Nat.card { i // p i }=M.rank:=by
    obtain ⟨s,-,h⟩:=Finset.le_card_iff_exists_subset_card.mp
      (M.rank_le_card_width.trans_eq Finset.card_univ.symm)
    exact ⟨(· ∈ s),by simpa using h⟩
  let C:=adB1 (adB1 (adB1 start S) (idxFin (I:=S))) m
  obtain ⟨j,u,w⟩:=C.ok
  have hs:=w.1.1.2
  have hf:=w.1.2
  have hm:=w.2
  choose P hP using fun i => @chooseP (u i).1.1.2 (u i).1.2 (u i).2
  obtain ⟨p,hp⟩:=(rep_arr hs (rep_std j Prop)).exists_represented P
  have hpm:NSA.Rep j (by refine (im (ad (ad start S) p) (fixed ℕ)).pick ?_;exact (fun ρ=>Nat.card { i // ρ.2 i }))
       (fun i=>Nat.card { t // P i t }):=by exact zr (zm (zm zk hs) hp)
  have hrm:NSA.Rep j (rk m) (fun i=>letI:Fintype (u i).1.1.2:=(u i).1.2;Matrix.rank (u i).2):=by
    exact zr (zm (zm (zm zk hs) hf) hm)
  exact ⟨p,(hpm.eq_iff hrm).mpr (Filter.Eventually.of_forall hP)⟩
lemma factor {M:Paint D} {ε:ℝ} (h:Rate M 0) (t:Thin M ε) :
    ∃ (p:IPred D.S) (A B:Paint D),(Op.mask p:D.R).rank≤ε ∧
      Rate A 0∧Rate B 0∧M=A*wet D (Op.mask p)*B:=by
  obtain ⟨v,hv⟩:=Finite.exists_max fun v=>rk (M v)
  obtain ⟨p,hp⟩:=mask_of (M v)
  obtain ⟨x,hx,e⟩:=h.uniform
  have hcard1:1≤(hcard D.S:(fixed ℝ)):=by
    have hs:=D.ne
    have hf:=(inferInstance:HFinite D.S).out
    (revert hs hf;refine (askSt (adB1 start D.S) _).use ?_;rintro ⟨_,cap0⟩ hs _f)
    exact_mod_cast Nat.card_pos
  have hc:0<(hcard D.S:(fixed ℝ)):=zero_lt_one.trans_le hcard1
  let y:=max x (hlog (hcard D.S))
  have yp:0≤y :=
    le_trans (by (revert hcard1;refine (askSt (adB1 start D.S) _).use ?_;rintro ⟨_,cap0⟩ hcard1);exact Real.log_nonneg hcard1) (le_max_right ..)
  have yd:(hcard D.S:(fixed ℝ))≤hexp y:=by
    unfold y
    (revert hc;refine (askSt (adB1 (adB1 start D.S) x) _).use ?_;rintro ⟨⟨_,cap0⟩,x⟩ hc)
    exact (Real.log_le_iff_le_exp hc).mp (le_max_right ..)
  have ey:HasSt (y/D.n) 0:=by
    unfold y
    rw [← max_div_div_right (Op.cast_nonneg _)]
    simpa using e.max (Op.st_div_of_small (Fits.large D.S) Fits.small)
  have e3:HasSt ((y+y+y)/D.n) 0:=by
    rw [add_div,add_div];simpa using (ey.add ey).add ey
  choose A B ha hb E using fun w =>
    factor_single p ((hv w).trans_eq hp.symm) yp yd ((hx w).mono (le_max_left ..))
  refine ⟨p,A,B,?_,fun w=>⟨_,ha w,e3⟩,fun w=>⟨_,hb w,e3⟩, ?_⟩
  · apply (Op.rank_hasSt _ |>.le (HasSt.of_std _)).mpr
    apply AlmostLE.of_le
    rw [Op.rawRank_mask,hp]
    exact (div_le_iff₀ hc).mpr (t v)
  · funext w
    rw [Pi.mul_apply,Pi.mul_apply, ← veil_eq]
    exact E w
end OAI.NumberTheory.RFS.Arch.Paint
end
noncomputable section
namespace OAI.NumberTheory.RFS.Script
open Filter OAI.NumberTheory.RankCircuits
variable (D:Script) (e:Gate →* Gate)
def rename:D.Bop →+* D.Bop where
  toFun T σ:=Op.rename e (T σ)
  map_add' _ _:=funext (fun _=>Op.rename_add ..)
  map_mul' _ _:=funext (fun _=>Op.rename_mul ..)
  map_zero':=funext (fun _=>Op.rename_zero ..)
  map_one':=funext (fun _=>Op.rename_one ..)
variable {T:D.Bop}
lemma rename_pure (h:T.Pure):D.rename e T=T :=
  funext (fun σ=>Op.rename_pure e (h σ))
@[simp] theorem rename_pow (q d) :
    D.rename e (D.lift (D.pow q d))=D.lift (D.pow q d) :=
  D.rename_pure e (fun _=>(D.scalar_pow ..).pure)
@[simp] theorem rename_proj (A):D.rename e (D.proj A)=D.proj A :=
  D.rename_pure e (fun _=>by rw [D.proj_apply];split;exact Op.pure_one;exact Op.pure_zero)
variable {D e}
lemma Bop.Rat.rename (h:T.Rat) (he:Function.Injective e):(D.rename e T).Rat :=
  fun σ=>(h σ).rename he
lemma Bop.IntegralAt.rename {q} {u:FinEmb D.K q} (h:T.IntegralAt u)
    (he:Function.Injective e):(D.rename e T).IntegralAt u :=
  fun σ=>(h σ).rename he
lemma Bop.BlockConst.rename {q} {u:FinEmb D.K q} (h:T.BlockConst u) :
    (D.rename e T).BlockConst u :=
  fun _ _ k=>congrArg (Op.rename e) (h _ _ k)
end OAI.NumberTheory.RFS.Script
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
structure BAction (D:Script) {C:Stage} (V:C.Obj) where
  act:D.Bop→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))
  act_one:act 1=1
  act_add {T U:D.Bop}:T.Rat→U.Rat→act (T+U)=act T+act U
  act_mul {T U:D.Bop}:T.Rat→U.Rat→act (T*U)=act T*act U
namespace BAction
variable {D:Script} {C:Stage} {V:C.Obj} (P:BAction D V)
abbrev vert (T:D.R):(OAI.NumberTheory.RFS.Stage.Obj.Hom V V):=P.act (D.lift T)
abbrev pr (A:Set D.Br):(OAI.NumberTheory.RFS.Stage.Obj.Hom V V):=P.act (D.proj A)
def branch (σ:D.Br) (X:V.Cut):V.Cut:=(P.pr {σ}).map X
def Stable (X:V.Cut):Prop :=
  ∀ q d,(P.vert (D.pow q d)).Stable X
def Split (X:V.Cut):Prop :=
  ∀ σ,P.branch σ X≤X
@[simp] theorem act_zero:P.act 0=0:=by
  simpa using (P.act_add D.rat_zero D.rat_zero).symm
variable {T U:D.Bop}
lemma act_neg (h:T.Rat):P.act (-T) = -P.act T:=by
  rw [eq_neg_iff_add_eq_zero, ← P.act_add h.neg h,neg_add_cancel,P.act_zero]
lemma act_sub (h:T.Rat) (k:U.Rat):P.act (T-U)=P.act T - P.act U:=by
  rw [sub_eq_add_neg,P.act_add h k.neg,P.act_neg k,sub_eq_add_neg]
lemma act_sum {ι:Type*} (s:Finset ι) {f:ι→D.Bop} (h:∀ i∈s,(f i).Rat) :
    P.act (∑ i∈s,f i) = ∑ i∈s,P.act (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    simp only [Finset.forall_mem_insert] at h
    rw [P.act_add h.1 (.sum _ h.2),ih h.2]
lemma act_commute (h:T.Rat) (k:U.Rat) (e:Commute T U) :
    Commute (P.act T) (P.act U):=by
  unfold Commute SemiconjBy
  rw [← P.act_mul h k, ← P.act_mul k h,e.eq]
lemma pr_commute (A) (h:T.Rat):Commute (P.pr A) (P.act T) :=
  P.act_commute (D.rat_proj _) h (D.proj_commute ..)
@[simp] theorem pr_sq (A):P.pr A*P.pr A=P.pr A:=by
  unfold pr
  rw [← P.act_mul (D.rat_proj _) (D.rat_proj _),D.proj_sq]
lemma ortho:Ortho (fun σ=>P.pr {σ}) where
  sq σ:=P.pr_sq _
  mul {σ τ} h:=by
    unfold pr
    rw [← P.act_mul (D.rat_proj _) (D.rat_proj _),D.proj_mul_singleton]
    simp [Ne.symm h]
lemma sum_pr : ∑ σ,P.pr {σ}=1:=by
  rw [← P.act_sum _ (fun _ _=>D.rat_proj _),D.sum_proj,P.act_one]
@[simp] theorem vert_zero:P.vert 0=0:=by simp [vert]
@[simp] theorem vert_one:P.vert 1=1:=by simp [vert,P.act_one]
lemma vert_add {T U:D.R} (h:T.Rat D.n) (k:U.Rat D.n) :
    P.vert (T+U)=P.vert T+P.vert U:=by
  rw [vert,map_add];exact P.act_add (D.rat_lift h) (D.rat_lift k)
lemma vert_mul {T U:D.R} (h:T.Rat D.n) (k:U.Rat D.n) :
    P.vert (T*U)=P.vert T*P.vert U:=by
  rw [vert,map_mul];exact P.act_mul (D.rat_lift h) (D.rat_lift k)
lemma vert_pow_commute (h:T.Rat) (q d) :
    Commute (P.vert (D.pow q d)) (P.act T) :=
  P.act_commute (D.rat_lift (D.rat_pow ..)) h ((D.scalar_lift (D.scalar_pow ..)).commute _)
lemma vert_pow_bijective (q d):Function.Bijective (P.vert (D.pow q d)):=by
  refine Function.bijective_iff_has_inverse.mpr ⟨P.vert (D.pow q (-d)), ?_, ?_⟩
  · intro x
    rw [← Hom.mul_apply, ← P.vert_mul (D.rat_pow ..) (D.rat_pow ..), ← D.pow_add,
      neg_add_cancel,D.pow_zero,vert_one,Hom.one_apply]
  · intro x
    rw [← Hom.mul_apply, ← P.vert_mul (D.rat_pow ..) (D.rat_pow ..), ← D.pow_add,add_neg_cancel,D.pow_zero,vert_one,Hom.one_apply]
lemma pr_mul_act (σ) (h:T.Rat) :
    P.pr {σ}*P.act T=P.vert (T σ)*P.pr {σ}:=by
  rw [← (P.pr_commute _ (D.rat_lift (h σ))).eq]
  unfold pr
  rw [← P.act_mul (D.rat_proj _) h, ← P.act_mul (D.rat_proj _) (D.rat_lift (h σ)),
    D.proj_mul_bop]
lemma act_mul_pr (σ) (h:T.Rat) :
    P.act T*P.pr {σ}=P.vert (T σ)*P.pr {σ}:=by
  rw [← (P.pr_commute _ h).eq,P.pr_mul_act _ h]
lemma act_single (σ) {T:D.R} (h:T.Rat D.n) :
    P.act (D.single σ T)=P.pr {σ}*P.vert T :=
  P.act_mul (D.rat_proj _) (D.rat_lift h)
variable {X Y:V.Cut}
@[simp] theorem branch_bot (σ):P.branch σ ⊥ = ⊥ := Hom.map_bot _
lemma branch_sup (σ X Y):P.branch σ (X⊔Y)=P.branch σ X⊔P.branch σ Y :=
  Hom.map_sup ..
lemma branch_mono (σ):Monotone (P.branch σ):=Hom.map_mono _
lemma continuous_branch [C.Full] (σ):Continuous (P.branch σ) :=
  Hom.continuous_map _
lemma branch_act (σ) (h:T.Rat) (X) :
    P.branch σ ((P.act T).map X)=(P.vert (T σ)).map (P.branch σ X):=by
  unfold branch
  rw [← Hom.mul_map,P.pr_mul_act _ h,Hom.mul_map]
lemma branch_vert (σ) {T:D.R} (h:T.Rat D.n) (X) :
    P.branch σ ((P.vert T).map X)=(P.vert T).map (P.branch σ X) :=
  P.branch_act σ (D.rat_lift h) X
open Classical in
lemma branch_pr (σ A X) :
    P.branch σ ((P.pr A).map X)=if σ∈A then P.branch σ X else ⊥ := by
  rw [pr,P.branch_act _ (D.rat_proj _),D.proj_apply]
  split_ifs <;> simp
@[simp] theorem branch_branch_self (σ X) :
    P.branch σ (P.branch σ X)=P.branch σ X:=by
  unfold branch;rw [← Hom.mul_map,pr_sq]
lemma branch_branch_ne {σ τ} (hne:σ≠τ) (X) :
    P.branch σ (P.branch τ X) = ⊥ := by
  unfold branch;rw [← Hom.mul_map,P.ortho.mul hne,Hom.zero_map]
@[simp] theorem split_bot:P.Split ⊥ := fun _=>Hom.Stable.bot
@[simp] theorem split_top:P.Split ⊤ := fun _=>le_top
@[simp] theorem split_branch (σ X):P.Split (P.branch σ X) :=
  fun τ=>P.ortho.stable_map _ τ σ
@[simp] theorem stable_bot:P.Stable ⊥ := fun _ _=>Hom.Stable.bot
@[simp] theorem stable_top:P.Stable ⊤ := fun _ _=>Hom.Stable.top
lemma closed_split [C.Full]:IsClosed {X | P.Split X}:=by
  unfold Split
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _=>Hom.isClosed_stable _
lemma closed_stable [C.Full]:IsClosed {X | P.Stable X}:=by
  simp only [Stable,Set.ofPred_forall]
  exact isClosed_iInter fun _=>isClosed_iInter fun _=>Hom.isClosed_stable _
lemma branch_le_imp_le (h:∀ σ,P.branch σ X≤Y):X≤Y :=
  Ortho.le_of_map_le P.sum_pr h
variable {P}
namespace Stable
lemma inf (h:P.Stable X) (k:P.Stable Y):P.Stable (X⊓Y) :=
  fun q d=>Hom.Stable.inf (h q d) (k q d)
lemma sup (h:P.Stable X) (k:P.Stable Y):P.Stable (X⊔Y) :=
  fun q d=>Hom.Stable.sup (h q d) (k q d)
lemma iSup [C.Full] {ι:Sort*} {X:ι→V.Cut} (h:∀ i,P.Stable (X i)) :
    P.Stable (⨆ i,X i) :=
  fun q d=>Hom.Stable.iSup fun i=>h i q d
lemma map (h:P.Stable X) (k:T.Rat):P.Stable ((P.act T).map X) :=
  fun q d=>Hom.Stable.map (h q d) (P.vert_pow_commute k q d).eq
lemma comap (h:P.Stable X) (k:T.Rat):P.Stable ((P.act T).comap X) :=
  fun q d=>Hom.Stable.comap (h q d) (P.vert_pow_commute k q d).eq
end Stable
namespace Split
lemma inf (h:P.Split X) (k:P.Split Y):P.Split (X⊓Y) :=
  fun σ=>Hom.Stable.inf (h σ) (k σ)
lemma sup (h:P.Split X) (k:P.Split Y):P.Split (X⊔Y) :=
  fun σ=>Hom.Stable.sup (h σ) (k σ)
lemma iSup [C.Full] {ι:Sort*} {X:ι→V.Cut} (h:∀ i,P.Split (X i)) :
    P.Split (⨆ i,X i) :=
  fun σ=>Hom.Stable.iSup fun i=>h i σ
lemma map (h:P.Split X) (k:T.Rat):P.Split ((P.act T).map X) :=
  fun σ=>Hom.Stable.map (h σ) (P.pr_commute _ k).eq
lemma comap (h:P.Split X) (k:T.Rat):P.Split ((P.act T).comap X) :=
  fun σ=>Hom.Stable.comap (h σ) (P.pr_commute _ k).eq
end Split
lemma Stable.branch (h:P.Stable X) (σ):P.Stable (P.branch σ X) :=
  h.map (D.rat_proj _)
lemma Stable.pow [C.Strict] (h:P.Stable X) (q d) :
    (P.vert (D.pow q d)).map X=X :=
  eq_of_len_eq (h q d) (Hom.len_map_of_injective (P.vert_pow_bijective q d).1 _)
variable (P) in
lemma branch_inf (σ) (h:P.Split X) (k:P.Split Y) :
    P.branch σ (X⊓Y)=P.branch σ X⊓P.branch σ Y :=
  Hom.map_inf (P.pr_sq _) (h σ) (k σ)
namespace Split
lemma pr (h:P.Split X) (A):(P.pr A).Stable X:=by
  apply P.branch_le_imp_le
  intro σ
  rw [P.branch_pr]
  split_ifs
  · exact h σ
  · exact bot_le
lemma le_iff (k:P.Split Y) :
    X≤Y ↔ ∀ σ,P.branch σ X≤P.branch σ Y :=
  ⟨fun h σ=>P.branch_mono σ h,fun h=>P.branch_le_imp_le fun σ=>(h σ).trans (k σ)⟩
lemma eq_of_branch_eq (h:P.Split X) (k:P.Split Y)
    (e:∀ σ,P.branch σ X=P.branch σ Y):X=Y :=
  le_antisymm (k.le_iff.mpr fun σ=>(e σ).le) (h.le_iff.mpr fun σ=>(e σ).ge)
lemma len (h:P.Split X):len X = ∑ σ,len (P.branch σ X) :=
  P.ortho.len_eq_sum P.sum_pr h
lemma gap (h:P.Split X) (k:P.Split Y) :
    gap X Y = ∑ σ,gap (P.branch σ X) (P.branch σ Y) :=
  P.ortho.gap_eq_sum P.sum_pr h k
lemma iSup_branch [C.Full] (h:P.Split X):(⨆ σ,P.branch σ X)=X :=
  Ortho.iSup_map P.sum_pr h
lemma inf_range (h:P.Split X) (σ) :
    X⊓(P.pr {σ}).range=P.branch σ X :=
  (Hom.map_eq_inf (P.pr_sq _) (h σ)).symm
end Split
variable (P) in
lemma branch_K (σ) (hx:P.Split X) (hy:P.Split Y) (h:T.Rat) :
    P.branch σ (X⊓(P.act T).comap Y) =
      P.branch σ X⊓(P.vert (T σ)).comap (P.branch σ Y):=by
  apply le_antisymm
  · refine le_inf (P.branch_mono σ inf_le_left) ?_
    rw [← (P.vert _).gc, ← P.branch_act _ h]
    apply P.branch_mono;exact ((P.act T).gc ..).mpr inf_le_right
  · rw [← (hx.inf (hy.comap h)).inf_range]
    refine le_inf (le_inf (inf_le_left.trans (hx σ)) ?_)
      (inf_le_left.trans (Hom.map_le_range ..))
    intro x hx'
    obtain ⟨y,_,rfl⟩:=Hom.mem_map.mp hx'.1
    rw [Hom.mem_comap, ← Hom.mul_apply,P.act_mul_pr _ h,Hom.mul_apply]
    exact hy σ hx'.2
variable (P) in
lemma branch_I (σ) (h:T.Rat) (X Y) :
    P.branch σ ((P.act T).map X⊔Y) =
      (P.vert (T σ)).map (P.branch σ X)⊔P.branch σ Y:=by
  rw [P.branch_sup,P.branch_act _ h]
section
variable [C.Full] (P)
def patch (X:D.Br→V.Cut) := ⨆ σ,P.branch σ (X σ)
@[simp] theorem split_patch (X):P.Split (P.patch X) :=
  Split.iSup fun _=>P.split_branch _ _
@[simp] theorem branch_patch (σ X):P.branch σ (P.patch X)=P.branch σ (X σ) :=
  P.ortho.map_iSup_map X σ
end
end BAction
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits
namespace OAI.NumberTheory.RFS.Script
lemma Block.proximity {D:Script} {q:Nat.Primes} {u:FinEmb D.K q} {σ τ:D.Br}
    (h:D.Block u σ τ) :
    VPlace.mk (D.emb u σ)=VPlace.mk (D.emb u τ):=by
  have h:padAV (D.emb u σ)=padAV (D.emb u τ):=by
    apply padCongr_norm one_ne_zero
    intro x
    rw [pow_one]
    change ‖u (σ x) - u (τ x)‖ < 1
    have hh : ‖u (σ (τ.symm (τ x))) - u (τ x)‖ < 1 :=
      h (τ x) (finEmb_norm_le_one (D.emb u τ) x)
    rwa [AlgEquiv.symm_apply_apply] at hh
  exact VPlace.mk_eq_mk.mpr (fun x=>DFunLike.congr_fun h x)
end OAI.NumberTheory.RFS.Script
end
noncomputable section
namespace OAI.NumberTheory.RFS.Script
open OAI.NumberTheory.RankCircuits NumberField
variable (D:Script)
structure Separates (u:FinPlace D.K):Prop where
  unram:Unram D.K u.1
  inj:Function.Injective (fun σ=>VPlace.mk (D.emb u.2 σ))
lemma exists_separates (n:ℕ):∃ u,D.Separates u∧n<u.1.val:=by
  obtain ⟨p,hp,v,ρ,hρ⟩:=exists_split_galois D.K (max n (discr D.K).natAbs)
  have hu:Unram D.K p:=by
    rw [Unram, ← Int.dvd_natAbs,Int.natCast_dvd_natCast]
    exact fun h=>(lt_of_le_of_lt (le_max_right ..) hp).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero D.K)) h)
  refine ⟨⟨p,v⟩,⟨hu, ?_⟩,lt_of_le_of_lt (le_max_left ..) hp⟩
  intro σ τ h
  have w (y:D.K) : ‖v ((σ*τ⁻¹) y)‖ = ‖v y‖ :=
    (VPlace.mk_eq_mk.mp h (τ⁻¹ y)).trans (by
      change ‖v (τ (τ.symm y))‖ = _
      rw [AlgEquiv.apply_symm_apply])
  rw [← mul_inv_eq_one]
  refine (unram_iff_inertia v).mp hu _ ((mem_padInertia ..).mp ?_)
  intro x
  change (σ*τ⁻¹)•x - x∈padCenter v
  have k : ‖v ((x:D.K) - (ρ x).val)‖ < 1:=by rw [map_sub,map_natCast];exact hρ x
  have l : ‖v ((σ*τ⁻¹) x - (ρ x).val)‖ < 1:=by
    simpa only [map_sub,map_natCast] using ((w ((x:D.K) - (ρ x).val)).trans_lt k)
  have aux (y:𝓞 D.K) (hy : ‖v ((y:D.K) - (ρ x).val)‖ < 1) :
      y - ↑(ρ x).val∈padCenter v:=(mem_padCenter ..).mpr (by
        change ‖v (algebraMap (𝓞 D.K) D.K (y - _))‖ < 1
        rw [map_sub (algebraMap _ _),map_natCast];exact hy)
  simpa using sub_mem (aux ((σ*τ⁻¹)•x) l) (aux x k)
lemma one_div_g_le_weight {p} (v:VPlace D.K p) :
    1/D.g≤v.weight:=by
  have:Nonempty {w:FinEmb D.K p // VPlace.mk w=v}:=⟨⟨_,VPlace.mk_rep v⟩⟩
  rw [VPlace.weight,Nat.card_eq_fintype_card (α:=FinEmb D.K p),D.card_finEmb]
  refine div_le_div_of_nonneg_right ?_ D.g_pos.le
  exact_mod_cast Nat.card_pos
end OAI.NumberTheory.RFS.Script
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Script
open OAI.NumberTheory.RankCircuits NSA
variable {D:Script} {q:Nat.Primes} {u:FinEmb D.K q}
  {H:Subgroup Gate} {A B:D.Bop}
def Bop.Safe (A:D.Bop) (H:Subgroup Gate):Prop :=
  ∀ σ,(A σ).Supported H
structure Bop.Valid (A:D.Bop) (u:FinEmb D.K q) (H:Subgroup Gate):Prop where
  rat:A.Rat
  integral:A.IntegralAt u
  safe:A.Safe H
namespace Bop
lemma safe_top (A:D.Bop):A.Safe ⊤ := by
  intro σ
  change (A σ).Supported Set.univ
  (refine (askSt (adB1 (adB1 start D.S) (A σ)) _).use ?_;rintro ⟨⟨_,cap0⟩,cap1⟩);simp
lemma Pure.safe (h:A.Pure) (H):A.Safe H :=
  fun σ=>Op.Supported.mono (h σ) (Set.singleton_subset_iff.mpr H.one_mem)
lemma Safe.mul (a:A.Safe H) (b:B.Safe H):(A*B).Safe H:=by
  intro σ
  apply ((a σ).mul (b σ)).mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact H.mul_mem hx hy
lemma Safe.add (a:A.Safe H) (b:B.Safe H):(A+B).Safe H :=
  fun σ=>(a σ).add (b σ)
lemma Safe.sub (a:A.Safe H) (b:B.Safe H):(A-B).Safe H :=
  fun σ=>(a σ).sub (b σ)
lemma Valid.add (a:A.Valid u H) (b:B.Valid u H):(A+B).Valid u H :=
  ⟨a.rat.add b.rat,fun σ=>(a.integral σ).add (b.integral σ),a.safe.add b.safe⟩
lemma Valid.mul (a:A.Valid u H) (b:B.Valid u H):(A*B).Valid u H :=
  ⟨a.rat.mul b.rat,fun σ=>(a.integral σ).mul (b.integral σ),a.safe.mul b.safe⟩
lemma Valid.sub (a:A.Valid u H) (b:B.Valid u H):(A-B).Valid u H :=
  ⟨a.rat.sub b.rat,fun σ=>(a.integral σ).sub (b.integral σ),a.safe.sub b.safe⟩
lemma Good.valid (a:A.Good) (h:A.Safe H) (u:FinEmb D.K q):A.Valid u H :=
  ⟨a.rat,a.integralAt u,h⟩
lemma Valid.zero:(0:D.Bop).Valid u H :=
  Good.valid (fun _=>Op.good_zero) (Pure.safe (fun _=>Op.pure_zero) _) _
lemma Valid.one:(1:D.Bop).Valid u H :=
  Good.valid (fun _=>Op.good_one) (Pure.safe (fun _=>Op.pure_one) _) _
lemma Valid.sum {ι:Type*} (s:Finset ι) {f:ι→D.Bop}
    (h:∀ i∈s,(f i).Valid u H):(∑ i∈s,f i).Valid u H:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using Valid.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)
variable {d:ℝ}
lemma DivAt.mul_right (a:A.DivAt u d) (b:B.IntegralAt u):(A*B).DivAt u d :=
  fun σ=>(a σ).mul_right (b σ)
lemma DivAt.sum {ι:Type*} (s:Finset ι) {f:ι→D.Bop}
    (h:∀ i∈s,(f i).DivAt u d):(∑ i∈s,f i).DivAt u d:=by
  classical
  induction s using Finset.induction_on with
  | empty=>rw [Finset.sum_empty];exact fun _=>Op.divAt_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact fun σ=>(h.1 σ).add (ih h.2 σ)
lemma Valid.scale (a:A.Valid u H) (b:A.DivAt u d) :
    (D.lift (D.pow q (-d))*A).Valid u H :=
  ⟨(D.rat_lift (D.rat_pow ..)).mul a.rat,b,
    (Pure.safe (fun _=>(D.scalar_pow ..).pure) H).mul a.safe⟩
end Bop
lemma valid_vert {A:D.R} (a:A.Good D.n) (p:A.Pure):(D.lift A).Valid u H :=
  (D.good_lift a).valid (Bop.Pure.safe (fun _=>p) H) u
lemma valid_mask (f:IPred D.S):(D.lift (Op.mask f)).Valid u H :=
  valid_vert (Op.good_mask _) (Op.pure_mask _)
end OAI.NumberTheory.RFS.Script
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
structure Like (A B:Op S K G):Prop where
  supported {s}:B.Supported s→A.Supported s
  scalar:B.Scalar→A.Scalar
variable {C:Op S K G}
lemma Like.pure (h:A.Like B) (k:B.Pure):A.Pure:=h.supported k
lemma Like.refl (A:Op S K G):A.Like A:=⟨id,id⟩
lemma Like.trans (h:A.Like B) (k:B.Like C):A.Like C :=
  ⟨fun hx=>h.supported (k.supported hx),h.scalar ∘ k.scalar⟩
lemma like_zero (B:Op S K G):(0:Op S K G).Like B :=
  ⟨fun _=>supported_zero _,fun _=>scalar_zero'⟩
lemma Like.add (h:A.Like C) (k:B.Like C):(A+B).Like C :=
  ⟨fun hx=>(h.supported hx).add (k.supported hx),fun hx=>(h.scalar hx).add (k.scalar hx)⟩
lemma Like.neg (h:A.Like B):(-A).Like B :=
  ⟨fun hx=>(h.supported hx).neg,fun hx=>(h.scalar hx).neg⟩
lemma Like.sub (h:A.Like C) (k:B.Like C):(A-B).Like C:=by
  rw [sub_eq_add_neg];exact h.add k.neg
lemma Like.scalar_mul (h:A.Like C) (k:B.Scalar):(B*A).Like C:=by
  obtain ⟨_,rfl⟩:=k
  exact ⟨fun hx=>(h.supported hx).scalar_mul _,fun hx=>(scalar_scalar _).mul (h.scalar hx)⟩
lemma Like.supp (h:A.Like B) (k:B.FiniteSupport):A.FiniteSupport:=by
  obtain ⟨s,hs,k⟩:=k;exact ⟨s,hs,h.supported k⟩
lemma like_sum {ι:Type*} {s:Finset ι} {f:ι→Op S K G} (h:∀ i∈s,(f i).Like A) :
    (∑ i∈s,f i).Like A:=by
  classical
  induction s using Finset.induction_on with
  | empty=>rw [Finset.sum_empty];exact like_zero _
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)
open Classical
variable [NumberField K] {p:Nat.Primes}
private lemma approx_at (v:FinEmb K p) (r:ℝ) (hr:0≤r)
    (he:∀ v:FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r)) (x:K) :
    ∃ y:K,(x=0→y=0)∧(‖v x‖ ≤ 1 →
      IsIntegral ℤ y ∧
      (∀ w:Arch K, ‖w y‖ ≤ Real.exp (adelicCost K+r)) ∧
      ‖v (x-y)‖ ≤ Real.exp (-r) ∧
      ∀ w:FinEmb K p,VPlace.mk w≠VPlace.mk v → ‖w y‖ ≤ Real.exp (-r)):=by
  by_cases hx : ‖v x‖ ≤ 1;swap
  · exact ⟨0,fun _=>rfl,fun h=>(hx h).elim⟩
  by_cases hx0:x=0
  · subst x;exact ⟨0,fun _=>rfl,fun _=>⟨isIntegral_zero,by simp [Real.exp_nonneg]⟩⟩
  let t (u:VPlace K p):=if u=VPlace.mk v then x else 0
  obtain ⟨y,_,hi,ha,h⟩:=Approx.approx (fun _=>r) t (adelicCost K+r)
    (fun _=>hr) he (by
      intro w
      unfold t
      split
      · rename_i e;rwa [VPlace.mk_eq_mk.mp e]
      · simp) (by simp [←Finset.sum_mul,VPlace.sum_weight])
  refine ⟨y,fun e=>(hx0 e).elim,fun _=>⟨hi,ha,?_,?_⟩⟩
  · rw [←neg_sub y x,map_neg,norm_neg]
    simpa [t] using h v
  · intro w e
    simpa [t,e] using h w
open NSA.Tiny NSA.ShelfModel in
private lemma mapCoeffR {j:NSA.ShelfModel.Stage}
    {T:Sample→Type} {M:∀ i,Matrix (T i) (T i) (MonoidAlgebra K G)}
    {u v:S} {g:Hy G} {U V:∀ i,T i} {Q:Sample→G}
    (hs:NSA.Rep j S T) (hm:NSA.Rep j A M) (hu:NSA.Rep j u U)
    (hv:NSA.Rep j v V) (hg:NSA.Rep j g Q) :
    NSA.Rep j (A.coeff u v g) (fun i=>(M i (U i) (V i)).coeff (Q i)):=by
  exact zr (zm (zm (zm (zm (zm zk hs) hm) hu) hv) hg)
open NSA.Tiny NSA.ShelfModel in
private lemma coeff_map (A:Op S K G) (f:(Arr (fixed K) (fixed K))) (hf:f 0=0) :
    ∃ B:Op S K G, ∀ i j g,B.coeff i j g=f (A.coeff i j g):=by
  classical
  let B:Op S K G:=(imB1 (adB1 (adB1 (adB1 start f) S) A) (opObj S K G)).pick
    (fun (ρ:(z:(_:(_:Unit)×(K→K))×Type)×Matrix z.2 z.2 (MonoidAlgebra K G))=>ρ.2.map (fun b=>MonoidAlgebra.ofCoeff
      (b.coeff.mapRange (fun y=>if y=0 then 0 else ρ.1.1.2 y) (if_pos rfl))))
  refine ⟨B,fun i j g => ?_⟩
  suffices H:∀ {l:NSA.ShelfModel.Stage} {T:Sample→Type}
      {F:Sample→K→K} {M:∀ z,Matrix (T z) (T z) (MonoidAlgebra K G)}
      {U V:∀ z,T z} {Q:Sample→G},
      NSA.Rep l S T→NSA.Rep l f F→NSA.Rep l A M→NSA.Rep l i U→NSA.Rep l j V →
      NSA.Rep l g Q→B.coeff i j g=f (A.coeff i j g) by
    let C:=adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start f) S) A) i) j) g
    obtain ⟨l,u,w⟩:=C.ok
    exact H w.1.1.1.1.2 w.1.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2
  intro l T F M U V Q hs hF hm hu hv hg
  have hB:NSA.Rep l B (fun z=>(M z).map fun b=>MonoidAlgebra.ofCoeff
      (b.coeff.mapRange (fun y=>if y=0 then 0 else F z y) (if_pos rfl))):=by
    exact zr (zm (zm (zm zk hF) hs) hm)
  have r:=rep_std l K
  have h0:=((rep_ieval r r hF (rep_std l (0:K))).eq_iff (rep_std l (0:K))).mp hf
  refine ((mapCoeffR hs hB hu hv hg).eq_iff (rep_ieval r r hF
    (mapCoeffR hs hm hu hv hg))).mpr (h0.mono fun z hz => ?_)
  let y:=(M z (U z) (V z)).coeff (Q z)
  change (if y=0 then 0 else F z y)=F z y
  split
  · rename_i h
    exact ((congrArg (F z) h).trans hz).symm
  · rfl
private lemma like_of_map {f:(Arr (fixed K) (fixed K))} (hf:f 0=0)
    (he:∀ i j g,B.coeff i j g=f (A.coeff i j g)):B.Like A where
  supported h:=by
    have onS (i j:S) (g:Hy G) (hne:B.coeff i j g≠0):A.coeff i j g≠0 :=
      fun h0=>hne ((he i j g).trans ((congrArg (fun t=>f t) h0).trans hf))
    (revert onS h;refine (askSt (adB1 (adB1 (adB1 start S) B) A) _).use ?_
     rintro ⟨⟨⟨_,S⟩,B⟩,A⟩ h onS)
    exact fun i j g hne=>h i j g (onS i j g hne)
  scalar h:=by
    obtain ⟨x,rfl⟩:=h
    refine ⟨f x,ext fun i j g => ?_⟩
    rw [he,coeff_scalar,coeff_scalar]
    split
    · rfl
    · exact hf
private def elsewhere (v:FinEmb K p) (y:Hy K) (r:(fixed ℝ)):Prop :=
  (pred (ad (ad start y) r) (fun (ρ:(_:(_:Unit)×K)×ℝ)=>∀ (w:FinEmb K p),VPlace.mk w≠VPlace.mk v → ‖DFunLike.coe w ρ.1.2‖ ≤ Real.exp (-ρ.2)))
private lemma approx_at_h (v:FinEmb K p) (r:(fixed ℝ)) (hr:0≤r)
    (he:(pred (ad start r) (fun ρ=>∀ (v:FinEmb K p), ∃ x, ‖DFunLike.coe v x‖ = Real.exp (-ρ.2)))) :
    ∃ f:(Arr (fixed K) (fixed K)),f 0=0 ∧ ∀ x,vn v x≤1 →
      hIntegral (f x) ∧
      archBdd (f x) (std (adelicCost K)+r) ∧
      vn v (x-f x)≤hexp (-r)∧elsewhere v (f x) r:=by
  (revert hr he;refine (askSt (adB1 start r) _).use ?_;rintro ⟨_,r⟩ hr he)
  choose f h k using approx_at v r hr he
  exact ⟨f,h 0 rfl,k⟩
private lemma realized_aux {x:Hy K} {r:(fixed ℝ)} (h:∀ v:FinEmb K p,vn v x=hexp (-r)) :
    (pred (ad start r) (fun ρ=>∀ (v:FinEmb K p), ∃ x, ‖DFunLike.coe v x‖ = Real.exp (-ρ.2))):=by
  have e (v:Hy (FinEmb K p)):(pred (ad (ad (ad start v) x) r) (fun (ρ:(_:(_:(_:Unit)×FinEmb K p)×K)×ℝ) => ‖ρ.1.1.2 ρ.1.2‖ = Real.exp (-ρ.2))):=by
    obtain ⟨w,rfl⟩:=MW.StdFinite.surj v
    have hw:=h w
    (revert hw;refine (askSt (adB1 (adB1 start x) r) _).use ?_;rintro ⟨⟨_,x⟩,r⟩ hw);exact hw
  (revert e;refine (askSt (adB1 (adB1 start x) r) _).use ?_;rintro ⟨⟨_,x⟩,r⟩ e)
  exact fun v=>⟨x,e v⟩
variable {v:FinEmb K p} {d:ℝ}
lemma Local.crt (h:A.Local v) (n:(fixed ℕ)) [Fits S n] (hd:0≤d) :
    ∃ B:Op S K G,B.Like A∧B.Good n∧B.cost n≤d ∧
      (A-B).DivAt n v d ∧
      ∀ w:FinEmb K p,VPlace.mk w≠VPlace.mk v→B.DivAt n w d:=by
  have hn:=Fits.large S (n:=n)
  obtain ⟨f,hf,ha⟩:=approx_at_h v (qLog n p d) (qLog_nonneg hn p hd)
    (realized_aux (vn_qScalar n p d))
  obtain ⟨B,he⟩:=coeff_map A f hf
  have hl:=like_of_map hf he
  have k:=fun i j g=>ha _ (integralAt_iff.mp h.integral i j g)
  simp only [←he] at k
  have hb:=bdd_iff.mpr (fun i j g=>(k i j g).2.1)
  obtain ⟨hg,hc⟩:=hb.good (hl.supp h.supp) (integral_iff.mpr (fun i j g=>(k i j g).1))
    (by simpa [add_div] using (st_std_div hn (adelicCost K)).add (qLog_hasSt hn p d)) hd
  refine ⟨B,hl,hg,hc,divAt_iff.mpr ?_,fun w hw=>divAt_iff.mpr ?_⟩
  · intro i j g
    rw [coeff_sub]
    exact (k i j g).2.2.1
  · intro i j g
    have e:=(k i j g).2.2.2
    generalize B.coeff i j g=x at e ⊢
    (revert e;refine (askSt (adB1 (adB1 start x) (qLog n p d)) _).use ?_;rintro ⟨⟨_,x⟩,cap5⟩ e)
    exact e w hw
lemma divAt_sum {n:(fixed ℕ)} {ι:Type*} {s:Finset ι} {f:ι→Op S K G}
    (h:∀ i∈s,(f i).DivAt n v d):(∑ i∈s,f i).DivAt n v d:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi];exact h.1.add (ih h.2)
lemma crt (h:∀ v:FinEmb K p,A.Local v) (n:(fixed ℕ)) [Fits S n] (hd:0≤d) :
    ∃ B:Op S K G,B.Like A∧B.Good n∧B.cost n≤d ∧
      ∀ v:FinEmb K p,(A-B).DivAt n v d:=by
  choose B hl hg hc he hz using fun u:VPlace K p=>(h u.rep).crt n hd
  refine ⟨∑ u,B u,like_sum (fun _ _=>hl _),good_sum (fun _ _=>hg _),
    cost_sum_le (fun _ _=>hg _) hd (fun _ _=>hc _),fun v => ?_⟩
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ (VPlace.mk v)), ←sub_sub]
  refine ((he (VPlace.mk v)).congr (VPlace.mk_rep _)).sub (divAt_sum ?_)
  intro u hu
  refine hz u v ?_
  rw [VPlace.mk_rep]
  exact Ne.symm (Finset.mem_erase.mp hu).1
lemma crt_one (v:FinEmb K p) (n:(fixed ℕ)) [Fits S n] (hd:0≤d) :
    ∃ B:Op S K G,B.Scalar∧B.Good n∧B.cost n≤d ∧
      (1-B).DivAt n v d ∧
      ∀ w:FinEmb K p,VPlace.mk w≠VPlace.mk v→B.DivAt n w d:=by
  obtain ⟨B,hl,h⟩:=((good_one (n:=n) (S:=S) (G:=G)).local v).crt n hd
  exact ⟨B,hl.scalar scalar_one',h⟩
private lemma small_finite (v:FinEmb K p) (r:ℝ) (hr:0≤r)
    (he:∀ v:FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r)) :
    ∃ x:K,x≠0∧IsIntegral ℤ x ∧
      (∀ w:Arch K, ‖w x‖ ≤ Real.exp (adelicCost K+(VPlace.mk v).weight*r)) ∧
      ‖v x‖ ≤ Real.exp (-r):=by
  obtain ⟨x,hx,hi,ha,h⟩:=Approx.approx (fun u=>if u=VPlace.mk v then r else 0)
    (fun _=>0) (adelicCost K+(VPlace.mk v).weight*r)
    (fun _=>by split <;> simp [hr])
    (by intro w;split;exact he w;exact ⟨1,by simp⟩)
    (by simp)
    (by simp)
  exact ⟨x,hx,hi,ha,by simpa using h v⟩
private def vanishesR (x:Hy K):Prop :=
  pred (ad start x) (fun (ρ:(_:Unit)×K)=>ρ.2=0)
private lemma notVanishesR {x:Hy K} (h:¬ vanishesR x):x≠0:=by
  intro e
  apply h
  rw [e]
  refine (askSt start _).use ?_
  intro
  rfl
lemma small_scalar (v:FinEmb K p) (n:(fixed ℕ)) [Fits S n] [Nonempty S] (hd:0≤d) :
    ∃ B:Op S K G,B≠0∧B.Scalar∧B.Good n ∧
      B.cost n≤(VPlace.mk v).weight*d∧B.DivAt n v d:=by
  have hn:=Fits.large S (n:=n)
  have hr:=qLog_nonneg hn p hd
  have he:=realized_aux (vn_qScalar (K:=K) n p d)
  obtain ⟨x,hx,hi,ha,h⟩:∃ x:Hy K, ¬ vanishesR x∧hIntegral x ∧
      archBdd x (std (adelicCost K)+std (VPlace.mk v).weight*qLog n p d) ∧
      vn v x≤hexp (-qLog n p d):=by
    (revert hr he;refine (askSt (adB1 start (qLog n p d)) _).use ?_;rintro ⟨_,cap0⟩ hr he)
    exact small_finite v _ hr he
  refine ⟨scalar x,scalar_ne_zero (notVanishesR hx),scalar_scalar _, ?_⟩
  have st:HasSt ((std (adelicCost K)+std (VPlace.mk v).weight*qLog n p d)/n)
      ((VPlace.mk v).weight*d):=by
    rw [add_div,mul_div_assoc]
    simpa using (st_std_div hn (adelicCost K)).add
      ((HasSt.of_std (VPlace.mk v).weight).mul (qLog_hasSt hn p d))
  obtain ⟨hg,hc⟩:=(bdd_scalar (S:=S) (G:=G) ha).good (pure_scalar _).supp
    (integral_scalar hi) st (mul_nonneg (VPlace.weight_pos _).le hd)
  exact ⟨hg,hc,scalar_divAt_iff.mpr h⟩
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
namespace Alphabet
variable {s:Alphabet}
def Owner.tick (j:s.Owner) (d:ℝ):s.Owner :=
  { j with time:=d+j.time }
def tick (d:ℝ):s.Socket :=
  ⟨fun x=>⟨x.owner.tick d,x.localId⟩,by
    rintro ⟨⟨⟩,_⟩ ⟨⟨⟩,_⟩;simp [Owner.tick]⟩
end Alphabet
open Classical
variable {s:AlphabetH} (d e:(fixed ℝ))
def Owner.tick (j:Owner s) (d:(fixed ℝ)):Owner s:=(by refine (im (ad (ad (ad start s) j) d) _).pick ?_;exact (fun ρ=>Alphabet.Owner.tick ρ.1.2 ρ.2))
def clk (d:(fixed ℝ)):Socket s:=(by refine (im (ad (ad start s) d) _).pick ?_;exact (fun ρ=>Alphabet.tick ρ.2))
def Board.tick (D:Board s) (d:(fixed ℝ)):Board s :=
  (by refine (im (ad (ad (ad start s) d) D) _).pick ?_;exact (fun ρ=>Finset.image (fun j=>Alphabet.Owner.tick j ρ.1.2) ρ.2))
def hop (d:(fixed ℝ)):Op s:=post (clk d) d
def Guard.tick (g:Guard s) (d:(fixed ℝ)):Guard s :=
  g.move (clk d) d
@[simp] theorem Owner.tick_zero (j:Owner s):j.tick 0=j:=by
  (refine (askSt (adB1 (adB1 start s) j) _).use ?_;rintro ⟨⟨_,s⟩,j⟩);simp [Alphabet.Owner.tick]
lemma Owner.tick_tick (j:Owner s):(j.tick d).tick e=j.tick (e+d):=by
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start s) j) d) e) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,j⟩,d⟩,e⟩);simp [Alphabet.Owner.tick,add_assoc]
lemma Owner.tick_inj:Function.Injective (fun j:Owner s=>j.tick d) :=
  Function.LeftInverse.injective (g:=fun j=>j.tick (-d)) (fun j=>by simp [Owner.tick_tick])
@[simp] theorem clk_zero:(clk 0:Socket s)=Socket.id s:=by
  (refine (askSt (adB1 start s) _).use ?_;rintro ⟨_,s⟩);ext x;simp [Alphabet.tick,Alphabet.Owner.tick]
lemma clk_clk:(clk e:Socket s).comp (clk d)=clk (e+d):=by
  (refine (askSt (adB1 (adB1 (adB1 start s) d) e) _).use ?_;rintro ⟨⟨⟨_,s⟩,d⟩,e⟩);ext x;simp [Alphabet.tick,Alphabet.Owner.tick,add_assoc]
@[simp] theorem hop_zero:(hop 0:Op s)=1:=by simp [hop]
lemma hop_hop:(hop e:Op s)*hop d=hop (e+d):=by
  simp [hop,Op.post_mul_post,clk_clk]
namespace Guard
variable (g h:Guard s)
@[simp] theorem tick_zero:g.tick 0=g:=by simp [tick,Guard.move]
lemma tick_tick:(g.tick d).tick e=g.tick (e+d):=by
  simp [tick,move_move,clk_clk]
@[simp] theorem sup_tick:(g⊔h).tick d=g.tick d⊔h.tick d:=by simp [tick,move]
@[simp] theorem tick_see {a:Target s} (r:Sensor a) (t x) :
    ({see r t x}:Guard s).tick d = {see r (t+d) ((OAI.NumberTheory.EllipticRank.Engine.Op.act (hop d) x))}:=by
  simp [tick,move,hop]
end Guard
namespace Board
variable (D E:Board s)
lemma mem_tick {j}:j∈D.tick d ↔ ∃ i∈D,Owner.tick i d=j:=by
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start s) d) D) j) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,d⟩,D⟩,j⟩);exact Finset.mem_image
@[simp] theorem tick_zero:D.tick 0=D:=by
  apply HFinset.ext;intro;simp [mem_tick]
lemma tick_tick:(D.tick d).tick e=D.tick (e+d):=by
  apply HFinset.ext
  intro q
  rw [mem_tick,mem_tick]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨t,m,rfl⟩:=(D.mem_tick d).mp hb
    exact ⟨_,m,(Owner.tick_tick ..).symm⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨_,(D.mem_tick d).mpr ⟨_,hb,rfl⟩,Owner.tick_tick ..⟩
@[simp] theorem sup_tick:(D⊔E).tick d=D.tick d⊔E.tick d:=by
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start s) d) D) E) _).use ?_;rintro ⟨⟨⟨⟨_,s⟩,d⟩,D⟩,E⟩);exact Finset.image_union ..
@[simp] theorem only_tick (i:Owner s):({i}:Board s).tick d = {i.tick d}:=by
  (refine (askSt (adB1 (adB1 (adB1 start s) d) i) _).use ?_;rintro ⟨⟨⟨_,s⟩,d⟩,i⟩);exact Finset.image_singleton ..
lemma tick_mono {D E:Board s} (l:D≤E):D.tick d≤E.tick d :=
  sup_eq_right.mp (by rw [← sup_tick,sup_eq_right.mpr l])
lemma tick_card:HFinset.card (D.tick d)≤HFinset.card D:=by
  (refine (askSt (adB1 (adB1 (adB1 start s) d) D) _).use ?_;rintro ⟨⟨⟨_,s⟩,d⟩,D⟩);exact Finset.card_image_le
end Board
end Engine
end EllipticRank
end NumberTheory
end OAI
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits NSA Op Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {S:NSA.Obj.{0}} [HIdx S] {K G:Type} [Field K] [Group G]
    {p q:IPred S} {f:Op S K G}
lemma Op.mask_mul_eq_of_coeff (h:∀ x y g,f.coeff x y g≠0→y∈p→x∈q) :
    mask q*(f*mask p)=f*mask p:=by
  apply ext;intro x y g
  rw [coeff_mask_mul,coeff_mul_mask]
  split
  · rfl
  rename_i hx
  split
  · rename_i hy
    exact (not_imp_comm.mp (fun hn=>h x y g hn hy) hx).symm
  rfl
variable {n:(fixed ℕ)} [Fits S n] [NumberField K] {C:Stage} {V:C.Obj}
    {act:Op S K G→((OAI.NumberTheory.RFS.Stage.Obj.Hom V V))} (h:SpecAction n act)
include h
namespace SpecAction
omit [Fits S n] in
lemma mask_le (hp:∀ x,x∈p→x∈q) :
    (act (mask p)).range≤(act (mask q)).range:=by
  have e:mask p=mask q*(mask p:Op S K G):=by
    rw [mask_mul]
    congr 1
    (revert hp;refine (askSt (adB1 (adB1 (adB1 start S) p) q) _).use ?_;rintro ⟨⟨⟨_,S⟩,p⟩,q⟩ hp)
    exact funext fun _=>(propext (and_iff_right_of_imp (hp _))).symm
  rw [e,h.mul (rat_mask _) (rat_mask _), ← Hom.map_top,Hom.mul_map]
  exact Hom.map_le_range ..
lemma map_mask (hf:f.Rat n)
    (hp:∀ x y g,f.coeff x y g≠0→y∈p→x∈q) :
    (act f).map (act (mask p)).range≤(act (mask q)).range:=by
  rw [← Hom.map_top, ← Hom.mul_map, ← h.mul hf (rat_mask _),
    ← mask_mul_eq_of_coeff hp,h.mul (rat_mask _) (hf.mul (rat_mask _)),Hom.mul_map]
  exact Hom.map_le_range ..
variable [C.Full] {ι κ:Type} [Fintype ι] [Fintype κ]
    {b:(Arr S (fixed ι))} {b':(Arr S (fixed κ))} {s:Set ι} {s':Set κ}
lemma blocks_mask_le (hp:∀ x:S,(pred (ad (ad (ad start S) b) x) (fun (ρ:(t:(l:(_:Unit)×Type)×(l.2→ι))×t.1.2)=>ρ.1.2 ρ.2∈s))→(pred (ad (ad (ad start S) b') x) (fun (ρ:(t:(l:(_:Unit)×Type)×(l.2→κ))×t.1.2)=>ρ.1.2 ρ.2∈s'))) :
    (h.blocks b).mask s≤(h.blocks b').mask s':=by
  rw [blocks_mask,blocks_mask]
  apply h.mask_le
  (revert hp;refine (askSt (adB1 (adB1 (adB1 start S) b) b') _).use ?_;rintro ⟨⟨⟨_,S⟩,b⟩,b'⟩ hp)
  exact hp
lemma map_blocks_mask (hf:f.Rat n)
    (hp:∀ x y g,f.coeff x y g≠0→(pred (ad (ad (ad start S) b) y) (fun (ρ:(t:(l:(_:Unit)×Type)×(l.2→ι))×t.1.2)=>ρ.1.2 ρ.2∈s))→(pred (ad (ad (ad start S) b') x) (fun (ρ:(t:(l:(_:Unit)×Type)×(l.2→κ))×t.1.2)=>ρ.1.2 ρ.2∈s'))) :
    (act f).map ((h.blocks b).mask s)≤(h.blocks b').mask s':=by
  rw [blocks_mask,blocks_mask]
  apply h.map_mask hf
  (revert hp;refine (askSt (adB1 (adB1 (adB1 (adB1 start S) f) b) b') _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,f⟩,b⟩,b'⟩ hp)
  exact hp
variable [FlagTheory.{1}] {a:ι→ℝ} {a':κ→ℝ}
lemma flag_le_shift {c:ℝ} (hp:∀ x:S,(pred (ad (ad (ad (ad start S) b) x) b') (fun (ρ:(z:(t:(l:(_:Unit)×Type)×(l.2→ι))×t.1.2)×(z.1.1.2→κ))=>a (ρ.1.1.2 ρ.1.2)≤a' (ρ.2 ρ.1.2)+c))) :
    (h.blocks b).flag a ≤ shift ((h.blocks b').flag a') c:=by
  apply le_iff_cut.mpr
  intro r
  rw [cut_shift,Blocks.cut_flag,Blocks.cut_flag]
  apply h.blocks_mask_le
  (revert hp;refine (askSt (adB1 (adB1 (adB1 start S) b) b') _).use ?_;rintro ⟨⟨⟨_,S⟩,b⟩,b'⟩ hp)
  intro x hx
  exact sub_le_iff_le_add.mpr (le_trans hx (hp x))
lemma stable_flag (hf:f.Rat n)
    (hp:∀ x y g,f.coeff x y g≠0→(pred (ad (ad (ad (ad start S) b) y) x) (fun (ρ:(z:(t:(l:(_:Unit)×Type)×(l.2→ι))×t.1.2)×z.1.1.2)=>a (ρ.1.1.2 ρ.1.2)≤a (ρ.1.1.2 ρ.2)))) (r:ℝ) :
    (act f).Stable (cut ((h.blocks b).flag a) r):=by
  rw [Blocks.cut_flag]
  apply h.map_blocks_mask hf
  intro x y g e hy
  have hxy:=hp x y g e
  revert hxy hy
  refine (askSt (adB1 (adB1 (adB1 (adB1 start S) b) y) x) _).use ?_
  rintro ⟨⟨⟨⟨_,S⟩,b⟩,y⟩,x⟩ hy hxy
  exact le_trans hy hxy
end SpecAction
omit h
lemma dist_le_of_shift {X:Type*} [Flags X] {x y:X} {c:ℝ} (hc:0≤c)
    (hx:x ≤ shift y c) (hy:y ≤ shift x c) :
    dist x y ≤ √(rate X)*c:=by
  have:x⊔y ≤ shift (x⊓y) c:=by
    rw [shift_inf]
    exact sup_le (le_inf (le_shift _ hc) hx) (le_inf hy (le_shift _ hc))
  rw [← Conjectures.Bsd.SeedC03.HeckeWeil.AR.dist_inf_sup]
  refine (dist_mono_left (inf_le_left.trans le_sup_left) this).trans_eq ?_
  rw [dist_comm,dist_to_shift,abs_of_nonneg hc]
end OAI.NumberTheory.RFS
end
noncomputable section
open NumberField
namespace OAI.NumberTheory.RFS.Arch.Paint
variable {D:Script} {M N:Paint D}
structure Ticket (M:Paint D) (q:Nat.Primes) (w a:ℝ) (f:D.R):Prop where
  rate:Rate M 0
  pure:f.Pure
  int:(D.pow q a*f).Integral
  error:Rate (M - wet D f) (-w)
  margin:0≤w
  depth:0≤a
lemma exists_ticket [IsTotallyComplex D.K] (q:Nat.Primes) {w:ℝ} (hw:0≤w)
    (h:Rate M 0):∃ f,Ticket M q w w f:=by
  obtain ⟨f,p,i,r⟩:=fill (wet D (D.pow q w)*M)
  refine ⟨_,h,(Op.pure_qpow D.n q (-w)).mul p, ?_, ?_,hw,hw⟩
  · rwa [Op.qpow_left_neg']
  · have:=(rate_pow D q (-w)).mul r
    rw [mul_sub, ← mul_assoc, ← wet_mul D (Op.pure_qpow ..) (Op.pure_qpow ..),
      Op.qpow_neg_mul,wet_one,one_mul, ← wet_mul D (Op.pure_qpow ..) p,add_zero] at this
    exact this
namespace Ticket
variable {q:Nat.Primes} {w a b:ℝ} {f g:D.R}
lemma wet_rate (h:Ticket M q w a f):Rate (wet D f) 0:=by
  simpa using h.rate.sub (h.error.mono (neg_nonpos.mpr h.margin))
lemma cost_of (h:Ticket M q w a f) (r:Rate (wet D f) b) (hn:0≤a+b) :
    (D.pow q a*f).Good D.n∧(D.pow q a*f).cost D.n≤a+b:=by
  refine Rate.good ((Op.pure_qpow ..).mul h.pure) h.int hn ?_
  rw [wet_mul D (Op.pure_qpow ..) h.pure]
  exact (rate_pow D q a).mul r
lemma cost (h:Ticket M q w a f) :
    (D.pow q a*f).Good D.n∧(D.pow q a*f).cost D.n≤a:=by
  simpa using h.cost_of h.wet_rate (by simpa using h.depth)
lemma cost_of_zero (h:Ticket 0 q w a f) (hle:w≤a) :
    (D.pow q a*f).cost D.n≤a - w :=
  (h.cost_of (by simpa using h.error.neg) (sub_nonneg.mpr hle)).2
lemma rat (h:Ticket M q w a f):f.Rat D.n:=by
  simpa only [Op.qpow_left_neg] using (Op.rat_qpow _ q (-a)).mul h.cost.1.rat
lemma pad (h:Ticket M q w a f) (hle:a≤b):Ticket M q w b f :=
  { h with
    depth:=h.depth.trans hle
    int:=by rw [← sub_add_cancel b a,Script.pow,Op.qpow_add,mul_assoc];exact (Op.integral_qpow _ q (sub_nonneg.mpr hle)).mul h.int }
lemma tiny (hw:0≤w) (ha:0≤a) (h:Rate M (-w)):Ticket M q w a 0 :=
  ⟨h.mono (neg_nonpos.mpr hw),Op.pure_zero,by simp,by simpa,hw,ha⟩
lemma add (h:Ticket M q w a f) (k:Ticket N q w a g):Ticket (M+N) q w a (f+g) :=
  ⟨h.rate.add k.rate,h.pure.add k.pure,by rw [mul_add];exact h.int.add k.int,
    by rw [wet_add,add_sub_add_comm];exact h.error.add k.error,h.margin,h.depth⟩
lemma neg (h:Ticket M q w a f):Ticket (-M) q w a (-f) :=
  ⟨h.rate.neg,h.pure.neg,by rw [mul_neg];exact h.int.neg,
    by rw [wet_neg, ← neg_sub'];exact h.error.neg,h.margin,h.depth⟩
lemma sub (h:Ticket M q w a f) (k:Ticket N q w a g):Ticket (M-N) q w a (f-g):=by
  rw [sub_eq_add_neg,sub_eq_add_neg];exact h.add k.neg
lemma mul (h:Ticket M q w a f) (k:Ticket N q w b g):Ticket (M*N) q w (a+b) (f*g):=by
  refine ⟨by simpa using h.rate.mul k.rate,h.pure.mul k.pure, ?_, ?_,
    h.margin,add_nonneg h.depth k.depth⟩
  · rw [Script.pow,Op.qpow_add,mul_assoc,(Op.qpow_commute ..).left_comm g, ← mul_assoc]
    exact h.int.mul k.int
  · rw [wet_mul D h.pure k.pure, ← sub_add_sub_cancel _ (wet D f*N), ← sub_mul, ← mul_sub]
    exact Rate.add (by simpa using h.error.mul k.rate) (by simpa using h.wet_rate.mul k.error)
lemma slow (hw:0≤w) (h:f.Good D.n) (hp:f.Pure) (hc:f.cost D.n≤a) :
    Ticket (wet D (D.pow q (-a)*f)) q w a (D.pow q (-a)*f):=by
  refine ⟨?_,(Op.pure_qpow ..).mul hp, ?_,by rw [sub_self];exact Rate.zero,hw,
    h.cost_nonneg.trans hc⟩
  · rw [wet_mul D (Op.pure_qpow ..) hp]
    simpa using (rate_pow D q (-a)).mul ((rate_of_good D h).mono hc)
  · rw [Op.qpow_left_neg'];exact h.integral
end Ticket
end OAI.NumberTheory.RFS.Arch.Paint
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
open OAI.NumberTheory.RankCircuits NSA NumberField
namespace OAI.NumberTheory.RFS.Arch.Paint
variable {D:Script} {M N:Paint D} {w ε:ℝ}
def Dust (M:Paint D) (w ε:ℝ):Prop :=
  ∃ A:Paint D,Thin A ε∧Rate (M-A) (-w)
lemma Thin.mul_left (t:Thin M ε) (A:Paint D):Thin (A*M) ε:=by
  intro v
  refine le_trans ?_ (t v)
  rw [Pi.mul_apply]
  apply (hnatCast_le (α:=ℝ)).mpr
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) (A v)) (M v)) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,cap3⟩;letI:=cap1);exact Matrix.rank_mul_le_right ..
lemma Thin.mul_right (t:Thin M ε) (A:Paint D):Thin (M*A) ε:=by
  intro v
  refine le_trans ?_ (t v)
  rw [Pi.mul_apply]
  apply (hnatCast_le (α:=ℝ)).mpr
  (refine (askSt (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) (M v)) (A v)) _).use ?_;rintro ⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,cap3⟩;letI:=cap1);exact Matrix.rank_mul_le_left ..
lemma Dust.mul_left (d:Dust M w ε) (r:Rate N 0):Dust (N*M) w ε:=by
  obtain ⟨A,t,e⟩:=d
  exact ⟨_,t.mul_left N,by simpa [mul_sub] using r.mul e⟩
lemma Dust.mul_right (d:Dust M w ε) (r:Rate N 0):Dust (M*N) w ε:=by
  obtain ⟨A,t,e⟩:=d
  exact ⟨_,t.mul_right N,by simpa [sub_mul] using e.mul r⟩
open Classical
variable {ι:Type} {S:Obj.{0}}
def blocked (b:(Arr S (fixed ι))) (r:ι→ι→Prop)
    (m:HMatrix S S ℂ):HMatrix S S ℂ :=
  (by refine (im (ad (ad (ad start S) b) m) _).pick ?_;exact (fun ρ=>DFunLike.coe Matrix.of fun i j=>if r (ρ.1.2 i) (ρ.1.2 j) then 0 else ρ.2 i j))
lemma Lip.blocked {m:HMatrix S S ℂ} {x:(fixed ℝ)} (h:Lip m x)
    (b:(Arr S (fixed ι))) (r:ι→ι→Prop):Lip (Paint.blocked b r m) x:=by
  (revert h;refine (askSt (adB1 (adB1 (adB1 (adB1 start S) m) x) b) _).use ?_;rintro ⟨⟨⟨⟨_,S⟩,m⟩,x⟩,b⟩ h)
  intro i j
  simp only [Matrix.of_apply]
  split
  · simp [Real.exp_nonneg]
  · exact h ..
variable (b:(Arr D.S (fixed ι))) (r:InfinitePlace D.K→ι→ι→Prop)
def off (M:Paint D):Paint D:=fun v=>blocked b (r v) (M v)
lemma Rate.off {c:ℝ} (h:Rate M c):Rate (Paint.off b r M) c:=by
  intro v
  obtain ⟨x,hx,e⟩:=h v
  exact ⟨x,hx.blocked ..,e⟩
def Sharp (M:Paint D) (w ε:ℝ):Prop :=
  Dust (off b r M) w ε
variable {b r}
lemma Sharp.mask_left (h:Sharp b r M w ε) (p:IPred D.S) :
    Sharp b r (wet D (Op.mask p)*M) w ε:=by
  unfold Sharp
  convert Dust.mul_left h (rate_mask D p) using 1
  funext v
  unfold off
  rw [Pi.mul_apply,Pi.mul_apply, ← veil_eq]
  (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) b) (idxFin (I:=D.S))) (idxDec (I:=D.S))) p) (M v)) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,b⟩,cap2⟩,cap3⟩,p⟩,cap5⟩;letI:=cap2;letI:=cap3)
  ext i j
  simp
lemma Sharp.mask_right (h:Sharp b r M w ε) (p:IPred D.S) :
    Sharp b r (M*wet D (Op.mask p)) w ε:=by
  unfold Sharp
  convert Dust.mul_right h (rate_mask D p) using 1
  funext v
  unfold off
  rw [Pi.mul_apply,Pi.mul_apply, ← veil_eq]
  (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) b) (idxFin (I:=D.S))) (M v)) (idxDec (I:=D.S))) p) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,b⟩,cap2⟩,cap3⟩,cap4⟩,p⟩;letI:=cap2;letI:=cap4)
  ext i j
  simp
  split_ifs <;> rfl
lemma Sharp.shrink (h:Sharp b r M w ε) (q:Nat.Primes) {a:ℝ} (ha:0≤a) :
    Sharp b r (wet D (D.pow q (-a))*M) w ε:=by
  unfold Sharp
  convert Dust.mul_left h ((rate_pow D q (-a)).mono (neg_nonpos.mpr ha)) using 1
  unfold Script.pow Op.qpow
  funext v
  unfold off
  rw [Pi.mul_apply,Pi.mul_apply]
  unfold wet
  (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) b) (idxFin (I:=D.S))) (idxDec (I:=D.S))) (qScalar D.n q (-a))) (M v)) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,cap0⟩,b⟩,cap2⟩,cap3⟩,cap4⟩,cap5⟩;letI:=cap2;letI:=cap3)
  ext i j
  simp
lemma hit_off {v:InfinitePlace D.K} {i j:ι} (h:¬ r v i j) (M:Paint D) :
    (wet D (Op.block b i)*(M - off b r M)*wet D (Op.block b j)) v=0:=by
  rw [Pi.mul_apply,Pi.mul_apply,Pi.sub_apply,Op.block,Op.block, ← veil_eq, ← veil_eq]
  unfold off
  (refine (askSt (adB1 (adB1 (adB1 (adB1 (adB1 start D.S) (idxFin (I:=D.S))) (idxDec (I:=D.S))) b) (M v)) _).use ?_;rintro ⟨⟨⟨⟨⟨_,cap0⟩,cap1⟩,cap2⟩,b⟩,cap4⟩;letI:=cap1;letI:=cap2)
  have aux {T:Type} [Fintype T] [DecidableEq T] (b:T→ι) (m:Matrix T T ℂ) :
      Matrix.diagonal (fun k=>if b k=i then (1:ℂ) else 0) *
        (m - Matrix.of (fun k l=>if r v (b k) (b l) then 0 else m k l)) *
        Matrix.diagonal (fun k=>if b k=j then (1:ℂ) else 0)=0:=by
    ext x y
    by_cases hx:b x=i <;> by_cases hy:b y=j <;> simp [hx,hy,h]
  exact aux b cap4
end OAI.NumberTheory.RFS.Arch.Paint
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace Script
variable (D:Script)
def gates:(D.Br→Gate) →* D.Bop where
  toFun g σ:=Op.gate (g σ)
  map_one':=funext fun _=>Op.gate_one
  map_mul' _ _:=funext fun _=>Op.gate_mul _ _
lemma good_gates (g):(D.gates g).Good:=fun _=>Op.good_gate _
lemma rat_gates (g):(D.gates g).Rat:=(D.good_gates g).rat
end Script
namespace BAction
variable {D:Script} {C:Stage} {V:C.Obj} (P:BAction D V)
lemma act_gates_mul (g h) :
    P.act (D.gates (g*h))=P.act (D.gates g)*P.act (D.gates h):=by
  rw [map_mul,P.act_mul (D.rat_gates _) (D.rat_gates _)]
lemma gates_bijective (g):Function.Bijective (P.act (D.gates g)) :=
  Hom.bijective_action (fun g=>P.act (D.gates g)) (by simp [P.act_one]) P.act_gates_mul g
lemma vert_gate_bijective (g):Function.Bijective (P.vert (Op.gate g)) :=
  P.gates_bijective (fun _=>g)
variable [C.Full] [FlagTheory.{1}]
def route (g:D.Br→Gate):F V.Cut→F V.Cut :=
  warp (P.act (D.gates g))
lemma cut_route (g x t) :
    cut (P.route g x) t=(P.act (D.gates g)).map (cut x t) :=
  cut_warp (P.gates_bijective _) x t
@[simp] theorem route_one (x):P.route 1 x=x:=by simp [route,P.act_one]
lemma route_mul (g h x):P.route (g*h) x=P.route g (P.route h x):=by
  rw [route,P.act_gates_mul,
    warp_mul (P.gates_bijective _) (P.gates_bijective _)]
  rfl
@[simp] theorem dist_route (g x y):dist (P.route g x) (P.route g y)=dist x y :=
  dist_warp ..
@[simp] theorem pair_route (g x y):pair (P.route g x) (P.route g y)=pair x y :=
  pair_warp ..
lemma route_cadd (g x y) :
    P.route g (cadd x y)=cadd (P.route g x) (P.route g y) :=
  warp_cadd ..
lemma route_clip (g x a b) :
    P.route g (clip x a b)=clip (P.route g x) a b :=
  warp_clip ..
end BAction
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Stamp
def err (s:Stamp) (q:Nat.Primes):ℝ:=s.t*Real.log q.val/s.a
def lo (s:Stamp) (q:Nat.Primes) (d:ℝ):ℝ :=
  min (d/s.a) (d/s.b) - s.err q
def ram (s:Stamp) (D:OAI.NumberTheory.RFS.Script) (q:Nat.Primes):ℝ :=
  6*s.t*OAI.NumberTheory.RankCircuits.diffLog D.K q/s.a
end OAI.NumberTheory.RankCircuits.Square.Stamp
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
structure Board (D:Script) (W:WC D.wt) (s:Stamp) extends toFace:W.Face,BAction D toFace.obj where
  coat (w:ℝ):W.Coat toFace
  enf (u:FinPlace D.K):(loc u).Lat
  enf_fin:∀ᶠ u in Filter.cofinite,enf u=base u
  hot (u:FinPlace D.K):D.Bop→(loc u).Hom (loc u)
  sync {T:D.Bop}:T.Rat → ∀ w w' u,
    ((coat w).bundle).Sync (coat w').bundle (act T) u (hot u T)
  pow_pos (u) {d}:0≤d→(hot u (D.lift (D.pow u.1 d))).Sends (base u) (base u)
  pow_lo (u) (d):(hot u (D.lift (D.pow u.1 d))).Sends (base u) ((base u).down (s.lo u.1 d))
variable {D:Script} {W:WC D.wt} [W.Sound] {s:Stamp}
namespace Board
variable (P:Board D W s)
abbrev can (w:ℝ):W.Bundle:=(P.coat w).bundle
abbrev sep (w:ℝ):W.Bundle:=(P.can w).modify P.enf P.enf_fin
abbrev power (u:FinPlace D.K) (d:ℝ):(P.loc u).Hom (P.loc u) :=
  P.hot u (D.lift (D.pow u.1 d))
lemma hot_one (u):P.hot u 1=1:=by
  apply (P.sync D.rat_one 0 0 u).unique
  rw [P.act_one]
  exact ((P.can 0).spec_id u).sync
lemma hot_mul {T U:D.Bop} (h:T.Rat) (k:U.Rat) (u) :
    P.hot u (T*U)=P.hot u T*P.hot u U:=by
  apply (P.sync (h.mul k) 0 0 u).unique
  rw [P.act_mul h k]
  exact (P.sync h 0 0 u).comp (P.sync k 0 0 u)
def flow (u):(P.loc u).Flow where
  act:=P.power u
  zero:=by simp [power,D.pow_zero,P.hot_one]
  add x y:=by
    rw [power,D.pow_add,map_mul]
    exact P.hot_mul (D.rat_lift (D.rat_pow ..)) (D.rat_lift (D.rat_pow ..)) _
  pos:=⟨_,fun _=>P.pow_pos u⟩
def rate (u:FinPlace D.K) (X:P.obj.Cut):ℝ :=
  (P.flow u).response (P.red u X)
structure Cal (X:P.obj.Cut):Prop where
  stable:P.Stable X
  eq (u):P.rate u X=s.rate*len X
end Board
structure Plate (D:Script) (W:WC D.wt) [W.Sound] (s:Stamp) extends Board D W s where
  calibrated:toBoard.Cal ⊤
  fee_id (w w':ℝ) :
    (toBoard.can w).Fee (toBoard.can w') toBoard.obj.id
      (max (w - w') 0*(s.rate*toBoard.obj.vol))
  fee_pow (q) (w w' d:ℝ) (hd:0≤d) (hw:w+d≤w') :
    (toBoard.can w).Fee (toBoard.can w') (toBoard.vert (D.pow q d)) 0
  pow_other (u) {q} (hq:q≠u.1) (d) :
    (hot u (D.lift (D.pow q d))).Sends (base u) (base u)
  le_enf (u):base u≤enf u
  ram (u):(enf u).down (s.ram D u.1)≤base u
namespace Plate
variable (P:Plate D W s)
structure Full:Prop where
  rank_vert {T:D.R}:T.Pure→T.Rat D.n →
    len (P.vert T).range=P.obj.vol*T.rank
  integral {T:D.R} (h:T.Good D.n) (w w':ℝ) (hc:w+T.cost D.n≤w') :
    (P.can w).Fee (P.can w') (P.vert T) 0
  integral_pr (σ:D.Br) (w:ℝ) :
    (P.sep w).Fee (P.sep w) (P.pr {σ}) 0
  enf_maps {T:D.Bop}:T.Rat → ∀ u,T.IntegralAt u.2 →
    (P.hot u T).Sends (P.enf u) (P.enf u)
  base_maps {T:D.Bop}:T.Rat → ∀ u,T.IntegralAt u.2→T.BlockConst u.2 →
    (P.hot u T).Sends (P.base u) (P.base u)
end Plate
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.BAction
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj OAI.NumberTheory.RankCircuits NSA
variable {D:Script} {C:Stage} {V:C.Obj} (P:BAction D V)
variable {ι:Type} (b:(Arr D.S (fixed ι)))
abbrev block (i:ι):(OAI.NumberTheory.RFS.Stage.Obj.Hom V V):=P.vert (Op.block b i)
lemma block_ortho:Ortho (P.block b) where
  sq i:=by
    unfold block
    rw [← P.vert_mul (Op.rat_block ..) (Op.rat_block ..),Op.block_idem]
  mul {i j} h:=by
    classical
    unfold block
    rw [← P.vert_mul (Op.rat_block ..) (Op.rat_block ..),Op.block_mul,ite_eq_right h,P.vert_zero]
lemma sum_block [Fintype ι] : ∑ i,P.block b i=1:=by
  unfold block vert
  rw [← P.act_sum _ (fun i _=>D.rat_lift (Op.rat_block ..)),
    ← map_sum,Op.sum_block,map_one,act_one]
end OAI.NumberTheory.RFS.BAction
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {ι:Type} (b:(Arr S (fixed ι)))
lemma rank_blocks (s:Finset ι) :
    (blocks b ↑s:Op S K G).rank = ∑ i∈s,(block b i:Op S K G).rank:=by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty,Finset.sum_empty]
    have h:blocks b ∅ * (blocks b ∅ : Op S K G)=0:=by simp
    have:=mask_rank_add _ _ h
    change (blocks b ∅ + (blocks b ∅ : Op S K G)).rank=(blocks b ∅ : Op S K G).rank +
      (blocks b ∅ : Op S K G).rank at this
    simpa using this
  | @insert i s h ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      blocks_union _ (by simpa),blocks_singleton,Finset.sum_insert h, ← ih]
    have hp:block b i*(blocks b ↑s:Op S K G)=0:=by
      rw [block_mul_blocks,ite_eq_right (by simpa)]
    exact mask_rank_add _ _ hp
lemma sum_rank_block [Fintype ι] [Nonempty S] :
    ∑ i,(block b i:Op S K G).rank=1:=by
  rw [← rank_blocks,Finset.coe_univ,blocks_univ,rank_one]
end OAI.NumberTheory.RFS.Op
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Pin21
namespace OAI.NumberTheory.RFS
open Stage Obj OAI.NumberTheory.RankCircuits NSA Function
variable {D:Script}
lemma Gauge.OK.bijective {C:Stage} {V:C.Obj} (P:BAction D V)
    {g:Gauge D} (ok:g.OK):Bijective (P.act (g.G 0)):=by
  apply Hom.bijective_of_comp (g:=P.act g.B)
  · exact ((P.act_mul ok.Bgood.rat (ok.Ggood 0).rat).symm.trans
      (congrArg P.act ok.BG)).trans P.act_one
  · exact ((P.act_mul (ok.Ggood 0).rat ok.Bgood.rat).symm.trans
      (congrArg P.act ok.GB)).trans P.act_one
lemma Gauge.triangular (g:Gauge D) (σ:D.Br) {x y:D.S} {t}
    (h:(g.G 0 σ).coeff x y t≠0) :
    hval (g.port y)≤hval (g.port x):=by
  unfold G at h
  have a:=Op.coeff_ne_of_inflate h
  rw [Gmat,Op.coeff_ofMatrix] at a
  split at a
  · generalize g.port x=i at a ⊢
    generalize g.port y=j at a ⊢
    (revert a;refine (askSt (adB1 (adB1 (adB1 start g.J) i) j) _).use ?_;rintro ⟨⟨⟨_,cap0⟩,i⟩,j⟩ a)
    by_contra! e
    simp [rows,Nat.choose_eq_zero_of_lt e] at a
  · contradiction
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Script.Bop
open OAI.NumberTheory.RankCircuits
lemma Local.crt {D:Script} {q:Nat.Primes} {u:FinEmb D.K q} {A:D.Bop} {d:ℝ}
    (h:A.Local u) (hd:0≤d) :
    ∃ B:D.Bop,B.Good∧(A - B).DivAt u d ∧
      (∀ H,A.Safe H→B.Safe H) ∧
      (A.BlockConst u→B.BlockConst u):=by
  classical
  let goal (X:D.R) (v:VPlace D.K q) (Y:D.R) :=
    Y.Good D.n∧(X - Y).DivAt D.n v.rep d∧Y.Like X
  let y X v:=Classical.epsilon (goal X v)
  let p σ:=VPlace.mk (D.emb u σ)
  let B:D.Bop:=fun σ=>y (A σ) (p σ)
  have hp (σ):VPlace.mk (p σ).rep=VPlace.mk (D.emb u σ):=VPlace.mk_rep _
  have hb (σ):goal (A σ) (p σ) (B σ):=by
    apply Classical.epsilon_spec
    obtain ⟨Y,hY,hG,_,hD,_⟩:=(h σ).crt D.n hd
    exact ⟨Y,hG,hD.congr (hp σ).symm,hY⟩
  refine ⟨B,fun σ=>(hb σ).1,fun σ=>(hb σ).2.1.congr (hp σ),
    fun H hh σ=>(hb σ).2.2.supported (hh σ), ?_⟩
  intro ha σ τ k
  exact congrArg₂ y (ha σ τ k) k.proximity
lemma Local.approx {D:Script} {q:Nat.Primes} {u:FinEmb D.K q} {A:D.Bop} {d:ℝ}
    (h:A.Local u) {H} (k:A.Safe H) (hd:0≤d) :
    ∃ B:D.Bop,B.Valid u H∧(A - B).DivAt u d ∧
      (A.BlockConst u→B.BlockConst u):=by
  obtain ⟨B,hG,hD,hS,hB⟩:=h.crt hd
  exact ⟨B,hG.valid (hS _ k) _,hD,hB⟩
end OAI.NumberTheory.RFS.Script.Bop
end
noncomputable section
namespace OAI.NumberTheory.RFS.Op
open OAI.NumberTheory.RankCircuits NSA Growth
variable {S:NSA.Obj.{0}} {K G:Type} [Field K] [Group G] [HIdx S]
variable {A B:Op S K G}
variable [NumberField K] [Nonempty S] {n:(fixed ℕ)} [Fits S n]
variable {p q:Nat.Primes} {d e:ℝ}
private lemma split_aux {Z Y:Op S K G}
    (h:A.Good n) (hd:0≤d) (he:0≤e) (hc:A.cost n≤d+e)
    (zs:Z.Scalar) (ys:Y.Scalar) (zg:Z.Good n) (zc:Z.cost n≤e)
    (yi:∀ v:FinEmb K p,Y.IntegralAt v) (inv:Z*Y=1) :
    ∃ B C:Op S K G,A=Z*B+qpow n p d*C∧B.Good n∧C.Good n ∧
      B.cost n≤d∧C.cost n≤e∧B.Like A∧C.Like A:=by
  obtain ⟨B,bl,bg,bc,bv⟩:=crt (p:=p) (A:=Y*A)
    (fun v=>⟨ys.pure.supp.mul h.supp,(yi v).mul (h.integralAt v)⟩) n hd
  have hv (v:FinEmb K p):(A - Z*B).DivAt n v d:=by
    have:=(bv v).mul_left (zg.integralAt v)
    rwa [mul_sub, ←mul_assoc,inv,one_mul] at this
  have hb:(A - Z*B).cost n≤d+e :=
    (h.cost_sub_le (zg.mul bg)).trans (max_le hc ((zg.cost_mul_le bg).trans (by linarith)))
  obtain ⟨cg,cc⟩:=(h.sub (zg.mul bg)).div_cost hv he hb
  have b:=bl.trans ((Like.refl A).scalar_mul ys)
  exact ⟨B,_,by rw [qpow_left_neg',add_sub_cancel],bg,cg,bc,cc,b,
    ((Like.refl A).sub (b.scalar_mul zs)).scalar_mul (scalar_qpow ..)⟩
lemma Good.split (h:A.Good n) (hp:p≠q) (hd:0≤d) (he:0≤e)
    (hc:A.cost n≤d+e) :
    ∃ B C:Op S K G,A=qpow n q e*B+qpow n p d*C∧B.Good n∧C.Good n ∧
      B.cost n≤d∧C.cost n≤e∧B.Like A∧C.Like A :=
  split_aux h hd he hc (scalar_qpow ..) (scalar_qpow ..) (good_qpow n q he)
    (cost_qpow n q he).le (fun v=>integralAt_qpow_other n q _ v hp.symm) (qpow_mul_neg ..)
lemma Good.radix (h:A.Good n) (p:Nat.Primes) (hd:0≤d) (he:0≤e)
    (hc:A.cost n≤d+e) :
    ∃ B C:Op S K G,A=B+qpow n p d*C∧B.Good n∧C.Good n ∧
      B.cost n≤d∧C.cost n≤e∧B.Like A∧C.Like A:=by
  simpa only [one_mul] using split_aux (p:=p) h hd he hc scalar_one' scalar_one'
    good_one (by simpa) (fun _=>integralAt_one) (one_mul _)
end OAI.NumberTheory.RFS.Op
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Stamp
variable (s:Stamp) (q:Nat.Primes)
lemma lo_pos {d} (hd:0≤d):s.lo q d=d/s.b - s.err q :=
  congrArg (· - s.err q) (min_eq_right (div_le_div_of_nonneg_left hd s.pos s.lt.le))
lemma lo_neg {d} (hd:0≤d):s.lo q (-d) = -(d/s.a) - s.err q:=by
  rw [lo,neg_div,neg_div,min_eq_left]
  exact neg_le_neg (div_le_div_of_nonneg_left hd s.pos s.lt.le)
lemma err_nonneg:0 ≤ s.err q :=
  div_nonneg (mul_nonneg s.t_pos.le (Real.log_nonneg (by exact_mod_cast q.prop.one_le))) s.pos.le
lemma lo_mono:Monotone (s.lo q) :=
  fun _ _ h=>sub_le_sub_right
    (min_le_min (div_le_div_of_nonneg_right h s.pos.le) (div_le_div_of_nonneg_right h s.pos'.le)) _
end OAI.NumberTheory.RankCircuits.Square.Stamp
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
namespace Board
variable (P:Board D W s) {X Y:P.obj.Cut} (u:FinPlace D.K)
@[simp] theorem red_bot:P.red u ⊥ = ⊥ := (P.can 0).red_bot _
@[simp] theorem red_top:P.red u ⊤ = ⊤ := (P.can 0).red_top _
@[simp] theorem rank_red (X):(P.red u X).rank=len X:=(P.can 0).rank_red ..
variable {T U:D.Bop}
lemma hot_add (h:T.Rat) (k:U.Rat):P.hot u (T+U)=P.hot u T+P.hot u U:=by
  apply (P.sync (h.add k) 0 0 u).unique
  rw [P.act_add h k]
  exact (P.sync h 0 0 u).add (P.sync k 0 0 u)
@[simp] theorem hot_zero:P.hot u 0=0:=by
  simpa using (P.hot_add u D.rat_zero D.rat_zero).symm
lemma hot_neg (h:T.Rat):P.hot u (-T) = -P.hot u T:=by
  rw [eq_neg_iff_add_eq_zero, ← P.hot_add u h.neg h,neg_add_cancel,P.hot_zero]
lemma hot_sub (h:T.Rat) (k:U.Rat) :
    P.hot u (T-U)=P.hot u T - P.hot u U:=by
  rw [sub_eq_add_neg,P.hot_add u h k.neg,P.hot_neg u k,sub_eq_add_neg]
lemma hot_sum {ι:Type*} (s:Finset ι) {f:ι→D.Bop} (h:∀ i∈s,(f i).Rat) :
    P.hot u (∑ i∈s,f i) = ∑ i∈s,P.hot u (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    simp only [Finset.forall_mem_insert] at h
    rw [P.hot_add u h.1 (.sum _ h.2),ih h.2]
lemma hot_commute (h:T.Rat) (k:U.Rat) (e:Commute T U) :
    Commute (P.hot u T) (P.hot u U):=by
  unfold Commute SemiconjBy
  rw [← P.hot_mul h k, ← P.hot_mul k h,e.eq]
lemma hot_commute_power (h:T.Rat) (d) :
    Commute (P.hot u T) (P.power u d) :=
  P.hot_commute u h (D.rat_lift (D.rat_pow ..))
    ((D.scalar_lift (D.scalar_pow ..)).commute _).symm
lemma carries (h:T.Rat) (hle:(P.act T).map X≤Y) :
    (P.hot u T).Carries (P.red u X) (P.red u Y) :=
  (P.sync h 0 0 u).carries hle
lemma sync_id (w w') :
    (P.can w).Sync (P.can w') P.obj.id u (P.loc u).id:=by
  have h:=P.sync D.rat_one w w' u
  rw [P.act_one,P.hot_one] at h
  exact h
omit [W.Sound] in
lemma sync_power (w w' d) :
    (P.can w).Sync (P.can w') (P.vert (D.pow u.1 d)) u (P.power u d) :=
  P.sync (D.rat_lift (D.rat_pow ..)) w w' u
@[simp] theorem power_zero:P.power u 0=1:=(P.flow u).zero
lemma stable_red (h:P.Stable X):(P.flow u).Stable (P.red u X) :=
  fun x=>(P.sync_power u 0 0 x).carries (h _ x)
abbrev shift:ℝ→(P.loc u).Lat→(P.loc u).Lat:=(P.flow u).shift
lemma shift_le {d L K}:P.shift u d L≤K↔(P.power u d).Sends L K :=
  (P.flow u).shift_le
lemma sends_shift (d L):(P.power u d).Sends L (P.shift u d L):=(P.flow u).sends_shift ..
@[simp] theorem power_mem_shift (d L x) :
    P.power u d x∈P.shift u d L↔x∈L :=
  (P.flow u).act_mem_shift ..
lemma mem_shift (d L x) :
    x∈P.shift u d L↔P.power u (-d) x∈L:=Iff.rfl
@[simp] theorem shift_zero (L):P.shift u 0 L=L:=(P.flow u).shift_zero L
lemma shift_add (d e L):P.shift u (d+e) L=P.shift u d (P.shift u e L) :=
  (P.flow u).shift_add ..
lemma shift_down (d) (L:(P.loc u).Lat) (t) :
    P.shift u d (L.down t)=(P.shift u d L).down t :=
  (P.flow u).shift_down ..
lemma shift_mono (d):Monotone (P.shift u d):=fun _ _ h _ hx=>h hx
lemma shift_pos {d} (hd:0≤d) :
    P.shift u d (P.base u)≤P.base u:=(P.shift_le u).mpr (P.pow_pos u hd)
lemma shift_lo (d) :
    P.shift u d (P.base u)≤(P.base u).down (s.lo u.1 d) :=
  (P.shift_le u).mpr (P.pow_lo u d)
lemma shift_hi (d) :
    (P.base u).down (-s.lo u.1 (-d))≤P.shift u d (P.base u):=by
  have h:=P.shift_mono u d (P.shift_lo u (-d))
  rw [← P.shift_add,add_neg_cancel,P.shift_zero,P.shift_down] at h
  simpa [Lat.down_down] using Lat.down_mono (-s.lo u.1 (-d)) h
lemma idx_shift (h:P.Stable X) (d L) :
    (P.red u X).idx L (P.shift u d L)=P.rate u X*d :=
  (P.flow u).idx_shift (P.stable_red u h) d L
lemma idx_shift_one (h:P.Stable X) (L) :
    (P.red u X).idx L (P.shift u 1 L)=P.rate u X:=by rw [P.idx_shift u h,mul_one]
@[simp] theorem rate_bot:P.rate u ⊥ = 0:=by simp [rate,Flow.response]
lemma cal_bot:P.Cal ⊥ := ⟨P.stable_bot,by simp⟩
private lemma slope_test {a b:ℝ} (c:ℝ)
    (h:∀ t,0≤t→a*t - c≤b*t):a≤b:=by
  by_contra! hn
  obtain ⟨t,ht⟩:=exists_gt (max (c/(a-b)) 0)
  obtain ⟨h₁,h₂⟩:=max_lt_iff.mp ht
  linarith [(div_lt_iff₀ (by linarith:0<a-b)).mp h₁,h t h₂.le]
lemma rate_sub_bounds (hle:X≤Y) (hx:P.Stable X) (hy:P.Stable Y) :
    (len Y - len X)/s.b≤P.rate u Y - P.rate u X ∧
    P.rate u Y - P.rate u X≤(len Y - len X)/s.a:=by
  have aux (d:ℝ) :
      (len Y - len X)*s.lo u.1 d≤(P.rate u Y - P.rate u X)*d:=by
    have e:=Sub.idx_mono (P.red_mono u hle) (P.shift_lo u d)
    rw [← (P.red u X).idx_add _ (P.base u),
        ← (P.red u Y).idx_add _ (P.base u),
        (P.red u X).idx_comm (Lat.down ..) (P.base u),
        (P.red u Y).idx_comm (Lat.down ..) (P.base u),
        Sub.idx_down,Sub.idx_down,P.idx_shift u hx,P.idx_shift u hy,
        P.rank_red,P.rank_red] at e
    linarith
  constructor <;> refine slope_test ((len Y - len X)*s.err u.1) (fun d hd => ?_)
  · specialize aux d
    rw [s.lo_pos _ hd] at aux
    exact le_trans (le_of_eq (by ring)) aux
  · specialize aux (-d)
    rw [s.lo_neg _ hd] at aux
    simp only [div_eq_mul_inv] at aux ⊢
    linarith
lemma rate_bounds (hx:P.Stable X) :
    len X/s.b≤P.rate u X∧P.rate u X≤len X/s.a:=by
  simpa using P.rate_sub_bounds u bot_le P.stable_bot hx
lemma rate_mono (hle:X≤Y) (hx:P.Stable X) (hy:P.Stable Y) :
    P.rate u X≤P.rate u Y :=
  sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr (len_mono hle)) s.pos'.le).trans
    (P.rate_sub_bounds u hle hx hy).1)
lemma rate_nonneg (hx:P.Stable X):0≤P.rate u X:=by
  simpa using P.rate_mono u bot_le P.stable_bot hx
lemma continuous_rate:Continuous (P.rate u) :=
  (P.can 0).continuous_idx_red ..
lemma closed_cal:IsClosed {X | P.Cal X}:=by
  have eq:{X | P.Cal X} =
      {X | P.Stable X} ∩ ⋂ u, {X | P.rate u X=s.rate*len X}:=by
    ext X
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h=>⟨h.stable,h.eq⟩,fun h=>⟨h.1,h.2⟩⟩
  rw [eq]
  exact P.closed_stable.inter (isClosed_iInter fun u =>
    isClosed_eq (P.continuous_rate u) (continuous_const.mul continuous_len))
end Board
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
structure Cabinet (D:Script) where
  W:WC D.wt
  [sound:W.Sound]
  menu:Menu
  slot (s:menu):Plate D W s.val
  full (s):(slot s).Full
  V (w:ℝ):W.Bundle
  neutral (w):(V w).Semistable
  ev (s) (w):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((V w).obj) ((slot s).obj))
  ev_integral (s w):(V w).Fee ((slot s).can w) (ev s w) 0
  surj (s):∃ w,Function.Surjective (ev s w)
  inj (s) {w}:w ≤ s.val.width→Function.Injective (ev s w)
  send (T:D.R) (w w'):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((V w).obj) ((V w').obj))
  send_integral {T:D.R}:T.Good D.n → ∀ {w w'},w+T.cost D.n≤w' →
    (V w).Fee (V w') (send T w w') 0
  ev_send (s) {T:D.R}:T.Good D.n → ∀ {w w'},w+T.cost D.n≤w' →
    (ev s w').comp (send T w w')=((slot s).vert T).comp (ev s w)
  radix (q) {d w w'}:0≤d→0≤w→w'=d+w →
    (send 1 d w').range⊓(send (D.pow q d) w w').range = ⊥
  res (s t):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((slot s).obj) ((slot t).obj))
  rhot (s t) (u):((slot s).loc u).Hom ((slot t).loc u)
  res_ev {s t:menu}:t.val.Thin s.val → ∀ w,(res s t).comp (ev s w)=ev t w
  res_act {s t:menu}:t.val.Thin s.val → ∀ {T:D.Bop},T.Rat →
    (res s t).comp ((slot s).act T)=((slot t).act T).comp (res s t)
  rsync {s t:menu}:t.val.Thin s.val → ∀ w w' u,
    ((slot s).can w).Sync ((slot t).can w') (res s t) u (rhot s t u)
  rhot_base {s t:menu}:t.val.Thin s.val → ∀ u,
    (rhot s t u).Sends ((slot s).base u) ((slot t).base u)
  rhot_enf {s t:menu}:t.val.Thin s.val → ∀ u,
    (rhot s t u).Sends ((slot s).enf u) ((slot t).enf u)
instance rinsta6d8eda7:rankInstanceType (@Cabinet.sound) := @Cabinet.sound
structure Square (D:Script) extends Cabinet D where
  V_vol (w):(V w).obj.vol=max w 0
  slot_vol (s:menu):(slot s).obj.vol=s.val.width
namespace Cabinet
variable {D:Script} (C:Cabinet D)
def long (n:ℕ):C.menu:=⟨Stamp.long n,C.menu.reserved n⟩
@[simp] theorem long_width (n:ℕ):(C.long n).val.width=n+1 :=
  Stamp.long_width n
end Cabinet
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Fee
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj OAI.NumberTheory.RankCircuits NSA
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script}
lemma OkMat.good {A:D.Bop} (h:OkMat D A):A.Good:=fun σ=>(h σ).1
lemma OkMat.rat {A:D.Bop} (h:OkMat D A):A.Rat:=h.good.rat
lemma OkMat.pure {A:D.Bop} (h:OkMat D A):A.Pure:=fun σ=>(h σ).2
namespace Probe
variable {C:Stage} {V:C.Obj} (p:Probe D) (P:BAction D V)
lemma comp_BA:P.act p.B*P.act p.A=1:=by
  rw [← P.act_mul p.okB.rat p.okA.rat,p.inv₁,P.act_one]
lemma comp_AB:P.act p.A*P.act p.B=1:=by
  rw [← P.act_mul p.okA.rat p.okB.rat,p.inv₂,P.act_one]
lemma bijective_A:Function.Bijective (P.act p.A):=by
  refine Function.bijective_iff_has_inverse.mpr ⟨P.act p.B, ?_, ?_⟩
  · intro x;rw [← Hom.mul_apply,p.comp_BA,Hom.one_apply]
  · intro x;rw [← Hom.mul_apply,p.comp_AB,Hom.one_apply]
end Probe
def Available (M:Menu) (s:Stamp) (t:Option Stamp):Prop :=
  ∀ v,t=some v→v∈M∧v.Thin s
open Classical in
def request (M:Menu) (s:Stamp):Option Stamp→Option M
  | none=>none
  | some t=>if h:t∈M∧t.Thin s then some ⟨t,h.1⟩ else none
variable {M:Menu} {s:Stamp}
lemma request_spec {t v} (h:request M s t=some v) :
    t=some v.val∧v.val.Thin s:=by
  cases t with
  | none=>cases h
  | some _ =>
    rw [request] at h
    split at h
    · rename_i hv
      cases h
      exact ⟨rfl,hv.2⟩
    · cases h
@[simp] theorem request_none (M:Menu) (s:Stamp):request M s none=none:=rfl
lemma request_some {t:M} (h:t.val.Thin s) :
    request M s (some t.val)=some t:=by
  rw [request,dite_eq_left ⟨t.prop,h⟩]
def keep (M:Menu) (s:Stamp) (t:Option Stamp):ℝ :=
  (request M s t).elim 1 (fun v=>1 - v.val.width/s.width)
lemma keep_le_one (M:Menu) (s:Stamp) (t):keep M s t≤1:=by
  unfold keep
  cases request M s t with
  | none=>exact le_rfl
  | some v=>exact sub_le_self _ (div_pos v.val.width_pos s.width_pos).le
def Probe.keep (p:Probe D) (M:Menu) (s:Stamp):ℝ :=
  ∑ i,(Op.block p.block i:D.R).rank*Fee.keep M s (p.thinner i)
lemma Probe.keep_le_one (p:Probe D) (M:Menu) (s:Stamp):p.keep M s≤1:=by
  rw [← Op.sum_rank_block (K:=D.K) (G:=Gate) p.block]
  exact Finset.sum_le_sum (fun _ _=>mul_le_of_le_one_right (Op.rank_nonneg _) (Fee.keep_le_one ..))
end OAI.NumberTheory.RFS.Fee
end
noncomputable section
namespace OAI.NumberTheory.RFS.Board
open Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage Obj
variable {D:Script} {W:WC D.wt} {s:Stamp}
structure Eye (P:Board D W s) where
  family:P.Bases
  v:FinPlace D.K
  depth:ℝ
  precision:ℝ
  safe:Subgroup Gate
  depth_nn:0≤depth
  precision_nn:0≤precision
  power:(P.power v precision).Sends (family v) ((family v).down depth)
  sends {A:D.Bop}:A.Valid v.2 safe→(P.hot v A).Sends (family v) (family v)
namespace Eye
variable {P:Board D W s}
variable (e:P.Eye)
abbrev lat:=e.family e.v
abbrev face:=P.reset e.family
abbrev bar:=e.face.bar e.v e.depth
abbrev tail:=e.lat.down e.depth
abbrev cls:=e.lat.cls e.tail
abbrev trace:=e.face.trace e.v e.depth
abbrev Valid (A:D.Bop):=A.Valid e.v.2 e.safe
open Classical in
def see (A:D.Bop):(OAI.NumberTheory.RFS.Stage.Obj.Hom e.bar e.bar) :=
  if h:(P.hot e.v A).Sends e.lat e.lat then (P.hot e.v A).win h (h.down _) else 0
variable {A B:D.Bop}
lemma see_cls (h:e.Valid A) (x) :
    e.see A (e.cls x)=e.cls ⟨_,e.sends h x.2⟩:=by
  rw [see,dite_eq_left (e.sends h)]
  exact Tower.Hom.win_cls ..
lemma ext_cls {f g:(OAI.NumberTheory.RFS.Stage.Obj.Hom e.bar e.bar)}
    (h:∀ x,f (e.cls x)=g (e.cls x)):f=g:=by
  apply DFunLike.ext;intro y
  obtain ⟨x,rfl⟩:=e.lat.cls_surj e.tail y
  exact h x
variable [W.Sound]
lemma see_mul (a:e.Valid A) (b:e.Valid B) :
    e.see (A*B)=e.see A*e.see B:=by
  apply e.ext_cls
  intro x
  rw [e.see_cls (a.mul b),Hom.mul_apply,e.see_cls b,e.see_cls a]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v (A*B) x=_
  rw [P.hot_mul a.rat b.rat]
  rfl
lemma see_sub (a:e.Valid A) (b:e.Valid B) :
    e.see (A-B)=e.see A - e.see B:=by
  apply e.ext_cls
  intro x
  rw [e.see_cls (a.sub b),Hom.sub_apply,e.see_cls b,e.see_cls a, ← map_sub]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v (A-B) x=_
  rw [P.hot_sub _ a.rat b.rat]
  rfl
lemma see_add (a:e.Valid A) (b:e.Valid B) :
    e.see (A+B)=e.see A+e.see B:=by
  rw [← sub_eq_iff_eq_add, ← e.see_sub (a.add b) b,add_sub_cancel_right]
@[simp] theorem see_one:e.see 1=1:=by
  apply e.ext_cls
  intro x
  rw [e.see_cls .one,Hom.one_apply]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v 1 x=_
  rw [P.hot_one]
  rfl
@[simp] theorem see_zero:e.see 0=0:=by simpa using e.see_sub .one .one
lemma see_sum {ι:Type*} (I:Finset ι) {f:ι→D.Bop}
    (h:∀ i∈I,e.Valid (f i)) :
    e.see (∑ i∈I,f i) = ∑ i∈I,e.see (f i):=by
  classical
  induction I using Finset.induction_on with
  | empty=>simp
  | insert i I hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,Finset.sum_insert hi,
      e.see_add h.1 (.sum _ h.2),ih h.2]
lemma see_eq_zero (a:e.Valid A) (h:A.DivAt e.v.2 e.precision) :
    e.see A=0:=by
  apply e.ext_cls
  intro x
  rw [e.see_cls a,Hom.zero_apply]
  apply (e.lat.cls_eq_zero ..).mpr
  let Q:=D.lift (D.pow e.v.1 (-e.precision))*A
  have b:e.Valid Q:=a.scale h
  have H:P.hot e.v A=P.power e.v e.precision*P.hot e.v Q:=by
    unfold Board.power
    rw [← P.hot_mul (D.rat_lift (D.rat_pow ..)) b.rat]
    unfold Q
    rw [← mul_assoc, ← map_mul, ← D.pow_add]
    simp [D.pow_zero]
  change P.hot e.v A x∈e.tail
  rw [H]
  exact e.power (e.sends b x.prop)
lemma see_congr (a:e.Valid A) (b:e.Valid B)
    (h:(A-B).DivAt e.v.2 e.precision) :
    e.see A=e.see B:=by
  rw [← sub_eq_zero, ← e.see_sub a b,e.see_eq_zero (a.sub b) h]
lemma len_trace (X):len (e.trace X)=e.depth*len X:=by
  have h:(P.red e.v X).rank=len X:=(P.can 0).rank_red _ _
  change len ((P.red e.v X).cut e.lat (e.lat.down _))=_
  rw [Tower.Sub.len_cut_down _ _ e.depth_nn,W.unit,one_mul,h,mul_comm]
lemma trace_top:e.trace ⊤ = ⊤ := by
  change (P.red e.v ⊤).cut _ _=_
  have h:P.red e.v ⊤ = ⊤ := (P.can 0).red_top _
  rw [h,Tower.Sub.cut_top]
lemma map_trace_le (a:e.Valid A) {X Y}
    (h:(P.act A).map X≤Y) :
    (e.see A).map (e.trace X)≤e.trace Y:=by
  intro _ hz
  obtain ⟨t,ht,rfl⟩:=Hom.mem_map.mp hz
  obtain ⟨x,hx,rfl⟩:=Tower.Sub.mem_cut.mp ht
  exact Tower.Sub.mem_cut.mpr
    ⟨⟨_,e.sends a x.2⟩,P.carries e.v a.rat h hx,(e.see_cls a x).symm⟩
lemma map_trace (a:e.Valid A) (h:Function.Bijective (e.see A)) (X) :
    (e.see A).map (e.trace X)=e.trace ((P.act A).map X):=by
  have le:=e.map_trace_le a (X:=X) le_rfl
  refine eq_of_len_eq le ((len_mono le).antisymm ?_)
  rw [Hom.len_map_of_injective h.1,e.len_trace,e.len_trace]
  exact mul_le_mul_of_nonneg_left ((P.act A).len_map_le X) e.depth_nn
lemma len_range_le (a:e.Valid A) :
    len (e.see A).range≤e.depth*len (P.act A).range:=by
  rw [← e.len_trace]
  apply len_mono
  have h:=e.map_trace_le a (X:=⊤) le_rfl
  rwa [e.trace_top] at h
end Eye
end OAI.NumberTheory.RFS.Board
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound] {s t:Stamp}
namespace Script
variable (D)
def fiber (q:Nat.Primes):Finset (FinPlace D.K) :=
  Finset.univ.map ⟨fun e:FinEmb D.K q=>⟨q,e⟩,fun _ _ h=>by injection h⟩
@[simp] theorem mem_fiber (q u):u∈D.fiber q↔u.1=q:=by
  rw [fiber,Finset.mem_map]
  constructor
  · rintro ⟨_,_,rfl⟩;rfl
  · rcases u with ⟨r,e⟩;change r=q→_
    rintro rfl;exact ⟨e,Finset.mem_univ _,rfl⟩
lemma sum_fiber (q) (f:FinPlace D.K→ℝ) :
    ∑ u∈D.fiber q,f u = ∑ e,f ⟨q,e⟩:=Finset.sum_map ..
@[simp] theorem sum_fiber_wt (q) : ∑ u∈D.fiber q,D.wt u=1 :=
  (D.sum_fiber ..).trans (D.sum_wt _)
lemma eventually_fst_ne (q) :
    ∀ᶠ u:FinPlace D.K in Filter.cofinite,u.1≠q:=by
  have h:∀ᶠ u in Filter.cofinite,u∉D.fiber q:=by
    generalize D.fiber q=F;simp
  simpa using h
end Script
open Filter
namespace Board
variable (P:Board D W s) (w:ℝ) (F:Finset (FinPlace D.K)) (d:ℝ)
open Classical in
def tiltBases:P.Bases :=
  fun u=>if u∈F then P.shift u d (P.base u) else P.base u
lemma tiltBases_fin:∀ᶠ u in cofinite,P.tiltBases F d u=P.base u:=by
  have h:∀ᶠ u in cofinite,u∉F:=by simp
  exact h.mono fun u hu=>by simp [tiltBases,hu]
abbrev tilt:W.Bundle:=(P.can w).modify (P.tiltBases F d) (P.tiltBases_fin F d)
lemma deg_tilt (X:P.obj.Cut) :
    (P.tilt w F d).deg X=(P.can w).deg X +
      ↑(∑ u∈F,D.wt u*(P.red u X).idx (P.shift u d (P.base u)) (P.base u)):=by
  unfold tilt
  rw [Bundle.deg_modify_sum (P.can w) (P.tiltBases F d) _ F (fun u hu=>ite_eq_right hu)]
  congr 2
  exact Finset.sum_congr rfl fun u hu=>by rw [tiltBases,ite_eq_left hu]
variable {X:P.obj.Cut}
lemma deg_tilt_stable (h:P.Stable X) :
    (P.tilt w F d).deg X=(P.can w).deg X +
      ↑(-d*(∑ u∈F,D.wt u*P.rate u X)):=by
  rw [P.deg_tilt]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Sub.idx_comm,P.idx_shift u h]
  ring
variable (Q:Board D W t)
def Inter (f:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj Q.obj)):Prop :=
  ∀ q d,f.comp (P.vert (D.pow q d))=(Q.vert (D.pow q d)).comp f
namespace Inter
variable {P Q w} {w':ℝ} {f:(OAI.NumberTheory.RFS.Stage.Obj.Hom P.obj Q.obj)}
  {Y:Q.obj.Cut} {u:FinPlace D.K} {g:(OAI.NumberTheory.RFS.Tower.Hom (P.loc u) (Q.loc u))}
omit [W.Sound] in
lemma map (hi:P.Inter Q f) (hx:P.Stable X):Q.Stable (f.map X) :=
  fun q d=>by
    rw [Stage.Obj.Hom.Stable, ← Stage.Obj.Hom.comp_map, ← hi,Stage.Obj.Hom.comp_map]
    exact f.map_mono (hx q d)
omit [W.Sound] in
lemma comap (hi:P.Inter Q f) (hy:Q.Stable Y):P.Stable (f.comap Y) :=
  fun q d=>by
    rw [Stage.Obj.Hom.Stable, ← f.gc, ← Stage.Obj.Hom.comp_map,hi,
        Stage.Obj.Hom.comp_map,Stage.Obj.Hom.map_comap]
    exact ((Q.vert _).map_mono inf_le_right).trans (hy q d)
lemma hot_comm (hi:P.Inter Q f)
    (hg:(P.can w).Sync (Q.can w') f u g) (x) :
    g.comp (P.power u x)=(Q.power u x).comp g:=by
  apply (hg.comp (P.sync_power u w w x)).unique
  rw [hi]
  exact (Q.sync_power u w' w' x).comp hg
variable {F d}
lemma sends_shift (hi:P.Inter Q f)
    (hg:(P.can w).Sync (Q.can w') f u g) {L K} (hs:g.Sends L K) (x) :
    g.Sends (P.shift u x L) (Q.shift u x K):=by
  intro y hy
  rw [P.mem_shift] at hy
  rw [Q.mem_shift, ← Hom.comp_apply, ← hi.hot_comm hg,Hom.comp_apply]
  exact hs hy
lemma fee_tilt {k} (hi:P.Inter Q f)
    (hs:∀ u∈F, ∃ g,(P.can w).Spec (Q.can w') f u g) :
    (P.tilt w F d).Fee (Q.tilt w' F d) f k↔(P.can w).Fee (Q.can w') f k:=by
  unfold tilt
  rw [Bundle.fee_modify_iff]
  intro u
  by_cases hu:u∈F
  · obtain ⟨g,hg⟩:=hs u hu
    rw [tiltBases,tiltBases,ite_eq_left hu,ite_eq_left hu]
    exact Or.inr ⟨_,hg,hi.sends_shift hg.sync hg.sends d⟩
  · exact Or.inl ⟨ite_eq_right hu,ite_eq_right hu⟩
private lemma coeff {a b c:ℝ} (h:∀ d,d*(a-b)≤c):a=b:=by
  by_contra hab
  obtain ⟨t,ht⟩:=exists_gt c
  exact ht.not_ge (by simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hab)] using h (t/(a-b)))
lemma rate_grade (hi:P.Inter Q f)
    (hr:(P.can w).Rational (Q.can w') f)
    (hg:(P.can w).Spec (Q.can w') f u g)
    (hX:P.Stable X) (hY:Q.Stable Y)
    (hx:(P.can w).Good X) (hy:(Q.can w').Good Y) :
    P.rate u X+Q.rate u Y =
      P.rate u (X⊓f.comap Y)+Q.rate u (f.map X⊔Y):=by
  classical
  obtain ⟨hk,hj⟩:=hr.grade hx hy
  obtain ⟨k,hf⟩:=hr
  apply mul_left_cancel₀ (D.wt_pos u).ne'
  apply coeff (c:=((P.can w).price (X⊓f.comap Y) +
    (Q.can w').price (f.map X⊔Y)+k) - ((P.can w).price X+(Q.can w').price Y))
  intro d
  have h:=((hi.fee_tilt (w:=w) (w':=w') (F:={u}) (d := -d)
    (by simp only [Finset.mem_singleton,forall_eq];exact ⟨_,hg⟩)).mpr hf).grade X Y
  rw [P.deg_tilt_stable _ _ _ hX,Q.deg_tilt_stable _ _ _ hY,
    P.deg_tilt_stable _ _ _ (hX.inf (hi.comap hY)),
    Q.deg_tilt_stable _ _ _ ((hi.map hX).sup hY),
    hx.price,hy.price,hk.price,hj.price] at h
  simp only [Finset.sum_singleton,neg_neg, ← WithBot.coe_add,WithBot.coe_le_coe] at h
  linarith only [h]
end Inter
end Board
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
namespace Stamp
structure Bifurcates (s t u:Stamp):Prop where
  left:s.a=t.a
  mid:t.b=u.a
  right:u.b=s.b
  thick_l:t.t=s.t
  thick_r:u.t=s.t
namespace Bifurcates
variable {s t u:Stamp} (h:Bifurcates s t u)
include h
lemma lower:t ≤ s :=
  ⟨Band.subset_iff.mpr ⟨h.left.le,by rw [h.mid,← h.right];exact u.lt.le⟩,h.thick_l.le⟩
lemma upper:u ≤ s :=
  ⟨Band.subset_iff.mpr ⟨by rw [h.left,← h.mid];exact t.lt.le,h.right.le⟩,h.thick_r.le⟩
lemma width:s.width=t.width+u.width:=by
  unfold Stamp.width Band.ell
  rw [Real.log_div s.pos'.ne' s.pos.ne',Real.log_div t.pos'.ne' t.pos.ne',
    Real.log_div u.pos'.ne' u.pos.ne',h.left,h.mid,h.right,h.thick_l,h.thick_r]
  ring
lemma nu:s.nu=t.nu+u.nu:=by
  unfold Stamp.nu;rw [h.left,h.mid,h.right,h.thick_l,h.thick_r];ring
end Bifurcates
lemma bisect (s:Stamp) :
    ∃ t u:Stamp,Bifurcates s t u∧t.toBand.mu=s.toBand.mu/2∧u.toBand.mu=s.toBand.mu/2:=by
  let r:=(s.a⁻¹+s.b⁻¹)/2
  have a:=s.pos;have b:=s.pos'
  have h:s.b⁻¹<s.a⁻¹:=(inv_lt_inv₀ b a).mpr s.lt
  have r0:0<r:=by unfold r;positivity
  have v:0<r⁻¹:=inv_pos.mpr r0
  have lo:s.a<r⁻¹:=(inv_lt_inv₀ v a).mp (by rw [inv_inv];unfold r;linarith)
  have hi:r⁻¹<s.b:=(inv_lt_inv₀ b v).mp (by rw [inv_inv];unfold r;linarith)
  refine ⟨⟨⟨s.a,r⁻¹,a,lo⟩,s.t,s.t_pos,hi.le.trans s.b_le⟩,
    ⟨⟨r⁻¹,s.b,v,hi⟩,s.t,s.t_pos,s.b_le.trans (mul_le_mul_of_nonneg_left lo.le (by norm_num))⟩,
    ⟨rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩ <;> simp [Band.mu,r] <;> ring
end Stamp
end OAI.NumberTheory.RankCircuits.Square
namespace OAI.NumberTheory.RFS.Board
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} {W:WC D.wt} [W.Sound]
lemma calibrate (P:∀ s,Board D W s) (X:∀ s,(P s).obj.Cut) (r:ℝ)
    (st:∀ s,(P s).Stable (X s)) (l:∀ s,len (X s)=s.width*r)
    (pair:∀ {s t u},Stamp.Bifurcates s t u → ∀ v,
      (P s).rate v (X s)=(P t).rate v (X t)+(P u).rate v (X u)) (s) :
    (P s).Cal (X s):=by
  refine ⟨st s, ?_⟩
  intro v
  let f (s:Stamp) := |(P s).rate v (X s) - s.nu*r|
  have estimate (s:Stamp) (n:ℕ):f s*2^n ≤ s.toBand.mu*(s.width*r):=by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,mul_one, ← l s]
      obtain ⟨a,b⟩:=(P s).rate_bounds v (st s)
      unfold f Band.mu
      rw [← s.rate_mul,mul_assoc, ← l s,abs_le]
      rw [div_eq_mul_inv] at a b
      constructor
      · linarith [mul_le_mul_of_nonneg_right s.rate_le_inv_a (len_nonneg (X s))]
      · linarith [mul_le_mul_of_nonneg_right s.inv_b_le_rate (len_nonneg (X s))]
    | succ n ih =>
      obtain ⟨t,u,h,i,j⟩:=s.bisect
      have e:f s≤f t+f u:=by
        unfold f
        rw [pair h,h.nu,add_mul,add_sub_add_comm];exact abs_add_le _ _
      have b:=add_le_add (ih t) (ih u)
      rw [i,j] at b
      apply (mul_le_mul_of_nonneg_right e (by positivity:0≤(2:ℝ)^_)).trans
      rw [pow_succ,h.width]
      linarith
  rw [l, ← mul_assoc,s.rate_mul, ← sub_eq_zero, ← abs_eq_zero]
  by_contra h
  have p:0<f s:=(abs_nonneg _).lt_of_ne (Ne.symm h)
  obtain ⟨n,b⟩:=pow_unbounded_of_one_lt (s.toBand.mu*(s.width*r)/f s) one_lt_two
  exact ((div_lt_iff₀' p).mp b).not_ge (estimate s n)
end OAI.NumberTheory.RFS.Board
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script}
namespace Cabinet
variable (C:Cabinet D) {s t u:C.menu}
lemma res_surjective (h:t.val.Thin s.val):Function.Surjective (C.res s t):=by
  obtain ⟨w,hw⟩:=C.surj t
  rw [← C.res_ev h] at hw
  exact Function.Surjective.of_comp hw
@[simp] theorem res_self (s):C.res s s=1:=by
  obtain ⟨w,hw⟩:=C.surj s
  apply DFunLike.ext;intro x
  obtain ⟨z,rfl⟩:=hw x
  exact DFunLike.congr_fun (C.res_ev (.refl s.val) w) z
lemma res_comp (h:u.val.Thin t.val) (k:t.val.Thin s.val) :
    (C.res t u).comp (C.res s t)=C.res s u:=by
  obtain ⟨w,hw⟩:=C.surj s
  apply DFunLike.ext;intro x
  obtain ⟨z,rfl⟩:=hw x
  rw [Obj.Hom.comp_apply, ← Obj.Hom.comp_apply (C.res s t),C.res_ev k,
    ← Obj.Hom.comp_apply,C.res_ev h, ← Obj.Hom.comp_apply,C.res_ev (h.trans k)]
lemma res_branch (h:t.val.Thin s.val) (σ X) :
    (C.res s t).map ((C.slot s).branch σ X) =
      (C.slot t).branch σ ((C.res s t).map X):=by
  unfold BAction.branch BAction.pr
  rw [← Obj.Hom.comp_map, ← Obj.Hom.comp_map,C.res_act h (D.rat_proj _)]
end Cabinet
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Stage Obj Conjectures.Bsd.SeedC03.HeckeWeil.AR Function
variable {D:Script}
namespace Script
variable (D)
lemma wc_one {w w':ℝ} (h:w≤w'):w+(1:D.R).cost D.n≤w':=by simpa
lemma wc_pow (q) {d w w'} (hd:0≤d) (h:w+d≤w') :
    w+(D.pow q d).cost D.n≤w':=by rwa [D.cost_pow _ hd]
lemma wc_gate (g:Gate) {w w':ℝ} (h:w≤w') :
    w+(Op.gate g:D.R).cost D.n≤w':=by simpa
lemma wc_mul {f g:D.R} (hf:f.Good D.n) (hg:g.Good D.n) {u v w}
    (hv:v+f.cost D.n≤w) (hu:u+g.cost D.n≤v) :
    u+(f*g).cost D.n≤w:=by linarith [hf.cost_mul_le hg]
lemma wc_add {f g:D.R} (hf:f.Good D.n) (hg:g.Good D.n) {u v}
    (h:u+f.cost D.n≤v) (k:u+g.cost D.n≤v) :
    u+(f+g).cost D.n≤v:=by
  have:=(hf.cost_add_le hg).trans (max_le (show _≤v-u by linarith) (by linarith))
  linarith
lemma inverse_scalar {f:D.R} (hf:f.Rat D.n) (hsc:f.Scalar) (hne:f≠0) :
    ∃ g:D.R,g.Rat D.n∧g.Scalar∧g*f=1∧f*g=1:=by
  obtain ⟨x,rfl⟩:=hsc
  have hx:x≠0:=by rintro rfl;simp at hne
  exact ⟨_,hf.inv,⟨_,rfl⟩,by simp [← Op.scalar_mul,hx],by simp [← Op.scalar_mul,hx]⟩
end Script
lemma BAction.vert_scalar_bijective {C:Stage} {V:C.Obj} (P:BAction D V)
    {f:D.R} (hf:f.Rat D.n) (hsc:f.Scalar) (hne:f≠0):Bijective (P.vert f):=by
  obtain ⟨g,hg,-,l,r⟩:=D.inverse_scalar hf hsc hne
  refine Hom.bijective_of_comp (g:=P.vert g) ?_ ?_
  · change _*_=(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V))
    rw [← P.vert_mul hg hf,l,P.vert_one]
  · change _*_=(1:(OAI.NumberTheory.RFS.Stage.Obj.Hom V V))
    rw [← P.vert_mul hf hg,r,P.vert_one]
namespace Cabinet
variable (C:Cabinet D) {f g:D.R} {u v w:ℝ}
lemma exists_long (w:ℝ):∃ s:C.menu,w ≤ s.val.width:=by
  obtain ⟨n,hn⟩:=exists_nat_gt w
  exact ⟨C.long n,by rw [C.long_width];linarith⟩
lemma ev_ext {x y:(C.V w).obj} (h:∀ s,C.ev s w x=C.ev s w y):x=y :=
  let ⟨_,hs⟩:=C.exists_long w;C.inj _ hs (h _)
lemma ev_send_apply (s) (hf:f.Good D.n) (hw:v+f.cost D.n≤w) (x) :
    C.ev s w (C.send f v w x)=(C.slot s).vert f (C.ev s v x) :=
  DFunLike.congr_fun (C.ev_send s hf hw) x
lemma send_zero (hw:v≤w):C.send 0 v w=0 :=
  Hom.ext fun _=>C.ev_ext fun s=>by
    rw [C.ev_send_apply s Op.good_zero (by simpa)]
    simp
lemma send_add (hf:f.Good D.n) (hg:g.Good D.n) (h:v+f.cost D.n≤w)
    (k:v+g.cost D.n≤w) :
    C.send (f+g) v w=C.send f v w+C.send g v w :=
  Hom.ext fun _=>C.ev_ext fun s=>by
    rw [C.ev_send_apply s (hf.add hg) (D.wc_add hf hg h k),Hom.add_apply,map_add,
      C.ev_send_apply s hf h,C.ev_send_apply s hg k,(C.slot s).vert_add hf.rat hg.rat]
    rfl
lemma send_mul (hf:f.Good D.n) (hg:g.Good D.n)
    (hv:v+f.cost D.n≤w) (hu:u+g.cost D.n≤v) :
    C.send (f*g) u w=(C.send f v w).comp (C.send g u v) :=
  Hom.ext fun _=>C.ev_ext fun s=>by
    rw [C.ev_send_apply s (hf.mul hg) (D.wc_mul hf hg hv hu),Hom.comp_apply,
      C.ev_send_apply s hf hv,C.ev_send_apply s hg hu,(C.slot s).vert_mul hf.rat hg.rat]
    rfl
lemma send_comm (hf:f.Good D.n) (hg:g.Good D.n) (hc:Commute f g)
    (hv:v+f.cost D.n≤w) (hu:u+g.cost D.n≤v) {v'}
    (hv':v'+g.cost D.n≤w) (hu':u+f.cost D.n≤v') :
    (C.send f v w).comp (C.send g u v)=(C.send g v' w).comp (C.send f u v'):=by
  rw [← C.send_mul hf hg hv hu, ← C.send_mul hg hf hv' hu',hc.eq]
lemma send_inj_of (hf:f.Good D.n) (hi:∀ s,Injective ((C.slot s).vert f))
    (hw:v+f.cost D.n≤w):Injective (C.send f v w) :=
  fun _ _ h=>C.ev_ext fun s=>hi s (by simp only [← C.ev_send_apply s hf hw,h])
lemma send_scalar_inj (hf:f.Good D.n) (hsc:f.Scalar) (hne:f≠0) (hw:v+f.cost D.n≤w) :
    Injective (C.send f v w) :=
  C.send_inj_of hf (fun s=>((C.slot s).vert_scalar_bijective hf.rat hsc hne).1) hw
lemma send_pow_inj (q) {d} (hd:0≤d) (hw:v+d≤w) :
    Injective (C.send (D.pow q d) v w) :=
  C.send_inj_of (D.good_pow q hd) (fun s=>((C.slot s).vert_pow_bijective q d).1)
    (D.wc_pow q hd hw)
lemma ev_send_one (s) (hw:v≤w):(C.ev s w).comp (C.send 1 v w)=C.ev s v:=by
  rw [C.ev_send s Op.good_one (D.wc_one hw),(C.slot s).vert_one]
  rfl
lemma send_one_inj (hw:v≤w):Injective (C.send 1 v w) :=
  C.send_inj_of Op.good_one (fun s=>by rw [(C.slot s).vert_one];exact injective_id) (D.wc_one hw)
@[simp] theorem send_one_self (w):C.send 1 w w=1 :=
  Hom.ext fun x=>C.ev_ext fun s=>DFunLike.congr_fun (C.ev_send_one s le_rfl) x
lemma send_comp_one (hf:f.Good D.n) (hv:v+f.cost D.n≤w) (hu:u≤v) :
    (C.send f v w).comp (C.send 1 u v)=C.send f u w:=by
  rw [← C.send_mul hf Op.good_one hv (D.wc_one hu),mul_one]
lemma one_comp_send (hf:f.Good D.n) (hv:v≤w) (hu:u+f.cost D.n≤v) :
    (C.send 1 v w).comp (C.send f u v)=C.send f u w:=by
  rw [← C.send_mul Op.good_one hf (D.wc_one hv) hu,one_mul]
lemma send_one_trans (hu:u≤v) (hv:v≤w) :
    (C.send 1 v w).comp (C.send 1 u v)=C.send 1 u w :=
  C.send_comp_one Op.good_one (D.wc_one hv) hu
lemma ev_surjective_mono (s) (hw:v≤w) (h:Surjective (C.ev s v)) :
    Surjective (C.ev s w):=by
  intro y
  obtain ⟨x,rfl⟩:=h y
  exact ⟨_,DFunLike.congr_fun (C.ev_send_one s hw) x⟩
lemma subsingleton_V (hw:w≤0):Subsingleton (C.V w).obj:=by
  have h:=C.radix ⟨2,Nat.prime_two⟩ le_rfl le_rfl (add_zero (0:ℝ)).symm
  erw [D.pow_zero,C.send_one_self,inf_idem] at h
  have z (x:(C.V 0).obj):x=0 :=
    Cut.mem_bot.mp (by rw [← h];exact Hom.mem_range.mpr ⟨x,rfl⟩)
  exact ⟨fun _ _=>C.send_one_inj hw ((z _).trans (z _).symm)⟩
lemma bot_V (hw:w≤0) (U:(C.V w).obj.Cut):U = ⊥ :=
  le_bot_iff.mp (fun _ _=>Cut.mem_bot.mpr ((C.subsingleton_V hw).elim ..))
lemma zero_len_V (hw:w≤0) (U:(C.V w).obj.Cut):len U=0:=by
  rw [C.bot_V hw U,Cut.len_bot]
end Cabinet
namespace Square
variable (S:Square D) {v w:ℝ}
lemma V_vol_eq (hw:0≤w):(S.V w).obj.vol=w :=
  (S.V_vol _).trans (max_eq_left hw)
lemma V_len_le (hw:0≤w) (U:(S.V w).obj.Cut):len U≤w :=
  U.len_le_vol.trans_eq (S.V_vol_eq hw)
lemma ev_bijective (s):Bijective (S.ev s s.val.width) :=
  ⟨S.inj s le_rfl,Hom.surjective_of_injective (S.inj s le_rfl)
    ((S.V_vol_eq s.val.width_pos.le).trans (S.slot_vol s).symm)⟩
lemma radix_sup (q) {d} (hd:0≤d) (hv:0≤v) (hw:w=d+v) :
    (S.send 1 d w).range⊔(S.send (D.pow q d) v w).range = ⊤ := by
  have h:=len_val (S.send 1 d w).range (S.send (D.pow q d) v w).range
  rw [S.radix q hd hv hw,Cut.len_bot] at h
  refine eq_of_len_eq le_top ?_
  rw [len_top,S.V_vol_eq (by linarith)]
  have a:len (S.send 1 d w).range=d:=by
    rw [← Hom.map_top,Hom.len_map_of_injective (S.send_one_inj (by linarith)),len_top,
      S.V_vol_eq hd]
  have b:len (S.send (D.pow q d) v w).range=v:=by
    rw [← Hom.map_top,Hom.len_map_of_injective (S.send_pow_inj q hd (by linarith)),len_top,
      S.V_vol_eq hv]
  linarith
end Square
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Filter Topology Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {D:Script}
namespace Square
variable (S:Square D)
abbrev Sections:=∀ w:ℝ,(S.V w).obj.Cut
def Module (T:S.Sections):Prop :=
  ∀ ⦃f:D.R⦄, f.Good D.n→f.Scalar → ∀ ⦃w w'⦄, w+f.cost D.n≤w' →
    (S.send f w w').map (T w)≤T w'
def PrefixClosed (T:S.Sections):Prop :=
  ∀ ⦃w w'⦄, w≤w'→(S.send 1 w w').comap (T w')=T w
def gen (T:S.Sections) (s:ℝ):S.Sections :=
  fun w => ⨆ (f:D.R) (_:f.Good D.n) (_:f.Scalar) (_:s+f.cost D.n≤w),
    (S.send f s w).map (T s)
abbrev LongSeq:=∀ n,(S.slot (S.long n)).obj.Cut
def evalLong (T:S.Sections):S.LongSeq :=
  fun n=>(S.ev _ _).map (T ((n:ℕ)+1:ℝ))
abbrev vertMotion (v:AllVPlace D.K):S.W.C.Motion :=
  S.W.C.trivialMotion v.2.weight v.2.weight_pos
end Square
structure Tape (S:Square D) where
  catR:Stage
  [fullR:catR.Full]
  Reg:catR.Obj
  take:S.LongSeq→Reg.Cut
  act:D.R→((OAI.NumberTheory.RFS.Stage.Obj.Hom Reg Reg))
  vert (v):Tower (S.vertMotion v)
  put (v) (w):(S.V w).obj →+ vert v
  digit (q:Nat.Primes) (d w):(OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V w).obj) ((S.V d).obj))
  digAct (q:Nat.Primes) (d):D.R→((OAI.NumberTheory.RFS.Stage.Obj.Hom ((S.V d).obj) ((S.V d).obj)))
instance rinst821173b6:rankInstanceType (@Tape.fullR) := @Tape.fullR
namespace Tape
variable {S:Square D} (t:Tape S)
abbrev Cut:=t.Reg.Cut
abbrev Hist:=History D.K t.Cut
def generic (T:S.Sections):t.Cut:=t.take (S.evalLong T)
def span (T:S.Sections) (s:ℝ):t.Cut:=t.generic (S.gen T s)
def sat (X:t.Cut):S.Sections :=
  ⨆ T, ⨆ (_:S.Module T) (_:∀ w,(S.V w).deg (T w)=0) (_:t.generic T≤X),T
def Small (X:t.Cut):Prop :=
  ∃ h:ℝ, ∀ w:ℝ,w*len X≤len (t.sat X w)+h
def ht (X:t.Cut):ℝ :=
  ⨆ w:ℝ,w*len X - len (t.sat X w)
def Cheap (X:t.Cut):Prop :=
  t.Small X∧t.ht X=0
def Adm (X:t.Cut):Prop :=
  X∈closure {Y | t.Small Y}
def read (q:Nat.Primes) (d:ℝ) (X:t.Cut):(S.V d).obj.Cut :=
  limUnder (𝓝[{Y | t.Small Y}] X)
    (fun Y => ⨆ w,(t.digit q d w).map (t.sat Y w))
def red (v:AllVPlace D.K) (X:t.Cut):(t.vert v).Sub:=by
  classical
  exact if t.Adm X then Classical.epsilon fun U =>
    ∀ d:ℝ,0≤d →
      let L:(t.vert v).Lat:=0
      ∀ x:t.vert v,
        (∃ y∈L,y∈U∧x - y∈L.down d) ↔
        ∃ z∈t.read v.1 d X,x - t.put v d z∈L.down d
  else ⊥
def step (v:AllVPlace D.K) (X:t.Cut) (d:ℝ) (L:(t.vert v).Lat) :
    (t.vert v).Lat :=
  (t.red v X).part L (L.down d)
def lat (B:t.Hist) (v:AllVPlace D.K):(t.vert v).Lat:=by
  classical
  exact B.foldr (fun m L=>if m.v=v then t.step v m.X m.d L else L) 0
def loss (B:t.Hist) (v:AllVPlace D.K) (X:t.Cut):ℝ :=
  (t.red v X).idx 0 (t.lat B v)
def deg (B:t.Hist) (X:t.Cut):ℝ :=
  -t.ht X - ∑ᶠ v,v.2.weight*t.loss B v X
def sol (B:t.Hist):S.Sections :=
  fun w=>sSup {Y | ∀ x∈Y, ∀ v,t.put v w x∈t.lat B v}
def sec (B:t.Hist) (X:t.Cut):S.Sections :=
  fun w=>t.sol B w⊓t.sat X w
def delay (B:t.Hist):Delay t.Cut where
  Small:=t.Small
  deg:=t.deg B
  value:=fun w=>len (t.sol B w)
def Opt (B:t.Hist) (s:ℝ) (X:t.Cut):Prop :=
  t.Small X∧t.deg B X+s*len X=len (t.sol B s)
def hn (B:t.Hist) (s:ℝ):t.Cut:=(t.delay B).leader s
def Stable (f:D.R) (X:t.Cut):Prop:=(t.act f).map X≤X
def Sp (X:t.Cut):Prop :=
  ∀ ⦃f:D.R⦄, f.Good D.n→f.Pure→t.Stable f X
end Tape
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cabinet
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR OAI.NumberTheory.RFS.Stage OAI.NumberTheory.RFS.Stage.Obj OAI.NumberTheory.RankCircuits NSA
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D:Script} (C:Cabinet D) (s:C.menu)
def suffix (t:Option Stamp):(C.slot s).obj.Cut :=
  (Fee.request C.menu s.val t).elim ⊤ (fun v=>(C.res s v).ker)
@[simp] theorem suffix_none:C.suffix s none = ⊤ := rfl
lemma suffix_some {v:C.menu} (h:v.val.Thin s.val) :
    C.suffix s (some v.val)=(C.res s v).ker:=by
  rw [suffix,Fee.request_some h];rfl
def web {ι:Type} (b:(Arr D.S (fixed ι))) (thinner:ι→Option Stamp):(C.slot s).obj.Cut :=
  ⨆ i,((C.slot s).block b i).map (C.suffix s (thinner i))
def probe (p:Fee.Probe D):(C.slot s).obj.Cut :=
  ((C.slot s).act p.A).map (C.web s p.block p.thinner)
def shrink (p:Fee.Probe D) (u:FinPlace D.K):((C.slot s).loc u).Lat :=
  ((C.slot s).base u).imposeSet p.extra ((C.slot s).hot u) ((C.slot s).base u)
variable (p:Fee.Probe D)
lemma mem_shrink {u:FinPlace D.K} {x:(C.slot s).loc u} :
    x∈C.shrink s p u↔x∈(C.slot s).base u ∧
      ∀ T∈p.extra,(C.slot s).hot u T x∈(C.slot s).base u :=
  Tower.Lat.mem_imposeSet
lemma shrink_le (u):C.shrink s p u≤(C.slot s).base u :=
  fun _ h=>((C.mem_shrink s p).mp h).1
lemma ram_le_shrink (u) :
    ((C.slot s).enf u).down (s.val.ram D u.1)≤C.shrink s p u:=by
  intro x h
  refine (C.mem_shrink s p).mpr ⟨(C.slot s).ram u h,fun T hT => ?_⟩
  have hT:=(p.okExtra T hT).good
  exact (C.slot s).ram u (((C.full s).enf_maps hT.rat u (hT.integralAt _)).down _ h)
lemma shrink_eq {u} (h:(C.slot s).enf u=(C.slot s).base u) :
    C.shrink s p u=(C.slot s).base u:=by
  refine le_antisymm (C.shrink_le ..) ?_
  intro x hx
  refine (C.mem_shrink s p).mpr ⟨hx,fun T hT => ?_⟩
  rw [← h] at hx ⊢
  have hT:=(p.okExtra T hT).good
  exact (C.full s).enf_maps hT.rat u (hT.integralAt _) hx
lemma shrink_fin :
    ∀ᶠ u in cofinite,C.shrink s p u=(C.slot s).base u :=
  (C.slot s).enf_fin.mono fun _=>C.shrink_eq s p
abbrev shrunk (w:ℝ):C.W.Bundle :=
  ((C.slot s).can w).modify (C.shrink s p) (C.shrink_fin s p)
def ordinary:ℝ :=
  ((C.slot s).can s.val.width).mass
def extra:ℝ :=
  C.ordinary s - (C.shrunk s p s.val.width).price (C.probe s p)
open Classical in
def fee (f:Fee D):ℝ :=
  if h:f.Valid C.menu then
    f.probe.elim (C.ordinary ⟨_,h.mem⟩) (C.extra ⟨_,h.mem⟩)
  else 0
lemma fee_invalid {f} (h:¬ Fee.Valid C.menu f):C.fee f=0:=dite_eq_right h
@[simp] theorem fee_ordinary:C.fee (.ordinary s.val)=C.ordinary s:=by
  rw [fee,dite_eq_left (Fee.valid_ordinary s.prop)];rfl
lemma fee_extra {s:C.menu} {p:Fee.Probe D}
    (h:Fee.Valid C.menu ⟨s.val,some p⟩) :
    C.fee ⟨s.val,some p⟩=C.extra s p:=by
  rw [fee,dite_eq_left h];rfl
lemma all_fee {P:ℝ→Prop} (zero:P 0)
    (ordinary:∀ s,P (C.ordinary s)) (extra:∀ s p,P (C.extra s p)) (f) :
    P (C.fee f):=by
  rw [fee]
  split
  · cases f.probe with
    | none=>exact ordinary _
    | some p=>exact extra _ p
  · exact zero
end OAI.NumberTheory.RFS.Cabinet
end
section
section
namespace OAI.NumberTheory.RFS
namespace Edge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Ops
private structure Copy {u:Param} (p p':Packet u) (g:Gate):Prop where
  m (x):p'.m (g x)=p.m x
  b (x):p'.b (g x)=p.b x
private lemma copy {u:Param} (p p':Packet u):∃ g,Copy p p' g:=by
  obtain ⟨g,h⟩:=p'.full.balanced.exists_gate p.full.balanced
  exact ⟨g,fun x=>congrArg Prod.fst (h x),fun x=>congrArg Prod.snd (h x)⟩
section
variable {u:Param} {p p':Packet u} {g:Gate} (h:Copy p p' g)
  {X:Type*} [Flags X] (m:Meter X) (q:Key u)
include h
private lemma copy_point (e):m.act g (point m p q e)=point m p' q e :=
  m.act_f u g (p.balanced_tag q e) (p'.balanced_tag q e)
    (by simp [Packet.tag,h.m,h.b])
private lemma copy_cell:∀ c,m.act g (cell m p q c)=cell m p' q c
  | none=>m.act_f u g (balanced p q 0) (balanced p' q 0)
      (by simp [joint,Packet.tag,h.m,h.b])
  | some _=>copy_point h m q _
end
variable [FlagTheory.{1}] {V K:Type} [Fintype V] {w:V→ℝ}
  {s:Site w K} (T:TensorModel s) {u:Param} (p:Packet u) (q:V→Key u)
private lemma invariant (p':Packet u) (e:Dir u):T.digit q p e=T.digit q p' e:=by
  obtain ⟨g,h⟩:=copy p p'
  have act:s.meter.act g (E T p q e)=E T p' q e:=by
    simp only [E, ← T.law.act,copy_point h]
  rw [digit,digit, ← act, ← s.meter.act_f u g p.m.balanced p'.m.balanced (by simp [h.m]),
    ← s.meter.act_f u g p.full.balanced p'.full.balanced (by simp [Packet.full_apply,h.m,h.b]),
    pair_gateAct,pair_gateAct]
private lemma collide :
    ∃ e:Dir u,IsEdge e ∧ |T.digit q p e| ≤ 1/u.P^4:=by
  obtain ⟨fam,disj, -⟩:=Packet.exists_family u ℕ Set.infinite_univ
  choose g hg using fun j=>copy p (fam j)
  let c (v:V) (i:Vertex u):=code (q v) (dir i)
  let x (v:V):=cell s.meter p (q v)
  have ray (i):star T c x (some i)=E T p q (dir i) :=
    congrArg T.phi (funext fun _=>cell_code ..)
  let D:Stars T u (Vertex u):={
    code:=c
    x:=x
    center _ _:=cell_center ..
    gaussian v:=cell_law s.meter p (q v) s.normalized
    diff v:=cell_diff s.meter p (q v) s.normalized
    radius i:=by rw [ray];exact radius T p q i
    bits j:=(fam j).bits
    disj:=fun _ _ hij=>Finset.disjoint_coe.mpr (disj hij)
    copy:=g
    ch j v k:=(copy_cell (hg j) s.meter (q v) k).symm ▸ cell_ch _ (fam j) _ _
  }
  have:=Thermal.packing.{1}
  obtain ⟨i,j,hij,h⟩:=D.collision log_card
  exact ⟨_,edge hij,digit_small T p q i j (by rw [← ray, ← ray];exact h)⟩
end Edge
lemma edgeCollision:EdgeCollision where
  digit_eq T _ q p:=Edge.invariant T p q
  collision T _ q p:=Edge.collide T p q
end OAI.NumberTheory.RFS
end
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
def cast (P:WPrism v J) (x:L→𝓞 K):=fun i=>P.κ (x i)
lemma cast_lat (x:L→𝓞 K):cast P x∈lanes L X.lat :=
  mem_lanes.mpr (fun i=>by rw [cast,P.κ_of];exact P.ι_lat _ _)
lemma sum_blend [Fintype α] (c:α→P.R) (x:α→L→𝓞 K) :
    P.blend c x = ∑ a,Over.ofL K (c a)•cast P (x a):=by
  ext i;rw [P.blend_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun a _=>(Algebra.smul_def (Over.ofL K (c a)) (P.κ _)).symm)
variable {R:Ray P S} {w:World S p α}
lemma solo [IsGalois ℚ K] [Fintype α] {h c} (fit:R.Fits h) (hc:c∈R.palette h w)
    {x:α→L→𝓞 K} (tag:∀ σ i,X.Posted R w σ (fun a=>x a i)) :
    P.blend c x∈lanes L X.ghost⊔lanes L (P.crate R.D.k R.D.d):=by
  rw [lanes_sup,mem_lanes]
  intro i;rw [blend_apply]
  exact X.dispatch fit hc (fun a=>mem_lanes.mp (X.cast_lat (x a)) i) one_ne_zero (t:=1)
    (fun σ=>tag σ i) (by simp)
variable [Fintype L] {X}
variable {r:(L→P.F) →ₗ[P.T] (L→P.F)} {A:Gal(K/ℚ)→Matrix L L K}
lemma Letter.label (h:X.Letter r A) {σ} {d:ℕ} (int:Integral ((d:K)•A σ)) (x) (i) :
    P.atX (X.beta σ) (P.κ (Track.act ((d:K)•A σ) x i)) =
    P.atX (X.beta σ) (d*r (cast P x) i):=by
  obtain ⟨B,rfl,g⟩:=h
  rw [congrFun (Track.coe_act int x) i,Matrix.smul_mulVec]
  change _=P.atX (X.beta σ) (d*B.mulVec (cast P x) i)
  unfold beta
  simp [Matrix.mulVec,dotProduct,cast,fun j=>g i j σ]
lemma Letter.duo [IsGalois ℚ K] [Fintype α] (letter:X.Letter r A)
    {h c} (fit:R.Fits h) (hc:c∈R.palette h w)
    {t:P.T} (clear:∀ x∈lanes L X.lat,P.ι t•r x∈lanes L X.lat)
    {d:ℕ} (hd:d≠0) (int:∀ σ,Integral ((d:K)•A σ))
    {x y:α→L→𝓞 K} (tag:∀ σ i,X.Posted R w σ
      (fun a=>d*y a i - Track.act ((d:K)•A σ) (x a) i)) :
    P.ι t•(P.blend c y - r (P.blend c x))∈lanes L X.ghost⊔lanes L (P.crate R.D.k R.D.d):=by
  let z:=fun a=>P.ι t•(cast P (y a) - r (cast P (x a)))
  have lat (a):z a∈lanes L X.lat:=by
    simp only [z,smul_sub]
    refine sub_mem (mem_lanes.mpr (fun i => ?_)) (clear _ (X.cast_lat _))
    rw [Pi.smul_apply,smul_eq_mul,← Algebra.smul_def]
    exact X.lat.smul_mem t (mem_lanes.mp (X.cast_lat _) i)
  have e:P.ι t•(P.blend c y - r (P.blend c x)) = ∑ a,Over.ofL K (c a)•z a:=by
    simp only [sum_blend,map_sum,map_smul,← Finset.sum_sub_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    unfold z
    rw [smul_comm (Over.ofL K (c a)) (P.ι t)]
    exact congrArg _ (smul_sub ((Over.ofL K (c a)):P.T) (cast P (y a)) _).symm
  rw [e,lanes_sup,mem_lanes]
  intro i
  simp only [Finset.sum_apply,Pi.smul_apply,Algebra.smul_def]
  refine X.dispatch fit hc (fun a=>mem_lanes.mp (lat a) i) hd (t:=t)
    (fun σ=>tag σ i) (fun σ a => ?_)
  push_cast
  simp only [z,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    map_mul,map_sub,map_natCast,letter.label (int _)]
  unfold cast
  ring
end Cabin
end OAI.NumberTheory.RankCircuits.Square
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
def braid:((Gal(K/ℚ)×L)→P.T) →ₗ[P.T] (L→P.F) where
  toFun x i:=P.stitch X.j X.m (fun σ=>P.ι (x (σ,i)))
  map_add':=by intro x y;ext;simp [stitch_eq,mul_add,Finset.sum_add_distrib]
  map_smul':=by
    intro t x;ext
    simp [stitch_eq,Algebra.smul_def,Finset.mul_sum,mul_left_comm]
lemma braid_at (x:(Gal(K/ℚ)×L)→P.T) (σ i) :
    P.atX (X.beta σ) (X.braid x i)=P.atX (X.beta σ) (P.ι (x (σ,i))) :=
  P.stitch_at ..
lemma braid_sep (x:(Gal(K/ℚ)×L)→P.T):X.braid x∈lanes L X.sep :=
  mem_lanes.mpr (fun _=>P.stitch_sep _ _ (fun _=>P.ι_lat _ _))
def weave (R:P.Rack L):Plane P (Gal(K/ℚ)×L):=R.comap X.braid
variable {K₁:P.Rack L}
lemma weave_in (g:lanes L X.ghost≤K₁) {x:(Gal(K/ℚ)×L)→P.T} {y} (m:y∈K₁)
    (e:∀ σ i,P.atX (X.beta σ) (P.ι (x (σ,i)))=P.atX (X.beta σ) (y i)) :
    x∈X.weave K₁:=by
  change X.braid x∈K₁
  suffices h:X.braid x - y∈lanes L X.ghost from
    sub_add_cancel (X.braid x) y ▸ add_mem (g h) m
  apply mem_lanes.mpr;intro i
  rw [Pi.sub_apply,ghost,P.mem_I,map_sub,sub_eq_zero]
  exact P.combine_B _ _ (fun σ=>(X.braid_at x σ i).trans (e σ i))
lemma weave_cost (g:lanes L X.ghost≤K₁) :
    P.len (X.weave K₁) ⊤ = P.len K₁ (lanes L X.sep):=by
  suffices e:rix (X.weave K₁) ⊤ = rix K₁ (lanes L X.sep) by rw [len,len,e]
  refine rix_via X.braid (fun _ _=>Iff.rfl) (fun _ _=>X.braid_sep _) ?_
  intro y m
  choose r e using (fun i=>(P.sep_iff _ _).mp (mem_lanes.mp m i))
  refine ⟨fun j=>r j.2 j.1,trivial,g (mem_lanes.mpr (fun i => ?_))⟩
  rw [Pi.sub_apply,ghost,P.mem_I,map_sub,sub_eq_zero]
  exact e i
lemma weave_floor (D:P.Pane)
    (pk:∀ x∈lanes L X.sep,(↑(P.pp^D.k):P.F)•x∈K₁)
    (ud:∀ x∈lanes L X.sep,(↑(P.uu^D.d):P.F)•x∈K₁) :
    D.plinth (Gal(K/ℚ)×L)≤X.weave K₁:=by
  intro x m
  change X.braid x∈K₁
  choose y z e using fun i=>mem_box.mp (mem_lanes.mp m i)
  have t:x=P.pi^D.k•y+P.U^D.d•z:=funext e
  rw [t,map_add,map_smul,map_smul]
  rw [pp_pow] at pk
  rw [uu_pow] at ud
  rw [← algebraMap_smul P.F (P.pi^D.k), ← algebraMap_smul P.F (P.U^D.d)]
  exact add_mem (pk _ (X.braid_sep _)) (ud _ (X.braid_sep _))
lemma warp (g:lanes L X.ghost≤K₁) [DecidableEq (Gal(K/ℚ)×L)] (i:(Gal(K/ℚ)×L)) :
    Pi.single i (X.beta i.1)∈X.weave K₁:=by
  refine X.weave_in g (zero_mem K₁) (fun σ j => ?_)
  rcases eq_or_ne (σ,j) i with e|n
  · subst i;simp [P.atX_self]
  · simp [n]
end Cabin
end OAI.NumberTheory.RankCircuits.Square
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
open scoped Classical
variable {p:Stage}
namespace Layer
variable (j:Layer p)
set_option maxRecDepth 4096 in
lemma descend (x:Node p):(j.attic (· = x)).Sends (j.hall x) 1:=by
  have eq:1+(j.attic (· = x)).jump (j.hall x)=x.s.P:=by
    rw [Bobbin.ratio]
    exact mul_div_cancel_left₀ _ j.Qpos.ne'
  refine ⟨by linarith [eq,x.s.P_rule],by linarith [eq,x.s.P_rule],?_,?_⟩
  · change |x.s.paint 1 - j.paint 1| = 1;simp
  rw [eq]
  change Close _ ((Nat.card (j.roof (· = x)):ℝ)*_) (Nat.card (j.ground x))
  rw [roof_card,shareCount_eq,ground_card,mul_assoc]
  have c:=(x.s.shares_close.mul_right (pow_pos x.s.P_pos 8).le)
  rw [div_mul_cancel₀ _ (pow_pos x.s.P_pos _).ne'] at c
  exact (c.widen (pow_le_pow_of_le_one p.s_rule.1.le p.s1 (by decide))).mul_left (Nat.cast_nonneg _)
set_option maxRecDepth 4096 in
lemma ascend (h:j.Open) (x:Node p):(j.hall x).Sends ((j.next h).attic (· = x)) 1:=by
  have eq:1+(j.hall x).jump ((j.next h).attic (· = x))=4/x.s.P:=by
    rw [Bobbin.ratio]
    change (j.next h).Q/x.s.level j=_
    rw [j.next_Q,Shape.level]
    rw [mul_comm (4:ℝ),mul_div_mul_left _ _ j.Qpos.ne']
  have l:5/4≤4/x.s.P:=(le_div_iff₀ x.s.P_pos).mpr (by linarith only [x.s.P_rule.2])
  have u:4/x.s.P≤11:=(div_le_iff₀ x.s.P_pos).mpr (by linarith only [x.s.P_rule.1])
  refine ⟨by linarith only [l,eq],by linarith only [u,eq],?_,?_⟩
  · change |(j.next h).paint 1 - x.s.paint 1| = 1;simp
  rw [eq]
  change Close _ ((Nat.card (j.ground x):ℝ)*_) (Nat.card ((j.next h).roof (· = x)))
  rw [roof_card,shareCount_eq,ground_card,next_echo,div_pow]
  rw [show j.echo*(p.copies:ℝ)*(4^8/x.s.P^8)=((4:ℝ)^8*j.echo)*(p.copies/x.s.P^8) by
    show j.echo*(p.copies:ℝ)*(4^8/x.s.P^8)=_
    ring]
  exact (x.s.shares_close.symm.widen (pow_le_pow_of_le_one p.s_rule.1.le p.s1 (by decide))).mul_left (by positivity)
set_option maxRecDepth 4096 in
lemma forward (h:j.Open) (X Z:Mask p)
    (bal:Close (p.e.s^10) (shareCount X) (shareCount Z)) :
    (j.attic Z).Sends ((j.next h).attic X) Hue.red.tag:=by
  have eq:1+(j.attic Z).jump ((j.next h).attic X)=4:=by
    rw [Bobbin.ratio]
    change (j.next h).Q/j.Q=_
    rw [j.next_Q,mul_div_cancel_right₀ _ j.Qpos.ne']
  refine ⟨by linarith only [eq],by linarith only [eq],j.paint_next h,?_⟩
  rw [eq]
  change Close _ ((Nat.card (j.roof Z):ℝ)*_) (Nat.card ((j.next h).roof X))
  rw [roof_card,roof_card,next_echo,mul_comm _ ((4:ℝ)^8),←mul_assoc]
  exact bal.symm.mul_left (by positivity)
end Layer
end OAI.NumberTheory.EllipticRank.Geo
end
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open FW Housing
open scoped Classical
variable {p:Stage}
namespace Bobbin
variable (X Z:Bobbin p)
abbrev drum (a:Tag):Panel p.e p.stock where
  I:=X.xs
  R:=Z.xs
  J:=Unit
  T:=Unit
  tile:=id
  X i _:={i.val}
  Z r _:={r.val}
  Y r i _:={Sum.inl (i.val,r.val,a)}
  z:=X.cell.z
  t:=X.jump Z
  tag:=X.cell.tag
  shift:=Z.cell.tag - X.cell.tag
  active:=a
  w:=X.cell.box.w
  c _:=X.cell.box.c
  b _:=Z.cell.box.c - X.cell.box.c
  fx _ _:=0
  fy _ _:=0
  fz _ _:=0
set_option maxRecDepth 4096 in
private lemma singletonWeight (x:Slot p) :
    p.stock.weight {x}=x.booth.payload:=by
  rw [Stock.weight,finsum_eq_single _ x]
  · simp
  · intro y ne;simp [ne]
namespace Sends
variable {X Z:Bobbin p} {a:Tag} (h:X.Sends Z a)
include h
set_option maxRecDepth 4096 in
lemma valid (hne:X.xs.Nonempty) :
    (X.drum Z a).Valid (X.line Z a) where
  z_lo:=X.good.z_lo
  z_hi:=X.good.z_hi
  t_lo:=le_trans (p.s40.trans (by norm_num)) h.lo
  t_hi:=h.hi
  tag_bdd:=X.good.tag_bdd
  shift_bdd:=h.plug.shift_bdd
  shift_step:=h.active
  shift_zero:=by change Z.cell.tag 0 - X.cell.tag 0=0;rw [X.zero,Z.zero,sub_self]
  w_lo:=X.good.lo
  w_hi i:=(X.good.hi i).trans (by rw [p.dust_rule];exact p.sPow _)
  c_near _ i:=(X.good.near i).trans (by rw [p.dust_rule];exact p.sPow _)
  b_near _:=X.shift_near Z
  cols u:=by
    apply le_trans _ (X.many hne)
    change (Nat.card {j:Unit // j=u}:ℝ)≤1
    exact_mod_cast Nat.card_unique (α:={j:Unit // j=u}) |>.le
  rows:=by
    rw [mul_assoc]
    exact (h.rows.up.widen (pow_le_pow_of_le_one p.s_rule.1.le p.s1 (by decide))).lower
  room i _:=by
    change Up _ (p.stock.weight {i.val}) X.cell.payload
    rw [singletonWeight,X.same _ i.property]
    exact (Up.refl (X.good.payload_pos p.valid).le).widen (by rw [p.margin_rule];exact (pow_pos p.s_rule.1 _).le)
  inside_x i _:=Set.singleton_subset_iff.mpr i.property
  inside_y r i _:=Set.singleton_subset_iff.mpr ⟨_,i.property,_,r.property,rfl⟩
  inside_z r _:=Set.singleton_subset_iff.mpr r.property
  full x hx:=⟨⟨x,hx⟩,(),rfl⟩
  interchange_x _ _ _ _ _ _ h1 h2:=by rw [Eq.trans h1 (Eq.symm h2)];exact id
  interchange_y _ _ _ _ _ _ _ h1 h2:=by rw [Eq.trans h1 (Eq.symm h2)];exact id
  interchange_z _ _ _ _ _ _ h1 h2:=by rw [Eq.trans h1 (Eq.symm h2)];exact id
  match_edge i r _ _ _ _ hx hy hz:=by
    rw [Set.mem_singleton_iff.mp hx,Set.mem_singleton_iff.mp hz,Set.mem_singleton_iff.mp hy]
    exact ⟨i.property,r.property,rfl⟩
  cover_x i _ q hq:=by
    refine ⟨i.val,rfl,?_⟩
    rw [stock_place,X.same _ i.property]
    refine ⟨rfl,fun j=>(hq j).trans ?_⟩
    gcongr
    exact mul_le_of_le_one_left ((one_div_pos.mpr ((pow_pos p.zPos 1).trans_le (p.zM (by decide)))).le.trans (X.good.lo j)) (sub_le_self _ (by rw [p.margin_rule];exact (pow_pos p.s_rule.1 _).le))
  cover_y r i _ q hq:=by
    refine ⟨_,rfl,?_⟩
    rw [h.brick i.property r.property]
    refine ⟨rfl,rfl,fun j=>(hq j).trans ?_⟩
    gcongr
    exact mul_le_of_le_one_left (mul_nonneg ((by norm_num:(0:ℝ)≤1/4).trans h.lo) ((one_div_pos.mpr ((pow_pos p.zPos 1).trans_le (p.zM (by decide)))).le.trans (X.good.lo j)))
      (sub_le_self _ (by rw [p.margin_rule];exact (pow_pos p.s_rule.1 _).le))
  cover_z r _ q hq:=by
    refine ⟨r.val,rfl,?_⟩
    rw [stock_place,Z.same _ r.property]
    refine ⟨(add_sub_cancel _ _).symm,fun j => ?_⟩
    have t:=hq j
    change |q j - (X.cell.box.c j+(Z.cell.box.c j - X.cell.box.c j))| ≤ _ at t
    rw [add_sub_cancel] at t
    apply t.trans
    gcongr
    exact X.width_ge Z j
  fx_cont _:=continuous_const
  fy_cont _:=continuous_const
  fz_cont _:=continuous_const
  score_eq _ _ _:=add_zero 0
  select:=by
    rintro i ⟨⟩ r i' ⟨⟩ r' ⟨⟩ ⟨_,rfl,_,rfl,_,rfl,-,-,e⟩ _ _ _ _ _ _
    have eq:=Sum.inl.inj e
    exact ⟨Subtype.ext (congrArg Prod.fst eq.symm),
      Subtype.ext (congrArg (fun v=>v.2.1) eq),rfl,rfl⟩
set_option maxRecDepth 4096 in
lemma packed:(X.line Z a).Packed p.e:=by
  by_cases hx:X.xs.Nonempty
  · exact Piece.packed h.good _ (h.valid hx)
  rw [Set.not_nonempty_iff_eq_empty] at hx
  have hz:Z.xs = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    intro g
    have pos:0<(Nat.card Z.xs:ℝ):=by
      exact_mod_cast Nat.card_pos_iff.mpr ⟨g.to_subtype,inferInstance⟩
    have e:=h.rows.down.pos pos
    rw [hx] at e
    simp at e
  let P:Empty→Piece p.stock:=Empty.elim
  have e:X.line Z a=Piece.union P:=by
    apply Piece.ext <;> ext <;> simp [line,Piece.union,hx,hz]
  rw [e]
  exact Piece.Packed.union (fun k=>k.elim) { x:=by rintro ⟨⟩,y:=by rintro ⟨⟩,z:=by rintro ⟨⟩ }
end Sends
end Bobbin
end OAI.NumberTheory.EllipticRank.Geo
end
section
namespace OAI.NumberTheory.RankCircuits.NSA.Pin21
noncomputable section
open ShelfModel Transfer Transfer.Prog
universe u v
variable {Γ:Type u} {C:Context Γ}
lemma finiteAt {I:Obj.{v}} {a:Γ→Type v} (h:Val C I a) :
    Rel C (IsHFinite I) (fun t=>Finite (a t)) :=
  ⟨fun g=>rep_finite (h.get g)⟩
lemma truthAt {x:Hy Prop} {a:Γ→Prop} (h:Val C x a) :
    Rel C (Truth x) a:=⟨fun g=>rep_truth (h.get g)⟩
lemma ltAt {α:Type v} [LT α] {x y:Hy α} {a b:Γ→α}
    (h:Val C x (a:=fun _=>α) a) (k:Val C y (a:=fun _=>α) b) :
    Rel C (x<y) (fun t=>a t<b t):=⟨fun g=>plt (h.get g) (k.get g)⟩
lemma leAt {α:Type v} [LE α] {x y:Hy α} {a b:Γ→α}
    (h:Val C x (a:=fun _=>α) a) (k:Val C y (a:=fun _=>α) b) :
    Rel C (x≤y) (fun t=>a t≤b t):=⟨fun g=>ple (h.get g) (k.get g)⟩
open HMeasure
lemma evalAt {I:Obj.{v}} {a:Γ→Type v} (h:Val C I a)
    {m:HMeasure I} {M:∀ i,FMeasure (a i)}
    (w:Val C m (a:=fun t=>FMeasure (a t)) M)
    {f:I→fixed ℝ} {F:Sigma a→ℝ}
    (k:∀ x,Val (extend C x h) (f x) (a:=fun _=>ℝ) F) :
    Val C (heval m f) (a:=fun _=>ℝ) (fun t=>(M t).eval (fun y=>F ⟨t,y⟩)):=by
  constructor
  intro j s g
  exact rep_heval (h.get g) (w.get g) f (fun i y=>F ⟨s i,y⟩)
    (fun x r y e=>(k x).get (s:=fun i=>⟨s (r i),y i⟩) ⟨C.ext g r,e⟩)
abbrev askAt (C:Context Γ) (p:Prop)
   (d:Claim C p:=by
     constructor
     repeat' first
       | apply here | apply hereD | apply here1 | apply here2
       | (solve | repeat' first | apply here | apply hereD | apply backV | rfl)
       | apply constV | apply emptyV | apply pushV
       | apply typeV | apply dataD | apply mapV | apply mapV₂
       | apply evalAt
       | apply ltAt | apply leAt | apply finiteAt | apply truthAt
       | apply propV | apply eqV | apply andV | apply orV
       | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV
       | apply everyV | apply someV
       | (intro;apply laterV)
       | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
     all_goals try rfl
     all_goals try (simp only [Sigma.casesOn];rfl)
     all_goals try (solve | exact here1 | exact here2 | exact prev here | exact prev (prev here))
     all_goals try rfl):=d
end
end OAI.NumberTheory.RankCircuits.NSA.Pin21
end
