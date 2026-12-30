import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Sharp_Protocols_IField
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P035
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P036
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P037
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P043
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P045
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm.P046
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Basic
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
namespace OAI.NumberTheory.RFS.Blocks
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Set (Iic)
open scoped unitInterval
universe u
variable {L:Type u} [RankLat L] {ι:Type} [Fintype ι]
variable (b:Blocks L ι)
abbrev Product:=WProd (fun i=>Iic (b.block i)) fun _=>⟨1,one_pos⟩
def assembleCut (A:b.Product):L := ⨆ i,(A i:L)
lemma assembleCut_eq_glue (A:b.Product):b.assembleCut A=b.glue fun i=>A i :=
  iSup_congr fun i=>(inf_eq_right.mpr (A i).property).symm
lemma split_assembleCut (A:b.Product):b.Split (b.assembleCut A):=by
  rw [assembleCut_eq_glue]
  apply split_glue
lemma block_inf_assembleCut (i:ι) (A:b.Product):b.block i⊓b.assembleCut A=A i:=by
  rw [assembleCut_eq_glue,block_inf_glue]
  exact inf_eq_right.mpr (A i).property
lemma embed_assembleCut:Embed 1 b.assembleCut where
  nonneg:=zero_le_one
  top:=b.cover
  mono _ _ h:=iSup_mono fun i=>h i
  len_eq A:=by
    rw [assembleCut,b.len_iSup fun i=>(A i).property,WProd.len_eq]
    simp [len_Iic]
  inf A B:=(b.iSup_inf (fun i=>(A i).property) (fun i=>(B i).property)).symm
variable [FlagTheory.{u}]
def incl (x:F b.Product):F L:=pushF b.assembleCut x
lemma cut_incl (x:F b.Product) (t:ℝ) :
    cut (b.incl x) t=b.assembleCut (cut x t) :=
  b.embed_assembleCut.toPush.cut_push x t
lemma fits_incl (x:F b.Product):b.Fits (b.incl x):=by
  intro t
  rw [cut_incl]
  apply split_assembleCut
@[simp] lemma restr_incl (i:ι) (x:F b.Product) :
    restr (b.block i) (b.incl x)=WProd.get x i:=by
  refine cut_ext fun t=>Subtype.ext ?_
  rw [coe_cut_restr,cut_incl,block_inf_assembleCut,WProd.cut_get]
@[simp] lemma restr_mix (x:ι→F L) (i:ι) :
    restr (b.block i) (b.mix x)=restr (b.block i) (x i):=by
  refine cut_ext fun t=>Subtype.ext ?_
  rw [coe_cut_restr,cut_mix,block_inf_glue,coe_cut_restr]
@[simp] lemma restr_add (x:F L) (s:ι→ℝ) (i:ι) :
    restr (b.block i) (b.add x s)=shift (restr (b.block i) x) (s i):=by
  simp [add]
@[simp] lemma restr_flag (s:ι→ℝ) (i:ι) :
    restr (b.block i) (b.flag s)=anchor (s i):=by
  simp [flag]
lemma Fits.le_iff {b:Blocks L ι} {x y} (hx:b.Fits x) :
    x≤y ↔ ∀ i,restr (b.block i) x≤restr (b.block i) y:=by
  refine ⟨fun h i=>monotone_restr _ h,fun h=>le_iff_cut.mpr fun t =>
    (hx t).le_iff.mpr fun i => ?_⟩
  rw [← coe_cut_restr, ← coe_cut_restr]
  exact cut_mono (h i) t
lemma Fits.ext_restr {b:Blocks L ι} {x y} (hx:b.Fits x) (hy:b.Fits y)
    (h:∀ i,restr (b.block i) x=restr (b.block i) y):x=y :=
  le_antisymm (hx.le_iff.mpr fun i=>(h i).le) (hy.le_iff.mpr fun i=>(h i).ge)
lemma incl_join (x:ι→F L) :
    b.incl (WProd.join fun i=>restr (b.block i) (x i))=b.mix x :=
  (b.fits_incl _).ext_restr (b.fits_mix _) fun i=>by simp
lemma Fits.exists_incl {b:Blocks L ι} {x} (hx:b.Fits x) :
    ∃ x',b.incl x'=x :=
  ⟨_,(b.incl_join _).trans hx.mix_const⟩
section
variable {b} {x y:F L}
lemma Fits.len_eq (hx:b.Fits x) :
    len x = ∑ i,len (restr (b.block i) x):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.toGrade.len_push x).trans (one_mul _)).trans ?_
  simpa using WProd.len_get x
lemma Fits.size_sq (hx:b.Fits x) :
    size x^2 = ∑ i,size (restr (b.block i) x)^2:=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.toGrade.size_push_sq x).trans (one_mul _)).trans ?_
  simpa using WProd.size_sq_get x
lemma Fits.gap_eq (hx:b.Fits x) (hy:b.Fits y) :
    gap x y = ∑ i,gap (restr (b.block i) x) (restr (b.block i) y):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  obtain ⟨y,rfl⟩:=hy.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.gap_push x y).trans (one_mul _)).trans ?_
  simpa using WProd.gap_get x y
lemma Fits.pair_eq (hx:b.Fits x) (hy:b.Fits y) :
    pair x y = ∑ i,pair (restr (b.block i) x) (restr (b.block i) y):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  obtain ⟨y,rfl⟩:=hy.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.pair_push x y).trans (one_mul _)).trans ?_
  simpa using WProd.pair_get x y
lemma Fits.dist_sq (hx:b.Fits x) (hy:b.Fits y) :
    dist x y^2 = ∑ i,dist (restr (b.block i) x) (restr (b.block i) y)^2:=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  obtain ⟨y,rfl⟩:=hy.exists_incl
  simp_rw [restr_incl]
  refine ((b.embed_assembleCut.dist_push_sq x y).trans (one_mul _)).trans ?_
  simpa using WProd.dist_sq_get x y
lemma Fits.d1_eq (hx:b.Fits x) (hy:b.Fits y) :
    d1 x y = ∑ i,d1 (restr (b.block i) x) (restr (b.block i) y):=by
  simp_rw [Conjectures.Bsd.SeedC03.HeckeWeil.AR.d1_eq,hx.gap_eq hy,hy.gap_eq hx,Finset.sum_add_distrib]
lemma Fits.inf (hx:b.Fits x) (hy:b.Fits y):b.Fits (x⊓y):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  obtain ⟨y,rfl⟩:=hy.exists_incl
  rw [← show b.incl (x⊓y)=b.incl x⊓b.incl y from
    b.embed_assembleCut.push_inf x y]
  apply fits_incl
lemma Fits.sup (hx:b.Fits x) (hy:b.Fits y):b.Fits (x⊔y):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  obtain ⟨y,rfl⟩:=hy.exists_incl
  rw [← show b.incl (x⊔y)=b.incl x⊔b.incl y from
    b.embed_assembleCut.push_sup x y]
  apply fits_incl
lemma Fits.restr_sup (hx:b.Fits x) (hy:b.Fits y) (i:ι) :
    restr (b.block i) (x⊔y)=restr (b.block i) x⊔restr (b.block i) y:=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  obtain ⟨y,rfl⟩:=hy.exists_incl
  rw [← show b.incl (x⊔y)=b.incl x⊔b.incl y from
    b.embed_assembleCut.push_sup x y]
  simp
lemma Fits.cadd (hx:b.Fits x) (hy:b.Fits y):b.Fits (cadd x y):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  obtain ⟨y,rfl⟩:=hy.exists_incl
  rw [← show b.incl (cadd x y)=cadd (b.incl x) (b.incl y) from
    b.embed_assembleCut.push_cadd x y]
  apply fits_incl
lemma Fits.restr_cadd (hx:b.Fits x) (hy:b.Fits y) (i:ι) :
    restr (b.block i) (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y)=Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd (restr (b.block i) x) (restr (b.block i) y):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  obtain ⟨y,rfl⟩:=hy.exists_incl
  rw [← show b.incl (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y)=Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd (b.incl x) (b.incl y) from
    b.embed_assembleCut.push_cadd x y]
  simp
lemma Fits.chord (hx:b.Fits x) (hy:b.Fits y) (t:I):b.Fits (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  obtain ⟨y,rfl⟩:=hy.exists_incl
  rw [← show b.incl (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x y t)=Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (b.incl x) (b.incl y) t from
    b.embed_assembleCut.push_chord x y t]
  apply fits_incl
lemma Fits.dil (hx:b.Fits x) (s:ℝ):b.Fits (dil s x):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  rw [← show b.incl (dil s x)=dil s (b.incl x) from
    b.embed_assembleCut.toPush.push_dil s x]
  apply fits_incl
lemma Fits.clip (hx:b.Fits x) (s t:ℝ):b.Fits (clip x s t):=by
  obtain ⟨x,rfl⟩:=hx.exists_incl
  rw [← show b.incl (clip x s t)=clip (b.incl x) s t from
    b.embed_assembleCut.toPush.push_clip x s t]
  apply fits_incl
end
lemma mix_cadd {x y:ι→F L} (hx:∀ i,b.Fits (x i)) (hy:∀ i,b.Fits (y i)) :
    b.mix (fun i=>cadd (x i) (y i))=cadd (b.mix x) (b.mix y):=by
  refine (b.fits_mix _).ext_restr ((b.fits_mix _).cadd (b.fits_mix _)) fun i => ?_
  simp only [(b.fits_mix _).restr_cadd (b.fits_mix _),restr_mix,(hx i).restr_cadd (hy i)]
section
variable {x y:F L} {b}
lemma Fits.add_eq_cadd (hx:b.Fits x) (s:ι→ℝ) :
    b.add x s=Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x (b.flag s):=by
  simpa [add,hx.mix_const,flag] using b.mix_cadd (fun _=>hx) (fun i=>b.fits_anchor (s i))
lemma Fits.cadd_add_right (hx:b.Fits x) (hy:b.Fits y) (s:ι→ℝ) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x (b.add y s)=b.add (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) s:=by
  refine (hx.cadd (b.fits_add _ _)).ext_restr (b.fits_add _ _) fun i => ?_
  rw [hx.restr_cadd (b.fits_add _ _),restr_add,restr_add,hx.restr_cadd hy,cadd_shift_right]
lemma Fits.gap_add (hx:b.Fits x) (hy:b.Fits y) (s:ι→ℝ) :
    gap (b.add x s) (b.add y s)=gap x y:=by
  rw [(b.fits_add _ _).gap_eq (b.fits_add _ _),hx.gap_eq hy]
  simp
lemma Fits.pair_add (hx:b.Fits x) (hy:b.Fits y) (s:ι→ℝ) :
    pair (b.add x s) y=pair x y+pair (b.flag s) y:=by
  rw [(b.fits_add _ _).pair_eq hy,hx.pair_eq hy,(b.fits_flag _).pair_eq hy]
  simp [pair_shift_left,Finset.sum_add_distrib]
end
lemma add_anchor (t:ℝ) (s:ι→ℝ):b.add (anchor t) s=shift (b.flag s) t:=by
  rw [(b.fits_anchor _).add_eq_cadd,anchor_cadd]
lemma mono_add (s:ι→ℝ):Monotone (fun x=>b.add x s) :=
  fun _ _ h=>b.mono_mix fun _=>shift_mono _ h
lemma add_shift (x:F L) (t:ℝ) (s:ι→ℝ) :
    b.add (shift x t) s=shift (b.add x s) t:=by
  simp [add,shift_shift,shift_mix,add_comm]
end OAI.NumberTheory.RFS.Blocks
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Set
open scoped unitInterval
universe u
variable {L:Type u} [RankLat L]
structure Link (dom:Set L) where
  lattice:IsSublattice dom
  top_mem:⊤ ∈ dom
  bot_mem:⊥ ∈ dom
  fee:L→L→ℝ
  bot:fee ⊥ ⊥ = 0
  top:fee ⊤ ⊤ = 0
  bound {a b}:a∈dom→b∈dom → |len a - len b| ≤ fee a b
  submod {a b c d}:a∈dom→b∈dom→c∈dom→d∈dom →
    fee (a⊓c) (b⊓d)+fee (a⊔c) (b⊔d)≤fee a b+fee c d
namespace Link
variable {D:Set L} (p:Link D)
lemma nonneg {a b} (ha:a∈D) (hb:b∈D):0≤p.fee a b :=
  (abs_nonneg _).trans (p.bound ha hb)
structure Free (a b:L):Prop where
  left:a∈D
  right:b∈D
  zero:p.fee a b=0
lemma free_top:p.Free ⊤ ⊤ := ⟨p.top_mem,p.top_mem,p.top⟩
lemma free_bot:p.Free ⊥ ⊥ := ⟨p.bot_mem,p.bot_mem,p.bot⟩
variable {p} {a b c d:L}
lemma Free.len_eq (h:p.Free a b):len a=len b :=
  sub_eq_zero.mp (abs_nonpos_iff.mp ((p.bound h.left h.right).trans h.zero.le))
lemma Free.lattice (h:p.Free a b) (k:p.Free c d) :
    p.Free (a⊓c) (b⊓d)∧p.Free (a⊔c) (b⊔d):=by
  have i:=p.lattice.infClosed h.left k.left
  have i':=p.lattice.infClosed h.right k.right
  have j:=p.lattice.supClosed h.left k.left
  have j':=p.lattice.supClosed h.right k.right
  have l:=p.submod h.left h.right k.left k.right
  rw [h.zero,k.zero] at l
  exact ⟨⟨i,i',by linarith [p.nonneg i i',p.nonneg j j']⟩,
    ⟨j,j',by linarith [p.nonneg i i',p.nonneg j j']⟩⟩
variable [FlagTheory.{u}] (p)
def Match (x y:F L):Prop:=∀ t,p.Free (cut x t) (cut y t)
def cost (x y:F L):ℝ := ∫ t,p.fee (cut x t) (cut y t)
variable {x y z w:F L} {p}
lemma Match.len_eq (h:p.Match x y):len x=len y:=by
  rw [len_eq_cut,len_eq_cut]
  simp_rw [tailLen,fun t=>(h t).len_eq]
lemma Match.cost (h:p.Match x y):p.cost x y=0:=by
  simp [Link.cost,fun t=>(h t).zero]
lemma Match.shift (h:p.Match x y) (r:ℝ):p.Match (shift x r) (shift y r) :=
  fun t=>by rw [cut_shift,cut_shift];exact h _
lemma Match.inf (h:p.Match x y) (k:p.Match z w):p.Match (x⊓z) (y⊓w) :=
  fun t=>by rw [cut_inf,cut_inf];exact ((h t).lattice (k t)).1
lemma Match.sup (h:p.Match x y) (k:p.Match z w):p.Match (x⊔z) (y⊔w) :=
  fun t=>by rw [cut_sup,cut_sup];exact ((h t).lattice (k t)).2
variable (p)
lemma cost_shift (r:ℝ) (x y:F L):p.cost (shift x r) (shift y r)=p.cost x y:=by
  simp_rw [cost,cut_shift]
  exact integral_sub_right_eq_self (fun t=>p.fee (cut x t) (cut y t)) _
lemma cost_dil {r:ℝ} (hr:0<r) (x y:F L) :
    p.cost (dil r x) (dil r y)=r*p.cost x y:=by
  simp_rw [cost,cut_dil hr]
  simpa only [abs_of_pos hr,smul_eq_mul] using
    Measure.integral_comp_div (fun t=>p.fee (cut x t) (cut y t)) r
private abbrev Duo (L:Type u):=WProd (fun _:Bool=>L) (fun _=>⟨1,one_pos⟩)
private def bothCut (a b:L):Duo L:=WProd.mk (fun i=>if i then b else a)
private def both (x y:F L):F (Duo L):=WProd.join (fun i=>if i then y else x)
private lemma both_cut (x y:F L) (t:ℝ) :
    cut (both x y) t=bothCut (cut x t) (cut y t):=by
  rw [both,WProd.cut_join]
  exact WProd.ext (by rintro (_|_) <;> rfl)
private lemma both_chord (x y z w:F L) (t:I) :
    both (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x z t) (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord y w t)=Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (both x y) (both z w) t:=by
  apply WProd.get_ext
  rintro (_|_) <;> rw [both,WProd.get_join,WProd.get_chord,
    both,both,WProd.get_join,WProd.get_join] <;> rfl
lemma cost_chord (hx:SimpleOn D x) (hy:SimpleOn D y)
    (hz:SimpleOn D z) (hw:SimpleOn D w) (t:I) :
    p.cost (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x z t) (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord y w t) ≤
      (1 - (t:ℝ))*p.cost x y+t*p.cost z w:=by
  let U:Set (Duo L):={a | ∀ i,a i∈D}
  have hU:IsSublattice U :=
    ⟨fun _ ha _ hb i=>p.lattice.supClosed (ha i) (hb i),
     fun _ ha _ hb i=>p.lattice.infClosed (ha i) (hb i)⟩
  have s {x y} (hx:SimpleOn D x) (hy:SimpleOn D y):SimpleOn U (both x y):=by
    constructor
    · apply (hx.simple.finite.image2 bothCut hy.simple.finite).subset
      rintro _ ⟨r,rfl⟩
      rw [both_cut]
      exact mem_image2_of_mem (mem_range_self _) (mem_range_self _)
    · intro r
      rw [both_cut]
      rintro (_|_)
      · exact hx.mem r
      · exact hy.mem r
  let f (a:Duo L):=p.fee (a false) (a true)
  have e (x y):p.cost x y=spread f (both x y):=by
    rw [spread_eq_integral (show f ⊤ = 0 from p.top)]
    simp_rw [both_cut]
    rfl
  rw [e,e,e,both_chord]
  exact (s hx hy).spread_chord_le (s hz hw) hU p.bot
    (fun _ ha _ hb=>p.submod (ha _) (ha _) (hb _) (hb _)) t
end Link
end Terminal
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable {I J:Set ℕ}
lemma Gate.Addr.agree {g:Gate} {p:Equiv.Perm ℕ} (h:g.Addr p)
    {I J:Set ℕ} (hIJ:∀ i,i∈I↔p i∈J) (x y:TapeBits) :
    Agree I x y↔Agree J (g x) (g y):=by
  constructor
  · intro e j hj
    obtain ⟨i,rfl⟩:=p.surjective j
    rw [h,h]
    exact e i ((hIJ i).mpr hj)
  · intro e i hi
    rw [← h x i, ← h y i]
    exact e _ ((hIJ i).mp hi)
namespace Meter
variable {X:Type*} [Flags X] (m:Meter X)
lemma act_dial_single {g:Gate} {i j:ℕ}
    (pos:∀ x y,Agree {i} x y↔Agree {j} (g x) (g y))
    (neg:∀ x y,Agree {i}ᶜ x y↔Agree {j}ᶜ (g x) (g y)) (t:ℝ) :
    m.act g (m.dial (Finsupp.single i t))=m.dial (Finsupp.single j t):=by
  rcases le_total 0 t with ht|ht
  · have e (k):Finsupp.single k t=t•ones {k}:=by simp [Finsupp.smul_single]
    rw [e,e,m.dial_smul ht,m.dial_smul ht,act,gateAct_dil,
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k):Finsupp.single k t=(-t) • -ones {k}:=by
      simp [Finsupp.smul_single]
    rw [e,e,m.dial_smul (neg_nonneg.mpr ht),m.dial_smul (neg_nonneg.mpr ht),
      act,gateAct_dil,m.neg {i} {j} g (by simpa using neg)]
lemma act_dial_emb {g:Gate} (a:Vec) (e:ℕ ↪ ℕ)
    (h:∀ i∈a.support, ∀ t:ℝ,
      m.act g (m.dial (Finsupp.single i t))=m.dial (Finsupp.single (e i) t)) :
    m.act g (m.dial a)=m.dial (a.embDomain e):=by
  have aux (S:Finset ℕ) (hs:S ⊆ a.support) :
      let b := ∑ i∈S,Finsupp.single i (a i)
      m.act g (m.dial b)=m.dial (b.embDomain e):=by
    dsimp only
    induction S using Finset.induction_on with
    | empty=>simp [m.dial_zero]
    | @insert i S hi ih =>
      obtain ⟨hi',hs⟩:=Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hi,Finsupp.embDomain_add,Finsupp.embDomain_single,
        m.dial_add,m.dial_add]
      rw [← h i hi', ← ih hs]
      exact gateAct_cadd ..
  have eq : ∑ i∈a.support,Finsupp.single i (a i)=a:=Finsupp.sum_single _
  simpa only [eq] using aux a.support Finset.Subset.rfl
lemma act_addr {g:Gate} {p:Equiv.Perm ℕ} (hg:g.Addr p) (a:Vec) :
    m.act g (m.dial a)=m.dial (a.embDomain p.toEmbedding):=by
  apply m.act_dial_emb
  intro i _ t
  apply m.act_dial_single <;> exact hg.agree (fun _=>by simp)
lemma act_eval_addr {g:Gate} {p:Equiv.Perm ℕ} (hg:g.Addr p) (z:Chamber) :
    m.act g (m.eval z)=m.eval (z.rename p.toEmbedding):=by
  simp only [eval,Chamber.gate_rename,Chamber.vec_rename, ← m.act_addr hg]
  rw [act, ← gateAct_mul,hg.mul_eq,gateAct_mul]
lemma realize_rename (e f:ℕ ↪ ℕ) (S:Finset ℕ) :
    ∃ g:Gate,g.On (e '' (S:Set ℕ) ∪ f '' (S:Set ℕ)) ∧
      ∀ z:Chamber,z.On S→m.act g (m.eval (z.rename e))=m.eval (z.rename f):=by
  obtain ⟨g,o,p,a,h⟩:=Gate.exists_addr_between e f S.finite_toSet
  exact ⟨g,o,fun z hz=>by
    rw [m.act_eval_addr a, ← Chamber.rename_trans,hz.rename_congr
      (show EqOn (e.trans p.toEmbedding) f S from fun _ hi=>h _ hi)]⟩
lemma realize_rename_id (e:ℕ ↪ ℕ) (S:Finset ℕ) :
    ∃ g:Gate,g.On ((S:Set ℕ) ∪ e '' (S:Set ℕ)) ∧
      ∀ z:Chamber,z.On S→m.act g (m.eval z)=m.eval (z.rename e):=by
  simpa using m.realize_rename (.refl ℕ) e S
lemma act_dial_disjoint {g:Gate} (hg:g.On I) (a:Vec)
    (d:Disjoint I (a.support:Set ℕ)):m.act g (m.dial a)=m.dial a:=by
  have emb:=m.act_dial_emb (g:=g) a (.refl ℕ)
  rw [Finsupp.embDomain_refl] at emb
  apply emb
  intro i hi t
  change _=m.dial (Finsupp.single i t)
  have sub:I ⊆ {i}ᶜ:=fun j hj h=>disjoint_left.mp d hj (mem_singleton_iff.mp h ▸ hi)
  have out:=hg.mono sub
  apply m.act_dial_single
  · intro x y
    exact forall₂_congr fun k hk=>by
      rw [out.out _ (not_not.mpr hk),out.out _ (not_not.mpr hk)]
  · exact out.agree_iff
lemma act_eval_disjoint {g:Gate} {z:Chamber} (hg:g.On I) (hz:z.On J)
    (d:Disjoint I J):m.act g (m.eval z)=m.eval z:=by
  have h:=m.act_dial_disjoint hg z.vec (d.mono_right hz.support)
  rw [eval,act, ← gateAct_mul,(hg.commute hz.gate d).eq,gateAct_mul]
  exact congrArg _ h
variable {m} {x y:X}
lemma Ch.fixed {g:Gate} (h:m.Ch J x) (hg:g.On I) (d:Disjoint I J) :
    m.act g x=x:=by
  obtain ⟨_,hz,rfl⟩:=h
  exact m.act_eval_disjoint hg hz d
end Meter
namespace Chamber
def combine (x y:Chamber):Chamber:=⟨x.gate*y.gate,x.vec+y.vec⟩
lemma On.combine {x y:Chamber} (hx:x.On I) (hy:y.On J) :
    (x.combine y).On (I ∪ J) where
  gate:=(hx.gate.mono subset_union_left).mul (hy.gate.mono subset_union_right)
  support:=(Finset.coe_subset.mpr Finsupp.support_add).trans
    (by rw [Finset.coe_union];exact union_subset_union hx.support hy.support)
end Chamber
namespace Meter
variable {X:Type*} [Flags X] (m:Meter X)
variable {x y:Chamber}
lemma eval_combine_left (hx:x.On I) (hy:y.On J) (d:Disjoint I J) :
    m.act (x.combine y).gate (m.dial x.vec)=m.eval x:=by
  change gateAct _ (_*_) _=_
  rw [gateAct_mul,eval]
  exact congrArg _ (m.act_dial_disjoint hy.gate x.vec (d.symm.mono_right hx.support))
lemma eval_combine_right (hx:x.On I) (hy:y.On J) (d:Disjoint I J) :
    m.act (x.combine y).gate (m.dial y.vec)=m.eval y:=by
  change gateAct _ (_*_) _=_
  rw [gateAct_mul]
  exact m.act_eval_disjoint hx.gate hy d
lemma eval_combine (hx:x.On I) (hy:y.On J) (d:Disjoint I J) :
    m.eval (x.combine y)=cadd (m.eval x) (m.eval y):=by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d,
    act, ← gateAct_cadd, ← m.dial_add]
  rfl
lemma pair_eval_disjoint (hx:x.On I) (hy:y.On J) (d:Disjoint I J) :
    pair (m.eval x) (m.eval y)=0:=by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d,pair_gateAct]
  exact m.pair_dial_of_disjoint (Finset.disjoint_coe.mp (d.mono hx.support hy.support))
lemma dist_eval_rename (x y:Chamber) (e:ℕ ↪ ℕ) :
    dist (m.eval (x.rename e)) (m.eval (y.rename e))=dist (m.eval x) (m.eval y):=by
  obtain ⟨g, -, h⟩:=m.realize_rename_id e (x.bits ∪ y.bits)
  rw [← h x (x.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_left)),
    ← h y (y.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_right)),dist_gateAct]
lemma ch_eval (hx:x.On I):m.Ch I (m.eval x):=⟨_,hx,rfl⟩
lemma ch_dial (a:Vec) (h : ↑a.support ⊆ I):m.Ch I (m.dial a) :=
  ⟨⟨1,a⟩,⟨Gate.on_one _,h⟩,m.eval_one a⟩
lemma ch_zero (I:Set ℕ):m.Ch I 0 :=
  m.dial_zero ▸ m.ch_dial 0 (by simp)
variable {m} {x y:X}
lemma Ch.mono (hx:m.Ch I x) (le:I ⊆ J):m.Ch J x:=by
  obtain ⟨_,h,rfl⟩:=hx
  exact m.ch_eval (h.mono le)
lemma Ch.dil (hx:m.Ch I x) (s:ℝ):m.Ch I (dil s x):=by
  rcases le_total s 0 with h|h
  · rw [dil_nonpos h];exact m.ch_zero I
  obtain ⟨z,hz,rfl⟩:=hx
  rw [m.dil_eval h]
  exact m.ch_eval ⟨hz.gate,(Finset.coe_subset.mpr Finsupp.support_smul).trans hz.support⟩
lemma Ch.act (hx:m.Ch I x) {g:Gate} (hg:g.On I):m.Ch I (m.act g x):=by
  obtain ⟨_,h,rfl⟩:=hx
  rw [m.act_eval]
  exact m.ch_eval ⟨hg.mul h.gate,h.support⟩
lemma Ch.cadd (hx:m.Ch I x) (hy:m.Ch J y) (d:Disjoint I J) :
    m.Ch (I ∪ J) (cadd x y):=by
  obtain ⟨_,h,rfl⟩:=hx
  obtain ⟨_,k,rfl⟩:=hy
  rw [← m.eval_combine h k d]
  exact m.ch_eval (h.combine k)
lemma Ch.pair_eq_zero (hx:m.Ch I x) (hy:m.Ch J y) (d:Disjoint I J) :
    pair x y=0:=by
  obtain ⟨_,h,rfl⟩:=hx
  obtain ⟨_,k,rfl⟩:=hy
  exact m.pair_eval_disjoint h k d
lemma Tensor.dist_sq {x' y':X} (t:m.Tensor) (d:Disjoint I J)
    (hx:m.Ch I x) (hx':m.Ch I x') (hy:m.Ch J y) (hy':m.Ch J y') :
    dist (cadd x y) (cadd x' y')^2=dist x x'^2+dist y y'^2:=by
  obtain ⟨_,h₁,rfl⟩:=hx
  obtain ⟨_,h₂,rfl⟩:=hx'
  obtain ⟨_,h₃,rfl⟩:=hy
  obtain ⟨_,h₄,rfl⟩:=hy'
  exact t d h₁ h₂ h₃ h₄
end Meter
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
variable {X:Type*} [Flags X]
lemma exists_tendsto_cut {A:ℕ→X} {x:X} (h:Tendsto A atTop (𝓝 x)) (t) :
    ∃ u:ℕ→ℝ,Tendsto (fun n=>cut (A n) (u n)) atTop (𝓝 (cut x t)):=by
  have c:∃ᶠ s in 𝓝[≤] t,ContinuousAt (cut x) s :=
    frequently_nhdsLE_of_ae ((countable_cut x).measure_zero _) t
  let d n s:=dist (cut (A n) s) (cut x t)
  let δ (n:ℕ):ℝ:=1/(n+1)
  have l:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu using fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf (d n)) (show 0<δ n by unfold δ;positivity))
  refine ⟨u,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨s,cs,k⟩:=(c.and_eventually
    (Metric.tendsto_nhds.mp (cut_left x t) ε he)).exists
  have a:Tendsto (fun n=>d n s+δ n) atTop (𝓝 (dist (cut x s) (cut x t)+0)) :=
    (((continuousAt_cut cs).tendsto.comp (h.prodMk_nhds tendsto_const_nhds)).dist
      tendsto_const_nhds).add l
  rw [add_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds k)] with n hn
  have b:BddBelow (Set.range (d n)):=⟨0,by rintro _ ⟨_,rfl⟩;exact dist_nonneg⟩
  exact (hu n).trans (lt_of_le_of_lt (add_le_add (ciInf_le b s) le_rfl) hn)
namespace Ops.Paving
variable {x:X} (p:Paving x)
abbrev Edge:=Fin (p.grid.n+1)
lemma cut_upper (t):∃ j,p.chain j=cut p.upper t:=by
  rw [upper,lower,cut_shift]
  exact (p.grid.supports_round x).cases_cut (P:=fun W=>∃ j,p.chain j=W)
    ⟨_,p.chain_zero⟩ ⟨_,p.chain_last⟩
    (fun i=>⟨_,(p.grid.cut_round _ i).symm⟩) _
lemma exists_boundary {A:ℕ→X} (P:∀ n,Paving (A n))
    (h:Tendsto (fun n=>(P n).upper) atTop (𝓝 x)) (t) :
    ∃ j:∀ n,(P n).Edge,Tendsto (fun n=>(P n).chain (j n)) atTop (𝓝 (cut x t)):=by
  obtain ⟨u,k⟩:=exists_tendsto_cut h t
  choose j e using fun n=>(P n).cut_upper (u n)
  exact ⟨j,by simp_rw [e];exact k⟩
lemma gr_top (i):p.gr i ⊤ = p.hi i:=by simp [gr,p.lo_le_hi]
lemma gr_bot (i):p.gr i ⊥ = p.lo i:=by simp [gr]
def tail (j:p.Edge):Finset p.Index:=Finset.univ.filter (fun i=>j ≤ i.castSucc)
lemma gr_inf_chain (i W j) :
    p.gr i (W⊓p.chain j)=if i∈p.tail j then p.gr i W else p.lo i:=by
  simp only [tail,Finset.mem_filter,Finset.mem_univ,true_and,gr]
  split
  next h=>rw [inf_assoc,inf_eq_right.mpr (show p.hi i≤p.chain j from p.antitone h)]
  next h =>
    have e:p.chain j≤p.lo i:=p.antitone (show i.castSucc<j from lt_of_not_ge h)
    exact sup_eq_right.mpr (inf_le_of_left_le (inf_le_of_right_le e))
lemma gr_chain (i j) :
    p.gr i (p.chain j)=if i∈p.tail j then p.hi i else p.lo i:=by
  simpa only [top_inf_eq,gr_top] using p.gr_inf_chain i ⊤ j
lemma mass_tail (W j) :
    ∑ i∈p.tail j,p.mass i W=len (W⊓p.chain j):=by
  rw [← p.sum_mass, ← Finset.sum_filter_of_ne (s:=Finset.univ) (p:=fun i=>i∈p.tail j)]
  · simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact Finset.sum_congr rfl fun i hi=>by rw [mass,mass,gr_inf_chain,ite_eq_left hi]
  · intro i _ ne
    by_contra h
    exact ne (by rw [mass,gr_inf_chain,ite_eq_right h,sub_self])
lemma sum_gap_gr (s:Finset p.Index) (W U) :
    ∑ i∈s,gap (p.gr i W) (p.gr i U)≤gap W U:=by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _=>gap_nonneg ..)) ?_
  rw [gap_eq W U, ← p.sum_mass, ← p.sum_mass, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _=>by
    rw [mass,mass,sub_sub_sub_cancel_right,gap_eq]
    exact sub_le_sub_left (len_mono (le_inf (p.gr_mono i inf_le_left)
      (p.gr_mono i inf_le_right))) _
end Ops.Paving
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
namespace BlockSystem
universe u
variable [FlagTheory.{u}] {L:Type u} [RankLat L] (S:BlockSystem L)
include S in
lemma normalized:rate (F L)=1:=(rate_F L).trans S.total_eq
variable {A B:Set ℕ} {x x' y y':F L}
lemma pair_eq (h:Disjoint A B) (hx:S.On A x) (hy:S.On B y) :
    pair x y=len x*len y :=
  pair_eq_prod₂ S.normalized x y fun _ _=>S.indep h (hx _) (hy _)
lemma rotates (h:Disjoint A B) (hx:S.On A x) (hx':S.On A x') (hy:S.On B y) :
    Rotates x x' y:=by
  rw [Rotates,S.pair_eq h (hx.cadd hx') hy,S.pair_eq h hx hy,S.pair_eq h hx' hy,len_cadd,add_mul]
lemma rotates_rect (h:Disjoint A B)
    (hx:S.On A x) (hy:S.On B y) (hx':S.On A x') (hy':S.On B y') :
    Rotates (cadd x y) x' y':=by
  rw [Rotates,move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle,S.rotates h hx hx' hy',
    (S.rotates h.symm hy hy' hx).cycle.cycle]
  ring
lemma interchange (h:Disjoint A B)
    (hx:S.On A x) (hy:S.On B y) (hx':S.On A x') (hy':S.On B y') :
    cadd (cadd x y) (cadd x' y')=cadd (cadd x x') (cadd y y'):=by
  rw [← (S.rotates_rect h hx hy hx' hy').assoc,move_cadd (S.rotates h hx hx' hy),
    (S.rotates h.symm hy hy' (hx.cadd hx')).cycle.cycle.assoc]
lemma pair_rect (h:Disjoint A B)
    (hx:S.On A x) (hy:S.On B y) (hx':S.On A x') (hy':S.On B y') :
    pair (cadd x y) (cadd x' y') =
      pair x x'+pair y y'+len x*len y'+len y*len x':=by
  rw [pair_comm,(S.rotates_rect h hx hy hx' hy').cycle,
    pair_comm x',pair_comm y',(S.rotates h hx' hx hy).cycle,
    (S.rotates h.symm hy hy' hx).cycle.cycle,S.pair_eq h hx hy',S.pair_eq h.symm hy hx']
  ring
lemma pair_add (h:Disjoint A B)
    (hx:S.On A x) (hy:S.On B y) (hx':S.On A x') (hy':S.On B y')
    (hx0:len x=0) (hy0:len y=0) :
    pair (cadd x y) (cadd x' y')=pair x x'+pair y y':=by
  rw [S.pair_rect h hx hy hx' hy',hx0,hy0]
  ring
lemma dist_sq_add (h:Disjoint A B)
    (hx:S.On A x) (hy:S.On B y) (hx':S.On A x') (hy':S.On B y')
    (hxx':len x=len x') :
    dist (cadd x y) (cadd x' y')^2=dist x x'^2+dist y y'^2:=by
  rw [dist_sq_eq,dist_sq_eq,dist_sq_eq,
    S.pair_rect h hx hy hx' hy',size_sq_cadd,size_sq_cadd,
    S.pair_eq h hx hy,S.pair_eq h hx' hy',hxx']
  ring
lemma chord_add (h:Disjoint A B)
    (hx:S.On A x) (hy:S.On B y) (hx':S.On A x') (hy':S.On B y') (t) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x y) (Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd x' y') t=Conjectures.Bsd.SeedC03.HeckeWeil.AR.cadd (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord x x' t) (Conjectures.Bsd.SeedC03.HeckeWeil.AR.chord y y' t):=by
  rw [chord_eq_cadd,chord_eq_cadd,chord_eq_cadd,dil_cadd,dil_cadd]
  exact S.interchange h (hx.dil _) (hy.dil _) (hx'.dil _) (hy'.dil _)
lemma flat (h:Disjoint A B) {X Y:Set (F L)} (hX:ConeFlat X) (hY:ConeFlat Y) :
    ∃ Z:Set (F L),MaxFlat Z ∧
      (∀ x∈X,S.On A x→x∈Z) ∧
      (∀ y∈Y,S.On B y→y∈Z):=by
  let Z:={z | ∃ x∈X,S.On A x ∧ ∃ y∈Y,S.On B y∧cadd x y=z}
  suffices ConeFlat Z by
    obtain ⟨T,incl,hT⟩:=this.exists_max
    exact ⟨T,hT,
      fun x fx hx=>incl ⟨x,fx,hx,0,hY.zero_mem,S.on_zero B,cadd_zero _⟩,
      fun y fy hy=>incl ⟨0,hX.zero_mem,S.on_zero A,y,fy,hy,zero_cadd _⟩⟩
  constructor
  · exact ⟨0,hX.zero_mem,S.on_zero A,0,hY.zero_mem,S.on_zero B,cadd_zero _⟩
  · rintro _ ⟨x,fx,hx,y,fy,hy,rfl⟩ t
    rw [dil_cadd]
    exact ⟨_,hX.dil_mem fx t,hx.dil _,_,hY.dil_mem fy t,hy.dil _,rfl⟩
  · rintro _ _ ⟨x,fx,hx,y,fy,hy,rfl⟩ ⟨x',fx',hx',y',fy',hy',rfl⟩
    rw [S.interchange h hx hy hx' hy']
    exact ⟨_,hX.cadd_mem fx fx',hx.cadd hx',_,hY.cadd_mem fy fy',hy.cadd hy',rfl⟩
  · rintro _ _ _ ⟨x,fx,hx,y,fy,hy,rfl⟩ ⟨x',fx',hx',y',fy',hy',rfl⟩
      ⟨u,fu,hu,v,fv,hv,rfl⟩
    rw [S.interchange h hx hy hx' hy',S.pair_rect h (hx.cadd hx') (hy.cadd hy') hu hv,
      S.pair_rect h hx hy hu hv,S.pair_rect h hx' hy' hu hv,
      hX.linear fx fx' fu,hY.linear fy fy' fv,len_cadd,len_cadd]
    ring
lemma flat_rect (h:Disjoint A B)
    (hx:S.On A x) (hy:S.On B y) (hx':S.On A x') (hy':S.On B y') :
    ∃ Z:Set (F L),MaxFlat Z∧x∈Z∧y∈Z∧x'∈Z∧y'∈Z:=by
  obtain ⟨_,hX,fx,fx'⟩:=exists_maxFlat_pair x x'
  obtain ⟨_,hY,fy,fy'⟩:=exists_maxFlat_pair y y'
  obtain ⟨Z,hZ,xz,yz⟩:=S.flat h hX.flat hY.flat
  exact ⟨Z,hZ,xz _ fx hx,yz _ fy hy,xz _ fx' hx',yz _ fy' hy'⟩
end BlockSystem
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Cross
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Stage Stage.Obj
variable {C:Stage} {n:ℕ}
structure Scan (S D:C.Obj) (B:Fin (n+1)→C.Obj) where
  ev (i):(OAI.NumberTheory.RFS.Stage.Obj.Hom (B i) S)
  digit (i:Fin n):(OAI.NumberTheory.RFS.Stage.Obj.Hom (B i.castSucc) D)
  insert (i:Fin n):(OAI.NumberTheory.RFS.Stage.Obj.Hom (B i.succ) (B i.castSucc))
  inj (i):Function.Injective (insert i)
  ker (i):(digit i).ker=(insert i).range
  start:(B (.last _)).vol=0
namespace Scan
variable {S D:C.Obj} {B:Fin (n+1)→C.Obj} (A:Scan S D B)
def out (i:Fin n) (M:S.Cut):D.Cut :=
  (A.digit i).map ((A.ev i.castSucc).comap M)
lemma out_mono (i:Fin n):Monotone (A.out i) :=
  (A.digit i).map_mono.comp (A.ev i.castSucc).comap_mono
def Stable (M:S.Cut):Prop :=
  ∀ i:Fin n,
    (A.insert i).comap ((A.ev i.castSucc).comap M)=(A.ev i.succ).comap M
variable {A} in
lemma Stable.inf {M N} (hM:A.Stable M) (hN:A.Stable N) :
    A.Stable (M⊓N):=by
  intro i
  simp only [Hom.comap_inf,hM i,hN i]
include A in
lemma len_start (U:(B (.last _)).Cut):len U=0 :=
  le_antisymm (U.len_le_vol.trans A.start.le) U.len_nonneg
lemma ker_inf (i:Fin n) (U:(B i.castSucc).Cut) :
    U⊓(A.digit i).ker=(A.insert i).map ((A.insert i).comap U):=by
  rw [A.ker,Hom.map_comap,inf_comm]
lemma len_digit (i:Fin n) (U:(B i.castSucc).Cut) :
    len ((A.digit i).map U)=len U - len ((A.insert i).comap U):=by
  rw [Hom.len_map,gap,A.ker_inf,Hom.len_map_of_injective (A.inj i)]
lemma test (M:S.Cut) (hM:A.Stable M) (f:Fin n→D.Cut)
    (hf:∀ i,A.out i M≤f i)
    (Y:∀ i,(B i).Cut)
    (hY:∀ i,(A.insert i).comap (Y i.castSucc)≤Y i.succ)
    (Z:D.Cut) (hZ:∀ i,(A.digit i).map (Y i.castSucc)≤Z)
    (W:S.Cut) (hW:(A.ev 0).map (Y 0)≤W) :
    len (Y 0) - gap W M ≤ ∑ i,len (f i⊓Z):=by
  let X (i):=Y i⊓(A.ev i).comap M
  calc
    _≤len (X 0):=by
      have h:gap (Y 0) ((A.ev 0).comap M)≤gap W M:=by
        rw [← Hom.gap_map]
        exact gap_mono_left hW _
      rwa [sub_le_comm]
    _ = ∑ i:Fin n,(len (X i.castSucc) - len (X i.succ)):=by
      rw [sum_steps (fun j=>len (X j)),A.len_start,sub_zero]
    _≤_:=Finset.sum_le_sum fun i _=>by
      have h:(A.digit i).map (X i.castSucc)≤f i⊓Z :=
        le_inf (((A.digit i).map_mono inf_le_right).trans (hf i))
          (((A.digit i).map_mono inf_le_left).trans (hZ i))
      refine le_trans ?_ (len_mono h)
      rw [A.len_digit]
      apply sub_le_sub le_rfl
      apply len_mono
      dsimp only [X]
      rw [Hom.comap_inf,hM i]
      exact inf_le_inf (hY i) le_rfl
def ideal (_A:Scan S D B) (M:S.Cut):ℝ :=
  (B 0).vol - (S.vol - len M)
lemma ideal_le {M:S.Cut} (hM:A.Stable M) :
    A.ideal M ≤ ∑ i,len (A.out i M):=by
  simpa only [ideal,gap,top_inf_eq,inf_top_eq,Obj.len_top] using
    A.test M hM (fun i=>A.out i M) (fun _=>le_rfl) (fun _=>⊤)
      (fun _=>le_top) ⊤ (fun _=>le_top) ⊤ le_top
def output (m:Fin (n+1)→S.Cut) (i:Fin n):D.Cut :=
  A.out i (m i.succ)
def defect (m:Fin (n+1)→S.Cut) (i:Fin n):ℝ :=
  gap (m i.castSucc)
    ((A.ev i.castSucc).map ((A.ev i.castSucc).comap (m i.castSucc))⊔m i.succ)
lemma sum_output {m:Fin (n+1)→S.Cut} (ha:Antitone m)
    (hs:∀ j,A.Stable (m j)) (h₀:m 0 = ⊤) :
    ∑ i,len (A.output m i)=A.ideal (m (.last _)) + ∑ i,A.defect m i:=by
  let p (j):=len ((A.ev j).comap (m j)) - len (m j)
  have step (i:Fin n) :
      len (A.output m i)=(p i.castSucc - p i.succ)+A.defect m i:=by
    rw [output,out,A.len_digit,hs _ i]
    have hm:m i.succ ≤ m i.castSucc:=ha Fin.castSucc_lt_succ.le
    rw [defect,gap,inf_eq_right.mpr (sup_le ((A.ev i.castSucc).gc _ _ |>.mpr le_rfl) hm)]
    have h:=(A.ev i.castSucc).gap_map ((A.ev i.castSucc).comap (m i.castSucc)) (m i.succ)
    rw [gap_eq_sup,gap,inf_eq_right.mpr ((A.ev i.castSucc).comap_mono hm)] at h
    dsimp only [p]
    linarith only [h]
  simp_rw [step]
  rw [Finset.sum_add_distrib,sum_steps]
  dsimp only [p,ideal]
  rw [h₀,Hom.comap_top,A.len_start,Obj.len_top,Obj.len_top]
  ring
def penalty (M:S.Cut) (f:Fin n→D.Cut):ℝ :=
  2 * ∑ i,gap (A.out i M) (f i)
lemma penalty_nonneg (M f):0≤A.penalty M f :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _=>gap_nonneg ..)
lemma penalty_le {m:Fin (n+1)→S.Cut} (ha:Antitone m)
    (hs:∀ j,A.Stable (m j)) (h₀:m 0 = ⊤)
    (f:Fin n→D.Cut) (hl : ∑ i,len (f i)=A.ideal (m (.last _))) :
    A.penalty (m (.last _)) f/2 ≤ ∑ i,gap (f i) (A.output m i) + ∑ i,A.defect m i:=by
  rw [penalty,mul_div_cancel_left₀ _ two_ne_zero]
  calc
    _ ≤ ∑ i,gap (A.output m i) (f i):=Finset.sum_le_sum fun i _ =>
      gap_mono_left (A.out_mono i (ha (Fin.le_last _))) _
    _=_:=by
      simp_rw [gap,Finset.sum_sub_distrib,A.sum_output ha hs h₀,hl]
      simp_rw [inf_comm (f _) (A.output m _)]
      ring
lemma compare [C.Full] {M N:S.Cut} {f g:Fin n→D.Cut}
    (hM:A.Stable M) (hN:A.Stable N)
    (hf : ∑ i,len (f i)=A.ideal M)
    (hg : ∑ i,len (g i)=A.ideal N) :
    ∑ i,dist (f i) (g i)≤dist M N+A.penalty M f+A.penalty N g:=by
  have key (x y:D.Cut):dist x y=2*gap x y+len y - len x:=by
    rw [dist_eq_d1,d1_eq,gap,gap,inf_comm]
    ring
  let z (i):=A.out i (M⊓N)
  calc
    _ ≤ ∑ i,((2*gap (A.out i M) (f i)+len (f i) - len (z i)) +
        (2*gap (A.out i N) (g i)+len (g i) - len (z i))):=by
      apply Finset.sum_le_sum
      intro i _
      refine (dist_triangle _ (z i) _).trans ?_
      rw [dist_comm (f i),key,key (z i) (g i)]
      gcongr
      · exact gap_mono_left (A.out_mono i inf_le_left) _
      · exact gap_mono_left (A.out_mono i inf_le_right) _
    _≤_:=by
      have h:A.ideal (M⊓N) ≤ ∑ i,len (z i):=A.ideal_le (hM.inf hN)
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,hf,hg]
      rw [dist_eq_d1,d1_eq,gap,gap,inf_comm N]
      unfold ideal at h ⊢
      unfold penalty
      linarith only [h]
end Scan
end OAI.NumberTheory.RFS.Cross
end
section
section
section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
variable {X Y:Type*} [Flags X] [Flags Y]
variable {D:Set (Obj X)} {x:X}
lemma SimpleOn.mono {E:Set (Obj X)} (hx:SimpleOn D x) (h:D ⊆ E) :
    SimpleOn E x :=
  ⟨hx.simple,fun t=>h (hx.mem t)⟩
lemma SimpleOn.push {f:Obj X→Obj Y} {c:ℝ} {E:Set (Obj Y)}
    (hx:SimpleOn D x) (hf:Push c f) (h:MapsTo f D E) :
    SimpleOn E (push f x:Y) :=
  ⟨hx.simple.push hf,fun t=>by rw [hf.cut_push];exact h (hx.mem t)⟩
namespace IsBasisLattice
variable (b:IsBasisLattice D)
include b
lemma simpleOn_ind {a:Obj X} (ha:a∈D):SimpleOn D (ind a:X):=by
  refine ⟨simple_ind _,fun t => ?_⟩
  rw [cut_ind]
  split_ifs
  · exact b.top_mem
  · exact ha
  · exact b.bot_mem
lemma simpleOn_zero:SimpleOn D (0:X):=by
  simpa using b.simpleOn_ind b.bot_mem
lemma simpleOn_anchor (s):SimpleOn D (anchor s:X) :=
  b.simpleOn_zero.shift s
lemma simpleOn_flag (g:Levels) {a:Fin g.n→Obj X} (ha:∀ i,a i∈D) :
    SimpleOn D (g.flag a:X):=by
  refine ⟨(g.supports_flag _).simple,fun t => ?_⟩
  rw [g.cut_flag_eq]
  refine b.supClosed.iSup_mem b.bot_mem fun i=>b.supClosed.iSup_mem b.bot_mem fun _ => ?_
  cases i using Fin.cases
  · simpa using b.top_mem
  · simpa using ha _
lemma simpleOn_round (hx:∀ t,cut x t∈D) (g:Levels) :
    SimpleOn D (g.round x) :=
  b.simpleOn_flag g fun _=>hx _
lemma mem_closure_simpleOn_iff :
    x∈closure {y | SimpleOn D y}↔Lives b.complete x:=by
  constructor
  · exact fun hx=>closure_minimal (s:={y | SimpleOn D y})
      (t:={y | Lives b.complete y}) (fun _ h t=>b.subset_complete (SimpleOn.mem h t)) (lives_closed _) hx
  · intro hx
    apply isClosed_closure.mem_of_tendsto (Levels.tendsto_round_approx x)
    apply Eventually.of_forall
    intro n
    apply map_mem_closure (Levels.continuous_flag _) (s:=univ.pi fun _=>D)
    · rw [closure_pi_set]
      exact fun _ _=>hx _
    · exact fun _ h=>b.simpleOn_flag _ (fun i=>h i trivial)
lemma dense_simpleOn (h:Dense D):Dense {x:X | SimpleOn D x} :=
  fun _=>b.mem_closure_simpleOn_iff.mpr (fun _=>h _)
end IsBasisLattice
lemma dense_simple:Dense {x:X | Simple x} :=
  (isBasisLattice_univ.dense_simpleOn dense_univ).mono (fun _ h=>SimpleOn.simple h)
lemma Lives.round {S:CompleteSublattice (Obj X)} (hx:Lives S x) (g:Levels) :
    Lives S (g.round x) :=
  (S.rankIsBasisLattice.simpleOn_round hx g).mem
lemma SimpleOn.lives {S:CompleteSublattice (Obj X)} (hx:SimpleOn S x) :
    Lives S x :=
  hx.mem
end OAI.NumberTheory.RFS
end
end
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Set
namespace Levels
variable (g g':Levels)
lemma exists_common_refinement :
    ∃ h:Levels,range g ⊆ range h∧range g' ⊆ range h:=by
  obtain ⟨h,hh⟩:=exists_range ((finite_range g).union (finite_range g'))
    ((range_nonempty g).inl)
  exact ⟨h,hh ▸ subset_union_left,hh ▸ subset_union_right⟩
def translated (a:ℝ):Levels where
  n:=g.n
  val i:=g i+a
  strictMono _ _ h:=add_lt_add_left (g.strictMono h) a
def dilated {a:ℝ} (ha:0<a):Levels where
  n:=g.n
  val i:=g i*a
  strictMono _ _ h:=mul_lt_mul_of_pos_right (g.strictMono h) ha
variable {g} {X:Type*} [Flags X] {x:X}
lemma supports_zero (hg:0∈range g):g.Supports (0:X):=by
  intro s t h
  obtain ⟨i,hi⟩:=hg
  simp only [cut_zero, ← hi,h]
lemma Supports.translated (hx:g.Supports x) (a:ℝ) :
    (g.translated a).Supports (shift x a):=by
  intro _ _ h
  rw [cut_shift,cut_shift]
  apply hx
  intro i
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  exact h i
lemma Supports.dilated (hx:g.Supports x) {a:ℝ} (ha:0<a) :
    (g.dilated ha).Supports (dil a x):=by
  intro _ _ h
  rw [cut_dil ha,cut_dil ha]
  apply hx
  intro i
  rw [div_le_iff₀ ha,div_le_iff₀ ha]
  exact h i
end Levels
variable {ι:Type*}
structure CutMatch (l:Filter ι) (X:ι→Type*) (Y:Type*)
    [∀ i,Flags (X i)] [Flags Y] where
  Rel:((i:ι)→Obj (X i))→Obj Y→Prop
  bot:Rel (fun _=>⊥) ⊥
  top:Rel (fun _=>⊤) ⊤
  sup {A a B b}:Rel A a→Rel B b→Rel (fun i=>A i⊔B i) (a⊔b)
  inf {A a B b}:Rel A a→Rel B b→Rel (fun i=>A i⊓B i) (a⊓b)
  trace {A a}:Rel A a→Tendsto (fun i=>len (A i)) l (𝓝 (len a))
namespace CutMatch
variable {l:Filter ι} {X:ι→Type*} {Y:Type*}
  [∀ i,Flags (X i)] [Flags Y]
  (M:CutMatch l X Y)
include M in
lemma tendsto_rate:Tendsto (fun i=>rate (X i)) l (𝓝 (rate Y)):=by
  simp_rw [← total_obj]
  exact M.trace M.top
structure Step (x:∀ i,X i) (a:Y):Prop where
  match_cut (t:ℝ):M.Rel (fun i=>cut (x i) t) (cut a t)
  grid:∃ g:Levels,(∀ i,g.Supports (x i))∧g.Supports a
def Lim (x:∀ i,X i) (a:Y):Prop :=
  ∀ ε:ℝ,0<ε → ∃ y b,M.Step y b∧(∀ i,dist (y i) (x i)<ε)∧dist b a<ε
lemma step_zero:M.Step (fun _=>0) 0 where
  match_cut t:=by
    rcases le_or_gt t 0 with h|h
    · simp only [cut_zero,ite_eq_left h]
      exact M.top
    · simp only [cut_zero,ite_eq_right h.not_ge]
      exact M.bot
  grid:=by
    obtain ⟨g,hg⟩:=Levels.exists_range (finite_singleton (0:ℝ)) (singleton_nonempty _)
    have hz:0∈range g:=hg ▸ mem_singleton _
    exact ⟨g,fun _=>Levels.supports_zero hz,Levels.supports_zero hz⟩
lemma step_round {x:∀ i,X i} {a:Y} (g:Levels)
    (h:∀ j:Fin g.n,M.Rel (fun i=>cut (x i) (g j.succ)) (cut a (g j.succ))) :
    M.Step (fun i=>g.round (x i)) (g.round a) where
  match_cut t:=by
    cases t using g.cases with
    | lo ht=>simp only [(g.supports_round _).lo ht];exact M.top
    | hi ht=>simp only [(g.supports_round _).hi ht];exact M.bot
    | gap i l r =>
      simp only [(g.supports_round _).gap i l r,g.cut_round]
      exact h i
  grid:=⟨g,fun i=>g.supports_round _,g.supports_round _⟩
variable {M} {x y:∀ i,X i} {a b:Y}
namespace Step
lemma shift (h:M.Step x a) (t:ℝ) :
    M.Step (fun i=>shift (x i) t) (shift a t) where
  match_cut t:=by simp only [cut_shift];exact h.match_cut _
  grid:=let ⟨_,hx,ha⟩:=h.grid;⟨_,fun i=>(hx i).translated t,ha.translated t⟩
lemma dil (h:M.Step x a) {t:ℝ} (ht:0<t) :
    M.Step (fun i=>dil t (x i)) (dil t a) where
  match_cut _:=by simp only [cut_dil ht];exact h.match_cut _
  grid:=let ⟨_,hx,ha⟩:=h.grid;⟨_,fun i=>(hx i).dilated ht,ha.dilated ht⟩
lemma sup (h:M.Step x a) (k:M.Step y b) :
    M.Step (fun i=>x i⊔y i) (a⊔b) where
  match_cut _:=by simp only [cut_sup];exact M.sup (h.match_cut _) (k.match_cut _)
  grid:=by
    obtain ⟨gx,hx,ha⟩:=h.grid
    obtain ⟨gy,hy,hb⟩:=k.grid
    obtain ⟨_,u,v⟩:=gx.exists_common_refinement gy
    exact ⟨_,fun i=>((hx i).mono u).sup ((hy i).mono v),(ha.mono u).sup (hb.mono v)⟩
lemma inf (h:M.Step x a) (k:M.Step y b) :
    M.Step (fun i=>x i⊓y i) (a⊓b) where
  match_cut _:=by simp only [cut_inf];exact M.inf (h.match_cut _) (k.match_cut _)
  grid:=by
    obtain ⟨gx,hx,ha⟩:=h.grid
    obtain ⟨gy,hy,hb⟩:=k.grid
    obtain ⟨_,u,v⟩:=gx.exists_common_refinement gy
    exact ⟨_,fun i=>((hx i).mono u).inf ((hy i).mono v),(ha.mono u).inf (hb.mono v)⟩
lemma trace (h:M.Step x a):Tendsto (fun i=>len (x i)) l (𝓝 (len a)):=by
  obtain ⟨g,hx,ha⟩:=h.grid
  simp only [ha.len_eq,(hx _).len_eq]
  exact (M.tendsto_rate.const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (M.trace (h.match_cut _)).const_mul _
lemma tendsto_pair_ind (h:M.Step x a) {B b} (k:M.Rel B b) :
    Tendsto (fun i=>pair (x i) (ind (B i))) l (𝓝 (pair a (ind b))):=by
  obtain ⟨g,hx,ha⟩:=h.grid
  simp only [ha.pair_ind_eq,(hx _).pair_ind_eq]
  exact ((M.trace k).const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (M.trace (M.inf (h.match_cut _) k)).const_mul _
lemma tendsto_pair (h:M.Step x a) (k:M.Step y b) :
    Tendsto (fun i=>pair (x i) (y i)) l (𝓝 (pair a b)):=by
  obtain ⟨g,hx,ha⟩:=h.grid
  simp only [ha.pair_eq,(hx _).pair_eq,Conjectures.Bsd.SeedC03.HeckeWeil.AR.pair_comm (ind _)]
  exact (k.trace.const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (k.tendsto_pair_ind (h.match_cut _)).const_mul _
lemma tendsto_dist (h:M.Step x a) (k:M.Step y b) :
    Tendsto (fun i=>dist (x i) (y i)) l (𝓝 (dist a b)):=by
  have t:=(((h.tendsto_pair h).add (k.tendsto_pair k)).sub
    ((h.tendsto_pair k).const_mul 2)).sqrt
  simpa only [pair_self, ← dist_sq_eq,Real.sqrt_sq dist_nonneg] using t
lemma lim (h:M.Step x a):M.Lim x a :=
  fun _ he=>⟨_,_,h,fun _=>(dist_self _).trans_lt he,(dist_self _).trans_lt he⟩
end Step
lemma lim_zero (M:CutMatch l X Y):M.Lim (fun _=>0) 0:=M.step_zero.lim
lemma lim_of_approx (M:CutMatch l X Y) (h:∀ ε:ℝ,0<ε →
    ∃ y b,M.Lim y b∧(∀ i,dist (y i) (x i)<ε)∧dist b a<ε) :
    M.Lim x a:=by
  intro ε hε
  obtain ⟨y,b,r,dy,db⟩:=h _ (half_pos hε)
  obtain ⟨z,c,k,dz,dc⟩:=r _ (half_pos hε)
  refine ⟨_,_,k,fun i => ?_,?_⟩
  · exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add (dz i) (dy i)).trans_eq (add_halves ε))
  · exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add dc db).trans_eq (add_halves ε))
namespace Lim
lemma shift (h:M.Lim x a) (t):M.Lim (fun i=>shift (x i) t) (shift a t):=by
  intro ε he
  obtain ⟨_,_,k,u,v⟩:=h ε he
  exact ⟨_,_,k.shift t,fun i=>(dist_shift ..).trans_lt (u i),(dist_shift ..).trans_lt v⟩
lemma dil (h:M.Lim x a) (t):M.Lim (fun i=>dil t (x i)) (dil t a):=by
  rcases le_or_gt t 0 with ht|ht
  · simp only [dil_nonpos ht]
    exact M.lim_zero
  intro ε he
  obtain ⟨_,_,k,u,v⟩:=h _ (div_pos he ht)
  exact ⟨_,_,k.dil ht,
    fun i=>(dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp (u i)),
    (dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp v)⟩
lemma sup (h:M.Lim x a) (k:M.Lim y b) :
    M.Lim (fun i=>x i⊔y i) (a⊔b):=by
  intro ε he
  obtain ⟨_,_,u,p,q⟩:=h _ (half_pos he)
  obtain ⟨_,_,v,r,s⟩:=k _ (half_pos he)
  exact ⟨_,_,u.sup v,
    fun i=>(dist_sup_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_sup_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩
lemma inf (h:M.Lim x a) (k:M.Lim y b) :
    M.Lim (fun i=>x i⊓y i) (a⊓b):=by
  intro ε he
  obtain ⟨_,_,u,p,q⟩:=h _ (half_pos he)
  obtain ⟨_,_,v,r,s⟩:=k _ (half_pos he)
  exact ⟨_,_,u.inf v,
    fun i=>(dist_inf_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_inf_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩
lemma tendsto_dist (h:M.Lim x a) (k:M.Lim y b) :
    Tendsto (fun i=>dist (x i) (y i)) l (𝓝 (dist a b)):=by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have e:0<ε/5:=by positivity
  obtain ⟨x',a',u,p,q⟩:=h _ e
  obtain ⟨y',b',v,r,s⟩:=k _ e
  filter_upwards [Metric.tendsto_nhds.mp (u.tendsto_dist v) _ e] with i hi
  apply (dist_triangle4 _ _ _ _).trans_lt
  exact (add_lt_add (add_lt_add
    ((dist_comm ..).trans_lt ((dist_dist_dist_le ..).trans_lt (add_lt_add (p i) (r i)))) hi)
    ((dist_dist_dist_le ..).trans_lt (add_lt_add q s))).trans_eq (by ring)
lemma tendsto_size (h:M.Lim x a) :
    Tendsto (fun i=>size (x i)) l (𝓝 (size a)) :=
  h.tendsto_dist M.lim_zero
lemma tendsto_pair (h:M.Lim x a) (k:M.Lim y b) :
    Tendsto (fun i=>pair (x i) (y i)) l (𝓝 (pair a b)):=by
  simp_rw [pair_eq]
  exact (((h.tendsto_size.pow 2).add (k.tendsto_size.pow 2)).sub ((h.tendsto_dist k).pow 2)).div_const _
lemma trace (h:M.Lim x a):Tendsto (fun i=>len (x i)) l (𝓝 (len a)):=by
  have k:M.Lim (fun _=>anchor 1) (anchor 1):=M.lim_zero.shift 1
  simpa only [pair_anchor,one_mul] using h.tendsto_pair k
end Lim
end CutMatch
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Blocks
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
universe u
variable {L:Type u} [RankLat L] {ι:Type} [Fintype ι]
variable (b:Blocks L ι) [FlagTheory.{u}]
lemma Fits.dist_sq_add_diff {b:Blocks L ι} {x y z}
    (hx:b.Fits x) (hy:b.Fits y) (hz:b.Fits z) (s:ι→ℝ) (η:ℝ) :
    dist (b.add x s) (b.add z (η•s))^2 - dist (b.add y s) (b.add z (η•s))^2 =
      (dist x z^2 - dist y z^2) +
      2*(1 - η)*(pair x (b.flag s) - pair y (b.flag s)):=by
  rw [(b.fits_add _ _).dist_sq (b.fits_add _ _),(b.fits_add _ _).dist_sq (b.fits_add _ _),
    hx.dist_sq hz,hy.dist_sq hz,hx.pair_eq (b.fits_flag _),hy.pair_eq (b.fits_flag _)]
  simp_rw [← Finset.sum_sub_distrib,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [restr_add,restr_flag,dist_sq_shift_both,Pi.smul_apply,smul_eq_mul,pair_anchor]
  ring
variable [LinearOrder ι]
omit [FlagTheory.{u}] in
lemma grade_grade:Grade 1 b.grade where
  nonneg:=zero_le_one
  top:=b.split_top.grade
  mono:=b.mono_grade
  len_eq _:=by rw [len_grade,one_mul]
lemma cut_grF (x:F L) (t:ℝ):cut (b.grF x) t=b.grade (cut x t) :=
  b.grade_grade.toPush.cut_push x t
lemma fits_grF (x:F L):b.Fits (b.grF x):=by
  intro t
  rw [cut_grF]
  apply split_grade
lemma Fits.grF {b:Blocks L ι} {x} (hx:b.Fits x):b.grF x=x :=
  cut_ext fun t=>(b.cut_grF ..).trans (hx t).grade
lemma mono_grF:Monotone b.grF :=
  b.grade_grade.toPush.push_mono
lemma dist_sq_grF (x y:F L):dist (b.grF x) (b.grF y)^2≤dist x y^2 :=
  (b.grade_grade.toPush.dist_push_sq_le x y).trans_eq (one_mul _)
variable (s:ι→ℝ) (T:F L→F L)
def step (x:F L) :=
  b.add (b.grF (halfChord (b.add x s) (T (b.add x s)))) (-s)
lemma fits_step (x:F L):b.Fits (b.step s T x):=b.fits_add _ _
lemma add_step (x:F L) :
    b.add (b.step s T x) s=b.grF (halfChord (b.add x s) (T (b.add x s))):=by
  rw [step,add_add,neg_add_cancel,(b.fits_grF _).add_zero]
lemma mono_step (h:Monotone T):Monotone (b.step s T) :=
  fun _ _ le=>b.mono_add _ (b.mono_grF (chord_mono (b.mono_add _ le) (h (b.mono_add _ le)) _))
lemma step_anchor (t:ℝ) (h:T (shift (b.flag s) t)=shift (b.flag s) t) :
    b.step s T (anchor t)=anchor t:=by
  rw [← add_anchor] at h
  rw [step,h,halfChord_self,(b.fits_add _ _).grF,add_add,add_neg_cancel,(b.fits_anchor _).add_zero]
lemma cap_step (hm:Monotone T) (h:∀ t,T (shift (b.flag s) t)=shift (b.flag s) t)
    {x:F L} {a c} (hx:InCap a c x):InCap a c (b.step s T x) :=
  ⟨(b.step_anchor _ _ _ (h _)).ge.trans (b.mono_step s T hm hx.1),
    (b.mono_step s T hm hx.2).trans (b.step_anchor _ _ _ (h _)).le⟩
lemma step_energy (hT:Isometry T) {x y} (hx:b.Fits x) (hy:b.Fits y) (η:ℝ)
    {ε} (hε:dist (T (b.add y (η•s))) (b.add y (η•s))≤ε) :
    dist (b.step s T x) y^2 +
      2*(1 - η)*(pair (b.step s T x) (b.flag s) - pair x (b.flag s)) +
      dist (T (b.add x s)) (b.add x s)^2/4 ≤
    dist x y^2+ε*(dist (b.add x s) (b.add y (η•s))+ε/2):=by
  have hd:=(b.fits_step s T x).dist_sq_add_diff hx hy s η
  rw [add_step] at hd
  set X:=b.add x s
  set Y:=b.add y (η•s)
  have hg:=b.dist_sq_grF (halfChord X (T X)) Y
  rw [show b.grF Y=Y from (b.fits_add _ _).grF,dist_comm (halfChord ..)] at hg
  have hm:=hg.trans (half_cn ..)
  rw [dist_comm Y X,dist_comm Y (T X),dist_comm X (T X)] at hm
  have he:dist (T X) Y≤dist X Y+ε :=
    (dist_triangle _ (T Y) _).trans (add_le_add (hT.dist_eq ..).le hε)
  linarith only [hd,hm,pow_le_pow_left₀ dist_nonneg he 2]
end OAI.NumberTheory.RFS.Blocks
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
universe u v
variable {L:Type u} [RankLat L] {ι:Type*}
structure Probe (D:Set L) (e:Finset ι) where
  lattice:IsSublattice D
  bot_mem:⊥ ∈ D
  top_mem:⊤ ∈ D
  ne:e.Nonempty
  g:ℝ
  hn:0≤g
  ht:L→ℝ
  nn {x}:x∈D→0≤ht x
  ht_bot:ht ⊥ = 0
  ht_top:ht ⊤ = 0
  M:ι→Type v
  [rankLat (i):RankLat (M i)]
  q:(i:ι)→L→M i
  r:(i:ι)→L→M i
  p:ℝ
  pos:0<p
  gradeQ (i):Grade p (q i)
  gradeR (i):Grade p (r i)
  inv (i) {x y}:x∈D→y∈D→dist (q i x) (q i y)=dist (r i x) (r i y)
  rebate {x y}:x∈D→y∈D →
    ∑ i∈e,loss (r i) x y≤g*((ht x+ht y) - (ht (x⊓y)+ht (x⊔y)))
instance rinst1f781c8c:rankInstanceType (@Probe.rankLat) := @Probe.rankLat
namespace Probe
variable {D:Set L} {e:Finset ι} (b:Probe D e)
def den:=(e.card:ℝ)*b.p
lemma den_pos:0<b.den:=mul_pos (by exact_mod_cast b.ne.card_pos) b.pos
def gap (i) (x y:L):=dist (b.q i x) (b.r i y)
lemma gap_bot (i):b.gap i ⊥ ⊥ = 0:=by
  rw [gap,(b.gradeQ i).bot,(b.gradeR i).bot,dist_self]
lemma gap_top (i):b.gap i ⊤ ⊤ = 0:=by
  rw [gap,(b.gradeQ i).top,(b.gradeR i).top,dist_self]
def link:Link D where
  lattice:=b.lattice
  bot_mem:=b.bot_mem
  top_mem:=b.top_mem
  fee x y:=(2*b.g*(b.ht x+b.ht y) + ∑ i∈e,b.gap i x y)/b.den
  bot:=by rw [b.ht_bot];simp [b.gap_bot]
  top:=by rw [b.ht_top];simp [b.gap_top]
  bound {x y} hx hy:=by
    rw [le_div_iff₀ b.den_pos]
    refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg zero_le_two b.hn)
      (add_nonneg (b.nn hx) (b.nn hy))) ?_
    rw [den,mul_comm _ ((e.card:ℝ)*_),mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h:=abs_sub_le_d1 (b.q i x) (b.r i y)
    rwa [(b.gradeQ i).len_eq,(b.gradeR i).len_eq, ← mul_sub,abs_mul,abs_of_pos b.pos,
      ← dist_eq_d1] at h
  submod {x y X Y} hx hy hX hY:=by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ b.den_pos.le
    have h (i:ι):b.gap i (x⊓X) (y⊓Y)+b.gap i (x⊔X) (y⊔Y) ≤
        b.gap i x y+b.gap i X Y+2*loss (b.r i) x X+2*loss (b.r i) y Y:=by
      rw [← loss_invariant (b.gradeQ i) (b.gradeR i) (b.inv i hx hX)]
      exact sort_le (b.gradeQ i) (b.gradeR i) x y X Y
    have h':=Finset.sum_le_sum (s:=e) (fun i _=>h i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h'
    linarith only [h',b.rebate hx hX,b.rebate hy hY]
lemma free {x y} (hx:x∈D) (hy:y∈D) (hz:b.ht x=0) (hz':b.ht y=0)
    (h:∀ i∈e,b.q i x=b.r i y):b.link.Free x y:=by
  refine ⟨hx,hy,?_⟩
  unfold link
  dsimp only
  rw [hz,hz',Finset.sum_eq_zero (fun i hi=>by rw [gap,h i hi,dist_self])]
  simp
lemma cost_eq [FlagTheory.{u}] {x y:F L} (hx:Simple x) (hy:Simple y) :
    b.link.cost x y =
      (2*b.g*((∫ t,b.ht (cut x t)) + ∫ t,b.ht (cut y t)) +
        ∑ i∈e, ∫ t,b.gap i (cut x t) (cut y t))/b.den:=by
  have ix:=hx.integrable b.ht_bot b.ht_top
  have iy:=hy.integrable b.ht_bot b.ht_top
  have ig (i):=hx.integrable₂ hy (b.gap_bot i) (b.gap_top i)
  unfold Link.cost link
  dsimp only
  rw [integral_div,integral_add ?_
      (integrable_finsetSum _ (fun i _=>ig i)),integral_const_mul,
    integral_add ix iy,integral_finsetSum _ (fun i _=>ig i)]
  exact (ix.add iy).const_mul _
end Probe
end Terminal
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u
namespace Link
open Filter
private lemma area {R M:ℝ} (hR:0≤R) (w:ℝ→ℝ)
    (hw:Monotone w) (lo:∀ t,0≤w t) (hi:∀ t,w t≤M)
    {f:ℝ→ℝ} (hf:Integrable f) (h:∀ t, |f t| ≤ w t - w (t-R)) :
    |∫ t,f t| ≤ R*M:=by
  refine (abs_integral_le_integral_abs).trans ?_
  have hl:=tendsto_setIntegral_of_monotone (s:=fun a:ℝ=>Ioc (-a) a)
    (fun _=>measurableSet_Ioc) (fun _ _ hab=>Ioc_subset_Ioc (neg_le_neg hab) hab)
    hf.abs.integrableOn
  have he:(⋃ a:ℝ,Ioc (-a) a)=univ:=eq_univ_iff_forall.mpr fun x =>
    mem_iUnion.mpr ⟨|x| + 1,by linarith [neg_le_abs x],by linarith [le_abs_self x]⟩
  rw [he,setIntegral_univ] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  have e : -a≤a:=by linarith
  rw [← intervalIntegral.integral_of_le e]
  have i {s t}:IntervalIntegrable w volume s t:=hw.intervalIntegrable
  have j:IntervalIntegrable (fun t=>w (t - R)) volume (-a) a :=
    Monotone.intervalIntegrable (fun _ _ h=>hw (by gcongr))
  apply (intervalIntegral.integral_mono e hf.abs.intervalIntegrable (i.sub j) h).trans
  rw [intervalIntegral.integral_sub i j,intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm i i i,
    intervalIntegral.integral_symm _ (-a),intervalIntegral.integral_symm _ a]
  have l:0 ≤ ∫ t in -a - R..-a,w t :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _=>lo _)
  have u:(∫ t in a-R..a,w t) ≤ ∫ _t in a-R..a,M :=
    intervalIntegral.integral_mono (by linarith) i intervalIntegrable_const hi
  rw [intervalIntegral.integral_const,smul_eq_mul] at u
  linarith
variable {L:Type u} [RankLat L] {D:Set L} {p:Link D}
variable {a b c d a' b':L}
private lemma fell (hc:c∈D) (hd:d∈D) (h:p.Free a b) :
    p.fee (a⊔c) (b⊔d)≤p.fee c d:=by
  linarith [p.submod h.left h.right hc hd,h.zero,p.nonneg
    (p.lattice.infClosed h.left hc) (p.lattice.infClosed h.right hd)]
private lemma inc (c:L) (ha:a≤a') :
    len (a'⊓c) - len (a⊓c)=len (a'⊓(a⊔c)) - len a:=by
  have h:=len_val a' (a⊔c)
  rw [← sup_assoc,sup_eq_left.mpr ha] at h
  linarith [len_val a' c,len_val a c]
private lemma drop (hc:c∈D) (hd:d∈D)
    (h:p.Free a b) (h':p.Free a' b') (ha:a≤a') (hb:b≤b') :
    |(len (a'⊓c) - len (a⊓c)) - (len (b'⊓d) - len (b⊓d))| ≤
    p.fee (a⊔c) (b⊔d) - p.fee (a'⊔c) (b'⊔d):=by
  rw [inc _ ha,inc _ hb,h.len_eq,sub_sub_sub_cancel_right]
  have i:=p.lattice.supClosed h.left hc
  have j:=p.lattice.supClosed h.right hd
  apply (p.bound (p.lattice.infClosed h'.left i) (p.lattice.infClosed h'.right j)).trans
  have k:=p.submod h'.left h'.right i j
  rw [← sup_assoc,sup_eq_left.mpr ha, ← sup_assoc,sup_eq_left.mpr hb,h'.zero] at k
  linarith
private lemma falls (hc:c∈D) (hd:d∈D)
    (h:p.Free a b) (h':p.Free a' b') (ha:a≤a') (hb:b≤b') :
    p.fee (a'⊔c) (b'⊔d)≤p.fee (a⊔c) (b⊔d) :=
  sub_nonneg.mp ((abs_nonneg _).trans (drop hc hd h h' ha hb))
variable [FlagTheory.{u}] {x y x' y':F L} {R:ℝ}
structure Short (p:Link D) (x y x' y':F L) (R:ℝ):Prop where
  nonneg:0≤R
  start:p.Match x y
  stop:p.Match x' y'
  left:x'∈Icc x (shift x R)
  right:y'∈Icc y (shift y R)
private def tile (x z:F L):ℝ→ℝ:=layer (fun U=>pair (ind U) z) x
private lemma quad (x z x' z' y w y' w':F L) :
    (pair x' z' - pair x z) - (pair y' w' - pair y w) =
      ∫ t,(tile x' z' t - tile x z t) - (tile y' w' t - tile y w t):=by
  unfold tile
  rw [integral_sub ((integrable_layer_pair ..).sub' (integrable_layer_pair ..))
    ((integrable_layer_pair ..).sub' (integrable_layer_pair ..)),
    integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..),
    integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..)]
  simp only [integral_layer_pair]
private lemma quad_int (x z x' z' y w y' w':F L) :
    Integrable (fun t=>(tile x' z' t - tile x z t) - (tile y' w' t - tile y w t)) :=
  ((integrable_layer_pair ..).sub (integrable_layer_pair ..)).sub
    ((integrable_layer_pair ..).sub (integrable_layer_pair ..))
lemma Short.indicator (s:p.Short x y x' y' R) (hc:c∈D) (hd:d∈D) :
    |(pair (ind c) x' - pair (ind c) x) - (pair (ind d) y' - pair (ind d) y)| ≤
    R*p.fee c d:=by
  rw [pair_comm _ x',pair_comm _ x,pair_comm _ y',pair_comm _ y,quad]
  refine area s.nonneg (fun t=>p.fee (cut x t⊔c) (cut y t⊔d)) ?_ ?_ ?_ (quad_int ..) ?_
  · intro r t h
    exact falls hc hd (s.start t) (s.start r) (antitone_cut x h) (antitone_cut y h)
  · exact fun t=>p.nonneg (p.lattice.supClosed (s.start t).left hc)
      (p.lattice.supClosed (s.start t).right hd)
  · exact fun t=>fell hc hd (s.start t)
  intro t
  simp only [tile,layer,pair_ind,sub_sub_sub_cancel_right]
  apply (drop hc hd (s.start t) (s.stop t)
    (le_iff_cut.mp s.left.1 t) (le_iff_cut.mp s.right.1 t)).trans
  refine sub_le_sub le_rfl (falls hc hd (s.stop t) (s.start (t-R)) ?_ ?_) <;> rw [← cut_shift]
  · exact le_iff_cut.mp s.left.2 t
  · exact le_iff_cut.mp s.right.2 t
lemma Short.bound (s:p.Short x y x' y' R)
    {z w:F L} (hz:SimpleOn D z) (hw:SimpleOn D w) :
    |(pair z x' - pair z x) - (pair w y' - pair w y)| ≤ R*p.cost z w:=by
  rw [quad,cost, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (quad_int ..).abs
    ((hz.simple.integrable₂ hw.simple p.bot p.top).const_mul R) ?_
  intro t
  have e (v:F L):pair (anchor 1) v=len v:=by rw [pair_comm,pair_anchor,one_mul]
  simp only [tile,layer,ind_top,e,s.start.len_eq,s.stop.len_eq]
  apply le_of_eq_of_le _ (s.indicator (hz.mem t) (hw.mem t))
  congr 1
  ring
end Link
end Terminal
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Terminal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory
open Set hiding pair_comm
open scoped unitInterval
universe u
variable {n k:ℕ}
def cutoff:ℝ:=1e90
def width:ℝ:=cutoff+cutoff
def tail:ℝ:=1/1e80
lemma cutoff_pos:0<cutoff:=by norm_num [cutoff]
lemma width_pos:0<width:=add_pos cutoff_pos cutoff_pos
lemma tail_pos:0<tail:=by norm_num [tail]
def trim {X:Type*} [Flags X] (prefixFlag x:X):X :=
  x⊓shift prefixFlag cutoff⊔shift prefixFlag (-cutoff)
abbrev Step (n k:ℕ):=Fin n×Fin k
def side (i:Fin k) (b:Bool):Fin (k+1) :=
  if b then i.succ else i.castSucc
@[simp] lemma side_false (i:Fin k):side i false=i.castSucc:=rfl
@[simp] lemma side_true (i:Fin k):side i true=i.succ:=rfl
abbrev Moves (n k:ℕ):=Step n k→Bool→Set Gate
variable [FlagTheory.{u}] {L M:Type u} [RankLat L] [RankLat M] {m:Meter (F L)}
def Invariant (m:Meter (F L)) (moves:Moves n k) (x:F L):Prop :=
  ∀ step b, ∀ g∈moves step b,m.act g x=x
structure Schedule (m:Meter (F L)) (moves:Moves n k) (S:F L) where
  T:Fin (n+1)→F L
  D:Fin n→Fin (k+1)→F L
  A:Fin n→F L
  ch_S:m.Ch univ S
  ch_D (j i):m.Ch univ (D j i)
  start (j:Fin n):D j 0=T j.castSucc
  renew (j:Fin n):cadd (D j (Fin.last k)) S=T j.succ
  span:dist (T (Fin.last n)) (T 0) ≤ √n
  tail_le (j i):dist (D j i) (trim (A j) (D j i))≤tail
  exists_move (j i b):(moves (j,i) b).Nonempty
  step_D (j i b g):g∈moves (j,i) b→m.act g (D j (side i b))=D j i.castSucc
  step_A (j i b g):g∈moves (j,i) b→m.act g (A j)=A j
structure Projection (m:Meter (F L)) (moves:Moves n k) (M:Type u) [RankLat M] (d:ℝ) where
  read:L→M
  grade:Grade d read
  add {x y}:m.Ch univ x→m.Ch univ y →
    pushF read (cadd x y)=cadd (pushF read x) (pushF read y)
  gate (g x y) :
    pair (pushF read (m.act g x)) (pushF read (m.act g y)) =
      pair (pushF read x) (pushF read y)
  dom:Set M
  lattice:IsSublattice dom
  top_mem:⊤ ∈ dom
  bot_mem:⊥ ∈ dom
  mem (a):read a∈dom
  link (step:Step n k) (b:Bool):Link dom
  free (step b) {a c} :
    (∀ g∈moves step b,m.action g a=c) →
    (link step b).Free (read a) (read c)
variable {moves:Moves n k} {d:ℝ}
namespace Projection
variable (p:Projection m moves M d)
abbrev showFlag:F L→F M:=pushF p.read
def merit (S:F L) (x:F M) (y:Step n k→F M):ℝ :=
  n*pair x (p.showFlag S) -
    width * ∑ step, ∑ b,(p.link step b).cost x (y step)
def Carries (S:F L) (H:F M) (r value:ℝ):Prop :=
  ∃ x y,SimpleOn p.dom x∧(∀ step,SimpleOn p.dom (y step)) ∧
    dist x H≤r∧value≤p.merit S x y
end Projection
end Terminal
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Thermal
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Filter Set Topology
section
variable {p:Param} {L:Type*} [RankLat L]
lemma Submod.exists_min {f:L→ℝ} (hf:Submod f) (hc:Continuous f)
    (I:Seg L) (hb:BddBelow (f '' (I:Set L))) :
    ∃ x∈I, ∀ y∈I,f x≤f y:=by
  let a:=sInf (f '' (I:Set L))
  have lower (x) (h:x∈I):a≤f x:=csInf_le hb ⟨x,h,rfl⟩
  have ex (n:ℕ):∃ x∈I,f x≤a+(1/2)^(n+1):=by
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩:=exists_lt_of_csInf_lt (I.coe_nonempty.image f)
      (show a<a+(1/2)^(n+1) by simp)
    exact ⟨x,hx,h.le⟩
  choose x hx hx' using ex
  let z:ℕ→ℕ→L:=Nat.rec x (fun _ u n=>x n⊔u (n+1))
  have hz (k n):z k n∈I∧f (z k n)≤a+(1/2)^n:=by
    induction k generalizing n with
    | zero =>
      refine ⟨hx n,(hx' n).trans ?_⟩
      exact add_le_add_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) _
    | succ k ih =>
      obtain ⟨hm,ht⟩:=ih (n+1)
      refine ⟨I.sup_mem (hx n) hm, ?_⟩
      change f (x n⊔z k (n+1))≤_
      linarith [hx' n,lower _ (I.inf_mem (hx n) hm),hf (x n) (z k (n+1)),
        pow_succ (1/2:ℝ) n]
  have mono (n):Monotone (fun k=>z k n):=by
    refine monotone_nat_of_le_succ (fun k => ?_)
    induction k generalizing n with
    | zero=>exact le_sup_left
    | succ k ih=>exact sup_le_sup_left (ih _) _
  let y (n:ℕ) := ⨆ k,z k n
  have hy (n):y n∈I :=
    ⟨le_iSup_of_le 0 (hz 0 n).1.1,iSup_le (fun k=>(hz k n).1.2)⟩
  have anti:Antitone y :=
    antitone_nat_of_succ_le (fun n=>iSup_le (fun k=>le_iSup_of_le (k+1) le_sup_right))
  refine ⟨⨅ n,y n,⟨le_iInf (fun n=>(hy n).1),iInf_le_of_le 0 (hy 0).2⟩,
    fun u hu=>le_trans ?_ (lower u hu)⟩
  have hp:=(tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num:(1/2:ℝ)<1)).const_add a
  rw [add_zero] at hp
  refine le_of_tendsto_of_tendsto' ((hc.tendsto _).comp (tendsto_atTop_iInf anti)) hp (fun n => ?_)
  exact le_of_tendsto' ((hc.tendsto _).comp (tendsto_atTop_iSup (mono n))) (fun k=>(hz k n).2)
lemma Game.exists_opt (g:Game p L) (I:Seg L) (z:ℝ) (hc:Continuous (g.obj z)) :
    ∃ x,g.Opt I z x:=by
  have hb:BddBelow (g.obj z '' (I:Set L)):=by
    refine ⟨Real.exp (K p*z)*g.a I.fst - g.b I.snd, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    unfold Game.obj
    gcongr
    · exact g.mono_a hx.1
    · exact g.mono_b hx.2
  obtain ⟨x,hx,h⟩:=Submod.exists_min (g.obj_sub z) hc I hb
  exact ⟨x,hx,fun hy=>h _ hy⟩
end
section
universe u
variable [FlagTheory.{u}] {L:Type u} [RankLat L] (D:CompleteSublattice L)
def projCut (x:L) (t:ℝ):L :=
  cut (livesProj D (indic x)) t
lemma projCut_mem {I:Seg L} (ha:I.fst∈D) (hb:I.snd∈D)
    {x:L} (hx:x∈I) {t:ℝ} (ht:t∈Ioc 0 1) :
    projCut D x t∈I:=by
  have l:=cut_mono (livesProj_mono (X:=F L) D (ind_mono hx.1)) t
  have r:=cut_mono (livesProj_mono (X:=F L) D (ind_mono hx.2)) t
  rw [livesProj_fixed _ (lives_indic.mpr ha),cut_ind_of_mem _ ht.1 ht.2] at l
  rw [livesProj_fixed _ (lives_indic.mpr hb),cut_ind_of_mem _ ht.1 ht.2] at r
  exact ⟨l,r⟩
structure ProjectsCost (f:L→ℝ):Prop where
  cont:Continuous f
  int (x:L):IntegrableOn (fun t=>f (projCut D x t)) (Ioc 0 1)
  le (x:L):(∫ t in Ioc (0:ℝ) 1,f (projCut D x t))≤f x
lemma projectsCost_pair {y:F L} (hy:Lives D y) :
    ProjectsCost D (fun x => -pair (indic x) y):=by
  let p (x:L):=livesProj D (indic x)
  have e (x:L) :
      layer (fun U=>pair (ind U) y) (p x) =
        (Ioc 0 1).indicator (fun t=>pair (indic (projCut D x t)) y):=by
    have hl:=livesProj_mono (X:=F L) D (inCap_ind x).1
    have hr:=livesProj_mono (X:=F L) D (inCap_ind x).2
    rw [livesProj_fixed (X:=F L) D (lives_anchor (X:=F L) D 0)] at hl
    rw [livesProj_fixed (X:=F L) D (lives_anchor (X:=F L) D 1)] at hr
    have cap:InCap 0 1 (p x):=⟨hl,hr⟩
    ext t
    unfold layer
    split
    · rename_i ht
      rw [cap.cut_top ht,sub_self,indicator_of_notMem (show t∉Ioc 0 1 from fun h=>ht.not_gt h.1)]
    · rename_i ht
      rw [sub_zero]
      rcases le_or_gt t 1 with h|h
      · rw [indicator_of_mem (show t∈Ioc 0 1 from ⟨not_le.mp ht,h⟩)]
        rfl
      · rw [cap.cut_bot h,indicator_of_notMem (show t∉Ioc 0 1 from fun hh=>h.not_ge hh.2)]
        simp
  constructor
  · exact ((continuous_ind (X:=F L)).pair continuous_const).neg
  · intro x
    have h := @integrable_layer_pair _ inferInstance _ (p x) y
    rw [e,integrable_indicator_iff measurableSet_Ioc] at h
    exact h.neg
  · intro x
    rw [integral_neg, ← integral_indicator measurableSet_Ioc, ← e,integral_layer_pair]
    exact neg_le_neg (livesProj_pair (X:=F L) D (indic x) hy)
variable {D} {f g:L→ℝ}
lemma ProjectsCost.add (hf:ProjectsCost D f) (hg:ProjectsCost D g) :
    ProjectsCost D (fun x=>f x+g x):=by
  refine ⟨hf.cont.add hg.cont,fun x=>(hf.int x).add (hg.int x),fun x => ?_⟩
  rw [integral_add (hf.int x) (hg.int x)]
  exact add_le_add (hf.le x) (hg.le x)
lemma ProjectsCost.mul (hf:ProjectsCost D f) {c:ℝ} (hc:0≤c) :
    ProjectsCost D (fun x=>c*f x):=by
  refine ⟨continuous_const.mul hf.cont,fun x=>(hf.int x).const_mul c,fun x => ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf.le x) hc
open scoped BigOperators
lemma projectsCost_avg {ι:Type*} [Fintype ι] {f:ι→L→ℝ}
    (h:∀ i,ProjectsCost D (f i)):ProjectsCost D (fun x=>𝔼 i,f i x):=by
  simp_rw [Finset.expect_eq_sum_div_card,div_eq_inv_mul]
  refine ProjectsCost.mul ?_ (by positivity)
  constructor
  · exact continuous_finsetSum _ (fun i _=>(h i).cont)
  · exact fun x=>integrable_finsetSum _ (fun i _=>(h i).int x)
  · intro x
    rw [integral_finsetSum _ (fun i _=>(h i).int x)]
    exact Finset.sum_le_sum (fun i _=>(h i).le x)
lemma Game.exists_opt_mem {p:Param} (g:Game p L) (I:Seg L) (z:ℝ)
    (hp:ProjectsCost D (g.obj z)) (ha:I.fst∈D) (hb:I.snd∈D) :
    ∃ x∈D,g.Opt I z x:=by
  obtain ⟨x,hx⟩:=g.exists_opt I z hp.cont
  obtain ⟨t,ht,h⟩:=exists_le_setAverage (by simp) (by simp) (hp.int x)
  simp [setAverage_eq] at h
  exact ⟨projCut D x t,livesProj_lives D (indic x) t,projCut_mem D ha hb hx.mem ht,
    fun hy=>h.trans ((hp.le x).trans (hx.le hy))⟩
end
end OAI.NumberTheory.RFS.Thermal
end
noncomputable section
namespace OAI.NumberTheory.RFS.Meter
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory MeasureTheory Filter Set
variable {X:Type*} [Flags X] (m:Meter X)
section
variable {S:Set X} {μ:Measure (X→ℝ)}
  (law:ScoreLaw S μ) (hs:∀ a,m.dial a∈S)
include law hs
private lemma ae_dial_smul (r:ℝ) (a) :
    ∀ᵐ w ∂μ,w (m.dial (r•a))=r*w (m.dial a):=by
  rcases le_total 0 r with h|h
  · rw [m.dial_smul h];exact law.ae_dil (hs _) h
  · have e:=law.ae_cadd (hs (r•a)) (hs ((-r)•a))
    have hn:0 ≤ -r:=by simpa using h
    rw [← m.dial_add, ← add_smul,add_neg_cancel,zero_smul,m.dial_zero,m.dial_smul hn] at e
    filter_upwards [e,law.ae_dil (hs a) hn,law.ae_zero] with w h k z
    linarith
private lemma dial_gauss (hr:rate X=1) (a b) :
    HasGaussianLaw (fun w=>(w (m.dial a),w (m.dial b))) μ:=by
  refine ⟨by fun_prop, ?_⟩
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  rw [Measure.map_map L.continuous.measurable (by fun_prop)]
  let r:=L (1,0)
  let s:=L (0,1)
  have e (x y:ℝ):L (x,y)=r*x+s*y:=by
    rw [show (x,y)=x•((1,0):ℝ×ℝ)+y•((0,1):ℝ×ℝ) from by ext <;> simp,
      map_add,map_smul,map_smul,mul_comm r,mul_comm s]
    rfl
  have eq:(L ∘ (fun w=>(w (m.dial a),w (m.dial b)))) =ᵐ[μ]
      (fun w=>w (m.dial (r•a+s•b))):=by
    filter_upwards [law.ae_cadd (hs (r•a)) (hs (s•b)),m.ae_dial_smul law hs r a,
      m.ae_dial_smul law hs s b] with w h ha hb
    rw [Function.comp_apply,m.dial_add,h,ha,hb,e]
  rw [Measure.map_congr eq,law.map_eval (hs _),m.dial_law,hr,ENNReal.ofReal_one,
    one_smul,one_smul]
  exact ⟨_,_,rfl⟩
private lemma dial_indep (hr:rate X=1) {a b:Vec} (h:Disjoint a.support b.support) :
    IndepFun (fun w=>w (m.dial a)) (fun w=>w (m.dial b)) μ:=by
  apply (m.dial_gauss law hs hr a b).indepFun_of_covariance_eq_zero
  simp only [covariance,law.integral (hs _),len_dial,mul_zero,sub_zero,
    law.integral_mul (hs a) (hs b),m.pair_dial_of_disjoint h]
end
lemma len_inf_dial (hr:rate X=1) {a b:Vec} (h:Disjoint a.support b.support)
    (s t:ℝ):len (cut (m.dial a) s⊓cut (m.dial b) t)
      = len (cut (m.dial a) s)*len (cut (m.dial b) t):=by
  obtain ⟨S,inc,hs⟩:=m.flat_dial.exists_max
  obtain ⟨μ,law⟩:=hs.scores
  have mem (c):=inc (mem_range_self c)
  have ha:=hs.cut_mem (mem a) s
  have hb:=hs.cut_mem (mem b) t
  have rank {u} (hu:ind u∈S):len u=μ.real (seen u):=by rw [law.measure_seen hu,one_mul]
  rw [rank (hs.patch.inf_mem ha hb),rank ha,rank hb,
    measureReal_congr (law.seen_inf ha hb)]
  let ea:=law.seen_cut (mem a) s
  let eb:=law.seen_cut (mem b) t
  rw [measureReal_congr (ea.inter eb),measureReal_congr ea,measureReal_congr eb]
  have hi:=(m.dial_indep law mem hr h).measure_inter_preimage_eq_mul
    (Ici s) (Ici t) measurableSet_Ici measurableSet_Ici
  exact (congrArg ENNReal.toReal hi).trans ENNReal.toReal_mul
variable {I J:Set ℕ}
lemma len_inf_eval (hr:rate X=1) {a b:Chamber} (ha:a.On I) (hb:b.On J)
    (d:Disjoint I J) (s t:ℝ) :
    len (cut (m.eval a) s⊓cut (m.eval b) t) =
      len (cut (m.eval a) s)*len (cut (m.eval b) t):=by
  rw [← m.eval_combine_left ha hb d, ← m.eval_combine_right ha hb d,
    cut_gateAct,cut_gateAct, ← OrderIso.map_inf,RIso.len_eq,RIso.len_eq,RIso.len_eq]
  exact m.len_inf_dial hr (Finset.disjoint_coe.mp (d.mono ha.support hb.support)) s t
lemma Ch.len_inf {m:Meter X} {x y:X} (hx:m.Ch I x) (hy:m.Ch J y)
    (hr:rate X=1) (d:Disjoint I J) (s t:ℝ) :
    len (cut x s⊓cut y t)=len (cut x s)*len (cut y t):=by
  obtain ⟨_,ha,rfl⟩:=hx
  obtain ⟨_,hb,rfl⟩:=hy
  exact m.len_inf_eval hr ha hb d s t
end OAI.NumberTheory.RFS.Meter
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set
variable (e:ℕ ↪ ℕ)
lemma agree_image (I:Set ℕ) (x y:TapeBits) :
    Agree (e '' I) x y↔Agree I (x ∘ e) (y ∘ e) :=
  ⟨fun h _ hi=>h _ ⟨_,hi,rfl⟩,fun h=>by rintro _ ⟨i,hi,rfl⟩;exact h i hi⟩
lemma agree_compl_image (I:Set ℕ) (x y:TapeBits) :
    Agree (e '' I)ᶜ x y ↔
      Agree Iᶜ (x ∘ e) (y ∘ e)∧Agree (range e)ᶜ x y:=by
  constructor
  · exact fun h =>
      ⟨fun _ hi=>h _ (by simpa using hi),
        fun _ hi=>h _ (fun hm=>hi (image_subset_range _ _ hm))⟩
  · rintro ⟨a,b⟩ i hi
    by_cases him:i∈range e
    · obtain ⟨j,rfl⟩:=him
      exact a j (fun hj=>hi ⟨j,hj,rfl⟩)
    · exact b i him
lemma Gate.comp_rename (g:Gate) (x):rename e g x ∘ e=g (x ∘ e) :=
  funext fun _=>rename_eval ..
namespace Meter
variable {X:Type*} [Flags X] (m:Meter X)
def rename:Meter X where
  action:=m.action.comp (Gate.rename e)
  dial a:=m.dial (a.embDomain e)
  dial_zero:=by rw [Finsupp.embDomain_zero,m.dial_zero]
  dial_dist_sq a b:=by
    have sub:(a-b).embDomain e=a.embDomain e - b.embDomain e :=
      map_sub (Finsupp.embDomain.addMonoidHom e) a b
    rw [m.dial_dist_sq, ← sub,varianceBits_rename]
  dial_law a:=by rw [m.dial_law,varianceBits_rename]
  pos S T g h:=by
    rw [embDomain_ones,embDomain_ones]
    refine m.pos _ _ (Gate.rename e g) fun x y => ?_
    rw [Finset.coe_map,Finset.coe_map,agree_image,agree_image,
      Gate.comp_rename,Gate.comp_rename,h]
  neg S T g h:=by
    have neg (a:Vec):(-a).embDomain e = -a.embDomain e :=
      map_neg (Finsupp.embDomain.addMonoidHom e) a
    rw [neg,neg,embDomain_ones,embDomain_ones]
    refine m.neg _ _ (Gate.rename e g) fun x y => ?_
    rw [Finset.coe_map,Finset.coe_map,agree_compl_image,agree_compl_image,
      Gate.comp_rename,Gate.comp_rename,h]
    apply and_congr_right
    intro _
    exact forall₂_congr fun i hi=>by rw [Gate.rename_out _ _ _ hi,Gate.rename_out _ _ _ hi]
lemma eval_rename (c:Chamber) :
    (m.rename e).eval c=m.eval (c.rename e):=rfl
end Meter
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR ProbabilityTheory
open scoped ENNReal
variable {α β:Type*} {r:TapeBits→α} {s:TapeBits→β}
variable {g:Gate} {S:Finset ℕ} {I:Set ℕ}
lemma Reg.presents (q:Reg α) (e:∀ x,r (g x)=q x):Presents r g q.bits :=
  fun _ _=>by rw [e,e,q.eq_iff]
lemma Balanced.reading_spec (h:Balanced r) :
    ∃ g S,Presents r g S∧reading r=⟨g,ones S⟩ ∧
      ∀ I,DependsOn r I→(reading r).On I:=by
  unfold reading
  split
  next e =>
    obtain ⟨hp,ho⟩:=e.choose_spec.choose_spec
    exact ⟨_,_,hp,rfl,ho⟩
  next e =>
    exfalso
    obtain ⟨B,hB,hmin⟩:=h.isLocal.minimal
    obtain ⟨q,hq⟩:=h.exists_reg hB
    obtain ⟨g,hg,p⟩:=h.exists_gate_on q.balanced hB (q.dep.mono hq)
    exact e ⟨g,q.bits,q.presents p,fun I hi=>Chamber.On.mono
      ⟨hg,by simpa using hq⟩ (hmin I hi)⟩
lemma Balanced.reading_on (h:Balanced r) (d:DependsOn r I):(reading r).On I:=by
  obtain ⟨_,_,_,_,p⟩:=h.reading_spec
  exact p _ d
namespace Meter
variable {X:Type*} [Flags X] (m:Meter X)
lemma ch_read (h:Balanced r) (d:DependsOn r I):m.Ch I (m.read r) :=
  m.ch_eval (h.reading_on d)
lemma read_eq (h:Balanced r) (p:Presents r g S) :
    m.read r=m.act g (m.dial (ones S)):=by
  obtain ⟨k,T,q,e,-⟩:=h.reading_spec
  have a:m.act (g⁻¹*k) (m.dial (ones T))=m.dial (ones S):=by
    apply m.pos
    intro x y
    rw [q,p]
    simp
  rw [read,e, ← a,act, ← gateAct_mul,mul_inv_cancel_left]
  rfl
lemma act_read (g:Gate) (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y↔s (g x)=s (g y)) :
    m.act g (m.read r)=m.read s:=by
  obtain ⟨k,T,p,-⟩:=hr.reading_spec
  have q:Presents s (g*k) T:=fun x y=>(p x y).trans (h ..)
  rw [m.read_eq hr p,m.read_eq hs q]
  exact (gateAct_mul ..).symm
lemma read_congr (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y↔s x=s y):m.read r=m.read s :=
  (gateAct_one ..).symm.trans (m.act_read 1 hr hs h)
lemma read_equiv (h:Balanced r) (e:α ≃ β) :
    m.read (fun w=>e (r w))=m.read r :=
  m.read_congr (h.equiv e) h fun _ _=>e.injective.eq_iff
lemma exists_read_reg (h:Balanced r) :
    ∃ g:Gate, ∃ q:Reg α,m.read r=m.act g (m.dial (ones q.bits)):=by
  obtain ⟨q,-⟩:=h.exists_reg (dependsOn_univ _)
  obtain ⟨g,hg⟩:=h.exists_gate q.balanced
  exact ⟨g,q,m.read_eq h (q.presents hg)⟩
@[simp] lemma len_read (r:TapeBits→α):len (m.read r)=0 :=
  m.len_eval _
lemma size_read_sq (h:Balanced r) :
    size (m.read r)^2=rate X*Real.log (Nat.card α):=by
  obtain ⟨_,q,e⟩:=m.exists_read_reg h
  rw [e,size_gateAct,m.size_dial_sq,q.variance]
lemma read_subsingleton [Subsingleton α] (r:TapeBits→α):m.read r=0:=by
  have h:=balanced_subsingleton r
  have hc:Nat.card α=1:=Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,h.nonempty⟩
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← size,m.size_read_sq h,hc]
  simp
lemma read_rename (h:Balanced r) (e:ℕ ↪ ℕ) :
    m.read (fun w=>r (w ∘ e))=m.eval ((reading r).rename e):=by
  obtain ⟨k,S,p,eq,-⟩:=h.reading_spec
  have q:Presents (fun w=>r (w ∘ e)) (Gate.rename e k) (S.map e):=by
    intro x y
    have comp (w):Gate.rename e k w ∘ e=k (w ∘ e):=funext fun _ =>
      Gate.rename_eval ..
    dsimp only
    rw [comp,comp, ← p,Finset.coe_map]
    exact ⟨fun hx i hi=>hx _ ⟨i,hi,rfl⟩,fun hx _ ⟨i,hi,e⟩=>e ▸ hx i hi⟩
  rw [m.read_eq (h.rename e) q,eq,eval,Chamber.gate_rename,Chamber.vec_rename]
  dsimp only
  rw [embDomain_ones]
lemma dist_read_rename (hr:Balanced r) (hs:Balanced s) (e:ℕ ↪ ℕ) :
    dist (m.read (fun w=>r (w ∘ e))) (m.read (fun w=>s (w ∘ e))) =
      dist (m.read r) (m.read s):=by
  rw [m.read_rename hr,m.read_rename hs,m.dist_eval_rename]
  rfl
lemma read_prod (h:Balanced (fun w=>(r w,s w))) :
    m.read (fun w=>(r w,s w))=cadd (m.read r) (m.read s):=by
  obtain ⟨q,-⟩:=h.fst.exists_reg (dependsOn_univ _)
  obtain ⟨p,d⟩:=h.snd.exists_reg_fresh q.bits
  obtain ⟨g,hg⟩:=h.exists_gate (q.prod p d.symm).balanced
  have r':∀ w,r (g w)=q w:=fun w=>congrArg Prod.fst (hg w)
  have s':∀ w,s (g w)=p w:=fun w=>congrArg Prod.snd (hg w)
  have hr:Balanced r:=h.fst
  have hs:Balanced s:=h.snd
  rw [m.read_eq h ((q.prod p d.symm).presents hg),m.read_eq hr (q.presents r'),
    m.read_eq hs (p.presents s'),Reg.prod_bits,ones_union d.symm,
    m.dial_add]
  exact gateAct_cadd ..
lemma pair_read_zero (h:Balanced (fun w=>(r w,s w))) :
    pair (m.read r) (m.read s)=0:=by
  have hr:Balanced r:=h.fst
  have hs:Balanced s:=h.snd
  have e:=m.size_read_sq h
  rw [m.read_prod h,size_sq_cadd,m.size_read_sq hr,m.size_read_sq hs,
    Nat.card_prod,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hr.card_pos.ne')
      (Nat.cast_ne_zero.mpr hs.card_pos.ne')] at e
  linarith
lemma pair_read (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y→s x=s y) :
    pair (m.read r) (m.read s)=rate X*Real.log (Nat.card β):=by
  obtain ⟨e,he⟩:=hr.eq_of_finer hs h
  let t:=fun w=>(e (r w)).2
  have eq:(fun w=>e (r w))=(fun w=>(s w,t w)) :=
    funext fun w=>Prod.ext (he w) rfl
  have k:Balanced (fun w=>(s w,t w)):=eq ▸ hr.equiv e
  rw [← m.read_equiv hr e,eq,m.read_prod k,pair_cadd_left,m.pair_read_zero k,
    m.size_read_sq hs,add_zero]
lemma dist_read_sq (hr:Balanced r) (hs:Balanced s)
    (h:∀ x y,r x=r y→s x=s y) :
    dist (m.read r) (m.read s)^2 =
      rate X*(Real.log (Nat.card α) - Real.log (Nat.card β)):=by
  rw [dist_sq_eq,m.pair_read hr hs h,m.size_read_sq hr,m.size_read_sq hs]
  ring
end Meter
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology
namespace Chamber
abbrev Sample:=Gate×(ℕ →₀ ℚ)
def ofSample (x:Sample):Chamber:=⟨x.1,x.2.mapRange (↑) Rat.cast_zero⟩
lemma sample_approx {X:Type*} [Flags X] (m:Meter X) (e:ℕ ↪ ℕ) (z:Chamber) :
    ∃ q:ℕ→Sample,Tendsto (fun n=>m.eval ((ofSample (q n)).rename e)) atTop
      (𝓝 (m.eval (z.rename e))):=by
  have ex (x:ℝ):∃ u:ℕ→ℚ,Tendsto (fun n=>(u n:ℝ)) atTop (𝓝 x) ∧
      (x=0 → ∀ n,u n=0):=by
    by_cases h:x=0
    · exact ⟨0,by simp [h],fun _ _=>rfl⟩
    obtain ⟨u,_,_,hu⟩:=Rat.denseRange_cast.exists_seq_strictMono_tendsto
      (fun _ _=>Rat.cast_le.mpr) x
    exact ⟨u,hu,fun hx=>(h hx).elim⟩
  choose u lim zero using ex
  let q:ℕ→Sample:=fun n=>⟨z.gate,z.vec.mapRange (u · n) (zero _ rfl n)⟩
  let a (n):=(ofSample (q n)).vec
  have sub (n):(a n - z.vec).support ⊆ z.vec.support:=by
    dsimp only [a,q,ofSample]
    exact Finsupp.support_sub.trans (Finset.union_subset
      (Finsupp.support_mapRange.trans Finsupp.support_mapRange) Finset.Subset.rfl)
  have vlim:Tendsto (fun n=>varianceBits (a n - z.vec)) atTop (𝓝 0):=by
    have bit (i):Tendsto (fun n=>((a n - z.vec) i)^2) atTop (𝓝 0):=by
      simpa [a,q,ofSample] using ((lim (z.vec i)).sub_const (z.vec i)).pow 2
    simpa [varianceBits_eq (sub _)] using (tendsto_finsetSum z.vec.support
      (fun i _=>bit i)).const_mul (Real.log 2)
  refine ⟨q,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  simp only [m.dist_eval_rename]
  change Tendsto (fun n=>dist (gateAct m.action z.gate (m.dial (a n)))
      (gateAct m.action z.gate (m.dial z.vec))) _ _
  simpa [← m.dial_dist_sq,Real.sqrt_sq dist_nonneg] using (vlim.const_mul (rate X)).sqrt
end Chamber
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.BlockSystem
open Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory MeasurableSpace ProbabilityTheory
universe u
variable [FlagTheory.{u}] {L:Type u} [RankLat L] (S:BlockSystem L)
include S in
lemma probability {X:Set (F L)} {μ} (law:ScoreLaw X μ) :
    IsProbabilityMeasure μ:=by
  have:=law.finite
  have:μ.real Set.univ=1:=by rw [law.mass,S.normalized,mul_one]
  exact ⟨by simpa using congrArg ENNReal.ofReal this⟩
abbrev info (X:Set (F L)) (A:Set ℕ):MeasurableSpace (F L→ℝ) :=
  ⨆ x∈X, ⨆ (_:S.On A x),MeasurableSpace.comap (fun ω=>ω x) inferInstance
variable {X:Set (F L)} {A B:Set ℕ}
lemma measurable_score {x:F L} (xf:x∈X) (xa:S.On A x) :
    Measurable[S.info X A] (fun ω=>ω x):=by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le x (le_iSup_of_le xf (le_iSup_of_le xa le_rfl))
lemma indep_info {μ} (hX:MaxFlat X) (law:ScoreLaw X μ) (h:Disjoint A B) :
    Indep (S.info X A) (S.info X B) μ:=by
  let:=S.probability law
  let E (C:Set ℕ):Set (Set (F L→ℝ)) :=
    {R | MeasurableSet R ∧ ∃ U:Obj (F L),
      ind U∈X∧U∈S.lattice C∧seen U =ᵐ[μ] R}
  have piSys (C):IsPiSystem (E C):=by
    rintro R ⟨mR,U,fu,cu,e⟩ R' ⟨mR',U',fu',cu',e'⟩ _
    exact ⟨mR.inter mR',U⊓U',hX.patch.inf_mem fu fu',(S.lattice C).inf_mem cu cu',
      (law.seen_inf fu fu').trans (e.inter e')⟩
  have le (C):S.info X C≤generateFrom (E C):=by
    refine iSup_le fun x=>iSup_le fun xf=>iSup_le fun xc => ?_
    rw [← measurable_iff_comap_le]
    apply measurable_of_Ici
    intro t
    refine GenerateMeasurable.basic _ ?_
    exact ⟨(measurable_pi_apply x) measurableSet_Ici,cut x t,
      hX.cut_mem xf t,xc t,law.seen_cut xf t⟩
  refine indep_of_indep_of_le ?_ (le A) (le B)
  apply IndepSets.indep' (p1:=E A) (p2:=E B) (fun _ e=>e.1) (fun _ e=>e.1) (piSys A) (piSys B)
  rw [IndepSets_iff]
  rintro R T ⟨-, U,fu,au,e⟩ ⟨-, V,fv,bv,e'⟩
  rw [← measure_congr e, ← measure_congr e',
    ← measure_congr ((law.seen_inf fu fv).trans (e.inter e'))]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
    (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))).mp
  rw [ENNReal.toReal_mul]
  change μ.real _=μ.real _*μ.real _
  rw [law.measure_seen (hX.patch.inf_mem fu fv),law.measure_seen fu,
    law.measure_seen fv,S.indep h au bv,one_mul,one_mul,one_mul]
lemma indepFun {μ} (hX:MaxFlat X) (law:ScoreLaw X μ) (h:Disjoint A B)
    {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f:(F L→ℝ)→α} {g:(F L→ℝ)→β}
    (hf:Measurable[S.info X A] f) (hg:Measurable[S.info X B] g) :
    IndepFun f g μ :=
  indep_of_indep_of_le (S.indep_info hX law h) hf.comap_le hg.comap_le
lemma displ_add (h:Disjoint A B) {x x' y y':F L}
    (hx:S.On A x) (hy:S.On B y) (hx':S.On A x') (hy':S.On B y') :
    displ (cadd x y) (cadd x' y')=(displ x x').conv (displ y y'):=by
  obtain ⟨Z,z,xf,yf,xf',yf'⟩:=S.flat_rect h hx hy hx' hy'
  obtain ⟨μ,law⟩:=z.scores
  have:=law.finite
  have mp {a b} (af:a∈Z) (bf:b∈Z) :
      μ.map (fun ω=>ω b - ω a)=displ a b:=by simpa using law.map_diff af bf
  have k:IndepFun (fun ω=>ω x' - ω x) (fun ω=>ω y' - ω y) μ :=
    S.indepFun z law h
      ((S.measurable_score xf' hx').sub (S.measurable_score xf hx))
      ((S.measurable_score yf' hy').sub (S.measurable_score yf hy))
  rw [← mp (z.flat.cadd_mem xf yf) (z.flat.cadd_mem xf' yf'),
    ← mp xf xf', ← mp yf yf', ← k.map_add_eq_map_conv_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [law.ae_cadd xf yf,law.ae_cadd xf' yf'] with ω e e'
  rw [Pi.add_apply,e,e']
  ring
end OAI.NumberTheory.RFS.BlockSystem
end
noncomputable section
namespace OAI.NumberTheory.RFS
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Topology Set MeasureTheory
namespace Levels
variable {X Y:Type*} [Flags X] [Flags Y]
lemma displ_round (g:Levels) (x:X) :
    displ (g.round x) x=(displ 0 x).map (fun t=>t - g.snap t):=by
  obtain ⟨S,h,hy,hx⟩:=exists_maxFlat_pair (g.round x) x
  obtain ⟨μ,k⟩:=h.scores
  have ex:μ.map (fun ω=>ω x)=displ 0 x:=by simpa using k.map_eval hx
  have ey:μ.map (fun ω=>ω x - ω (g.round x))=displ (g.round x) x:=by
    simpa using k.map_diff hy hx
  have hm:Measurable (fun t=>t - g.snap t):=measurable_id.sub g.monotone_snap.measurable
  rw [← ey, ← ex,Measure.map_map hm
    (measurable_pi_apply _)]
  apply Measure.map_congr
  filter_upwards [g.round_score k hx hy] with ω he
  rw [he]
  rfl
lemma dist_round_congr (g:Levels) {x:X} {y:Y} (h:displ 0 x=displ 0 y) :
    dist (g.round x) x=dist (g.round y) y:=by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [← displ_second (bt_tight _) (bt_tight _),displ_round,h]
lemma exists_avoiding (a b:ℝ) {S:Set ℝ} (h:S.Countable)
    {ε:ℝ} (he:0<ε) :
    ∃ g:Levels,g.lo≤a∧b≤g.hi∧g.mesh≤ε ∧ ∀ i,g i∉S:=by
  obtain ⟨n,hn⟩:=exists_nat_gt ((b - a)/ε)
  let E := ⋃ i:ℕ,(fun y:ℝ=>y - i*ε) '' S
  have hE:E.Countable:=countable_iUnion (fun _=>h.image _)
  obtain ⟨x,hx,hx'⟩ :=
    (Measure.dense_of_ae (hE.ae_notMem volume)).exists_between
      (show b - n*ε<a by linarith [(div_lt_iff₀ he).mp hn])
  refine ⟨uniform n x ε he,(uniform_lo ..).trans_le hx'.2.le, ?_,
    mesh_le _ he.le (fun i=>(uniform_jump ..).le),fun i hi=>hx ?_⟩
  · rw [uniform_hi];exact (sub_lt_iff_lt_add.mp hx'.1).le
  · exact mem_iUnion.mpr ⟨i.val,_,hi,add_sub_cancel_right ..⟩
lemma dist_round_unit {x:X} {g:Levels}
    (h:InCap g.lo g.hi x) (hr:rate X=1) :
    dist (g.round x) x≤g.mesh:=by
  simpa only [hr,Real.sqrt_one,one_mul] using g.dist_round h
end Levels
namespace CutMatch
variable {ι:Type*} {l:Filter ι} {X:ι→Type*} {Y:Type*}
  [∀ i,Flags (X i)] [Flags Y]
  (M:CutMatch l X Y) {x:∀ i,X i} {y:Y}
lemma lim_of_common_law
    (h:∀ t,M.Rel (fun i=>cut (x i) t) (cut y t))
    (k:∀ i,displ 0 (x i)=displ 0 y) :
    M.Lim x y:=by
  intro ε he
  obtain ⟨n,hn⟩:=(Metric.tendsto_nhds.mp (Levels.tendsto_round_approx y) ε he).exists
  exact ⟨_,_,M.step_round (Levels.approx n) (fun _=>h _),
    fun i=>(Levels.dist_round_congr _ (k i)).trans_lt hn,hn⟩
lemma lim_of_cap {a b:ℝ}
    (r:∀ i,rate (X i)=1) (s:rate Y=1)
    (p:∀ i,InCap a b (x i)) (q:InCap a b y)
    (h:∀ t,ContinuousAt (cut y) t→M.Rel (fun i=>cut (x i) t) (cut y t)) :
    M.Lim x y:=by
  intro ε he
  obtain ⟨g,l,u,m,c⟩:=Levels.exists_avoiding a b (countable_cut y) (half_pos he)
  have lt:=m.trans_lt (half_lt_self he)
  exact ⟨_,_,M.step_round g (fun j=>h _ (not_not.mp (c _))),
    fun i=>(Levels.dist_round_unit ((p i).mono l u) (r i)).trans_lt lt,
    (Levels.dist_round_unit (q.mono l u) s).trans_lt lt⟩
end CutMatch
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS.Seed
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module Filter
structure Input (E:Geo) (S:Finset Nat.Primes) (u:Param)
    (p:Nat.Primes) (M:ℕ) (T:Twist E):Prop where
  clean:p∉S
  low:u.P≤log p.val
  high:log p.val≤2*u.P
  ple:p.val≤M
  logM:log M≤u.P^103
  killed:T.Killed M
  hard:T.Hard (u.P^(10*Param.B))
structure Fine (E:Geo) (S:Finset Nat.Primes) (u:Param)
    (p:Nat.Primes) (T:Twist E)
    (K:Amb) [NumberField K] (P:Pt):Prop where
  defined:T.Defined K P
  grid:EC.grid u.D≤Defined E K
  unram:Unram K p
  logdeg:log (finrank ℚ K)≤u.P^110
  disc:rdLog K≤u.P^900
  exc:∀ q∈S, ∀ e:Pad q,localDiff K e≤u.L * √u.L
def Often (K:Amb) [NumberField K] {p:Nat.Primes}
    (r:ℝ) (f:Pad p→Prop):Prop :=
  ∃ s:Finset (FinEmb K p),
    r*finrank ℚ K ≤ s.card ∧ ∀ e,padRes K e∈s→f e
def Approx:Prop :=
  ∀ (E:Geo) (S:Finset Nat.Primes),(∀ q∉S,E.Good q) →
  ∀ᶠ u in large, ∀ (p:Nat.Primes) (M:ℕ) (T:Twist E),
    Input E S u p M T →
    (∃ (K:Amb) (_:NumberField K) (P:Pt),
      Fine E S u p T K P ∧
      height E P≤u.P^2/(u.D:ℝ)^2 ∧
      Often K (1 - (u.P^200)⁻¹) (fun e:Pad p =>
        ∃ τ∈grid u.D,E.rho (.fin e) (P - T.ctr e - τ)<1)) ∧
    (∀ τ∈grid u.D, ∃ (K:Amb) (_:NumberField K) (P:Pt),
      Fine E S u p T K P ∧
      height E P≤u.X^20 * √u.X ∧
      Often K (u.X^40)⁻¹ (fun e:Pad p=>E.rho (.fin e) (P - T.ctr e)<1) ∧
      Often K (u.X^40)⁻¹ (fun e:Pad p=>E.rho (.fin e) (P - T.ctr e - τ)<1))
end OAI.NumberTheory.RFS.Seed
end
noncomputable section
namespace OAI.NumberTheory.RFS
namespace Seed
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real Module Filter
def twoOrThree (q:Nat.Primes):ℕ:=if q.val=2 then 3 else 2
def Auxiliary:Prop :=
  ∀ (E:Geo) (S:Finset Nat.Primes),(∀ q∉S,E.Good q) →
  ∀ᶠ u in large, ∀ (p:Nat.Primes) (M:ℕ) (T:Twist E),
    Input E S u p M T →
    (∃ (L:Amb) (_:NumberField L),T.Defined L 0∧grid M≤Defined E L ∧
      adelicCost L≤u.P^210) →
    ∃ (K:Amb) (_:NumberField K) (P:Pt),T.Defined K P ∧
      P∈Algebraic E∧height E P≤exp (-u.P)∧finrank ℚ K≤M^2∧adelicCost K≤u.P^220 ∧
      ∀ q∈insert p S, ∀ e:Pad q, ∃ j:ℕ, ∀ g:AutC,Fixes g (padQ e) →
        (∀ A∈grid ((twoOrThree q)^j),E.auto g A=A)→Fixes g K
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
namespace Seed
set_option maxRecDepth 16384 in
lemma two_le_twoOrThree (q):2≤twoOrThree q:=by unfold twoOrThree;split <;> decide
set_option maxRecDepth 16384 in
lemma twoOrThree_le (q):twoOrThree q≤3:=by unfold twoOrThree;split <;> decide
set_option maxRecDepth 16384 in
lemma twoOrThree_coprime (q:Nat.Primes):Nat.Coprime q.val (twoOrThree q):=by
  unfold twoOrThree
  split
  · rename_i h;rw [h];decide
  · exact (Nat.coprime_primes q.prop Nat.prime_two).mpr ‹_›
set_option maxRecDepth 16384 in
lemma twoOrThree_unit {q:Nat.Primes} (e:Pad q) (j:ℕ) :
    (World.fin e).v ((twoOrThree q^j:ℕ):ℂ)=1 :=
  (World.v_nat_unit ..).mpr (q.prop.coprime_iff_not_dvd.mp ((twoOrThree_coprime q).pow_right j))
namespace Aux
set_option maxRecDepth 16384 in
private lemma squares {ℓ:ℕ} (h:0<ℓ) (d n:ℕ) (hn:n<(ℓ^2)^d) :
    ∃ (ι:Type) (_:Fintype ι) (k:ι→ℕ),
      (∀ i,k i ∣ ℓ^d)∧Fintype.card ι≤ℓ^2*d ∧ ∑ i,k i^2=n:=by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero,Nat.lt_one_iff] at hn
    exact ⟨Fin 0,inferInstance,Fin.elim0,by simp [hn]⟩
  | succ d ih =>
    rw [pow_succ] at hn
    obtain ⟨ι,_,k,hk,hc,hs⟩:=ih (n/ℓ^2) ((Nat.div_lt_iff_lt_mul (pow_pos h _)).mpr hn)
    refine ⟨Fin (n % ℓ^2) ⊕ ι,inferInstance,
      Sum.elim (fun _=>1) (fun i=>ℓ*k i),?_,?_,?_⟩
    · rintro (_|i)
      · exact one_dvd _
      · rw [pow_succ' ℓ d]
        exact mul_dvd_mul_left _ (hk i)
    · rw [Fintype.card_sum,Fintype.card_fin,Nat.mul_succ,add_comm (_*d)]
      exact add_le_add (Nat.mod_lt _ (pow_pos h _)).le hc
    · simpa [mul_pow,←Finset.mul_sum,hs] using Nat.mod_add_div n (ℓ^2)
set_option maxRecDepth 16384 in
private lemma squares_param (u:Param) (q:Nat.Primes) (m:ℕ) (hm:2 ≤ m)
    (hlog:Real.log m≤u.P^103) :
    ∃ (d:ℕ) (ι:Type) (_:Fintype ι) (k:ι→ℕ),
      (∀ i,k i ∣ twoOrThree q^d) ∧
      (Fintype.card ι:ℝ)+2≤u.P^104 ∧
      2 + ∑ i,k i^2=m^2:=by
  let d := ⌈100*u.P^103⌉₊
  obtain ⟨ι,_,k,hk,hc,hs⟩:=squares (ℓ:=twoOrThree q)
    (by have:=two_le_twoOrThree q;omega) d (m^2-2)
    ((Nat.sub_le ..).trans_lt (by unfold d;(have hm2:(0:ℝ)< m:=(by exact_mod_cast (show 0< m by omega));have e:(2:ℝ)≤twoOrThree q:=(by exact_mod_cast two_le_twoOrThree q);have t:(0:ℝ)<twoOrThree q:=(by linarith only [e]);have a:=Real.log_two_gt_d9.le.trans (Real.log_le_log (by norm_num) e);have b:=Nat.le_ceil (100*u.P^103);have x:=mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) ⌈100*u.P^103⌉₊);have hp:=pow_pos u.P_pos 103;apply Nat.cast_lt (α:=ℝ) |>.mp;push_cast;apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp;rw [Real.log_pow,Real.log_pow,Real.log_pow];push_cast;linarith only [x,hp,b,hlog])))
  refine ⟨d,ι,inferInstance,k,hk,?_,?_⟩
  · unfold d at hc;(have hp:=pow_pos u.P_pos 103;have h1:(Fintype.card ι:ℝ)≤3^2*(⌈100*u.P^103⌉₊:ℝ):=(by exact_mod_cast hc.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (twoOrThree_le q) 2)));have h2:=Nat.ceil_lt_add_one (show (0:ℝ)≤100*u.P^103 by positivity);linarith only [h1,h2,u.coefP (a:=103) (b:=104) (c:=1000) (by decide) (by norm_num),one_le_pow₀ u.P0 (n:=103)])
  · rw [hs,Nat.add_sub_cancel' (by nlinarith)]
variable {E:Geo} {q:Nat.Primes} {e:Pad q} {k:ℕ}
set_option maxRecDepth 16384 in
private lemma far {P Q:Pt} (h:E.rho (.fin e) P<E.rho (.fin e) Q) :
    E.rho (.fin e) (P-Q)=E.rho (.fin e) Q:=by
  have hd:dst E e P 0<dst E e 0 Q:=by simpa [dst]
  simpa [dst] using dst_far hd
set_option maxRecDepth 16384 in
private lemma depth (hk:(World.fin e).v (k:ℂ)=1) (n:ℕ) (hn:0<n) :
    ∃ P∈Defined E (padQ e),E.rho (.fin e) (k•P)=rad q^n:=by
  obtain ⟨P,hp,h⟩:=exists_depth E e n hn
  exact ⟨P,hp,(E.rho_unit _ (h.trans_lt (pow_lt_one₀ (rad_pos q).le (rad_lt q) hn.ne')) hk).trans h⟩
set_option maxRecDepth 16384 in
private lemma pair (hk:(World.fin e).v (k:ℂ)=1)
    (D:Pt) (hD:D∈Defined E (padQ e)) :
    ∃ U∈Defined E (padQ e), ∃ V∈Defined E (padQ e),U+V=D ∧
      rad q^3≤E.rho (.fin e) (k•U)∧rad q^3≤E.rho (.fin e) (k•V) ∧
      rad q^3≤E.rho (.fin e) (k•U - k•V):=by
  have h3:rad q^3<rad q^2:=pow_lt_pow_right_of_lt_one₀ (rad_pos q) (rad_lt q) (by decide)
  rcases lt_or_ge (E.rho (.fin e) (k•D)) (rad q^2) with h | h
  · obtain ⟨U,hu,hr⟩:=depth (E:=E) hk 1 (by decide)
    rw [pow_one] at hr
    have ht:=(rad_sq q).trans_eq hr.symm
    refine ⟨U,hu,D-U,AddSubgroup.sub_mem _ hD hu,by abel,(h3.trans ht).le,?_,?_⟩
    · rw [smul_sub,far (h.trans ht)]
      exact (h3.trans ht).le
    have hb:=((World.fin e).v_nat_both 2 (by decide)).2.1
    have hd:rad q^2≤E.rho (.fin e) ((2:ℕ)•k•U):=by
      have hq:rad q≤(World.fin e).v ((2:ℕ):ℂ) :=
        (inv_anti₀ (by norm_num:(0:ℝ)<((2:ℕ):ℝ)) (by exact_mod_cast q.prop.two_le:((2:ℕ):ℝ)≤q.val)).trans hb
      rw [E.rho_exact _ _ (by rw [hr];exact (pow_lt_pow_right_of_lt_one₀ (rad_pos q) (rad_lt q) (by decide:1<4)).trans_le (by rw [pow_one];exact hq))]
      rw [hr,sq]
      exact mul_le_mul_of_nonneg_right hq (rad_pos q).le
    rw [smul_sub,show k•U - (k•D - k•U)=(2:ℕ)•k•U - k•D by rw [two_smul];abel,
      E.rho_sub_swap,far (h.trans_le hd)]
    exact h3.le.trans hd
  · obtain ⟨U,hu,hr⟩:=depth (E:=E) hk 3 (by decide)
    have hb:E.rho (.fin e) (k•(D-U))=E.rho (.fin e) (k•D):=by
      rw [smul_sub,E.rho_sub_swap]
      exact far ((hr.trans_lt h3).trans_le h)
    refine ⟨U,hu,D-U,AddSubgroup.sub_mem _ hD hu,by abel,hr.ge,h3.le.trans (h.trans_eq hb.symm),?_⟩
    rw [far ((hr.trans_lt h3).trans_le (h.trans_eq hb.symm)),hb]
    exact h3.le.trans h
set_option maxRecDepth 16384 in
private def cons {ι α:Type} (x:α) (f:ι→α):Option ι→α
  | none=>x
  | some i=>f i
set_option maxRecDepth 16384 in
private lemma pairwise_cons {ι:Type} {X:Pt} {A:ι→Pt} {r:ℝ}
    (h:Pairwise fun i j=>r<E.rho (.fin e) (k•A i - k•A j))
    (hX:∀ i,r<E.rho (.fin e) (k•A i - k•X)) :
    Pairwise fun i j=>r<E.rho (.fin e) (k•cons X A i - k•cons X A j):=by
  rintro (_|i) (_|j) hn
  · contradiction
  · rw [E.rho_sub_swap]
    exact hX j
  · exact hX i
  · exact h (fun h=>hn (congrArg some h))
set_option maxRecDepth 16384 in
private lemma spots (hk:(World.fin e).v (k:ℂ)=1)
    (ι:Type) [Fintype ι] (c:ι→ℕ)
    (D:Pt) (hD:D∈Defined E (padQ e)) :
    ∃ A:Option (Option ι)→Pt,(∀ i,A i∈Defined E (padQ e)) ∧
      ∑ i,cons 1 (cons 1 c) i^2•A i=D ∧
      Pairwise fun i j =>
        rad q^(Fintype.card ι+6)<E.rho (.fin e) (k•A i - k•A j):=by
  let n:=Fintype.card ι+6
  have anti {i j:ℕ} (h:i<j):=pow_lt_pow_right_of_lt_one₀ (rad_pos q) (rad_lt q) h
  have h3:rad q^n<rad q^3:=anti (by omega)
  let f:=Fintype.equivFin ι
  choose A hA hr using fun i=>depth (E:=E) hk ((f i).val+5) (by omega)
  let S := ∑ i,c i^2•A i
  let G:=Defined E (padQ e)
  have hS:S∈G:=G.sum_mem fun i _=>G.nsmul_mem (hA i) _
  obtain ⟨U,hu,V,hv,hs,hru,hrv,hsep⟩:=pair hk _ (G.sub_mem hD hS)
  have farA (i) {X} (hX:rad q^3≤E.rho (.fin e) (k•X)) :
      rad q^n<E.rho (.fin e) (k•A i - k•X):=by
    rw [far (((hr i).trans_lt (anti (by omega))).trans_le hX)]
    exact h3.trans_le hX
  have ord {i j} (h:f j<f i) :
      rad q^n<E.rho (.fin e) (k•A i - k•A j):=by
    rw [far (((hr i).trans_lt (anti (by omega))).trans_eq (hr j).symm),hr]
    exact anti (by omega)
  refine ⟨cons V (cons U A), ?_, ?_,pairwise_cons (pairwise_cons ?_ (fun i=>farA i hru)) ?_⟩
  · rintro (_|_|i)
    · exact hv
    · exact hu
    · exact hA i
  · simp only [Fintype.sum_option,cons,one_pow,one_smul]
    change V+(U+S)=D
    rw [← add_assoc,add_comm V U,hs,sub_add_cancel]
  · intro i j hij
    rcases lt_or_gt_of_ne (f.injective.ne hij) with h|h
    · rw [E.rho_sub_swap]
      exact ord h
    · exact ord h
  · rintro (_|i)
    · exact h3.trans_le hsep
    · exact farA i hrv
set_option maxRecDepth 16384 in
structure Blocks (T:Twist E) (m:ℕ) (e:Pad q) where
  ι:Type
  [ft:Fintype ι]
  i₀:ι
  k:ι→ℕ
  d:ℕ
  dvd:∀ i,k i ∣ twoOrThree q^d
  total : ∑ i,k i^2=m^2
  C:ι→Pt
  defined:∀ i,T.Defined (padQ e) (C i)
  sum : ∑ i,k i^2•C i=0
  sep:Pairwise fun i j=>rad q^(Fintype.card ι+4) <
    E.rho (.fin e) ((twoOrThree q^d)•(C i - C j))
set_option maxRecDepth 16384 in
instance rinst5b9822d3:rankInstanceType (@Blocks.ft) := @Blocks.ft
set_option maxRecDepth 16384 in
lemma exists_blocks (T:Twist E) (u:Param) (e:Pad q) {m:ℕ} (hm:2 ≤ m)
    (hk:T.Killed m) (hlog:Real.log m≤u.P^103) :
    ∃ B:Blocks T m e,(Fintype.card B.ι:ℝ)≤u.P^104:=by
  obtain ⟨d,ι,_,c,hc,hsize,ht⟩:=squares_param u q m hm hlog
  let s:=T.ctr e
  have hs : -(m^2•s)∈Defined E (padQ e):=by
    intro g hg
    have he:E.auto g s+T.coc g=s:=T.fix e g hg
    rw [map_neg,map_nsmul,show E.auto g s=s - T.coc g from eq_sub_of_add_eq he,
      smul_sub,sq,mul_smul,mul_smul,hk,smul_zero,sub_zero]
  obtain ⟨A,hA,hSum,hSep⟩:=spots (twoOrThree_unit e d) ι c _ hs
  let k:=cons 1 (cons 1 c)
  have ht' : ∑ i,k i^2=m^2:=by
    simpa [Fintype.sum_option,k,cons,←add_assoc] using ht
  refine ⟨⟨Option (Option ι),none,k,d,?_,ht',fun i=>s+A i,
    fun i=>(T.defined_ctr e).add (hA i),?_,?_⟩,?_⟩
  · rintro (_|_|i)
    · exact one_dvd _
    · exact one_dvd _
    · exact hc i
  · simp only [smul_add,Finset.sum_add_distrib,←Finset.sum_smul,ht']
    rw [hSum,add_neg_cancel]
  · intro i j hij
    simp only [add_sub_add_left_eq_sub,smul_sub,Fintype.card_option]
    exact hSep hij
  · change (Fintype.card (Option (Option ι)):ℝ)≤_
    simp only [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    linarith only [hsize]
end Aux
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
lemma sum_grid (k:ℕ) [NeZero k] : ∑ t:Grid k,t.val=0:=by
  let f:=(grid k).subtype.comp Grid.pair
  rw [← Equiv.sum_comp Grid.ofPair.toEquiv]
  change (∑ x,f x)=0
  rw [← map_sum,Fintype.sum_prod_type]
  have:(∑ i:ZMod k, ∑ j:ZMod k,(i,j))=0:=by
    ext
    · simp [Prod.fst_sum,ZMod.card,nsmul_eq_mul]
    · simp [Prod.snd_sum,ZMod.card,nsmul_eq_mul]
  rw [this,map_zero]
namespace Seed.Aux.Blocks
variable {E:Geo} {T:Twist E} {q:Nat.Primes} {e:Pad q} {m:ℕ} (B:Blocks T m e)
def N:=Fintype.card B.ι
def depth:=B.N+4
def radius:=rad q^B.depth
lemma radius_pos:0<B.radius:=pow_pos (rad_pos q) _
lemma radius_lt:B.radius<1:=pow_lt_one₀ (rad_pos q).le (rad_lt q) (by unfold depth;omega)
abbrev level:=twoOrThree q^B.d
instance (i:B.ι):NeZero (B.k i) :=
  ⟨ne_zero_of_dvd_ne_zero
    (pow_pos (lt_of_lt_of_le (by decide) (two_le_twoOrThree q)) B.d).ne' (B.dvd i)⟩
lemma unit (i:B.ι):(World.fin e).v (B.k i:ℂ)=1 :=
  (World.v_nat_unit ..).mpr fun h =>
    (World.v_nat_unit ..).mp (twoOrThree_unit e B.d) (dvd_trans h (B.dvd i))
abbrev Index:=Σ i,Grid (B.k i)
instance:Nonempty B.Index:=⟨⟨B.i₀,0⟩⟩
lemma card:Fintype.card B.Index=m^2:=by
  simp [Index,Fintype.card_sigma,Grid.card,B.total]
def root (x:B.Index):Pt:=B.C x.1+x.2.val
lemma sum_root : ∑ x,B.root x=0:=by
  rw [Fintype.sum_sigma]
  simp [root,Finset.sum_add_distrib,sum_grid,Grid.card,B.sum]
lemma level_root (x):B.level•B.root x=B.level•B.C x.1:=by
  rw [root,smul_add,mem_grid.mp (grid_mono (B.dvd x.1) x.2.property),add_zero]
lemma sep_root:Pairwise fun x y=>B.radius<E.rho (.fin e) (B.root x - B.root y):=by
  intro x y h
  by_cases he:x.1=y.1
  · obtain ⟨i,s⟩:=x;obtain ⟨j,t⟩:=y
    obtain rfl:i=j:=he
    have ne:s.val≠t.val:=by rintro e;have:=Subtype.ext e;subst s;contradiction
    simp only [root,add_sub_add_left_eq_sub,
      E.rho_grid_unit _ (B.unit i) ((grid _).sub_mem s.property t.property) (sub_ne_zero.mpr ne)]
    exact B.radius_lt
  · apply lt_of_lt_of_le _ (E.rho_nsmul_le _ B.level _)
    rw [smul_sub,level_root,level_root,← smul_sub]
    exact B.sep he
lemma inj_root:Function.Injective B.root:=by
  intro x y h
  by_contra ne
  have:0<E.rho (.fin e) (B.root x - B.root y):=B.radius_pos.trans (B.sep_root ne)
  simp [h] at this
lemma root_padAlg (x):B.root x∈Defined E (padAlg e) :=
  (Twist.defined_iff (T.defined_zero_alg.mono (alg_le_padAlg e))).mp
    (((B.defined x.1).mono (padQ_le e)).add
      (Defined.mono (alg_le_padAlg e) (grid_algebraic E _ x.2.property)))
lemma twist_root {g:AutC} (hg:Fixes g (padQ e)) (x) :
    ∃ y,B.root y=T.twist g (B.root x):=by
  rw [root,Twist.twist_add,B.defined x.1 g hg]
  exact ⟨⟨x.1,⟨E.auto g x.2.val,by simp [mem_grid,← map_nsmul,x.2.val_killed]⟩⟩,rfl⟩
lemma fixed_root {g:AutC} (hg:Fixes g (padQ e))
    (h:∀ X∈grid B.level,E.auto g X=X) (x) :
    T.twist g (B.root x)=B.root x:=by
  rw [root,Twist.twist_add,B.defined x.1 g hg,h _ (grid_mono (B.dvd x.1) x.2.property)]
lemma offset:∃ Y∈Defined E (padQ e),E.rho (.fin e) Y=B.radius :=
  exists_depth E e B.depth (by unfold depth;omega)
lemma avoid:∃ P,T.Defined (padQ e) P ∧ ∀ x,B.root x≠P:=by
  obtain ⟨Y,hy,h⟩:=B.offset
  let x:B.Index:=⟨B.i₀,0⟩
  have hx:T.Defined (padQ e) (B.root x):=by simpa [x,root] using B.defined B.i₀
  refine ⟨_,hx.add hy,fun y he => ?_⟩
  have hr:E.rho (.fin e) (B.root y - B.root x)=B.radius:=by rw [he,add_sub_cancel_left,h]
  rcases eq_or_ne y x with rfl | ne
  · simpa using B.radius_pos.trans_eq hr.symm
  · exact (B.sep_root ne).ne' hr
lemma probe {x P} (h:E.rho (.fin e) (P - B.root x)=B.radius) (i) :
    B.radius≤E.rho (.fin e) (B.k i•(P - B.C i)):=by
  rcases eq_or_ne i x.1 with rfl|ne
  · rw [show P - B.C x.1=P - B.root x+x.2.val by rw [root];abel,
      smul_add,x.2.val_killed,add_zero,E.rho_unit _ (h.trans_lt B.radius_lt) (B.unit _),h]
  · obtain ⟨n,hn⟩:=B.dvd i
    apply le_trans _ (E.rho_nsmul_le _ n _)
    rw [← mul_smul,mul_comm n,← hn,smul_sub]
    have hi:B.radius<dst E e (B.level•B.root x) (B.level•B.C i):=by
      rw [dst,level_root,← smul_sub]
      exact B.sep ne.symm
    have hp:dst E e (B.level•P) (B.level•B.root x)≤B.radius:=by
      rw [dst,← smul_sub,← h]
      exact E.rho_nsmul_le ..
    exact hi.le.trans_eq (dst_far (hp.trans_lt hi)).symm
end Seed.Aux.Blocks
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open DeskTheory
open scoped NumberField
variable {F:Type} [Field F] [NumberField F] {S:Scene} {P:Setup F S}
open Real Module
open OAI.NumberTheory.RankCircuits.Flow (Test)
namespace Sharp.Protocols
variable {α β γ A B:Type}
variable {K:Type} [Field K] [NumberField K] {N:Type}
def lint (K:Type) [Field K] [NumberField K]:=2*(((Module.finrank ℚ K:ℕ):ℝ)+rdLog K+HR.rad K)
lemma lint_bound (K:Type) [Field K] [NumberField K] :
    2≤lint K∧2*((Module.finrank ℚ K:ℕ):ℝ)≤lint K ∧
    2*rdLog K≤lint K∧2*HR.rad K≤lint K:=by
  unfold lint;exact ⟨by linarith [deg_one K,rdLog_nonneg K,HR.one_le_rad K],by linarith [deg_one K,rdLog_nonneg K,HR.one_le_rad K],by linarith [deg_one K,rdLog_nonneg K,HR.one_le_rad K],by linarith [deg_one K,rdLog_nonneg K,HR.one_le_rad K]⟩
namespace Payload
variable {C D:ℝ} (pc:1≤C)
    (pd:C+8*lint K+C*lint K^6≤D)
include pc pd
lemma absorb {m:ℕ} (pos:0 < m)
    {ℓ:ℝ} (l:0<ℓ) (r:ℓ≤1) (w:ℝ) {g:ℝ} :
    load K C ℓ m (w+lint K) (lint K*g) ≤
    w+m*(D*log (2/ℓ))+D*g^6/ℓ:=by
  have val:C*lint K^6≤D:=by linarith [lint_bound K]
  rw [load,mul_pow,←mul_assoc C]
  refine add_le_add ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right val
    (by positivity)) l.le)
  have step:C+8*lint K≤D:=by linarith [mul_nonneg (zero_le_one.trans pc) (show 0≤lint K^6 by positivity)]
  have rebate:discFactor m*(rdLog K/2)+C*log (2/ℓ)+lint K≤D*log (2/ℓ):=by
    have a:1/2≤log (2/ℓ):=by (have h₀:=Real.log_le_sub_one_of_pos (show (0:ℝ)<ℓ/2 by positivity);rw [Real.log_div l.ne' (by norm_num)] at h₀;rw [Real.log_div (by norm_num) l.ne'];linarith)
    (have u:discFactor m≤4:=(by unfold discFactor;split <;> norm_num);have v:=mul_le_mul_of_nonneg_right u (div_nonneg (rdLog_nonneg K) (by norm_num:(0:ℝ)≤2));have t:=(lint_bound K).1;have z:=(lint_bound K).2.2.1;have e:=mul_nonneg (sub_nonneg.mpr step) (show 0≤log (2/ℓ) by linarith);have f:=mul_nonneg (show 0≤lint K by linarith) (sub_nonneg.mpr a);linarith)
  (have hm:(1:ℝ) ≤ m:=(by exact_mod_cast pos);have hl:=(lint_bound K).1;have i:=mul_nonneg (sub_nonneg.mpr hm) (show 0≤lint K by linarith);have j:=mul_le_mul_of_nonneg_left rebate (Nat.cast_nonneg (α:=ℝ) m);linarith)
lemma packets [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
    {ι:K →+* F} (root:Payload P ι C) (full:∀ j:F →+* F,Payload P j C) :
    Packets P D:=by
  have le:C≤D:=by linarith [mul_nonneg (zero_le_one.trans pc) (show 0≤lint K^6 by positivity),lint_bound K]
  constructor
  · intro j b r m pos w wide B ne small g h
    obtain ⟨x,t,u,e,c⟩:=full j b r m pos w wide B ne small g h
    have price:load F C b.ell m w g≤load F D b.ell m w g :=
      le_trans (le_add_of_nonneg_right (sub_nonneg.mpr le))
        (load_slack le b.ell_pos (ell_one b r) h)
    exact ⟨x,t,u,e,c.trans (mul_le_mul_of_nonneg_left price (by exact mul_nonneg (Nat.cast_nonneg _) b.mu_pos.le))⟩
  intro b r m pos I _ v w nonneg B ne small g h
  obtain ⟨x,t,u,e,c⟩:=root b r m pos (w+lint K) (by linarith [Real.add_one_le_exp (w+lint K),lint_bound K])
    (digits K B) ne.map (dig_small K (fun z hz=>(small z hz).trans (by exact Real.exp_le_exp.mpr (by linarith [lint_bound K]))))
    (lint K*g) (by exact one_le_mul_of_one_le_of_one_le (by linarith [lint_bound K]) h)
  obtain ⟨y,tag,use,ey,cy⟩:=recode t u v
  refine ⟨y,tag,use,?_,?_⟩
  · rw [ey]
    rw [digits,Finset.card_map] at e
    apply mul_le_mul_of_nonneg_left (le_trans _ e) (by positivity)
    exact sub_le_sub le_rfl (by (have t:=(lint_bound K).1;have f:=(lint_bound K).2.1;have u:=mul_nonneg (show 0≤lint K - 1 by linarith) (sub_nonneg.mpr h);have c:(finrank ℚ K:ℝ)≤exp (lint K*g - g):=(by linarith [Real.add_one_le_exp (lint K*g-g)]);rw [mul_comm (finrank ℚ K:ℝ),mul_assoc];apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _);refine (mul_le_mul_of_nonneg_right c (Real.exp_pos _).le).trans ?_;rw [← Real.exp_add];exact Real.exp_le_exp.mpr (by linarith)))
  · rw [mul_assoc]
    exact cy.trans (mul_le_mul_of_nonneg_left
      (c.trans (mul_le_mul_of_nonneg_left (absorb pc pd pos b.ell_pos (ell_one b r) _)
        (by exact mul_nonneg (Nat.cast_nonneg _) b.mu_pos.le))) (by positivity))
end Payload
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
namespace Seed.Aux.Blocks
variable {E:Geo} {T:Twist E} {q:Nat.Primes} {e:Pad q} {m:ℕ} (B:Blocks T m e)
private lemma raw [NeZero m] (hk:T.Killed m) :
    ∃ f,SplitS E m 1 f B.root∧Covariant T.twist (padQ e) f:=by
  obtain ⟨P,hp,ha⟩:=B.avoid
  obtain ⟨f,hf,h⟩:=SplitS.exists_normalized E m 1 B.root
    (by rw [mul_one,B.card]) B.inj_root B.sum_root P ha
  refine ⟨f,hf,covariant_iff_conj.mpr fun g hg =>
    hf.unique (Sects.conj_twist hf.mem hk g) (fun x => ?_) (P:=P) (by simp [h]) ?_⟩
  · obtain ⟨y,hy⟩:=B.twist_root hg.inv x
    rw [conjFn,← hy,hf.zero,map_zero]
  · rw [conjFn,hp _ hg.inv,h,map_one]
private lemma factor {f} (hf:SplitS E m 1 f B.root) (b:ℕ) :
    ∃ c>0, ∀ P,feeS E m 1 (.fin e) f P =
      c * ∏ i,(rad q^b*E.delta (.fin e) (B.k i•(P - B.C i))):=by
  obtain ⟨c,hc,h⟩:=hf.factor (.fin e)
  choose D _ _ hD using fun i=>delta_distribution E (B.k i)
  have pos:0 < ∏ i,(rad q^b*Real.exp (D i (.fin e))) :=
    Finset.prod_pos fun _ _=>mul_pos (pow_pos (rad_pos q) _) (Real.exp_pos _)
  refine ⟨_,div_pos hc pos,fun P => ?_⟩
  simp_rw [hD, ← mul_assoc]
  rw [Finset.prod_mul_distrib (f:=fun i=>rad q^b*Real.exp (D i (.fin e))),
    ← mul_assoc,div_mul_cancel₀ _ pos.ne',h,Fintype.prod_sigma]
  simp [root,sub_sub]
private lemma scale {c:ℝ} (hc:0<c) (e:Pad q) :
    ∃ a∈padQ e,a≠0∧rad q<(World.fin e).v a*c∧(World.fin e).v a*c≤1:=by
  have hq:1<(q.val:ℝ):=by exact_mod_cast q.prop.one_lt
  obtain ⟨n,h1,h2⟩:=exists_mem_Ioc_zpow hc hq
  refine ⟨(q.val:ℂ)^(n+1),mem_iff_fixed.mpr (by intros;simp),
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr q.prop.ne_zero), ?_⟩
  rw [map_zpow₀,World.v_p,inv_zpow]
  refine ⟨(lt_inv_mul_iff₀ (zpow_pos (by linarith) _)).mpr ?_,
    (inv_mul_le_one₀ (zpow_pos (by linarith) _)).mpr h2⟩
  rwa [rad,zpow_add_one₀ (by linarith),mul_assoc,mul_inv_cancel₀ (by linarith),mul_one]
lemma template [NeZero m] (hk:T.Killed m) (b:ℕ)
    (hb:rad q^b*E.slack (.fin e)≤1) :
    ∃ f,SplitS E m 1 f B.root∧Covariant T.twist (padQ e) f ∧
      (∀ P,feeS E m 1 (.fin e) f P≤1) ∧
      ∀ x, ∃ P,E.rho (.fin e) (P - B.root x)=B.radius ∧
        rad q^(1+(B.depth+b+b)*B.N)<feeS E m 1 (.fin e) f P:=by
  obtain ⟨f,hf,hcov⟩:=B.raw hk
  obtain ⟨c,hc,h⟩:=B.factor hf b
  obtain ⟨a,ha,ne,hlt,hle⟩:=scale hc e
  have pos:=(rad_pos q).trans hlt
  refine ⟨_,hf.smul ne,hcov.smul ha,fun P => ?_,fun x => ?_⟩
  · rw [feeS_smul,h,← mul_assoc]
    refine le_trans (mul_le_of_le_one_right pos.le
      (Finset.prod_le_one₀ (fun _ _=>mul_nonneg (pow_pos (rad_pos q) b).le (E.delta_nonneg ..))
        (fun i _ => ?_))) hle
    exact (mul_le_mul_of_nonneg_left (E.delta_le ..) (pow_pos (rad_pos q) _).le).trans hb
  · obtain ⟨Y,-,hy⟩:=B.offset
    let P:=B.root x+Y
    have hp:E.rho (.fin e) (P - B.root x)=B.radius:=by simpa [P]
    refine ⟨P,hp,?_⟩
    rw [feeS_smul,h,← mul_assoc,pow_add,pow_one]
    refine mul_lt_mul hlt ?_ (pow_pos (rad_pos q) _) pos.le
    rw [pow_mul,N,← Finset.card_univ,← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _=>(pow_pos (rad_pos q) _).le) (fun i _ => ?_)
    have hpi:=B.probe hp i
    unfold radius at hpi
    rw [pow_add,pow_add]
    have u:=hpi.trans (E.delta_compare ..).2
    have hd:=E.delta_nonneg (.fin e) (B.k i•(P - B.C i))
    have he:=(mul_le_mul_of_nonneg_right u (pow_pos (rad_pos q) b).le)
    have ff:=mul_le_mul_of_nonneg_right hb hd
    rw [one_mul] at ff
    apply le_trans (mul_le_mul_of_nonneg_right he (pow_pos (rad_pos q) b).le)
    convert mul_le_mul_of_nonneg_left ff (pow_pos (rad_pos q) b).le using 1
    ring
end Seed.Aux.Blocks
end OAI.NumberTheory.RFS
end
noncomputable section
namespace OAI.NumberTheory.RFS
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
namespace Seed.Aux
variable {E:Geo} {m:ℕ} {q:Nat.Primes}
set_option maxRecDepth 16384 in
def LocalSplit (T:Twist E) (m:ℕ) (e:Pad q) (f:Pt→ℂ):Prop :=
  (∀ P,feeS E m 1 (.fin e) f P≤1) ∧
  (∃ (ι:Type) (_:Fintype ι) (R:ι→Pt),SplitS E m 1 f R) ∧
  ∃ j:ℕ, ∀ g,Fixes g (padQ e) →
    (∀ X∈grid (twoOrThree q^j),E.auto g X=X) →
    ∀ P,f P=0→T.twist g P=P
set_option maxRecDepth 16384 in
def prec (u:Param):ℕ := ⌊u.P^210⌋₊
set_option maxRecDepth 16384 in
def Target (T:Twist E) (m:ℕ) (e:Pad q) (n:ℕ) (t:Pt→ℂ):Prop :=
  t∈Sects E m 1∧Covariant T.twist (padQ e) t ∧
  ∀ f∈Sects E m 1,Covariant T.twist ⊥ f →
    (∀ P,feeS E m 1 (.fin e) (f-t) P≤rad q^n) →
    LocalSplit T m e f
variable {T:Twist E} {e e':Pad q} {f:Pt→ℂ}
set_option maxRecDepth 16384 in
lemma LocalSplit.transport (hk:T.Killed m) (hf:Covariant T.twist ⊥ f)
    {g:AutC} (hg:PadIso e e' g) (h:LocalSplit T m e' f) :
    LocalSplit T m e f:=by
  obtain ⟨hfee,hs,j,hj⟩:=h
  refine ⟨fun P =>
    (hf.fee_twist (w := .fin e) (w' := .fin e') hk g P hg).symm.trans_le (hfee _),hs,j,
    fun σ hσ hfix P hp=>T.twist_injective g ?_⟩
  rw [← T.twist_mul,show g*σ=(g*σ*g⁻¹)*g by group,T.twist_mul]
  apply hj
  · rw [← hg.map_padQ]
    rintro _ ⟨x,hx,rfl⟩
    change g (σ (g.symm (g x)))=g x
    rw [g.symm_apply_apply,hσ _ hx]
  · intro X hX
    have ht:E.auto g⁻¹ X∈grid (twoOrThree q^j):=by
      rw [mem_grid,← map_nsmul,mem_grid.mp hX,map_zero]
    rw [E.auto_mul,E.auto_mul,hfix _ ht,← E.auto_mul]
    simp
  · rw [hf g (fixes_bot g),hp,map_zero]
set_option maxRecDepth 16384 in
lemma Blocks.target [NeZero m] (B:Blocks T m e) (hk:T.Killed m) (b n:ℕ)
    (hb:rad q^b*E.slack (.fin e)≤1)
    (hn:1+(B.depth+b+b)*B.N≤n) :
    ∃ t,Target T m e n t:=by
  obtain ⟨t,ht,hcov,hfee,hprobe⟩:=B.template hk b hb
  refine ⟨t,ht.mem,hcov,fun f hf hcf ha=>⟨fun P =>
    (feeS_ultra _ _ _ _ _ t _).1.trans (max_le (hfee P) ((ha P).trans (rad_pow q n))),?_⟩⟩
  obtain ⟨R,hs,hclose,hu⟩:=Sects.split_near (w := .fin e) hf B.root ht.card B.radius_lt
    (fun _ _ h=>(B.sep_root h).le) (by
      intro i
      obtain ⟨P,hP,h⟩:=hprobe i
      have he:=(pow_le_pow_of_le_one (rad_pos q).le (rad_lt q).le hn).trans_lt h
      refine ⟨P,hP.le,probe_of_approx ?_ ((ha _).trans_lt he) ((ha P).trans_lt he)⟩
      rw [(feeS_eq_zero ..).mpr (ht.zero i)]
      exact (pow_pos (rad_pos q) _).trans he)
  refine ⟨⟨_,inferInstance,R,hs⟩,B.d,fun g hg hfix P hP => ?_⟩
  obtain ⟨i,rfl⟩:=(hs.eq_zero P).mp hP
  apply hu
  · rw [hcf g (fixes_bot g),hP,map_zero]
  · rw [← B.fixed_root hg hfix i,T.sub_twist]
    refine (rho_fin_transport g _ ?_).trans_lt (hclose i)
    exact hg.pad_norm (mem_defined.mp ((Defined E (padAlg e)).sub_mem
      (Defined.mono (alg_le_padAlg e) (hs.algebraic hcf.untwist i)) (B.root_padAlg i))).1
set_option maxRecDepth 16384 in
lemma targets (E:Geo):∀ᶠ u in large,
    ∀ (T:Twist E) (m:ℕ),2 ≤ m→T.Killed m→Real.log m≤u.P^103 →
      ∀ (q:Nat.Primes) (e:Pad q), ∃ t,Target T m e (prec u) t:=by
  obtain ⟨b,hb⟩:=pow_unbounded_of_one_lt (max 2 (E.Cgeo:ℝ)) (by norm_num:(1:ℝ)<2)
  filter_upwards [Param.tendsto_P.eventually (eventually_ge_atTop (b:ℝ))] with
    u hu T m hm hk hlog q e
  change (b:ℝ)≤u.P at hu
  have:NeZero m:=⟨by omega⟩
  obtain ⟨B,hB⟩:=exists_blocks T u e hm hk hlog
  apply B.target hk b
  · unfold rad
    rw [inv_pow,inv_mul_le_one₀ (pow_pos (Nat.cast_pos.mpr q.prop.pos) _)]
    exact ((E.slack_max _).trans hb.le).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast q.prop.two_le) _)
  · unfold Blocks.depth Blocks.N prec
    (apply Nat.le_floor
     push_cast
     have hp:=u.P_pos
     have v:=pow_le_pow_right₀ u.P0 (show 1≤104 by decide)
     rw [pow_one] at v
     have k:(Fintype.card B.ι:ℝ)≤u.P^104:=by linarith only [hB]
     have h:(Fintype.card B.ι:ℝ)+4+b+b≤7*u.P^104:=by linarith only [hu,v,k,u.P0]
     have z:=mul_le_mul h k (Nat.cast_nonneg (Fintype.card B.ι)) (by positivity)
     rw [mul_assoc,←pow_add,show 104+104=208 by decide] at z
     linarith only [z,one_le_pow₀ u.P0 (n:=208),u.coefP (a:=208) (b:=210) (c:=10) (by decide) (by norm_num)])
end Seed.Aux
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open scoped BigOperators
namespace OAI.NumberTheory.RFS
namespace Seed
variable {K L:Amb} [NumberField K] [NumberField L]
  {p:Nat.Primes} {f f':Pad p→Prop} {r r':ℝ}
lemma Often.imp (h:Often K r f) (hr:r'≤r) (hf:∀ e,f e→f' e) :
    Often K r' f':=by
  obtain ⟨s,hs,h⟩:=h
  exact ⟨s,le_trans (by gcongr) hs,fun e he=>hf _ (h e he)⟩
private lemma cardinal {P:FinEmb K p→Prop} [DecidablePred P] :
    r*finrank ℚ K≤(Finset.univ.filter P).card ↔
      r≤𝔼 v,if P v then (1:ℝ) else 0:=by
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,NumberField.Embeddings.card,
    le_div_iff₀ (Nat.cast_pos.mpr finrank_pos), ← Finset.sum_filter]
  simp
lemma Often.mono (h:Often K r f) (hKL:K≤L):Often L r f:=by
  classical
  obtain ⟨s,hs,h⟩:=h
  let g:=(IntermediateField.inclusion hKL).toRingHom
  refine ⟨Finset.univ.filter (fun v=>v.comp g∈s), ?_,
    fun e he=>h e (Finset.mem_filter.mp he).2⟩
  rw [cardinal,expect_embeddings_restrict g (fun v=>if v∈s then (1:ℝ) else 0),
    ← cardinal]
  simpa using hs
lemma often_cover
    (hf:∀ (e:Pad p) (g:AutC),Fixes g K→f e→f (g.trans e))
    {ι:Type*} [Fintype ι] [Nonempty ι] (g:ι→AutC)
    (h:∀ e:Pad p, ∃ s:Finset ι,r*Fintype.card ι ≤ s.card ∧
      ∀ i∈s,f ((g i).trans e)) :
    Often K r f:=by
  classical
  let P (v:FinEmb K p):=∀ e:Pad p,padRes K e=v→f e
  have hP (e) (he:f e):P (padRes K e):=by
    intro d hd
    let t:=d.trans e.symm
    have ht:Fixes t K :=
      fun x hx=>e.symm_apply_eq.mpr (RingHom.congr_fun hd ⟨x,hx⟩)
    rw [show d=t.trans e by ext;simp [t]]
    exact hf e t ht he
  refine ⟨Finset.univ.filter P,cardinal.mpr ?_,
    fun e he=>(Finset.mem_filter.mp he).2 e rfl⟩
  let a (v:FinEmb K p):ℝ:=if P v then 1 else 0
  let F i:=K.map (g i).toRingHom.toRatAlgHom
  let L:Amb := ⨆ i,F i
  let j (i:ι):K →+* L:=(IntermediateField.inclusion (le_iSup F i)).toRingHom.comp
    (K.equivMap _).toRingHom
  calc
    r≤𝔼 v:FinEmb L p,𝔼 i,a (v.comp (j i)):=by
      apply Finset.le_expect Finset.univ_nonempty
      intro v _
      obtain ⟨e,rfl⟩:=padRes_surjective L p v
      obtain ⟨s,hs,h⟩:=h e
      change r≤𝔼 i,if P (padRes K ((g i).trans e)) then (1:ℝ) else 0
      rw [Finset.expect_eq_sum_div_card,Finset.card_univ,le_div_iff₀ (by positivity),
        ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact hs.trans (Nat.cast_le.mpr (Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP _ (h i hi)⟩))
    _=𝔼 v,a v:=by
      rw [Finset.expect_comm]
      simp_rw [expect_embeddings_restrict]
      exact Fintype.expect_const _
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.RFS
namespace Seed
variable {ι:Type*} {E:Geo} {K:Amb} {p q:Nat.Primes}
  {J k:ℕ} {H:ℝ} {A:Pad p→ι→Pt} {f:Pt→ℂ} {Z:Finset Pt} {P:Pt}
private lemma root_auto (hf:OnField E K f) (hr:AllRoots E J f Z)
    (g:AutC) (hg:Fixes g K) (hp:P∈Z):E.auto g P∈Z:=by
  rw [← hr.zero_iff,hf _ hg,(hr.zero_iff _).mpr hp,map_zero]
private lemma transitive (hf:OnField E K f) (hr:AllRoots E J f Z)
    (hb:Bulk E K J f) (hp:P∈Z) :
    ∀ Q∈Z, ∃ g:AutC,Fixes g K∧E.auto g P=Q:=by
  classical
  let Y:=Z.filter (fun Q=>∃ g:AutC,Fixes g K∧E.auto g P=Q)
  have he:Y=Z:=by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset ..)
    rw [hr.card]
    apply hb
    · exact ⟨P,Finset.mem_filter.mpr ⟨hp,1,Fixes.one _,by simp⟩⟩
    · exact fun Q hQ=>(hr.zero_iff Q).mpr (Finset.mem_filter.mp hQ).1
    · intro g hg Q hQ
      obtain ⟨hz,h,hh,rfl⟩:=Finset.mem_filter.mp hQ
      exact Finset.mem_filter.mpr ⟨root_auto hf hr g hg hz,g*h,Fixes.mul hg hh,E.auto_mul ..⟩
  intro Q hQ
  have:Q∈Y:=he.symm ▸ hQ
  exact (Finset.mem_filter.mp this).2
structure Harvest (E:Geo) (K:Amb) (A:Pad p→ι→Pt)
    (k J:ℕ) (H:ℝ) (P:Pt):Prop where
  alg:P∈Algebraic E
  ht:height E P≤H
  orbit:∃ Z:Finset Pt,Z.card=J ∧ ∀ g,Fixes g K→E.auto g P∈Z
  defined (e:Pad p):P∈Defined E (K⊔padQ e)
  often (L:Amb) [NumberField L] (hKL:K≤L) (hp:P∈Defined E L) (i) :
    Often L ((k:ℝ)/J) (fun e=>dst E e P (A e i)≤rad p)
variable [NumberField K]
private lemma harvest_root (hJ:0<J)
    (hA:Marks E K A) (hf:Cheap E K J H f)
    (hr:AllRoots E J f Z) (hb:Bulk E K J f)
    (hl:∀ e,Landed E K A k J e f)
    {H':ℝ} (hH:H≤J*H') :
    ∃ P,Harvest E K A k J H' P:=by
  classical
  have:Nonempty Z:=Fintype.card_pos_iff.mp (by rwa [Fintype.card_coe,hr.card])
  have hs:=(hr.sum_height_le_arch hf.cov (fun _=>hf.fin) hf.arch).trans hH
  obtain ⟨P,hp⟩:∃ P:Z,height E P≤H':=by
    by_contra! hn
    apply hs.not_gt
    calc
      _ = ∑ _:Z,H':=by simp [hr.card]
      _<_:=Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun P _=>hn P)
  refine ⟨P,hr.algebraic (hf.cov.mono (le_alg K)) P,hp,
    ⟨Z,hr.card,fun g hg=>root_auto hf.cov hr g hg P.property⟩,
    fun e=>(hl e).defined _ (hr.zero P), ?_⟩
  intro L _ hKL hPL i
  choose g hg he using fun Q:Z=>transitive hf.cov hr hb P.property Q Q.property
  apply often_cover _ g
  · intro e
    obtain ⟨B,hc,hB⟩:=(hl e).marks i
    let l:B→Z:=fun Q=>⟨Q,(hr.zero_iff _).mp (hB _ Q.property).1⟩
    have li:Function.Injective l:=fun _ _ h =>
      Subtype.ext (congrArg (fun z:Z=>z.val) h)
    refine ⟨Finset.univ.image l, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ li,Finset.card_univ,Fintype.card_coe,
        Fintype.card_coe,hr.card,hc,div_mul_cancel₀ _ (by positivity)]
    intro Q hQ
    have hi:PadIso ((g Q).trans e) e (g Q):=fun _=>rfl
    rw [← hA.dst_auto (hg Q) hi,he]
    obtain ⟨Q,_,rfl⟩:=Finset.mem_image.mp hQ
    exact (hB _ Q.property).2
  · intro e g hg h
    have hi:PadIso (g.trans e) e g:=fun _=>rfl
    rwa [← hA.dst_auto (hg.mono hKL) hi,hPL g hg]
lemma harvest [Pads] [Fintype ι]
    (hp:E.Good p) (hq:E.Good q) (hne:p≠q)
    (hA:Marks E K A) (hk:k≤p.val)
    {D:ℕ} (hd:¬ p.val ∣ D) (hg:grid D≤Defined E K)
    (hsize:2*J<D^2) (hJ:Fintype.card ι*k+2≤J) (he:Even J)
    (hs:TightSpan E K A k J H)
    {H':ℝ} (hH:log J+(adelicCost K+(3*log p.val+3*log q.val))+H≤J*H') :
    ∃ P,Harvest E K A k J H' P:=by
  have hb:∀ b ∈ {b | Tight E K A k J H b},Cheap E K J H b :=
    fun _ h=>Tight.toCheap h
  obtain ⟨f,hf,hl,hb'⟩:=prescribe_pair (by omega) hb hs hne
    (force_landing hp hA hk hd hg hsize hJ H) (force_bulk hq he hb)
  have h (e):Landed E K A k J e f:=by
    obtain ⟨d,hd,g,hg,hi⟩:=toRep K e
    exact (hl d hd).transport hA hf.cov hg.inv hi.inv
  obtain ⟨Z,hr⟩:=(h Classical.ofNonempty).all_roots
  obtain ⟨d,hd,-⟩:=exists_rep K (Classical.ofNonempty:Pad q)
  exact harvest_root (by omega) hA hf hr (hb' d hd) h hH
end Seed
end OAI.NumberTheory.RFS
end
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA.Tiny OAI.NumberTheory.RankCircuits.NSA.ShelfModel OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
namespace OAI.NumberTheory.RankCircuits
open NSA
namespace HX.Obj.Flag
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ} {V:C.Obj}
def excess (X Y:V.Flag) (r:G.R):G.R :=
  X.tail Y (-r)^2+Y.tail X (-r)^2
lemma legal_excess:Legal (@excess G κ C):=by unfold excess;exact (fun _=>(plot_fun (fun _ _ _ w4=>(plot_fun (fun _ w6 _ w8=>(plot_fun (fun _ w10 _ w12=>(plot_fun (fun w13 w14 _ w16=>(Plot.app (Plot.app (Scale.legal_add w13) (Plot.app (Scale.legal_pow _ w13) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tail w13) (((w4.reindex w6).reindex w10).reindex w14)) ((w8.reindex w10).reindex w14)) (w12.reindex w14)) (Plot.app (Scale.legal_neg w13) w16)))) (Plot.app (Scale.legal_pow _ w13) (Plot.app (Plot.app (Plot.app (Plot.app (legal_tail w13) (((w4.reindex w6).reindex w10).reindex w14)) (w12.reindex w14)) ((w8.reindex w10).reindex w14)) (Plot.app (Scale.legal_neg w13) w16)))))))))))))
end HX.Obj.Flag
namespace XTR
def Rect {U:Obj.{0}} (a b c d:HFinset U):Prop :=
  ∀ i:U,
    ((i∈a↔i∈b)∧(i∈c↔i∈d)) ∨
    ((i∈a↔i∈d)∧(i∈c↔i∈b))
variable {U:Obj.{0}} [HFinite U]
@[simp] theorem mem_oppSet {i:U} {a:HFinset U}:i∈oppSet a↔i∉a:=by
  have hf:=(inferInstance:HFinite U).out
  exact zc fun _=>zx U (zs Type) fun _ hu=>zd a (rep_hFinset hu) fun r _ ha =>
    zd i (hu.reidx r) fun t _ hi =>
      zp hf (rep_finite ((hu.reidx r).reidx t)) fun w hw =>
        zb (zf (zi
          (HFinset.rep_mem (((hu.reidx r).reidx t).reidx w)
            (rep_oppCore (((hu.reidx r).reidx t).reidx w) ((ha.reidx t).reidx w) hf hw) (hi.reidx w))
          (zn (HFinset.rep_mem (((hu.reidx r).reidx t).reidx w) ((ha.reidx t).reidx w) (hi.reidx w))))
          (fun j=>by simp))
@[simp] theorem oppSet_oppSet (a:HFinset U):oppSet (oppSet a)=a:=HFinset.ext (by simp)
lemma rect_oppSet (a b:HFinset U):Rect a b (oppSet a) (oppSet b):=by
  intro i;simp;tauto
variable {G:Scale} {κ:HX.Sig G} {C:HX G κ}
variable {I:Obj.{0}} [HFinite I] [Nonempty I]
def Flat (T:Scale) (m:G.R) {W:I→C.Obj}
    (X:∀ (_:HFinset U) (i:I),(W i).Flag):Prop :=
  ∀ ⦃a b c d⦄, Rect a b c d →
    T.Tiny (ravg (fun i=>(X a i).quadGap (X b i) (X c i) (X d i))/m).val
end XTR
end OAI.NumberTheory.RankCircuits
end
noncomputable section
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace OAI.NumberTheory.RFS.Tower.Hom
variable {H:Stage} {M:H.Motion} {T S:Tower M}
variable (f:(OAI.NumberTheory.RFS.Tower.Hom T S))
def shear:(OAI.NumberTheory.RFS.Tower.Iso ((OAI.NumberTheory.RFS.Tower.prod T S)) ((OAI.NumberTheory.RFS.Tower.prod T S))) :=
  ⟨(T.fst S).prod (T.snd S+f.comp (T.fst S)),
    (T.fst S).prod (T.snd S - f.comp (T.fst S)),
    fun _=>Prod.ext rfl (add_sub_cancel_right ..),
    fun _=>Prod.ext rfl (sub_add_cancel ..)⟩
def graph:((OAI.NumberTheory.RFS.Tower.prod T S)).Sub :=
  f.shear.sub ((⊤ : T.Sub).prod ⊥)
lemma mem_graph {z}:z∈f.graph↔f z.1=z.2:=by
  change (True∧z.2 - f z.1=0)↔_
  rw [true_and,sub_eq_zero,eq_comm]
def graphIso:(OAI.NumberTheory.RFS.Tower.Iso T f.graph.sub) :=
  ⟨(T.id.prod f).restrict _ (fun _=>(mem_graph _).mpr rfl),
    (T.fst S).comp f.graph.incl,fun _=>rfl,
    fun z=>Subtype.ext (Prod.ext rfl ((mem_graph _).mp z.property))⟩
@[simp] theorem rank_graph:f.graph.rank=T.rank :=
  f.graphIso.rank_eq.symm
variable {f}
lemma Sends.graphIso_lat {L K} (h:f.Sends L K) :
    f.graphIso.lat L=f.graph.subLat (L.prod K) :=
  f.graphIso.lat_eq (fun _ hx=>⟨hx,h hx⟩) (fun _ hx=>hx.1)
lemma idx_graph {L K L' K'} (h:f.Sends L K) (h':f.Sends L' K') :
    f.graph.idx (L.prod K) (L'.prod K')=L.idx L':=by
  rw [← Sub.idx_subLat, ← h.graphIso_lat, ← h'.graphIso_lat,Iso.idx_lat]
end OAI.NumberTheory.RFS.Tower.Hom
end
