import Conjectures.Goldbach.Bsd386Dispersion.Volume020
import Conjectures.Goldbach.Bsd386Dispersion.Volume032
import Conjectures.Goldbach.Bsd386Dispersion.Volume033
import Conjectures.Goldbach.Bsd386Dispersion.Volume036
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Sigma.Order
import Mathlib.RingTheory.PowerSeries.Order
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H
open Ink
structure Tests (p:Nat.Primes) (D:Type) [AddCommGroup D] (T:Type*) where
 ι:Type
 [finite:Finite ι]
 row:ι → DRow p D
 threshold:ι → T → ℝ
noncomputable instance projection1179L23p1:BsdAux.TypeOf (@Tests.finite) := @Tests.finite
namespace Tests
variable {p:Nat.Primes} {D E:Type} [AddCommGroup D] [AddCommGroup E]
 {T T':Type*} (F G:Tests p D T)
def kernel (x:T):Submodule (Ink p) (Bits p D):=
 ⨅ i,(F.row i).ker (F.threshold i x)
lemma mem_kernel {x:T} {u:Bits p D}:
  u∈F.kernel x ↔ ∀ i,u∈(F.row i).ker (F.threshold i x):=Submodule.mem_iInf _
lemma slide_le_kernel {b:ℝ} {x:T} (h : ∀ i,F.threshold i x≤b):
  slide b ⊤≤F.kernel x:=le_iInf fun i => DRow.slide_le_ker _ |>.trans (DRow.ker_anti _ (h i))
lemma kernel_eq_top {x:T} (h : ∀ i,F.threshold i x≤0):F.kernel x=⊤:=
 top_le_iff.mp (by simpa using F.slide_le_kernel h)
def empty:Tests p D T where
 ι:=Empty
 row:=Empty.elim
 threshold:=Empty.elim
@[simp] lemma kernel_empty (x:T):(empty:Tests p D T).kernel x=⊤:=
 kernel_eq_top _ (fun i => Empty.elim i)
instance:Inhabited (Tests p D T):=⟨empty⟩
def single (r:DRow p D) (t:T → ℝ):Tests p D T where
 ι:=Unit
 row _:=r
 threshold _:=t
@[simp] lemma kernel_single (r:DRow p D) (t:T → ℝ) (x:T):
  (single r t).kernel x=r.ker (t x):=by simp [single,kernel]
def concat:Tests p D T where
 ι:=F.ι⊕G.ι
 row:=Sum.elim F.row G.row
 threshold:=Sum.elim F.threshold G.threshold
@[simp] lemma kernel_concat (x:T):(F.concat G).kernel x=F.kernel x⊓G.kernel x:=by
 simp [kernel,concat,iInf_sum]
def many {ι:Type} [Finite ι] (f:ι → Tests p D T):Tests p D T where
 ι:=(i:ι)×(f i).ι
 row i:=(f i.1).row i.2
 threshold i:=(f i.1).threshold i.2
@[simp] lemma kernel_many {ι:Type} [Finite ι] (f:ι → Tests p D T) (x:T):
  (many f).kernel x = ⨅ i,(f i).kernel x:=by simp [kernel,many,iInf_sigma]
def comp (e:E →+ D):Tests p E T where
 ι:=F.ι
 row i:=(F.row i).comp e
 threshold:=F.threshold
@[simp] lemma kernel_comp (e:E →+ D) (x:T):
  (F.comp e).kernel x=(F.kernel x).comap (Bits.map p e):=by
 simp only [kernel,comp,DRow.ker_comp,Submodule.comap_iInf]
def retune (t:F.ι → T' → ℝ):Tests p D T' where
 ι:=F.ι
 row:=F.row
 threshold:=t
def reindex (e:T' → T):Tests p D T':=F.retune fun i x => F.threshold i (e x)
@[simp] lemma kernel_reindex (e:T' → T) (x:T'):
  (F.reindex e).kernel x=F.kernel (e x):=rfl
def boost (t:T → ℝ):Tests p D T:=F.retune fun i x => F.threshold i x+t x
lemma shade_smul_mem_boost {t:T → ℝ} {x:T} (ht:0≤t x) (u:Bits p D):
  shade p (t x)•u∈(F.boost t).kernel x ↔ u∈F.kernel x:=by
 simp only [mem_kernel,boost,retune,add_comm _ (t x),DRow.shift _ ht]
lemma shade_smul_mem_of_nonpos {t:T → ℝ} {x:T} (ht:t x≤0) (u:Bits p D):
  shade p (-t x)•u∈F.kernel x ↔ u∈(F.boost t).kernel x:=by
 simp only [mem_kernel,boost,retune]
 exact forall_congr' fun i => (by
  simpa using (F.row i).shift (b:=F.threshold i x+t x) (x:=u)
   (neg_nonneg.mpr ht))
def basis (f:Bits.Format p D) (t:T → ℝ):Tests p D T where
 ι:=f.ι
 row:=f.row
 threshold _:=t
@[simp] lemma kernel_basis (f:Bits.Format p D) (t:T → ℝ) (x:T):
  (basis f t).kernel x=slide (t x) ⊤:=f.iInf_ker _
variable [Finite D]
variable (p D) in
def full (t:T → ℝ):Tests p D T:=by
 classical
 exact if h:Dies p D then basis (Bits.format h) t else empty
lemma full_of_dies (h:Dies p D) (t:T → ℝ):
  full p D t=basis (Bits.format h) t:=by rw [full,dite_eq_left h]
lemma kernel_full (h:Dies p D) (t:T → ℝ) (x:T):
  (full p D t).kernel x=slide (t x) ⊤:=by rw [full_of_dies h,kernel_basis]
def shift (t:T → ℝ):Tests p D T:=(F.boost t).concat (full p D t)
lemma kernel_shift (h:Dies p D) {t:T → ℝ} {x:T} (ht:0≤t x):
  (F.shift t).kernel x=slide (t x) (F.kernel x):=by
 rw [shift,kernel_concat,kernel_full h]
 ext
 rw [Submodule.mem_inf,mem_slide_top,mem_slide]
 constructor
 · rintro ⟨hu,_,rfl⟩
   exact ⟨_,(F.shade_smul_mem_boost ht _).mp hu,rfl⟩
 · rintro ⟨_,hu,rfl⟩
   exact ⟨(F.shade_smul_mem_boost ht _).mpr hu,_,rfl⟩
lemma kernel_shift_of_nonpos (h:Dies p D) {t:T → ℝ} {x:T} (ht:t x≤0):
  (F.shift t).kernel x=(F.boost t).kernel x:=by
 rw [shift,kernel_concat,kernel_full h,slide_of_nonpos ht,inf_top_eq]
lemma slide_joint (h:Dies p D) {t:T → ℝ} {x:T} (ht:t x≤0):
  slide (-t x) (F.kernel x⊓(G.shift t).kernel x) =
  slide (-t x) (F.kernel x)⊓G.kernel x:=by
 rw [kernel_shift_of_nonpos _ h ht]
 ext
 simp only [mem_slide,Submodule.mem_inf]
 constructor
 · rintro ⟨_,⟨hu,hv⟩,rfl⟩
   exact ⟨⟨_,hu,rfl⟩,(G.shade_smul_mem_of_nonpos ht _).mpr hv⟩
 · rintro ⟨⟨_,hu,rfl⟩,hv⟩
   exact ⟨_,⟨hu,(G.shade_smul_mem_of_nonpos ht _).mp hv⟩,rfl⟩
end Tests
end H
namespace P2
open MeasureTheory
namespace Displacement
def idDensity (t:ℝ):ℝ:=
 1/(2 * |1-Real.exp (-t)|)
def conjDensity (t:ℝ):ℝ:=
 1/(2*(1+Real.exp (-t)))
variable {F:Level}
def archSlice (g:F.G) (ρ:ℝ → ℝ):Measure F.Time:=
 Measure.map (fun t ↦ ⟨t,g⟩)
  (volume.withDensity fun t ↦ ENNReal.ofReal (ρ t))
variable (w:FPlace F)
def atom (j:ℤ) (g:F.G):F.Time:=
 ⟨j*Real.log w.p,g⟩
open scoped Classical in
def weight (j:ℤ) (g:F.G):ℝ:=
 if j=0 then
  if g=1 then 0
  else Real.log w.p * ∫ u in Set.Ioi (-1:ℝ),w.ramDist ℚ u g
 else
  Real.log w.p*min 1 (Real.exp (j*Real.log w.p))*w.frobDist ℚ j g
def atomBand (j:ℤ):Measure F.Time:=
 Measure.sum (fun g ↦ ENNReal.ofReal (weight w j g)•Measure.dirac (atom w j g))
end Displacement
open Displacement
variable (F:Level)
def gamma:Place F → Measure F.Time
 | .infinite w => archSlice 1 idDensity+archSlice (w.conjOver ℚ) conjDensity
 | .finite w => Measure.sum (atomBand w)
def gammaTotal:Measure F.Time:=
 Measure.sum (fun w ↦ ENNReal.ofReal (F.mass w)•gamma F w)
def potential (w:Place F) (p:Profile) (x:F.Time):ℝ:=
 x.R * ∫ y,p.down F (x*y) ∂gamma F w
def seamContact (w:Place F) (p q:Profile):ℝ:=
 F.mass w * ∫ x,p.down F x*potential F w q x
end CurveBSD.BSD.P2
end
namespace CurveBSD.BSD.P2.Wild
open CostSpace
def Good {F:Level} (J:Set F.Time):Prop:=
 IsCompact J∧1∉J
namespace Good
variable {F L:Level} {I J:Set F.Time}
lemma mono (h:Good J) (hI:IsCompact I) (hs:I⊆J):Good I:=
 ⟨hI,fun hx => h.2 (hs hx)⟩
lemma singleton {x:F.Time} (hx:x≠1):Good {x}:=
 ⟨isCompact_singleton,hx.symm⟩
lemma strip {I:Strip F} (h:1∉I.set):Good I.set:=⟨I.compact,h⟩
lemma preimage (h:Good J) (le:F≤L):Good (Level.restrTime le ⁻¹' J):=by
 constructor
 · exact (TimeType.isCompact_preimage_t (h.1.image TimeType.continuous_t)).of_isClosed_subset
    (h.1.isClosed.preimage (Level.continuous_restrTime le))
    (fun x hx => ⟨_,hx,rfl⟩)
 · simpa using h.2
end Good
end CurveBSD.BSD.P2.Wild
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {f:R →+* S} {g:R →+* T} {k:R →+* U} {G H G' H':GS R}
structure Biext (G H:GS R) where
 obj {S:Type} [CommRing S] (f:R →+* S):FrameGrid S (G.pt f) (H.pt f)
 map {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (hi:i.comp f=g):
  (obj f).E → (obj g).E
 fst_map {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (hi:i.comp f=g) (x):
  (obj g).fst (map i hi x)=G.map i hi ((obj f).fst x)
 snd_map {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (hi:i.comp f=g) (x):
  (obj g).snd (map i hi x)=H.map i hi ((obj f).snd x)
 map_h {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (hi:i.comp f=g) {x y}:
  (obj f).snd x=(obj f).snd y →
  map i hi ((obj f).h.add x y)=(obj g).h.add (map i hi x) (map i hi y)
 map_v {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (hi:i.comp f=g) {x y}:
  (obj f).fst x=(obj f).fst y →
  map i hi ((obj f).v.add x y)=(obj g).v.add (map i hi x) (map i hi y)
 line:LineBundle (G.space.prod H.space)
 frame {S:Type} [CommRing S] {f:R →+* S}:(obj f).E ≃ line.Total f
 point_frame {S:Type} [CommRing S] {f:R →+* S} (x):(frame x).point=((obj f).fst x,(obj f).snd x)
 frame_smul {S:Type} [CommRing S] {f:R →+* S} (r:Sˣ) (x:(obj f).E):frame (r•x)=r•frame x
 frame_map {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (hi:i.comp f=g) (x):
  frame (map i hi x)=line.mapTotal i hi (frame x)
namespace Biext
abbrev bc (P:Biext G H) (a:R →+* S):Biext (G.bc a) (H.bc a) where
 obj b:=P.obj (b.comp a)
 map i h:=P.map i (right_whisker a h)
 fst_map i h:=P.fst_map i (right_whisker a h)
 snd_map i h:=P.snd_map i (right_whisker a h)
 map_h i h:=P.map_h i (right_whisker a h)
 map_v i h:=P.map_v i (right_whisker a h)
 line:=P.line.bc a
 frame:=P.frame
 point_frame:=P.point_frame
 frame_smul:=P.frame_smul
 frame_map i h:=P.frame_map i (right_whisker a h)
structure Adjoint (P:Biext G H) (Q:Biext G' H')
  (u:G ⟶ G') (v:H' ⟶ H) where
 graph {S:Type} [CommRing S] (f:R →+* S):
  (P.obj f).Graph (Q.obj f) (u.app f) (v.app f)
 naturality {S T:Type} [CommRing S] [CommRing T]
   {f:R →+* S} {g:R →+* T} (i:S →+* T) (hi:i.comp f=g) {x y}:
  (graph f).rel x y → (graph g).rel (P.map i hi x) (Q.map i hi y)
def IsAdjoint (P:Biext G H) (Q:Biext G' H') (u:G ⟶ G') (v:H' ⟶ H):Prop:=
 Nonempty (Adjoint P Q u v)
namespace Exchange
variable {X Y:Sch R}
abbrev swap (X Y:Sch R):X.prod Y ⟶ Y.prod X where
 app _:=Prod.swap
 naturality _ _ _:=rfl
def equivalence (L:LineBundle (X.prod Y)):
  L.Total f ≃ (L.pull (swap Y X)).Total f where
 toFun x:=⟨x.point.swap,x.frame⟩
 invFun x:=⟨x.point.swap,x.frame⟩
 left_inv _:=rfl
 right_inv _:=rfl
end Exchange
abbrev flip (P:Biext G H):Biext H G where
 obj f:=(P.obj f).flip
 map i h:=P.map i h
 fst_map:=P.snd_map
 snd_map:=P.fst_map
 map_h:=P.map_v
 map_v:=P.map_h
 line:=P.line.pull (Exchange.swap _ _)
 frame:=P.frame.trans (Exchange.equivalence P.line)
 point_frame x:=congrArg Prod.swap (P.point_frame x)
 frame_smul r x:=congrArg (Exchange.equivalence P.line) (P.frame_smul r x)
 frame_map i h x:=congrArg (Exchange.equivalence P.line) (P.frame_map i h x)
end Biext
end CurveBSD.BSD.Common
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology
open scoped Classical ENNReal
variable {P K:Type} [Field K]
section
variable {I Λ:Type} [Finite I] [Fintype Λ]
private lemma pack (p:TF P K) (s:Finset P) (hs:s.Nonempty)
  (a:Factor P K Λ) (hall : ∀ x∈s,a.Holds x id)
  (c:Λ → WithBot ℝ)
  (hc : ∀ l,(Factor.pull (fun _:Unit => l) a).price p=wbIncl (c l))
  (m:Layout P I) (hm:m.fmt.On s)
  (b:Λ → I → K) (e:a = .of m b):
  a.price p=wbIncl (lse (p.width s) c):=by
 subst a
 have h:(fun l => p.eval m (b l))=c:=by
  funext l
  apply wbIncl.injective
  simpa [Factor.price_of,TF.price_eq_eval,finsum_unique] using hc l
 rw [Factor.price_of,TF.price_eq_eval, ← h]
 simp_rw [finsum_eq_sum_of_fintype]
 congr 1
 exact p.eval_sum s hs hm b fun x hx _ _ hx' _ _ hr ht =>
  (Factor.holds_of m b).mp (hall x hx) hr ht hx'
private lemma full_tag (p:TF P K) (s:Finset P) (hs:s.Nonempty)
  (m:Layout P I) (hm:m.fmt.On s) (b:Λ → I → K):
  ((Factor.of m b * ∏ x∈s,Factor.record x id).price p)
   = wbIncl (lse (p.width s) (fun l => p.eval m (b l))):=by
 have e:=congrArg (fun z:Factor P K Λ => Factor.of m b*z)
  (Factor.prod_record s id)
 rw [Factor.of_mul] at e
 refine pack p s hs _ ?_ _ ?_ _ (hm.prod (Format.legs_on fun x => x.property)) _ e
 · intro x hx
   exact Factor.record_dvd_iff.mp
    ((Finset.dvd_prod_of_mem (fun x => Factor.record x id:P → Factor P K Λ) hx).trans (dvd_mul_left _ _))
 · intro l
   simp [Factor.price_of,TF.price_eq_eval,finsum_unique]
private lemma half_tag (p:TF P K) (hl:p.Large) (s t:Finset P)
  (hst:t⊆s) (ht:t.Nonempty)
  (f:Format P I) (hf:f.On s) (x y:I → K)
  (h : ∀ q∈t, ∀ i k,x i≠0 → y k≠0 → ¬ f.agrees q i k):
  lse (p.width s) (cond · (p.on f x) (p.on f y)) ≤
   p.on f (x+y) + ↑((p.width s-p.width t)*Real.log 2):=by
 let b:=(cond · x y)
 have ht' : ∀ q∈t,(Factor.of (f.layout 0) b).Holds q id:=by
  intro q hq
  rw [Factor.holds_of]
  rintro (_|_) (_|_) i k hi hk e
  · rfl
  · exact (h q hq _ _ hk hi (f.symm e)).elim
  · exact (h q hq _ _ hi hk e).elim
  · rfl
 have g:=Factor.price_copy hl t s ht ht'
 rw [Finset.union_eq_left.mpr hst,
  full_tag p s (ht.mono hst) _ hf _,Factor.price_of,TF.price_eq_eval] at g
 simp only [TF.eval_const,WithBot.coe_zero,add_zero,finsum_eq_sum_of_fintype,
  Fintype.sum_bool] at g
 have e:(fun l => p.on f (b l))=(cond · (p.on f x) (p.on f y)):=by
  funext l; cases l <;> rfl
 rw [← e]
 apply wbIncl.le_iff_le.mp
 rw [wbIncl_add,wbIncl_coe]; simpa using! g
private lemma face (p:TF P K) (f:Format P I)
  (w:I → ℤ) (hw:f.ASep w) (x y:I → K)
  (hx : ∀ i,x i≠0 → w i=0) (hy : ∀ i,y i≠0 → w i<0):
  p.on f x≤p.on f (x+y):=by
 have h i (hi:(x+y) i≠0):w i≤0:=by
  by_cases e:x i=0
  · exact (hy i (by simpa [e] using hi)).le
  · exact (hx i e).le
 have e:{i | w i=0}.indicator (x+y)=x:=by
  funext i
  by_cases hi:w i=0
  · have:y i=0:=by_contra fun g => (hy i g).ne hi
    simp [hi,this]
  · have:x i=0:=by_contra fun g => hi (hx i g)
    simp [hi,this]
 simpa [e,TF.price_eq_eval] using p.price_face (f.layout 0) (x+y) w 0 hw h
end
open Mat
variable {J:Type} {A B C D:Shape J}
namespace Deck
def Tagged (F:Deck P (A+B)) (p:P):Prop:=
 ∀ j a b, ¬ F.agrees j p (.inl a) (.inr b)
structure Stack (X:Deck P A) (Y:Deck P B) (F:Deck P (A+B)) (p:P):Prop where
 inl:X.Inlay F (fun _ => Sum.inl)
 inr:Y.Inlay F (fun _ => Sum.inr)
 tagged:F.Tagged p
variable {X:Deck P A} {Y:Deck P B} {F:Deck P (A+B)} {p:P}
lemma Tagged.map {Q:Type} (h:F.Tagged p) (u:P → Q):
  (F.map u).Tagged (u p):=
 fun j a b e => h j a b (e p rfl)
lemma Stack.map {Q:Type} (h:X.Stack Y F p) (u:P → Q):
  (X.map u).Stack (Y.map u) (F.map u) (u p):=
 ⟨h.inl.map _,h.inr.map _,h.tagged.map _⟩
private lemma Tagged.labels (h:F.Tagged p) (j) (m:ℤ):
  ∃ l:F.env j → ℤ,(F.fmt j).ASep l ∧
   (∀ a,l (F.code j (.inl a))=0) ∧
   (∀ b,l (F.code j (.inr b))=m):=by
 let P i := ∃ a,(F.fmt j).agrees p (F.code j (.inl a)) i
 refine ⟨fun i => if P i then 0 else m,Format.Local.asep (p:=p) ?_, ?_, ?_⟩
 · intro i k e
   refine if_congr (exists_congr (fun a => ⟨fun g => ?_,fun g => ?_⟩)) rfl rfl
   · exact (F.fmt j).trans g e
   · exact (F.fmt j).trans g ((F.fmt j).symm e)
 · exact fun a => ite_eq_left ⟨_,(F.fmt j).refl ..⟩
 · exact fun b => ite_eq_right (fun ⟨a,e⟩ => h j a b e)
lemma exists_label {x:Mat A B K} {j i k} (h:X.pad Y x j i k≠0):
  ∃ a b,X.code j a=i∧Y.code j b=k∧x j a b≠0:=by
 obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩:=X.pad_support Y h
 rw [pad_apply] at h
 exact ⟨a,b,rfl,rfl,h⟩
variable {G:Deck P (C+D)} {q:P}
lemma Tagged.face_le (hf:F.Tagged p) (hg:G.Tagged q)
  (π:J → TF P K) (x:Mat A C K) (y:Mat B D K) (z:Mat A D K):
  F.cost G π (bidi x y)≤F.cost G π (block x z 0 y):=by
 have e:block x z 0 y=bidi x y+block 0 z 0 0:=by
  apply ext_rows <;> apply ext_cols <;> simp
 intro j
 obtain ⟨l,hl,ll,lr⟩:=hf.labels j 1
 obtain ⟨r,hr,rl,rr⟩:=hg.labels j (-1)
 rw [e,cost,cost]
 unfold tensor
 rw [pad_add]
 refine face _ ((F.fmt j).prod (G.fmt j)) (fun i => l i.1+r i.2) (hl.fst.add hr.snd)
  _ (fun i => F.pad G (block 0 z 0 0) j i.1 i.2) ?_ ?_
 · rintro ⟨i,k⟩ h
   obtain ⟨a,b,rfl,rfl,hh⟩:=exists_label h
   rcases a with _|_ <;> rcases b with _|_ <;>
    first | exact (hh rfl).elim | simp [ll,lr,rl,rr]
 · rintro ⟨i,k⟩ h
   obtain ⟨a,b,rfl,rfl,hh⟩:=exists_label h
   rcases a with _|_ <;> rcases b with _|_ <;>
    first | exact (hh rfl).elim | simp [ll,rr]
variable {U:Deck P C} {V:Deck P D}
lemma Stack.inlay_l (hf:X.Stack Y F p) (hg:U.Stack V G q)
  (π:J → TF P K) (x:Mat A C K):
  F.cost G π (bidi x 0)=X.cost U π x:=by
 have e:bidi x (0:Mat B D K)=(Mat.mm (Mat.inl A B K) ((Mat.mm x (fst C D K)))):=by
  apply ext_rows <;> simp
 rw [e]; exact cost_inlay π hf.inl hg.inl x
lemma Stack.inlay_r (hf:X.Stack Y F p) (hg:U.Stack V G q)
  (π:J → TF P K) (y:Mat B D K):
  F.cost G π (bidi 0 y)=Y.cost V π y:=by
 have e:bidi (0:Mat A C K) y=(Mat.mm (Mat.inr A B K) ((Mat.mm y (snd C D K)))):=by
  apply ext_rows <;> simp
 rw [e]; exact cost_inlay π hf.inr hg.inr y
private lemma bidi_add (x:Mat A C K) (y:Mat B D K):
  bidi x y=bidi x 0+bidi 0 y:=by
 apply ext_rows <;> simp
private lemma LL {j i k} {x:Mat A C K}
  (h:F.pad G (bidi x 0) j i k≠0):
  ∃ a c,i=F.code j (.inl a)∧k=G.code j (.inl c):=by
 obtain ⟨a,c,rfl,rfl,h'⟩:=exists_label h
 rcases a with _|_ <;> rcases c with _|_
 · exact ⟨_,_,rfl,rfl⟩
 all_goals exact (h' rfl).elim
private lemma RR {j i k} {y:Mat B D K}
  (h:F.pad G (bidi 0 y) j i k≠0):
  ∃ b d,i=F.code j (.inr b)∧k=G.code j (.inr d):=by
 obtain ⟨b,d,rfl,rfl,h'⟩:=exists_label h
 rcases b with _|_ <;> rcases d with _|_ <;>
  first | exact ⟨_,_,rfl,rfl⟩ | exact (h' rfl).elim
private lemma Stack.cost_bidi (hf:X.Stack Y F p) (hg:U.Stack V G q)
  (π:J → TF P K) (j) (hl:(π j).Large) (t:Finset P)
  (hp:p∈t) (hq:q∈t) (hf':F.On j t) (hg':G.On j t)
  (x:Mat A C K) (y:Mat B D K):
  lse ((π j).width t) (cond · (X.cost U π x j) (Y.cost V π y j)) ≤
   F.cost G π (bidi x y) j + ↑(((π j).width t-(π j).dist p q)*Real.log 2):=by
 rw [← hf.inlay_l hg, ← hf.inlay_r hg,bidi_add x y, ← TF.width_pair]
 unfold cost tensor
 rw [pad_add]
 refine half_tag _ hl _ _ (by simp [Finset.insert_subset_iff,hp,hq]) (by simp) _ (hf'.prod hg') _ _ ?_
 rintro r hr ⟨i,k⟩ ⟨i',k'⟩ hx hy e
 obtain ⟨a,c,rfl,rfl⟩:=LL hx
 obtain ⟨b,d,rfl,rfl⟩:=RR hy
 simp only [Finset.mem_insert,Finset.mem_singleton] at hr
 rcases hr with rfl|rfl
 · exact hf.tagged j a b e.1
 · exact hg.tagged j c d e.2
end Deck
namespace Market
def Edge (m:Market J P K) (p q:P) (F:Deck P A) (G:Deck P B) (d:ℝ):Prop:=
 ∃ T:J → Finset P,
  (∀ᶠ j in m.u,p∈T j∧q∈T j∧F.On j (T j)∧G.On j (T j) ∧
   (m.p j).Large∧(m.p j).dist p q=d) ∧
  Tendsto (fun j => (m.p j).width (T j)) m.u (𝓝 d)
variable {m:Market J P K} {p q:P} {d:ℝ} {s:J → ℝ}
lemma Edge.band {F:Deck P A} {G:Deck P B}
  (h:m.Edge p q F G d):m.Band F G d:=by
 obtain ⟨T,on,lim⟩:=h
 exact ⟨T,on.mono (fun _ hj => ⟨hj.2.2.1,hj.2.2.2.1⟩),lim⟩
variable {X:Deck P A} {Y:Deck P B} {F:Deck P (A+B)}
  {U:Deck P C} {V:Deck P D} {G:Deck P (C+D)}
lemma Edge.bidi (h:m.Edge p q F G d) (hd:0<d)
  (hf:X.Stack Y F p) (hg:U.Stack V G q)
  (x:Mat A C K) (y:Mat B D K):
  m.w d s F G (bidi x y)=m.w d s X U x+m.w d s Y V y:=by
 apply le_antisymm
 · unfold w
   rw [Deck.bidi_add x y, ← hf.inlay_l hg, ← hf.inlay_r hg]
   exact h.band.add_le hd ..
 · obtain ⟨T,on,lim⟩:=h
   have h0:Tendsto (fun j => ((m.p j).width (T j)-d)*Real.log 2) m.u (𝓝 0):=by
    simpa using (lim.sub_const d).mul_const (Real.log 2)
   unfold w
   rw [← weight_add_zero (x:=F.cost _ _ _) h0, ← weight_lse_bool hd lim]
   apply weight_mono' hd.le
   filter_upwards [on] with j ⟨hp,hq,hf',hg',hl,he⟩
   rw [← he]
   exact hf.cost_bidi hg _ j hl _ hp hq hf' hg' x y
lemma Edge.block (h:m.Edge p q F G d) (hd:0<d)
  (hf:X.Stack Y F p) (hg:U.Stack V G q)
  (x:Mat A C K) (y:Mat B D K) (z:Mat A D K):
  m.w d s X U x + m.w d s Y V y ≤ m.w d s F G (block x z 0 y) := by
 rw [← h.bidi hd hf hg]
 exact weight_mono hd.le (hf.tagged.face_le hg.tagged m.p x y z)
end Market
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J}
structure Hub (J K:Type) [Field K] extends Market J Base K where
 real_dist (j):(p j).Realizes
 large (j):(p j).Large
 issue:J → ℝ → K
 log_issue (j c):(p j).logVal (issue j c) = ↑c
def tube (s:Set Base) (ε:ℝ):Set Base:=
 {x | ∃ y∈s,dist x y≤ε}
lemma subset_tube (s:Set Base) {ε} (he:0≤ε):
  s⊆tube s ε:=fun _ h => ⟨_,h,by simpa⟩
namespace Hub
variable (m:Hub J K)
def pay (n:J → ℝ):J → K:=fun j => m.issue j (n j)
lemma pays_pay (n):m.Pays (m.pay n) n:=fun _ => m.log_issue ..
def cash (v:ℝ):J → K:=m.pay (fun _ => v)
lemma pays_cash (v):m.Pays (m.cash v) (fun _ => v):=m.pays_pay _
lemma w_cash {F:Deck Base A} {G:Deck Base B} {d s} (v x):
  m.w d s F G (m.cash v•x)=fire d (↑v)*m.w d s F G x:=
 (m.pays_cash v).w_smul_const ..
def Near (s:Set Base) (F:Deck Base A):Prop:=
 ∀ ε>0, ∀ᶠ j in m.u,F.On j (tube s ε)
variable {m} {s t:Set Base} {F:Deck Base A} {G:Deck Base B}
lemma Near.mono (h:m.Near s F) (i:s⊆t):m.Near t F:=
 fun _ he => (h _ he).mono fun _ hj => hj.mono fun _ ⟨_,hy,he⟩ => ⟨_,i hy,he⟩
lemma Near.prod (h:m.Near s F) (g:m.Near s G):m.Near s (F.prod G):=
 fun _ he => ((h _ he).and (g _ he)).mono fun _ hj => hj.1.prod hj.2
lemma Near.map (h:m.Near s F) {f} (hf:Isometry f) (i:Set.MapsTo f s t):
  m.Near t (F.map f):=
 fun _ he => (h _ he).mono fun _ hj =>
  hj.map fun _ ⟨_,hy,he⟩ => ⟨_,i hy,by rwa [hf.dist_eq]⟩
lemma near_leg {p} (hp:p∈s):
  m.Near s (.leg p A):=fun _ he => .of_forall <|
   Deck.on_leg (subset_tube _ he.le hp) _
section
open ProbabilityTheory MeasureTheory
open scoped RealInnerProductSpace
private lemma inner_tube {x y z:Base} {ε} (hz:z∈tube (segment ℝ x y) ε) (q):
  ⟪z,q⟫≤max ⟪x,q⟫ ⟪y,q⟫+ε * ‖q‖ := by
 obtain ⟨u,⟨a,b,ha,hb,e,h⟩,hu⟩:=hz
 have h1:⟪z-u,q⟫≤ε * ‖q‖ :=
  (le_abs_self _).trans <| (abs_real_inner_le_norm ..).trans
   (mul_le_mul_of_nonneg_right (by rwa [← dist_eq_norm]) (norm_nonneg _))
 have h2:⟪u,q⟫≤max ⟪x,q⟫ ⟪y,q⟫:=by
  rw [← h,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ha)
   (mul_le_mul_of_nonneg_left (le_max_right ..) hb)).trans_eq (by rw [← add_mul,e,one_mul])
 rw [inner_sub_left] at h1
 linarith
private lemma tube_bound (x y:Base):
  ∃ C:ℝ, ∀ ε>(0:ℝ), ∀ t:Finset Base,t.Nonempty →
   (↑t:Set Base)⊆tube (segment ℝ x y) ε →
   gwidth t≤dist x y+ε*C:=by
 let L:=Real.sqrt (2*Real.pi)
 have hL:0≤L:=Real.sqrt_nonneg _
 refine ⟨L * ∫ q, ‖q‖ ∂stdGaussian Base, ?_⟩
 intro ε he t ht hs
 rw [gwidth_eq,dite_eq_left ht]
 let M (q):=max ⟪x,q⟫ ⟪y,q⟫
 have hi (z:Base):Integrable (fun q => ⟪z,q⟫) (stdGaussian Base):=
  (innerSL ℝ z).integrable_comp IsGaussian.integrable_id
 have hm:Integrable M (stdGaussian Base):=(hi x).sup (hi y)
 have hd:L * ∫ q,M q ∂stdGaussian Base=dist x y:=by
  simpa [gwidth_eq,L,M] using gwidth_pair x y
 have hn:Integrable (fun q => ε * ‖q‖) (stdGaussian Base):=
  IsGaussian.integrable_id.norm.const_mul _
 by_cases h:Integrable (fun q => t.sup' ht (⟪·,q⟫)) (stdGaussian Base)
 · have h':=mul_le_mul_of_nonneg_left (integral_mono h (hm.add hn) <|
    fun q => Finset.sup'_le _ _ fun _ hz => inner_tube (hs hz) q) hL
   simp only [Pi.add_apply] at h'
   rw [integral_add hm hn,integral_const_mul,mul_add,hd,mul_left_comm L ε] at h'
   exact h'
 · rw [integral_undef h,mul_zero]
   exact add_nonneg dist_nonneg (mul_nonneg he.le (mul_nonneg hL
    (integral_nonneg fun _ => norm_nonneg _)))
end
lemma tendsto_width (m:Hub J K) {x y:Base} (T:J → Finset Base)
  (hx : ∀ j,x∈T j) (hy : ∀ j,y∈T j)
  (hn : ∀ ε>0, ∀ᶠ j in m.u,(↑(T j):Set Base)⊆tube (segment ℝ x y) ε):
  Tendsto (fun j => (m.p j).width (T j)) m.u (𝓝 (dist x y)):=by
 apply tendsto_order.2
 constructor
 · intro b hb
   refine Eventually.of_forall fun j => ?_
   rw [← m.real_dist j x y, ← TF.width_pair] at hb
   exact hb.trans_le ((m.p j).width_mono (by simp [Finset.insert_subset_iff,hx,hy]))
 · intro b hb
   obtain ⟨C,hC⟩:=tube_bound x y
   have h:Tendsto (fun ε => dist x y+ε*C) (𝓝[>] 0) (𝓝 (dist x y)):=by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi _) tendsto_id).mul_const C
     |>.const_add (dist x y):Tendsto _ (𝓝[>] (0:ℝ)) _)
   obtain ⟨ε,he,hb'⟩:=((eventually_mem_nhdsWithin).and (h.eventually (gt_mem_nhds hb))).exists
   filter_upwards [hn ε he] with j hj
   rw [TF.width_eq _ (m.real_dist j) (m.large j)]
   exact (hC ε he _ ⟨_,hx j⟩ hj).trans_lt hb'
lemma edge_of_near {x y:Base}
  (hf:m.Near (segment ℝ x y) F) (hg:m.Near (segment ℝ x y) G):
  m.Edge x y F G (dist x y):=by
 let T j:=insert x (insert y
  ((F.fmt j).finite_support.toFinset∪(G.fmt j).finite_support.toFinset))
 refine ⟨T,.of_forall fun j =>
  ⟨by simp [T],by simp [T],?_,?_,m.large j,m.real_dist j x y⟩,
  m.tendsto_width T (by simp [T]) (by simp [T]) ?_⟩
 · rw [Deck.On,Format.on_iff]
   intro _ hz
   simp [T,hz]
 · rw [Deck.On,Format.on_iff]
   intro _ hz
   simp [T,hz]
 · intro ε he
   filter_upwards [hf ε he,hg ε he] with j hj hj'
   simp [T,Set.insert_subset_iff,Set.union_subset_iff,(Format.on_iff _).mp hj,(Format.on_iff _).mp hj',
    subset_tube _ he.le (left_mem_segment ℝ x y),
    subset_tube _ he.le (right_mem_segment ℝ x y)]
lemma band_local {x}
  (hf:m.Near {x} F) (hg:m.Near {x} G):
  m.Band F G 0:=by
 simpa using (edge_of_near (x:=x) (y:=x)
  (hf.mono (Set.singleton_subset_iff.mpr (left_mem_segment ..)))
  (hg.mono (Set.singleton_subset_iff.mpr (left_mem_segment ..)))).band
end Hub
def pos (e:Axis) (d:ℝ):Base:=d•(e:Base)
@[simp] theorem pos_zero (e):pos e 0=0:=zero_smul ..
lemma pos_add (e a b):pos e (a+b)=pos e a+pos e b:=add_smul ..
@[simp] theorem pos_neg (e a):pos e (-a) = -pos e a:=neg_smul ..
lemma pos_sub (e a b):pos e (a-b)=pos e a-pos e b:=sub_smul ..
lemma smul_pos_vec (e a b):a•pos e b=pos e (a*b):=(mul_smul ..).symm
@[simp] theorem norm_pos_vec (e a) : ‖pos e a‖ = |a| := by simp [pos,norm_smul,e.property]
lemma dist_pos_vec (e a b):dist (pos e a) (pos e b) = |a-b| := by
 rw [dist_eq_norm, ← pos_sub,norm_pos_vec]
def rev (e:Axis):Axis:=⟨-(e:Base),by simp [e.property]⟩
@[simp] theorem rev_rev (e):rev (rev e)=e:=Subtype.ext (neg_neg _)
@[simp] theorem pos_rev (e d):pos (rev e) d = -pos e d:=smul_neg ..
lemma pos_mem_segment (e) {s t} (hs:0<s) (hst:s<t):
  pos e s∈segment ℝ (0:Base) (pos e t):=by
 have ht:=hs.trans hst
 refine ⟨1-s/t,s/t,sub_nonneg.mpr ((div_le_one ht).mpr hst.le),by positivity,
  sub_add_cancel .., ?_⟩
 rw [smul_zero,zero_add,smul_pos_vec,div_mul_cancel₀ _ ht.ne']
lemma translation {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F:TF E K} (h:F.Realizes) (a:E):F.Invariant (· + a):=by
 intro t
 let f (x:E):=(F.pull (· + x)).real t
 have hb:BddAbove (Set.range f):=
  ((TF.isCompact_fiber F.logVal F.dist).image (TF.continuous_real t)).bddAbove.mono (by
   rintro _ ⟨x,rfl⟩
   exact ⟨F.pull (·+x),⟨rfl,by funext p q; rw [TF.pull_dist,h,h,dist_add_right]⟩,rfl⟩)
 have le (x:E) : ⨆ y,f y≤f x:=by
  suffices (⨆ y,f y)≤(1-1/2)*f x+1/2 * ⨆ y,f y by linarith
  apply ciSup_le
  intro y
  let z:=y+y-x
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_ciSup hb z) (by norm_num)))
  unfold f
  simp only [TF.pull_real]
  refine h.convex _ ⟨by norm_num,by norm_num⟩ (fun p => ?_)
  simp only [CAT.IsMix,dist_add_left]
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,show y-z=x-y by unfold z; abel,
   show x-z=(2:ℝ)•(x-y) by unfold z; rw [two_smul];abel,
   norm_smul,Real.norm_of_nonneg (by norm_num:(0:ℝ)≤2)]
  constructor <;> linarith
 have u:=((le_ciSup hb a).antisymm (le a)).trans ((le_ciSup hb 0).antisymm (le 0)).symm
 unfold f at u
 rw [show (fun x:E => x+0)=id by ext; simp,TF.pull_id] at u
 change (F.pull (· + a)) t=_
 by_cases ht:t.NZ
 · rw [← TF.coe_real _ ht,← TF.coe_real F ht,u]
 · rw [(TF.eq_bot_iff ..).mpr ht,(TF.eq_bot_iff F _).mpr ht]
namespace Deck
variable (F:Deck Base A)
abbrev atPos (p:Base):=F.map (· + p)
@[simp] theorem atPos_zero:F.atPos 0=F:=by
 simpa only [atPos,add_zero] using! F.map_id
@[simp] theorem atPos_atPos (p q):(F.atPos p).atPos q=F.atPos (p+q):=by
 simp [atPos,add_assoc]
@[simp] theorem atPos_prod (G:Deck Base B) (p):
  (F.prod G).atPos p=(F.atPos p).prod (G.atPos p):=map_prod ..
@[simp] theorem atPos_leg (p q:Base):(leg p A).atPos q=leg (p+q) A:=map_leg ..
end Deck
namespace Hub
variable (m:Hub J K) {F:Deck Base A} {G:Deck Base B}
variable {d:ℝ} {n:J → ℝ}
@[simp] theorem cost_atPos (p) (x):
  (F.atPos p).cost (G.atPos p) m.p x=F.cost G m.p x:=
 by
  funext j
  unfold Deck.atPos
  rw [Deck.cost,Deck.cost,Deck.tensor_map,translation (m.real_dist j) p]
@[simp] theorem w_atPos (p x):
  m.w d n (F.atPos p) (G.atPos p) x=m.w d n F G x:=
 by rw [Market.w,m.cost_atPos]; rfl
@[simp] theorem free_atPos (p x):
  m.Free (F.atPos p) (G.atPos p) x ↔ m.Free F G x:=
 by rw [Market.Free,m.cost_atPos]; rfl
@[simp] theorem plain_atPos (p):m.Plain (F.atPos p) ↔ m.Plain F:=
 m.free_atPos ..
variable {m}
lemma Near.atPos (h:m.Near {0} F) (p):m.Near {p} (F.atPos p):=
 h.map (isometry_add_right p) (by simp)
lemma edge {p} (hd : ‖p‖ = d) (hf:m.Near {0} F) (hg:m.Near {p} G):
  m.Edge 0 p F G d:=by
 rw [← hd, ← dist_zero_left]
 exact edge_of_near (hf.mono (Set.singleton_subset_iff.mpr (left_mem_segment ..)))
  (hg.mono (Set.singleton_subset_iff.mpr (right_mem_segment ..)))
end Hub
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
structure Col (m:Hub J K) (A:Shape J) where
 deck:Deck Base A
 inhabited_env (j):Nonempty (deck.env j)
 near:m.Near {0} deck
 plain:m.Plain deck
namespace Col
variable (F:Col m A) (G:Col m B) (H:Col m C) (I:Col m D)
def Free (x:Mat A B K):Prop:=m.Free F.deck G.deck x
lemma free_zero:F.Free G 0:=m.free_zero ..
lemma free_one:F.Free F 1:=F.plain
variable {F G H I} {x y:Mat A B K}
lemma Free.raw (hx:F.Free G x):m.Free F.deck G.deck x:=hx
lemma Free.place (hx:F.Free G x) (p):
  m.Free (F.deck.atPos p) (G.deck.atPos p) x:=
 (m.free_atPos ..).mpr hx
lemma Free.add (hx:F.Free G x) (hy:F.Free G y):
  F.Free G (x+y):=
 (Hub.band_local F.near G.near).free_add hx hy
lemma Free.neg (hx:F.Free G x):F.Free G (-x):=hx.raw.neg
lemma Free.tr (hx:F.Free G x):G.Free F x.tr:=hx.raw.tr
lemma Free.smul (hx:F.Free G x) {r} (hr:m.Small r):
  F.Free G (r•x):=hx.raw.smul hr
lemma Free.mm (hx:F.Free G x) {z} (hz:G.Free H z):
  F.Free H ((Mat.mm x z)):=hx.raw.mm hz
lemma of_inlay {g} (h:F.deck.Inlay G.deck g):
  G.Free F (graph K g):=F.plain.inlay h
def reix (F:Col m A) (e:Reindex A B):Col m B where
 deck:=F.deck.subset (fun j => e.symm j) (fun _ => Equiv.injective _)
 inhabited_env:=F.inhabited_env
 near:=F.near
 plain:=F.plain.of_reindex e
  (Deck.Inlay.symm (e:=e.symm) (F.deck.inlay_subset _ _))
variable (F G H)
lemma inlay_reix (e:Reindex A B):
  F.deck.Inlay (F.reix e).deck (fun j => e j):=
 Deck.Inlay.symm (e:=e.symm) (F.deck.inlay_subset _ (fun _ => Equiv.injective _))
lemma free_reix (e:Reindex A B):(F.reix e).Free F (e.mat K):=
 of_inlay (F.inlay_reix e)
def prod:Col m (A*B) where
 deck:=F.deck.prod G.deck
 inhabited_env j:=⟨(Classical.choice (F.inhabited_env j),Classical.choice (G.inhabited_env j))⟩
 near:=F.near.prod G.near
 plain:=F.plain.prod G.plain
@[simp] theorem deck_prod:(F.prod G).deck=F.deck.prod G.deck:=rfl
variable {F G H} in
lemma Free.kron (hx:F.Free G x) {z} (hz:H.Free I z):
  (F.prod H).Free (G.prod I) ((Mat.kron x z)):=hx.raw.kron hz
lemma free_assoc:
  (F.prod (G.prod H)).Free ((F.prod G).prod H) ((Reindex.assoc A B C).mat K):=
 of_inlay (F.deck.inlay_assoc _ _)
lemma free_swap:
  (G.prod F).Free (F.prod G) ((Reindex.swap A B).mat K):=
 of_inlay (F.deck.inlay_swap _)
lemma free_unitL (E:Col m 1):
  F.Free (E.prod F) ((Reindex.unitL A).mat K):=
 of_inlay (F.deck.inlay_unitL _)
lemma free_unitR (E:Col m 1):
  F.Free (F.prod E) ((Reindex.unitR A).mat K):=
 of_inlay (F.deck.inlay_unitR _)
abbrev pointDeck (A:Shape J):Deck Base A:=
 (Deck.leg 0 (A+1)).subset (fun _ => Sum.inl) (fun _ => Sum.inl_injective)
lemma pointOn (A:Shape J) (j):(pointDeck A).On j {0}:=
 Deck.on_leg (Set.mem_singleton _) _ _
end Col
open Col
namespace Hub
def here (m:Hub J K) (A:Shape J):Col m A where
 deck:=pointDeck A
 inhabited_env _:=⟨Sum.inr ()⟩
 near:=(near_leg (A:=A+1) (Set.mem_singleton 0))
 plain:=Market.free_local (pointOn _) (pointOn _) (.of_forall (by
  intro j a b
  rw [Mat.one_apply,Matrix.one_apply]; split <;> simp))
lemma here_on (m:Hub J K) (A:Shape J) (j):
  (m.here A).deck.On j {0}:=pointOn _ _
@[simp] theorem agrees_here (m:Hub J K) (j p) (a a':A j):
  (m.here A).deck.agrees j p a a' ↔ (0=p → a=a'):=
 imp_congr_right (fun _ => Sum.inl.inj_iff)
lemma stack_here (m:Hub J K) (A B:Shape J):
  (m.here A).deck.Stack (m.here B).deck (m.here (A+B)).deck 0:=by
 constructor
 · intro j p a a'; simp; exact imp_congr_right (fun _ => Sum.inl.inj_iff)
 · intro j p a a'; simp; exact imp_congr_right (fun _ => Sum.inr.inj_iff)
 · intro j a b; simp
lemma here_inlay_prod (m:Hub J K) (A B:Shape J):
  (m.here (A*B)).deck.Inlay ((m.here A).prod (m.here B)).deck (fun _ x => x):=by
 intro j p a b
 simp [← imp_and]
 exact imp_congr_right (fun _ => Prod.ext_iff.symm)
lemma free_prod_here (m:Hub J K) (A B:Shape J):
  ((m.here A).prod (m.here B)).Free (m.here (A*B)) 1:=by
 simpa using of_inlay (m.here_inlay_prod A B)
end Hub
namespace Col
variable (F:Col m A) (G:Col m B) (H:Col m C) (I:Col m D)
 {S:Col m (A+B)} {T:Col m (C+D)}
def Stack (S:Col m (A+B)):Prop:=F.deck.Stack G.deck S.deck 0
private lemma stack_raw:
  ∃ S:Deck Base (A+B),(∀ j,Nonempty (S.env j))∧m.Near {0} S ∧
   F.deck.Stack G.deck S 0:=by
 let f j:=Classical.choice (F.inhabited_env j)
 let g j:=Classical.choice (G.inhabited_env j)
 let D:Deck Base (Shape.const Bool*(F.deck.env*G.deck.env)):=
  (Deck.leg 0 _).prod ((Deck.full F.deck.fmt).prod (.full G.deck.fmt))
 let c (j):(A+B) j → Bool×(F.deck.env j×G.deck.env j):=
  Sum.elim (fun a => (false,F.deck.code j a,g j)) (fun b => (true,f j,G.deck.code j b))
 have hc j:Function.Injective (c j):=by
  rintro (a|b) (a'|b') h
  · exact congrArg Sum.inl (F.deck.inj j (congrArg (·.2.1) h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (G.deck.inj j (congrArg (·.2.2) h))
 refine ⟨D.subset c hc,fun j => ⟨(false,f j,g j)⟩, ?_,⟨?_,?_,?_⟩⟩
 · show m.Near {0} D
   exact (Hub.near_leg (Set.mem_singleton 0)).prod
    (Hub.Near.prod (F:=.full _) (G:=.full _) F.near G.near)
 · intro j p a a'
   exact ⟨fun e => e.2.1,fun e => ⟨fun _ => rfl,e,(G.deck.fmt j).refl ..⟩⟩
 · intro j p b b'
   exact ⟨fun e => e.2.2,fun e => ⟨fun _ => rfl,(F.deck.fmt j).refl ..,e⟩⟩
 · intro j a b e
   cases e.1 rfl
lemma exists_stack : ∃ S,F.Stack G S:=by
 obtain ⟨S,h0,hn,hs⟩:=F.stack_raw G
 have l:=F.plain.inlay hs.inl
 have r:=G.plain.inlay hs.inr
 have h:m.Plain S:=by
  rw [Market.Plain,← sum_proj]
  exact (Hub.band_local hn hn).free_add (l.mm l.tr) (r.mm r.tr)
 exact ⟨⟨S,h0,hn,h⟩,hs⟩
def sum:Col m (A+B):=(F.exists_stack G).choose
lemma stack:F.Stack G (F.sum G):=(F.exists_stack G).choose_spec
variable {F G H I}
namespace Stack
lemma raw (s:F.Stack G S):F.deck.Stack G.deck S.deck 0:=s
lemma place (s:F.Stack G S) (p):
  (F.deck.atPos p).Stack (G.deck.atPos p) (S.deck.atPos p) p:=by
 simpa only [zero_add] using! s.raw.map (· + p)
lemma left (s:F.Stack G S):S.Free F (inl A B K):=of_inlay s.raw.inl
lemma right (s:F.Stack G S):S.Free G (inr A B K):=of_inlay s.raw.inr
lemma first (s:F.Stack G S):F.Free S (fst A B K):=s.left.tr
lemma second (s:F.Stack G S):G.Free S (snd A B K):=s.right.tr
lemma rows (s:F.Stack G S) {a b} (ha:F.Free H a) (hb:G.Free H b):
  S.Free H (Mat.rows a b):=by
 rw [rows_eq]
 exact (s.left.mm ha).add (s.right.mm hb)
lemma cols (s:F.Stack G S) {a b} (ha:H.Free F a) (hb:H.Free G b):
  H.Free S (Mat.cols a b):=(s.rows ha.tr hb.tr).tr
lemma block (s:F.Stack G S) (t:H.Stack I T)
  {a b c d} (ha:F.Free H a) (hb:F.Free I b)
  (hc:G.Free H c) (hd:G.Free I d):
  S.Free T (Mat.block a b c d):=
 s.rows (t.cols ha hb) (t.cols hc hd)
lemma bidi (s:F.Stack G S) (t:H.Stack I T)
  {a b} (ha:F.Free H a) (hb:G.Free I b):
  S.Free T (Mat.bidi a b):=s.block t ha (free_zero ..) (free_zero ..) hb
end Stack
variable (F G)
lemma free_inl:(F.sum G).Free F (inl A B K):=(F.stack G).left
lemma free_inr:(F.sum G).Free G (inr A B K):=(F.stack G).right
lemma free_fst:F.Free (F.sum G) (fst A B K):=(F.stack G).first
lemma free_snd:G.Free (F.sum G) (snd A B K):=(F.stack G).second
variable {F G}
lemma Free.rows {a b} (ha:F.Free H a) (hb:G.Free H b):
  (F.sum G).Free H (Mat.rows a b):=(F.stack G).rows ha hb
lemma Free.cols {a b} (ha:H.Free F a) (hb:H.Free G b):
  H.Free (F.sum G) (Mat.cols a b):=(F.stack G).cols ha hb
lemma Free.bidi {a b} (ha:F.Free H a) (hb:G.Free I b):
  (F.sum G).Free (H.sum I) (Mat.bidi a b):=
 (F.stack G).bidi (H.stack I) ha hb
end Col
namespace Hub
variable (m)
lemma here_stack (A B:Shape J):
  (m.here A).Stack (m.here B) (m.here (A+B)):=m.stack_here ..
def OK (a:Mat A B K):Prop:=(m.here A).Free (m.here B) a
lemma ok_zero (A B:Shape J):m.OK (0:Mat A B K):=free_zero ..
lemma ok_one (A:Shape J):m.OK (1:Mat A A K):=free_one ..
lemma ok_inl (A B:Shape J):m.OK (inl A B K):=(m.here_stack A B).left
lemma ok_inr (A B:Shape J):m.OK (inr A B K):=(m.here_stack A B).right
lemma ok_fst (A B:Shape J):m.OK (fst A B K):=(m.here_stack A B).first
lemma ok_snd (A B:Shape J):m.OK (snd A B K):=(m.here_stack A B).second
variable {m} {x y:Mat A B K}
lemma ok_of_ev (h : ∀ᶠ j in m.u, ∀ a b,(m.p j).logVal (x j a b)≤0):
  m.OK x:=Market.free_local (m.here_on _) (m.here_on _) h
lemma ok_graph (m:Hub J K) (g : ∀ j,B j → A j):
  m.OK (graph K g):=
 ok_of_ev (.of_forall (by intro j a b; simp only [graph,Matrix.of_apply]; split <;> simp))
lemma ok_mat (m:Hub J K) (e:Reindex B A):m.OK (e.mat K):=m.ok_graph _
namespace OK
lemma free (hx:m.OK x):(m.here A).Free (m.here B) x:=hx
lemma mm (hx:m.OK x) {z:Mat B C K} (hz:m.OK z):
  m.OK ((Mat.mm x z)):=hx.free.mm hz
lemma neg (hx:m.OK x):m.OK (-x):=hx.free.neg
lemma tr (hx:m.OK x):m.OK x.tr:=hx.free.tr
lemma smul (hx:m.OK x) {r} (hr:m.Small r):m.OK (r•x):=hx.free.smul hr
lemma kron (hx:m.OK x) {y:Mat C D K} (hy:m.OK y):m.OK ((Mat.kron x y)):=by
 simpa [OK] using (m.free_prod_here A C).tr.mm ((hx.free.kron hy.free).mm (m.free_prod_here B D))
lemma rows (hx:m.OK x) {y:Mat C B K} (hy:m.OK y):m.OK (Mat.rows x y):=
 (m.here_stack A C).rows hx hy
lemma cols (hx:m.OK x) {y:Mat A D K} (hy:m.OK y):m.OK (Mat.cols x y):=
 (m.here_stack B D).cols hx hy
lemma bidi (hx:m.OK x) {w:Mat C D K} (hw:m.OK w):m.OK (Mat.bidi x w):=
 (m.here_stack A C).bidi (m.here_stack B D) hx hw
end OK
end Hub
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
abbrev grid (n:J → ℕ):Shape J := .of fun j => Fin (n j)
lemma card_grid (n:J → ℕ):(grid n).card=n:=funext fun _ => Fintype.card_fin _
def Shape.gridIx (A:Shape J):Reindex A (grid A.card):=fun _ => Fintype.equivFin _
section profiles
def Profiles (_m:Hub J K) (A:Shape J):Type:=
 ∀ (n:J → ℕ),
  (∀ j,Base → Fin (n j) → Fin (n j) → Prop) →
  Mat A (grid n) K → Prop
instance:PartialOrder (Profiles m A):=by unfold Profiles; infer_instance
def profile (F:Col m B) (x:Mat A B K):Profiles m A:=
 fun n r y => ∃ (G:Col m (grid n)) (f:Mat B (grid n) K),
  G.deck.agrees=r∧F.Free G f∧(Mat.mm x f)=y
def Plane (m:Hub J K) (A:Shape J):=
 {p:Profiles m A // ∃ (B:Shape J) (F:Col m B) (x:Mat A B K),p=profile F x}
end profiles
instance:PartialOrder (Plane m A):=by unfold Plane; infer_instance
namespace Plane
def span (F:Col m B) (x:Mat A B K):Plane m A:=
 ⟨profile F x,B,F,x,rfl⟩
lemma induction {mot:Plane m A → Prop} (x) (h : ∀ {B} (F:Col m B) u,mot (span F u)):
  mot x:=by
 obtain ⟨_,B,F,u,rfl⟩:=x
 exact h ..
variable {F:Col m B} {G:Col m C} {H:Col m D} {x:Mat A B K} {y:Mat A C K}
lemma span_le:
  span F x ≤ span G y ↔ ∃ f, G.Free F f ∧ (Mat.mm y f) = x := by
 constructor
 · intro h
   let e:=B.gridIx
   obtain ⟨T,f,hT,hf,eq⟩:=
    h B.card (F.reix e).deck.agrees ((Mat.mm x ((e.mat K).tr)))
     ⟨F.reix e,_,rfl,(F.free_reix e).tr,rfl⟩
   have hi:T.Free F (e.mat K):=by
    apply Col.of_inlay
    intro j p a a'
    rw [hT]
    exact F.inlay_reix e ..
   exact ⟨_,hf.mm hi,by rw [← mm_assoc,eq]; simp⟩
 · rintro ⟨f,hf,rfl⟩ n r _ ⟨T,g,ht,hg,rfl⟩
   exact ⟨T,_,ht,hf.mm hg,(mm_assoc ..).symm⟩
theorem le_of {f} (hf : G.Free F f) (e : (Mat.mm y f) = x) : span F x ≤ span G y :=
 span_le.mpr ⟨f,hf,e⟩
lemma eq_of {f} (hf:G.Free F f) (e:(Mat.mm y f)=x)
  {g} (hg:F.Free G g) (e':(Mat.mm x g)=y):
  span F x=span G y:=le_antisymm (le_of hf e) (le_of hg e')
lemma le_change {T:Col m B} (h:T.Free F 1) (x:Mat A B K):
  span F x ≤ span T x := le_of h (mm_one _)
lemma change_col {T:Col m B} (h:T.Free F 1) (x:Mat A B K):
  span F x=span T x:=
 le_antisymm (le_change h _) <| le_change (by simpa using h.tr) _
section
variable {M:Type*} [PartialOrder M]
 (g : ∀ {B},Col m B → Mat A B K → M)
 (hg : ∀ {B C} (F:Col m B) (G:Col m C) x y,
  span F x ≤ span G y → g F x ≤ g G y)
include hg in
lemma exists_lift : ∃ f:Plane m A → M, ∀ {B} (F:Col m B) x,f (span F x)=g F x:=by
 have h (p:Plane m A):
   ∃ z, ∀ {B} (F:Col m B) x,span F x=p → z=g F x:=by
  induction p using induction with
  | _ F x =>
    exact ⟨g F x,fun {_} G y e => le_antisymm (hg _ _ _ _ e.ge) (hg _ _ _ _ e.le)⟩
 exact ⟨fun p => (h p).choose,fun _ _ => (h _).choose_spec _ _ rfl⟩
lemma exists_lift₂ (g : ∀ {B D},Col m B → Mat A B K → Col m D → Mat C D K → M)
  (hg : ∀ {B B' D D'} {F:Col m B} {F':Col m B'} {G:Col m D} {G':Col m D'}
   {x x' y y'}, span F x ≤ span F' x' → span G y ≤ span G' y' →
    g F x G y≤g F' x' G' y'):
  ∃ f:Plane m A → Plane m C → M, ∀ {B D} (F:Col m B) x (G:Col m D) y,
   f (span F x) (span G y)=g F x G y:=by
 choose k hk using fun {B} (F:Col m B) x =>
  exists_lift (g F x) (fun _ _ _ _ hy => hg le_rfl hy)
 obtain ⟨f,h⟩:=exists_lift k (by
  intro B B' F F' x x' hx q
  induction q using induction; rw [hk,hk]; exact hg hx le_rfl)
 exact ⟨f,by intros; rw [h,hk]⟩
end
instance:OrderBot (Plane m A) where
 bot:=span (m.here 0) 0
 bot_le p:=by induction p using induction; exact le_of (Col.free_zero ..) (mm_zero ..)
@[simp] theorem span_zero (F:Col m B):
  span F (0:Mat A B K)=⊥:=
 le_bot_iff.mp (le_of ((m.here 0).free_zero _) (mm_zero ..))
lemma span_cols_le (T) (s:F.Stack G T) (p:Plane m A):
  span T (cols x y)≤p ↔ span F x≤p∧span G y≤p:=by
 constructor
 · intro h
   exact ⟨(le_of s.left (cols_inl ..)).trans h,(le_of s.right (cols_inr ..)).trans h⟩
 · induction p using induction
   rintro ⟨h,k⟩
   obtain ⟨f,hf,rfl⟩:=span_le.mp h
   obtain ⟨g,hg,rfl⟩:=span_le.mp k
   exact le_of (s.cols hf hg) (mm_cols ..)
lemma exists_sup (p q:Plane m A):
  ∃ z, ∀ r,z≤r ↔ p≤r∧q≤r:=by
 induction p using induction
 induction q using induction
 exact ⟨_,span_cols_le _ (Col.stack ..)⟩
instance:SemilatticeSup (Plane m A) where
 sup p q:=(exists_sup p q).choose
 le_sup_left p q:=(((exists_sup p q).choose_spec _).mp le_rfl).1
 le_sup_right p q:=(((exists_sup p q).choose_spec _).mp le_rfl).2
 sup_le p q _ h k:=((exists_sup p q).choose_spec _).mpr ⟨h,k⟩
lemma span_cols (T) (s:F.Stack G T) (x:Mat A B K) (y:Mat A C K):
  span T (cols x y)=span F x⊔span G y:=
 eq_of_forall_ge_iff (fun p => (span_cols_le T s p).trans sup_le_iff.symm)
lemma sup_span (F:Col m B) (G:Col m C) (x:Mat A B K) (y:Mat A C K):
  span F x⊔span G y=span (F.sum G) (cols x y):=
 (span_cols _ (F.stack G) ..).symm
lemma exists_act (a:Mat C A K):
  ∃ f:Plane m A → Plane m C, ∀ {B} (F:Col m B) x,
   f (span F x)=span F ((Mat.mm a x)):=
 exists_lift _ (by
  intro B D F G x y h
  obtain ⟨f,hf,rfl⟩:=span_le.mp h
  exact le_of hf (mm_assoc ..))
def act (a:Mat C A K):Plane m A → Plane m C:=(exists_act a).choose
@[simp] theorem act_span (a:Mat C A K) (F:Col m B) (x):
  act a (span F x)=span F ((Mat.mm a x)):=(exists_act a).choose_spec ..
section
variable (a a':Mat C A K) (p q:Plane m A)
@[simp] theorem act_one:act 1 p=p:=by induction p using induction; simp
@[simp] theorem act_zero:act (0:Mat C A K) p=⊥:=by induction p using induction; simp
@[simp] theorem act_act (b:Mat D C K):
  act b (act a p)=act ((Mat.mm b a)) p:=by induction p using induction; simp
@[simp] theorem act_bot:act (m:=m) a ⊥=⊥:=by
 rw [← span_zero (m.here 0),act_span,mm_zero,span_zero]
@[simp] theorem act_sup:act a (p⊔q)=act a p⊔act a q:=by
 induction p using induction; induction q using induction; simp [sup_span,mm_cols]
lemma act_mono:Monotone (act (m:=m) a):=by
 intro p q h
 rw [← sup_eq_right,← act_sup,sup_eq_right.mpr h]
lemma act_add:act (a+a') p≤act a p⊔act a' p:=by
 induction p using induction with
 | _ F x =>
   rw [act_span,act_span,act_span,sup_span]
   exact le_of (F.free_one.rows F.free_one) (by simp)
end
def base (m:Hub J K) (A:Shape J):Plane m A:=
 span (m.here A) 1
lemma act_base (a:Mat C A K):
  act a (base m A)=span (m.here A) a:=by simp [base]
lemma act_base_le (a:Mat C A K):
  act a (base m A)≤base m C ↔ m.OK a:=by
 rw [act_base,base,span_le]; simp [Hub.OK]
def sum (p:Plane m A) (q:Plane m B):Plane m (A+B):=
 act (inl A B K) p⊔act (inr A B K) q
lemma span_bidi (T) (s:F.Stack G T) (x:Mat A B K) (y:Mat D C K):
  span T (bidi x y)=(span F x).sum (span G y):=by
 rw [sum,act_span,act_span,← span_cols _ s]
 congr 1
 apply ext_cols <;> simp
lemma sum_span (F:Col m B) (G:Col m C) (x:Mat A B K) (y:Mat D C K):
  (span F x).sum (span G y)=span (F.sum G) (bidi x y):=
 (span_bidi _ (F.stack G) ..).symm
@[simp] theorem sum_base:
  (base m A).sum (base m B)=base m (A+B):=by
 unfold base; rw [← span_bidi _ (m.here_stack A B),bidi_one]
@[simp] theorem fst_sum (p:Plane m A) (q:Plane m B):
  act (fst A B K) (p.sum q)=p:=by simp [sum]
@[simp] theorem snd_sum (p:Plane m A) (q:Plane m B):
  act (snd A B K) (p.sum q)=q:=by simp [sum]
lemma le_sum (z:Plane m (A+B)) (p:Plane m A) (q:Plane m B):
  z≤p.sum q ↔ act (fst A B K) z≤p∧act (snd A B K) z≤q:=by
 refine ⟨fun h => ⟨(act_mono _ h).trans_eq (fst_sum ..),
  (act_mono _ h).trans_eq (snd_sum ..)⟩,fun h => ?_⟩
 refine le_trans ?_ (sup_le_sup (act_mono _ h.1) (act_mono _ h.2))
 rw [act_act,act_act]
 refine le_trans ?_ (act_add _ _ z)
 rw [sum_proj,act_one]
@[simp] theorem bidi_sum (p:Plane m A) (q:Plane m B) (a:Mat C A K) (b:Mat D B K):
  act (bidi a b) (p.sum q)=(act a p).sum (act b q):=by simp [sum]
section
def scale (r:J → K):Plane m A → Plane m A:=act (r•1)
def shift (v:ℝ):Plane m A → Plane m A:=scale (m.cash v)
variable (r r':J → K) (p q:Plane m A) (v w:ℝ)
@[simp] theorem scale_span (F:Col m B) (x:Mat A B K):
  scale r (span F x)=span F (r•x):=by simp [scale]
@[simp] theorem scale_one:scale 1 p=p:=by simp [scale]
lemma scale_scale:scale r (scale r' p)=scale (r*r') p:=by rw [scale,scale,act_act,smul_mm,one_mm,←mul_smul]; rfl
lemma scale_mono:Monotone (scale r:Plane m A → _):=act_mono _
@[simp] theorem act_smul (a:Mat B A K):
  act (r•a) p=scale r (act a p):=by simp only [scale,act_act,smul_mm,one_mm]
@[simp] theorem act_scale (a:Mat B A K):
  act a (scale r p)=scale r (act a p):=by simp only [scale,act_act,smul_mm,one_mm,mm_smul,mm_one]
lemma scale_small {r} (hr:m.Small r):scale r p≤p:=by
 induction p using induction with
 | _ F x =>
   rw [scale_span]
   exact le_of (F.free_one.smul hr) (by simp)
variable {r r' v w}
lemma scale_le {s t} (hr:m.Pays r s) (hr':m.Pays r' t) (h:s≤t):
  scale r p ≤ scale r' p := by
 have h1:=p.scale_small ((hr'.inv.mul hr).small (fun j => (add_le_add le_rfl (h j)).trans_eq (neg_add_cancel _)))
 have:=scale_mono r' h1
 rw [scale_scale,← mul_assoc,hr'.mul_inv,one_mul] at this
 exact this
lemma scale_eq_shift (hr:m.Pays r (fun _ => v)):scale r p=shift v p:=
 le_antisymm (p.scale_le hr (m.pays_cash _) le_rfl) (p.scale_le (m.pays_cash _) hr le_rfl)
theorem shift_le (h : v ≤ w) : shift v p ≤ shift w p :=
 p.scale_le (m.pays_cash _) (m.pays_cash _) (fun _ => h)
variable (v w)
@[simp] theorem shift_span (F:Col m B) (x:Mat A B K):
  shift v (span F x)=span F (m.cash v•x):=scale_span ..
@[simp] theorem shift_zero:shift 0 p=p:=(p.scale_eq_shift m.pays_one).symm.trans p.scale_one
@[simp] theorem shift_shift:shift v (shift w p)=shift (v+w) p:=by
 rw [shift,shift,scale_scale]; exact p.scale_eq_shift ((m.pays_cash v).mul (m.pays_cash w))
@[simp] theorem act_shift (a:Mat B A K):
  act a (shift v p)=shift v (act a p):=act_scale ..
@[simp] theorem act_neg (a:Mat B A K):act (-a) p=act a p:=by
 rw [← neg_one_smul (J → K) a,act_smul,scale_eq_shift _ (v:=0) m.pays_one.neg,shift_zero]
lemma shift_mono:Monotone (shift v:Plane m A → _):=scale_mono _
@[simp] theorem shift_sup:shift v (p⊔q)=shift v p⊔shift v q:=act_sup _ _ _
@[simp] theorem shift_sum (q:Plane m B):
  shift v (p.sum q)=(shift v p).sum (shift v q):=by simp [sum]
end
lemma span_add (F:Col m B) (x y:Mat A B K):
  span F (x+y) ≤ span F x ⊔ span F y := by
 rw [sup_span]
 exact le_of (F.free_one.rows F.free_one) (by simp)
lemma exists_ten:
  ∃ f:Plane m A → Plane m C → Plane m (A*C), ∀ {B D} (F:Col m B) x (G:Col m D) y,
   f (span F x) (span G y)=span (F.prod G) ((Mat.kron x y)):=
 exists_lift₂ _ (by
  intro B B' D D' F F' G G' x x' y y' hx hy
  obtain ⟨f,hf,rfl⟩:=span_le.mp hx
  obtain ⟨g,hg,rfl⟩:=span_le.mp hy
  exact le_of (hf.kron hg) (kron_mm ..))
def ten:Plane m A → Plane m B → Plane m (A*B):=exists_ten.choose
@[simp] theorem ten_span (F:Col m B) (x:Mat A B K)
  (G:Col m D) (y:Mat C D K):
  (span F x).ten (span G y)=span (F.prod G) ((Mat.kron x y)):=
 exists_ten.choose_spec ..
lemma ten_le {p p':Plane m A} {q q':Plane m C}
  (hp:p≤p') (hq:q≤q'):p.ten q≤p'.ten q':=by
 induction p using induction; induction p' using induction; induction q using induction; induction q' using induction
 obtain ⟨f,hf,rfl⟩:=span_le.mp hp
 obtain ⟨g,hg,rfl⟩:=span_le.mp hq
 rw [ten_span,ten_span]
 exact le_of (hf.kron hg) (kron_mm ..)
variable (p p':Plane m A) (q q':Plane m B)
@[simp] theorem ten_base:
  (base m A).ten (base m B)=base m (A*B):=by
 rw [base,base,ten_span,kron_one]
 exact (change_col (m.free_prod_here A B) _).symm
@[simp] theorem kron_ten (a:Mat C A K) (b:Mat D B K):
  act ((Mat.kron a b)) (p.ten q)=(act a p).ten (act b q):=by
 induction p using induction; induction q using induction; simp [kron_mm]
@[simp] theorem ten_shift (v):
  p.ten (shift v q)=shift v (p.ten q):=by
 induction p using induction; induction q using induction; simp
@[simp] theorem shift_ten (v):
  (shift v p).ten q=shift v (p.ten q):=by
 induction p using induction; induction q using induction; simp
lemma perm_col (e:Reindex B D) {y:Mat A D K}
  (h:H.Free F (e.mat K)) (eq:x=(Mat.mm y (e.mat K))):
  span F x=span H y:=
 eq_of h eq.symm h.tr (by simp [eq])
@[simp] theorem ten_assoc (r:Plane m C):
  act ((Reindex.assoc A B C).mat K) ((p.ten q).ten r)=p.ten (q.ten r):=by
 induction p using induction; induction q using induction; induction r using induction
 simp only [ten_span,act_span]
 exact perm_col _ (Col.free_assoc ..) (Reindex.assoc_nat ..)
@[simp] theorem ten_swap:
  act ((Reindex.swap A B).mat K) (p.ten q)=q.ten p:=by
 induction p using induction; induction q using induction
 simp only [ten_span,act_span]
 exact perm_col _ (Col.free_swap ..) (Reindex.swap_nat ..)
@[simp] theorem ten_unitL:
  act ((Reindex.unitL A).mat K) ((base m 1).ten p)=p:=by
 induction p using induction
 rw [base,ten_span,act_span]
 exact perm_col _ (Col.free_unitL ..) (Reindex.unitL_nat ..)
@[simp] theorem ten_unitR:
  act ((Reindex.unitR A).mat K) (p.ten (base m 1))=p:=by
 induction p using induction
 rw [base,ten_span,act_span]
 exact perm_col _ (Col.free_unitR ..) (Reindex.unitR_nat ..)
@[simp] theorem sup_ten:
  (p⊔p').ten q=p.ten q⊔p'.ten q:=by
 refine le_antisymm ?_ (sup_le (ten_le le_sup_left le_rfl) (ten_le le_sup_right le_rfl))
 induction p using induction; induction p' using induction; induction q using induction
 rename_i F x _ G y _ H z
 rw [sup_span,ten_span,ten_span,ten_span,cols_eq,add_kron]
 refine (span_add _ _ _).trans (sup_le_sup ?_ ?_)
 · exact le_of ((F.free_fst G).kron H.free_one) (by rw [kron_mm,mm_one])
 · exact le_of ((F.free_snd G).kron H.free_one) (by rw [kron_mm,mm_one])
@[simp] theorem ten_sup:
  p.ten (q⊔q')=p.ten q⊔p.ten q':=by
 rw [← ten_swap,sup_ten,act_sup,ten_swap,ten_swap]
end Plane
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
def tariff (n:J → ℕ) (d:ℝ):J → ℝ:=fun j => d*Real.log (n j)
lemma tariff_add (n:J → ℕ) (s t):
  tariff n (s+t)=tariff n s+tariff n t:=
 funext fun _ => add_mul ..
@[simp] theorem tariff_zero (n:J → ℕ):tariff n 0=0:=
 funext fun _ => zero_mul _
@[simp] theorem tariff_one (d):tariff (1:J → ℕ) d=0:=
 funext fun _ => by simp [tariff]
lemma tariff_mul {n l:J → ℕ} (hn : ∀ j,0<n j) (hl : ∀ j,0<l j) (d):
  tariff (n*l) d=tariff n d+tariff l d:=by
 funext j
 simp only [tariff,Pi.mul_apply,Nat.cast_mul,Pi.add_apply]
 rw [Real.log_mul (by exact_mod_cast (hn j).ne') (by exact_mod_cast (hl j).ne'),mul_add]
lemma weight_bound {d:ℝ} (hd:0≤d) (u:Ultrafilter J)
  {x y:J → WithBot ℝ} {s} (r)
  (h : ∀ j,x j≤y j + ↑(r j:ℝ)):
  weight u d (s+r) x≤weight u d s y:=by
 rw [← weight_add_real (x:=y) r,add_comm r s]
 exact weight_mono hd <| fun j => (h j).trans_eq (add_comm ..)
namespace Hub
variable (m)
lemma cost_wire (p q:Base) (j) (h:0<A.card j):
  (Deck.leg p A).cost (.leg q A) m.p 1 j = ↑(tariff A.card (dist p q) j):=by
 have:Nonempty (A j):=Fintype.card_pos_iff.mp h
 rw [Deck.cost]
 unfold Deck.tensor Deck.leg
 rw [Deck.pad_full,Mat.one_apply]
 unfold tariff
 rw [← m.real_dist j,Shape.card,← Nat.card_eq_fintype_card,← TF.wire]
 rfl
private def ray (p:Base) (t:ℝ):Base⊕Base → Base:=
 Sum.elim id (· + t•p)
private lemma convex (p:Base) (j) (x:Ten (Base⊕Base) K)
  {r:ℝ} (hr:0≤r) (h:r≤1) (t:ℝ):
  (m.p j).real (x.push (ray p (r*t))) ≤
   (1-r)*(m.p j).real (x.push (ray p 0))+r*(m.p j).real (x.push (ray p t)):=by
 apply (m.real_dist j).convex _ ⟨hr,h⟩
 rintro (q|q)
 · simp [ray,CAT.IsMix]
 · simp only [CAT.IsMix,ray,Sum.elim_inr,dist_add_left,zero_smul,
    dist_zero_left,mul_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
   refine ⟨le_rfl,?_⟩
   rw [dist_comm,dist_eq_norm,show t•p-r•t•p=(1-r)•t•p by simp [sub_smul],norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),norm_smul,Real.norm_eq_abs]
private lemma slope (f:ℝ → ℝ) (c b:ℝ)
  (bound : ∀ t:ℝ,0<t → f t≤b+t*c)
  (cvx : ∀ r:ℝ,0≤r → r≤1 → ∀ t,f (r*t)≤(1-r)*f 0+r*f t):
  f 1≤f 0+c:=by
 have h:Tendsto (fun r => f 0+c+r*(b-f 0)) (𝓝[>] 0) (𝓝 (f 0+c)):=by
  simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi _) tendsto_id).mul_const
   (b-f 0) |>.const_add (f 0+c):Tendsto _ (𝓝[>] (0:ℝ)) _)
 apply ge_of_tendsto h
 filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r ⟨hr,hr'⟩
 calc
  f 1≤(1-r)*f 0+r*f r⁻¹:=by
   simpa [hr.ne'] using cvx r hr.le hr' r⁻¹
  _≤(1-r)*f 0+r*(b+r⁻¹*c):=by gcongr; exact bound _ (by positivity)
  _=_:=by rw [mul_add,mul_inv_cancel_left₀ hr.ne']; ring
variable (F:Deck Base A) (G:Deck Base B)
private lemma coe_real (z:Mat A B K) (j) (hz:z j≠0):
  ↑((m.p j).real (F.tensor G z j))=F.cost G m.p z j:=by
 have h:F.cost G m.p z j≠⊥:=by simpa
 rw [Deck.cost,Ne,TF.eq_bot_iff,not_not] at h
 exact (m.p j).coe_real h
private lemma bridge (p:Base) (x:Mat A C K) (y:Mat C B K) (j) (h:0<C.card j):
  F.cost (G.atPos p) m.p ((Mat.mm x y)) j ≤
   (F.cost (.leg 0 C) m.p x j+(Deck.leg 0 C).cost G m.p y j)
    + ↑(tariff C.card ‖p‖ j):=by
 have h1:=F.cost_mm (.leg 0 C) (G.atPos p) m.p x y j
 have h2:=(Deck.leg 0 C).cost_mm (.leg p C) (G.atPos p) m.p 1 y j
 rw [Pi.add_apply,one_mm,m.cost_wire _ _ j h,dist_zero_left] at h2
 have e:=m.cost_atPos (F:=.leg 0 C) (G:=G) p y
 rw [Deck.atPos_leg,zero_add] at e
 rw [e,add_comm] at h2
 rw [add_assoc]
 exact h1.trans (add_le_add le_rfl h2)
private lemma ray_eq (p:Base) (z:Mat A B K) (j) (t):
  ((F.map Sum.inl).tensor (G.map Sum.inr) z j).push (ray p t)=F.tensor (G.atPos (t•p)) z j:=by
 rw [← Deck.tensor_map,Deck.map_map,Deck.map_map]
 rw [show (fun q => ray p t (.inl q))=id by rfl,Deck.map_id]
 rfl
lemma cost_move (p:Base) (x:Mat A C K) (y:Mat C B K) (j):
  F.cost (G.atPos p) m.p ((Mat.mm x y)) j≤F.cost G m.p ((Mat.mm x y)) j + ↑(tariff C.card ‖p‖ j):=by
 by_cases z:((Mat.mm x y)) j=0
 · rw [(F.cost_eq_bot _ _ _ _).mpr z]
   exact bot_le
 have hx:x j≠0:=fun g => z (by simp [g])
 have hy:y j≠0:=fun g => z (by simp [g])
 have hn:0<C.card j:=by
  rw [Shape.card,Fintype.card_pos_iff]
  contrapose! hx
  ext a c; exact isEmptyElim c
 let f (t:ℝ):=(m.p j).real (F.tensor (G.atPos (t•p)) ((Mat.mm x y)) j)
 let b:=(m.p j).real (F.tensor (.leg 0 C) x j)+(m.p j).real ((Deck.leg 0 C).tensor G y j)
 have hs:=slope f (tariff C.card ‖p‖ j) b ?_ ?_
 · rw [← m.coe_real _ _ _ _ z, ← m.coe_real _ _ _ _ z, ← WithBot.coe_add,WithBot.coe_le_coe]
   simpa [f] using hs
 · intro t ht
   rw [show t*tariff C.card ‖p‖ j=tariff C.card ‖t•p‖ j by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]; exact (mul_assoc ..).symm]
   unfold b f
   rw [← WithBot.coe_le_coe,WithBot.coe_add,WithBot.coe_add,m.coe_real _ _ _ _ z,
    m.coe_real _ _ _ _ hx,m.coe_real _ _ _ _ hy]
   exact m.bridge _ _ _ _ _ _ hn
 · intro r hr h t
   unfold f
   simp_rw [← ray_eq]
   exact m.convex p j _ hr h t
lemma w_move {d:ℝ} (hd:0<d) (p:Base) (x:Mat A C K) (y:Mat C B K) {n}:
  m.w d (n+tariff C.card ‖p‖) F (G.atPos p) ((Mat.mm x y)) ≤
   m.w d n F G ((Mat.mm x y)):=
 weight_bound hd.le _ _ (m.cost_move F G p x y)
end Hub
namespace Mat
def bend (x:Mat A (B*C) K):Mat (A*B) C K:=
 fun j => Matrix.of fun a c => x j a.1 (a.2,c)
omit [Field K] in
@[simp] theorem bend_apply (x:Mat A (B*C) K) (j a c):
  x.bend j a c=x j a.1 (a.2,c):=rfl
lemma bend_mm (x:Mat A (B*C) K) (y:Mat C D K):
  ((Mat.mm x ((Mat.kron (1:Mat B B K) y)))).bend=(Mat.mm x.bend y):=by
 apply Mat.ext; intro j a d
 simp only [bend_apply,mm_apply,Matrix.mul_apply]
 change ∑ i:B j×C j,_=_
 rw [Fintype.sum_prod_type]
 rw [Finset.sum_comm]
 simp [Matrix.one_apply]
end Mat
namespace Deck
variable {P:Type} (F:Deck P A) (G:Deck P B) (H:Deck P C)
lemma pad_bend (x:Mat A (B*C) K):
  (F.prod G).pad H x.bend=(F.pad (G.prod H) x).bend:=by
 apply Mat.ext; intro j a c
 rw [bend_apply]
 rcases a with ⟨a,b⟩
 by_cases h:(a∈Set.range (F.code j)∧b∈Set.range (G.code j))∧c∈Set.range (H.code j)
 · obtain ⟨⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,⟨c,rfl⟩⟩:=h
   exact ((F.prod G).pad_apply _ _ j (a,b) c).trans (F.pad_apply (G.prod H) x j a (b,c)).symm
 · trans 0
   · by_contra e
     obtain ⟨⟨i,hi⟩,hc⟩:=(F.prod G).pad_support H e
     exact h ⟨⟨⟨i.1,congrArg Prod.fst hi⟩,⟨i.2,congrArg Prod.snd hi⟩⟩,hc⟩
   · symm; by_contra e
     obtain ⟨ha,⟨i,hi⟩⟩:=F.pad_support _ e
     exact h ⟨⟨ha,⟨i.1,congrArg Prod.fst hi⟩⟩,⟨i.2,congrArg Prod.snd hi⟩⟩
lemma cost_bend (x:Mat A (B*C) K) (p:J → TF P K):
  (F.prod G).cost H p x.bend=F.cost (G.prod H) p x:=by
 funext j
 apply (p j).iso
 refine { toEquiv:=Equiv.prodAssoc .., agrees_iff:=and_assoc.symm,val_eq := ?_ }
 intro i
 unfold tensor; rw [pad_bend]; rfl
end Deck
namespace Hub
variable (m) (F:Deck Base A) (G:Deck Base B) (H:Deck Base C)
lemma w_bend (d n) (x:Mat A (B*C) K):
  m.w d n (F.prod G) H x.bend=m.w d n F (G.prod H) x:=by
 rw [Market.w,Deck.cost_bend]; rfl
lemma w_inlay {F G} (f : ∀ j,A j → C j) (hf:Deck.Inlay F H f)
  (I:Deck Base D) (g : ∀ j,B j → D j) (hg:Deck.Inlay G I g)
  (x:Mat A B K) {d n}:
  m.w d n H I ((Mat.mm (graph K f) ((Mat.mm x ((graph K g).tr)))))=m.w d n F G x:=by
 rw [Market.w,Deck.cost_inlay _ hf hg]; rfl
variable {F H} {d:ℝ} {n:J → ℝ}
lemma w_inlay_left {f} (hf:Deck.Inlay F H f) (x:Mat A B K):
  m.w d n H G ((Mat.mm (graph K f) x))=m.w d n F G x:=by
 rw [Market.w,Deck.cost_inlay_left _ hf]; rfl
lemma w_inlay_right {f} (hf:Deck.Inlay F H f) (x:Mat B A K):
  m.w d n G H ((Mat.mm x ((graph K f).tr)))=m.w d n G F x:=by
 rw [← m.w_tr,tr_mm,tr_tr,m.w_inlay_left _ hf,m.w_tr]
lemma w_reix_right (e:Reindex A C) (he:Deck.Inlay F H (fun j => e j))
  (x:Mat B A K):
  m.w d n G H ((Mat.mm x (e.symm.mat K)))=m.w d n G F x:=by
 rw [← Reindex.tr_mat]; exact m.w_inlay_right G he x
end Hub
namespace Hub
variable (m)
lemma here_inlay (A:Shape J):
  (m.here A).deck.Inlay (.leg 0 A) (fun _ x => x):=by intro j p a b; simp
lemma here_place_inlay (A:Shape J) (p:Base):
  ((m.here A).deck.atPos p).Inlay (.leg p A) (fun _ x => x):=by
 simpa [Deck.atPos] using (m.here_inlay A).map (· + p)
lemma w_wire (d) (p q:Base) (h : ∀ j,0<A.card j):
  m.w d (tariff A.card (dist p q)) (.leg p A) (.leg q A) 1=1:=by
 rw [Market.w,show (Deck.leg p A).cost (.leg q A) m.p 1=_ from
  funext (fun j => m.cost_wire p q j (h j)),weight_self]
lemma here_wire {d} (p:Base) (h : ∀ j,0<A.card j):
  m.w d (tariff A.card ‖p‖) (m.here A).deck ((m.here A).deck.atPos p) 1=1:=by
 rw [← m.w_inlay _ _ (m.here_inlay A) _ _ (m.here_place_inlay A p)]
 simpa using m.w_wire d 0 p h
end Hub
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat Filter Topology Mat
open scoped Classical ENNReal
variable {J K:Type} [Field K] {A B C D:Shape J} {m:Hub J K}
namespace Hub
variable (m)
lemma pair_edge (e:Axis) {d} (hd:0<d)
  (F:Col m A) (G:Col m B):
  m.Edge 0 (pos e d) F.deck (G.deck.atPos (pos e d)) d:=
 edge (by simp [hd.le]) F.near (G.near.atPos _)
end Hub
open Plane
lemma exists_rate (e:Axis) (n:J → ℕ) (d:ℝ):
  ∃ r:Plane m A → Plane m A → ℝ≥0∞,
   0<d → ∀ {B C} (F:Col m B) (G:Col m C) (x:Mat A B K) (y:Mat A C K),
    r (span F x) (span G y) =
    m.w d (tariff n d) F.deck (G.deck.atPos (pos e d)) (Mat.mm x.tr y):=by
 by_cases hd:0<d
 · rw [show (0:ℝ)<d ↔ True from iff_true_intro hd]
   simp only [true_implies]
   have h:=exists_lift₂ (A:=A) (C:=A)
    (m:=m) (fun F x G y => m.w d (tariff n d) F.deck (G.deck.atPos (pos e d)) (Mat.mm x.tr y)) ?_
   · obtain ⟨r,hr⟩:=h; exact ⟨r,fun _ _ _ _ => hr ..⟩
   intro B B' C C' F F' G G' x x' y y' hx hy
   obtain ⟨f,hf,rfl⟩:=span_le.mp hx
   obtain ⟨g,hg,rfl⟩:=span_le.mp hy
   rw [tr_mm,mm_assoc,← mm_assoc x'.tr]
   exact (hf.tr.raw.left hd _ _).trans ((hg.place _).right hd _ _)
 · exact ⟨fun _ _ => 0,fun h => (hd h).elim⟩
def rate (e:Axis) (n:J → ℕ) (d:ℝ):Plane m A → Plane m A → ℝ≥0∞ :=
 (exists_rate e n d).choose
variable {e:Axis} {n:J → ℕ} {d:ℝ}
lemma rate_span (hd:0<d) (F:Col m B) (G:Col m C)
  (x:Mat A B K) (y:Mat A C K):
  rate e n d (span F x) (span G y) =
   m.w d (tariff n d) F.deck (G.deck.atPos (pos e d)) ((Mat.mm x.tr y)):=
 (exists_rate e n d).choose_spec hd ..
lemma rate_rev (hd:0<d) (p q:Plane m A):
  rate (rev e) n d q p=rate e n d p q:=by
 induction p using Plane.induction; induction q using Plane.induction
 rw [rate_span hd,rate_span hd,pos_rev,← m.w_atPos (pos e d),Deck.atPos_atPos,neg_add_cancel,
   Deck.atPos_zero,← m.w_tr,tr_mm,tr_tr]
section
variable (hd:0<d)
include hd
lemma rate_act (p:Plane m A) (q:Plane m B) (a:Mat B A K):
  rate e n d (act a p) q=rate e n d p (act a.tr q):=by
 induction p using Plane.induction; induction q using Plane.induction; simp [rate_span hd]
lemma rate_shift (v) (p q:Plane m A):
  rate e n d (shift v p) q=fire d (↑v)*rate e n d p q:=by
 induction p using Plane.induction; induction q using Plane.induction; simp [rate_span hd,m.w_cash]
lemma rate_mono {p p' q q':Plane m A}
  (hp:p≤p') (hq:q≤q'):
  rate e n d p q≤rate e n d p' q':=by
 induction p using Plane.induction; induction p' using Plane.induction; induction q using Plane.induction; induction q' using Plane.induction
 rename_i x _ F' x' _ G y _ G' y'
 obtain ⟨f,hf,rfl⟩:=span_le.mp hp
 obtain ⟨g,hg,rfl⟩:=span_le.mp hq
 rw [rate_span hd,rate_span hd,tr_mm,mm_assoc,← mm_assoc x'.tr]
 exact (hf.tr.raw.left hd _ _).trans ((hg.place _).right hd _ _)
lemma rate_sum (p q:Plane m A) (p' q':Plane m B):
  rate e n d (p.sum p') (q.sum q')=rate e n d p q+rate e n d p' q':=by
 induction p using Plane.induction; induction q using Plane.induction; induction p' using Plane.induction; induction q' using Plane.induction
 rw [sum_span,sum_span,rate_span hd,rate_span hd,rate_span hd,tr_bidi,bidi_mm]
 exact (m.pair_edge e hd _ _).bidi hd (Col.stack _ _).raw ((Col.stack _ _).place _) ..
lemma rate_sup (p p' q:Plane m A):
  rate e n d (p⊔p') q≤rate e n d p q+rate e n d p' q:=by
 induction p using Plane.induction; induction p' using Plane.induction; induction q using Plane.induction
 rename_i F x _ G y _ H z
 rw [sup_span,rate_span hd,rate_span hd,rate_span hd,cols_eq,tr_add,
  tr_mm,tr_mm,tr_fst,tr_snd,add_mm,mm_assoc,mm_assoc]
 refine ((m.pair_edge e hd _ _).band.add_le hd ..).trans (add_le_add ?_ ?_)
 · exact (F.free_inl G).raw.left hd ..
 · exact (F.free_inr G).raw.left hd ..
lemma rate_ten {l:J → ℕ} (hn : ∀ j,0<n j) (hl : ∀ j,0<l j)
  {p q:Plane m A} {p' q':Plane m B}
  (h:rate e n d p q ≠ ∞) (h':rate e l d p' q' ≠ ∞):
  rate e (n*l) d (p.ten p') (q.ten q')=rate e n d p q*rate e l d p' q':=by
 induction p using Plane.induction; induction q using Plane.induction; induction p' using Plane.induction; induction q' using Plane.induction
 rw [rate_span hd] at h h'
 rw [ten_span,ten_span,rate_span hd,rate_span hd,rate_span hd,tr_kron,kron_mm,
  tariff_mul hn hl,Col.deck_prod,Col.deck_prod,Deck.atPos_prod]
 exact Market.w_kron h h'
lemma rate_sq {p q:Plane m A}
  (hp:rate e n (d/2) p (base m A) ≠ ∞)
  (hq:rate e n (d/2) (base m A) q ≠ ∞):
  rate e n d p q^2≤rate e n (d/2) p (base m A)*rate e n (d/2) (base m A) q:=by
 have h:=half_pos hd
 induction p using Plane.induction; induction q using Plane.induction
 rename_i F x _ G y
 rw [base,rate_span h,mm_one] at hp
 rw [base,rate_span h,tr_one,one_mm,← m.w_atPos (pos e (d/2)),Deck.atPos_atPos,
  ← pos_add,add_halves] at hq
 have k:=Market.w_mm h hp hq
 rw [← tariff_add,add_halves] at k
 rw [rate_span hd,base,rate_span h,rate_span h,mm_one,tr_one,one_mm,
  ← m.w_atPos (pos e (d/2)) y,Deck.atPos_atPos, ← pos_add,add_halves]
 rw [← m.w_rpow _ _ hd h] at k
 rw [show d/(d/2)=2 by field_simp,ENNReal.rpow_two] at k
 exact k
lemma rate_act' (p:Plane m A) (q:Plane m B) (a:Mat A B K):
  rate e n d p (act a q)=rate e n d (act a.tr p) q:=
 (rate_act hd p q a.tr).symm
lemma rate_triangle {i:Mat A B K} {j:Mat A C K}
  {p q:Plane m A} {u:Plane m B} {v:Plane m C}
  (h:act i u≤p) (g:act j v≤q) (zero:(Mat.mm i.tr j)=0):
  rate e n d u (act i.tr q)+rate e n d (act j.tr p) v≤rate e n d p q:=by
 suffices rate e n d p (act j v)+rate e n d (act i u) q ≤
   rate e n d (p⊔act i u) (act j v⊔q) by
  rw [sup_eq_right.mpr g,sup_eq_left.mpr h,rate_act hd,add_comm,rate_act' hd p] at this
  exact this
 clear h g
 induction p using Plane.induction; induction q using Plane.induction; induction u using Plane.induction; induction v using Plane.induction
 rename_i F x _ G y _ H z _ I w
 rw [act_span,act_span,sup_span,sup_span,rate_span hd,rate_span hd,rate_span hd,
  tr_cols,rows_mm,mm_cols,mm_cols]
 rw [show (Mat.mm (((Mat.mm i z)).tr) (Mat.mm j w))=0 by
  rw [tr_mm,mm_assoc,← mm_assoc i.tr,zero,zero_mm,mm_zero]]
 exact (m.pair_edge e hd _ _).block hd (F.stack H).raw ((I.stack G).place _) ..
lemma rate_increasing {p q p' q':Plane m A} (h:p'≤p) (g:q'≤q):
  rate e n d p' q+rate e n d p q'≤rate e n d p q+rate e n d p' q':=by
 let a:Mat (A+A) A K:=rows 1 1
 let b:Mat (A+A) A K:=rows 1 (-1)
 have hp:act a p'≤p.sum p':=by simpa [le_sum,a]
 have hq:act b q'≤q.sum q':=by simpa [le_sum,b]
 have ht:=rate_triangle (e:=e) (n:=n) hd hp hq (by simp [a,b])
 rw [rate_sum hd] at ht
 simpa [a,b,Plane.sum,h,g] using ht
lemma rate_cross (p q u v:Plane m A):
  rate e n d u q+rate e n d p v ≤
   rate e n d (p⊔u) (q⊔v)+rate e n d u v:=
 (add_le_add (rate_mono hd le_rfl le_sup_left) (rate_mono hd le_sup_left le_rfl)).trans
  (rate_increasing hd le_sup_right le_sup_right)
end
def Lot (J:Type):={n:J → ℕ // ∀ j,0<n j}
namespace Lot
instance:One (Lot J):=⟨⟨1,fun _ => Nat.one_pos⟩⟩
instance:Mul (Lot J):=
 ⟨fun g h => ⟨g.val*h.val,fun j => Nat.mul_pos (g.property j) (h.property j)⟩⟩
def Fits (g:Lot J) (A:Shape J):Prop:=
 ∃ n, ∀ j,A.card j≤n*g.val j
def Whole (g:Lot J) (A:Shape J):Prop:=
 ∃ n,0<n ∧ ∀ j,A.card j=n*g.val j
variable {g l:Lot J}
lemma fits {c} (h : ∀ j,A.card j=c*g.val j):g.Fits A:=
 ⟨c,fun j => (h j).le⟩
lemma Whole.fits (h:g.Whole A):g.Fits A:=h.elim fun _ h => Lot.fits h.2
lemma fits_zero (g:Lot J):g.Fits 0:=fits (c:=0) (by simp [Shape.card])
lemma Fits.add (ha:g.Fits A) (hb:g.Fits B):g.Fits (A+B):=by
 obtain ⟨n,ha⟩:=ha
 obtain ⟨r,hb⟩:=hb
 exact ⟨n+r,fun j => by rw [Shape.card_add,add_mul]; exact add_le_add (ha j) (hb j)⟩
lemma Fits.mul (ha:g.Fits A) (hb:l.Fits B):(g*l).Fits (A*B):=by
 obtain ⟨n,ha⟩:=ha
 obtain ⟨r,hb⟩:=hb
 refine ⟨n*r,fun j => ?_⟩
 rw [Shape.card_mul]
 exact (Nat.mul_le_mul (ha j) (hb j)).trans_eq (mul_mul_mul_comm ..)
lemma Fits.of_le (hb:g.Fits B) (h:A.card≤B.card):g.Fits A:=
 hb.elim fun n hb => ⟨n,fun j => (h j).trans (hb j)⟩
lemma Fits.left (h:g.Fits (A+B)):g.Fits A:=
 h.of_le fun _ => by rw [Shape.card_add]; exact Nat.le_add_right ..
lemma Fits.right (h:g.Fits (A+B)):g.Fits B:=
 h.of_le fun _ => by rw [Shape.card_add]; exact Nat.le_add_left ..
lemma Fits.pad (ha:g.Fits A) : ∃ B,g.Whole (A+B):=by
 obtain ⟨n,ha⟩:=ha
 refine ⟨grid (fun j => (n+1)*g.val j-A.card j),n+1,Nat.succ_pos _,fun j => ?_⟩
 rw [Shape.card_add,card_grid]
 exact Nat.add_sub_cancel' ((ha j).trans (Nat.mul_le_mul_right _ (Nat.le_succ n)))
def size (g:Lot J) (m:Hub J K) (A:Shape J):ℝ:=
 limUnder m.u (fun j => A.card j/(g.val j:ℝ))
lemma Fits.tendsto (ha:g.Fits A):
  Tendsto (fun j => A.card j/(g.val j:ℝ)) m.u (𝓝 (g.size m A)):=by
 obtain ⟨n,ha⟩:=ha
 let f j:=A.card j/(g.val j:ℝ)
 have h:Set.Icc (0:ℝ) n∈m.u.map f:=by
  change ∀ᶠ j in m.u,f j∈Set.Icc (0:ℝ) n
  exact Eventually.of_forall fun j =>
   ⟨by unfold f; positivity,(div_le_iff₀ (by exact_mod_cast g.property j)).mpr
    (by exact_mod_cast ha j)⟩
 obtain ⟨x,_,hx⟩:=isCompact_Icc.ultrafilter_le_nhds' _ h
 exact le_nhds_lim ⟨x,hx⟩
lemma Fits.nonneg (ha:g.Fits A):0≤g.size m A:=
 ge_of_tendsto' ha.tendsto fun _ => by positivity
lemma size_eq {c} (h : ∀ j,A.card j=c*g.val j):g.size m A=c:=
 tendsto_nhds_unique (fits h).tendsto (tendsto_const_nhds.congr fun j => by
  rw [h,Nat.cast_mul,mul_div_cancel_right₀ _ (by exact_mod_cast (g.property j).ne')])
@[simp] theorem size_zero (g:Lot J):g.size m 0=0:=by
 rw [size_eq (c:=0) (by simp [Shape.card]),Nat.cast_zero]
@[simp] theorem size_one:(1:Lot J).size m 1=1:=by
 rw [size_eq (c:=1),Nat.cast_one]
 intro j; simp only [Shape.card,Fintype.card_unique,one_mul]; rfl
lemma size_add (ha:g.Fits A) (hb:g.Fits B):
  g.size m (A+B)=g.size m A+g.size m B:=
 tendsto_nhds_unique (ha.add hb).tendsto ((ha.tendsto.add hb.tendsto).congr fun _ => by
  rw [Shape.card_add,Nat.cast_add,add_div])
lemma size_mul (ha:g.Fits A) (hb:l.Fits B):
  (g*l).size m (A*B)=g.size m A*l.size m B:=
 tendsto_nhds_unique (ha.mul hb).tendsto ((ha.tendsto.mul hb.tendsto).congr fun _ => by
  rw [Shape.card_mul,div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
  rfl)
end Lot
lemma Mat.zero_rows (h:A.card=0) (x:Mat A B K):x=0:=by
 apply Mat.ext; intro j a b
 exact ((Fintype.card_pos_iff.mpr ⟨a⟩).ne' (congrFun h j)).elim
lemma Plane.null (h:A.card=0) (p:Plane m A):p=⊥:=by
 induction p using Plane.induction; rename_i x; rw [zero_rows h x,span_zero]
variable {g:Lot J}
private def wire (m:Hub J K) (e:Axis) (A:Shape J) (d:ℝ):J → WithBot ℝ:=
 (Deck.leg 0 A).cost (.leg (pos e d) A) m.p 1
private lemma wire_tariff (hd:0<d) {j} (h:0<A.card j):
  wire m e A d j = ↑(tariff A.card d j):=by
 simpa [wire,abs_of_pos hd] using m.cost_wire 0 (pos e d) j h
private lemma cost_void (F:Deck Base B) (G:Deck Base C)
  (x:Mat B A K) (y:Mat A C K)
  {j} (h:A.card j=0):
  F.cost G m.p ((Mat.mm x y)) j=⊥:=by
 have:=Fintype.card_eq_zero_iff.mp h
 have hx:x j=0:=by ext b a; exact isEmptyElim a
 simp [hx]
private lemma wire_mass (e) (hd:0<d) (ha:g.Fits A):
  weight m.u d (tariff g.val d) (wire m e A d)=ENNReal.ofReal (g.size m A):=by
 refine tendsto_nhds_unique (weight_lim ..)
  ((ENNReal.tendsto_ofReal ha.tendsto).congr fun j => ?_)
 rcases Nat.eq_zero_or_pos (A.card j) with h|h
 · have z:wire m e A d j=⊥:=by
    rw [wire, ← one_mm 1]; exact cost_void _ _ _ _ h
   simp [z,h]
 · have hx:(0:ℝ)<A.card j:=by exact_mod_cast h
   have hy:(0:ℝ)<g.val j:=by exact_mod_cast g.property j
   rw [wire_tariff hd h, ← WithBot.coe_add,fire_coe,tariff,tariff, ← sub_eq_add_neg,
    ← mul_sub,mul_div_cancel_left₀ _ hd.ne',Real.exp_sub,Real.exp_log hx,Real.exp_log hy]
lemma rate_mass (hd:0<d) (ha:g.Fits A):
  rate e g.val d (base m A) (base m A)=ENNReal.ofReal (g.size m A):=by
 rw [base,rate_span hd,tr_one,one_mm,
  ← m.w_inlay _ _ (m.here_inlay A) _ _ (m.here_place_inlay A _)]
 simpa [Market.w,wire] using wire_mass (m:=m) e hd ha
lemma rate_size (hd:0<d) (ha:g.Fits A) (h:0<g.size m A) (p q:Plane m A):
  rate e g.val d p q=ENNReal.ofReal (g.size m A)*rate e A.card d p q:=by
 induction p using Plane.induction; induction q using Plane.induction
 rename_i F x _ G y
 rw [rate_span hd,rate_span hd,Market.w,Market.w, ← wire_mass e hd ha,
  ← weight_add_pos, ← weight_add_real (s:=tariff g.val d) (tariff A.card d), add_comm (tariff A.card d)]

 · congr 1
   funext j; rw [Pi.add_apply]
   rcases Nat.eq_zero_or_pos (A.card j) with hc|hc
   · rw [cost_void _ _ _ _ hc]; simp
   · rw [wire_tariff hd hc]
 · rw [wire_mass e hd ha]; positivity
 · rw [wire_mass e hd ha]; exact ENNReal.ofReal_ne_top
lemma rate_move {s t} (hs:0<s) (hst:s<t)
  {p q:Plane m A} (ha:g.Fits A) (h:rate e g.val s p q ≠ ∞):
  rate e g.val t p q ≤
   rate e g.val s p q^(s/t)*ENNReal.ofReal (g.size m A)^(1-s/t):=by
 have ht:=hs.trans hst
 have hd:=sub_pos.mpr hst
 induction p using Plane.induction; induction q using Plane.induction
 rename_i F x _ G y
 rw [rate_span hs,Market.w] at h
 rw [rate_span ht,rate_span hs,Market.w,Market.w, ← wire_mass e hd ha,
  show 1-s/t=(t-s)/t by field_simp,weight_rpow hs ht,weight_rpow hd ht,
  ← weight_add_finite, ← tariff_add,add_sub_cancel]
 · refine weight_mono ht.le fun j => ?_
   rw [Pi.add_apply]
   rcases Nat.eq_zero_or_pos (A.card j) with hc|hc
   · rw [cost_void _ _ _ _ hc]; exact bot_le
   rw [wire_tariff hd hc]
   have k:=m.cost_move F.deck (G.deck.atPos (pos e s)) (pos e (t-s)) x.tr y j
   rw [Deck.atPos_atPos, ← pos_add,add_sub_cancel,norm_pos_vec,abs_of_pos hd] at k
   exact k
 · rw [← weight_rpow hs ht]
   exact ENNReal.rpow_ne_top_of_nonneg (by positivity) h
 · rw [← weight_rpow hd ht,wire_mass e hd ha]
   exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
end CurveBSD.BSD.H.Row
end
namespace CurveBSD
open Finset Real Polynomial
namespace BSD.P2.Detection.Router
open Collision
variable {K:Type*} [Field K] {k b:ℕ}
def seed (l:ℕ) (i:Fin k):K[X]:=
 low k ((1+X)^l*X^i.val)
def divide (n l:ℕ) (y:K) (p:K[X]):K[X]:=
 solve n l (1+C (1+y)⁻¹*X) (C ((1+y)⁻¹^l)*p)
def lift (n l:ℕ) (y:K) (i:Fin k):=
 divide n l y (taylor y (seed l i))
abbrev Sq (k:ℕ) (K:Type*):=Matrix (Fin k) (Fin k) K
def reply (k l:ℕ) (y:K):Sq k K:=
 .of fun i j => (lift k l y i).coeff j
def slot (c:Fin b) (j:Fin k):=c.val*k+j.val
def branch (k l:ℕ) (x:K) (c:Fin b):Sq k K:=
 .of fun i j => (lift (b*k) l x i).coeff (slot c j)
def exitMat (k:ℕ) (z:K) (c:Fin b):Sq k K:=
 .of fun i j => (taylor z (X^(slot c i))).coeff j
def residue (k l b:ℕ) (x z:K):Sq k K:=
 reply k l (z+x) - ∑ c:Fin b,branch k l x c*exitMat k z c
variable {l n:ℕ} (v:Gauge K) {x y z:K} {t s:ℝ}
lemma slot_lt (c:Fin b) (i:Fin k):slot c i<b*k:=calc
 _<(c.val+1)*k:=by simp [slot,add_mul]
 _≤_:=Nat.mul_le_mul_right _ c.isLt
lemma slot_sum {M:Type*} [AddCommMonoid M] (f:ℕ → M) (b k:ℕ):
  ∑ i∈range (b*k),f i = ∑ c:Fin b, ∑ j:Fin k,f (slot c j):=by
 unfold slot
 rw [Fin.sum_univ_eq_sum_range (fun c => ∑ j:Fin k,f (c*k+j))]
 induction b with
 | zero => simp
 | succ b ih =>
   rw [sum_range_succ,Nat.succ_mul,sum_range_add,ih,
    Fin.sum_univ_eq_sum_range (fun j => f (b*k+j))]
@[simp] lemma reply_zero:reply k l (0:K)=1:=by
 ext i j
 simp [reply,lift,divide,seed,solve_low,solve_mul (g:=(1+X:K[X])) (by simp),
  coeff_X_pow,Matrix.one_apply,Fin.ext_iff,eq_comm]
lemma normalize (h:1+y≠0):
  C ((1+y)⁻¹^l)*taylor y ((1+X)^l)=(1+C (1+y)⁻¹*X)^l:=by
 rw [C_pow,taylor_pow,map_add,taylor_one,C_1,taylor_X,
  show 1+(X+C y)=C (1+y)+X by rw [map_add,map_one]; abel,
  ← mul_pow,mul_add,← map_mul,inv_mul_cancel₀ h,map_one]
lemma divide_mul (h:1+y≠0) (p:K[X]):
  divide n l y (taylor y ((1+X)^l)*p)=low n p:=by
 rw [divide, ← mul_assoc,normalize h,solve_mul (by simp)]
def err (n l:ℕ) (y:K) (i:Fin k):=
 taylor y (seed l i)-taylor y ((1+X)^l)*lift n l y i
lemma approx (h:1+y≠0) (i:Fin k):X^n∣err n l y i:=by
 let a:K:=(1+y)⁻¹^l
 have h':X^n∣C a*err n l y i:=by
  rw [err,mul_sub, ← mul_assoc,normalize h,← low_eq_low]
  exact (low_patched (g:=1+C (1+y)⁻¹*X) (by simp)).symm
 have:=dvd_mul_of_dvd_right h' (C a⁻¹)
 rwa [← mul_assoc, ← map_mul,inv_mul_cancel₀ (pow_ne_zero _ (inv_ne_zero h)),map_one,one_mul] at this
lemma divide_sub (p q:K[X]):
  divide n l y (p-q)=divide n l y p-divide n l y q:=by
 simp [divide,mul_sub,solve_sub]
lemma residue_entry (h:1+(z+x)≠0) (i j:Fin k):
  residue k l b x z i j =
   (divide k l (z+x) (taylor z (err (b*k) l x i))).coeff j:=by
 rw [err,map_sub,taylor_taylor,taylor_mul,taylor_taylor,divide_sub,divide_mul h,
  coeff_sub,coeff_low,ite_eq_left j.isLt,residue,Matrix.sub_apply]
 congr 1
 let p:=lift (b*k) l x i
 have hd:p.degree<(↑(b*k:ℕ):WithBot ℕ):=degree_solve
 change _=(taylor z p).coeff j
 rw [Matrix.sum_apply,← low_self hd,low,slot_sum,map_sum,finsetSum_coeff]
 refine sum_congr rfl fun c _ => ?_
 rw [Matrix.mul_apply,map_sum,finsetSum_coeff]
 refine sum_congr rfl fun r _ => ?_
 rw [← C_mul_X_pow_eq_monomial,taylor_mul,taylor_C,coeff_C_mul]; rfl
lemma seed_fit (i:Fin k):v.Fits (seed l i) (l*v.H):=by
 unfold seed
 simpa using (((v.one_fit.add v.X_fit).pow l).mul (v.X_fit.pow i.val)).low_bound (k:=k)
lemma exit_bound (hz:v.av z≤exp t) (ht:0≤t)
  (c:Fin b) (j i:Fin k):
  v.av (exitMat k z c i j)≤exp (b*k*(t+2*v.H)):=by
 have hd:(X^(slot c i):K[X]).natDegree≤b*k:=by simpa using (slot_lt c i).le
 simpa [exitMat] using ((v.X_fit.pow _).taylor_bound hd ht hz).coeff j
lemma y_bound (ht:v.av (1+y)=exp t):
  v.av y≤exp (t⁺+v.H):=by
 have h:=(((v.C_fit ht.le).mono (le_posPart t)).sub (v.one_fit.mono (posPart_nonneg t))).coeff 0
 simpa using h
section Finite
variable (hv:v.H=0)
include hv
lemma divide_fit (ht:v.av (1+y)=exp t) {p:K[X]} (hp:v.Fits (low n p) s):
  v.Fits (divide n l y p) (s-l*t+n*t⁻):=by
 have h:v.av ((1+y)⁻¹)≤exp (-t):=by rw [map_inv₀,ht,exp_neg]
 have h1:=v.C_fit h
 have h2:v.Fits (C (1+y)⁻¹*X) (t⁻):=(h1.mul v.X_fit).mono (by
  rw [add_zero]; exact le_posPart _)
 unfold divide
 rw [← solve_low, ← low_mul low_low,solve_low,C_pow]
 apply (Gauge.solve_fit (((h1.pow l).mul hp).low_bound)
  ((v.one_fit.mono (negPart_nonneg t)).add h2)
  (add_nonneg (negPart_nonneg t) v.H_nn)).mono
 exact le_of_eq (by rw [hv]; ring)
lemma translated (ht:v.av (1+y)=exp t) (i:Fin k):
  v.Fits (taylor y (seed l i)) (k*t⁺):=by
 simpa [hv] using ((seed_fit (l:=l) v i).taylor_bound natDegree_low
  (add_nonneg (posPart_nonneg t) v.H_nn) (y_bound v ht))
lemma lift_finite (ht:v.av (1+y)=exp t) (i:Fin k):
  v.Fits (lift n l y i) (k*t⁺ - l*t+n*t⁻):=
 divide_fit v hv ht (translated v hv ht i).low_bound
lemma err_fit (ht:v.av (1+x)=exp 0) (i:Fin k):
  v.Fits (err n l x i) 0:=by
 have h:v.Fits (taylor x ((1+X)^l)*lift n l x i) 0:=by
  rw [taylor_pow,map_add,taylor_X,taylor_one,add_left_comm,← map_add]
  simpa [hv] using (((v.X_fit.add (v.C_fit ht.le)).pow l).mul
   (lift_finite (l:=l) (n:=n) v hv ht i))
 have g:=translated (l:=l) v hv ht i
 simp at g
 simpa [err,hv] using g.sub h
lemma residue_bound (hs:0<s) (hx:v.av x≤exp (-s)) (hz:v.av z≤exp (-s)) (i j:Fin k):
  v.av (residue k l b x z i j)≤exp (-((b*k-k)*s)):=by
 have eq (y) (hy:v.av y≤exp (-s)):v.av (1+y)=exp 0:=by
  rw [(v.ultra hv).add_eq_left_of_lt v.av.map_neg,map_one,exp_zero]
  rw [map_one]; exact hy.trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos hs))
 have f:=eq (z+x) ((v.ultra hv z x).trans (max_le hz hx))
 rw [residue_entry (v.av.pos_iff.mp (f.symm ▸ exp_pos _))]
 have hx':1+x≠0:=v.av.pos_iff.mp ((eq x hx).symm ▸ exp_pos _)
 simpa [hv] using
  (divide_fit (l:=l) (n:=k) v hv f
   (v.close_low (err_fit (n:=b*k) (l:=l) v hv (eq _ hx) i)
    le_rfl (approx hx' i) hs.le hz)).coeff j
end Finite
section Infinite
variable (hv:v.H=1) (σ:K →+* ℂ) (hσ : ∀ x,v.av x = ‖σ x‖)
include hv hσ in
lemma seed_circle (i:Fin k) (ht:0≤t) {w:ℂ} (hw : ‖w‖ ≤ exp t):
  ‖((seed l i).map σ).eval w‖ ≤ exp (l+k*t):=by
 let p:=(seed l i).map σ
 have hd:p.natDegree≤k:=natDegree_map_le.trans natDegree_low
 rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),exp_add,exp_nat_mul]
 have h:=(seed_fit (l:=l) v i).total hv (range (k+1))
 rw [hv,mul_one] at h
 apply (norm_sum_le ..).trans
 refine (mul_le_mul_of_nonneg_right h (pow_nonneg (exp_pos t).le k)).trans' ?_
 rw [sum_mul]
 refine sum_le_sum fun j hj => ?_
 dsimp only [p]
 rw [norm_mul,norm_pow,coeff_map,hσ]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 exact (pow_le_pow_left₀ (by positivity) hw j).trans
  (pow_le_pow_right₀ (one_le_exp ht) (Nat.lt_succ_iff.mp (mem_range.mp hj)))
include hv hσ in
lemma lift_arch (ht:v.av (1+y)=exp t) (hb:2≤exp t) {j:ℕ} (hj:j<n)
  (i:Fin k):
  v.av ((lift n l y i).coeff j)≤exp (l+k*(t+1)-l*(t-1)):=by
 have nn:0≤t:=one_le_exp_iff.mp (by linarith only [hb])
 have h:=Polynomial.map_dvd σ (approx (l:=l) (n:=n)
  (v.av.pos_iff.mp (ht.symm ▸ exp_pos _)) i)
 rw [err,Polynomial.map_pow,map_X,Polynomial.map_sub,Polynomial.map_mul] at h
 rw [hσ,map_add,map_one] at ht
 have den (z:ℂ) (hz : ‖z‖ ≤ 1):
   exp (l*(t-1)) ≤ ‖((taylor y ((1+X)^l)).map σ).eval z‖ := by
  rw [exp_nat_mul,map_taylor,taylor_eval,Polynomial.map_pow,Polynomial.map_add,
   Polynomial.map_one,map_X,eval_pow,eval_add,eval_one,eval_X,norm_pow]
  apply pow_le_pow_left₀ (exp_pos _).le
  have h:=norm_sub_le (1+(z+σ y)) z
  rw [show 1+(z+σ y)-z=1+σ y by abel,ht] at h
  rw [exp_sub]
  exact (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) Gauge.two_exp).trans
   (by linarith only [h,hb,hz])
 rw [hσ,← coeff_map,← mul_one ‖_‖]
 nth_rw 1 [← one_pow j]
 apply cauchy_quotient zero_lt_one h (fun z hz =>
  norm_pos_iff.mp ((exp_pos _).trans_le (den z hz))) _ hj
 intro z hz
 rw [exp_sub]
 refine div_le_div₀ (exp_pos _).le ?_ (exp_pos _) (den z hz.le)
 rw [map_taylor,taylor_eval]
 apply seed_circle v hv σ hσ i (by positivity)
 have h:=norm_sub_le (1+σ y) 1
 rw [add_sub_cancel_left,ht,norm_one] at h
 apply (norm_add_le ..).trans
 rw [exp_add,hz]
 linarith only [h,hb,mul_le_mul_of_nonneg_left Gauge.two_exp (exp_pos t).le]
end Infinite
lemma lift_bound (ht:v.av (1+y)=exp t)
  (ha:v.H=1 → 2≤exp t ∧ ∃ σ:K →+* ℂ, ∀ x,v.av x = ‖σ x‖)
  {j:ℕ} (hj:j<n) (i:Fin k):
  v.av ((lift n l y i).coeff j)≤exp (k*t⁺ - l*t+n*t⁻+(k+2*l)*v.H):=by
 rcases v.cases with hv|hv
 · rw [hv,mul_zero,add_zero]
   exact (lift_finite v hv ht i).coeff j
 obtain ⟨hh,σ,hσ⟩:=ha hv
 have nn:0≤t:=one_le_exp_iff.mp (by linarith only [hh])
 rw [hv,posPart_eq_self.mpr nn,negPart_eq_zero.mpr nn]
 exact (lift_arch v hv σ hσ ht hh hj i).trans_eq (by ring_nf)
end BSD.P2.Detection.Router
end CurveBSD
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.H
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject
universe u
variable {A:Arith.{u}} {X Y Z:A.C}
lemma tensor_top_image (S:Subobject X) (Y:A.C):
  (Subobject.tensor S (⊤:Subobject Y))=imageSubobject (S.arrow ▷ Y):=
 Subobject.tensor_top S Y
lemma top_tensor_image (X:A.C) (T:Subobject Y):
  (Subobject.tensor (⊤:Subobject X) T)=imageSubobject (X ◁ T.arrow):=
 Subobject.top_tensor X T
private lemma image_map_arrow (F:A.C ⥤ A.C) [PreservesFiniteColimits F]
  (S:Subobject X):
  imageSubobject (F.map S.arrow)=kernelSubobject (F.map S.proj):=by
 have h:=(ShortComplex.exact_cokernel S.arrow).map_of_epi_of_preservesCokernel F
  (inferInstanceAs (Epi S.proj)) inferInstance
 exact (ShortComplex.exact_iff_image_eq_kernel _).mp h
lemma tensor_top_kernel (S:Subobject X) (Y:A.C):
  (Subobject.tensor S (⊤:Subobject Y))=kernelSubobject (S.proj ▷ Y):=
 (tensor_top_image _ _).trans (image_map_arrow (tensorRight Y) S)
lemma top_tensor_kernel (X:A.C) (T:Subobject Y):
  (Subobject.tensor (⊤:Subobject X) T)=kernelSubobject (X ◁ T.proj):=
 (top_tensor_image _ _).trans (image_map_arrow (tensorLeft X) T)
lemma kernel_tensor_proj (S:Subobject X) (T:Subobject Y):
  kernelSubobject (S.proj ⊗ₘ T.proj)=(Subobject.tensor S ⊤)⊔(Subobject.tensor ⊤ T):=by
 rw [tensorHom_def,Subobject.kernel_comp, ← top_tensor_kernel,tensor_top_kernel,
  ← Subobject.pull_push,Subobject.push_tensor_whiskerRight,Subobject.push_top,
  Subobject.image_eq_top_iff.mpr inferInstance]
variable {S:Subobject X} {T:Subobject Y}
lemma Saturated.tensor_top (hs:Saturated S) (Y:A.C) [Bundle Y]:
  Saturated ((Subobject.tensor S (⊤:Subobject Y))):=by
 have:=hs.bundle
 rw [tensor_top_kernel]
 exact saturated_kernel _
lemma Saturated.top_tensor (ht:Saturated T) (X:A.C) [Bundle X]:
  Saturated ((Subobject.tensor (⊤:Subobject X) T)):=by
 have:=ht.bundle
 rw [top_tensor_kernel]
 exact saturated_kernel _
lemma Saturated.sup_tensor (hs:Saturated S) (ht:Saturated T):
  Saturated ((Subobject.tensor S ⊤)⊔(Subobject.tensor ⊤ T)):=by
 have:=hs.bundle
 have:=ht.bundle
 rw [← kernel_tensor_proj]
 exact saturated_kernel _
lemma Saturated.pull_tensor_top (hs:Saturated S) (g:Y ⟶ Z) [Mono g]:
  ((Subobject.tensor S ⊤)).pull (X ◁ g)=(Subobject.tensor S ⊤):=by
 have:=hs.bundle
 rw [tensor_top_kernel, ← Subobject.kernel_comp, ← tensorHom_def',tensorHom_def,
   kernelSubobject_comp_mono,tensor_top_kernel]
lemma Saturated.tensor_eq_inf (hs:Saturated S) (T:Subobject Y):
  (Subobject.tensor S T)=(Subobject.tensor S ⊤)⊓(Subobject.tensor ⊤ T):=by
 rw [top_tensor_image,inf_comm, ← Subobject.push_pull,hs.pull_tensor_top,
  Subobject.push_tensor_whiskerLeft,Subobject.push_arrow_top]
lemma Saturated.tensor [Bundle X] [Bundle Y] (hs:Saturated S) (ht:Saturated T):
  Saturated ((Subobject.tensor S T)):=by
 rw [hs.tensor_eq_inf]
 exact (hs.tensor_top _).inf (ht.top_tensor _)
lemma subdeg_tensor_top (S:Subobject X) (Y:A.C) [Bundle Y]:
  subdeg ((Subobject.tensor S (⊤:Subobject Y)))=mass (S:A.C)*deg Y+subdeg S*mass Y:=by
 rw [tensor_top_image,imageSubobject_mono,subdeg_mk]
 exact deg_tensor_right _ _
lemma subdeg_top_tensor (X:A.C) [Bundle X] (T:Subobject Y):
  subdeg ((Subobject.tensor (⊤:Subobject X) T))=mass X*subdeg T+deg X*mass (T:A.C):=by
 rw [top_tensor_image,imageSubobject_mono,subdeg_mk]
 exact deg_tensor _ _
lemma subdeg_tensor [Bundle X] [Bundle Y] (S:Subobject X) (T:Subobject Y):
  subdeg ((Subobject.tensor S T))=mass (S:A.C)*subdeg T+subdeg S*mass (T:A.C):=by
 rw [Subobject.tensor_def,imageSubobject_mono,subdeg_mk]
 exact deg_tensor _ _
variable {U:Cut X} {V:Cut Y}
lemma Rational.sat_tensor_top (hu:Rational U) (Y:A.C) [Bundle Y]:
  sat ((tensorCut U (⊤:Cut Y)))=(Subobject.tensor (sat U) ⊤):=
 (hu.saturated.tensor_top _).sat_eq (by rw [liftCut_tensor,hu.liftCut_sat,liftCut_top])
lemma Rational.sat_top_tensor (hv:Rational V) (X:A.C) [Bundle X]:
  sat ((tensorCut (⊤:Cut X) V))=(Subobject.tensor ⊤ (sat V)):=
 (hv.saturated.top_tensor _).sat_eq (by rw [liftCut_tensor,hv.liftCut_sat,liftCut_top])
lemma Rational.sat_sup_tensor (hu:Rational U) (hv:Rational V):
  sat ((tensorCut U ⊤)⊔(tensorCut ⊤ V))=(Subobject.tensor (sat U) ⊤)⊔(Subobject.tensor ⊤ (sat V)):=
 (hu.saturated.sup_tensor hv.saturated).sat_eq (by
  rw [liftCut_sup,liftCut_tensor,liftCut_tensor,hu.liftCut_sat,hv.liftCut_sat,
   liftCut_top,liftCut_top])
lemma Rational.sat_tensor [Bundle X] [Bundle Y] (hu:Rational U) (hv:Rational V):
  sat ((tensorCut U V))=(Subobject.tensor (sat U) (sat V)):=
 (hu.saturated.tensor hv.saturated).sat_eq
  (by rw [liftCut_tensor,hu.liftCut_sat,hv.liftCut_sat])
lemma Rational.cutDeg_tensor_top (hu:Rational U) (Y:A.C) [Bundle Y]:
  cutDeg ((tensorCut U (⊤:Cut Y)))=size U*deg Y+cutDeg U*mass Y:=by
 rw [← subdeg_sat,hu.sat_tensor_top,subdeg_tensor_top,hu.mass_sat,subdeg_sat]
lemma Rational.cutDeg_top_tensor (hv:Rational V) (X:A.C) [Bundle X]:
  cutDeg ((tensorCut (⊤:Cut X) V))=mass X*cutDeg V+deg X*size V:=by
 rw [← subdeg_sat,hv.sat_top_tensor,subdeg_top_tensor,hv.mass_sat,subdeg_sat]
lemma Rational.cutDeg_tensor [Bundle X] [Bundle Y] (hu:Rational U) (hv:Rational V):
  cutDeg ((tensorCut U V))=size U*cutDeg V+cutDeg U*size V:=by
 rw [← subdeg_sat,hu.sat_tensor hv,subdeg_tensor,hu.mass_sat,hv.mass_sat,
  subdeg_sat,subdeg_sat]
lemma Rational.cutDeg_sup_tensor [Bundle X] [Bundle Y] (hu:Rational U)
  (hv:Rational V):
  cutDeg ((tensorCut U ⊤)⊔(tensorCut ⊤ V)) =
   cutDeg ((tensorCut U (⊤:Cut Y)))+cutDeg ((tensorCut (⊤:Cut X) V))-cutDeg ((tensorCut U V)):=by
 simp only [← subdeg_sat]
 rw [hu.sat_sup_tensor hv,hu.sat_tensor_top,hv.sat_top_tensor,hu.sat_tensor hv,
  hu.saturated.tensor_eq_inf (sat V)]
 exact eq_sub_of_add_eq (subdeg_modular _ _)
lemma Clear.tensor [Bundle X] [Bundle Y] (hu:Clear U) (hv:Clear V):
  Clear ((tensorCut U V)):=
 ⟨hu.rational.tensor hv.rational,by rw [hu.rational.cutDeg_tensor hv.rational,
  hu.cutDeg_zero,hv.cutDeg_zero,mul_zero,zero_mul,add_zero]⟩
end CurveBSD.BSD.P2.H
end
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open Real Filter Finset
namespace InRat
variable {x y:ℝ}
lemma one:InRat 1:=⟨1,by simp⟩
lemma natCast (n:ℕ):InRat n:=⟨n,by simp⟩
lemma ofNat (n:ℕ) [n.AtLeastTwo]:InRat ofNat(n):=natCast n
lemma neg (h:InRat x):InRat (-x):=by
 obtain ⟨q,rfl⟩:=h
 exact ⟨-q,by simp⟩
lemma add (h:InRat x) (k:InRat y):InRat (x+y):=by
 obtain ⟨q,rfl⟩:=h
 obtain ⟨p,rfl⟩:=k
 exact ⟨q+p,by simp⟩
lemma sub (h:InRat x) (k:InRat y):InRat (x-y):=by
 simpa only [sub_eq_add_neg] using h.add k.neg
lemma mul (h:InRat x) (k:InRat y):InRat (x*y):=by
 obtain ⟨q,rfl⟩:=h
 obtain ⟨p,rfl⟩:=k
 exact ⟨q*p,by simp⟩
lemma div (h:InRat x) (k:InRat y):InRat (x/y):=by
 obtain ⟨q,rfl⟩:=h
 obtain ⟨p,rfl⟩:=k
 exact ⟨q/p,by simp⟩
lemma pow (h:InRat x) (n:ℕ):InRat (x^n):=by
 obtain ⟨q,rfl⟩:=h
 exact ⟨q^n,by simp⟩
end InRat
namespace Round
variable {ι:Type} (r:Round ι)
lemma pitch_eq:r.pitch=(1-r.ε)*r.ε:=by unfold pitch ε; ring
lemma one_sub_pos:0<1-r.ε:=sub_pos.mpr r.ε_lt
lemma one_sub_le:1-r.ε≤1:=sub_le_self _ r.ε_pos.le
lemma pitch_pos:0<r.pitch:=r.pitch_eq.symm ▸ mul_pos r.one_sub_pos r.ε_pos
lemma spacing_pos:0<r.spacing:=div_pos r.pitch_pos (by exact_mod_cast r.M_pos)
lemma pitch_le:r.pitch≤r.ε:=by
 rw [r.pitch_eq]; exact mul_le_of_le_one_left r.ε_pos.le r.one_sub_le
lemma pitch_lo:r.ε/3≤r.pitch:=by
 rw [r.pitch_eq]
 nlinarith only [r.ε_le,r.ε_pos]
lemma spacing_le:r.spacing≤1/r.M:=
 div_le_div_of_nonneg_right (r.pitch_le.trans r.ε_lt.le) (by positivity)
lemma ε_mul:r.ε*r.k=1:=by
 have:(0:ℝ)<r.k:=by exact_mod_cast r.k_pos
 exact one_div_mul_cancel this.ne'
lemma pitch_mul:r.pitch*r.k=1-r.ε:=by
 rw [r.pitch_eq,mul_assoc,r.ε_mul,mul_one]
lemma spacing_mul:r.spacing*r.M=r.pitch:=
 div_mul_cancel₀ _ (by exact_mod_cast r.M_pos.ne')
lemma mid_bound (b) : |r.mid b| ≤ (1-r.ε)^2/2:=by
 have l:=mul_nonneg (show (0:ℝ)≤b by positivity) r.pitch_pos.le
 have h:=mul_le_mul_of_nonneg_right
  (show (b:ℝ)+1≤r.k by exact_mod_cast Nat.succ_le_of_lt b.isLt) r.pitch_pos.le
 unfold mid
 exact abs_le.mpr ⟨by linear_combination l-r.pitch_eq/2,
  by linear_combination h+r.pitch_mul-r.pitch_eq/2⟩
lemma mid_sub (b b'):r.mid b-r.mid b'=((b:ℝ)-b')*r.pitch:=by unfold mid; ring
lemma mid_sep {b b':r.Bin} (h:b<b'):r.pitch≤r.mid b'-r.mid b:=by
 rw [r.mid_sub]
 exact le_mul_of_one_le_left r.pitch_pos.le (by
  have:(b:ℝ)+1≤b':=by exact_mod_cast (show b.val+1≤b'.val from h)
  linarith only [this])
lemma center_sub (b c d):
  r.center b c-r.center b d=((c:ℝ)-d)*r.spacing:=by unfold center; ring
lemma center_dist (b c d):
  |r.center b c-r.center b d| = |(c:ℝ)-d| *r.spacing:=by
 rw [r.center_sub,abs_mul,abs_of_pos r.spacing_pos]
lemma center_in (b c) : |r.center b c-r.mid b| < r.pitch/2:=by
 have l:=mul_pos (show (0:ℝ)<c+1/2 by positivity) r.spacing_pos
 have h:=mul_lt_mul_of_pos_right
  (show (c:ℝ)+1/2<r.M by
   have:(c:ℝ)+1≤r.M:=by exact_mod_cast Nat.succ_le_of_lt c.isLt
   linarith only [this]) r.spacing_pos
 unfold center
 exact abs_lt.mpr ⟨by linear_combination l,
  by linear_combination h+r.spacing_mul⟩
lemma center_close (b c) : |r.center b c-r.mid b| ≤ r.ε/2:=
 (r.center_in b c).le.trans (by gcongr; exact r.pitch_le)
lemma center_bound (b c) : |r.center b c| ≤ (1-r.ε)/2:=by
 obtain ⟨a,a'⟩:=abs_le.mp (r.mid_bound b)
 obtain ⟨h,h'⟩:=abs_lt.mp (r.center_in b c)
 rw [abs_le]
 constructor <;> linarith only [a,a',h,h',r.pitch_eq]
lemma center_cover (b:r.Bin) {x:ℝ} (hx : |x-r.mid b| ≤ r.pitch/2):
  ∃ c, |x-r.center b c| ≤ r.spacing/2:=by
 let y:=(x-r.mid b+r.pitch/2)/r.spacing
 have y0:0≤y:=div_nonneg (by linarith only [(abs_le.mp hx).1]) r.spacing_pos.le
 have y1:y≤r.M:=by
  apply (div_le_iff₀ r.spacing_pos).mpr
  linarith only [(abs_le.mp hx).2,r.spacing_mul]
 let c:r.Cell:=⟨min ⌊y⌋₊ (r.M-1),by have:=r.M_pos; omega⟩
 have lo:(c:ℝ)≤y:=
  le_trans (by exact_mod_cast (min_le_left ⌊y⌋₊ (r.M-1))) (Nat.floor_le y0)
 have hi:y≤(c:ℝ)+1:=by
  change _≤((min ⌊y⌋₊ (r.M-1):ℕ):ℝ)+1
  rw [Nat.cast_min,Nat.cast_sub r.M_pos,Nat.cast_one, ← min_add_add_right]
  exact le_min (Nat.lt_floor_add_one y).le (by linarith only [y1])
 refine ⟨c,abs_le.mpr ?_⟩
 have l:=(le_div_iff₀ r.spacing_pos).mp lo
 have h:=(div_le_iff₀ r.spacing_pos).mp hi
 unfold center
 exact ⟨by linear_combination l,by linear_combination h⟩
lemma ε_rat:InRat r.ε := .div .one (.natCast _)
lemma scale_rat (x):InRat (r.scale x):=
 .pow (.natCast _) _
lemma pad_rat:InRat r.pad := .add (.natCast _) .one
lemma ratio_rat:InRat r.ratio := .add (.natCast _) .one
lemma depth_rat (i x):InRat (r.depth i x):=by
 cases i with
 | bot =>
   rw [r.depth_bot]
   exact .div (.mul (r.scale_rat x) r.pad_rat) (.mul (.pow (.natCast _) _) r.ratio_rat)
 | coe =>
   rw [r.depth_coe]
   exact .div (r.scale_rat x) (.natCast _)
lemma sweep_rat (x):InRat (r.sweep x):=by
 rw [r.sweep_def]
 exact .div (.mul (.mul (r.scale_rat x) r.pad_rat) r.ratio_rat) (.pow (.natCast _) _)
lemma pitch_rat:InRat r.pitch := .div (.sub .one r.ε_rat) (.natCast _)
lemma spacing_rat:InRat r.spacing := .div r.pitch_rat (.natCast _)
lemma mid_rat (b):InRat (r.mid b):=by
 rw [mid]
 exact .sub (.mul (.add (.natCast _) (.div .one (.ofNat _))) r.pitch_rat)
  (.div (.sub .one r.ε_rat) (.ofNat _))
lemma center_rat (b c):InRat (r.center b c):=by
 rw [center]
 exact .add (.sub (r.mid_rat b) (.div r.pitch_rat (.ofNat _)))
  (.mul (.add (.natCast _) (.div .one (.ofNat _))) r.spacing_rat)
lemma nominal_sep {a b:r.Band} (h:a<b):r.nominal a+1≤r.nominal b:=by
 have:(a:ℝ)+1≤b:=by exact_mod_cast (show a.val+1≤b.val from h)
 unfold nominal; linear_combination this
namespace Ok
variable [Fintype ι] {r} (hr:r.Ok) (s:Stage r)
include hr
lemma spacing_fine:r.spacing≤1/(s.T^2*r.L^12):=by
 refine r.spacing_le.trans ?_
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 apply one_div_le_one_div_of_le (by positivity)
 apply le_trans _ (hr.M_lo s)
 rw [mul_comm]
 exact mul_le_mul_of_nonneg_right
  (pow_le_pow_right₀ hr.one_le_L (by decide)) (sq_nonneg _)
omit [Fintype ι] hr in
private lemma pack_aux (r:Round ι) (d:ℝ) (hf:r.spacing≤d):
  ∃ S:Finset r.Cell,r.pitch/(2*d)≤S.card ∧
  ∀ b, ∀ c∈S, ∀ c'∈S,c≠c' → d ≤ |r.center b c-r.center b c'| := by
 have d0:=r.spacing_pos.trans_le hf
 have d2:0<2*d:=by positivity
 let n := ⌊r.pitch/(2*d)⌋₊
 let x (i:Fin (n+1)):=r.mid 0-r.pitch/2+i*(2*d)
 have hx i : |x i-r.mid 0| ≤ r.pitch/2:=by
  rw [abs_le]
  have lo := mul_nonneg (show (0:ℝ) ≤ i by positivity) d2.le
  have in':(i:ℝ)≤n:=by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hi:=(le_div_iff₀ d2).mp (in'.trans (Nat.floor_le (div_nonneg r.pitch_pos.le d2.le)))
  unfold x; constructor <;> linarith only [lo,hi]
 choose c hc using fun i ↦ r.center_cover 0 (hx i)
 have sep (i j) (h:i<j):d≤r.center 0 (c j)-r.center 0 (c i):=by
  have h₁:=(abs_le.mp (hc i)).1
  have h₂:=(abs_le.mp (hc j)).2
  unfold x at h₁ h₂
  have h':(i:ℝ)+1≤j:=by exact_mod_cast (show i.val+1≤j.val from h)
  linear_combination h₁+h₂+hf+(2*d)*h'
 have mono:StrictMono (fun i ↦ r.center 0 (c i)):=
  fun i j h ↦ sub_pos.mp (d0.trans_le (sep i j h))
 have cinj:Function.Injective c:=fun _ _ e ↦ mono.injective (congrArg _ e)
 refine ⟨univ.image c, ?_, ?_⟩
 · rw [card_image_of_injective _ cinj,card_univ,Fintype.card_fin,Nat.cast_add_one]
   exact (Nat.lt_floor_add_one _).le
 intro b _ hc₁ _ hc₂ hne
 obtain ⟨i,-,rfl⟩:=mem_image.mp hc₁
 obtain ⟨j,-,rfl⟩:=mem_image.mp hc₂
 rw [r.center_dist, ← r.center_dist 0]
 rcases lt_or_gt_of_ne (ne_of_apply_ne c hne) with h|h
 · rw [abs_sub_comm]; exact (sep i j h).trans (le_abs_self _)
 · exact (sep j i h).trans (le_abs_self _)
lemma pack : ∃ S:Finset r.Cell,s.T^2/(r.k*r.L^6)≤S.card ∧
  ∀ b, ∀ c∈S, ∀ c'∈S,c≠c' → r.L^4/s.T^2 ≤ |r.center b c-r.center b c'| := by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 have hf:r.spacing≤r.L^4/s.T^2:=by
  refine (hr.spacing_fine s).trans ?_
  have a:=hr.one_le_L
  refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
  have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
  simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a ⊢
  linear_combination 16*a
 obtain ⟨S,size,sep⟩:=pack_aux r _ hf
 refine ⟨S,le_trans ?_ size,sep⟩
 have:=r.pitch_pos
 have:(0:ℝ)<r.k:=by exact_mod_cast r.k_pos
 have a:=r.pitch_lo
 unfold ε at a
 have b:=hr.L_ge
 have c:=hr.two_le_L
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have a:=Real.log_le_log (by with_reducible_and_instances positivity) a
 have b:=Real.log_le_log (by with_reducible_and_instances positivity) b
 have c:=Real.log_le_log (by with_reducible_and_instances positivity) c
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at a b c ⊢
 linear_combination a+b+c
end Ok
end Round
end CurveBSD.BSD.H.Restrict
end
namespace CurveBSD
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
def seats (r:Round ι):=r.N^6
abbrev Chair (r:Round ι):=Σₗ _:r.Bin,Fin (seats r)
abbrev Entry (r:Round ι):=Fin (r.turns+1)×r.Bin×r.Bin
namespace Entry
variable (a:Entry r)
def time:=a.1.val
def fraction:ℝ:=((a.2.1:ℕ)+1:ℝ)/r.k
def bin:=a.2.2
def width:=r.sweep a.time
def mass (i:WithBot ι):ℝ:=
 a.fraction*r.depth i a.time *
  if i=⊥ then (1-r.ε)*a.width/r.W*r.tint else 1
def copies (i) := ⌊r.ε*(1-2*r.ε)/a.mass i⌋₊
def boost (i:WithBot ι) (t:ℕ):ℝ:=if t<a.copies i then 1 else 1/(r.N:ℝ)^10
def depth (i) (t:ℕ):=a.boost i t*(a.fraction*r.depth i a.time)
def p (i) (t):=a.boost i t*a.mass i
lemma time_le:a.time≤r.turns:=Nat.lt_succ_iff.mp a.1.2
lemma fraction_lo:r.ε≤a.fraction:=by
 rw [Round.ε,fraction]
 gcongr
 linarith
lemma fraction_pos:0<a.fraction:=r.ε_pos.trans_le a.fraction_lo
lemma fraction_hi:a.fraction≤1:=by
 rw [fraction,div_le_one (by exact_mod_cast r.k_pos)]
 exact_mod_cast a.2.1.2
lemma width_pos:0<a.width:=r.sweep_pos _
variable [Fintype ι] (hr:r.Ok) (i:WithBot ι)
include hr
lemma boost_spec (t):a.boost i t∈Set.Icc (1/(r.N:ℝ)^10) 1:=by
 have:1/(r.N:ℝ)^10≤1:=
  one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ hr.one_le_N) |>.trans (by norm_num)
 unfold boost
 split
 · exact ⟨this,le_rfl⟩
 · exact ⟨le_rfl,this⟩
lemma boost_pos (t):0<a.boost i t:=by
 have:=hr.N_pos
 exact (lt_of_lt_of_le (by positivity) (a.boost_spec hr i t).1)
lemma depth_pos (t):0<a.depth i t:=
 mul_pos (a.boost_pos hr i _) (mul_pos a.fraction_pos (r.depth_pos _ _))
lemma depth_le (t):a.depth i t≤r.depth i a.time:=by
 unfold depth
 have:=r.depth_pos i a.time
 exact (mul_le_of_le_one_left (mul_pos a.fraction_pos this).le (a.boost_spec hr i t).2).trans
  (mul_le_of_le_one_left this.le a.fraction_hi)
lemma mass_lo:1/(r.N:ℝ)^6≤a.mass i:=by
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
 have:0<(r.k:ℝ):=by exact_mod_cast r.k_pos
 have hf:=a.fraction_lo
 rw [Round.ε] at hf
 have he:1/r.L≤1-r.ε:=by
  linarith [one_div_le_one_div_of_le (by norm_num) hr.L_ge,r.ε_le]
 unfold mass width
 have:=r.one_sub_pos
 have:=a.fraction_pos
 have:=r.sweep_pos a.time
 have:=r.depth_pos i a.time
 have hl:=hr.k_L
 have hn:=hr.L_N
 have ho:=hr.one_le_L
 cases i with
 | bot =>
   rw [ite_eq_left rfl]
   have hd:=hr.depth_bot_lo a.time
   have hw:=hr.sweep_lo a.time
   have ht:=hr.tint_lo
   have hv:=hr.W_hi
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have hf:=Real.log_le_log (by with_reducible_and_instances positivity) hf
   have he:=Real.log_le_log (by with_reducible_and_instances positivity) he
   have hl:=Real.log_le_log (by with_reducible_and_instances positivity) hl
   have hn:=Real.log_le_log (by with_reducible_and_instances positivity) hn
   have ho:=Real.log_le_log (by with_reducible_and_instances positivity) ho
   have hd:=Real.log_le_log (by with_reducible_and_instances positivity) hd
   have hw:=Real.log_le_log (by with_reducible_and_instances positivity) hw
   have ht:=Real.log_le_log (by with_reducible_and_instances positivity) ht
   have hv:=Real.log_le_log (by with_reducible_and_instances positivity) hv
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at hf he hl hn ho hd hw ht hv ⊢
   linarith only [hf,he,hl,hn,ho,hd,hw,ht,hv]
 | coe i =>
   rw [ite_eq_right WithBot.coe_ne_bot]
   have hd:=hr.depth_coe_lo i a.time
   refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
   have hf:=Real.log_le_log (by with_reducible_and_instances positivity) hf
   have hl:=Real.log_le_log (by with_reducible_and_instances positivity) hl
   have hn:=Real.log_le_log (by with_reducible_and_instances positivity) hn
   have ho:=Real.log_le_log (by with_reducible_and_instances positivity) ho
   have hd:=Real.log_le_log (by with_reducible_and_instances positivity) hd
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at hf hl hn ho hd ⊢
   linarith only [hf,hl,hn,ho,hd]
lemma mass_pos:0<a.mass i:=by
 have:=hr.N_pos
 exact lt_of_lt_of_le (by positivity) (a.mass_lo hr i)
section
variable {s:Stage r}
omit [Fintype ι] hr in
lemma depth_sep (h:a.time<s.turn i):r.depth i a.time≤r.ε^2*s.depth i:=by
 have:=r.pad_pos
 have:=r.ratio_pos
 have:=r.den_pos
 unfold Stage.depth
 cases i with
 | bot =>
   rw [r.depth_bot,r.depth_bot, ← mul_div_assoc, ← mul_assoc]
   gcongr
   exact Round.Ok.scale_sep _ h
 | coe i =>
   rw [r.depth_coe,r.depth_coe, ← mul_div_assoc]
   gcongr
   exact Round.Ok.scale_sep _ h
omit [Fintype ι] hr in
lemma width_sep (h:a.time<s.turn ⊥):a.width≤r.ε^2*s.ℓ:=by
 have:=r.pad_pos
 have:=r.ratio_pos
 have:=r.den_pos
 rw [width,Stage.ℓ,r.sweep_def,r.sweep_def, ← mul_div_assoc,
  ← mul_assoc (r.ε^2), ← mul_assoc (r.ε^2)]
 gcongr
 exact Round.Ok.scale_sep _ h
omit [Fintype ι] hr in
lemma depth_bound (h : a.time ≤ s.turn i) : r.depth i a.time ≤ s.depth i := by
 rcases h.eq_or_lt with h|h
 · rw [h,Stage.depth]
 exact (a.depth_sep i h).trans (mul_le_of_le_one_left (s.depth_pos i).le
  (pow_le_one₀ r.ε_pos.le r.ε_lt.le))
omit [Fintype ι] hr in
lemma width_bound (h : a.time ≤ s.turn ⊥) : a.width ≤ s.ℓ := by
 rcases h.eq_or_lt with h|h
 · rw [width,h,Stage.ℓ]
 exact (a.width_sep h).trans (mul_le_of_le_one_left s.ℓ_pos.le
  (pow_le_one₀ r.ε_pos.le r.ε_lt.le))
lemma mass_bound (h : a.time ≤ s.turn i) : a.mass i ≤ s.v i := by
 have hf:=(mul_le_of_le_one_left (r.depth_pos i a.time).le a.fraction_hi).trans
  (a.depth_bound i h)
 unfold mass
 cases i with
 | coe i => rw [ite_eq_right WithBot.coe_ne_bot,mul_one]; exact hf
 | bot =>
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε⟩:=hr.positiveRound
   have:=a.width_pos
   have:=r.one_sub_pos
   have:=s.h_pos
   rw [ite_eq_left rfl,s.v_bot,mul_div_assoc s.h,mul_assoc s.h]
   gcongr
   · exact hf
   exact (mul_le_of_le_one_left a.width_pos.le r.one_sub_le).trans (a.width_bound h)
end
lemma mass_hi:a.mass i≤r.ε^2:=by
 have ht:0<r.turns:=NeZero.pos _
 let s:Stage r:=⟨fun _ ↦ ⟨r.turns-1,by omega⟩⟩
 have h : a.time ≤ s.turn i := by
  change a.time≤r.turns-1+1
  simpa [Nat.sub_add_cancel ht] using a.time_le
 exact (a.mass_bound hr i h).trans (hr.v_le s i)
lemma p_lo (t):1/(r.N:ℝ)^16≤a.p i t:=by
 rw [p,show 16=10+6 from rfl,pow_add, ← one_div_mul_one_div]
 exact mul_le_mul (a.boost_spec hr i t).1 (a.mass_lo hr i) (by positivity)
  (a.boost_pos hr i t).le
lemma p_pos (t):0<a.p i t:=
 mul_pos (a.boost_pos hr i t) (a.mass_pos hr i)
lemma copies_mass:
  (a.copies i:ℝ)*a.mass i∈Set.Icc (r.ε*(1-3*r.ε)) (r.ε*(1-2*r.ε)):=by
 have hp:=a.mass_pos hr i
 have h:=(div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (r.ε*(1-2*r.ε)/a.mass i))
 unfold copies
 constructor
 · linarith [a.mass_hi hr i]
 exact (le_div_iff₀ hp).mp (Nat.floor_le
  (div_nonneg (mul_nonneg r.ε_pos.le (by linarith [r.ε_le])) hp.le))
lemma copies_fit : a.copies i ≤ seats r := by
 have h:(a.copies i:ℝ)≤(r.N:ℝ)^6:=by
  apply le_of_mul_le_mul_right _ (a.mass_pos hr i)
  have h:=(div_le_iff₀' (pow_pos hr.N_pos _)).mp (a.mass_lo hr i)
  nlinarith [(a.copies_mass hr i).2,r.ε_pos.le,r.ε_le]
 unfold seats
 exact_mod_cast h
lemma copies_sum (c:ℝ):
  (∑ t:Fin (seats r),if t.val<a.copies i then c else 0)=(a.copies i:ℝ)*c:=by
 rw [← Finset.sum_range (f:=fun t ↦ if t<a.copies i then c else 0), ← sum_filter,
  show ((range (seats r)).filter fun t ↦ t<a.copies i)=range (a.copies i) by
   ext k; simp; exact fun h ↦ h.trans_le (a.copies_fit hr i)]
 simp
lemma p_budget:
  (∑ t:Fin (seats r),a.p i t)∈Set.Icc (r.ε*(1-3*r.ε)) (r.ε*(1-r.ε)):=by
 have hm:=a.copies_mass hr i
 rw [← a.copies_sum hr i] at hm
 constructor
 · refine hm.1.trans (sum_le_sum fun t _ ↦ ?_)
   split
   · rename_i h
     rw [p,boost,ite_eq_left h,one_mul]
   exact (a.p_pos hr i t).le
 calc
  _ ≤ ∑ t:Fin (seats r),
     ((if t.val<a.copies i then a.mass i else 0)+(1/(r.N:ℝ)^10)*a.mass i):=by
   have:=a.mass_pos hr i
   refine sum_le_sum fun t _ ↦ ?_
   rw [p,boost]
   split
   · rw [one_mul]
     exact le_add_of_nonneg_right (by positivity)
   · rw [zero_add]
  _≤_:=by
   rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, ← mul_assoc]
   have he:(seats r:ℝ)*(1/(r.N:ℝ)^10)≤1:=by
    rw [seats,Nat.cast_pow, ← mul_div_assoc,mul_one,
     div_le_one (pow_pos hr.N_pos _)]
    exact pow_le_pow_right₀ hr.one_le_N (by decide)
   have:=mul_le_of_le_one_left (a.mass_pos hr i).le he
   linarith [hm.2,a.mass_hi hr i]
omit [Fintype ι] hr in
lemma depth_rat (t):InRat (a.depth i t):=by
 have hf:InRat a.fraction:=
  .div (.add (.natCast _) .one) (.natCast _)
 apply InRat.mul _ (hf.mul (r.depth_rat i _))
 rw [boost]
 split
 · exact .one
 · exact .div .one (.pow (.natCast _) _)
end Entry
end BSD.H.Restrict.Geo
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.H.Restrict
open P2 SharedCat
open Filter Topology
variable {ι:Type}
def Stage.race [Fintype ι] {r:Round ι} (s:Stage r):Geo.Race (WithBot ι) where
 N:=r.N
 k:=r.k
 T:=s.T
 lam:=s.Λ
 K:=s.K
 spots:=r.M
 center:=r.center
namespace Round
def geoConstant (ι:Type):ℝ:=
 10000*(Nat.factorial (Nat.card ι+3):ℝ)^2
lemma geoConstant_pos (ι:Type):0<geoConstant ι:=by
 have hp:0<(Nat.card ι+3).factorial:=Nat.factorial_pos _
 unfold geoConstant
 positivity
def slack (r:Round ι):ℝ:=geoConstant ι*r.ε
lemma slack_pos (r:Round ι):0<r.slack:=
 mul_pos (geoConstant_pos _) r.ε_pos
lemma tendsto_slack {α:Type*} {l:Filter α} {r:α → Round ι}
  (hk:Tendsto (fun n => (r n).k) l atTop):
  Tendsto (fun n => (r n).slack) l (𝓝 0):=by
 have he:Tendsto (fun n => (r n).ε) l (𝓝 0):=
  tendsto_one_div_atTop_nhds_zero_nat.comp hk
 simpa [slack] using he.const_mul (geoConstant ι)
abbrev Certificate [LinearOrder ι] [Fintype ι]
  {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  (r:Round ι) (Accept:Stage r → Score X → Prop):=
 Geo.Certificate Stage.race Accept r.slack
end Round
end CurveBSD.BSD.H.Restrict
end
section
open Filter
namespace CurveBSD
open MeasureTheory ProbabilityTheory Filter Real Set
namespace BSD.H.Restrict
open Prob
namespace Prob
variable {C:Type*} [LinearOrder C]
def wins (c:C):Set (C → ℝ):=
 {x | (∀ j,x j≤x c)∧(∀ j<c,x j<x c)}
lemma wins_le {c:C} {x:C → ℝ} (h:x∈wins c) (j):x j≤x c:=h.1 j
lemma wins_unique {c d:C} {x:C → ℝ}
  (h:x∈wins c) (g:x∈wins d):c=d:=by
 rcases lt_trichotomy c d with h'|h'|h'
 · exact ((g.2 c h').not_ge (h.1 d)).elim
 · exact h'
 · exact ((h.2 d h').not_ge (g.1 c)).elim
lemma exists_wins [Fintype C] [Nonempty C] (x:C → ℝ):
  ∃ c,x∈wins c:=by
 obtain ⟨d,_,hd⟩:=Finset.exists_max_image Finset.univ x Finset.univ_nonempty
 let s:=Finset.univ.filter fun c => x d≤x c
 have ne:s.Nonempty:=⟨d,by simp [s]⟩
 have hc:x d≤x (s.min' ne):=(Finset.mem_filter.mp (s.min'_mem ne)).2
 refine ⟨s.min' ne,fun j => (hd j (Finset.mem_univ j)).trans hc, ?_⟩
 intro j hj
 exact lt_of_not_ge fun h =>
  hj.not_ge (s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hc.trans h⟩))
lemma measurable_wins [Finite C] (c:C):MeasurableSet (wins c):=by
 simp only [wins,Set.ofPred_and,Set.ofPred_forall]
 exact .inter
  (MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
  (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
   measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
end Prob
variable {ι:Type}
namespace Round
variable (r:Round ι)
def corr (c d:r.Cell):ℝ:=1 - |r.center 0 c-r.center 0 d|
lemma corr_self (c):r.corr c c=1:=by simp [corr]
lemma corr_def (b c d):r.corr c d=1 - |r.center b c-r.center b d| := by
 simp [corr,center_dist]
structure CenterLaw (P:Measure (r.Cell → ℝ)):Prop where
 gaussian:IsGaussian P
 mean : ∀ c,avg P (coord c)=0
 cov : ∀ c d,cvs P (coord c) (coord d)=r.corr c d
lemma CenterLaw.unique {r:Round ι} {P Q} (hP:r.CenterLaw P)
  (hQ:r.CenterLaw Q):P=Q:=by
 let:=hP.gaussian
 let:=hQ.gaussian
 exact gaussian_ext_coord
  (fun i => (hP.mean i).trans (hQ.mean i).symm)
  (fun i j => (hP.cov i j).trans (hQ.cov i j).symm)
end Round
variable {r:Round ι}
namespace Stage
variable [Fintype ι] (s:Stage r)
def hit (z:ℝ) (c:r.Cell):Set (r.Cell → ℝ):={x | s.cut z≤x c}
lemma mhit (z c):MeasurableSet (s.hit z c):=
 measurableSet_le measurable_const (measurable_pi_apply c)
open scoped Classical in
def ticket (c:r.Cell):ℝ:=
 if h : ∃ P,r.CenterLaw P then h.choose.real (s.hit 0 c∩wins c)
 else s.q
def purse:ℝ := ∑ c,s.ticket c
def prize:ℝ:=r.k*s.purse
def advance:ℝ:=s.prize * ∏ i,s.K i
lemma ticket_eq {P} (hP:r.CenterLaw P) (c):
  s.ticket c=P.real (s.hit 0 c∩wins c):=by
 have h : ∃ P,r.CenterLaw P:=⟨P,hP⟩
 rw [ticket,dite_eq_left h,h.choose_spec.unique hP]
lemma mass_eq {P:Measure (r.Cell → ℝ)} [IsFiniteMeasure P] (z):
  P.real (⋃ c,s.hit z c) = ∑ c,P.real (s.hit z c∩wins c):=by
 have:(⋃ c,s.hit z c) = ⋃ c,(s.hit z c∩wins c):=by
  ext x; simp only [mem_iUnion,mem_inter_iff]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨c,h⟩:=exists_wins x
    exact ⟨c,le_trans hd (wins_le h d),h⟩
  · rintro ⟨c,h,_⟩; exact ⟨c,h⟩
 rw [this]
 exact measureReal_iUnion_fintype (fun _ _ h => disjoint_left.mpr
   fun _ hx hy => h (wins_unique hx.2 hy.2))
  (fun c => (s.mhit z c).inter (measurable_wins c))
lemma purse_eq {P} (hP:r.CenterLaw P):
  s.purse=P.real (⋃ c,s.hit 0 c):=by
 let:=hP.gaussian
 simp [purse,s.ticket_eq hP,mass_eq]
end Stage
namespace Round.Ok
private lemma pdf (A):(gaussianReal 0 1).real A =
  ∫ x in A,gaussianPDFReal 0 1 x:=by
 rw [Measure.real,gaussianReal_apply_eq_integral _ one_ne_zero,
  ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
variable [Fintype ι] (hr:r.Ok) (s:Stage r)
include hr
lemma gaussian_hit (z):
  (gaussianReal 0 1).real (Ici (s.cut z)) ≤ s.q * exp (-z) := by
 have h:=hr.T_pos s
 have hn:=neg_lt_zero.mpr h
 rw [pdf,integral_Ici_eq_integral_Ioi]
 calc
  _ ≤ ∫ x in Ioi (s.cut z),exp (s.T^2/2)*exp (-s.T*x):=
   integral_mono (integrable_gaussianPDFReal _ _).restrict
    ((integrableOn_exp_mul_Ioi hn _).const_mul _) fun x => by
     rw [gaussianPDFReal, ←exp_add,sub_zero,NNReal.coe_one,mul_one,mul_one]
     have hs:(√(2*π))⁻¹≤1:=
      inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith only [two_le_pi]))
     refine (mul_le_of_le_one_left (exp_pos _).le hs).trans (exp_le_exp.mpr ?_)
     linarith only [sq_nonneg (s.T-x)]
  _=_:=by
   rw [integral_const_mul,integral_exp_mul_Ioi hn,Stage.q,neg_mul,hr.T_mul_cut,
    neg_div_neg_eq]
   refine PowerLog.log_inj (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity) ?_
   simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
   ring
private lemma gaussian_lower:
  s.q/100≤(gaussianReal 0 1).real (Ici (s.cut 0)):=by
 simp only [Stage.cut,zero_div,add_zero]
 have ht:=hr.T_pos s
 have h:0<1/s.T:=by positivity
 have he:s.T*(1/s.T)=1:=by field_simp
 let A:=Icc s.T (s.T+1/s.T)
 calc
  _ = ∫ _ in A,exp (-(s.T^2/2))/100:=by
   rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul, add_sub_cancel_left,Stage.q]

   ring
  _≤(gaussianReal 0 1).real A:=by
   rw [pdf]
   refine setIntegral_mono_on (integrableOn_const (by simp [A]))
    (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc ?_
   rintro x ⟨hx,hx'⟩
   rw [gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one,mul_one]
   have he':exp (-(s.T^2/2))≤exp 2*exp (-x^2/2):=by
    rw [←exp_add]; apply exp_le_exp.mpr
    have le:1/s.T≤1:=(div_le_one ht).mpr (hr.T_one s)
    nlinarith
   have hp : √(2*π)≤3:=
    (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [pi_le_four]⟩)
   have he2:exp 2≤10:=by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith only [exp_one_lt_d9,exp_pos 1]
   refine (div_le_div_of_nonneg_right he' (by norm_num)).trans ?_
   rw [mul_div_right_comm]
   gcongr
   rw [← one_div,div_le_div_iff₀ (by norm_num) (by positivity)]
   nlinarith only [exp_pos 2,hp,he2]
  _≤_:=measureReal_mono Icc_subset_Ici_self
omit hr in
private lemma mass_hit {P} (hP:r.CenterLaw P) (z c):
  P.real (s.hit z c)=(gaussianReal 0 1).real (Ici (s.cut z)):=by
 let:=hP.gaussian
 have h:=map_normal P (coord c)
 rw [hP.mean,hP.cov,corr_self,toNNReal_one] at h
 rw [← h,Measure.real,Measure.real,Measure.map_apply (coord c).continuous.measurable measurableSet_Ici]
 rfl
lemma ticket_le (c) : s.ticket c ≤ s.q := by
 rw [Stage.ticket]
 split
 case isTrue h =>
  let:=h.choose_spec.gaussian
  refine (measureReal_mono inter_subset_left).trans ?_
  rw [mass_hit s h.choose_spec]
  simpa using hr.gaussian_hit s 0
 exact le_rfl
lemma purse_le:s.purse≤r.M*s.q:=calc
 _ ≤ ∑ _:r.Cell,s.q:=Finset.sum_le_sum fun c _ => hr.ticket_le s c
 _=_:=by simp [Cell]
private lemma pair {P} (hP:r.CenterLaw P) (c d)
  (hp:r.L^4/s.T^2 ≤ |r.center 0 c-r.center 0 d|):
  P.real (s.hit 0 c∩s.hit 0 d)≤exp (-(s.T^2/2+r.L^4/4)):=by
 let:=hP.gaussian
 have ht:=hr.T_pos s
 let X:=(s.T/2)•(coord c+coord d)
 refine chernoff _ X ((s.mhit _ _).inter (s.mhit _ _)) ?_
 rintro x ⟨hx,hy⟩
 have h:s.T^2≤X x:=by
  change s.cut 0≤x c at hx
  change s.cut 0≤x d at hy
  simp only [Stage.cut,zero_div,add_zero] at hx hy
  change s.T^2 ≤ s.T/2*(x c + x d)
  nlinarith only [ht,hx,hy]
 suffices cg P X ≤ s.T^2/2 - r.L^4/4 from by linarith only [h,this]
 simp [cg,X,hP.mean,hP.cov,corr,abs_sub_comm (r.center 0 d) (r.center 0 c)]
 rw [div_le_iff₀ (by positivity)] at hp
 linarith only [hp]
private lemma small : r.M * exp (-(s.T^2/2 + r.L^4/4)) ≤ s.q/1000 := by
 have ht:=hr.T_pos s
 have hp:(0:ℝ)<r.M:=by exact_mod_cast r.M_pos
 rw [Stage.q]
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 have h2:10000≤r.L^2:=by nlinarith only [hr.hundred_le]
 have h4:10000*r.L^2≤r.L^4:=by
  simpa [← pow_add] using mul_le_mul_of_nonneg_right h2 (sq_nonneg r.L)
 linarith only [hr.M_log,hr.T_log s,h4,hr.steps,hr.cliff]
private lemma sparse {P} (hP:r.CenterLaw P) (S:Finset r.Cell)
  (hp : ∀ c∈S, ∀ d∈S,c≠d →
   r.L^4/s.T^2 ≤ |r.center 0 c-r.center 0 d|):
  S.card * (s.q/1000) ≤ s.purse := by
 let:=hP.gaussian
 let A:=s.hit 0
 let B c := ⋃ d∈S.erase c,A c∩A d
 have m c:MeasurableSet (B c):=
  .iUnion fun _ => .iUnion fun _ => (s.mhit _ _).inter (s.mhit _ _)
 have low (c) (hc:c∈S):s.q/1000≤P.real (A c \ B c):=by
  have e : P.real (B c) ≤ s.q/1000 := calc
   _ ≤ ∑ d∈S.erase c,P.real (A c∩A d):=measureReal_biUnion_finset_le ..
   _ ≤ ∑ _∈S.erase c,exp (-(s.T^2/2+r.L^4/4)):=
    Finset.sum_le_sum fun d hd => by
     obtain ⟨ne,hd⟩:=Finset.mem_erase.mp hd
     exact hr.pair s hP c d (hp c hc d hd ne.symm)
   _≤_:=by
    refine le_trans ?_ (hr.small s)
    rw [Finset.sum_const,nsmul_eq_mul]
    gcongr
    simpa [Cell] using Finset.card_le_univ (S.erase c)
  rw [measureReal_sdiff (iUnion₂_subset fun _ _ => inter_subset_left) (m c),mass_hit s hP]
  linarith only [e,hr.q_pos s,hr.gaussian_lower s]
 calc
  _ = ∑ _∈S,s.q/1000:=by simp
  _ ≤ ∑ c∈S,P.real (A c \ B c):=Finset.sum_le_sum low
  _≤_:=by
   rw [s.purse_eq hP, ← measureReal_biUnion_finset _
    (fun c _ => (s.mhit 0 c).diff (m c))]
   · exact measureReal_mono (iUnion₂_subset fun c _ => sdiff_subset.trans (subset_iUnion _ c))
   · intro c _ d hd ne
     exact disjoint_left.mpr fun x hx hy =>
      hx.2 (mem_iUnion₂.mpr ⟨d,Finset.mem_erase.mpr ⟨ne.symm,hd⟩,hx.1,hy.1⟩)
open Stage
lemma prize_lb : s.T^2 / (1000*r.L^6) * s.q ≤ s.prize := by
 obtain ⟨S,hs,hp⟩:=hr.pack s
 have:=hr.q_pos s
 have hk:(0:ℝ)<r.k:=by exact_mod_cast r.k_pos
 calc
  _=r.k*(s.T^2/(r.k*r.L^6)*(s.q/1000)):=by field_simp
  _≤r.k*(S.card*(s.q/1000)):=by gcongr
  _≤_:=by
   refine mul_le_mul_of_nonneg_left ?_ hk.le
   by_cases h : ∃ P,r.CenterLaw P
   · exact hr.sparse s h.choose_spec S (hp 0)
   simp [purse,ticket,h,Cell]
   gcongr
   · simpa [Cell] using Finset.card_le_univ S
   · linarith
lemma q_le_purse : s.q ≤ s.purse := by
 have:=hr.q_pos s
 have hk:(0:ℝ)<r.k:=by exact_mod_cast r.k_pos
 suffices (r.k:ℝ) ≤ s.T^2 / (1000*r.L^6) by
  apply le_of_mul_le_mul_left _ hk
  exact (mul_le_mul_of_nonneg_right this (hr.q_pos s).le).trans (hr.prize_lb s)
 refine hr.k_L.trans ?_
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat]
 linarith only [hr.steps,hr.climb s]
lemma purse_pos:0<s.purse:=(hr.q_pos s).trans_le (hr.q_le_purse s)
lemma prize_pos:0<s.prize:=
 mul_pos (by exact_mod_cast r.k_pos) (hr.purse_pos s)
lemma advance_pos:0<s.advance:=
 mul_pos (hr.prize_pos s) (Finset.prod_pos fun i _ => hr.K_pos s i)
lemma M_le_prize:r.M*s.q≤r.L^26*s.prize:=by
 have hp:(0:ℝ)<r.M:=by exact_mod_cast r.M_pos
 obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=hr.positiveStage s
 have:=hr.q_pos s
 have:=hr.prize_pos s
 have m:=hr.M_hi s
 have p:=hr.prize_lb s
 refine (Real.log_le_log_iff (by with_reducible_and_instances positivity) (by with_reducible_and_instances positivity)).mp ?_
 have m:=Real.log_le_log (by with_reducible_and_instances positivity) m
 have p:=Real.log_le_log (by with_reducible_and_instances positivity) p
 simp (failIfUnchanged:=false) (disch:=with_reducible_and_instances positivity) only [PowerLog.identities,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat] at m p ⊢
 linarith only [m,p,hr.steps]
end Round.Ok
end BSD.H.Restrict
end CurveBSD
end
section
namespace CurveBSD.BSD.P2.Pencil.Special
open scoped Classical
structure Air (v:AbsPlace) where
 nonarch : ¬ v.IsArch
 k:Type
 [field:Field k]
 red:Qbar → k
 zero:red 0=0
 one:red 1=1
 add {x y} (hx:v.abs x≤1) (hy:v.abs y≤1):red (x+y)=red x+red y
 mul {x y} (hx:v.abs x≤1) (hy:v.abs y≤1):red (x*y)=red x*red y
 vanishes {x} (hx:v.abs x≤1):red x=0 ↔ v.abs x<1
 onto (a:k) : ∃ x,v.abs x≤1∧red x=a
namespace Air
noncomputable instance projection2024L32p1:BsdAux.TypeOf (@field) := @field
variable {v:AbsPlace}
open IsLocalRing in
lemma exists_of (h : ¬ v.IsArch):Nonempty (Air v):=by
 let val:Valuation Qbar NNReal:={
  toFun x:=⟨v.abs x,v.abs.nonneg _⟩
  map_zero':=Subtype.ext (map_zero _)
  map_one':=Subtype.ext (map_one _)
  map_mul' _ _:=Subtype.ext (map_mul _ _ _)
  map_add_le_max' _ _:=AbsPlace.nonarch h _ _
 }
 let R:=val.valuationSubring
 let f:=residue R
 let g (x:Qbar):=if hx:x∈R then f ⟨x,hx⟩ else 0
 have eq (x:R):g x=f x:=dite_eq_left x.prop
 exact ⟨{
  nonarch:=h
  k:=ResidueField R
  red:=g
  zero:=(eq 0).trans (map_zero f)
  one:=(eq 1).trans (map_one f)
  add {x y} hx hy:=by
   rw [eq ⟨x,hx⟩,eq ⟨y,hy⟩, ← map_add]; exact eq (⟨x,hx⟩+⟨y,hy⟩)
  mul {x y} hx hy:=by
   rw [eq ⟨x,hx⟩,eq ⟨y,hy⟩, ← map_mul]; exact eq (⟨x,hx⟩*⟨y,hy⟩)
  vanishes {x} hx:=by
   rw [eq ⟨x,hx⟩,residue_eq_zero_iff]
   exact val.mem_maximalIdeal_iff _
  onto a:=by
   obtain ⟨x,hx⟩:=residue_surjective a
   exact ⟨x,x.prop,(eq x).trans hx⟩
 }⟩
variable (A:Air v) {x y:Qbar}
lemma unit (hx:v.abs x≤1):A.red x≠0 ↔ v.abs x=1:=by
 rw [Ne,A.vanishes hx,not_lt]
 exact ⟨hx.antisymm,fun h ↦ h.ge⟩
include A in
lemma ok_add (hx:v.abs x≤1) (hy:v.abs y≤1):v.abs (x+y)≤1:=
 (AbsPlace.nonarch A.nonarch x y).trans (max_le hx hy)
lemma ok_mul (hx:v.abs x≤1) (hy:v.abs y≤1):v.abs (x*y)≤1:=
 (map_mul v.abs _ _).trans_le (le_trans (mul_le_of_le_one_left (v.abs.nonneg _) hx) hy)
lemma pow (hx:v.abs x≤1) (n:ℕ):A.red (x^n)=(A.red x)^n:=by
 induction n with
 | zero => simp [A.one]
 | succ n ih =>
   have hp:v.abs (x^n)≤1:=by
    rw [map_pow]; exact pow_le_one₀ (v.abs.nonneg _) hx
   rw [pow_succ,A.mul hp hx,ih,pow_succ]
open Polynomial in
instance:Infinite A.k:=by
 refine ⟨fun h ↦ ?_⟩
 let:=Fintype.ofFinite A.k
 let n:=Fintype.card A.k
 have hlo:1<n:=Fintype.one_lt_card
 obtain ⟨x,hx⟩:=IsAlgClosed.exists_root (X^n-(X+C (1:Qbar))) (by
  rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
  · exact_mod_cast (by omega:n≠0)
  · rw [degree_X_add_C,degree_X_pow]; exact_mod_cast hlo)
 rw [IsRoot.def,eval_sub,eval_pow,eval_add,eval_X,eval_C,sub_eq_zero] at hx
 have ok:v.abs x≤1:=by
  by_contra! he
  have:=AbsPlace.nonarch A.nonarch x 1
  rw [← hx,map_pow,map_one,max_eq_left he.le] at this
  exact this.not_gt (by simpa using pow_lt_pow_right₀ he hlo)
 have e:=A.pow ok n
 rw [hx,A.add ok (map_one v.abs).le,A.one,
  show A.red x^n=A.red x from FiniteField.pow_card _] at e
 simp at e
variable {ι:Type*}
include A in
lemma ok_sum (s:Finset ι) (f:ι → Qbar) (hf : ∀ i,v.abs (f i)≤1):
  v.abs (∑ i∈s,f i)≤1:=
 Finset.sum_induction f (fun x ↦ v.abs x≤1) (fun _ _ ↦ A.ok_add) (by simp) (fun i _ ↦ hf i)
lemma sum (s:Finset ι) (f:ι → Qbar) (hf : ∀ i,v.abs (f i)≤1):
  A.red (∑ i∈s,f i) = ∑ i∈s,A.red (f i):=by
 induction s using Finset.induction with
 | empty => exact A.zero
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi,A.add (hf _) (A.ok_sum s f hf),ih,Finset.sum_insert hi]
open PowerSeries
def series (s:Qbar⟦X⟧):A.k⟦X⟧:=
 PowerSeries.mk (fun j ↦ A.red (coeff j s))
lemma cf (s:Qbar⟦X⟧) (j:ℕ):coeff j (A.series s)=A.red (coeff j s):=
 coeff_mk ..
variable {s t:Qbar⟦X⟧}
lemma series_mul (hs : ∀ i,v.abs (PowerSeries.coeff i s)≤1)
  (ht : ∀ i,v.abs (PowerSeries.coeff i t)≤1):
  A.series (s*t)=A.series s*A.series t:=by
 ext i
 simp only [A.cf,coeff_mul]
 rw [A.sum _ _ (fun _ ↦ ok_mul (hs _) (ht _))]
 exact Finset.sum_congr rfl (fun _ _ ↦ A.mul (hs _) (ht _))
def Int (v:AbsPlace) (x:ι → Qbar):Prop := ∀ i,v.abs (x i)≤1
def bar (x:ι → Qbar):ι → A.k:=fun i ↦ A.red (x i)
lemma bar_onto (z:ι → A.k) : ∃ x,Int v x∧A.bar x=z:=by
 choose x ok hx using fun i ↦ A.onto (z i)
 exact ⟨x,ok,funext hx⟩
lemma bar_add {x y:ι → Qbar} (hx:Int v x) (hy:Int v y):
  A.bar (x+y)=A.bar x+A.bar y:=funext fun i ↦ A.add (hx i) (hy i)
lemma bar_smul {x:ι → Qbar} (hx:Int v x) {a:Qbar} (ha:v.abs a≤1):
  A.bar (a•x)=A.red a•A.bar x:=funext fun i ↦ A.mul ha (hx i)
def fiber (V:Submodule Qbar (ι → Qbar)):Submodule A.k (ι → A.k) :=
 { carrier:={z | ∃ x∈V,Int v x∧A.bar x=z}
 , zero_mem':=⟨0,V.zero_mem,fun _ ↦ (map_zero v.abs).trans_le zero_le_one,funext fun _ ↦ A.zero⟩
 , add_mem':=by
    rintro _ _ ⟨x,hx,ix,rfl⟩ ⟨y,hy,iy,rfl⟩
    exact ⟨_,V.add_mem hx hy,fun i ↦ A.ok_add (ix i) (iy i),A.bar_add ix iy⟩
 , smul_mem':=by
    rintro c _ ⟨x,hx,ix,rfl⟩
    obtain ⟨a,ia,rfl⟩:=A.onto c
    exact ⟨_,V.smul_mem a hx,fun i ↦ ok_mul ia (ix i),A.bar_smul ix ia⟩ }
variable [Fintype ι]
private lemma pivot (V:Submodule Qbar (ι → Qbar)) (h:V≠⊥) (v:AbsPlace):
  ∃ x∈V,Int v x ∧ ∃ i,x i=1:=by
 obtain ⟨x,hx,ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h
 obtain ⟨j,hj⟩:=Function.ne_iff.mp ne
 obtain ⟨i,-,hi⟩:=Finset.exists_max_image Finset.univ (fun i ↦ v.abs (x i))
  ⟨j,Finset.mem_univ _⟩
 have pos:0<v.abs (x i):=(v.abs.pos hj).trans_le (hi j (Finset.mem_univ j))
 refine ⟨_,V.smul_mem (x i)⁻¹ hx,fun k ↦ ?_,i,inv_mul_cancel₀ ?_⟩
 · rw [Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,inv_mul_le_iff₀ pos,mul_one]
   exact hi k (Finset.mem_univ k)
 · exact fun he ↦ pos.ne' (by rw [he,map_zero])
open Module
lemma fiber_dim (V:Submodule Qbar (ι → Qbar)):
  finrank Qbar V≤finrank A.k (A.fiber V):=by
 induction hr:finrank Qbar V using Nat.strong_induction_on generalizing V with
 | _ r ih =>
   by_cases h:V=⊥
   · rw [← hr,h,finrank_bot]; exact Nat.zero_le _
   obtain ⟨x,hx,ix,i,he⟩:=pivot V h v
   let f:=(LinearMap.proj i).domRestrict V
   let W:=f.ker.map V.subtype
   have w (y:ι → Qbar) (hy:y∈W):y∈V∧y i=0:=by
    obtain ⟨z,hz,rfl⟩:=hy
    exact ⟨z.prop,LinearMap.mem_ker.mp hz⟩
   have lower:W<V:=lt_of_le_not_ge
    (fun y hy ↦ (w y hy).1) (fun le ↦ one_ne_zero (he.symm.trans (w x (le hx)).2))
   have lower':A.fiber W<A.fiber V:=by
    apply lt_of_le_not_ge
    · rintro _ ⟨y,hy,h⟩; exact ⟨y,lower.le hy,h⟩
    · intro le
      obtain ⟨y,hy,-,eq⟩:=le (show A.bar x∈A.fiber V from ⟨x,hx,ix,rfl⟩)
      have e:A.red (y i)=A.red (x i):=congrFun eq i
      rw [(w y hy).2,he,A.zero,A.one] at e
      exact zero_ne_one e
   have:=ih _ ((Submodule.finrank_lt_finrank_of_lt lower).trans_eq hr) W rfl
   have:=Submodule.finrank_lt_finrank_of_lt lower'
   have:=f.finrank_range_add_finrank_ker
   have:=Submodule.finrank_le f.range
   rw [finrank_self] at this
   have:finrank Qbar W=finrank Qbar f.ker:=V.finrank_map_subtype_eq _
   omega
end CurveBSD.BSD.P2.Pencil.Special.Air
end
end
