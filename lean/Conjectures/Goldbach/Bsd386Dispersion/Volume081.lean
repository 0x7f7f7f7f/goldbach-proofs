import Conjectures.Goldbach.Bsd386Dispersion.Volume070
import Conjectures.Goldbach.Bsd386Dispersion.Volume074
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2.Wild
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
variable {E:Type*} [CostSpace E]
private structure Hall (S:Scores E) where
 μ:Measure Sample
 prob:IsProbabilityMeasure μ
 read:Lp ℝ 1 μ →ₗᵢ[ℝ] E
 pos (f):read f⁺ = (read f)⁺
 mean (f):cost (read f) = ∫ ω,f ω ∂μ
 coin_mem (F w):S.coin F w∈range read
 score_mem (F g):S.D F g∈range read
private lemma hall (S:Scores E):Nonempty (Hall S):=by
 have:Fact ((1:ENNReal)≠⊤):=⟨ENNReal.one_ne_top⟩
 let dense (F:Level):=denseSeq (Lp ℝ 1 (gammaTotal F))
 let generators:(Σ F:Level,Place F⊕(ℕ×Bool)) → E
  | ⟨F, .inl w⟩ => S.coin F w
  | ⟨F, .inr (n,true)⟩ => (S.D F (dense F n))⁺
  | ⟨F, .inr (n,false)⟩ => (S.D F (dense F n))⁻
 obtain ⟨e,he⟩:=exists_surjective_nat (Σ F:Level,Place F⊕(ℕ×Bool))
 have nn : ∀ i,0≤generators i:=by
  rintro ⟨_,w|⟨n,_|_⟩⟩
  exact S.coin_nonneg ..
  exact negPart_nonneg _
  exact posPart_nonneg _
 have nz : ∃ i,generators (e i)≠0:=by
  let F:Level:=Classical.ofNonempty
  let w:Place F := .infinite Classical.ofNonempty
  obtain ⟨i,hi⟩:=he ⟨F,.inl w⟩
  use i
  rw [hi]
  intro (h:S.coin F w=0)
  exact (F.mass_pos w).ne' (by rw [← S.coin_cost,h,map_zero])
 obtain ⟨μ,r,hμ,hc,hp,hr⟩:=Kakutani.representation (fun i => nn (e i)) nz
 have hm (i):generators i∈r.range:=by
  obtain ⟨j,rfl⟩:=he i
  exact hr j
 refine ⟨μ,hμ,r,hp,hc,fun F w => hm ⟨F,.inl w⟩,fun F g => ?_⟩
 refine (denseRange_denseSeq _).induction_on g
  (r.isometry.isClosedEmbedding.isClosed_range.preimage (S.D F).continuous) ?_
 intro n
 rw [← posPart_sub_negPart (S.D F _)]
 exact r.range.sub_mem (hm ⟨F,.inr (n,true)⟩) (hm ⟨F,.inr (n,false)⟩)
namespace Hall
variable {S:Scores E} (H:Hall S)
private def pull (F:Level):Lp ℝ 1 (gammaTotal F) →L[ℝ] Lp ℝ 1 H.μ:=
 H.read.equivRange.symm.toLinearIsometry.toContinuousLinearMap.comp
  ((S.D F).codRestrict H.read.range (H.score_mem F))
private lemma read_pull (F f):H.read (H.pull F f)=S.D F f:=
 congrArg Subtype.val (H.read.equivRange.apply_symm_apply ⟨_,H.score_mem F f⟩)
private lemma nonneg {f} (h:0≤H.read f):0≤f:=
 posPart_eq_self.mp (H.read.injective (by rw [H.pos,posPart_eq_self.mpr h]))
private lemma mono (F):Monotone (H.pull F):=by
 intro f g h
 rw [← sub_nonneg]
 apply H.nonneg
 rw [map_sub,read_pull,read_pull]
 exact sub_nonneg.mpr (S.D_mono F h)
private def coin (F:Level) (w:Place F):Lp ℝ 1 H.μ:=(H.coin_mem F w).choose
private lemma read_coin (F w):H.read (H.coin F w)=S.coin F w:=(H.coin_mem F w).choose_spec
private lemma coin_nonneg (F w) : ∀ᵐ ω ∂H.μ,0≤H.coin F w ω:=by
 have h:0≤H.coin F w:=H.nonneg (by rw [read_coin]; exact S.coin_nonneg ..)
 filter_upwards [(Lp.coeFn_le _ _).mpr h,Lp.coeFn_zero ℝ 1 H.μ] with ω hω e
 exact e.symm.trans_le hω
private lemma coin_disjoint {F v w} (h:v≠w):
  ∀ᵐ ω ∂H.μ,H.coin F v ω⊓H.coin F w ω=0:=by
 have e:H.coin F v⊓H.coin F w=0:=by
  apply H.read.injective
  rw [inf_eq_sub_posPart_sub,map_sub,H.pos,map_sub,read_coin,read_coin,
   ← inf_eq_sub_posPart_sub,S.coin_disjoint h,map_zero]
 filter_upwards [Lp.coeFn_inf (H.coin F v) (H.coin F w),Lp.coeFn_zero ℝ 1 H.μ]
  with ω hω z
 rw [e,z] at hω
 exact hω.symm
private lemma sum {ι:Type*} (s:Finset ι) (g:ι → Lp ℝ 1 H.μ):
  ∀ᵐ ω ∂H.μ,(∑ i∈s,g i) ω = ∑ i∈s,g i ω:=by
 classical
 induction s using Finset.induction_on with
 | empty =>
   simp_rw [Finset.sum_empty]
   exact Lp.coeFn_zero ..
 | @insert i s hi ih =>
   simp_rw [Finset.sum_insert hi]
   filter_upwards [Lp.coeFn_add (g i) (∑ j∈s,g j),ih] with ω e hy
   rw [e,Pi.add_apply,hy]
private lemma coin_below {F L:Level} (h:F≤L) (w:Place F):
  ∀ᵐ ω ∂H.μ,H.coin F w ω = ∑ᶠ v∈{v | Level.below h v=w},H.coin L v ω:=by
 have fin:=Level.finite_below h w
 have e:H.coin F w = ∑ v∈fin.toFinset,H.coin L v:=by
  apply H.read.injective
  rw [map_sum]
  simp_rw [read_coin]
  rw [S.coin_below h,finsum_mem_eq_finite_toFinset_sum _ fin]
 simp_rw [finsum_mem_eq_finite_toFinset_sum _ fin,e]
 exact H.sum ..
private def Clean (ω:Sample):Prop:=
 (∀ F w,0≤H.coin F w ω) ∧
 (∀ F v w,v≠w → H.coin F v ω⊓H.coin F w ω=0) ∧
 (∀ (F L:Level) (h:F≤L) (w:Place F),
  H.coin F w ω = ∑ᶠ v∈{v | Level.below h v=w},H.coin L v ω)
private lemma clean : ∀ᵐ ω ∂H.μ,H.Clean ω:=by
 simp_rw [Clean,eventually_and,ae_all_iff]
 exact ⟨H.coin_nonneg,fun _ _ _ => H.coin_disjoint,fun _ _ => H.coin_below⟩
private lemma kernel (F:Level) : ∃ ξ:Kernel Sample F.Time,
  (∀ ω K,Good K → ξ ω K<⊤)∧(∀ ω,ξ ω {1}=0)∧ξ ∘ₘ H.μ=gammaTotal F ∧
  ∀ g (hg:Integrable g (gammaTotal F)),
   (H.pull F (hg.toL1 _):Sample → ℝ) =ᵐ[H.μ] (fun ω => ∫ x,g x ∂ξ ω):=by
 let s:=({1}:Set F.Time)ᶜ
 have ne:s.Nonempty:=⟨⟨1,1⟩,fun (e:(⟨1,1⟩:F.Time)=1) =>
  one_ne_zero (congrArg TimeType.t e)⟩
 obtain ⟨ξ,lf,full,avg,repr⟩:=Test.kernelOn isClosed_singleton.isOpen_compl ne
  (compl_mem_ae_iff.mpr (gammaTotal_one F))
  (fun K c h => gammaTotal_lt_top F c (fun h' => h h' rfl))
  (H.pull F) (H.mono F) (fun g => by rw [← H.mean,read_pull,S.D_cost])
 refine ⟨ξ,fun ω K h => lf ω K h.1 ?_,by simpa using full,avg,
  fun _ hg => repr _ _ hg.coeFn_toL1⟩
 rintro x hx (rfl:x=1)
 exact h.2 hx
end Hall
lemma Scores.construct_impl (S:Scores E):
  ∃ C:Casting,Nonempty (Record S C):=by
 classical
 obtain ⟨H⟩:=hall S
 choose ξ lf full avg repr using H.kernel
 obtain ⟨bad,hb,m,n⟩:=exists_measurable_superset_of_null (ae_iff.mp H.clean)
 have clean (ω) (h:ω∉bad):H.Clean ω:=by
  by_contra hc
  exact h (hb hc)
 let e (F:Level) (w:Place F) (ω:Sample):=
  if ω∈bad then 0 else H.coin F w ω
 have he (F w):(H.coin F w:Sample → ℝ) =ᵐ[H.μ] e F w:=by
  filter_upwards [compl_mem_ae_iff.mpr n] with ω hω
  exact (ite_eq_right hω).symm
 let C:Casting:=
  { P:=H.μ
    prob:=H.prob
    e:=e
    xi:=ξ
    e_nonneg:=by
     intro F w ω
     by_cases h:ω∈bad
     · simp [e,h]
     · simpa [e,h] using (clean ω h).1 F w
    e_measurable:=fun F w => Measurable.ite m measurable_const
     (Lp.stronglyMeasurable _).measurable
    e_integrable:=fun F w => (L1.integrable_coeFn _).congr (he F w)
    e_mean:=fun F w => by
     rw [← integral_congr_ae (he F w), ← H.mean,H.read_coin,S.coin_cost]
    e_disjoint:=by
     intro F v w hv ω
     by_cases h:ω∈bad
     · simp [e,h]
     · simpa [e,h] using (clean ω h).2.1 F v w hv
    e_below:=by
     intro F L le w ω
     by_cases h:ω∈bad
     · simp [e,h]
     · simpa [e,h] using (clean ω h).2.2 F L le w
    xi_finite:=fun {F} ω {I} => lf F ω I
    xi_one:=full
    mean:=avg }
 refine ⟨C,H.read,H.pos,H.mean,?_,?_⟩
 · intro F w
   refine Eq.trans ?_ (H.read_coin F w)
   exact congrArg H.read (Lp.ext ((C.e_integrable F w).coeFn_toL1.trans (he F w).symm))
 · intro F g hg
   refine Eq.trans ?_ (H.read_pull ..)
   exact congrArg H.read (Lp.ext ((C.integrable_xi hg).coeFn_toL1.trans (repr F g hg).symm))
end CurveBSD.BSD.P2.Wild
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open H2 Filter Filter CategoryTheory MonoidalCategory
open BSD.P2 (Level)
open Mat
variable {R:Rig} {F:Level}
lemma common_lead {s:Speed} {r} {M N:Family F r} (h:Eligible s M)
  (k:Eligible s N) : ∃ a t,0<t∧Lead s a M t∧Lead s a N t:=by
 obtain ⟨a,t,_,ht,ha⟩:=h.exists_lead
 obtain ⟨b,u,_,hu,hb⟩:=k.exists_lead
 refine ⟨a*b,t+u,add_pos ht hu,eventually_and.mp ?_⟩
 filter_upwards [ha,hb] with n ha hb
 have eq : ∃ k:ℕ,(a*b) n=2^k:=by
  obtain ⟨i,hi⟩:=ha.1
  obtain ⟨j,hj⟩:=hb.1
  exact ⟨i+j,by simp [hi,hj,pow_add]⟩
 refine ⟨⟨eq,?_⟩,⟨eq,?_⟩⟩
 all_goals
  intro v
  obtain ⟨al,am,ar⟩:=ha.2 v
  obtain ⟨bl,bm,br⟩:=hb.2 v
  rw [Pi.mul_apply,map_mul,radial_add]
  refine ⟨one_le_mul_of_one_le_of_one_le al bl,
   mul_le_mul am bm (by linarith) (radial_pos _ _).le, ?_⟩
 · exact fun i j => (ar i j).trans (le_mul_of_one_le_right (by linarith) bl)
 · exact fun i j => (br i j).trans (le_mul_of_one_le_left (by linarith) al)
structure Spine (R:Rig) where
 A:Rate → R
 B:Rate → R
 C:Rate → R
 bare (r):cnt (A r)=1
 double (r):SumFrame (A r) (A r) (B r)
 triple (r):SumFrame (B r) (A r) (C r)
 unit:A 1 ≅ 𝟙_ R.Ob
structure Row3 where
 a:ℤ
 b:ℤ
 c:ℤ
def Row3.val (p:Row3) {r} (M N:Family F r):=
 p.a•(-M)+p.b•(-N)+p.c•(1:Family F r)
def Entails (s:Speed) {r} (M N:Family F r) (p q:Row3) (L:Family F r):Prop:=
 ∀ᶠ n in s.u.toFilter,p.val M N n = -(L n*q.val M N n)
namespace Spine
variable (s:Spine R)
@[simp] lemma cnt_b (r):cnt (s.B r)=2:=by rw [(s.double r).cnt_eq,s.bare]
@[simp] lemma cnt_c (r):cnt (s.C r)=3:=by rw [(s.triple r).cnt_eq,s.bare,s.cnt_b]
def row (r) (p:Row3):s.C r ⟶ s.A r:=
 p.a•((s.triple r).fst ≫ (s.double r).fst) +
 p.b•((s.triple r).fst ≫ (s.double r).snd) +
 p.c•(s.triple r).snd
def rows (r) (p q:Row3):s.C r ⟶ s.B r:=
 (s.row r p ≫ (s.double r).inl)+(s.row r q ≫ (s.double r).inr)
def spacer (r):s.A r ⊗ s.A 1 ≅ s.A r:=
 whiskerLeftIso _ s.unit ≪≫ ρ_ _
def cylinder (r):s.A r ⊗ s.B 1 ≅ s.B r:=
 ((s.double 1).left _).mapIso (s.double r) (s.spacer r) (s.spacer r)
variable {R':Rig} (f:R.Ob ⥤ R'.Ob) [f.Additive] [f.Braided]
 (hf : ∀ A,cnt (f.obj A)=cnt A)
open Functor.Monoidal
abbrev map:Spine R' where
 A r:=f.obj (s.A r)
 B r:=f.obj (s.B r)
 C r:=f.obj (s.C r)
 bare r:=(hf _).trans (s.bare r)
 double r:=(s.double r).image f
 triple r:=(s.triple r).image f
 unit:=f.mapIso s.unit ≪≫ (εIso f).symm
lemma row_map (r) (p):
  (s.map f hf).row r p=f.map (s.row r p):=by
 simp only [row,f.map_zsmul,f.map_comp,f.map_add]; rfl
lemma rows_map (r) (p q):
  (s.map f hf).rows r p q=f.map (s.rows r p q):=by
 rw [rows,row_map,row_map,rows,f.map_add,f.map_comp,f.map_comp]
 rfl
lemma spacer_map (r):
  (s.map f hf).spacer r=μIso f _ _ ≪≫ f.mapIso (s.spacer r):=by
 ext
 simp [spacer,map]
lemma cylinder_map (r):
  (s.map f hf).cylinder r=μIso f _ _ ≪≫ f.mapIso (s.cylinder r):=by
 rw [cylinder,cylinder,spacer_map, ← SumFrame.image_mapIso,
  ← (s.double 1).left_μIso f (s.A r),SumFrame.mapIso_trans]
end Spine
structure Over {X:Raw R} {A B C:R} (s:SumFrame A B C)
  (b:ℝ) (z:X.pt C):Prop where
 inter:z⊓(BSD.H2.Raw.blk _ s (shift b 0) 0)=0
 union:z⊔(BSD.H2.Raw.blk _ s (shift b 0) 0)=shift b 0
 moment:dist 0 z^2=b*vol z
lemma Over.nonneg {X:Raw R} {A B C:R} {s:SumFrame A B C} {b:ℝ} {z:X.pt C}
  (h:Over s b z):0≤z:=h.inter ▸ inf_le_left
lemma Over.le {X:Raw R} {A B C:R} {s:SumFrame A B C} {b:ℝ} {z:X.pt C}
  (h : Over s b z) : z ≤ shift b 0 := h.union ▸ le_sup_left
structure Mark (vs:Set (FPlace F)) (S:HeightSystem (places F) R)
  (h : ∀ {a:R},S.gen.pt a → WithTop ℝ) (b:ℝ) extends Spine R where
 speed:Speed
 graph {r}:Family F r → S.gen.pt (B r)
 pair {r}:Family F r → Family F r → S.gen.pt (C r)
 over_graph {r} {M:Family F r}:Eligible speed M → Over (double r) b (graph M)
 over_pair {r} {M N:Family F r}:
  Eligible speed M → Eligible speed N → Over (triple r) b (pair M N)
 carry {r} {M N L:Family F r} {p q}:
  Eligible speed M → Eligible speed N → Eligible speed L →
  Entails speed M N p q L →
  Raw.Carry (pair M N) (toSpine.rows r p q) (graph L)
 scalar (r) {a}:Tag speed a →
  graph (times r a)=(BSD.H2.Device.act _ (toSpine.cylinder r) (((BSD.H2.Device.ten _ 0 (graph (times 1 a))))))
 calibration {v} (hv:v∈vs) {a t w}:
  Tag speed a → Mat.Deep speed a v w → 0<t → t<w →
  S.R v (CAT.scale t (graph (times 1 a)))=(BSD.H2.Raw.blk _ (double 1) 0 (shift (b*t) 0))
 price_graph {r} {M:Family F r} {a w}:
  Eligible speed M → 0<w → Lead speed a M w →
  h (graph M) ≤ ↑(b^2*w/2:ℝ)
 price_pair {r} {M N:Family F r} {a w}:
  Eligible speed M → Eligible speed N → 0<w →
  Lead speed a M w → Lead speed a N w →
  h (pair M N) ≤ ↑(b^2*w/3:ℝ)
def Markable (vs:Set (FPlace F)) (S:HeightSystem (places F) R)
  (h : ∀ {a:R},S.gen.pt a → WithTop ℝ):Prop:=
 ∀ ⦃b:ℝ⦄,0<b → Nonempty (Mark vs S h b)
section Raw
variable {A B C:R} {s:SumFrame A B C} {b:ℝ}
 {X:Raw R} {z:X.pt C}
lemma over_iff:Over s b z ↔
  z⊓(BSD.H2.Raw.blk _ s (shift b 0) 0)=0∧z⊔(BSD.H2.Raw.blk _ s (shift b 0) 0)=shift b 0 ∧
  dist 0 z^2=b*vol z:=
 ⟨fun h => ⟨h.inter,h.union,h.moment⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
lemma over_map {R':Rig} {Y:Raw R'} {f:R.Ob ⥤ R'.Ob} [f.Additive] [f.Braided]
  {c:ℝ} (e:X.Embedding Y f c):
  Over (s.image f) (c*b) (e.map z) ↔ Over s b z:=by
 rw [over_iff,over_iff,
  ← e.map_inj (z⊓_) 0, ← e.map_inj (z⊔_) _,
  ← mul_right_inj' (pow_ne_zero 2 e.pos.ne') (b:=dist 0 z^2)]
 simp only [e.map_zero,e.map_sup,e.map_inf,e.map_blk,e.map_shift,
  e.vol_map,e.norm_map,mul_pow]
 rw [show c*b*(c*vol z)=c^2*(b*vol z) by ring]
end Raw
variable {S:HeightSystem (places F) R} {vs:Set (FPlace F)}
 {h : ∀ {a:R},S.gen.pt a → WithTop ℝ} {b:ℝ}
lemma Mark.finite_graph (m:Mark vs S h b)
  {r} {M:Family F r} (hM:Eligible m.speed M):h (m.graph M)<⊤:=by
 obtain ⟨_,_,_,ht,ea⟩:=hM.exists_lead
 exact (m.price_graph hM ht ea).trans_lt (WithTop.coe_lt_top _)
lemma Mark.finite_pair (m:Mark vs S h b)
  {r} {M N:Family F r} (hM:Eligible m.speed M) (hN:Eligible m.speed N):
  h (m.pair M N)<⊤:=by
 obtain ⟨_,_,ht,ea,eb⟩:=common_lead hM hN
 exact (m.price_pair hM hN ht ea eb).trans_lt (WithTop.coe_lt_top _)
section Map
variable {R':Rig} {T:HeightSystem (places F) R'}
 {k : ∀ {a:R'},T.gen.pt a → WithTop ℝ}
 {c:ℝ} (e:S.Embedding T c)
 (cost : ∀ {A} (x:S.gen.pt A) (d:ℝ),h x ≤ ↑d →
  k (e.gen.map x) ≤ ↑(c^2*d:ℝ))
include cost
lemma Markable.map (hs:Markable vs S h):Markable vs T k:=by
 intro y hy
 obtain ⟨b,hb,rfl⟩ : ∃ b>(0:ℝ),y=c*b:=
  ⟨_,div_pos hy e.gen.pos,(mul_div_cancel₀ _ e.gen.pos.ne').symm⟩
 obtain ⟨m⟩:=hs hb
 exact ⟨{
  toSpine:=m.toSpine.map e.F e.cnt_obj
  speed:=m.speed
  graph M:=e.gen.map (m.graph M)
  pair M N:=e.gen.map (m.pair M N)
  over_graph hM:=(over_map _).mpr (m.over_graph hM)
  over_pair hM hN:=(over_map _).mpr (m.over_pair hM hN)
  carry hM hN hL ent:=by
   rw [Spine.rows_map]
   exact (m.carry hM hN hL ent).map _ _ e.gen.map_act e.gen.map_blk
  scalar r a:=by
   intro ha
   nth_rw 1 [m.scalar r ha]
   rw [e.gen.map_act,e.gen.map_ten,e.gen.map_zero,Spine.cylinder_map,Device.act_trans]
  calibration hv _ _ _ ha d p q:=by
   rw [← e.gen.map_scale, ← e.map_R,m.calibration hv ha d p q,mul_assoc]
   simp
  price_graph hM hp ea:=
   (cost _ _ (m.price_graph hM hp ea)).trans_eq (by congr 1; ring)
  price_pair hM hN hp ea eb:=
   (cost _ _ (m.price_pair hM hN hp ea eb)).trans_eq (by congr 1; ring)
 }⟩
end Map
lemma Markable.reflect {T:HeightSystem (places F) R} {k : ∀ {A},T.gen.pt A → WithTop ℝ}
  (g:S.gen.Embedding T.gen (𝟭 _) 1)
  (f : ∀ v,(S.loc v).Embedding (T.loc v) (𝟭 _) 1)
  (nat : ∀ {A} v (x:S.gen.pt A),(f v).map (S.R v x)=T.R v (g.map x))
  (cost : ∀ {A} (x:S.gen.pt A),h x≤k (g.map x))
  (cover : ∀ {A} (y:T.gen.pt A),k y<⊤ → ∃ x:S.gen.pt A,g.map x=y)
  (ht:Markable vs T k):Markable vs S h:=by
 classical
 have e {A} (y:T.gen.pt A) : ∃ x:S.gen.pt A,k y<⊤ → g.map x=y:=
  Classical.byCases (fun hy => (cover y hy).imp fun _ e _ => e)
   (fun hy => ⟨0,fun h => (hy h).elim⟩)
 choose r hr using @e
 intro b hb
 obtain ⟨m⟩:=ht hb
 have g_eq {a} {M:Family F a} (hM:Eligible m.speed M):
   g.map (r (m.graph M))=m.graph M:=hr _ (m.finite_graph hM)
 have p_eq {a} {M N:Family F a} (hM:Eligible m.speed M) (hN:Eligible m.speed N):
   g.map (r (m.pair M N))=m.pair M N:=hr _ (m.finite_pair hM hN)
 exact ⟨{
  toSpine:=m.toSpine
  speed:=m.speed
  graph M:=r (m.graph M)
  pair M N:=r (m.pair M N)
  over_graph hM:=by rw [← over_map g,g_eq hM,one_mul]; exact m.over_graph hM
  over_pair hM hN:=by rw [← over_map g,p_eq hM hN,one_mul]; exact m.over_pair hM hN
  carry hM hN hL ent:=by
   apply (Raw.carry_map_iff _ g.map g.map_act g.map_blk
    (fun _ _ _ => (g.map_inj _ _).mp)).mp
   rw [g_eq hL,p_eq hM hN]
   exact m.carry hM hN hL ent
  scalar r a ha:=by
   rw [← g.map_inj,g_eq (ha.times _),m.scalar r ha,g.map_act,g.map_ten,
    g.map_zero,g_eq ha]
   exact congrArg (T.gen.act (m.cylinder r))
    (T.gen.act_refl ((BSD.H2.Device.ten _ 0 (m.graph (times 1 a))))).symm
  calibration {v} hv _ _ _ ha d p q:=by
   rw [← (f v).map_inj,nat,g.map_scale,g_eq ha,
    (f v).map_blk,(f v).map_shift,(f v).map_zero,one_mul]
   exact m.calibration hv ha d p q
  price_graph hM ht ea:=(cost _).trans (by rw [g_eq hM]; exact m.price_graph hM ht ea)
  price_pair hM hN ht ea eb:=
   (cost _).trans (by rw [p_eq hM hN]; exact m.price_pair hM hN ht ea eb)
 }⟩
end CurveBSD.BSD.H.Sync
end
namespace CurveBSD
section
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
open MeasureTheory Chart
def tile (l u:WithBot ι → ℝ):Set (Ω ι):=
 {p | (∀ i,l i<p.2 i)∧p.2≤u}
lemma tile_eq (l u:WithBot ι → ℝ):
  tile l u=Set.univ ×ˢ (Set.univ.pi fun i ↦ Set.Ioc (l i) (u i)):=by
 ext p
 simp only [tile,Set.mem_ofPred,Set.mem_prod,Set.mem_univ,true_and,Set.mem_pi,
  Set.mem_Ioc,forall_const,forall_and]
 rfl
variable [Fintype ι]
lemma measurableSet_tile (l u:WithBot ι → ℝ):MeasurableSet (tile l u):=by
 rw [tile_eq]
 exact MeasurableSet.univ.prod (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc))
lemma tile_volume {l u:WithBot ι → ℝ} (hl:0≤l) (h:l≤u) (hu:u≤1):
  μ.real (tile l u) = ∏ i,(u i-l i):=by
 have sub:(Set.univ.pi fun i ↦ Set.Ioc (l i) (u i))⊆Set.Icc 0 1:=
  fun _ hp ↦ ⟨fun i ↦ (hl i).trans (hp i trivial).1.le,
   fun i ↦ (hp i trivial).2.trans (hu i)⟩
 rw [tile_eq,Measure.real,μ,Measure.prod_prod,Measure.restrict_apply_univ,
  Measure.restrict_apply' measurableSet_Icc,Set.inter_eq_self_of_subset_left sub,
  Real.volume_Ico,sub_zero,ENNReal.ofReal_one,one_mul,volume_pi_pi,ENNReal.toReal_prod]
 apply prod_congr rfl
 intro i _
 rw [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (h i))]
variable [LinearOrder ι] {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X]
 [LengthLattice X] {V:Venue r I X}
namespace Frame
variable {F:Frame I} (hF:F.Good V)
variable (C:Chart V.g r.W V.tint F.B)
def inside (F:Frame I):Set (Ω ι):={p | p.2≤F.hi}
def wall (F:Frame I):Set (Ω ι) := ⋃ i,{p | p.2≤F.edge i}
lemma measurableSet_wall (F:Frame I):MeasurableSet F.wall:=
 .iUnion fun _ ↦ measurableSet_Iic.preimage measurable_snd
include hF
lemma Good.wall:F.wall⊆F.inside:=
 Set.iUnion_subset (fun i _ h ↦ le_trans h (hF.edge_le i))
omit hF [Fintype ι] in
lemma diff (F:Frame I):F.inside \ F.wall=tile F.lo F.hi:=by
 ext p
 simp only [inside,wall,tile,Set.mem_sdiff,Set.mem_iUnion,Set.mem_ofPred]
 constructor
 · rintro ⟨hi,hw⟩
   refine ⟨fun i ↦ lt_of_not_ge (fun he ↦ hw ⟨i,fun j ↦ ?_⟩),hi⟩
   rw [edge]
   obtain rfl|ne:=eq_or_ne j i
   · rw [Function.update_self]; exact he
   · rw [Function.update_of_ne ne]; exact hi _
 · rintro ⟨hl,hi⟩
   refine ⟨hi, ?_⟩
   rintro ⟨i,h⟩
   have:=h i
   rw [edge,Function.update_self] at this
   exact (hl i).not_ge this
lemma Good.R_inside (h:F.P=C.P):
  C.R (F.roof V) F.inside:=by
 rw [roof,h]
 exact C.R_here hF.high
lemma Good.R_wall (h:F.P=C.P):
  C.R (F.rim V) F.wall:=
 Chart.R.iSup fun i ↦ by
  rw [lower,h]
  exact C.R_here (hF.edge i)
variable [CompleteSpace X]
lemma Good.volume:
  size (F.roof V)-size (F.rim V)=F.vol V:=by
 let c:=Chart.plain V.good hF.usable V.tint F.P
 rw [(hF.R_inside c rfl).size_eq,(hF.R_wall c rfl).size_eq, ← mul_sub,
  ← measureReal_sdiff hF.wall F.measurableSet_wall,diff,
  tile_volume hF.nonneg hF.le hF.one]
 rfl
lemma Good.exchange (P:I.Pattern) {y:WithBot ι → ℝ} (hy:Cube y) (hb:F.hi ⊥≤y ⊥)
  (he : ∀ i:ι,
   (F.P i=P i∧F.hi i≤y i) ∨
   ((∀ c∈V.tint,F.P i c≠P i c)∧1-F.lo i≤y i)):
  F.roof V≤F.rim V⊔V.g.jacket V.tint F.B P y:=by
 have make (i:ι):
   ∃ d:Bool, ∃ q:I.Paint i,
    (∀ c∈V.tint,F.P i c≠q c) ∧
    P i=(bif d then q else F.P i) ∧
    (bif d then 1-F.lo i else F.hi i)≤y i:=by
  rcases he i with ⟨e,h⟩ | ⟨e,h⟩
  · exact ⟨false,fun c ↦ (exists_ne (F.P i c)).choose,
     fun c _ ↦ (exists_ne (F.P i c)).choose_spec.symm,e.symm,h⟩
  · exact ⟨true,P i,e,rfl,h⟩
 choose d q sep eq bound using make
 let c:Chart V.g r.W V.tint F.B:=
  ⟨V.good,hF.usable,F.P,q,fun k hk i ↦ sep i k hk⟩
 rw [show P=c.paint d from funext eq]
 apply (hF.R_inside c rfl).le ((hF.R_wall c rfl).sup (c.R_jacket le_rfl d hy))
 filter_upwards [ae_band F.B] with p band hp
 by_cases hw:p∈F.wall
 · exact Or.inl hw
 have ht:p∈tile F.lo F.hi:=F.diff ▸ (show p∈F.inside \ F.wall from ⟨hp,hw⟩)
 refine Or.inr ⟨band,fun i ↦ ?_⟩
 induction i using WithBot.recBotCoe with
 | bot =>
   rw [ages_bot,mul_div_cancel_left₀ _ F.B.pos.ne']
   exact (ht.2 ⊥).trans hb
 | coe i =>
   rw [ages_coe]
   apply le_trans _ (bound i)
   cases d i
   · exact ht.2 _
   · exact sub_le_sub_left (ht.1 _).le _
end Frame
end BSD.H.Restrict.Geo
end
section
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
namespace Mesh
variable [LinearOrder ι] [Fintype ι]
abbrev Pile (M:Mesh r) (i:WithBot ι):=Finset (Label r i×M.Site i)
structure Key (M:Mesh r) (i:WithBot ι) where
 label:Label r i
 before:M.Pile i
abbrev Cmd (M:Mesh r) (i:WithBot ι):=Option (M.Key i)
variable {M:Mesh r} {i:WithBot ι}
def tag (l:Label r i) (T:Finset (M.Site i)):M.Pile i:={l} ×ˢ T
lemma mem_tag {l l':Label r i} {T:Finset (M.Site i)} {z}:
  (l',z)∈tag l T ↔ l'=l∧z∈T:=by simp only [tag,mem_product,mem_singleton]
lemma tag_ne {l l':Label r i} {T T':Finset (M.Site i)} (h:l≠l'):
  Disjoint (tag l T) (tag l' T'):=by
 rw [disjoint_left]
 rintro ⟨_,_⟩ ha hb
 exact h ((mem_tag.mp ha).1.symm.trans (mem_tag.mp hb).1)
lemma tag_subset {T T':Finset (M.Site i)} (l) (h:T⊆T'):
  tag l T⊆tag l T':=by
 rintro ⟨_,_⟩ hx
 rw [mem_tag] at hx ⊢
 exact ⟨hx.1,h hx.2⟩
def First (z z':M.Site i):Prop:=z.1=z'.1∧z.2<z'.2
def Early (T:Finset (M.Site i)):Prop := ∀ ⦃z z'⦄,z'∈T → First z z' → z∈T
namespace Pile
def Down (P:M.Pile i):Prop:=
 ∀ ⦃l z z'⦄,(l,z')∈P → First z z' → (l,z)∈P
def mass (P:M.Pile i) (s:Stage r):=M.area s i*P.card
structure OK (P:M.Pile i) (s:Stage r):Prop where
 down:P.Down
 mass:P.mass s≤1
variable {P Q:M.Pile i}
lemma Down.union (h:P.Down) (k:Q.Down):
  Down (P∪Q):=by
 intro l z z' hx f; rw [mem_union] at hx ⊢
 exact hx.imp (h · f) (k · f)
lemma down_tag {T:Finset (M.Site i)} (l) (h:Early T):
  (tag l T).Down:=by
 intro _ _ _ hx f; rw [mem_tag] at hx ⊢; exact ⟨hx.1,h hx.2 f⟩
lemma down_biUnion {α:Type} {F:Finset α} {A:α → M.Pile i}
  (h : ∀ x∈F,(A x).Down):Down (F.biUnion A):=by
 intro _ _ _ hx f
 obtain ⟨x,m,hx⟩:=mem_biUnion.mp hx
 exact mem_biUnion.mpr ⟨x,m,h x m hx f⟩
variable (s:Stage r)
lemma mass_mono (h:P⊆Q):P.mass s≤Q.mass s:=
 mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h)) (M.area_pos ..).le
lemma mass_tag (T:Finset (M.Site i)) (l):
  (tag l T).mass s=M.area s i*T.card:=by
 simp only [mass,tag,card_product,card_singleton,one_mul]
lemma mass_union (h:Disjoint P Q):
  mass (P∪Q) s=P.mass s+Q.mass s:=by
 simp only [mass,card_union_of_disjoint h,Nat.cast_add,mul_add]
lemma mass_biUnion {α:Type} {F:Finset α} {A:α → M.Pile i}
  (h:(F:Set α).PairwiseDisjoint A):
  mass (F.biUnion A) s = ∑ x∈F,(A x).mass s:=by
 simp [mass,card_biUnion h,mul_sum]
lemma OK.sub {s} (h:P.OK s) (le:Q⊆P) (d:Q.Down):Q.OK s:=
 ⟨d,(mass_mono s le).trans h.mass⟩
end Pile
namespace Key
def through (k:M.Key i) (z:M.Site i):M.Pile i:=
 insert (k.label,z) k.before
structure OK (k:M.Key i) (s:Stage r) (z:M.Site i):Prop where
 down:k.before.Down
 first (w:M.Site i):First w z → (k.label,w)∈k.before
 new:(k.label,z)∉k.before
 fits:(k.through z).mass s≤1
lemma through_sub {k:M.Key i} {P:M.Pile i} {z}
  (h:k.before⊆P) (hz:(k.label,z)∈P):k.through z⊆P:=
 insert_subset hz h
variable {k:M.Key i} {s:Stage r} {z}
lemma OK.through (h:k.OK s z):(k.through z).OK s:=by
 refine ⟨?_,h.fits⟩
 intro l w w' m f
 rw [Key.through,mem_insert] at m ⊢
 right
 rcases m with eq|m
 · cases eq; exact h.first _ f
 exact h.down m f
lemma OK.before (h:k.OK s z):k.before.OK s:=
 h.through.sub (subset_insert ..) h.down
lemma OK.mass (h:k.OK s z):
  (k.through z).mass s=k.before.mass s+M.area s i:=by
 rw [Key.through,Pile.mass,Pile.mass,card_insert_of_notMem h.new]
 push_cast
 ring
end Key
namespace Cmd
def OK (c:M.Cmd i) (s:Stage r) (z:M.Site i):Prop:=
 c.elim (i≠⊥) (fun k ↦ k.OK s z)
def Apart (c c':M.Cmd i) (z z':M.Site i):Prop:=
 match c,c' with
 | none,none => z≠z'
 | some k,some k' =>
   k.through z⊆k'.before∨k'.through z'⊆k.before
 | _,_ => False
end Cmd
def extent (s:Stage r):WithBot ι → ℝ:=
 WithBot.recBotCoe 1 (fun i ↦ s.v i)
variable (M)
omit [LinearOrder ι] [Fintype ι] in
lemma extent_bot (s:Stage r):extent s ⊥=1:=rfl
omit [LinearOrder ι] [Fintype ι] in
lemma extent_coe (s:Stage r) (i:ι):extent s i=s.v i:=rfl
include M in
lemma extent_pos (s:Stage r) (i):0<extent s i:=by
 cases i
 · exact zero_lt_one
 · rw [extent_coe]; exact M.ok.v_pos ..
include M in
lemma extent_le (s:Stage r) (i):extent s i≤1:=by
 cases i
 · exact le_rfl
 · rw [extent_coe]; exact (M.ok.v_le ..).trans (pow_le_one₀ r.ε_pos.le r.ε_lt.le)
variable {M}
namespace Cmd
def lo (c:M.Cmd i) (s:Stage r) (z:M.Site i):=
 c.elim (1-M.upper z.2*extent s i) (fun _ ↦ M.lower z.2*extent s i)
def hi (c:M.Cmd i) (s:Stage r) (z:M.Site i):=
 c.elim (1-M.lower z.2*extent s i) (fun _ ↦ M.upper z.2*extent s i)
variable (c:M.Cmd i) (s:Stage r) (z:M.Site i)
lemma diff:c.hi s z-c.lo s z=M.step*extent s i:=by
 cases c <;> simp only [hi,lo,Option.elim_none,Option.elim_some,upper] <;> ring
lemma le:c.lo s z≤c.hi s z:=by
 rw [← sub_nonneg,diff]
 exact mul_nonneg M.step_pos.le (M.extent_pos ..).le
lemma nonneg:0≤c.lo s z:=by
 cases c
 · exact sub_nonneg.mpr
    ((mul_le_of_le_one_left (M.extent_pos ..).le (M.upper_le _)).trans (M.extent_le ..))
 · exact mul_nonneg (M.lower_nonneg _) (M.extent_pos ..).le
lemma unit:c.hi s z≤1:=by
 cases c
 · exact sub_le_self _ (mul_nonneg (M.lower_nonneg _) (M.extent_pos ..).le)
 · exact (mul_le_of_le_one_left (M.extent_pos ..).le (M.upper_le _)).trans (M.extent_le ..)
end Cmd
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
def measuredBox81 (x y d:ℝ):FreqBox:=
 if h:x<y∧y-x≤0.54∧0<d then ⟨x,y,d,h.1,h.2.1,h.2.2⟩ else dummy
lemma box81 {x y d L:ℝ} (h:y-x=L) (p:0<L) (b:L≤0.54) (q:0<d):
  (measuredBox81 x y d).x=x∧(measuredBox81 x y d).y=y ∧
  (measuredBox81 x y d).h=d∧(measuredBox81 x y d).μ=d*L:=by
 have u:x<y∧y-x≤0.54∧0<d:=⟨sub_pos.mp (p.trans_eq h.symm),h.le.trans b,q⟩
 unfold measuredBox81
 rw [dif_pos u]
 exact ⟨rfl,rfl,rfl,congrArg (d * ·) h⟩
def tube (r:Round ι) (a:Label r ⊥) (S:Span) (d w:ℝ):FreqBox:=
 let x:=r.nominal a+S.lo*w
 let y:=r.nominal a+S.hi*w
 measuredBox81 x y d
lemma tube_congr (a:Label r ⊥) {S T:Span} {d d' w w':ℝ}
  (l:S.lo*w=T.lo*w') (h:S.hi*w=T.hi*w') (e:d=d'):
  tube r a S d w=tube r a T d' w':=by
 simp only [tube,l,h,e]
def region (s:Stage r) (a:Label r ⊥) (S:Span) (t:ℝ):=
 tube r a S (s.h*t) s.ℓ
structure Fits (S:Span):Prop where
 left : -1≤S.lo
 right:S.hi≤1
 len:0<S.len
variable [LinearOrder ι] [Fintype ι] (M:Mesh r)
namespace Mesh
lemma Valid.fits {M:Mesh r} {S} (h:M.Valid S) (hl:0<S.len):Fits S:=
 ⟨h.left,h.right,hl⟩
lemma slot_fits (c):Fits (M.slot c):=
 ⟨M.slot_left c,M.slot_right c,by rw [Span.len,M.slot_len]; exact M.step_pos⟩
variable (s:Stage r)
def column (a:Label r ⊥) (c:M.Col ⊥):=region s a (M.slot c) 1
def band (s:Stage r) (a:Label r ⊥) (b:r.Bin) (c:r.Cell):=
 region s a (strip r b c) 1
structure Placed (s:Stage r) (a:Label r ⊥) (B:FreqBox) (S:Span) (t:ℝ):Prop where
 x:B.x=r.nominal a+S.lo*s.ℓ
 y:B.y=r.nominal a+S.hi*s.ℓ
 h:B.h=s.h*t
 usable:B.μ≤r.W
include M in
lemma region_placed (a:Label r ⊥) {S} (hs:Fits S) {t} (ht:t∈Set.Ioc (0:ℝ) 1):
  Placed s a (region s a S t) S t:=by
 have pos:=mul_pos s.h_pos ht.1
 have lenpos:=mul_pos hs.len s.ℓ_pos
 have max:=mul_le_mul_of_nonneg_right (show S.len≤2 by
  unfold Span.len; linarith [hs.left,hs.right]) s.ℓ_pos.le
 have len:(r.nominal a+S.hi*s.ℓ)-(r.nominal a+S.lo*s.ℓ)=S.len*s.ℓ:=by
  unfold Span.len; ring
 obtain ⟨ex,ey,ed,em⟩:=box81 len lenpos (by linarith only [max,M.ok.ℓ_small s]) pos
 refine ⟨ex,ey,ed,em.le.trans ?_⟩
 exact (mul_le_mul (mul_le_of_le_one_right s.h_pos.le ht.2) max lenpos.le s.h_pos.le).trans
  (M.ok.h_mul s)
lemma column_placed (a c):Placed s a (M.column s a c) (M.slot c) 1:=
 M.region_placed s a (M.slot_fits c) ⟨zero_lt_one,le_rfl⟩
include M in
lemma band_placed (a b c):Placed s a (band s a b c) (strip r b c) 1:=
 M.region_placed s a ((M.strip_valid b c).fits (by rw [strip_len]; norm_num))
  ⟨zero_lt_one,le_rfl⟩
omit [LinearOrder ι] [Fintype ι] in
lemma Placed.len {s:Stage r} {a B S t} (h:Placed s a B S t):
  B.len=S.len*s.ℓ:=by
 rw [FreqBox.len,h.x,h.y,Span.len]
 ring
omit [LinearOrder ι] [Fintype ι] in
lemma Placed.le {s:Stage r} {a B B' S T t t'}
  (h:Placed s a B S t) (h':Placed s a B' T t') (hS:S≤T) (ht:t≤t'):
  B≤B':=by
 rw [FreqBox.le_iff,FreqBox.band_subset,h.x,h.y,h.h,h'.x,h'.y,h'.h]
 exact ⟨⟨by gcongr; exact s.ℓ_pos.le; exact hS.1,
     by gcongr; exact s.ℓ_pos.le; exact hS.2⟩,
     mul_le_mul_of_nonneg_left ht s.h_pos.le⟩
omit [LinearOrder ι] [Fintype ι] in
lemma Placed.μ {s:Stage r} {a B S t} (h:Placed s a B S t):
  B.μ*r.tint/r.W=s.v ⊥*S.len*t:=by
 rw [FreqBox.μ,h.h,h.len,s.v_bot]
 ring
lemma column_μ (a c):
  (M.column s a c).μ*r.tint/r.W=s.v ⊥*M.step:=by
 rw [(M.column_placed s a c).μ,Span.len,M.slot_len,mul_one]
lemma column_band {z b c} (a) (hz:z∈M.cols ⊥ (strip r b c)):
  M.column s a z≤band s a b c:=
 (M.column_placed s a z).le (M.band_placed ..) (M.mem_cols.mp hz) le_rfl
lemma column_disjoint:
  Pairwise (fun x y:Label r ⊥×M.Col ⊥ ↦
   Disjoint (M.column s x.1 x.2).band (M.column s y.1 y.2).band):=by
 have key {a a':Label r ⊥} {c c'}
   (h:a<a'∨(a=a'∧c<c')):
   (M.column s a c).y≤(M.column s a' c').x:=by
  rw [(M.column_placed ..).x,(M.column_placed ..).y]
  rcases h with h|⟨rfl,h⟩
  · have lo:=mul_le_mul_of_nonneg_right (M.slot_left c') s.ℓ_pos.le
    have hi:=mul_le_mul_of_nonneg_right (M.slot_right c) s.ℓ_pos.le
    linarith [r.nominal_sep h,M.ok.ℓ_small s]
  · gcongr
    · exact s.ℓ_pos.le
    · exact M.slot_sep h
 rintro ⟨a,c⟩ ⟨a',c'⟩ h
 rw [FreqBox.band_disjoint]
 rcases lt_trichotomy a a' with h|rfl|h
 · exact Or.inl (key (.inl h))
 · have ne:c≠c':=fun e ↦ h (Prod.ext rfl e)
   exact (lt_or_gt_of_ne ne).imp (fun l ↦ key (.inr ⟨rfl,l⟩)) (fun l ↦ key (.inr ⟨rfl,l⟩))
 · exact Or.inr (key (.inl h))
omit [LinearOrder ι] [Fintype ι] in
lemma mini_region (a j t):
  region s a (mini s j) (probeDepth s ⊥ j t) =
   tube r a (window r j.bin) (j.depth ⊥ t) j.width:=by
 apply tube_congr
 · simp [mini,mul_assoc,s.ℓ_pos.ne']
 · simp [mini,mul_assoc,s.ℓ_pos.ne']
 · rw [show probeDepth s ⊥ j t=j.depth ⊥ t/s.h from rfl,
    mul_div_cancel₀ _ s.h_pos.ne']
lemma column_congr {t:Stage r} (h:s.face ⊥=t.face ⊥):
  M.column s=M.column t:=by
 unfold column region Stage.h Stage.ℓ Stage.depth Stage.turn
 rw [h]
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
variable [LinearOrder ι] [Fintype ι] {I:P2.Primary.Ink ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Venue r I X}
namespace Slab.Good
variable {S:Slab I X} (hS:S.Good V) {i:ι}
include hS
lemma fill (hb:S.frame.Blank i)
  (d:Option (Label r i) → ℝ)
  (hd : ∀ a,d a∈Set.Icc (0:ℝ) 1) (full : ∑ a,d a=1):
  (⨆ a,S.frame.cut V i a (d a))=S.frame.roof V:=by
 apply eq_of_le_of_size_eq (iSup_le (fun a ↦ hS.frame.cut_le hb a (hd a)))
 let F a:=S.frame.step V i a 0 (d a)
 have hF (a):(F a).Good V:=hS.frame.step i a le_rfl (hd a).1 (hd a).2
 have hi (a):(F a).hi i=d a:=Function.update_self ..
 have pa (a):(F a).P i=V.paint i a:=Function.update_self ..
 have h:=V.good.jacket_axis_indep V.tint hS.frame.usable i univ
  (fun a ↦ (F a).P) (fun a ↦ (F a).hi)
  (fun a _ ↦ (hF a).high)
  (fun c hc ↦ by simp only [pa]; exact (V.inj hc i).injOn)
  (by simp only [hi]; exact full.le)
 change size (⨆ a∈univ,S.frame.cut V i a (d a)) = ∑ a,size (S.frame.cut V i a (d a)) at h
 simp only [mem_univ,iSup_true] at h
 rw [h,sum_congr rfl (fun a _ ↦ hS.frame.cut_size hb a (hd a)), ← mul_sum,full,mul_one]
lemma cut_one (hb:S.frame.Blank i) (a):
  S.frame.cut V i a 1=S.frame.roof V:=
 eq_of_le_of_size_eq (hS.frame.cut_le hb a ⟨zero_le_one,le_rfl⟩)
  ((hS.frame.cut_size hb a ⟨zero_le_one,le_rfl⟩).trans (mul_one _))
variable [CompleteSpace X]
lemma cost (hb:S.frame.Blank i) (a) {l u} (hl:0≤l) (h:l≤u) (hu:u≤1)
  {x} (hx:S.base≤x) (hc:S.frame.cut V i a l≤x):
  size (x⊔S.frame.cut V i a u)-size x≤S.len*(u-l):=by
 have f:=hS.frame.step i a hl h hu
 have b:(S.frame.step V i a l u).rim V≤x⊓S.frame.cut V i a u:=
  le_inf ((hS.frame.rim_step hb a hl h hu).trans (sup_le (hS.rim.trans hx) hc))
   f.rim_le
 have e:=f.volume
 rw [Frame.step_roof,Frame.step_vol hb] at e
 rw [hS.len]
 linarith [size_inf_add_size_sup x (S.frame.cut V i a u),size_mono b]
lemma cost_one (hb:S.frame.Blank i) (a) {u} (hu:u∈Set.Icc (0:ℝ) 1)
  {x} (hx:S.base≤x):
  size (x⊔S.frame.cut V i a u)-size x≤S.len*u:=by
 simpa using hS.cost hb a le_rfl hu.1 hu.2 hx (by rw [hS.frame.cut_zero]; exact bot_le)
lemma single (hb:S.frame.Blank i) (a) {u} (hu:u∈Set.Icc (0:ℝ) 1):
  size (S.base⊔S.frame.cut V i a u)-size S.base=S.len*u:=by
 have low:=hS.cost hb a hu.1 hu.2 le_rfl le_sup_left le_sup_right
 rw [hS.cut_one hb,sup_assoc,sup_eq_right.mpr (hS.frame.cut_le hb a hu), ← hS.tip] at low
 apply le_antisymm (hS.cost_one hb a hu le_rfl)
 have:S.len=size S.tip-size S.base:=rfl
 linarith
lemma cost_sum (hb:S.frame.Blank i)
  (d:Label r i → ℝ) (hd : ∀ a,d a∈Set.Icc (0:ℝ) 1)
  (s:Finset (Label r i)):
  size (S.base ⊔ ⨆ a∈s,S.frame.cut V i (some a) (d a))-size S.base ≤
   S.len * ∑ a∈s,d a:=by
 induction s using Finset.induction with
 | empty => simp
 | @insert a s ha ih =>
   rw [← Finset.sup_eq_iSup,Finset.sup_insert,Finset.sup_eq_iSup,
    sup_comm (S.frame.cut ..), ← sup_assoc,sum_insert ha]
   linarith [hS.cost_one hb (some a) (hd a) (le_sup_left (b:=
    ⨆ b∈s,S.frame.cut V i (some b) (d b)))]
lemma stack (hb:S.frame.Blank i)
  (d:Label r i → ℝ) (hd : ∀ a,d a∈Set.Icc (0:ℝ) 1)
  (le : ∑ a,d a≤1):
  size (S.base ⊔ ⨆ a,S.frame.cut V i (some a) (d a))-size S.base =
   S.len * ∑ a,d a:=by
 apply le_antisymm
 · simpa using hS.cost_sum hb d hd univ
 let t:=1 - ∑ a,d a
 have ht:t∈Set.Icc (0:ℝ) 1:=
  ⟨sub_nonneg.mpr le,sub_le_self _ (sum_nonneg fun a _ ↦ (hd a).1)⟩
 have f:=hS.fill hb (fun a ↦ a.elim t d)
  (by rintro (_|a); exact ht; exact hd a)
  (by rw [Fintype.sum_option]; exact sub_add_cancel ..)
 rw [iSup_option] at f
 have x:=hS.cost_one hb none ht
  (le_sup_left (b:= ⨆ a,S.frame.cut V i (some a) (d a)))
 simp only [Option.elim_none,Option.elim_some] at f
 rw [sup_assoc,sup_comm _ (S.frame.cut V i none t),f, ← hS.tip] at x
 unfold t at x
 have:S.len=size S.tip-size S.base:=rfl
 linarith
end Slab.Good
namespace Venue
variable (V:Venue r I X)
def baseFrame (B:FreqBox) (l u:ℝ):Frame I:=
 (Frame.full B (fun i ↦ V.paint i none)).slice ⊥ l u
def ray (B:FreqBox) (u:ℝ):X:=
 (V.baseFrame B 0 u).roof V
lemma baseFrame_vol (B l u):
  (V.baseFrame B l u).vol V=size (V.g.pad V.tint B)*(u-l):=by
 rw [baseFrame,Frame.slice_vol (by exact ⟨rfl,rfl⟩),Frame.full_vol]
variable {B:FreqBox}
lemma baseFrame_good (hB:B.μ≤r.W) {l u} (hl:0≤l) (h:l≤u) (hu:u≤1):
  (V.baseFrame B l u).Good V:=
 (Frame.full_good hB).slice ⊥ hl h hu
lemma baseFrame_lower (B l u):(V.baseFrame B l u).lower V ⊥=V.ray B l:=by
 simp [Frame.lower,Frame.edge,baseFrame,ray,Frame.slice,Frame.roof]
lemma baseFrame_rim (hB:B.μ≤r.W) {l u} (hl:0≤l) (h:l≤u) (hu:u≤1):
  (V.baseFrame B l u).rim V≤V.ray B l:=by
 apply iSup_le; intro i
 obtain rfl|ne:=eq_or_ne i ⊥
 · rw [V.baseFrame_lower]
 · rw [(V.baseFrame_good hB hl h hu).lower_zero (Function.update_of_ne ne _ _)]
   exact bot_le
lemma ray_mono (hB:B.μ≤r.W) {l u} (hl:0≤l) (h:l≤u) (hu:u≤1):
  V.ray B l≤V.ray B u:=
 V.good.jacket_le (by rfl) le_rfl hB
  (V.baseFrame_good hB le_rfl hl (h.trans hu)).high.1 (Function.update_mono h)
  (V.baseFrame_good hB le_rfl (hl.trans h) hu).one (by intro; intros; rfl)
lemma ray_zero (hB:B.μ≤r.W):V.ray B 0=⊥:=by
 rw [← V.baseFrame_lower B 0 0]
 exact (V.baseFrame_good hB le_rfl le_rfl zero_le_one).lower_zero (by simp [baseFrame,Frame.slice])
lemma ray_of_pos (hB:B.μ≤r.W) {u} (hp:0<u) (hu:u≤1):
  V.ray B u=V.g.pad V.tint (B.resize (B.h*u) (mul_pos B.pos hp)):=by
 have h:0<(V.baseFrame B 0 u).hi ⊥:=by simpa [baseFrame,Frame.slice]
 rw [ray,Frame.roof,V.g.jacket_of_pos _ _ _ h]
 simp only [baseFrame,Frame.slice,Frame.full,Function.update_self,
  Function.update_of_ne WithBot.coe_ne_bot]
 exact V.good.patch_one _ ((FreqBox.μ_mono ((B.resize_le_self _).mpr
  (mul_le_of_le_one_right B.pos.le hu))).trans hB) _
private lemma capsule (hB:B.μ≤r.W) {u} (hu:u∈Set.Icc (0:ℝ) 1):
  ∃ t, ∃ A:FreqBox,A≤B∧V.ray B u=V.g.pad t A ∧
   A.μ*I.frac t=B.μ*r.tint*u:=by
 obtain e|hp:=hu.1.eq_or_lt
 · subst u
   exact ⟨∅,B,le_rfl,by simp [Layout.pad,V.ray_zero hB],by simp [Ink.frac]⟩
 · refine ⟨_,_,?_,V.ray_of_pos hB hp hu.2,?_⟩
   · exact (B.resize_le_self _).mpr (mul_le_of_le_one_right B.pos.le hu.2)
   · simp only [FreqBox.μ,FreqBox.resize_h,FreqBox.resize_len,V.tint_eq]
     ring
lemma ray_stack {J:Type} [Fintype J] (C:J → FreqBox) (u:J → ℝ)
  (hC : ∀ j,(C j).μ≤r.W)
  (hu : ∀ j,u j∈Set.Icc (0:ℝ) 1)
  (hd:Pairwise (fun i j ↦ Disjoint (C i).band (C j).band))
  (le:(∑ j,(C j).μ*r.tint*u j/r.W)≤1):
  size (⨆ j,V.ray (C j) (u j)) =
   size (⊤:X) * ∑ j,(C j).μ*r.tint*u j/r.W:=by
 choose t A sub eq ar using fun j ↦ V.capsule (hC j) (hu j)
 have use (j):=(FreqBox.μ_mono (sub j)).trans (hC j)
 rw [← Finset.sum_div,div_le_one V.good.pos] at le
 have indep:=V.good.pad_indep univ t A (fun j _ ↦ use j)
  (fun i _ j _ h ↦ (hd h).mono (sub i).1 (sub j).1)
  (by simpa only [ar])
 simp only [mem_univ,iSup_true] at indep
 simp_rw [eq]
 rw [indep,mul_sum]
 apply sum_congr rfl; intro j _
 rw [V.good.pad_size _ (use j),ar]
 ring
end Venue
end BSD.H.Restrict.Geo
end
section
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary Mesh
variable [LinearOrder ι] [Fintype ι] {M:Mesh r} {i:WithBot ι}
abbrev Mesh.Line (M:Mesh r) (i:WithBot ι):=Label r i×M.Col i
namespace Mesh.Pile
variable (P:M.Pile i)
def fiber (l:M.Line i):Finset M.Age:={a | (l.1,l.2,a)∈P}
lemma mem_fiber {a l}:a∈P.fiber l ↔ (l.1,l.2,a)∈P:=by simp [fiber]
def depth (l:M.Line i):=𝔼 a,ind (a∈P.fiber l)
lemma depth_bounds (l):P.depth l∈Set.Icc (0:ℝ) 1:=by
 constructor
 · exact expect_nonneg fun _ _ ↦ ind_nonneg _
 · unfold depth; rw [← Fintype.expect_const (ι:=M.Age) (1:ℝ)]
   exact expect_le_expect fun _ _ ↦ ind_le _
lemma depth_card (l):P.depth l*M.n=(P.fiber l).card:=by
 rw [depth,e_ind,M.card_age,div_mul_cancel₀ _ M.n_pos.ne']
lemma depth_sum:
  ∑ l,P.depth l*M.n=P.card:=by
 simp_rw [P.depth_card]
 have e (l):((P.fiber l).card:ℝ) =
   ∑ a:M.Age,if (l.1,l.2,a)∈P then (1:ℝ) else 0:=by
  rw [← sum_filter]
  simp [fiber]
 simp_rw [e]
 trans ∑ z:Label r i×M.Site i,if z∈P then (1:ℝ) else 0
 · rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
   simp only [Site,Fintype.sum_prod_type]
 · rw [← sum_filter]
   simp
lemma mass_eq (s:Stage r):
  P.mass s = ∑ l,(M.area s i*M.n)*P.depth l:=by
 rw [mass, ← P.depth_sum,mul_sum]
 apply sum_congr rfl; intro l _; ring
variable {P}
lemma Down.peak (h:P.Down) {l} (ne:(P.fiber l).Nonempty):
  M.upper ((P.fiber l).max' ne)=P.depth l:=by
 apply M.peak ne; intro a ha b hb
 obtain hb|rfl:=hb.lt_or_eq
 · rw [mem_fiber] at *
   exact h ha ⟨rfl,hb⟩
 · exact ha
lemma Down.mem (h:P.Down) {l a} (m:a∈P.fiber l):M.upper a≤P.depth l:=by
 rw [← h.peak ⟨_,m⟩]
 exact M.upper_mono.monotone ((P.fiber l).le_max' _ m)
lemma depth_zero {l} (he:P.fiber l = ∅):P.depth l=0:=by
 rw [depth,e_ind,he]; simp
end Mesh.Pile
lemma Mesh.Key.OK.before_depth {s:Stage r} {k:M.Key i} {z} (h:k.OK s z):
  M.lower z.2≤k.before.depth (k.label,z.1):=by
 rw [← M.e_young (M.lower_point z.2)]
 apply expect_le_expect; intro a _
 apply ind_mono; intro ha
 rw [Pile.mem_fiber]
 apply h.first
 refine ⟨rfl,M.upper_mono.lt_iff_lt.mp ?_⟩
 exact (M.mem_young.mp ha).trans_lt (M.lower_lt _)
namespace Slab
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (S:Slab I X) (V:Venue r I X) (s:Stage r)
def Start:WithBot ι → Prop:=
 WithBot.recBotCoe (S=root V) (fun i ↦ S.Good V∧S.frame.Blank i)
def mark {i}:M.Line i → ℝ → X:=
 WithBot.recBotCoe
  (fun l y ↦ V.ray (M.column s l.1 l.2) y)
  (fun i l y ↦ S.frame.cut V i (some l.1) (y*s.v i)) i
def take (P:M.Pile i):X:=
 S.base ⊔ ⨆ z∈P,S.mark V s (z.1,z.2.1) (M.upper z.2.2)
lemma mark_bot (l:M.Line ⊥) (y):
  S.mark V s l y=V.ray (M.column s l.1 l.2) y:=rfl
lemma mark_coe {i:ι} (l:M.Line i) (y):
  S.mark V s l y=S.frame.cut V i (some l.1) (y*s.v i):=rfl
lemma base_take (P:M.Pile i):S.base≤S.take V s P:=le_sup_left
lemma mark_take {P:M.Pile i} {l z} (m:(l,z)∈P):
  S.mark V s (l,z.1) (M.upper z.2)≤S.take V s P:=
 le_trans (le_iSup₂_of_le _ m le_rfl) le_sup_right
lemma take_mono {P Q:M.Pile i} (h:P⊆Q):
  S.take V s P≤S.take V s Q:=
 sup_le (base_take ..) (iSup₂_le fun _ m ↦ mark_take _ _ _ (h m))
lemma take_union (P Q:M.Pile i):
  S.take V s (P∪Q)=S.take V s P⊔S.take V s Q:=by
 apply le_antisymm _
  (sup_le (take_mono _ _ _ subset_union_left) (take_mono _ _ _ subset_union_right))
 refine sup_le ((S.base_take V s P).trans le_sup_left) (iSup₂_le ?_)
 intro z m
 rcases mem_union.mp m with m|m
 · exact (S.mark_take V s m).trans le_sup_left
 · exact (S.mark_take V s m).trans le_sup_right
lemma take_insert (P:M.Pile i) (l z):
  S.take V s (insert (l,z) P)=S.take V s P⊔S.mark V s (l,z.1) (M.upper z.2):=by
 rw [take,← Finset.sup_eq_iSup,Finset.sup_insert,Finset.sup_eq_iSup,
   sup_comm (S.mark ..), ← sup_assoc]
 rfl
lemma mark_congr {t:Stage r} (h:s.face i=t.face i):
  S.mark (M:=M) (i:=i) V s=S.mark V t:=by
 funext l y
 cases i with
 | bot => rw [mark_bot,mark_bot,M.column_congr s h]
 | coe i => rw [mark_coe,mark_coe,s.v_coe,t.v_coe]; unfold Stage.depth Stage.turn; rw [h]
lemma take_congr {t:Stage r} (h:s.face i=t.face i) (P:M.Pile i):
  S.take V s P=S.take V t P:=by
 rw [take,take,S.mark_congr V s h]
namespace Start
variable {S V} (h:S.Start V i)
include h
lemma le:S.base≤S.tip:=by
 cases i with
 | bot => change S=root V at h; subst S; exact bot_le
 | coe i => exact h.1.le
lemma mark_tip (l:M.Line i) {y} (hy:y∈Set.Icc (0:ℝ) 1):
  S.mark V s l y≤S.tip:=by
 cases i with
 | bot => change S=root V at h; subst S; exact le_top
 | coe i =>
   rw [mark_coe]
   have hv:=M.ok.v_pos s i
   have hu:s.v i≤1:=M.extent_le s i
   exact h.1.project _ (h.1.frame.cut_le h.2 _ ⟨mul_nonneg hy.1 hv.le,
    (mul_le_of_le_one_left hv.le hy.2).trans hu⟩)
lemma take_tip (P:M.Pile i):S.take V s P≤S.tip:=
 sup_le h.le (iSup₂_le fun _ _ ↦ h.mark_tip s _ ⟨(M.upper_pos _).le,M.upper_le _⟩)
lemma mark_zero (l:M.Line i):S.mark V s l 0=⊥:=by
 cases i with
 | bot => rw [mark_bot]; exact V.ray_zero (M.column_placed ..).usable
 | coe i => rw [mark_coe,zero_mul]; exact h.1.frame.cut_zero i _
lemma mark_mono (l:M.Line i) {y z} (hy:0≤y) (le:y≤z) (hz:z≤1):
  S.mark V s l y≤S.mark V s l z:=by
 cases i with
 | bot =>
   rw [mark_bot,mark_bot]
   exact V.ray_mono (M.column_placed ..).usable hy le hz
 | coe i =>
   rw [mark_coe,mark_coe]
   have hv:=(M.ok.v_pos s i).le
   exact h.1.frame.cut_mono i _ (mul_nonneg hy hv)
    (mul_le_mul_of_nonneg_right le hv) (le_trans (mul_le_of_le_one_left hv hz) (M.extent_le s i))
lemma mark_depth {P:M.Pile i} (hd:P.Down) (l:M.Line i):
  S.mark V s l (P.depth l)≤S.take V s P:=by
 rcases (P.fiber l).eq_empty_or_nonempty with he|ne
 · rw [Pile.depth_zero he,h.mark_zero]; exact bot_le
 rw [← hd.peak ne]
 exact S.mark_take V s ((P.mem_fiber).mp ((P.fiber l).max'_mem ne))
lemma take_eq {P:M.Pile i} (hd:P.Down):
  S.take V s P=S.base ⊔ ⨆ l,S.mark V s l (P.depth l):=by
 apply le_antisymm _ (sup_le (base_take ..) (iSup_le (h.mark_depth s hd)))
 rw [take]
 exact sup_le_sup le_rfl (iSup₂_le fun _ m ↦ le_iSup_of_le _
  (h.mark_mono s _ (M.upper_pos _).le (hd.mem (P.mem_fiber.mpr m)) (P.depth_bounds _).2))
variable {s} [CompleteSpace X]
lemma take_size {P:M.Pile i} (hp:P.OK s):
  size (S.take V s P)-size S.base=S.len*P.mass s:=by
 rw [h.take_eq s hp.down]
 cases i with
 | bot =>
   let C (l:M.Line ⊥):=M.column s l.1 l.2
   have f:(∑ l,(C l).μ*r.tint*P.depth l/r.W)=P.mass s:=by
    rw [P.mass_eq]
    apply sum_congr rfl; intro l _
    rw [show (C l).μ*r.tint*P.depth l/r.W =
     ((C l).μ*r.tint/r.W)*P.depth l by ring]
    unfold C
    rw [M.column_μ,M.area_bot]
    linear_combination-(s.v ⊥*M.step*P.depth l)*M.step_mul
   have hh:=V.ray_stack C P.depth (fun _ ↦ (M.column_placed ..).usable)
    P.depth_bounds (M.column_disjoint s) (f.le.trans hp.mass)
   rw [f] at hh
   simp_rw [mark_bot]
   change S=root V at h; subst S
   simpa [root,Chord.len] using hh
 | coe i =>
   simp_rw [mark_coe]
   let d (a:Label r i):=P.depth (a,default)*s.v i
   have dd (a):d a∈Set.Icc (0:ℝ) 1:=by
    have hv:=(M.ok.v_pos s i).le
    exact ⟨mul_nonneg (P.depth_bounds _).1 hv,
     (mul_le_of_le_one_left hv (P.depth_bounds _).2).trans (M.extent_le s i)⟩
   have f : ∑ a,d a=P.mass s:=by
    rw [P.mass_eq,Fintype.sum_prod_type]
    apply sum_congr rfl; intro a _
    rw [Fintype.sum_unique,M.area_coe,mul_right_comm M.step,M.step_mul,one_mul,mul_comm]
   have hh:=h.1.stack h.2 d dd (f.le.trans hp.mass)
   rw [f] at hh
   rw [← hh]
   suffices e:(⨆ l:M.Line i,S.frame.cut V i (some l.1) (P.depth l*s.v i)) =
     ⨆ a,S.frame.cut V i (some a) (d a) by rw [e]
   apply le_antisymm
   · apply iSup_le; rintro ⟨a,c⟩
     rw [show c=default from Subsingleton.elim ..]
     exact le_iSup_of_le a le_rfl
   · exact iSup_le fun a ↦ le_iSup_of_le (a,default) le_rfl
end Start
end Slab
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary Mesh
variable [LinearOrder ι] [Fintype ι] {M:Mesh r} {i:WithBot ι}
def Mesh.Cmd.label (c:M.Cmd i):Option (Label r i):=c.map Key.label
namespace Slab
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (S:Slab I X) (V:Venue r I X) (s:Stage r)
def box (s:Stage r) (z:M.Site ⊥) (c:M.Cmd ⊥):=
 c.elim dummy (fun k ↦ M.column s k.label z.1)
def nextFrame {i}:M.Site i → M.Cmd i → Frame I:=
 WithBot.recBotCoe
  (fun z c ↦ V.baseFrame (box s z c) (c.lo s z) (c.hi s z))
  (fun i z c ↦ S.frame.step V i c.label (c.lo s z) (c.hi s z)) i
def bypass {i}:M.Site i → Chord X:=
 WithBot.recBotCoe
  (fun _ ↦ S.toChord)
  (fun i z ↦ ⟨S.base⊔S.frame.cut V i none (Cmd.lo none s z),
    S.base⊔S.frame.cut V i none (Cmd.hi none s z)⟩) i
def step (z:M.Site i) (c:M.Cmd i):Slab I X where
 toChord:=c.elim (S.bypass V s z)
  (fun k ↦ ⟨S.take V s k.before,S.take V s (k.through z)⟩)
 frame:=S.nextFrame V s z c
lemma step_base (z) (k:M.Key i):
  (S.step V s z (some k)).base=S.take V s k.before:=rfl
lemma step_tip (z) (k:M.Key i):
  (S.step V s z (some k)).tip=S.take V s (k.through z):=rfl
lemma step_bot (z:M.Site ⊥) (c):
  (S.step V s z c).frame =
   V.baseFrame (box s z c) (c.lo s z) (c.hi s z):=rfl
lemma step_coe {i:ι} (z:M.Site i) (c):
  (S.step V s z c).frame =
   S.frame.step V i c.label (c.lo s z) (c.hi s z):=rfl
lemma bypass_base {i:ι} (z:M.Site i):
  (S.step V s z none).base=S.base⊔S.frame.cut V i none (Cmd.lo none s z):=rfl
lemma bypass_tip {i:ι} (z:M.Site i):
  (S.step V s z none).tip=S.base⊔S.frame.cut V i none (Cmd.hi none s z):=rfl
lemma step_congr {t:Stage r} (h:s.face i=t.face i) (z:M.Site i) (c):
  S.step V s z c=S.step V t z c:=by
 have ex:extent s i=extent t i:=by
  cases i
  · rfl
  · rw [extent_coe,extent_coe,s.v_coe,t.v_coe]
    unfold Stage.depth Stage.turn; rw [h]
 have el (c:M.Cmd i):c.lo s z=c.lo t z:=by rw [Cmd.lo,Cmd.lo,ex]
 have eh (c:M.Cmd i):c.hi s z=c.hi t z:=by rw [Cmd.hi,Cmd.hi,ex]
 have eb:S.bypass V s z=S.bypass V t z:=by
  cases i
  · rfl
  · simp only [bypass,WithBot.recBotCoe_coe,el,eh]
 have ef:S.nextFrame V s z c=S.nextFrame V t z c:=by
  cases i
  · simp only [nextFrame,WithBot.recBotCoe_bot,box,M.column_congr s h,el,eh]
  · simp only [nextFrame,WithBot.recBotCoe_coe,el,eh]
 simp only [step,eb,ef,S.take_congr V s h]
namespace Start
variable {S V s} (h:S.Start V i)
variable {z:M.Site i} {c:M.Cmd i}
include h
lemma within (hc:c.OK s z):
  (S.step V s z c).Within S.toChord:=by
 cases c with
 | some k => exact ⟨S.base_take ..,h.take_tip s _⟩
 | none =>
   cases i with
   | bot => exact (hc rfl).elim
   | coe i =>
     refine ⟨le_sup_left,sup_le h.le (h.1.project _ (h.1.frame.cut_le h.2 _ ?_))⟩
     exact ⟨(Cmd.nonneg ..).trans (Cmd.le ..),Cmd.unit ..⟩
lemma frame (hc:c.OK s z):(S.step V s z c).frame.Good V:=by
 cases i with
 | bot =>
   cases c with
   | none => exact (hc rfl).elim
   | some k =>
     rw [step_bot]
     exact V.baseFrame_good (M.column_placed s k.label z.1).usable
      (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..)
 | coe i =>
   rw [step_coe]
   exact h.1.frame.step i _ (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..)
lemma vol (hc:c.OK s z):
  (S.step V s z c).frame.vol V=S.len*M.area s i:=by
 cases i with
 | bot =>
   change S=root V at h; subst S
   cases c with
   | none => exact (hc rfl).elim
   | some k =>
     rw [step_bot,Venue.baseFrame_vol,Cmd.diff,extent_bot]
     have cl:=M.column_placed s k.label z.1
     simp only [box,Option.elim_some,root,Chord.len,size_bot,sub_zero]
     rw [V.good.pad_size _ cl.usable, ← V.tint_eq,M.area_bot]
     linear_combination size (⊤:X)*M.step*M.column_μ s k.label z.1
 | coe i =>
   rw [step_coe,Frame.step_vol h.2,Cmd.diff,extent_coe,M.area_coe,h.1.len]
lemma rim (hc:c.OK s z):(S.step V s z c).frame.rim V≤(S.step V s z c).base:=by
 cases c with
 | some k =>
   change k.OK s z at hc
   have le:S.mark V s (k.label,z.1) (M.lower z.2)≤S.take V s k.before:=
    (h.mark_mono s _ (M.lower_nonneg _) hc.before_depth (k.before.depth_bounds _).2).trans
     (h.mark_depth s hc.down _)
   rw [step_base]
   cases i with
   | bot =>
     rw [step_bot]
     apply le_trans (V.baseFrame_rim (M.column_placed s k.label z.1).usable
      (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..))
     simpa only [mark_bot,Cmd.lo,Option.elim_some,extent_bot,mul_one] using le
   | coe i =>
     rw [step_coe]
     exact (h.1.frame.rim_step h.2 _ (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..)).trans
      (sup_le (h.1.rim.trans (base_take ..)) le)
 | none =>
   cases i with
   | bot => exact (hc rfl).elim
   | coe i =>
     rw [step_coe,bypass_base]
     exact (h.1.frame.rim_step h.2 _ (Cmd.nonneg ..) (Cmd.le ..) (Cmd.unit ..)).trans
      (sup_le_sup h.1.rim le_rfl)
lemma tip (hc:c.OK s z):
  (S.step V s z c).tip=(S.step V s z c).base⊔(S.step V s z c).frame.roof V:=by
 cases c with
 | some k =>
   rw [step_base,step_tip,Key.through,take_insert]
   cases i with
   | bot =>
     rw [step_bot]
     simp only [Cmd.hi,Option.elim_some,extent_bot,mul_one]; rfl
   | coe i => rfl
 | none =>
   cases i with
   | bot => exact (hc rfl).elim
   | coe i =>
     rw [bypass_base,bypass_tip,step_coe,Frame.step_roof,sup_assoc,Cmd.label,Option.map_none,
       sup_eq_right.mpr (h.1.frame.cut_mono i none (Cmd.nonneg ..) (Cmd.le none s z)
        (Cmd.unit ..))]
lemma step_len [CompleteSpace X] (hc:c.OK s z):
  (S.step V s z c).len=S.len*M.area s i:=by
 rw [Chord.len]
 cases c with
 | some k =>
   rw [step_base,step_tip]
   change k.OK s z at hc
   have h₁:=h.take_size hc.before
   have h₂:=h.take_size hc.through
   rw [hc.mass] at h₂
   linear_combination h₂-h₁
 | none =>
   cases i with
   | bot => exact (hc rfl).elim
   | coe i =>
     rw [bypass_base,bypass_tip,M.area_coe, ← extent_coe, ← Cmd.diff none s z]
     have p:=Cmd.nonneg none s z
     have l:=Cmd.le none s z
     have u:=Cmd.unit none s z
     linear_combination h.1.single h.2 none ⟨p.trans l,u⟩ -
      h.1.single h.2 none ⟨p,l.trans u⟩
lemma good [CompleteSpace X] (hc:c.OK s z):(S.step V s z c).Good V:=
 ⟨h.frame hc,h.rim hc,h.tip hc,(h.step_len hc).trans (h.vol hc).symm⟩
lemma apart {z':M.Site i} {c':M.Cmd i} (hc:c.OK s z) (a:Cmd.Apart c c' z z'):
  (S.step V s z c).Apart (S.step V s z' c').toChord:=by
 cases c <;> cases c'
 case some.some => exact Or.imp (S.take_mono V s) (S.take_mono V s) a
 case none.some => exact False.elim a
 case some.none => exact False.elim a
 cases i with
 | bot => exact (hc rfl).elim
 | coe i =>
   have f {u v:M.Site (i:WithBot ι)} (lt:v.2<u.2):
     (S.step V s u none).tip≤(S.step V s v none).base:=by
    have e:Cmd.hi none s u≤Cmd.lo none s v:=
     sub_le_sub_left (mul_le_mul_of_nonneg_right
      (M.upper_le_lower lt) (M.extent_pos ..).le) _
    rw [bypass_tip,bypass_base]
    exact sup_le_sup le_rfl (h.1.frame.cut_mono i none
     ((Cmd.nonneg ..).trans (Cmd.le ..)) e ((Cmd.le ..).trans (Cmd.unit ..)))
   have ne:z'.2≠z.2:=fun eq ↦ a (Prod.ext (Subsingleton.elim ..) eq.symm)
   exact Or.imp f f (lt_or_gt_of_ne ne)
end Start
end Slab
end BSD.H.Restrict.Geo
end
section
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) (s:Stage r) {i:WithBot ι}
lemma Early.union {M:Mesh r} {i:WithBot ι} {U V:Finset (M.Site i)}
  (h:Early U) (k:Early V):Early (U∪V):=by
 intro z z' m f
 rw [mem_union] at m ⊢
 exact m.imp (h · f) (k · f)
lemma early_empty:Early (∅ : Finset (M.Site i)):=
 fun _ _ m ↦ (notMem_empty _ m).elim
lemma early_product (C:Finset (M.Col i)) (y):Early (C ×ˢ M.young y):=by
 intro z z' h f
 rw [mem_product,M.mem_young] at h ⊢
 rw [f.1]
 exact ⟨h.1,(M.upper_mono f.2).le.trans h.2⟩
lemma early_probe (i j d):Early (M.probe s i j d):=M.early_product ..
lemma early_initial (i):Early (M.initial i):=M.early_product ..
lemma early_fresh (i b y):Early (M.fresh i b y):=M.early_product ..
def tick (z:M.Site i):M.Age ×ₗ M.Col i:=toLex (z.2,z.1)
lemma tick_injective (i):Function.Injective (M.tick (i:=i)):=by
 intro z w h
 simp only [tick,toLex.injective.eq_iff,Prod.mk.injEq] at h
 exact Prod.ext h.2 h.1
lemma tick_fst {z w:M.Site i} (h:M.tick z<M.tick w):z.2≤w.2:=by
 rcases Prod.Lex.toLex_lt_toLex.mp h with h|h
 · exact h.le
 exact h.1.le
lemma tick_mono {z w:M.Site i} (h:First z w):M.tick z<M.tick w:=
 Prod.Lex.left _ _ h.2
def phase (b:r.Bin) (z:M.Site i):ℕ:=
 if z∈M.initial i then 0 else if z∈M.central i b then 1 else 2
def stamp (b:r.Bin) (z:M.Site i):ℕ ×ₗ (M.Age ×ₗ M.Col i):=
 toLex (M.phase b z,M.tick z)
lemma phase_zero (b) (z:M.Site i):M.phase b z=0 ↔ z∈M.initial i:=by
 unfold phase; split_ifs <;> simp_all
lemma phase_one (b) (z:M.Site i):M.phase b z=1 ↔ z∈M.central i b:=by
 by_cases h:z∈M.initial i
 · simp [phase,h,M.mem_central]
 · simp [phase,h]
lemma phase_mono (b) {z w:M.Site i} (h:First z w):M.phase b z≤M.phase b w:=by
 by_cases he:z∈M.initial i
 · rw [(M.phase_zero b z).mpr he]; exact Nat.zero_le _
 have he':w∉M.initial i:=fun hw ↦ he (M.early_initial i hw h)
 simp [phase,M.mem_central,he,he',h.1]
lemma stamp_mono (b) {z w:M.Site i} (h:First z w):M.stamp b z<M.stamp b w:=by
 rw [stamp,stamp,Prod.Lex.toLex_lt_toLex]
 exact (M.phase_mono b h).lt_or_eq.imp_right (fun e ↦ ⟨e,M.tick_mono h⟩)
lemma stamp_injective (b i):Function.Injective (M.stamp (i:=i) b):=
 fun _ _ h ↦ M.tick_injective i (congrArg Prod.snd (toLex.injective h))
def earlier (b:r.Bin) (z:M.Site i):Finset (M.Site i):=
 {w | M.stamp b w<M.stamp b z}
lemma mem_earlier {b} {z w:M.Site i}:
  w∈M.earlier b z ↔ M.stamp b w<M.stamp b z:=by simp [earlier]
lemma early_earlier (b) (z:M.Site i):Early (M.earlier b z):=
 fun _ _ m f ↦ M.mem_earlier.mpr ((M.stamp_mono b f).trans (M.mem_earlier.mp m))
lemma earlier_initial {z} (h:z∈M.initial i) (b b'):
  M.earlier b z=M.earlier b' z:=by
 ext w
 simp [M.mem_earlier,stamp,(M.phase_zero b z).mpr h,(M.phase_zero b' z).mpr h,
  Prod.Lex.toLex_lt_toLex,M.phase_zero]
lemma earlier_central {z b} (h:z∈M.central i b):
  M.initial i⊆M.earlier b z:=by
 intro w hw; rw [M.mem_earlier]
 apply Prod.Lex.left
 rw [(M.phase_zero b w).mpr hw,(M.phase_one b z).mpr h]
 decide
lemma earlier_sub {z b} (h:z∈M.central i b) {y} (hy:M.upper z.2≤y):
  M.earlier b z⊆M.initial i∪M.fresh i b y:=by
 intro w hw
 simp only [M.mem_earlier,stamp,Prod.Lex.toLex_lt_toLex,(M.phase_one _ _).mpr h] at hw
 rw [mem_union]
 rcases hw with l|⟨e,t⟩
 · exact Or.inl ((M.phase_zero _ _).mp (Nat.lt_one_iff.mp l))
 · exact Or.inr (mem_product.mpr
    ⟨(M.mem_central.mp ((M.phase_one _ _).mp e)).1,M.mem_young.mpr
     ((M.upper_mono.monotone (M.tick_fst t)).trans hy)⟩)
structure Roster (_M:Mesh r) (s:Stage r) (i:WithBot ι) where
 names:Option (Chair r) ↪ Label r i
 pick:r.Bin → Entry r
 fitsTime (j) : (pick j).time ≤ s.turn i
lemma Roster.ext {_M:Mesh r} {s:Stage r} {i:WithBot ι} {a₁ a₂:Roster _M s i}
  (h1:a₁.names=a₂.names) (h2:a₁.pick=a₂.pick):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Roster.mk.injEq]
 exact ⟨h1,h2⟩
namespace Roster
variable {M s} (R:M.Roster s i)
def win:=R.names none
def pad (p):=R.names (some p)
lemma win_ne (p):R.win≠R.pad p:=R.names.injective.ne (by simp)
lemma pad_injective:Function.Injective R.pad:=
 fun _ _ h ↦ Option.some.inj (R.names.injective h)
def probe (p:Chair r):=M.probe s i (R.pick p.1) p.2
def block (j:r.Bin):M.Pile i:=
 univ.biUnion (fun t ↦ tag (R.pad ⟨j,t⟩) (R.probe ⟨j,t⟩))
def pads (F:Finset r.Bin):M.Pile i:=
 F.biUnion R.block
lemma mem_block {j l z}:
  (l,z)∈R.block j ↔ ∃ t,l=R.pad ⟨j,t⟩∧z∈R.probe ⟨j,t⟩:=by
 simp [block,mem_tag]
lemma mem_pads {F l z}:
  (l,z)∈R.pads F ↔ ∃ p:Chair r,
   p.1∈F∧l=R.pad p∧z∈R.probe p:=by
 rw [pads,mem_biUnion]
 constructor
 · rintro ⟨j,h,m⟩; obtain ⟨t,m⟩:=R.mem_block.mp m; exact ⟨⟨j,t⟩,h,m⟩
 · rintro ⟨⟨j,t⟩,h,m⟩; exact ⟨j,h,R.mem_block.mpr ⟨t,m⟩⟩
lemma win_notMem (F z):(R.win,z)∉R.pads F:=by
 intro h; obtain ⟨p,_,e,_⟩:=R.mem_pads.mp h; exact R.win_ne p e
lemma disjoint_win (F T):Disjoint (R.pads F) (tag R.win T):=by
 rw [disjoint_left]; rintro ⟨l,z⟩ h m
 obtain ⟨rfl,_⟩:=mem_tag.mp m; exact R.win_notMem F z h
lemma pads_mono:Monotone R.pads:=fun _ _ h ↦ biUnion_subset_biUnion_of_subset_left _ h
lemma down (F):(R.pads F).Down:=
 Pile.down_biUnion (fun _ _ ↦ Pile.down_biUnion (fun _ _ ↦
  Pile.down_tag _ (M.early_probe ..)))
lemma blocks_disjoint {j k} (ne:j≠k):Disjoint (R.block j) (R.block k):=by
 rw [disjoint_left]; rintro ⟨l,z⟩ h m
 obtain ⟨t,rfl,_⟩:=R.mem_block.mp h
 obtain ⟨t',e,_⟩:=R.mem_block.mp m
 exact ne (congrArg (fun p:Chair r ↦ p.1) (R.pad_injective e))
lemma block_mass (j:r.Bin):
  (R.block j).mass s = ∑ t:Fin (seats r),(R.pick j).p i t.val:=by
 rw [block,Pile.mass_biUnion]
 · simp [Pile.mass_tag,probe,M.area_probe s (R.fitsTime j)]
 · intro t _ t' _ ne
   exact tag_ne (R.pad_injective.ne (fun e ↦ ne (by cases e; rfl)))
lemma mass (F):
  (R.pads F).mass s = ∑ j∈F, ∑ t:Fin (seats r),(R.pick j).p i t.val:=by
 rw [pads,Pile.mass_biUnion]
 · simp [R.block_mass]
 · exact fun _ _ _ _ ↦ R.blocks_disjoint
def plus (F:Finset r.Bin) (U:Finset (M.Site i)):M.Pile i:=R.pads F∪tag R.win U
lemma plus_mono {F G U T} (h:F⊆G) (k:U⊆T):R.plus F U⊆R.plus G T:=
 union_subset_union (R.pads_mono h) (tag_subset _ k)
lemma pads_sub (F U):R.pads F⊆R.plus F U:=subset_union_left
lemma win_mem {F U z}:(R.win,z)∈R.plus F U ↔ z∈U:=by
 simp [plus,R.win_notMem,mem_tag]
lemma plus_mass (F U):
  (R.plus F U).mass s=(R.pads F).mass s+M.area s i*U.card:=by
 rw [plus,Pile.mass_union s (R.disjoint_win ..),Pile.mass_tag]
lemma fits (F U):(R.plus F U).mass s≤1:=by
 refine (Pile.mass_mono s (R.plus_mono (subset_univ F) (subset_univ U))).trans ?_
 rw [R.plus_mass,card_univ,M.area_mul,R.mass]
 exact M.budget ..
lemma plus_ok (F) {U} (h:Early U):(R.plus F U).OK s:=
 ⟨(R.down F).union (Pile.down_tag _ h),R.fits F U⟩
lemma pads_ok (F):(R.pads F).OK s:=
 (R.plus_ok F M.early_empty).sub (R.pads_sub ..) (R.down F)
def late (F:Finset r.Bin) (b:r.Bin) (U:Finset (M.Site i)) (z:M.Site i):M.Key i:=
 ⟨R.win,R.plus F (U∪M.earlier b z)⟩
variable (F:Finset r.Bin) (b:r.Bin)
lemma late_ok {U z} (h:Early U) (hz:z∉U):(R.late F b U z).OK s z where
 down:=(R.plus_ok F (h.union (M.early_earlier b z))).down
 first _ f:=R.win_mem.mpr (mem_union_right _ (M.mem_earlier.mpr (M.stamp_mono b f)))
 new m:=(M.mem_earlier.mp ((mem_union.mp (R.win_mem.mp m)).resolve_left hz)).false
 fits:=le_trans (Pile.mass_mono s (Key.through_sub
  (R.plus_mono Subset.rfl (subset_univ _)) (R.win_mem.mpr (mem_univ _))))
  (R.fits ..)
lemma late_before (U) {z w} (h:M.stamp b z<M.stamp b w):
  (R.late F b U z).through z⊆(R.late F b U w).before:=
 Key.through_sub
  (R.plus_mono Subset.rfl (union_subset_union Subset.rfl
   (fun _ m ↦ M.mem_earlier.mpr ((M.mem_earlier.mp m).trans h))))
  (R.win_mem.mpr (mem_union_right _ (M.mem_earlier.mpr h)))
lemma late_apart (U) {z w} (ne:z≠w):
  Cmd.Apart (some (R.late F b U z)) (some (R.late F b U w)) z w:=
 (lt_or_gt_of_ne ((M.stamp_injective b i).ne ne)).imp
  (R.late_before F b U) (R.late_before F b U)
def key:=R.late F b ∅
lemma key_ok (z):(R.key F b z).OK s z:=R.late_ok F b M.early_empty (notMem_empty _)
lemma key_apart {z w} (ne:z≠w):
  Cmd.Apart (some (R.key F b z)) (some (R.key F b w)) z w:=
 R.late_apart F b ∅ ne
lemma key_eq (z):R.key F b z=⟨R.win,R.plus F (M.earlier b z)⟩:=by
 simp only [key,late,empty_union]
lemma late_central {U} (h:U⊆M.initial i) {z} (c:z∈M.central i b):
  R.late F b U z=R.key F b z:=by
 rw [R.key_eq,late,union_eq_right.mpr (h.trans (M.earlier_central c))]
lemma key_start (z):R.pads F⊆(R.key F b z).before:=R.pads_sub ..
lemma key_finish {z y} (c:z∈M.central i b) (h:M.upper z.2≤y):
  (R.key F b z).through z⊆R.plus F (M.initial i∪M.fresh i b y):=by
 rw [R.key_eq]
 exact Key.through_sub (R.plus_mono Subset.rfl (M.earlier_sub c h))
  (R.win_mem.mpr (mem_union_right _
   (mem_product.mpr ⟨(M.mem_central.mp c).1,M.mem_young.mpr h⟩)))
end Roster
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
namespace Game
variable {k:ℕ} {g:Game k}
def ticket (w:g.Candidate):g.Ticket:=⟨w.1,some w.2⟩
lemma Seat.fst_mono {p q:g.Seat} (h:p≤q):p.1≤q.1:=by
 cases h
 · exact le_of_lt ‹_›
 exact le_rfl
namespace Slip
variable (x:g.Slip)
def seat:=x.won.1
def block:=x.seat.1
def playTicket (p:g.Seat):g.Ticket:=⟨p,x.play p⟩
def pad (p:g.Seat):g.Ticket:=⟨p,if x.active p then none else x.play p⟩
lemma play_injective:Function.Injective x.playTicket:=
 fun _ _ e ↦ congrArg Sigma.fst e
lemma active_iff (p):x.active p ↔ x.playTicket p=ticket x.won:=by
 rcases x with ⟨⟨w,b⟩,f⟩
 simp only [active,ticket,playTicket]
 cases f p with
 | none => exact iff_of_false (by simp) (by rintro h; cases h)
 | some a =>
   simp only [Option.map_some]
   constructor <;> intro h <;> cases h <;> rfl
lemma seat_of_active {p} (h:x.active p):p=x.seat:=
 congrArg Sigma.fst ((x.active_iff p).mp h)
lemma pad_eq {p} (h : ¬ x.active p):x.pad p=x.playTicket p:=by
 rw [pad,ite_eq_right h]; rfl
lemma pad_ne (p):x.pad p≠ticket x.won:=by
 by_cases h:x.active p
 · rw [pad,ite_eq_left h,ticket]
   intro e; cases e
 · rwa [x.pad_eq h,Ne, ← x.active_iff]
def names:Option g.Seat ↪ g.Ticket where
 toFun o:=o.elim (ticket x.won) x.pad
 inj':=by
  rintro (_|p) (_|q) e
  · rfl
  · exact (x.pad_ne q e.symm).elim
  · exact (x.pad_ne p e).elim
  · exact congrArg some (congrArg Sigma.fst e)
end Slip
end Game
namespace Mesh
variable [LinearOrder ι] [Fintype ι]
structure Match (M:Mesh r) (s:Stage r) (P:M.Scheme s) (i:WithBot ι) where
 seat:(M.game s P i).Ticket ↪ Label r i
 pick:r.Bin → Entry r
 earlyTime (j):(pick j).time<s.turn i
 slip:(M.game s P i).Slip
lemma Match.ext {M:Mesh r} {s:Stage r} {P:M.Scheme s} {i:WithBot ι} {a₁ a₂:Match M s P i}
  (h1:a₁.seat=a₂.seat) (h2:a₁.pick=a₂.pick) (h3:a₁.slip=a₂.slip):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Match.mk.injEq]
 exact ⟨h1,h2,h3⟩
namespace Match
variable {M:Mesh r} {s:Stage r} {P:M.Scheme s} {i:WithBot ι} (x:M.Match s P i)
def roster:M.Roster s i:=
 ⟨x.slip.names.trans x.seat,x.pick,fun j ↦ (x.earlyTime j).le⟩
def play (p):=x.seat (x.slip.playTicket p)
def blocks:=Iic x.slip.block
lemma play_injective:Function.Injective x.play:=x.seat.injective.comp x.slip.play_injective
lemma active (p):x.slip.active p ↔ x.play p=x.roster.win:=
 (x.slip.active_iff p).trans x.seat.injective.eq_iff.symm
lemma pad {p} (h : ¬ x.slip.active p):x.play p=x.roster.pad p:=
 congrArg x.seat (x.slip.pad_eq h).symm
def sites (p:(M.game s P i).Seat):=x.roster.probe p
def special:Finset (M.Site i):=
 if x.slip.active x.slip.seat then x.sites x.slip.seat else ∅
lemma early (p):Early (x.sites p):=M.early_probe ..
lemma early_special:Early x.special:=by
 unfold special; split
 · exact x.early _
 · exact M.early_empty
lemma special_initial:x.special⊆M.initial i:=by
 unfold special; split
 · exact M.probe_initial s (x.earlyTime _) _
 · exact empty_subset _
lemma special_active {z} (h:z∈x.special):
  x.slip.active x.slip.seat∧z∈x.sites x.slip.seat:=by
 unfold special at h; split at h
 · exact ⟨‹_›,h⟩
 · exact (notMem_empty _ h).elim
lemma special_of_active {p} (h:x.slip.active p):x.special=x.sites p:=by
 obtain rfl:=x.slip.seat_of_active h; rw [special,ite_eq_left h]
lemma probe_mem {p} (hp:p≤x.slip.seat) {z} (hz:z∈x.sites p):
  (x.play p,z)∈x.roster.plus x.blocks x.special:=by
 by_cases h:x.slip.active p
 · rwa [(x.active p).mp h,x.roster.win_mem,x.special_of_active h]
 · exact x.roster.pads_sub _ _ (x.roster.mem_pads.mpr
    ⟨p,mem_Iic.mpr (Game.Seat.fst_mono hp),x.pad h,hz⟩)
def time (p:(M.game s P i).Seat) (z:M.Site i):=toLex (p,M.tick z)
def probe (p:(M.game s P i).Seat) (z:M.Site i):M.Key i where
 label:=x.play p
 before:=univ.filter fun a ↦ ∃ q,a.1=x.play q∧a.2∈x.sites q∧time q a.2<time p z
lemma before {p z l w}:
  (l,w)∈(x.probe p z).before ↔
   ∃ q,l=x.play q∧w∈x.sites q∧time q w<time p z:=by
 simp only [probe,mem_filter,mem_univ,true_and]
lemma time_le {p q:(M.game s P i).Seat} {z w} (h:time p z<time q w):p≤q:=by
 rcases Prod.Lex.toLex_lt_toLex.mp h with h|h
 · exact h.le
 exact h.1.le
lemma probe_sub {p} (hp:p≤x.slip.seat) {z} (hz:z∈x.sites p):
  (x.probe p z).through z⊆x.roster.plus x.blocks x.special:=by
 refine Key.through_sub ?_ (x.probe_mem hp hz)
 rintro ⟨l,w⟩ m
 obtain ⟨q,rfl,h,lt⟩:=x.before.mp m
 exact x.probe_mem ((time_le lt).trans hp) h
lemma probe_ok {p} (hp:p≤x.slip.seat) {z} (hz:z∈x.sites p):
  (x.probe p z).OK s z where
 down:=by
  intro l w w' m f
  obtain ⟨q,rfl,h,lt⟩:=x.before.mp m
  exact x.before.mpr ⟨q,rfl,x.early q h f,
   lt_trans (Prod.Lex.right q (M.tick_mono f)) lt⟩
 first _ f:=x.before.mpr ⟨p,rfl,x.early p hz f,Prod.Lex.right p (M.tick_mono f)⟩
 new:=by
  intro m
  obtain ⟨q,e,_,lt⟩:=x.before.mp m
  obtain rfl:p=q:=x.play_injective e
  exact lt.false
 fits:=(Pile.mass_mono s (x.probe_sub hp hz)).trans (x.roster.fits ..)
lemma probe_before {p q z w} (hz:z∈x.sites p) (h:time p z<time q w):
  (x.probe p z).through z⊆(x.probe q w).before:=by
 refine Key.through_sub ?_ (x.before.mpr ⟨p,rfl,hz,h⟩)
 rintro ⟨l,u⟩ m
 obtain ⟨t,e,h',lt⟩:=x.before.mp m
 exact x.before.mpr ⟨t,e,h',lt.trans h⟩
lemma probe_eq {y:M.Match s P i} (p z)
  (hd:x.pick=y.pick) (he:x.seat=y.seat)
  (h : ∀ q≤p,x.slip.play q=y.slip.play q):
  x.probe p z=y.probe p z:=by
 have sites (q):x.sites q=y.sites q:=by
  change M.probe s i (x.pick q.1) q.2=M.probe s i (y.pick q.1) q.2
  rw [hd]
 have play (q) (le:q≤p):x.play q=y.play q:=by
  simp only [play,Game.Slip.playTicket,h q le,he]
 suffices (x.probe p z).before=(y.probe p z).before from
  congrArg₂ Key.mk (play p le_rfl) this
 ext ⟨l,w⟩
 rw [x.before,y.before]
 exact exists_congr fun q ↦ by
  by_cases l:time q w<time p z
  · rw [sites,play q (time_le l)]
  · simp [l]
variable (b:r.Bin)
def late:=x.roster.late x.blocks b x.special
def target (z:M.Site i):M.Key i:=
 if z∈x.special then x.probe x.slip.seat z else x.late b z
lemma target_label (z):(x.target b z).label=x.roster.win:=by
 rw [target]
 split
 · rename_i h; exact (x.active _).mp (x.special_active h).1
 · rfl
lemma target_central {z} (h:z∈M.central i b):
  x.target b z=x.roster.key x.blocks b z:=by
 rw [target,ite_eq_right (fun m ↦ (M.mem_central.mp h).2 (x.special_initial m)),late]
 exact x.roster.late_central _ _ x.special_initial h
lemma target_initial (b') {z} (h:z∈M.initial i):
  x.target b z=x.target b' z:=by
 rw [target,target]
 split
 · rfl
 simp only [late,Roster.late,M.earlier_initial h b b']
lemma probe_target {p z} (hz:z∈x.sites p):
  x.probe p z=x.target b z ↔ x.slip.active p:=by
 constructor
 · intro e; rw [x.active,← x.target_label b z,← e]; rfl
 · intro a
   obtain rfl:=x.slip.seat_of_active a
   rw [target,ite_eq_left (by rwa [x.special_of_active a])]
lemma probe_late {p} (hp:p≤x.slip.seat) {z} (hz:z∈x.sites p) (w):
  (x.probe p z).through z⊆(x.late b w).before:=
 (x.probe_sub hp hz).trans (x.roster.plus_mono Subset.rfl subset_union_left)
def Used (z:M.Site i) (c:M.Cmd i):Prop:=
 (∃ p≤x.slip.seat,z∈x.sites p∧c=some (x.probe p z)) ∨
 z∉x.special∧c=some (x.late b z)
lemma used_target (z):x.Used b z (some (x.target b z)):=by
 rw [target]
 split
 · rename_i h; exact Or.inl ⟨_,le_rfl,(x.special_active h).2,rfl⟩
 · exact Or.inr ⟨‹_›,rfl⟩
variable {x b}
lemma Used.ok {z c} (h:x.Used b z c):c.OK s z:=by
 rcases h with ⟨p,hp,hz,rfl⟩ | ⟨hz,rfl⟩
 · exact x.probe_ok hp hz
 · exact x.roster.late_ok _ _ x.early_special hz
lemma Used.apart {z c w d} (h:x.Used b z c) (k:x.Used b w d)
  (ne : ¬(z=w∧c=d)):Cmd.Apart c d z w:=by
 rcases h with ⟨p,hp,hz,rfl⟩ | ⟨_,rfl⟩ <;>
  rcases k with ⟨q,hq,hw,rfl⟩ | ⟨_,rfl⟩
 · rcases lt_trichotomy (time p z) (time q w) with l | e | g
   · exact Or.inl (x.probe_before hz l)
   · obtain ⟨rfl,E⟩:=Prod.mk.inj (toLex.injective e)
     obtain rfl:=M.tick_injective i E
     exact (ne ⟨rfl,rfl⟩).elim
   · exact Or.inr (x.probe_before hw g)
 · exact Or.inl (x.probe_late b hp hz w)
 · exact Or.inr (x.probe_late b hq hw z)
 · exact x.roster.late_apart _ _ _ (by rintro rfl; exact ne ⟨rfl,rfl⟩)
end Match
end Mesh
end BSD.H.Restrict.Geo
end
section
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
section
variable {α β:Type} [LinearOrder α]
def run (z:β) (f:α → β → β) (F:Finset α):β:=
 (F.sort (· ≥ ·)).foldr f z
def Initial (F : Finset α) : Prop := ∀ ⦃i⦄, i ∈ F → ∀ ⦃j⦄, j < i → j ∈ F
variable (z:β) (f:α → β → β)
lemma run_empty:run z f ∅ = z:=by simp [run]
lemma run_max {F i} (h : ∀ j ∈ F, j < i) :
  run z f (insert i F)=f i (run z f F):=by
 rw [run,sort_insert _ (fun j m ↦ (h j m).le) (fun m ↦ (h _ m).false)]
 rfl
lemma run_congr {g:α → β → β} {F} (h : ∀ i∈F,f i=g i):
  run z f F=run z g F:=by
 induction F using Finset.induction_on_max with
 | empty => rw [run_empty,run_empty]
 | insert i F hi ih =>
   rw [run_max _ _ hi,run_max _ _ hi,h i (mem_insert_self ..),ih]
   exact fun j m ↦ h j (mem_insert_of_mem m)
variable [Fintype α]
def past (i : α) : Finset α := {j | j < i}
@[simp] lemma mem_past {i j : α} : j ∈ past i ↔ j < i := by simp [past]
lemma initial_past (i:α):Initial (past i):=
 fun _ h _ l ↦ mem_past.mpr (l.trans (mem_past.mp h))
lemma initial_univ:Initial (univ:Finset α):=fun _ _ _ _ ↦ mem_univ _
lemma Initial.induct {motive:Finset α → Prop} {F} (h:Initial F)
  (empty:motive ∅) (step : ∀ i,motive (past i) → motive (insert i (past i))):
  motive F:=by
 induction F using Finset.induction_on_max with
 | empty => exact empty
 | insert i F hi ih =>
   have e:F=past i:=by
    ext j; rw [mem_past]
    exact ⟨hi j,fun l ↦ (mem_insert.mp (h (mem_insert_self i F) l)).resolve_left l.ne⟩
   subst F
   exact step i (ih (initial_past i))
lemma run_step (i):run z f (insert i (past i))=f i (run z f (past i)):=
 run_max z f (fun _ ↦ mem_past.mp)
lemma telescope (g:Finset α → ℝ):
  ∑ i:α,(g (insert i (past i))-g (past i))=g univ-g ∅ := by
 suffices h : ∀ F,Initial F →
   ∑ i∈F,(g (insert i (past i))-g (past i))=g F-g ∅ from h _ initial_univ
 intro F hf
 refine hf.induct (motive:=fun F ↦ ∑ i∈F,(g (insert i (past i))-g (past i))=g F-g ∅) ?_ ?_
 · simp
 · intro i ih; rw [sum_insert (by simp),ih]; ring
end
namespace Mesh
variable [LinearOrder ι] [Fintype ι]
structure Trail (M:Mesh r) where
 pixel:M.Pixel
 cmd : ∀ i,M.Cmd i
lemma Trail.ext {M:Mesh r} {a₁ a₂:Trail M}
  (h1:a₁.pixel=a₂.pixel) (h2:a₁.cmd=a₂.cmd):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Trail.mk.injEq]
 exact ⟨h1,h2⟩
namespace Trail
variable {M:Mesh r}
def site (p:M.Trail):=M.site p.pixel
def OK (p:M.Trail) (s:Stage r):Prop:=
 ∀ i,(p.cmd i).OK s (p.site i)
def Same (p q:M.Trail) (i:WithBot ι):Prop:=p.site i=q.site i∧p.cmd i=q.cmd i
def Pair (p q:M.Trail):Prop:=
 ∀ i, (∀ l < i, p.Same q l) → ¬ p.Same q i →
  Cmd.Apart (p.cmd i) (q.cmd i) (p.site i) (q.site i)
lemma ext_same {p q:M.Trail} (h : ∀ i,p.Same q i):p=q:=
 Trail.ext (M.pixel_ext (fun i ↦ (h i).1)) (funext fun i ↦ (h i).2)
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (p:M.Trail) (V:Venue r I X) (s:Stage r)
def node:=
 run (Slab.root V) (fun i S ↦ S.step V s (p.site i) (p.cmd i))
def chord:=(p.node V s univ).toChord
lemma node_empty:p.node V s ∅ = Slab.root V:=run_empty ..
lemma node_step (i):
  p.node V s (insert i (past i)) =
   (p.node V s (past i)).step V s (p.site i) (p.cmd i):=run_step ..
lemma node_congr {q:M.Trail} {t:Stage r} {F}
  (h : ∀ i∈F,p.Same q i) (he : ∀ i∈F,s.face i=t.face i):
  p.node V s F=q.node V t F:=by
 apply run_congr
 intro i m; funext S
 rw [(h i m).1,(h i m).2,S.step_congr V s (he i m)]
structure Sound (F:Finset (WithBot ι)) (S:Slab I X):Prop where
 good:⊥∈F → S.Good V
 len:S.len=size (⊤:X) * ∏ i∈F,M.area s i
 lo (i):S.frame.lo i=if i∈F then (p.cmd i).lo s (p.site i) else 0
 hi (i):S.frame.hi i=if i∈F then (p.cmd i).hi s (p.site i) else 1
 box:⊥∈F → S.frame.B=Slab.box s (p.site ⊥) (p.cmd ⊥)
 paint (i:ι):(i:WithBot ι)∈F → S.frame.P i=V.paint i (p.cmd i).label
lemma Sound.start {i} (h:p.Sound V s (past i) (p.node V s (past i))):
  (p.node V s (past i)).Start V i:=by
 cases i with
 | bot =>
   rw [show past (⊥:WithBot ι) = ∅ by ext; simp,node_empty]
   rfl
 | coe i =>
   exact ⟨h.good (mem_past.mpr (WithBot.bot_lt_coe i)),
    by simpa using h.lo i,by simpa using h.hi i⟩
private lemma update {i} {S:Slab I X} (h:S.Start V i):
  (S.step V s (p.site i) (p.cmd i)).frame.lo =
    Function.update S.frame.lo i ((p.cmd i).lo s (p.site i)) ∧
  (S.step V s (p.site i) (p.cmd i)).frame.hi =
    Function.update S.frame.hi i ((p.cmd i).hi s (p.site i)):=by
 cases i with
 | bot => change S=Slab.root V at h; subst S; exact ⟨rfl,rfl⟩
 | coe i => exact ⟨rfl,rfl⟩
variable {s} [CompleteSpace X]
lemma OK.sound {p:M.Trail} (hp:p.OK s) {F} (h:Initial F):
  p.Sound V s F (p.node V s F):=by
 apply h.induct (motive:=fun F ↦ p.Sound V s F (p.node V s F))
 · rw [node_empty]
   constructor <;> simp [Slab.root,Chord.len,Frame.full]
 · intro i ih
   rw [node_step]
   have st:=ih.start
   constructor
   · exact fun _ ↦ st.good (hp i)
   · rw [st.step_len (hp i),ih.len,prod_insert (by simp)]
     ring
   · intro j
     rw [(p.update V s st).1]
     obtain rfl|ne:=eq_or_ne j i
     · simp
     · rw [Function.update_of_ne ne,ih.lo]; simp [ne]
   · intro j
     rw [(p.update V s st).2]
     obtain rfl|ne:=eq_or_ne j i
     · simp
     · rw [Function.update_of_ne ne,ih.hi]; simp [ne]
   · intro _
     cases i
     · rfl
     · exact ih.box (mem_past.mpr (WithBot.bot_lt_coe _))
   · intro j m
     cases i with
     | bot => simp at m
     | coe i =>
       rw [Slab.step_coe]
       simp only [Frame.step]
       obtain rfl|ne:=eq_or_ne j i
       · rw [Function.update_self]
       · rw [Function.update_of_ne ne,ih.paint]
         exact (mem_insert.mp m).resolve_left (by simpa using ne)
variable {p}
lemma OK.start (hp:p.OK s) (i):
  (p.node V s (past i)).Start V i:=(hp.sound V (initial_past i)).start
lemma OK.node_len_pos (hp:p.OK s) {F} (h:Initial F):
  0<(p.node V s F).len:=by
 rw [(hp.sound V h).len]
 exact mul_pos V.good.mass (prod_pos (fun i _ ↦ M.area_pos ..))
lemma OK.le (hp:p.OK s):(p.chord V s).base≤(p.chord V s).tip:=
 ((hp.sound V initial_univ).good (mem_univ _)).le
lemma OK.len (hp:p.OK s):
  (p.chord V s).len=size (⊤:X)*M.vol s:=
 (hp.sound V initial_univ).len
lemma Pair.apart {q:M.Trail} (h:p.Pair q)
  (hp:p.OK s) (hq:q.OK s) (ne:p≠q):
  (p.chord V s).Apart (q.chord V s):=by
 let R F := ¬ (∀ i∈F,p.Same q i) →
  (p.node V s F).Apart (q.node V s F).toChord
 suffices R univ from this (fun e ↦ ne (ext_same (fun i ↦ e i (mem_univ _))))
 refine initial_univ.induct (motive:=R) ?_ ?_
 · exact fun e ↦ (e (by simp)).elim
 · intro i ih e
   rw [p.node_step,q.node_step]
   by_cases x : ∀ j∈past i,p.Same q j
   · rw [← p.node_congr V s x (t:=s) (by simp)]
     exact (hp.start V i).apart (hp i)
      (h i (by simpa using x) (fun y ↦ e (by simp only [forall_mem_insert]; exact ⟨y,x⟩)))
   · have a:=(hp.start V i).within (hp i)
     have b:=(hq.start V i).within (hq i)
     exact Or.imp (fun r ↦ a.2.trans (r.trans b.1))
      (fun r ↦ b.2.trans (r.trans a.1)) (ih x)
def Targets (p:M.Trail) (L : ∀ i,Label r i):Prop:=
 ∀ i k,p.cmd i=some k → k.label=L i
lemma OK.exchange (hp:p.OK s)
  {L : ∀ i,Label r i} (ht:p.Targets L)
  (P:I.Pattern) (hP : ∀ i,P i=V.paint i (some (L i)))
  (y:WithBot ι → ℝ) (hy:Cube y)
  (ey : ∀ i,y i=M.upper (p.pixel.1 i)*extent s i)
  {b c} (hb:M.Band b c p.pixel):
  (p.chord V s).tip≤(p.chord V s).base ⊔
   V.g.jacket V.tint (band s (L ⊥) b c) P y:=by
 let S:=p.node V s univ
 have sm:=hp.sound V initial_univ
 have g:S.Good V:=sm.good (mem_univ _)
 obtain ⟨k,hk⟩ : ∃ k,p.cmd ⊥=some k:=by
  cases e:p.cmd ⊥ with
  | some k => exact ⟨_,rfl⟩
  | none =>
    have u:=hp ⊥
    rw [e] at u
    exact (u rfl).elim
 have box:S.frame.B=M.column s (L ⊥) p.pixel.2:=by
  change (p.node V s univ).frame.B=_
  rw [sm.box (mem_univ _),hk, ← ht ⊥ k hk]
  rfl
 have exch:S.frame.roof V ≤
   S.frame.rim V⊔V.g.jacket V.tint S.frame.B P y:=by
  apply g.frame.exchange P hy
  · change (p.node V s univ).frame.hi ⊥≤_
    rw [sm.hi,ite_eq_left (mem_univ _),ey,hk]
    exact le_rfl
  · intro i
    unfold S
    rw [sm.paint i (mem_univ _),sm.lo,sm.hi,ite_eq_left (mem_univ _),
      ite_eq_left (mem_univ _),hP,ey]
    cases e:p.cmd (i:WithBot ι) with
    | some k =>
      rw [← ht i k e]
      exact Or.inl ⟨rfl,le_rfl⟩
    | none =>
      right
      refine ⟨fun c hc ↦ (V.inj hc i).ne (show none≠some (L i) by simp),?_⟩
      rw [Cmd.lo,Option.elim_none,sub_sub_cancel]
      exact le_rfl
 change S.tip≤_
 rw [g.tip]
 exact sup_le le_sup_left (exch.trans (sup_le_sup g.rim
  (V.good.jacket_le (by rfl) (box.le.trans (M.column_band s (L ⊥) hb))
   (M.band_placed ..).usable hy.1 le_rfl hy.2 (by simp))))
end Trail
end Mesh
end BSD.H.Restrict.Geo
end
section
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
abbrev Shuffle (r:Round ι) (i:WithBot ι):=
 Equiv.Perm (Label r i)
abbrev Seed (r:Round ι) := ∀ i,Shuffle r i
abbrev Labels (r:Round ι) := ∀ i,Label r i
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) [M.Sharp] (s:Stage r) (P:M.Scheme s)
variable (e:Seed r) (p:Page (M.game s P))
def labels (w : ∀ i,(M.game s P i).Candidate):Labels r:=
 fun i ↦ (e i) (M.ticket s P i (Game.ticket (w i)))
def plan (y:M.Ages) (i):M.Match s P i where
 seat:=(M.ticket s P i).trans (e i).toEmbedding
 pick:=P.pick i y
 earlyTime:=P.small i y
 slip:=p.slip i
def target (x:M.Pixel):M.Trail:=
 ⟨x,fun i ↦ if M.Active p.bin x i then
  some ((M.plan s P e p x.1 i).target p.bin (M.site x i)) else none⟩
def test (i) (a:(M.game s P i).Seat) (x:M.Pixel):M.Trail:=
 ⟨x,Function.update (M.target s P e p x).cmd i
  (some ((M.plan s P e p x.1 i).probe a (M.site x i)))⟩
def Mask (i) (a:(M.game s P i).Seat) (x:M.Pixel):Prop:=
 a≤(p.wins i).1∧M.Probe s P p.bin i a x
def Used (t:M.Trail):Prop:=
 ∀ i,if M.Active p.bin t.pixel i then
  (M.plan s P e p t.pixel.1 i).Used p.bin (t.site i) (t.cmd i) else t.cmd i=none
lemma target_active {x i} (h:M.Active p.bin x i):
  (M.target s P e p x).cmd i=some ((M.plan s P e p x.1 i).target p.bin (M.site x i)):=
 ite_eq_left h
lemma target_inactive {x i} (h : ¬ M.Active p.bin x i):
  (M.target s P e p x).cmd i=none:=
 ite_eq_right h
lemma test_cmd (i a x):
  (M.test s P e p i a x).cmd i=some ((M.plan s P e p x.1 i).probe a (M.site x i)):=
 Function.update_self ..
lemma test_other (i a x) {j} (h:j≠i):
  (M.test s P e p i a x).cmd j=(M.target s P e p x).cmd j:=
 Function.update_of_ne h _ _
lemma used_target (x):M.Used s P e p (M.target s P e p x):=by
 intro i
 split
 · rename_i h
   change M.Active p.bin x i at h
   rw [M.target_active s P e p h]; exact Match.used_target ..
 · rename_i h; exact M.target_inactive s P e p h
lemma targets (x):(M.target s P e p x).Targets (M.labels s P e p.wins):=by
 intro i k h
 by_cases a:M.Active p.bin x i
 · rw [M.target_active s P e p a] at h; cases h
   exact (M.plan s P e p x.1 i).target_label ..
 rw [M.target_inactive s P e p a] at h; cases h
variable {M s P e p}
lemma Mask.used (e:Seed r) {i a x} (h:M.Mask s P p i a x):
  M.Used s P e p (M.test s P e p i a x):=by
 intro j
 obtain rfl|ne:=eq_or_ne j i
 · rw [ite_eq_left (by exact h.2.1)]
   exact Or.inl ⟨a,h.1,h.2.2,M.test_cmd ..⟩
 rw [M.test_other s P e p i a x ne]
 exact M.used_target s P e p x j
lemma Used.ok {t} (h:M.Used s P e p t):t.OK s:=by
 intro i; specialize h i
 split at h
 · exact h.ok
 · rw [h]
   rename_i n
   exact fun eq ↦ n (eq.symm ▸ M.active_bot _ _)
lemma Used.pair {t t'} (h:M.Used s P e p t) (k:M.Used s P e p t'):t.Pair t':=by
 intro i eq ne
 specialize h i; specialize k i
 rw [M.active_congr _ (fun l hl ↦ (eq l hl).1)] at h
 split_ifs at h k
 · have hp:M.plan s P e p t.pixel.1 i=M.plan s P e p t'.pixel.1 i:=by
    refine Match.ext rfl (P.predict i ?_) rfl
    exact fun l hl ↦ congrArg Prod.snd (eq l hl).1
   rw [← hp] at k
   exact h.apart k ne
 · rw [h,k]; exact fun e ↦ ne ⟨e,h.trans k.symm⟩
lemma Mask.target (e:Seed r) {i a x} (h:M.Mask s P p i a x):
  M.test s P e p i a x=M.target s P e p x ↔ (p.slip i).active a:=by
 have iff:(M.test s P e p i a x).cmd i=(M.target s P e p x).cmd i ↔
   (p.slip i).active a:=by
  rw [M.test_cmd,M.target_active s P e p h.2.1,Option.some.injEq]
  exact (M.plan s P e p x.1 i).probe_target p.bin h.2.2
 refine Iff.trans ⟨fun e ↦ by rw [e],fun e ↦ Trail.ext rfl (funext fun j ↦ ?_)⟩ iff
 obtain rfl|ne:=eq_or_ne j i
 · exact e
 exact M.test_other _ _ _ _ _ _ _ ne
lemma Mask.separate (e:Seed r) {i j a b x} (ha:M.Mask s P p i a x) (hb:M.Mask s P p j b x)
  (hne:(⟨i,a⟩:Σ l,(M.game s P l).Seat)≠⟨j,b⟩):
  M.test s P e p i a x≠M.test s P e p j b x:=by
 rcases lt_trichotomy i j with l|rfl|g
 · exact (ha.2.higher l hb.2.1).elim
 · intro eq; have h:=congrArg (fun t:M.Trail ↦ t.cmd i) eq
   rw [M.test_cmd,M.test_cmd,Option.some.injEq] at h
   obtain rfl:a=b:=(M.plan s P e p x.1 i).play_injective (congrArg Key.label h)
   exact hne rfl
 · exact (hb.2.higher g ha.2.1).elim
variable (M s P e) {q:Page (M.game s P)}
lemma plan_congr {y:M.Ages} {i} (h:p.slip i=q.slip i):
  M.plan s P e p y i=M.plan s P e q y i:=by rw [plan,plan,h]
lemma target_pilot (h:p.slip ⊥=q.slip ⊥) {x} (hx:M.Pilot x):
  M.target s P e p x=M.target s P e q x:=by
 refine Trail.ext rfl (funext fun i ↦ ?_)
 obtain rfl|lt:=(bot_le (a:=i)).eq_or_lt
 · rw [M.target_active _ _ _ _ (M.active_bot _ _),M.target_active _ _ _ _ (M.active_bot _ _),
    M.plan_congr s P e h,
    (M.plan s P e q x.1 ⊥).target_initial p.bin q.bin (M.pilot_initial hx)]
 · rw [M.target_inactive _ _ _ _ (hx.higher _ lt),M.target_inactive _ _ _ _ (hx.higher _ lt)]
omit [M.Sharp] in
lemma mask_congr (i a) (hp:a≤(p.wins i).1) (hq:a≤(q.wins i).1)
  (hb:i≠⊥ → p.bin=q.bin):
  M.Mask s P p i a=M.Mask s P q i a:=by
 ext x
 rw [Mask,Mask,and_iff_right hp,and_iff_right hq]
 obtain rfl|ne:=eq_or_ne i ⊥
 · erw [M.probe_bot,M.probe_bot]
 rw [hb ne]
lemma test_congr {i a x}
  (hp:M.Mask s P p i a x) (hq:M.Mask s P q i a x)
  (hb:i≠⊥ → p.bin=q.bin)
  (past : ∀ j < i, p.slip j = q.slip j)
  (play : ∀ l≤a,(p.slip i).play l=(q.slip i).play l):
  M.test s P e p i a x=M.test s P e q i a x:=by
 refine Trail.ext rfl (funext fun j ↦ ?_)
 obtain rfl|ne:=eq_or_ne j i
 · rw [M.test_cmd,M.test_cmd,Option.some.injEq]
   exact Match.probe_eq _ _ _ rfl rfl play
 rw [M.test_other _ _ _ _ _ _ _ ne,M.test_other _ _ _ _ _ _ _ ne]
 rcases lt_or_gt_of_ne ne with l|g
 · simp only [target,M.plan_congr s P e (past j l),hb (bot_le.trans_lt l).ne']
 · rw [M.target_inactive _ _ _ _ (hp.2.higher g),M.target_inactive _ _ _ _ (hq.2.higher g)]
instance (i:WithBot ι):Finite (M.Key i):=
 .of_surjective (Function.uncurry Key.mk) (by rintro ⟨l,b⟩; exact ⟨(l,b),rfl⟩)
instance:Finite M.Trail:=
 .of_surjective (Function.uncurry Trail.mk) (by rintro ⟨x,c⟩; exact ⟨(x,c),rfl⟩)
instance:Fintype M.Trail:=Fintype.ofFinite _
open P2 SharedCat Primary
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (V:Venue r I X)
def cuts (p:Page (M.game s P)):Finset X:=
 (univ.filter (M.Used s P e p)).biUnion fun t ↦ {(t.chord V s).base,(t.chord V s).tip}
lemma mem_cuts {a}:
  a∈M.cuts s P e V p ↔ ∃ t,M.Used s P e p t ∧
   (a=(t.chord V s).base∨a=(t.chord V s).tip):=by simp [cuts]
lemma chain [CompleteSpace X] (p:Page (M.game s P)):
  IsChain (· ≤ ·) (M.cuts s P e V p:Set X):=by
 intro a ha b hb _
 obtain ⟨t,ht,h⟩:=(M.mem_cuts s P e V).mp ha
 obtain ⟨u,hu,k⟩:=(M.mem_cuts s P e V).mp hb
 have lt:=ht.ok.le V
 have lu:=hu.ok.le V
 obtain rfl|ne:=eq_or_ne t u
 · rcases h with rfl|rfl <;> rcases k with rfl|rfl
   · exact Or.inl le_rfl
   · exact Or.inl lt
   · exact Or.inr lt
   · exact Or.inl le_rfl
 have bt:a∈Set.Icc (t.chord V s).base (t.chord V s).tip:=by
  rcases h with rfl|rfl
  · exact ⟨le_rfl,lt⟩
  · exact ⟨lt,le_rfl⟩
 have bu:b∈Set.Icc (u.chord V s).base (u.chord V s).tip:=by
  rcases k with rfl|rfl
  · exact ⟨le_rfl,lu⟩
  · exact ⟨lu,le_rfl⟩
 exact Or.imp (fun l ↦ bt.2.trans (l.trans bu.1)) (fun l ↦ bu.2.trans (l.trans bt.1))
  ((ht.pair hu).apart V ht.ok hu.ok ne)
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary Mesh
variable [LinearOrder ι] [Fintype ι]
namespace Mesh
variable (M:Mesh r) (s:Stage r)
lemma tag_fit (i) (l) (T:Finset (M.Site i)):
  (tag l T).mass s≤1:=by
 rw [Pile.mass_tag]
 calc
  _≤M.area s i*Fintype.card (M.Site i):=
   mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ T) (M.area_pos s i).le
  _≤2*s.v i:=(M.area_mul s i).le.trans (M.areaAll_upper s i)
  _≤1:=by nlinarith [M.ok.v_le s i,r.ε_pos,r.ε_le]
lemma rectangleOK (i l) (C:Finset (M.Col i)) (y):
  (tag l (C ×ˢ M.young y)).OK s:=
 ⟨Pile.down_tag l (M.early_product C y),M.tag_fit ..⟩
end Mesh
namespace Slab
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable (S:Slab I X) (V:Venue r I X) (M:Mesh r) (s:Stage r)
def intrinsic {i}:Label r i → ℝ → ℝ → r.Bin → X:=
 WithBot.recBotCoe
  (fun l d w b ↦ V.g.pad V.tint (tube r l (window r b) d w))
  (fun i l d _ _ ↦ S.frame.cut V i (some l) d) i
lemma intrinsic_coe (i:ι) (l:Label r i) (d w b):
  S.intrinsic V l d w b=S.frame.cut V i (some l) d:=rfl
lemma intrinsic_bot (l:Label r ⊥) (d w b):
  S.intrinsic V l d w b=V.g.pad V.tint (tube r l (window r b) d w):=rfl
variable [CompleteSpace X]
namespace Start
variable {S V}
lemma rectangle_bot (h:S.Start V ⊥) (l)
  {T} (ht:M.Valid T) (htp:0<T.len)
  {y} (hy:M.Point y) (yp:0<y):
  S.take V s (tag l (M.cols ⊥ T ×ˢ M.young y)) =
   S.base⊔V.g.pad V.tint (region s l T y):=by
 have p:=M.region_placed s l (ht.fits htp) ⟨yp,hy.le⟩
 apply eq_of_le_of_size_eq
 · rw [take]
   refine sup_le_sup le_rfl (iSup₂_le ?_)
   rintro ⟨l',c,a⟩ h
   obtain ⟨rfl,m⟩:=mem_tag.mp h
   obtain ⟨hc,ha⟩:=mem_product.mp m
   rw [mark_bot]
   change V.ray (M.column s l' c) (M.upper a)≤_
   have q:=M.column_placed s l' c
   rw [V.ray_of_pos q.usable (M.upper_pos _) (M.upper_le _)]
   apply V.good.pad_le (by rfl) _ p.usable
   rw [FreqBox.le_iff,FreqBox.band_subset]
   simp only [FreqBox.resize_x,FreqBox.resize_y,FreqBox.resize_h,
    q.x,q.y,q.h,p.x,p.y,p.h,mul_one]
   have le:=M.mem_cols.mp hc
   exact ⟨⟨by gcongr; exact s.ℓ_pos.le; exact le.1,by gcongr; exact s.ℓ_pos.le; exact le.2⟩,
    mul_le_mul_of_nonneg_left (M.mem_young.mp ha) s.h_pos.le⟩
 · have x:=h.take_size (M.rectangleOK s _ l (M.cols ⊥ T) y)
   rw [Pile.mass_tag,card_product,Nat.cast_mul,M.cols_card ht,M.young_card hy,M.area_bot] at x
   change S=root V at h; subst S
   simp only [root,Chord.len,size_bot,sub_zero] at x ⊢
   rw [x]
   simp only [bot_sup_eq,V.good.pad_size _ p.usable, ← V.tint_eq]
   rw [show M.step*M.step*s.v ⊥*(T.len*M.n*(y*M.n)) =
    s.v ⊥*T.len*y by
     linear_combination (s.v ⊥*T.len*y)*(M.step*M.n+1)*M.step_mul]
   rw [← p.μ]
   ring
lemma rectangle_coe {i:ι} (h:S.Start V i) (l T) {y} (hy:M.Point y):
  S.take V s (tag l (M.cols i T ×ˢ M.young y)) =
   S.base⊔S.frame.cut V i (some l) (y*s.v i):=by
 apply eq_of_le_of_size_eq
 · rw [take]
   refine sup_le_sup le_rfl (iSup₂_le ?_)
   rintro ⟨l',c,a⟩ m
   obtain ⟨rfl,m'⟩:=mem_tag.mp m
   exact h.mark_mono s (l',c) (M.upper_pos _).le
    (M.mem_young.mp (mem_product.mp m').2) hy.le
 · rw [← sub_left_inj (a:=size S.base),h.take_size (M.rectangleOK ..),
    h.1.single h.2 (some l) ⟨mul_nonneg hy.nonneg (M.ok.v_pos s i).le,
     (mul_le_of_le_one_left (M.ok.v_pos s i).le hy.le).trans (M.extent_le s i)⟩,
    Pile.mass_tag,card_product,M.cols_coe,card_univ,Fintype.card_unique,
    one_mul,M.young_card hy,M.area_coe]
   linear_combination (S.len*y*s.v i)*M.step_mul
lemma take_probe {i} (h : S.Start V i) (l) {a : Entry r} (ha : a.time ≤ s.turn i) (d) :
  S.take V s (tag l (M.probe s i a d)) =
   S.base⊔S.intrinsic V l (a.depth i d) a.width a.bin:=by
 rw [probe]
 cases i with
 | bot =>
   rw [h.rectangle_bot M s l (M.mini_valid s ha) (mini_len_pos ..)
    (M.probe_point s ha d) (M.probeDepth_pos ..),mini_region,intrinsic_bot]
 | coe i =>
   rw [h.rectangle_coe M s l _ (M.probe_point s ha d),intrinsic_coe,probeDepth,s.v_coe,
    div_mul_cancel₀ _ (s.depth_pos ..).ne']
end Start
end Slab
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
open P2 SharedCat Primary
def Shuffle.relabel {i:WithBot ι} (e:Equiv.Perm (Label r i)):Equiv.Perm (Shuffle r i) where
 toFun h:=e.trans h
 invFun h:=e.symm.trans h
 left_inv _:=Equiv.ext fun _ ↦ by simp
 right_inv _:=Equiv.ext fun _ ↦ by simp
abbrev ListPad (r:Round ι):=r.Bin → Entry r
def ByTime (A:ListPad r) (n:ℕ) := ∀ j,(A j).time≤n
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) (s:Stage r)
variable {i:WithBot ι}
variable {A B:ListPad r}
def ref (h:ByTime A (s.turn i)) (e:Shuffle r i):M.Roster s i:=
 ⟨(M.stock i).trans e.toEmbedding,A,h⟩
lemma Scheme.byTime {M:Mesh r} {s} (P:M.Scheme s) (i y):
  ByTime (P.pick i y) (s.turn i):=
 fun _ ↦ (P.small ..).le
lemma realize [M.Sharp] (P:M.Scheme s) (p:Page (M.game s P)):
  ∃ σ:Equiv.Perm (Seed r),
   ∀ u i y,(M.plan s P u p y i).roster=M.ref s (P.byTime i y) ((σ u) i):=by
 choose π h using fun i ↦ Equiv.Perm.exists_extending_pair _ _
  (M.stock i).injective ((p.slip i).names.trans (M.ticket s P i)).injective
 exact ⟨Equiv.piCongrRight (fun i ↦ Shuffle.relabel (π i)),fun u i y ↦
  Roster.ext (by ext x:1; exact congrArg (u i) (h i x).symm) rfl⟩
lemma exchange (h:ByTime A (s.turn i)) (c:Chair r):
  ∃ σ:Equiv.Perm (Shuffle r i), ∀ e,
   (M.ref s h (σ e)).pads (past c.1)=(M.ref s h e).pads (past c.1) ∧
   (M.ref s h (σ e)).win=(M.ref s h e).pad c:=by
 let f:=M.stock i
 let x:=f none
 let y:=f (some c)
 let σ:=Shuffle.relabel (Equiv.swap x y)
 refine ⟨σ,fun e ↦ ⟨?_,congrArg e (Equiv.swap_apply_left x y)⟩⟩
 apply biUnion_congr rfl
 intro k hk
 have ne:=(mem_past.mp hk).ne
 apply biUnion_congr rfl
 intro t _
 have pd:(M.ref s h (σ e)).pad ⟨k,t⟩=(M.ref s h e).pad ⟨k,t⟩:=by
  change e (Equiv.swap x y (f _))=_
  rw [Equiv.swap_apply_of_ne_of_ne]
  · rfl
  · exact f.injective.ne (by simp)
  · exact f.injective.ne (fun hh ↦ ne (congrArg (fun c:Chair r ↦ c.1) (Option.some.inj hh)))
 rw [pd]
 rfl
variable {s} {t:Stage r}
lemma probe_congr (h:s.face i=t.face i) (j d):
  M.probe s i j d=M.probe t i j d:=by
 cases i with
 | bot => simp only [probe,mini,probeDepth,Stage.ℓ,Stage.depth,Stage.turn,h]
 | coe i => simp only [probe,M.cols_coe,probeDepth,Stage.depth,Stage.turn,h]
lemma pads_congr (ha:ByTime A (s.turn i)) (hb:ByTime B (t.turn i))
  (e:Shuffle r i) (h:s.face i=t.face i) {F}
  (eq : ∀ j∈F,A j=B j):
  (M.ref s ha e).pads F=(M.ref t hb e).pads F:=by
 refine biUnion_congr rfl (fun j hj ↦ biUnion_congr rfl (fun c _ ↦ ?_))
 exact congrArg (tag ((M.ref s ha e).pad ⟨j,c⟩)) (show M.probe s i (A j) c=M.probe t i (B j) c
  by rw [M.probe_congr h,eq j hj])
lemma key_congr (ha:ByTime A (s.turn i)) (hb:ByTime B (t.turn i))
  (e:Shuffle r i) (h:s.face i=t.face i) (eq:A=B) (F b z):
  (M.ref s ha e).key F b z=(M.ref t hb e).key F b z:=by
 rw [Roster.key_eq,Roster.key_eq,Roster.plus,Roster.plus,
  M.pads_congr ha hb e h (fun j _ ↦ congrFun eq j)]
 rfl
variable {I:P2.Primary.Ink ι} {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
 (S:Slab I X) (V:Venue r I X)
def vault (e:Shuffle r i) (A:ListPad r) (F:Finset r.Bin):=
 S.base ⊔ ⨆ (c:Chair r) (_:c.1∈F),
  S.intrinsic V (e (M.stock i (some c))) ((A c.1).depth i c.2) (A c.1).width (A c.1).bin
lemma endpoint [CompleteSpace X] (h:S.Start V i) (ha:ByTime A (s.turn i))
  (e:Shuffle r i) (F):
  S.take V s ((M.ref s ha e).pads F)=M.vault S V e A F:=by
 apply le_antisymm
 · refine sup_le le_sup_left (iSup₂_le ?_)
   rintro ⟨l,z⟩ m
   obtain ⟨c,hc,rfl,mc⟩:=(M.ref s ha e).mem_pads.mp m
   refine (S.mark_take V s (P:=tag _ (M.probe s i (A c.1) c.2))
    (mem_tag.mpr ⟨rfl,mc⟩)).trans ?_
   rw [h.take_probe M s _ (ha c.1)]
   exact sup_le_sup le_rfl (le_iSup₂_of_le c hc le_rfl)
 · refine sup_le (S.base_take ..) (iSup₂_le fun c hc ↦ ?_)
   refine le_trans (le_sup_right (a:=S.base)) ?_
   rw [← h.take_probe M s _ (ha c.1)]
   refine S.take_mono V s ?_
   rintro ⟨l,z⟩ m
   exact (M.ref s ha e).mem_pads.mpr ⟨c,hc,mem_tag.mp m⟩
end Mesh
end BSD.H.Restrict.Geo
end
section
open NumberField
open scoped TensorProduct
namespace BSD.H.Model
variable (R:Type) [CommRing R]
variable (K:Type) [Field K]
variable (I:Type)
abbrev Work:=I → R ⊗[ℤ] 𝓞 K
namespace Work
def enter:(I → 𝓞 K) →+ Work R K I where
 toFun x i:=(1:R) ⊗ₜ[ℤ] x i
 map_add' _ _:=funext fun _ => TensorProduct.tmul_add ..
 map_zero':=funext fun _ => TensorProduct.tmul_zero ..
lemma enter_apply (x i):enter R K I x i=(1:R) ⊗ₜ[ℤ] x i:=rfl
variable [Finite I]
def basis:(R ⊗[ℤ] (I → 𝓞 K)) ≃ₗ[R] Work R K I:=by
 classical
 letI:=Fintype.ofFinite I
 exact TensorProduct.piRight ℤ R R _
lemma basis_one (x):basis R K I (1 ⊗ₜ x)=enter R K I x:=rfl
variable {K I}
@[simp] lemma basis_symm_enter (x):
  (basis R K I).symm (enter R K I x)=1 ⊗ₜ x:=by rw [← basis_one]; exact LinearEquiv.symm_apply_apply ..
lemma induction {P:Work R K I → Prop}
  (start : ∀ x,P (enter R K I x))
  (add : ∀ x y,P x → P y → P (x+y))
  (smul : ∀ (a:R) x,P x → P (a•x))
  (x):P x:=by
 obtain ⟨x,rfl⟩:=(basis R K I).surjective x
 induction x with
 | add x y h g => rw [map_add]; exact add _ _ h g
 | tmul a x =>
   rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul',map_smul,basis_one]
   exact smul _ _ (start x)
variable {L J:Type} [Field L] [Finite J]
variable (f:(I → 𝓞 K) →+ (J → 𝓞 L))
def act:Work R K I →ₗ[R] Work R L J:=
 (basis R L J).toLinearMap ∘ₗ f.toIntLinearMap.baseChange R ∘ₗ (basis R K I).symm.toLinearMap
@[simp] lemma act_enter (x):
  act R f (enter R K I x)=enter R L J (f x):=by
 simp [act,basis_one]
lemma act_id (x:Work R K I):act R (.id _) x=x:=by
 induction x using induction with
 | start => exact act_enter ..
 | add _ _ h g => rw [map_add,h,g]
 | smul _ _ h => rw [map_smul,h]
lemma act_nat (n:ℕ) (x:Work R K I):act R (n•AddMonoidHom.id _) x=n•x:=by
 induction x using induction with
 | start => rw [act_enter]; exact map_nsmul (enter ..) n _
 | add _ _ h g => rw [map_add,h,g,smul_add]
 | smul _ _ h => rw [map_smul,h,smul_comm]
variable {M T:Type} [Field M] [Finite T]
section
open Algebra.TensorProduct
variable (J)
variable (I:Type) [Fintype I]
lemma act_matrix (F:Matrix J I (𝓞 K)) (x):
  act R (F.mulVecLin.toAddMonoidHom) x=(F.map includeRight).mulVec x:=by
 induction x using induction with
 | start x =>
   rw [act_enter]
   ext1 j
   change includeRight (F.mulVec x j)=_
   simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]
   rfl
 | add _ _ h g => rw [map_add,h,g,Matrix.mulVec_add]
 | smul _ _ h => rw [map_smul,h,Matrix.mulVec_smul]
end
section
variable {S:Type} [CommRing S] (σ:S →+* 𝓞 K) (τ:S →+* 𝓞 L)
open Algebra.TensorProduct
abbrev relay:R ⊗[ℤ] S →ₐ[R] R ⊗[ℤ] 𝓞 K:=
 map (AlgHom.id _ R) σ.toIntAlgHom
omit [Finite I] in
lemma enter_smul (a:R) (s:𝓞 K) (x:I → 𝓞 K):
  (a ⊗ₜ[ℤ] s)•enter R K I x=a•enter R K I (s•x):=by
 ext1 i
 rw [Pi.smul_apply,Pi.smul_apply,enter_apply,enter_apply,Pi.smul_apply,
  smul_eq_mul,tmul_mul_tmul,TensorProduct.smul_tmul',smul_eq_mul]
 rfl
lemma act_relay (hf : ∀ s x,f (σ s•x)=τ s•f x) (w:R ⊗[ℤ] S) (x):
  act R f (relay R σ w•x)=relay R τ w•act R f x:=by
 induction x using induction with
 | add _ _ h g => rw [smul_add,map_add,h,g,map_add,smul_add]
 | smul a _ h => rw [←smul_comm a,map_smul,h,map_smul,smul_comm a]
 | start x =>
   rw [act_enter]
   induction w with
   | add _ _ h g => rw [map_add,add_smul,map_add,h,g,map_add,add_smul]
   | tmul a s =>
     change act R f ((a ⊗ₜ σ s)•_)=(a ⊗ₜ τ s)•_
     rw [enter_smul,enter_smul,map_smul,act_enter,hf]
end
variable [NumberField K] [NumberField L]
variable (K I)
def encode (m:ℕ):Work R K I →ₗ[R] R ⊗[ℤ] Letters K I m:=
 (record K I m).toIntLinearMap.baseChange R ∘ₗ (basis R K I).symm.toLinearMap
@[simp] lemma encode_enter (m x):
  encode R K I m (enter R K I x)=1 ⊗ₜ record K I m x:=by simp [encode]
lemma encode_surj (m:ℕ) [NeZero m]:Function.Surjective (encode R K I m):=
 (LinearMap.baseChange_surjective (g:=(record K I m).toIntLinearMap) R
  (record_surj K I m)).comp (basis R K I).symm.surjective
variable {K I}
lemma encode_act {m m':ℕ} [NeZero m] (h:m'∣m) (x):
  encode R L J m' (act R f x) =
   (modMap h f).toIntLinearMap.baseChange R (encode R K I m x):=by
 induction x using induction with
 | start => simp
 | add _ _ h g => simp only [map_add,h,g]
 | smul _ _ h => simp only [map_smul,h]
end BSD.H.Model.Work
end
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.P7.Energy
open P2 SharedCat MeasureTheory Set Filter
open scoped BigOperators Topology
section
variable {L:Type*} [CompleteLattice L]
structure Box (h:ℝ) (f:Score L):Prop where
 lo:Score.const (-h)≤f
 hi:f≤Score.const h
variable [MetricSpace L] [LengthLattice L] [CompleteSpace L] {h:ℝ}
 {f g:Score L}
lemma Box.l2 (hf:Box h f):f.L2:=Score.Bounded.l2 ⟨_,_,hf.lo,hf.hi⟩
end
structure Ensemble (L:Type*) [CompleteLattice L] (I:Type*) (h:ℝ) where
 f:I → Score L
 box (i):Box h (f i)
 nonneg:0≤h
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {I:Type*} [Fintype I] [Nonempty I] {h:ℝ}
namespace Ensemble
variable (E:Ensemble L I h)
def d (x:L):ℝ:=𝔼 i,(E.f i).deg x
omit [Nonempty I] in
@[simp] lemma d_bot:E.d ⊥=0:=by simp [d]
lemma delta {x y:L} (hxy:x≤y):
  |E.d y-E.d x| ≤ h*(size y-size x):=by
 rw [d,d, ← Finset.expect_sub_distrib]
 exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty fun i _ =>
  Score.deg_delta_abs (E.box i).l2.l1 (E.box i).lo (E.box i).hi hxy)
lemma continuous:Continuous E.d:=by
 apply LipschitzWith.continuous (K:=⟨h,E.nonneg⟩)
 apply LipschitzWith.of_dist_le_mul
 intro x y
 rw [Real.dist_eq,LengthLattice.dist_eq]
 apply (abs_sub_le _ (E.d (x⊓y)) _).trans
 rw [abs_sub_comm _ (E.d y)]
 apply (add_le_add (E.delta inf_le_left) (E.delta inf_le_right)).trans
 rw [← mul_add]
 apply le_of_eq
 congr 1
 linarith [size_inf_add_size_sup x y]
lemma upper (x:L):E.d x≤h*size x:=by
 simpa using (abs_le.mp (E.delta (bot_le (a:=x)))).2
def problem:MaxProblem L where
 dom:=univ
 deg:=E.d
 nonempty:=⟨⊥,trivial⟩
 bounded:=⟨_,fun x _ =>
  (E.upper x).trans (mul_le_mul_of_nonneg_left (size_mono le_top) E.nonneg)⟩
 closed _:=by simpa using isClosed_le continuous_const E.continuous
 inf_mem _ _ _ _:=trivial
 sup_mem _ _ _ _:=trivial
 supermodular:=by
  intro x y _ _
  unfold d
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun i _ => Score.deg_supermodular (E.box i).l2.l1 x y
lemma bottom (t) (ht:h<t):E.problem.level t=⊥:=by
 apply bot_unique
 apply E.problem.winner_le ht _ (E.problem.wins_level _)
 refine E.problem.wins_of_ge trivial ((E.problem.price h).value_le fun x _ => ?_)
 change E.d _+_≤E.d _+_
 rw [E.d_bot,size_bot]
 linarith [E.upper x]
lemma top:E.problem.level (-h)=⊤:=by
 refine top_unique (E.problem.wins_of_ge trivial
  ((E.problem.price (-h)).value_le fun x _ => ?_)).le_level
 change E.d _+_≤E.d _+_
 linarith [(abs_le.mp (E.delta (le_top (a:=x)))).1]
def mean:Score L where
 level:=E.problem.level
 left:=by intro t; simpa [iInf_subtype] using E.problem.level_eq_iInf E.problem.wins_level t
 exhaustive:=top_unique (le_iSup_of_le (-h) E.top.ge)
 separates:=bot_unique (iInf_le_of_le (h+1) (E.bottom _ (by linarith)).le)
lemma mean_box:Box h E.mean where
 lo:=(Score.const_le_iff ..).mpr E.top
 hi:=by
  intro t
  rw [Score.level_const]
  split
  · exact le_top
  · exact (E.bottom _ (not_le.mp ‹_›)).le
lemma mean_l2:E.mean.L2:=E.mean_box.l2
def bid (t:ℝ) (x:L):=E.d x-t*size x
lemma best (t) (x):E.bid t x≤E.bid t (E.mean.level t):=by
 simp only [bid,sub_eq_add_neg, ← neg_mul]
 exact (E.problem.le_transform trivial t).trans_eq (E.problem.wins_level t).2.symm
private lemma step_mul (a b:ℝ):
  Integrable (fun t => Layer.step a b t t) ∧
  (∫ t,Layer.step a b t t)=(b^2-a^2)/2:=by
 wlog hab:a≤b generalizing a b
 · have:=this b a (le_of_not_ge hab)
   have eq (t:ℝ):Layer.step a b t t = -Layer.step b a t t:=(neg_sub ..).symm
   simp_rw [eq,integral_neg]
   exact ⟨this.1.neg,by rw [this.2]; ring⟩
 have hi:IntegrableOn (fun t => t) (Ioc a b):=
  (continuous_id'.intervalIntegrable _ _).1
 have eq:(fun t => Layer.step a b t t)=(Ioc a b).indicator (fun t => t):=by
  ext t
  rw [Layer.step_eq_of_le hab]
  simp [indicator_apply]
 rw [eq,integrable_indicator_iff measurableSet_Ioc,integral_indicator measurableSet_Ioc,
  ← intervalIntegral.integral_of_le hab,integral_id]
 exact ⟨hi,rfl⟩
private lemma norm_layer {T:Score L} (hT:T.L2):
  Integrable (fun t => t*size (T.level t)-if t≤0 then t*size (⊤:L) else 0) ∧
  (∫ t,t*size (T.level t)-if t≤0 then t*size (⊤:L) else 0) =
   T.inner T/2:=by
 have hi:Integrable (Function.uncurry (fun x t => Layer.step 0 x t t)) (T.law.prod volume):=by
  rw [integrable_prod_iff]
  · refine ⟨.of_forall fun x => (step_mul ..).1, ?_⟩
    have hp (x t) : ‖Layer.step 0 x t t‖ = Layer.step 0 x t t:=by
     apply Real.norm_of_nonneg; unfold Layer.step; split_ifs <;> linarith
    simp_rw [Function.uncurry,hp,(step_mul ..).2]
    simpa using (MemLp.integrable_sq hT).div_const 2
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry Layer.step
    refine Measurable.sub (Measurable.ite (measurableSet_le ?_ ?_) ?_ ?_)
     (Measurable.ite (measurableSet_le ?_ ?_) ?_ ?_) <;> fun_prop
 have eq (t):
   t*size (T.level t)-(if t≤0 then t*size (⊤:L) else 0) =
   ∫ x,Layer.step 0 x t t ∂T.law:=by
  change _ = ∫ x,(Ici t).indicator (fun _ => t) x-_ ∂_
  rw [integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _),
   integral_indicator measurableSet_Ici,setIntegral_const,integral_const,T.law_Ici,
   T.law_univ]
  split <;> simp [smul_eq_mul,mul_comm]
 simp_rw [eq]
 refine ⟨hi.integral_prod_right, ?_⟩
 rw [← integral_integral_swap hi]
 simp_rw [(step_mul ..).2]
 simp [integral_div,Score.inner_self]
variable {T:Score L}
def gain (T:Score L) (t:ℝ):=
 E.bid t (T.level t)-if t≤0 then E.bid t ⊤ else 0
def cross (T:Score L):=𝔼 i,(E.f i).inner T
omit [Nonempty I] in
lemma layer_cross (hT:T.L2):
  Integrable (fun t => E.d (T.level t)-if t≤0 then E.d ⊤ else 0) ∧
  (∫ t,E.d (T.level t)-if t≤0 then E.d ⊤ else 0)=E.cross T:=by
 let c (i:I) (t:ℝ):=
  (E.f i).deg (T.level t)-if t≤0 then (E.f i).trace else 0
 have eq:(fun t => E.d (T.level t)-if t≤0 then E.d ⊤ else 0) =
   fun t => 𝔼 i,c i t:=by
    ext t; by_cases ht:t≤0 <;> simp [ht,c,d,Finset.expect_sub_distrib]
 rw [eq]
 have hc (i):Integrable (c i):=(E.box i).l2.integrable_layer hT
 simp_rw [cross,Finset.expect_eq_sum_div_card]
 have hs:=(integrable_finsetSum Finset.univ fun i _ => hc i).div_const
  (Finset.univ.card (α:=I):ℝ)
 refine ⟨hs, ?_⟩
 rw [integral_div,integral_finsetSum _ (fun i _ => hc i)]
 simp_rw [Score.inner_layer (E.box _).l2 hT]
 rfl
omit [Nonempty I] in
lemma layer (hT:T.L2):
  Integrable (E.gain T)∧(∫ t,E.gain T t)=E.cross T-T.inner T/2:=by
 have eq:E.gain T=fun t =>
   (E.d (T.level t)-if t≤0 then E.d ⊤ else 0) -
   (t*size (T.level t)-if t≤0 then t*size (⊤:L) else 0):=by
  ext t; simp only [gain,bid]; split <;> ring
 obtain ⟨ic,c⟩:=E.layer_cross hT
 obtain ⟨inorm,norm⟩:=norm_layer hT
 rw [eq,integral_sub ic inorm,c,norm]
 exact ⟨ic.sub inorm,rfl⟩
def strike (t:ℝ):=E.bid t (E.mean.level t)
lemma call (t:ℝ):
  E.strike t = ∫ x,max (x-t) 0 ∂E.mean.law:=by
 refine (integral_call_eq measurable_id' (f:=E.strike) ?_ ?_ t).2.symm
 · intro x y
   change (_-_) * -E.mean.law.real (Ici x)≤E.bid y _-E.bid x _
   rw [Score.law_Ici]
   calc
    _=E.bid y (E.mean.level x)-E.bid x (E.mean.level x):=by unfold bid; ring
    _≤_:=sub_le_sub (E.best ..) le_rfl
 · apply tendsto_const_nhds.congr'
   filter_upwards [eventually_gt_atTop h] with u hu
   simp [strike,bid,Score.level_bot_of_lt E.mean_box.hi hu]
lemma d_mean (t):E.d (E.mean.level t)=E.mean.deg (E.mean.level t):=by
 apply sub_left_inj (a:=t*size (E.mean.level t)) |>.mp
 rw [Score.deg_own E.mean_l2.l1]
 exact E.call t
lemma d_top:E.d ⊤=E.mean.trace:=by
 simpa [Score.level_top_of_le E.mean_box.lo (le_refl _)] using E.d_mean (-h)
def energy:=2 * ∫ t,E.gain E.mean t
lemma cross_mean:E.cross E.mean=E.mean.inner E.mean:=by
 rw [← (E.layer_cross E.mean_l2).2]
 simp_rw [E.d_mean,E.d_top]
 exact (Score.inner_layer E.mean_l2 E.mean_l2).symm
lemma energy_sq:E.energy=E.mean.inner E.mean:=by
 rw [energy,(E.layer E.mean_l2).2,E.cross_mean]
 ring
lemma maximal (hT:T.L2):
  E.cross T-T.inner T/2≤E.cross E.mean-E.mean.inner E.mean/2:=by
 rw [← (E.layer hT).2, ← (E.layer E.mean_l2).2]
 exact integral_mono (E.layer hT).1 (E.layer E.mean_l2).1
  fun t => sub_le_sub (E.best ..) le_rfl
def loss (T:Score L):=𝔼 i,T.d₂ (E.f i)^2
lemma loss_cross (hT:T.L2):
  E.loss T=T.inner T+(𝔼 i,(E.f i).inner (E.f i))-2*E.cross T:=by
 simp_rw [loss,Score.d₂_sq_inner hT (E.box _).l2,Finset.expect_sub_distrib,
  Finset.expect_add_distrib,Fintype.expect_const,cross,Finset.mul_expect,
  Score.inner_comm T]
lemma minimal (hT:T.L2):E.loss E.mean≤E.loss T:=by
 rw [E.loss_cross E.mean_l2,E.loss_cross hT]
 linarith only [E.maximal hT]
lemma loss_segment {S:Score L} (hS:S.L2) (hT:T.L2) {r:ℝ} (hr:r∈Icc (0:ℝ) 1):
  E.loss (S.scale (1-r)+T.scale r) ≤
   (1-r)*E.loss S+r*E.loss T-r*(1-r)*S.d₂ T^2:=by
 calc
  _≤_:=Finset.expect_le_expect fun i _ => Score.cat hS hT (E.box i).l2 hr
  _=_:=by
   rw [Finset.expect_sub_distrib,Fintype.expect_const,Finset.expect_add_distrib,
    ← Finset.mul_expect, ← Finset.mul_expect]
   rfl
private lemma first {a b c:ℝ} (h : ∀ r∈Ioc (0:ℝ) 1,r*a≤r*b+r^2*c):a≤b:=by
 have ht:Tendsto (fun r => b+r*c) (𝓝[>] 0) (𝓝 b):=by
  have h₀:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id'.mpr nhdsWithin_le_nhds
  simpa using (h₀.mul_const c).const_add b
 apply ge_of_tendsto ht
 filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
 exact le_of_mul_le_mul_left ((h r hr).trans_eq (by ring)) hr.1
lemma loss_mean (hT:T.L2):
  E.loss E.mean+E.mean.d₂ T^2≤E.loss T:=by
 refine first (c:=E.mean.d₂ T^2) fun r hr => ?_
 have h:=(E.minimal ((E.mean_l2.scale _).add (hT.scale _))).trans
  (E.loss_segment E.mean_l2 hT ⟨hr.1.le,hr.2⟩)
 linarith only [h]
lemma pairing (hT:T.L2):E.cross T≤E.mean.inner T:=by
 have hl:=E.loss_mean hT
 rw [E.loss_cross hT,E.loss_cross E.mean_l2,E.cross_mean,
  Score.d₂_sq_inner E.mean_l2 hT] at hl
 linarith only [hl]
lemma pair_energy {K:Type*} [Fintype K] [Nonempty K] (F:Ensemble L K h):
  (𝔼 k,E.cross (F.f k)) ≤ √E.energy * √F.energy:=by
 calc
  _≤F.cross E.mean:=Finset.expect_le_expect fun k _ =>
   (E.pairing (F.box k).l2).trans_eq (Score.inner_comm ..)
  _≤E.mean.inner F.mean:=(F.pairing E.mean_l2).trans_eq (Score.inner_comm ..)
  _≤_:=by
   rw [E.energy_sq,F.energy_sq, ← Score.d₂_zero_sq, ← Score.d₂_zero_sq,
    Real.sqrt_sq (Score.d₂_nonneg ..),Real.sqrt_sq (Score.d₂_nonneg ..)]
   exact (le_abs_self _).trans (Score.abs_inner E.mean_l2 F.mean_l2)
def price (t:ℝ):=cost h t (fun i => (E.f i).level)
lemma obj (t) (x:L):
  objective h t (fun i => (E.f i).level) x =
   (h-t)*size (⊤:L)-E.bid t x:=by
 have eq (i:I):
   (∫ s in -h..h,dirDist x ((E.f i).level s)) =
    h*size x-(E.f i).deg x:=by
  have m:Antitone (fun s => size ((E.f i).level s⊓x)):=
   fun _ _ h => size_mono (inf_le_inf ((E.f i).antitone h) le_rfl)
  simp only [dirDist,inf_comm x]
  rw [intervalIntegral.integral_sub intervalIntegrable_const m.intervalIntegrable,
   intervalIntegral.integral_const,smul_eq_mul,Score.deg_interval
   (neg_le_self E.nonneg) (E.box i).lo (E.box i).hi]
  ring
 simp_rw [objective,eq]
 rw [Finset.expect_sub_distrib,Fintype.expect_const,dirDist,bid,d]
 simp
 ring
lemma price_eq (t):E.price t=(h-t)*size (⊤:L)-E.bid t (E.mean.level t):=by
 simp_rw [price,cost,E.obj]
 exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
  (fun _ => sub_le_sub le_rfl (E.best ..)) (fun _ hw => ⟨_,hw⟩)
lemma gain_eq (t):
  E.gain E.mean t =
   (if t≤0 then E.price (-h) else (h-t)*size (⊤:L))-E.price t:=by
 rw [gain,price_eq,price_eq,show E.mean.level (-h)=⊤ from E.top]
 unfold bid
 split <;> ring
lemma support {t} (ht:t∉Ioc (-h) h):E.gain E.mean t=0:=by
 rcases le_or_gt t (-h) with ha | ha
 · rw [gain,Score.level_top_of_le E.mean_box.lo ha,
    ite_eq_left (ha.trans (by simpa using E.nonneg)),sub_self]
 · have hb:h<t:=not_le.mp fun h => ht ⟨ha,h⟩
   rw [gain,Score.level_bot_of_lt E.mean_box.hi hb,
    ite_eq_right (E.nonneg.trans_lt hb).not_ge]
   simp [bid]
lemma compare (F:Ensemble L I h) {ε}
  (hp : ∀ t, |t| ≤ h → |E.price t-F.price t| ≤ ε):
  E.energy-F.energy≤8*h*ε:=by
 have hi:=(E.layer E.mean_l2).1
 have hj:=(F.layer F.mean_l2).1
 rw [energy,energy, ← mul_sub, ← integral_sub hi hj]
 let b:=(Ioc (-h) h).indicator (fun _ => 2*ε)
 have hb:Integrable b:=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
 calc
  _≤2 * ∫ t,b t:=by
   gcongr 1
   refine integral_mono (hi.sub hj) hb ?_
   intro t
   change _-_≤(Ioc _ _).indicator _ t
   by_cases ht:t∈Ioc (-h) h
   · have ht':=abs_le.mp (hp t (abs_le.mpr ⟨ht.1.le,ht.2⟩))
     have hh:=abs_le.mp (hp (-h) (by rw [abs_neg,abs_of_nonneg E.nonneg]))
     rw [E.gain_eq,F.gain_eq,indicator_of_mem ht]
     split <;> linarith
   · rw [E.support ht,F.support ht,indicator_of_notMem ht,sub_self]
  _=_:=by
   simp only [b,integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
    (neg_le_self E.nonneg),intervalIntegral.integral_const,smul_eq_mul]
   ring
end Ensemble
end CurveBSD.BSD.P7.Energy
end
namespace CurveBSD
namespace BSD.P7.Gaussian
open MeasureTheory ProbabilityTheory
open scoped NNReal
abbrev law (v:ℝ):Measure ℝ:=gaussianReal 0 v.toNNReal
variable {v V h:ℝ}
lemma memLp:MemLp id 2 (law v):=memLp_id_gaussianReal' _ (by norm_num)
lemma second (hv:0≤v):(∫ x,x^2 ∂law v)=v:=by
 have h:=variance_id_gaussianReal (μ:=0) (v:=v.toNNReal)
 rw [variance_eq_integral measurable_id.aemeasurable] at h
 simpa [Real.coe_toNNReal v hv] using h
lemma scale (c:ℝ):(law v).map (fun x => c*x)=law (c^2*v):=by
 unfold law
 rw [gaussianReal_map_const_mul,mul_zero,Real.toNNReal_mul (sq_nonneg _),
  Real.toNNReal_of_nonneg (sq_nonneg _)]
def cubic (V:ℝ):ℝ:=Real.sqrt V^3 * ∫ x, |x| ^ 3 ∂law 1
lemma cubic_nonneg:0≤cubic V:=
 mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))
lemma integrable_abs_pow:Integrable (fun x => |x| ^ 3) (law v):=
 (memLp_id_gaussianReal' _ (by norm_num)).integrable_norm_pow (by norm_num)
lemma third (hv:0≤v) (hV:v≤V):
  (∫ x, |x| ^ 3 ∂law v)≤cubic V:=by
 have hs:=scale (v:=1) (Real.sqrt v)
 rw [Real.sq_sqrt hv,mul_one] at hs
 rw [← hs,integral_map (by fun_prop) (by fun_prop)]
 simp_rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,integral_const_mul]
 unfold cubic
 gcongr
def clip (h x:ℝ):ℝ:=max (-h) (min h x)
lemma clip_continuous (h:ℝ):Continuous (clip h):=by unfold clip; fun_prop
lemma clip_abs (hh:0≤h) (x:ℝ) : |clip h x| ≤ h:=
 abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
lemma clip_self {x:ℝ} (h : |x| ≤ v):clip v x=x:=by
 rw [clip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
lemma integral_clip (hh:0≤h):(∫ x,clip h x ∂law v)=0:=by
 have hs:(law v).map (fun x => -x)=law v:=by
  unfold law
  rw [gaussianReal_map_neg,neg_zero]
 have hn (x):clip h (-x) = -clip h x:=by unfold clip; grind
 have hi:(∫ x,clip h x ∂law v) = -∫ x,clip h x ∂law v:=by
  nth_rw 1 [← hs]
  rw [integral_map (by fun_prop) (by fun_prop [clip])]
  simp_rw [hn,integral_neg]
 linarith
private lemma clip_pointwise (hh:0<h) (x y:ℝ):
  |x*y-clip h x*clip h y| ≤ 2*(|x| ^ 3 + |y| ^ 3)/h:=by
 wlog hxy : |y| ≤ |x| generalizing x y
 · rw [mul_comm x,mul_comm (clip h x),add_comm (|x| ^ 3)]
   exact this _ _ (le_of_not_ge hxy)
 rcases le_total |x| h with hx | hx
 · rw [clip_self hx,clip_self (hxy.trans hx)]
   rw [sub_self,abs_zero]; positivity
 rw [le_div_iff₀ hh]
 have he : |x*y-clip h x*clip h y| ≤ 2*(|x| * |x|):=by
  rw [two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    gcongr
  · rw [abs_mul]
    gcongr 1 <;> exact (clip_abs hh.le _).trans hx
 calc
  _≤2*(|x| * |x|) * |x| := by gcongr
  _≤_:=by nlinarith [show 0 ≤ |y| ^ 3 by positivity]
lemma clip_pair (hh:0<h) {μ:Measure (ℝ×ℝ)} [IsFiniteMeasure μ]
  {v₁ v₂:ℝ} (h₁:0≤v₁) (h₂:0≤v₂) (H₁:v₁≤V) (H₂:v₂≤V)
  (hv₁:μ.map Prod.fst=law v₁) (hv₂:μ.map Prod.snd=law v₂):
  |(∫ p,p.1*p.2 ∂μ)-(∫ p,clip h p.1*clip h p.2 ∂μ)| ≤ 4*cubic V/h:=by
 have m₁:MeasurePreserving Prod.fst μ (law v₁):=⟨measurable_fst,hv₁⟩
 have m₂:MeasurePreserving Prod.snd μ (law v₂):=⟨measurable_snd,hv₂⟩
 have i₁:Integrable (fun p => |p.1| ^ 3) μ:=
  (m₁.integrable_comp integrable_abs_pow.1).mpr integrable_abs_pow
 have i₂:Integrable (fun p => |p.2| ^ 3) μ:=
  (m₂.integrable_comp integrable_abs_pow.1).mpr integrable_abs_pow
 have ic:Integrable (fun p => clip h p.1*clip h p.2) μ:=by
  refine Integrable.of_bound (by fun_prop [clip]) (h*h) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (clip_abs hh.le _) (clip_abs hh.le _) (abs_nonneg _) hh.le
 have ie:Integrable (fun p => 2*(|p.1| ^ 3 + |p.2| ^ 3)/h) μ:=
  ((i₁.add i₂).const_mul _).div_const _
 have ih:Integrable (fun p => p.1*p.2) μ:=
  (memLp.comp_measurePreserving m₁).integrable_mul (memLp.comp_measurePreserving m₂)
 rw [← integral_sub ih ic]
 calc
  _ ≤ ∫ p,2*(|p.1| ^ 3 + |p.2| ^ 3)/h ∂μ:=
   abs_integral_le_integral_abs.trans
    (integral_mono (ih.sub ic).abs ie fun p => clip_pointwise hh ..)
  _≤_:=by
   rw [integral_div,integral_const_mul,integral_add i₁ i₂]
   have x:=third h₁ H₁
   have y:=third h₂ H₂
   rw [← hv₁,integral_map (by fun_prop) (by fun_prop)] at x
   rw [← hv₂,integral_map (by fun_prop) (by fun_prop)] at y
   gcongr 1
   linarith
end BSD.P7.Gaussian
namespace BSD.P7.Energy
open P2 SharedCat MeasureTheory Set
section
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  (f g:Score L) {h:ℝ}
def clip (h:ℝ) (f:Score L):Score L:=(f⊓Score.const h)⊔Score.const (-h)
lemma le_clip (h):Score.const (-h)≤clip h f:=le_sup_right
lemma clip_le (hh:0≤h):clip h f≤Score.const h:=
 sup_le inf_le_right (Score.const_mono (by linarith))
lemma law_clip (h):(clip h f).law=f.law.map (Gaussian.clip h):=by
 rw [clip,Score.law_sup_const,Score.law_inf_const,Measure.map_map]
 · congr 1
   ext; simp [Gaussian.clip,max_comm,min_comm]
 all_goals fun_prop
private lemma pair_clip_left (h):
  (clip h f).pair g=(f.pair g).map (fun z => (Gaussian.clip h z.1,z.2)):=by
 refine Score.ext_real_rect fun a b => ?_
 rw [Score.pair_rect,clip,Score.level_sup,Score.level_inf,Score.level_const,
  Score.level_const,measureReal_def,Measure.map_apply (by fun_prop [Gaussian.clip])
  (measurableSet_Ici.prod measurableSet_Ici), ← measureReal_def]
 by_cases h₁:a ≤ -h
 · rw [ite_eq_left h₁,sup_top_eq,top_inf_eq,
    show (fun z:ℝ×ℝ => (Gaussian.clip h z.1,z.2)) ⁻¹' _=Prod.snd ⁻¹' Ici b by
     ext; simp [Gaussian.clip,h₁],
    measureReal_def, ← Measure.map_apply measurable_snd measurableSet_Ici,Score.pair_snd,
    ← measureReal_def,Score.law_Ici]
 rw [ite_eq_right h₁,sup_bot_eq]
 by_cases h₂:a≤h
 · rw [ite_eq_left h₂,inf_top_eq,
    show (fun z:ℝ×ℝ => (Gaussian.clip h z.1,z.2)) ⁻¹' _=Ici a ×ˢ Ici b by
     ext; simp [Gaussian.clip,h₁,h₂,Prod.le_def],Score.pair_rect]
 · rw [ite_eq_right h₂,
    show (fun z:ℝ×ℝ => (Gaussian.clip h z.1,z.2)) ⁻¹' _ = ∅ by
     ext; simp [Gaussian.clip,h₁,h₂]]
   simp
lemma pair_clip (h):
  (clip h f).pair (clip h g) =
   (f.pair g).map (fun z => (Gaussian.clip h z.1,Gaussian.clip h z.2)):=by
 rw [pair_clip_left, ← Score.pair_swap,pair_clip_left, ← f.pair_swap g,
  Measure.map_map,Measure.map_map,Measure.map_map]
 · rfl
 all_goals fun_prop [Gaussian.clip]
def tail (V h):=4*Gaussian.cubic V/h
lemma tail_nonneg (V) (hh:0≤h):0≤tail V h:=by
 have:=Gaussian.cubic_nonneg (V:=V)
 unfold tail
 positivity
lemma clip_box (hh:0≤h):Box h (clip h f):=⟨le_clip _ _,clip_le f hh⟩
lemma clip_pair_error (hh:0<h)
  {v₁ v₂ V:ℝ} (h₁:0≤v₁) (h₂:0≤v₂) (H₁:v₁≤V) (H₂:v₂≤V)
  (hf:f.law=Gaussian.law v₁) (hg:g.law=Gaussian.law v₂):
  |(clip h f).inner (clip h g)-f.inner g| ≤ tail V h:=by
 rw [Score.inner,pair_clip,integral_map (by fun_prop [Gaussian.clip]) (by fun_prop),abs_sub_comm]
 exact Gaussian.clip_pair hh h₁ h₂ H₁ H₂
  (by rw [Score.pair_fst,hf]) (by rw [Score.pair_snd,hg])
end
end BSD.P7.Energy
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.P7.Energy
open P2 SharedCat MeasureTheory Set
open scoped BigOperators
variable (L:Type*) [CompleteLattice L] [MetricSpace L] [LengthLattice L]
variable {Ω:Type*} [MeasurableSpace Ω]
structure Studio (μ:Measure Ω) where
 event:Set Ω → L
 total:event univ=⊤
 mass {s} (hs:MeasurableSet s):size (event s)=μ.real s
 inter {s t} (hs:MeasurableSet s) (ht:MeasurableSet t):
  event (s∩t)=event s⊓event t
 union {s t} (hs:MeasurableSet s) (ht:MeasurableSet t):
  event (s∪t)=event s⊔event t
namespace Studio
variable {L} {μ:Measure Ω} (S:Studio L μ)
lemma empty:S.event ∅ = ⊥:=size_eq_zero.mp (by rw [S.mass .empty]; simp)
lemma mono {s t} (hs:MeasurableSet s) (ht:MeasurableSet t) (h:s⊆t):
  S.event s≤S.event t:=by
 rw [← inf_eq_left, ← S.inter hs ht,inter_eq_self_of_subset_left h]
variable {Ω':Type*} [MeasurableSpace Ω'] {ν:Measure Ω'} {g:Ω → Ω'}
def via (hg:MeasurePreserving g μ ν):Studio L ν where
 event s:=S.event (g ⁻¹' s)
 total:=S.total
 mass hs:=by
  rw [S.mass (hg.measurable hs),Measure.real,hg.measure_preimage hs.nullMeasurableSet]
  rfl
 inter hs ht:=S.inter (hg.measurable hs) (hg.measurable ht)
 union hs ht:=S.union (hg.measurable hs) (hg.measurable ht)
variable {B:Type*} [CompleteLattice B] [MetricSpace B] [LengthLattice B]
 (b:BoundedLatticeHom L B) (hb : ∀ x,size (b x)=size x)
def across:Studio B μ where
 event s:=b (S.event s)
 total:=by rw [S.total,TopHomClass.map_top]
 mass hs:=by rw [hb,S.mass hs]
 inter hs ht:=by rw [S.inter hs ht,InfHomClass.map_inf]
 union hs ht:=by rw [S.union hs ht,SupHomClass.map_sup]
variable [IsFiniteMeasure μ]
open Filter in
lemma down {I:Type*} [LinearOrder I] [Nonempty I]
  [IsCountablyGenerated (atTop:Filter I)]
  {s:I → Set Ω} (ha:Antitone s) (hs : ∀ i,MeasurableSet (s i))
  {t} (ht:MeasurableSet t) (eq : ⋂ i,s i=t):
  S.event t = ⨅ i,S.event (s i):=by
 subst t
 apply eq_of_le_of_size_le (le_iInf fun i => S.mono ht (hs i) (iInter_subset ..))
 rw [S.mass ht,Measure.real]
 refine ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
  (tendsto_measure_iInter_atTop (fun i => (hs i).nullMeasurableSet) ha
   ⟨Classical.ofNonempty,measure_ne_top _ _⟩)) (.of_forall fun i => ?_)
 exact (size_mono (iInf_le _ i)).trans_eq (S.mass (hs i))
open Classical in
def flag (f:Ω → ℝ):Score L:=
 if hf:Measurable f then
  have h (t):MeasurableSet (f ⁻¹' Ici t):=hf measurableSet_Ici
  have m:Antitone (fun t => f ⁻¹' Ici t):=
   fun _ _ ht => preimage_mono (Ici_subset_Ici.mpr ht)
  { level:=fun t => S.event (f ⁻¹' Ici t)
    left:=by
     intro t
     trans ⨅ b:Iio t,S.event (f ⁻¹' Ici b)
     swap
     · exact iInf_subtype ..
     refine S.down (s:=fun i:Iio t => f ⁻¹' Ici i) (fun _ _ h => m h)
      (fun i => h i) (h t) ?_
     ext x
     simp only [mem_iInter,mem_preimage,mem_Ici,Subtype.forall]
     exact ⟨fun ha => le_of_forall_lt_imp_le_of_dense ha,
      fun h i hi => hi.le.trans h⟩
    exhaustive:=by
     apply eq_of_le_of_size_le le_top
     rw [← S.total,S.mass .univ, ← show (⋃ t,f ⁻¹' Ici t)=univ by
      ext; simp; exact ⟨_,le_rfl⟩]
     refine le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atBot m)) (.of_forall fun t => ?_)
     exact (S.mass (h t)).symm.le.trans (size_mono (le_iSup_of_le t le_rfl))
    separates:=by
     rw [← S.empty, ← S.down m h .empty]
     ext; simp [exists_gt] }
 else 0
variable {f r:Ω → ℝ}
lemma level (hf:Measurable f) (t):(S.flag f).level t=S.event (f ⁻¹' Ici t):=by
 rw [flag,dite_eq_left hf]
lemma flag_via [IsFiniteMeasure ν] (hg:MeasurePreserving g μ ν)
  {p:Ω' → ℝ} (hp:Measurable p):
  (S.via hg).flag p=S.flag (fun x => p (g x)):=by
 apply Score.ext; intro t
 rw [level _ hp,S.level (by have:=hg.measurable; fun_prop)]
 rfl
lemma level_across (hf:Measurable f) (t):
  ((S.across b hb).flag f).level t=b ((S.flag f).level t):=by
 rw [level _ hf,level _ hf]
 rfl
@[simp] theorem flag_const (a:ℝ):S.flag (fun _ => a)=Score.const a:=by
 apply Score.ext; intro t
 rw [S.level measurable_const,Score.level_const,preimage_const]
 split <;> simp_all [S.empty,S.total]
lemma flag_smul (hf:Measurable f) {c:ℝ} (hc:0≤c):
  S.flag (fun x => c*f x)=(S.flag f).scale c:=by
 rcases hc.eq_or_lt with rfl | hc
 · simp [Score.zero_eq]
 apply Score.ext; intro t
 rw [S.level (by fun_prop),Score.level_scale _ hc,S.level hf]
 congr 1
 ext; simp [div_le_iff₀' hc]
variable [CompleteSpace L]
lemma flag_add (hf:Measurable f) (hr:Measurable r):
  S.flag (fun x => f x+r x)=S.flag f+S.flag r:=by
 symm
 rw [Score.add_eq_iff']
 intro a c
 have hx:MeasurableSet (f ⁻¹' Ici a):=hf measurableSet_Ici
 have hy:MeasurableSet (r ⁻¹' Ici c):=hr measurableSet_Ici
 rw [S.level hf,S.level hr,S.level (by fun_prop), ← S.inter hx hy, ← S.union hx hy]
 have h:MeasurableSet ((fun x => f x+r x) ⁻¹' Ici (a+c)):=
  (hf.add hr) measurableSet_Ici
 constructor
 · exact S.mono (hx.inter hy) h fun x h => show a+c≤f x+r x from add_le_add h.1 h.2
 · refine S.mono h (hx.union hy) fun x (h:a+c≤f x+r x) => ?_
   rw [mem_union,mem_preimage,mem_preimage,mem_Ici,mem_Ici]
   by_contra! hh
   linarith [hh.1,hh.2]
lemma flag_min (hf:Measurable f) (hr:Measurable r):
  S.flag (fun x => min (f x) (r x))=S.flag f⊓S.flag r:=by
 apply Score.ext; intro t
 rw [S.level (by fun_prop),Score.level_inf,S.level hf,S.level hr,
  ← S.inter (hf measurableSet_Ici) (hr measurableSet_Ici)]
 congr 1
 ext; simp
lemma flag_max (hf:Measurable f) (hr:Measurable r):
  S.flag (fun x => max (f x) (r x))=S.flag f⊔S.flag r:=by
 apply Score.ext; intro t
 rw [S.level (by fun_prop),Score.level_sup,S.level hf,S.level hr,
  ← S.union (hf measurableSet_Ici) (hr measurableSet_Ici)]
 congr 1
 ext; simp
lemma flag_clip (hf:Measurable f) (h):
  S.flag (fun x => Gaussian.clip h (f x))=clip h (S.flag f):=by
 rw [clip]
 unfold Gaussian.clip
 rw [S.flag_max measurable_const (by fun_prop),S.flag_min measurable_const hf,
  flag_const,flag_const,sup_comm,inf_comm]
lemma law (hf:Measurable f):(S.flag f).law=μ.map f:=by
 refine Score.ext_real_Ici fun t => ?_
 rw [Score.law_Ici,S.level hf,S.mass (hf measurableSet_Ici),Measure.real,Measure.real,
  Measure.map_apply hf measurableSet_Ici]
lemma pair (hf:Measurable f) (hr:Measurable r):
  (S.flag f).pair (S.flag r)=μ.map (fun x => (f x,r x)):=by
 have p:Measurable fun x => (f x,r x):=hf.prodMk hr
 refine Score.ext_real_rect fun a b => ?_
 rw [Score.pair_rect,S.level hf,S.level hr,
  ← S.inter (hf measurableSet_Ici) (hr measurableSet_Ici),
  S.mass ((hf measurableSet_Ici).inter (hr measurableSet_Ici)),Measure.real,Measure.real,
  Measure.map_apply p (measurableSet_Ici.prod measurableSet_Ici)]
 rfl
lemma trace (hf:Measurable f):(S.flag f).trace = ∫ x,f x ∂μ:=by
 rw [Score.trace,S.law hf,integral_map hf.aemeasurable (by fun_prop)]
lemma inner (hf:Measurable f) (hr:Measurable r):
  (S.flag f).inner (S.flag r) = ∫ x,f x*r x ∂μ:=by
 rw [Score.inner,S.pair hf hr,integral_map (by fun_prop) (by fun_prop)]
lemma l2_iff (hf:Measurable f):(S.flag f).L2 ↔ MemLp f 2 μ:=by
 rw [Score.L2,S.law hf,memLp_map_measure_iff (by fun_prop) hf.aemeasurable]
 rfl
lemma deg_expect {I:Type*} [Fintype I] {f:I → Ω → ℝ}
  (hf : ∀ i,Measurable (f i)) (hm : ∀ i,(S.flag (f i)).L2) (U:L):
  (𝔼 i,(S.flag (f i)).deg U)≤(S.flag (fun x => 𝔼 i,f i x)).deg U:=by
 classical
 have mes (s:Finset I):Measurable fun x => ∑ i∈s,f i x:=by fun_prop
 have aux (s:Finset I):(S.flag (fun x => ∑ i∈s,f i x)).L2 ∧
   ∑ i∈s,(S.flag (f i)).deg U≤(S.flag (fun x => ∑ i∈s,f i x)).deg U:=by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,flag_const,Score.deg_const]
    exact ⟨Score.L2.const _,by simp⟩
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha,S.flag_add (hf a) (mes s)]
    exact ⟨(hm a).add ih.1,(add_le_add le_rfl ih.2).trans
     (Score.deg_add (hm a).l1 ih.1.l1 U)⟩
 have hp:0≤(Finset.univ.card (α:=I):ℝ)⁻¹:=by positivity
 simp_rw [Finset.expect_eq_sum_div_card,div_eq_inv_mul]
 rw [S.flag_smul (mes _) hp,Score.deg_scale _ hp]
 exact mul_le_mul_of_nonneg_left (aux _).2 hp
end Studio
end CurveBSD.BSD.P7.Energy
end
end
