import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D010
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V W:Set C.M}
variable {F:Fleet} {G I:Type} [Fintype I]
variable {J:Stencil C F G} {L:Desk C I G}
variable {P K α:Type} [NormedField P] [Field K]
namespace Sheet
section
variable {B:Type} (w:B→Word S P α)
def series:List B→Word S P α
| []=> .leaf 0
| i::l=> .add (w i) (series l)
def total (s:Finset B):=series w s.toList
lemma total_all (H:(α→P)→Prop) (zero:H 0) (s:Finset B):
  (total w s).All H↔ ∀i∈ s,(w i).All H:=by
 have all (l:List B):(series w l).All H↔ ∀i∈l,(w i).All H:=by
  induction l<;> simp [series,Word.All, *]
 simp [total,all]
lemma read_total {A:Type*} [AddCommMonoid A] (r:Word S P α→A)
  (zero:r (.leaf 0)=0)
  (add: ∀x y,r (.add x y)=r x+r y)
  (s:Finset B):
  r (total w s)= ∑i∈ s,r (w i):=by
 have e (l:List B):r (series w l)=(l.map (r∘w)).sum:=by
  induction l<;> simp [series, *]
 simp [total,e]
end
variable (L J) (f:I→α→P)
def readout:=total (S:=S) (fun i=> .leaf (f i)) Finset.univ
def edges (j:F.Entry) (i k:I):=J.edge j (L.tag i) (L.tag k)
def old (i:I):Word S P α:= .cut C (L.U i) (L.win i).cell (.leaf (f i))
def song (j:F.Entry):Word S P α:=
 total (fun p:I×I=> .mul (old L f p.1) (old L f p.2))
  (pairs (edges J L j))
def full (i:I):ATest S P α:=
 ⟨C,L.U i,L.win i,0,.leaf (f i),L.d,0⟩
def ask (j:F.Entry):ATest S P α:=
 ⟨C,J.Z j,J.out j,0,song J L f j,J.h j.1,0⟩
def Full:=Finset.univ.val.map (full L f)
def Ask:=Finset.univ.val.map (ask J L f)
lemma readout_all (H:(α→P)→Prop) (zero:H 0):
  (readout (S:=S) f).All H↔ ∀i,H (f i):=by
 rw [readout,total_all _ H zero]
 simp [Word.All]
variable {f} {x:Config S K α}
variable (held: ∀i,x.Holds (S.core 0) (f i))
include held
lemma ask_held (j):(ask J L f j).Held x:=
 (total_all _ _ (by intro _ _ _;rfl) _).mpr fun _ _=>⟨held _,held _⟩
variable {ts:Multiset (ATest S P α)}
omit [NormedField P] in
lemma full_valid (g:Valid x ts):Valid x (ts+Full L f):=by
 refine ⟨g.config,fun t h=> ?_⟩
 rcases Multiset.mem_add.mp h with m|m
 · exact g.held t m
 obtain ⟨i,-,rfl⟩:=Multiset.mem_map.mp m
 exact held i
lemma ask_valid (g:Valid x ts):Valid x (ts+Ask J L f):=by
 refine ⟨g.config,fun t h=> ?_⟩
 rcases Multiset.mem_add.mp h with m|m
 · exact g.held t m
 obtain ⟨j,-,rfl⟩:=Multiset.mem_map.mp m
 exact ask_held J L held j
end Sheet
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V W:Set C.M}
open MeasureTheory Momentum
structure Glass (U:Set C.M) where
 I:Type
 [finite:Fintype I]
 cell:I→Set C.M
 win (i):C.Window (cell i)
 sub (i):cell i⊆U
 pt:I→C.M
 mem (i):pt i∈cell i
 mass:(∑i,C.mass (cell i))≤C.mass U
 view {K A:Type} [CommRing K] [CommRing A] [Algebra K A] (p:Action S K A) (x:A):
  p.e C U x= ∑i,p.e C (cell i) x
instance cabLaunchInst1080x1:(fun {t:Sort _} (_:t)=>t) (@Glass.finite):= @Glass.finite
namespace Glass
def single (h:C.Window U) {x} (hx:x∈U):Glass U where
 I:=Unit
 cell _:=U
 win _:=h
 sub _:=Subset.rfl
 pt _:=x
 mem _:=hx
 mass:=by simp
 view _ _:=by simp
def empty:Glass (∅ :Set C.M) where
 I:=Empty
 cell:=Empty.elim
 win i:=i.elim
 sub i:=i.elim
 pt:=Empty.elim
 mem i:=i.elim
 mass:=by simp [Frame.mass]
 view p _:=by simp [p.empty]
lemma finite_mass (h:C.Window U):Λ C.M U< ⊤ :=by
 obtain ⟨b,e⟩:=h.bounded
 refine (measure_mono e).trans_lt ?_
 rw [C.measure_slab]
 exact ENNReal.ofReal_lt_top
variable {v:C.M} {b:ℝ}
lemma divide_mass (h:C.Window U) (c:IsCut U v b):
  C.mass (U∩half v b)+C.mass (U∩half (-v) (-b))≤C.mass U:=by
 let μ:Measure C.M:=Λ C.M
 have disjoint:Disjoint (U∩half v b) (U∩half (-v) (-b)):=by
  rw [disjoint_left]
  simp;exact fun _ _ a _=>a.le
 have f:μ U< ⊤ :=finite_mass h
 have finite {V}:μ (U∩V)≠ ⊤ :=((measure_mono inter_subset_left).trans_lt f).ne
 unfold Frame.mass Measure.real
 rw [←ENNReal.toReal_add finite finite,
  ←measure_union disjoint c.flip.left.isOpen.measurableSet]
 exact ENNReal.toReal_mono f.ne (measure_mono (union_subset inter_subset_left inter_subset_left))
def join (h:C.Window U) (c:IsCut U v b)
  (L:Glass (U∩half v b)) (R:Glass (U∩half (-v) (-b))):
  Glass U where
 I:=L.I⊕R.I
 cell:=Sum.elim L.cell R.cell
 win:=Sum.rec L.win R.win
 sub:=Sum.rec (fun i=>(L.sub i).trans inter_subset_left)
  (fun i=>(R.sub i).trans inter_subset_left)
 pt:=Sum.elim L.pt R.pt
 mem:=Sum.rec L.mem R.mem
 mass:=by rw [Fintype.sum_sum_type];exact (add_le_add L.mass R.mass).trans (divide_mass h c)
 view p _:=by rw [Fintype.sum_sum_type,←p.cut C c,L.view,R.view];rfl
structure Blade (C:Frame S) where
 v:C.M
 b:ℝ
 ne:v≠0
namespace Blade
def separates (f:Blade C):Set (C.M×C.M):=
 {p | p.1∈half f.v f.b∧p.2∈half (-f.v) (-f.b)}
lemma sep_open (f:Blade C):IsOpen f.separates:=
 (isOpen_lt (show Continuous (fun p:C.M×C.M=> ⟪f.v,p.1⟫) by fun_prop)
  continuous_const).inter
   (isOpen_lt (show Continuous (fun p:C.M×C.M=> ⟪-f.v,p.2⟫) by fun_prop)
    continuous_const)
lemma sep {x y:C.M} (ne:x≠y): ∃f:Blade C,(x,y)∈ f.separates:=by
 have nz:y-x≠0:=sub_ne_zero.mpr ne.symm
 obtain ⟨b,l,r⟩:=exists_between (show ⟪y-x,x⟫ < ⟪y-x,y⟫ by
  rw [←sub_pos,←inner_sub_right];exact real_inner_self_pos.mpr nz)
 exact ⟨⟨_,b,nz⟩,l,by rwa [mem_half,inner_neg_left,neg_lt_neg_iff]⟩
end Blade
lemma subwindow (h:C.Window U) (l:V⊆U) (c:IsCell V):C.Window V:=
 ⟨c,h.bounded.imp fun _ b=>l.trans b⟩
lemma zero_out (h:C.Window U):0∉U:=
 let ⟨i,l⟩:=h.bounded
 fun m=>i.pos.le.not_gt (l m).1
lemma refine_window (h:C.Window U) (s:Finset (Blade C)):
  ∃g:Glass U, ∀i, ∀x∈ g.cell i, ∀y∈ g.cell i, ∀f∈ s,(x,y)∉ f.separates:=by
 induction s using Finset.cons_induction generalizing U with
 | empty=>
  rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨empty,by simp⟩
  · exact ⟨single h hx,by simp⟩
 | cons f _ _ ih=>
  let c:IsCut U f.v f.b:=⟨h.cell,f.ne,fun m=>(zero_out h m).elim⟩
  obtain ⟨L,l⟩:=ih (subwindow h inter_subset_left c.left)
  obtain ⟨R,r⟩:=ih (subwindow h inter_subset_left c.flip.left)
  refine ⟨join h c L R, ?_⟩
  rintro (i|i) x hx y hy j hj<;>rcases Finset.mem_cons.mp hj with e|m
  · subst j;rintro ⟨-,miss⟩
    rw [mem_half,inner_neg_left,neg_lt_neg_iff] at miss
    exact miss.not_gt (L.sub i hy).2
  · exact l _ _ hx _ hy _ m
  · subst j;rintro ⟨miss,-⟩
    have p:=(R.sub i hx).2
    rw [mem_half,inner_neg_left,neg_lt_neg_iff] at p
    exact p.not_gt miss
  · exact r _ _ hx _ hy _ m
lemma mesh (h:C.Window U) (compact:IsCompact (closure U))
  {ε:ℝ} (pos:0< ε):
  ∃g:Glass U, ∀i,g.cell i⊆Metric.ball (g.pt i) ε:=by
 have cmp:IsCompact ((closure U×ˢ closure U)∩{p | ε≤dist p.1 p.2}):=
  (compact.prod compact).inter_right (isClosed_le continuous_const (by fun_prop))
 obtain ⟨s,hs⟩:=cmp.elim_finite_subcover Blade.separates Blade.sep_open
  (fun _ m=>mem_iUnion.mpr (Blade.sep (dist_pos.mp (pos.trans_le m.2))))
 obtain ⟨g,r⟩:=refine_window h s
 refine ⟨g,fun i x hx=>Metric.mem_ball.mpr (lt_of_not_ge fun high=> ?_)⟩
 obtain ⟨f,hf,bad⟩:=mem_iUnion₂.mp (hs (a:=(x,g.pt i))
  ⟨⟨subset_closure (g.sub i hx),subset_closure (g.sub i (g.mem i))⟩,high⟩)
 exact r _ _ hx _ (g.mem i) _ hf bad
lemma focus (h:C.Window U) (compact:IsCompact (closure U))
  {s:C.M→ℝ} (hs:ContinuousOn s (closure U)) {ε:ℝ} (pos:0< ε)
  {I:Sort*} {H:I→Set C.M} (op: ∀i,IsOpen (H i))
  (cover:closure U⊆ ⋃ i,H i):
  ∃g:Glass U,(∀i, ∀x∈ g.cell i, |s x-s (g.pt i)| ≤ ε)∧
    ∀i, ∃j,g.cell i⊆H j:=by
 obtain ⟨δ,dp,osc⟩:=Metric.uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous hs) ε pos
 obtain ⟨r,rp,near⟩:=lebesgue_number_lemma_of_metric compact op cover
 obtain ⟨g,b⟩:=mesh h compact (lt_min dp rp)
 have m i:=subset_closure (g.sub i (g.mem i))
 refine ⟨g,fun i x hx=> ?_,fun i=>(near _ (m i)).imp fun _ l=>
  (b i).trans ((Metric.ball_subset_ball (min_le_right ..)).trans l)⟩
 rw [←Real.dist_eq]
 exact (osc x (subset_closure (g.sub i hx)) _ (m i)
  ((Metric.mem_ball.mp (b i hx)).trans_le (min_le_left ..))).le
end Glass
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
variable {I:Type} [Fintype I]
open Real (exp)
def High (a:ℝ) {A:Type*} [Norm A] (x:A):= ‖x‖ ≤exp (-a)
namespace High
variable {A:Type*} [NormedCommRing A] {x y:A} {a b:ℝ}
lemma zero:High a (0:A):=by simpa [High] using (Real.exp_pos _).le
lemma weaken (hx:High a x) (le:b≤a):High b x:=
 le_trans hx (Real.exp_le_exp.mpr (neg_le_neg le))
lemma neg (hx:High a x):High a (-x):=by simpa [High]
lemma mul (hx:High a x) (hy:High b y):High (a+b) (x*y):=by
 rw [High,neg_add,Real.exp_add]
 exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)
variable [IsUltrametricDist A]
lemma add (hx:High a x) (hy:High a y):High a (x+y):=
 (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
lemma sub (hx:High a x) (hy:High a y):High a (x-y):=
 sub_eq_add_neg x y ▸ hx.add hy.neg
lemma undo (h:High a (x-y)) (hx:High a x):High a y:=by simpa using hx.sub h
lemma redo (h:High a (x-y)) (hy:High a y):High a x:=by simpa using h.add hy
omit [Fintype I] in
lemma sum {x:I→A} {s:Finset I} (h: ∀i∈ s,High a (x i)):
  High a (∑i∈ s,x i):=by
 induction s using Finset.cons_induction with
 | empty=>rw [Finset.sum_empty];exact zero
 | cons _ _ _ ih=>
  simp only [Finset.forall_mem_cons] at h
  rw [Finset.sum_cons]
  exact h.1.add (ih h.2)
lemma relative {x y:I→A} (unit: ∀i,High 0 (x i)) (u: ∀i,High 0 (y i))
  (diff: ∀i,High a (x i-y i)) (e:I→I→Prop):
  High a (chord e x-chord e y):=by
 rw [chord,chord,←Finset.sum_sub_distrib]
 refine sum fun ⟨i,j⟩ _=> ?_
 rw [show x i*x j-y i*y j=(x i-y i)*x j+y i*(x j-y j) by ring]
 exact add (add_zero a ▸ (diff i).mul (unit j)) (zero_add a ▸ (u i).mul (diff j))
end High
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V W:Set C.M}
variable {K A:Type*} [CommRing K] [CommRing A] [Algebra K A]
variable (p:Action S K A)
variable {x y:A}
lemma mul_miss (u:IsCell U) (v:IsCell V) (w:IsCell W)
   {L:Set C.M} (l:IsCell L) (away:0∉L)
   (sum:U+V⊆L) (d:Disjoint (U+V) W)
   (hx:p.e C U x=x) (hy:p.e C V y=y):
   p.e C W (x*y)=0:=by
 obtain ⟨f,a,before,after⟩:=geometric_hahn_banach_open
   (u.convex.add v.convex) u.isOpen.add_right w.convex d
 have cell:=l.inter_half ((InnerProductSpace.toDual ℝ C.M).symm f) a
   (fun h=>(away h).elim)
 refine p.disjoint_range C w cell (disjoint_left.mpr fun k hk hm=> ?_)
   (p.mul C u v cell (fun k hk=>⟨sum hk,?_⟩) hx hy)
 · exact (after k hk).not_gt (by
     rw [←InnerProductSpace.toDual_symm_apply];exact hm.2)
 · rw [mem_half,InnerProductSpace.toDual_symm_apply]
   exact before k hk
lemma mul_miss_above (u:IsCell U) (v:IsCell V) (w:IsCell W)
   (d:Disjoint (U+V) W)
   {a:ℝ} (ha:0<a) (high:W⊆C.above a)
   (ux:U⊆C.above (-(a/4))) (vy:V⊆C.above (-(a/4)))
   (hx:p.e C U x=x) (hy:p.e C V y=y):
   p.e C W (x*y)=0:=by
 let L:=C.below (a/2)
 let H:=C.above (a/2)
 have h:=(half_pos ha).ne'
 have xl:IsCell (U∩L):=u.inter (C.below_cell h)
 have yl:IsCell (V∩L):=v.inter (C.below_cell h)
 have xh:IsCell (U∩H):=u.inter (C.above_cell h)
 have yh:IsCell (V∩H):=v.inter (C.above_cell h)
 have q:0<a/4:=by positivity
 have away:0∉C.above (a/4):=q.le.not_gt
 have arith:a/4=a/2+ -(a/4):=by ring
 rw [←hx,←p.hcut C u h,add_mul,map_add]
 refine add_eq_zero_iff_eq_neg.mpr ?_
 have zero:p.e C W (p.e C (U∩H) x*y)=0:=by
   refine mul_miss p xh v w (C.above_cell q.ne') away ?_
     (d.mono_left (add_subset_add inter_subset_left Subset.rfl))
     (p.idempotent C xh x) hy
   rintro _ ⟨_,hx',_,hy',rfl⟩
   exact arith.trans_lt (add_lt_add hx'.2 (vy hy'))
 rw [zero,neg_zero,←hy,←p.hcut C v h,mul_add,map_add]
 convert add_zero (0:A) using 2
 · refine p.disjoint_range C w (C.below_cell ha.ne')
     (disjoint_left.mpr fun k hw hl=>lt_asymm (show k.fst<a from hl) (high hw))
     (p.mul C xl yl (C.below_cell ha.ne') ?_
      (p.idempotent C xl _) (p.idempotent C yl _))
   rintro _ ⟨_,hx',_,hy',rfl⟩
   exact (add_lt_add hx'.2 hy'.2).trans_eq (add_halves a)
 · refine mul_miss p xl yh w (C.above_cell q.ne') away ?_
     (d.mono_left (add_subset_add inter_subset_left inter_subset_left))
     (p.idempotent C xl _) (p.idempotent C yh _)
   rintro _ ⟨_,hx',_,hy',rfl⟩
   exact (arith.trans (add_comm ..)).trans_lt (add_lt_add (ux hx'.1) hy'.2)
lemma mul_miss_window (u:C.Window U) (v:C.Window V) (w:IsCell W)
  (d:Disjoint (U+V) W)
  (hx:p.e C U x=x) (hy:p.e C V y=y):
  p.e C W (x*y)=0:=by
 obtain ⟨a,ha⟩:=u.bounded
 obtain ⟨b,hb⟩:=v.bounded
 have pos:=add_pos a.pos b.pos
 refine mul_miss p u.cell v.cell w (C.above_cell pos.ne') pos.le.not_gt ?_ d hx hy
 rintro _ ⟨_,hu,_,hv,rfl⟩
 exact add_lt_add (ha hu).1 (hb hv).1
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Wind
open MeasureTheory Set OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal
variable {ι:Type} [Fintype ι]
omit [Fintype ι] in
theorem measurable_slope:Measurable (slope (ι:=ι)):=by
 unfold slope;fun_prop
private abbrev split:=
 (MeasurableEquiv.piOptionEquivProd (fun _:Option ι=>ℝ)).symm
private theorem split_pos {f:Mom ι→ℝ≥0∞} (hf:Measurable f)
   (h: ∀p:Mom ι,p none≤0→f p=0):
   ∫⁻ p,f p= ∫⁻ r in Ioi 0, ∫⁻ x,f (split (x,r)):=by
 have e:Measure.map split (volume.prod volume)=(volume:Measure (Mom ι)):=
   Measure.pi_map_piOptionEquivProd (β:=fun _:Option ι=>ℝ) (fun _=>volume)
 rw [←e,lintegral_map hf (by fun_prop),
   lintegral_prod_symm _ (by fun_prop), ←lintegral_indicator measurableSet_Ioi]
 refine lintegral_congr fun r=> ?_
 by_cases hr:0<r
 · rw [indicator_of_mem (mem_Ioi.mpr hr)]
 · rw [indicator_of_notMem (show r∉ Ioi 0 from hr)]
   exact (lintegral_congr (fun _=>h _ (not_lt.mp hr))).trans lintegral_zero
private theorem key {r:ℝ} (hr:0<r) (x:Slope ι):
  dens ι (radius (dir x))*(r^2)⁻¹=
   dens ι (radius (r•dir x))*r^Fintype.card ι:=by
 simp [dens,dim,radius_smul,abs_of_pos hr,mul_pow,pow_succ]
 have:0<radius (dir x):=zero_lt_one.trans_le (one_le_radius_dir _)
 field_simp
set_option maxHeartbeats 1200000 in
theorem lambda_polar {f:Mom ι→ℝ≥0∞} (hf:Measurable f)
   (h: ∀p:Mom ι,p none≤0→f p=0):
   ∫⁻ p,f (mom ι p) ∂Λ (Space ι)=
    ∫⁻ r in Ioi (0:ℝ), ∫⁻ x,ENNReal.ofReal ((r^2)⁻¹)*f (r•dir x) ∂angular ι:=by
 rw [lambda_density hf (h 0 le_rfl),split_pos (by unfold dens radius;fun_prop) (by
   intro p hp
   rw [h p hp,mul_zero])]
 refine setLIntegral_congr_fun measurableSet_Ioi fun r hr=> ?_
 change 0<r at hr
 let g (x:Slope ι):=ENNReal.ofReal (dens ι (radius (split (x,r))))*f (split (x,r))
 have mg:Measurable g:=by unfold g dens radius;fun_prop
 trans ∫⁻ x,ENNReal.ofReal (r^Fintype.card ι)*g (r•x)
 · rw [lintegral_const_mul _ (by fun_prop), ←lintegral_map mg
      (show Measurable (fun x:Slope ι=>r•x) by fun_prop),
    Measure.map_addHaar_smul _ hr.ne',lintegral_smul_measure,smul_eq_mul,
    show Module.finrank ℝ (Slope ι)= Fintype.card ι by simp [Slope],
    abs_of_pos (by positivity), ←mul_assoc, ←ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one,one_mul]
 · rw [angular,lintegral_withDensity_eq_lintegral_mul _
    (by exact ((measurable_dens ι).comp (continuous_radius.comp continuous_dir).measurable).ennreal_ofReal)
    (by exact measurable_const.mul (hf.comp (continuous_dir.const_smul r).measurable))]
   refine lintegral_congr fun x=> ?_
   have pack:split (r•x,r)=r•dir x:=by
    ext (_|i)
    · change r=r•(1:ℝ)
      simp
    · rfl
   simp only [g,pack,Pi.mul_apply]
   rw [←mul_assoc, ←mul_assoc (ENNReal.ofReal (dens ι (radius (dir x)))),
      ←ENNReal.ofReal_mul (dens_nonneg _ (radius_nonneg _)),key hr,
      mul_comm _ (r^Fintype.card ι),ENNReal.ofReal_mul (by positivity)]
theorem lambda_mul {f:ℝ→ℝ≥0∞} {g:Slope ι→ℝ≥0∞}
   (hf:Measurable f) (h: ∀r≤0,f r=0) (hg:Measurable g):
   (∫⁻ p,f (mom ι p none)*g (slope (mom ι p)) ∂Λ (Space ι))=
    (∫⁻ r,ENNReal.ofReal ((r^2)⁻¹)*f r)* ∫⁻ x,g x ∂angular ι:=by
 rw [lambda_polar (f:=fun p=>f (p none)*g (slope p)) (by unfold slope;fun_prop)
    (fun p hp=>by rw [h _ hp,zero_mul]),
   ←lintegral_mul_const _ (by fun_prop), ←lintegral_indicator measurableSet_Ioi]
 refine lintegral_congr fun r=> ?_
 by_cases hr:0<r
 · rw [indicator_of_mem (mem_Ioi.mpr hr)]
   simp_rw [slope_smul _ hr.ne',slope_dir]
   simp only [Pi.smul_apply,dir_none,smul_eq_mul,mul_one, ←mul_assoc]
   rw [lintegral_const_mul _ hg]
 · rw [indicator_of_notMem (show r∉ Ioi 0 from hr),h r (not_lt.mp hr),mul_zero,zero_mul]
end OAI.NumberTheory.EllipticRank.Wind
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory
open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene}
abbrev plain:Flow.Ports where
 Label:=PEmpty
 Val:=fun _↦Unit
def ports (S:Scene):Option (FinPlace K)→Flow.Ports
 | none=>plain
 | some v=>{
   Label:=WLabel S
   Val:=fun _↦Ainf v.1
  }
abbrev Exact:=Test plain
abbrev Ticket (K α:Type) [Field K]:=Arch K→Exact α
def wt (K:Type) [Field K] [NumberField K]:ℝ:=(Module.finrank ℚ K:ℝ)⁻¹
structure Setup (K:Type) [Field K] [NumberField K] (S:Scene) where
 carrier:Type→Type 1
 finite {α} (x:carrier α):Finite α
 nonempty {α} (x:carrier α):Nonempty α
 liquid {α}:carrier α→Ticket K α→ℝ
 cost (v:Option (FinPlace K))
  (I:Type) [Fintype I] (α:I→Type) (x: ∀i,carrier (α i))
  (Ω:Type) (e:Ω≃ ∀i,α i)
  (s:I→ℝ) (t:Test (ports S v) Ω):ℝ
 ray {α}:carrier α→S.Site→Prop
 world {α}:carrier α→(v:FinPlace K)→World S v.1 α
def Desk (P:Setup K S) (α:Type):=P.carrier α
variable {P:Setup K S} {α β γ A B:Type}
namespace Desk
variable (x:Desk P α)
lemma finite:Desk P α→Finite α:=P.finite
lemma nonempty:Desk P α→Nonempty α:=P.nonempty
def liquid:Ticket K α→ℝ:=P.liquid x
def ht:=x.liquid 0
def world (v:FinPlace K):World S v.1 α:=P.world x v
def Carries (f:α→A) (y:Desk P β) (g:β→A):Prop:=
 ∀v,(x.world v).Carries f (y.world v) g
end Desk
abbrev Setup.flow (P:Setup K S):Flow where
 V:=FinPlace K
 weight _:=wt K
 ports:=ports S
 Desk:=(α:Type)×Desk P α
 Sym:=Sigma.fst
 inh d:=d.2.nonempty
 fin d:=d.2.finite
 ht d:=d.2.ht
 cost v I _ d:=P.cost v I (fun i=>(d i).1) (fun i=>(d i).2)
namespace Desk
variable (x:Desk P α)
abbrev bundle:P.flow.Desk:=⟨α,x⟩
abbrev ctx:Ctx P.flow:= .single x.bundle
abbrev H (f:α→A):=x.ctx.ent f
abbrev e:=x.H id
abbrev Dom (f:α→A) (y:Desk P β) (g:β→A):Prop:=
 x.ctx.Dom f y.ctx g
end Desk
def widenRead {J:Flow.Ports}:Read plain α→Read J α
 | ⟨d, .exact _,f⟩=> .exact d f
 | ⟨_, .probe p,_⟩=>p.elim
def widen {J:Flow.Ports}:Exact α →+Test J α where
 toFun t:=t.reads.map widenRead
 map_zero' :=rfl
 map_add' _ _:=Multiset.map_add _ _ _
@[simp]
lemma widen_exact {J:Flow.Ports} (d:ℝ) (f:α→A):
 widen (Test.exact d f)=(Test.exact d f:Test J α):=rfl
abbrev bandLabel (F:Frame S) (b:Band) (k:ℕ):WLabel S where
 F:=F
 U:=F.slab b
 cell:=F.slab_cell b
 pos:=⟨b.a,b.b,b.pos,subset_rfl⟩
 k:=k
structure Sound (c:Ctx P.flow) (v:FinPlace K) (s:c.I→ℝ)
  (t:Test (ports S (some v)) c.Ω) (h:ℝ) (w:World S v.1 c.Ω):Prop where
 forward:w.Forward
 carry (i):((c.desk i).2.world v).Carries id w (c.sym i)
 exact {d:ℝ} {A:Type} {f:c.Ω→A}:
  Read.exact d f∈ t+c.reveals s→
   ∀(g:A→Ainf v.1) (l:WLabel S),w.Hit l 0 (d-h) (g∘f)
 probe {d l f}:Read.probe d l f∈ t→w.Hit l 0 (d-h) f
 (add_probe (u:Test (ports S (some v)) c.Ω)
  (d:ℝ) (l:WLabel S) (f:c.Ω→Ainf v.1)
  (a b:ℝ) (m:ℕ) (hm:m≤l.k) (hab: ∀q∈l.U,0≤a+q.fst*b):
  w.Hit {l with k:=m} 0 (d-h) f→
  w.Hit l (-a) (d-h-b) f→
   c.Q (some v) s (t+u+Test.probe d l f)≤
    c.Q (some v) s (t+u)+
    ((l.k-m:ℕ):ℝ)*(l.F.mass l.U*a+l.F.moment l.U*b))
 (add_digit (u:Test (ports S (some v)) c.Ω)
  (d:ℝ) (F:Frame S) (b:Band) (k:ℕ) (f:c.Ω→ℤ):
  b.a*(v.1.val:ℝ)=b.b→
  h≤d→
  w.Hit (bandLabel F b k) 0 (d-h) (fun x=>(f x:Ainf v.1))→
   c.Q (some v) s
    (t+u+Test.exact d (fun x=>(f x:ZMod (v.1.val^k))))≤c.Q (some v) s (t+u))
class Probing (P:Setup K S):Prop where
 sound (c:Ctx P.flow) (v:FinPlace K) (s) (t) (h):
  (∀i,h≤ s i)→ ∃w,Sound c v s t h w
 single {α:Type} (x:Desk P α) (v:FinPlace K):
  Sound x.ctx v 0 0 0 (x.world v)
 quiet {α:Type} (x:Desk P α) (v:FinPlace K):
  (x.world v).Quiet id→x.e=0
 cold (c:Ctx P.flow) (v:FinPlace K) (s:c.I→ℝ) (t:Exact c.Ω):
  Tendsto (fun r:ℝ=>
   c.Q (some v) (r•s) (widen (t.retime (r* ·)))/r)
   atTop (𝓝 (c.Q none s t))
 scale (c:Ctx P.flow) (s:c.I→ℝ) (t:Exact c.Ω) {r:ℝ} (hr:0≤r):
  c.Q none (r•s) (t.retime (r* ·))=r*c.Q none s t
def Desk.Vanish (x:Desk P α) (f:α→A):Prop:=
 ∀(v:FinPlace K) (F:Frame S) (U:Set F.M),IsCell U→PosBand U→
  ∀g:A→Ainf v.1,(x.world v).proj F U (g∘f)=0
structure Kernel (x:Desk P α) (f:α→A) (k:Desk P α) (r:ℝ):Prop where
 dom:k.Dom id x id
 carry:x.Carries id k id
 e:k.e=x.e-x.H f
 trivial:k.H f=0
 vanish:k.Vanish f
 nonneg:0≤r
 subgradient (d:ℝ) (hd:0≤d) (t:Exact α):
  d*x.H f+k.ctx.Q none 0 t≤x.ctx.Q none 0 (t+Test.exact d f)
 budget (t:Ticket K α) (d:Arch K→ℝ) (hd: ∀w,0≤d w) (a:Request P.flow):
  k.liquid t+r+a.rebate x.ctx f+wt K*(∑w,d w*x.H f)≤
   x.liquid (fun w=>t w+Test.exact (d w) f)
structure Block (x:Desk P α) (f:α→A) (r ε:ℝ) where
 I:Type
 [fintype:Fintype I]
 [nonempty:Nonempty I]
 y:Desk P (I→Set.range f)
 carry (i:I):x.Carries f y (fun z=>z i)
 dom:y.ctx.Dom id
  (.ofFamily (fun _:I=>x.bundle))
  (fun z i=>Set.rangeFactorization f (z i))
 e:y.e= Fintype.card I*x.H f
 ht:y.ht≤ Fintype.card I*(r+ ε)
instance cabLaunchInst0038x1:(fun {t:Sort _} (_:t)=>t) (@Block.fintype):= @Block.fintype
instance cabLaunchInst0038x2:(fun {t:Sort _} (_:t)=>t) (@Block.nonempty):= @Block.nonempty
structure Image (x:Desk P α) (f:α→A) (y:Desk P (Set.range f)):Prop where
 carry:x.Carries f y Subtype.val
 dom:y.Dom Subtype.val x f
 e:y.e=x.H f
 ht:y.ht≤x.ht
structure Merge (c:Ctx P.flow) (x:Desk P c.Ω):Prop where
 carry (i):(c.desk i).2.Carries id x (c.sym i)
 H {A:Type} (f:c.Ω→A):x.H f=c.ent f
 joint (z:Ctx P.flow) (v:Option (FinPlace K)) (d:ℝ) (s:z.I→ℝ)
  (t:Test (ports S v) (c.Ω×z.Ω)):
  (x.ctx.prod z).Q v (Sum.elim (fun _=>d) s) t=
   (c.prod z).Q v (Sum.elim (fun _=>d) s) t
 liquid (t: ∀i,Ticket K (c.desk i).1):
  x.liquid (fun w=> ∑i,(t i w).pull (c.sym i))≤
   ∑i,(c.desk i).2.liquid (t i)
class Grading (P:Setup K S):Prop where
 [laws:Flow.Laws P.flow]
 fresh (α:Type) [Nonempty α] [Finite α]:
  ∃x:Desk P α,x.e=Real.log (Nat.card α)∧x.ht=0
 liquid {α:Type} (x:Desk P α) {t u:Ticket K α}:
  (∀w,t w≤u w+Test.exact 0 id)→x.liquid t≤x.liquid u
 merge (c:Ctx P.flow): ∃x,Merge c x
 image {α A:Type} (x:Desk P α) (f:α→A): ∃y,Image x f y
 reveal {α A:Type} (x:Desk P α) (f:α→A):
  ∃k r,Kernel x f k r∧ ∀ε>0,Nonempty (Block x f r ε)
instance cabLaunchInst0038x3:(fun {t:Sort _} (_:t)=>t) (@Grading.laws):= @Grading.laws
def Desk.Wall (x:Desk P α) (F:Frame S) (n:F.M) (f:α→A):Prop:=
 ∀(v:FinPlace K) (U:Set F.M),IsCell U→HBd U→
  (∃b>0, ∀q∈U,b≤ ⟪n,q⟫)→
  ∀g:A→Ainf v.1,(x.world v).proj F U (g∘f)=0
def flankFee (F:Frame S) (n:F.M):=(1+n.fst/ ‖n‖)/2
structure Flank (x:Desk P α) (F:Frame S) (n:F.M)
  (f:α→A) (y:Desk P α):Prop where
 dom:y.Dom id x id
 carry:x.Carries id y id
 liquid (t):y.liquid t≤x.liquid t
 wall:y.Wall F n f
 loss:x.e-y.e≤ flankFee F n*Config.rangeLog f
def chamber (F:Frame S) (N:Finset F.M):Set F.M:=
 {q | 0<q.fst∧ ∀n∈N, ⟪n,q⟫ <0}
def chamberWeight (F:Frame S) (N:Finset F.M):ℝ:=
 Real.sqrt (2*Real.pi)*
  ∫q in chamber F N,q.fst ∂(ProbabilityTheory.stdGaussian F.M)
def Desk.Ray (x:Desk P α) (p:S.Site):Prop:=P.ray x p
def Desk.Confinement (x:Desk P α) (F:Frame S) (n:F.M) (f:α→A):Prop:=
 ∀(v:FinPlace K) (U:Set F.M),IsCell U→PosBand U→
  (∀q∈U,0≤ ⟪n,q⟫)→
  ∀g:A→Ainf v.1,(x.world v).proj F U (g∘f)=0
structure Chamber (x:Desk P α) (F:Frame S) (N:Finset F.M):Prop where
 ht:x.ht=0
 e:x.e=chamberWeight F N*Real.log (Nat.card α)
 ray: ∀n∈N,x.Ray (F.site n)
 wall: ∀n∈N,x.Confinement F n id
class Angular (P:Setup K S):Prop where
 flank {α A:Type} (x:Desk P α) (F:Frame S) (n:F.M)
  (hn:n≠0) (f:α→A): ∃y,Flank x F n f y
 scale_ray {α:Type} (x:Desk P α) {p} {t:ℝ} (ht:0< t):
  x.Ray p→x.Ray (t•p)
 chamber (α:Type) [Nonempty α] [Finite α] (F:Frame S)
  (N:Finset F.M) (hn:0∉N):
  ∃x:Desk P α,Chamber x F N
 common (c:Ctx P.flow) (F:Frame S) (N:Finset F.M) (hn:0∉N)
  (h: ∀i, ∀n∈N,(c.desk i).2.Ray (F.site n)) {A:Type} (f:c.Ω→A):
  c.ent f≤chamberWeight F N*Config.rangeLog f
def Desk.Tag (x:Desk P α) (b:Band) (f:α→𝓞 K):Prop:=
 ∀(v:FinPlace K) (F:Frame S) (j:Band),j.Inside b→
  (x.world v).Tag F (F.slab j) v.2 1 f
def Spread {I:Type} (v:FinPlace K) (f:I→α→𝓞 K):Prop:=
 ∃z:α→I→ZMod v.1.val,
  (∀i x, ‖v.2 (f i x)-(z x i).val‖ <1)∧
  ∀a b,Nat.card {x // z x=a}=Nat.card {x // z x=b}
structure Marker {I:Type} [Fintype I] (x:Desk P α) (b:I→Band)
  (f:I→α→𝓞 K):Prop where
 tag (i):x.Tag (b i) (f i)
 e:x.e=Real.log (Nat.card α)- ∑i,(b i).ell
 liquid {U:Arch K→Type} (r: ∀σ,α→U σ) (d:Arch K→ℝ) (hd: ∀σ,0<d σ)
  (c: ∀σ,Config.Cert b f (r σ) σ (d σ)):
  x.liquid (fun σ=>Test.exact (d σ) (r σ))≤
   wt K* ∑σ,(d σ*Config.rangeLog (r σ)+(c σ).bound)
def expand (b:Band) (k:ℝ) (hk:1<k):Band where
 a:=b.a/k
 b:=b.b*k
 pos:=div_pos b.pos (lt_trans zero_lt_one hk)
 lt:=lt_trans (div_lt_self b.pos hk) (b.lt.trans (lt_mul_of_one_lt_right b.pos' hk))
def factor (b:Band) (k:ℝ):=b.b+(b.b-b.a)/2/(k-1)
def radialNorm (x:Desk P α) (v:FinPlace K) (F:Frame S) (j:Band)
  (f:α→𝓞 K):ℝ:=
 ‖(x.world v).M.act.e F (F.slab j) ((x.world v).x.val fun a=>v.2 (f a))‖
def Reward (x:Desk P α) (b:Band) (f:α→𝓞 K) (v:FinPlace K) (r:ℝ):Prop:=
 r=0∨0<r∧ ∃(k:ℝ) (hk:1<k) (F:Frame S),
  radialNorm x v F (expand b k hk) f≤Real.exp (-(factor b k*r))
def Width (f:α→𝓞 K) (h:ℝ):Prop:=
 ∀(σ:Arch K) (a), ‖σ (f a)‖ ≤Real.exp h
structure SensorStep (x:Desk P α) (b:Band) (f:α→𝓞 K) (y:Desk P α):Prop where
 dom:y.Dom id x id
 carry:x.Carries id y id
 tag:y.Tag b f
 loss:x.e-y.e≤b.ell
 ht (h β:ℝ) (h0:0≤h) (hf:Width f h) (hβ:1≤ β)
  (s:Finset (FinPlace K)) (r:FinPlace K→ℝ) (hr: ∀v∈ s,Reward x b f v (r v)):
  y.ht-x.ht≤
   (x.e-y.e)*((h+β)/b.a-wt K* ∑v∈ s,r v)+100*Real.exp (-β)/b.a
class Sensors (P:Setup K S):Prop where
 cap {α I:Type} [Fintype I] (x:Desk P α) (v:FinPlace K)
  (b:I→Band) (f:I→α→𝓞 K)
  (hb: ∀i,(b i).b≤(b i).a*(v.1.val:ℝ))
  (hs:Spread v f) (htag: ∀i,x.Tag (b i) (f i)):
  x.e≤Real.log (Nat.card α)- ∑i,(b i).ell
 marker {α I:Type} [Nonempty α] [Finite α] [Fintype I] (v:FinPlace K)
  (b:I→Band) (f:I→α→𝓞 K)
  (hb: ∀i,(b i).b≤(b i).a*(v.1.val:ℝ))
  (hs:Spread v f): ∃x:Desk P α,Marker x b f
 sensor {α:Type} (x:Desk P α) (b:Band) (f:α→𝓞 K):
  ∃y,SensorStep x b f y
class Laws (P:Setup K S):Prop extends
 Probing P,Grading P,Angular P,Sensors P
end OAI.NumberTheory.RankCircuits.DeskTheory
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Spectrum
lemma compile_eq {S:Scene} {p:Nat.Primes} {α:Type}
 (l:WLabel S) (f:α→Ainf p) (j:ℤ) (c h d:ℝ):
 l.compile f j c h d=(Multiset.range l.k).map (l.test f j c h d):=by unfold WLabel.compile;rfl
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Reel
def unit (C:Costs S K):Reel C Unit Unit:=
 ⟨fun _=>0,id⟩
@[simp] lemma unit_shot (s):(unit C).shot s=0:=rfl
@[simp] lemma unit_port:(unit C).port= id:=rfl
lemma stock_unit:(unit C).Stock where
 light:=Light.const _
 valid _:=valid_zero
 capture _:=by
  have h:(0:Shot C Unit).bill .cold=0:=by
   simpa using Shot.scale_bill (x:=(0:Shot C Unit)) valid_zero le_rfl
  simp [h]
 onto:=Function.surjective_id
 ported:=fun _ _ _ _ _=>Subsingleton.elim ..
 joined:=⟨rfl,rfl,fun _ _=>Shot.Adv.zero⟩
 hom:=fun _ _ _ _=>(map_zero _).symm
def prod (x:Reel C Ω α) (y:Reel C Ω' β):Reel C (Ω× Ω') (α× β) where
 shot s:=(x.shot s).prod (y.shot s)
 port:=Prod.map x.port y.port
variable {x x' x'' :Reel C Ω α} {y y' y'' :Reel C Ω' β}
@[simp] lemma prod_shot {s}:(x.prod y).shot s=(x.shot s).prod (y.shot s):=rfl
@[simp] lemma prod_port:(x.prod y).port=Prod.map x.port y.port:=rfl
lemma prod_trial (T:Config S K α) (U:Config S K β) (s:Clock):
   (x.prod y).trial (T.prod U) s=(x.trial T s).prod (y.trial U s):=by
 apply Shot.ext
 · simp only [trial_cfg,prod_shot,Shot.cfg_prod,prod_port,Config.prod,
    map_add,pull_pull]
   abel
 · rfl
lemma prod_comm_iso (x:Reel C Ω α) (y:Reel C Ω' β):
  (x.prod y).Iso (y.prod x) (Equiv.prodComm ..) (Equiv.prodComm ..):=by
 refine ⟨fun s=> ?_,rfl⟩
 simp only [prod_shot,Shot.prod,map_add,Shot.pull_pull]
 exact add_comm ..
lemma prod_assoc_iso {Ω'' γ:Type} (x:Reel C Ω α) (y:Reel C Ω' β) (z:Reel C Ω'' γ):
  ((x.prod y).prod z).Iso (x.prod (y.prod z)) (Equiv.prodAssoc ..) (Equiv.prodAssoc ..):=by
 refine ⟨fun s=> ?_,rfl⟩
 simp only [prod_shot,Shot.prod,map_add,Shot.pull_pull]
 exact add_assoc ..
lemma prod_unit_iso (x:Reel C Ω α):
  (x.prod (unit C)).Iso x (Equiv.prodPUnit _) (Equiv.prodPUnit _):=by
 refine ⟨fun s=> ?_,rfl⟩
 simp only [prod_shot,unit_shot,Shot.prod,map_zero,add_zero];rfl
lemma Iso.prod {A B α' β' :Type} {u:Reel C A α'} {v:Reel C B β'}
   {e E d D} (h:x.Iso u e E) (k:y.Iso v d D):
   (x.prod y).Iso (u.prod v) (e.prodCongr d) (E.prodCongr D):=by
 constructor
 · intro s
   simp only [prod_shot,h.shot,k.shot,Shot.prod,map_add,Shot.pull_pull]
   rfl
 · funext ⟨i,j⟩;exact Prod.ext (h.comm i) (k.comm j)
omit [NumberField K] in
lemma prod_holds {X:Config S K Ω} {Y:Config S K Ω'} {p:S.Site}
  {f:Ω→α} {g:Ω'→β} (h:X.Holds p f) (k:Y.Holds p g):
  (X.prod Y).Holds p (Prod.map f g):=
 fun _ _ a=>Prod.ext ((h.pull Prod.fst).add a) ((k.pull Prod.snd).add_left a)
lemma Ported.prod (hx:Ported x) (hy:Ported y):Ported (x.prod y):=
 fun _ hs=>prod_holds (hx hs) (hy hs)
lemma Joined.prod (hx:Joined x x' x'') (hy:Joined y y' y''):
   Joined (x.prod y) (x'.prod y') (x''.prod y''):=
 ⟨congrArg₂ Prod.map hx.left hy.left,congrArg₂ Prod.map hx.right hy.right,
   fun hs ht=>(hx.adv hs ht).prod (hy.adv hs ht)⟩
lemma Scaled.prod {r:ℝ} (hx:Scaled x x' r) (hy:Scaled y y' r):
   Scaled (x.prod y) (x'.prod y') r:=
 ⟨congrArg₂ Prod.map hx.port hy.port,fun hs=>by
   rw [prod_shot,prod_shot,hx.eq hs,hy.eq hs,Shot.scale_prod]⟩
lemma Hom.prod (hx:x.Hom) (hy:y.Hom):(x.prod y).Hom:=
 fun _ hr _ hs=>((hx.scaled hr).prod (hy.scaled hr)).eq hs
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
lemma Pulse.prod (hx:x.Pulse) (hy:y.Pulse):(x.prod y).Pulse where
 light:=hx.light.combine hy.light Shot.prod
 valid hs:=(hx.valid hs).prod (hy.valid hs)
 capture a:=by
  have h:=(hx.capture a).add (hy.capture a)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge a] with s hs
  exact (Shot.prod_bill _ (hx.valid (sub_nonneg.mpr hs)) (hy.valid (sub_nonneg.mpr hs))).symm
lemma Reaches.prod (hx:x.Reaches x') (hy:y.Reaches y'):
  (x.prod y).Reaches (x'.prod y'):=by
 obtain ⟨_,a,b,c⟩:=hx
 obtain ⟨_,u,v,w⟩:=hy
 exact ⟨_,a.prod u,b.prod v,c.prod w⟩
lemma Roll.prod (hx:x.Roll) (hy:y.Roll):(x.prod y).Roll:=
 ⟨hx.toPulse.prod hy.toPulse,hx.reaches.prod hy.reaches⟩
lemma Stock.prod (hx:x.Stock) (hy:y.Stock):(x.prod y).Stock:=
 ⟨hx.toPulse.prod hy.toPulse,hx.onto.prodMap hy.onto,hx.ported.prod hy.ported,
   hx.joined.prod hy.joined,hx.hom.prod hy.hom⟩
lemma Quote.prod {u:Shot C Ω} {v:Shot C Ω'}
   (hx:x.Quote u) (hy:y.Quote v):(x.prod y).Quote (u.prod v):=by
 refine ⟨hx.valid.prod hy.valid,fun a=> ?_⟩
 obtain ⟨d,l,e⟩:=hx.complete_to a
 obtain ⟨d',l',e'⟩:=hy.complete_to a
 refine ⟨fun t=>(d t).prod (d' t), ?_, ?_⟩
 · have h:=l.add l'
   rw [add_zero] at h
   refine h.congr' ?_
   filter_upwards [e,e'] with t i j
   exact (Shot.prod_bill _ i.1 j.1).symm
 · filter_upwards [e,e'] with t ⟨i,h,k⟩ ⟨j,h',k'⟩
   exact ⟨i.prod j,prod_holds h h',k.prod k'⟩
lemma Roll.price_prod (hx:x.Roll) (hy:y.Roll) (v:Flavor K)
  {T:Config S K α} {U:Config S K β} (hT:T.Good) (hU:U.Good):
  (x.prod y).price v (T.prod U)=x.price v T+y.price v U:=by
 have hp:(T.prod U).Good:=by simp [Config.prod,hT,hU]
 apply tendsto_nhds_unique ((hx.prod hy).tendsto v hp)
 refine ((hx.tendsto v hT).add (hy.tendsto v hU)).congr' ?_
 filter_upwards [eventually_ge 0] with s hs
 rw [prod_trial,Shot.prod_bill v (hx.trial_valid hT hs) (hy.trial_valid hU hs)]
lemma Roll.base_prod (hx:x.Roll) (hy:y.Roll) (v:Flavor K):
  (x.prod y).price v 0=x.price v 0+y.price v 0:=by
 simpa [Config.prod] using hx.price_prod hy v good_zero good_zero
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
def spindle:Axis:=6
namespace Stage
variable {K:Type} [Field K] {R:Stage K} {x y z:R.A}
 {a b c r s:ℝ} {P Q V:R.Port} {l:Line}
structure Lin (R:Stage K) (f:R.A→R.A):Prop where
 add x y:f (x+y)= f x+f y
 smul (s:K) x:f (s•x)= s•f x
 tot:R.Regular f
namespace Lin
variable {f g:R.A→R.A}
def linear (h:R.Lin f):R.A→ₗ[K] R.A:=
 { toFun:=f,map_add' :=h.add,map_smul' :=h.smul }
lemma zero (h:R.Lin f):f 0=0:=map_zero h.linear
lemma neg (h:R.Lin f) (x):f (-x)= -f x:=map_neg h.linear x
lemma sub (h:R.Lin f) (x y):f (x-y)= f x-f y:=map_sub h.linear x y
lemma sum (h:R.Lin f) {J:Type*} (s:Finset J) (x:J→R.A):
  f (∑j∈ s,x j)= ∑j∈ s,f (x j):=
 map_sum h.linear x s
lemma of_map (f:R.A→ₗ[K] R.A) (h:R.Regular f):R.Lin f:=
 ⟨map_add f,f.map_smul,h⟩
lemma id:R.Lin (fun x=>x):=⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _ h=>h⟩
lemma comp (hf:R.Lin f) (hg:R.Lin g):R.Lin (fun x=>f (g x)):=
 ⟨fun x y=>by simp only [hg.add,hf.add],
  fun s x=>by simp only [hg.smul,hf.smul],
  fun _ _ h=>hf.tot (hg.tot h)⟩
lemma nul:R.Lin (fun _=>0):=
 ⟨fun _ _=>(add_zero _).symm,fun _ _=>(smul_zero _).symm,fun _ _ _=>R.zero⟩
lemma plus (hf:R.Lin f) (hg:R.Lin g):R.Lin (fun x=>f x+g x):=
 of_map (hf.linear+hg.linear) (fun _ _ h=>(hf.tot h).add (hg.tot h))
lemma minus (hf:R.Lin f) (hg:R.Lin g):R.Lin (fun x=>f x-g x):=
 of_map (hf.linear-hg.linear) (fun _ _ h=>(hf.tot h).sub (hg.tot h))
lemma right (y:R.A):R.Lin (fun x=>x*y):=
 ⟨fun x z=>add_mul x z y,fun s x=>smul_mul_assoc s x y,fun _ _ h=>h.right y⟩
lemma left (y:R.A):R.Lin (fun x=>y*x):=by
 simp only [mul_comm y]
 exact right y
lemma high (l t):R.Lin (R.high l t):=
 of_map _ (fun _ _ h=>h.high l t)
lemma slice (i):R.Lin (R.slice i):=
 of_map _ (fun _ _ h=>h.slice i)
end Lin
def Port.Hardy (P:R.Port):= ∀l:Line,l.axis= spindle→P.Safe l
lemma Port.All.hardy (h:P.All):P.Hardy:=fun l _=>h l
lemma mark_hardy (hl:l.axis≠spindle):(R.Mark l a).Hardy:=
 fun _ e=>mark_safe (.diff (e.symm ▸ hl))
structure Blade (R:Stage K) (f:R.A→R.A):Prop extends R.Lin f where
 pass: ∀{P:R.Port},P.Hardy→ ∀{x},P x→P (f x)
namespace Blade
variable {f g:R.A→R.A}
lemma id:R.Blade (fun x=>x):=⟨.id,fun _ _ h=>h⟩
lemma minus (hf:R.Blade f) (hg:R.Blade g):R.Blade (fun x=>f x-g x):=
 ⟨hf.toLin.minus hg.toLin,fun p _ h=>(hf.pass p h).sub (hg.pass p h)⟩
lemma comp (hf:R.Blade f) (hg:R.Blade g):R.Blade (fun x=>f (g x)):=
 ⟨hf.toLin.comp hg.toLin,fun p _ h=>hf.pass p (hg.pass p h)⟩
lemma high (hl:l.axis= spindle) (t):R.Blade (R.high l t):=
 ⟨.high l t,fun p _ h=>h.high (p l hl) t⟩
lemma slice (i):R.Blade (R.slice i):=
 ⟨.slice i,fun _ _ h=>h.slice i⟩
lemma above (hc:c≠0):R.Blade (R.above c):=
 ⟨.of_map _ (fun _ _ h=>h.above c),fun _ _ h=>h.above hc⟩
lemma below (hc:c≠0):R.Blade (R.below c):=
 ⟨.of_map _ (fun _ _ h=>h.below c),fun _ _ h=>h.below hc⟩
lemma slab (ha:a≠0) (hb:b≠0):R.Blade (R.slab a b):=
 (above ha).comp (below hb)
end Blade
structure Form (R:Stage K) (f:R.A→R.A→R.A):Prop where
 lin1 y:R.Lin (fun x=>f x y)
 lin2 x:R.Lin (f x)
 pass {P Q V:R.Port}:P.Hardy→Q.Hardy→V.Hardy→P.Product Q V→
  ∀ ⦃x y⦄,P x→Q y→V (f x y)
namespace Form
variable {f g:R.A→R.A→R.A}
lemma nul:R.Form (fun _ _=>0):=
 ⟨fun _=> .nul,fun _=> .nul,fun _ _ _ _ _ _ _ _=>Port.zero _⟩
lemma mul:R.Form (fun x y=>x*y):=
 ⟨Lin.right,Lin.left,fun _ _ _ h=>h⟩
lemma flip (h:R.Form f):R.Form (fun x y=>f y x):=
 ⟨h.lin2,h.lin1,fun p q v t _ _ hx hy=>h.pass q p v t.symm hy hx⟩
lemma plus (hf:R.Form f) (hg:R.Form g):R.Form (fun x y=>f x y+g x y):=
 ⟨fun y=>(hf.lin1 y).plus (hg.lin1 y),fun x=>(hf.lin2 x).plus (hg.lin2 x),
  fun p q v t _ _ hx hy=>(hf.pass p q v t hx hy).add (hg.pass p q v t hx hy)⟩
lemma minus (hf:R.Form f) (hg:R.Form g):R.Form (fun x y=>f x y-g x y):=
 ⟨fun y=>(hf.lin1 y).minus (hg.lin1 y),fun x=>(hf.lin2 x).minus (hg.lin2 x),
  fun p q v t _ _ hx hy=>(hf.pass p q v t hx hy).sub (hg.pass p q v t hx hy)⟩
lemma sum {J:Type*} {f:J→R.A→R.A→R.A} (h: ∀j,R.Form (f j))
  (s:Finset J):R.Form (fun x y=> ∑j∈ s,f j x y):=by
 classical
 induction s using Finset.induction with
 | empty=>simp only [Finset.sum_empty];exact nul
 | @insert j s hj ih=>
  simp only [Finset.sum_insert hj]
  exact (h j).plus ih
lemma pre (hf:R.Form f) {g h} (hg:R.Blade g) (hh:R.Blade h):
   R.Form (fun x y=>f (g x) (h y)):=
 ⟨fun _=>(hf.lin1 _).comp hg.toLin,fun _=>(hf.lin2 _).comp hh.toLin,
   fun p q v t _ _ hx hy=>hf.pass p q v t (hg.pass p hx) (hh.pass q hy)⟩
lemma post (hf:R.Form f) {g} (hg:R.Blade g):R.Form (fun x y=>g (f x y)):=
 ⟨fun _=>hg.toLin.comp (hf.lin1 _),fun _=>hg.toLin.comp (hf.lin2 _),
   fun p q v t _ _ hx hy=>hg.pass v (hf.pass p q v t hx hy)⟩
lemma zero1 (hf:R.Form f) (y):f 0 y=0:=(hf.lin1 y).zero
lemma zero2 (hf:R.Form f) (x):f x 0=0:=(hf.lin2 x).zero
lemma add1 (hf:R.Form f) (x y z):f (x+z) y= f x y+f z y:=
 (hf.lin1 y).add _ _
lemma sub1 (hf:R.Form f) (x y z):f (x-z) y= f x y-f z y:=
 (hf.lin1 y).sub _ _
lemma smul1 (hf:R.Form f) (c:K) (x y):f (c•x) y=c•f x y:=
 (hf.lin1 y).smul _ _
lemma sum1 (hf:R.Form f) {J:Type*} (s:Finset J) (x:J→R.A) (y):
  f (∑j∈ s,x j) y= ∑j∈ s,f (x j) y:=
 (hf.lin1 y).sum _ _
lemma add2 (hf:R.Form f) (x y z):f x (y+z)= f x y+f x z:=
 (hf.lin2 x).add _ _
lemma sub2 (hf:R.Form f) (x y z):f x (y-z)= f x y-f x z:=
 (hf.lin2 x).sub _ _
lemma smul2 (hf:R.Form f) (c:K) (x y):f x (c•y)=c•f x y:=
 (hf.lin2 x).smul _ _
lemma sum2 (hf:R.Form f) {J:Type*} (s:Finset J) (y:J→R.A) (x):
  f x (∑j∈ s,y j)= ∑j∈ s,f x (y j):=
 (hf.lin2 x).sum _ _
lemma slices1 (hf:R.Form f) (x y):R.Tot (fun i=>f (R.slice i x) y) (f x y):=
 (hf.lin1 y).tot (R.slices x)
lemma slices2 (hf:R.Form f) (x y):R.Tot (fun i=>f x (R.slice i y)) (f x y):=
 (hf.lin2 x).tot (R.slices y)
lemma ge (hf:R.Form f) (hx:R.Ge a x) (hy:R.Ge b y):
  R.Ge (a+b) (f x y):=
 hf.pass ge_all.hardy ge_all.hardy ge_all.hardy ge_prod hx hy
lemma le (hf:R.Form f) (hx:R.Le a x) (hy:R.Le b y):
  R.Le (a+b) (f x y):=
 hf.pass le_all.hardy le_all.hardy le_all.hardy le_prod hx hy
lemma pos (hf:R.Form f) (hx:R.Pos x) (hy:R.Pos y):
  R.Pos (f x y):=
 hf.pass ge_all.hardy ge_all.hardy ge_all.hardy pos_prod hx hy
lemma rate (hf:R.Form f) (hx:R.Rate a x) (hy:R.Rate b y):
   R.Rate (a+b) (f x y):=
 ⟨hf.ge hx.ge hy.ge,hf.le hx.le hy.le⟩
lemma mark (hf:R.Form f) (hl:l.axis≠spindle) (hx:R.Mark l a x) (hy:R.Mark l b y):
  R.Mark l (a+b) (f x y):=
 hf.pass (mark_hardy hl) (mark_hardy hl) (mark_hardy hl) mark_prod hx hy
end Form
variable {i j:R.I}
lemma input (hx:R.Pos x) (hx' :R.slice i x≠0)
  (hz:R.Rate r z) (hne:z≠0)
  (hg: ∀ ⦃c⦄,R.Ge c (R.slice i x)→R.Ge c z):
  ∃a,0≤a∧R.At i a:=by
 obtain ⟨a,ha,_,hi⟩:=locate
  (fun c h=>(hx.slice i).gap (h x) hx')
  (fun c h=>(hg (h x)).gap hz.le hne)
 exact ⟨a,ha,hi⟩
structure Join (R:Stage K) (i j:R.I) (a b r:ℝ):Prop where
 left:R.At i a
 right:R.At j b
 nn1:0≤a
 nn2:0≤b
 eq:a+b=r
lemma Join.flip (h:R.Join i j a b r):R.Join j i b a r:=
 ⟨h.right,h.left,h.nn2,h.nn1,(add_comm ..).trans h.eq⟩
namespace Form
variable {f:R.A→R.A→R.A}
lemma join (hf:R.Form f) (hx:R.Pos x) (hy:R.Pos y)
  (hr:R.Rate r (f (R.slice i x) (R.slice j y)))
  (ne:f (R.slice i x) (R.slice j y)≠0): ∃a b,R.Join i j a b r:=by
 obtain ⟨a,ha,hi⟩:=input (i:=i) hx (fun e=>ne (by rw [e,hf.zero1])) hr ne
  (fun _ h=>by simpa only [add_zero] using hf.ge h (hy.slice j))
 obtain ⟨b,hb,hj⟩:=input (i:=j) hy (fun e=>ne (by rw [e,hf.zero2])) hr ne
  (fun _ h=>by simpa only [zero_add] using hf.ge (hx.slice i) h)
 exact ⟨a,b,hi,hj,ha,hb,(hf.rate (hi x) (hj y)).unique hr ne⟩
end Form
structure Double (R:Stage K) (r:ℝ) (f:R.I→R.I→R.A) (x:R.A):Prop where
 total: ∃g,R.Tot g x∧ ∀i,R.Tot (f i) (g i)
 support: ∀i j,(¬ ∃a b,R.Join i j a b r)→f i j=0
lemma Form.double {f:R.A→R.A→R.A} (hf:R.Form f)
  (hr: ∀x y,R.Rate r (f x y)) (hx:R.Pos x) (hy:R.Pos y):
  R.Double r (fun i j=>f (R.slice i x) (R.slice j y)) (f x y) where
 total:=⟨_,hf.slices1 ..,fun _=>hf.slices2 ..⟩
 support _ _ hn:=by_contra fun ne=>hn (hf.join hx hy (hr ..) ne)
namespace Double
variable {f g:R.I→R.I→R.A}
lemma eq_of (hf:R.Double r f x) (hg:R.Double r g y)
   (h: ∀i j a b,R.Join i j a b r→f i j= g i j):x=y:=by
 obtain ⟨_,p,q⟩:=hf.total
 obtain ⟨_,p',q'⟩:=hg.total
 refine p.eq_of p' (fun i=>(q i).eq_of (q' i) (fun j=> ?_))
 by_cases hj: ∃a b,R.Join i j a b r
 · obtain ⟨a,b,hj⟩:=hj
   exact h i j _ _ hj
 · rw [hf.support i j hj,hg.support i j hj]
lemma port (hf:R.Double r f x) (h: ∀i j a b,R.Join i j a b r→P (f i j)):P x:=by
 obtain ⟨_,p,q⟩:=hf.total
 refine p.port (fun i=>(q i).port (fun j=> ?_))
 by_cases hj: ∃a b,R.Join i j a b r
 · obtain ⟨a,b,hj⟩:=hj
   exact h i j _ _ hj
 · rw [hf.support i j hj]
   exact P.zero
lemma sub (hf:R.Double r f x) (hg:R.Double r g y):
  R.Double r (fun i j=>f i j-g i j) (x-y) where
 total:=by
  obtain ⟨_,p,q⟩:=hf.total
  obtain ⟨_,p',q'⟩:=hg.total
  exact ⟨_,p.sub p',fun i=>(q i).sub (q' i)⟩
 support i j h:=sub_eq_zero.mpr ((hf.support i j h).trans (hg.support i j h).symm)
lemma sum {J:Type*} {f:J→R.I→R.I→R.A} {x:J→R.A}
  (h: ∀k,R.Double r (f k) (x k)) (s:Finset J):
  R.Double r (fun i j=> ∑k∈ s,f k i j) (∑k∈ s,x k) where
 total:=by
  choose g p q using fun k=>(h k).total
  exact ⟨_,Tot.sum (fun k _=>p k),fun i=>Tot.sum (fun k _=>q k i)⟩
 support i j hj:=Finset.sum_eq_zero (fun k _=>(h k).support i j hj)
end Double
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Filter Spectrum
namespace Microscope
abbrev Index:=Finset {x:ℝ // x≠0}×OrderDual {x:ℝ // 0<x}
def ultra:Ultrafilter Index:=Ultrafilter.of atTop
abbrev flt:Filter Index:=ultra
lemma large (i:Index): ∀ᶠ j in flt,i≤j:=
 (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
lemma all {F:Index→Type} [∀i,Nonempty (F i)] {p: ∀i,F i→Prop}
  (h: ∀x: ∀i,F i, ∀ᶠ i in flt,p i (x i)):
  ∀ᶠ i in flt, ∀x,p i x:=by
 have aux (i:Index): ∃a,p i a→ ∀x,p i x:=by
  by_cases h: ∀x,p i x
  · exact ⟨Classical.ofNonempty,fun _=>h⟩
  obtain ⟨a,ha⟩:=not_forall.mp h
  exact ⟨a,fun e=>(ha e).elim⟩
 choose a ha using aux
 exact (h a).mono ha
abbrev Big (A:Type 1):=Germ flt A
variable {A:Type 1}
def mk (x:Index→A):Big A:=(x:Big A)
lemma ind {p:Big A→Prop} (x:Big A) (h: ∀x,p (mk x)):p x:=
 Germ.inductionOn x h
lemma equal {x y:Index→A}:
  mk x= mk y↔ ∀ᶠ i in flt,x i=y i:=
 Germ.coe_eq
lemma byRow {x y:Index→A} (h: ∀i,x i=y i):mk x= mk y:=
 congrArg _ (funext h)
lemma pred (p:A→Prop) (x):
 Germ.LiftPred p (mk x)↔ ∀ᶠ i in flt,p (x i):=Iff.rfl
lemma plus [Add A] (x y:Index→A):mk x+mk y= mk (fun i=>x i+y i):=rfl
lemma minus [Neg A] (x:Index→A): -mk x= mk (fun i=> -x i):=rfl
lemma times [Mul A] (x y:Index→A):mk x*mk y= mk (fun i=>x i*y i):=rfl
lemma zero [Zero A]:(0:Big A)= mk (fun _=>0):=rfl
lemma one [One A]:(1:Big A)= mk (fun _=>1):=rfl
lemma scale {K:Type} [SMul K A] (c:K) (x:Index→A):
 c•mk x= mk (fun i=>c•x i):=rfl
variable {K:Type} [Field K] [CommRing A]
def bigAlg [Algebra K A]:Algebra K (Big A):=
 Algebra.ofModule
  (by
   intro c x y
   induction x using ind;induction y using ind
   simp only [times,scale,smul_mul_assoc])
  (by
   intro c x y
   induction x using ind;induction y using ind
   simp only [times,scale,mul_smul_comm])
local instance cabLaunchInst0693x1 [Algebra K A]:Algebra K (Big A):=
 Algebra.ofModule
  (by
   intro c x y
   induction x using ind;induction y using ind
   simp only [times,scale,smul_mul_assoc])
  (by
   intro c x y
   induction x using ind;induction y using ind
   simp only [times,scale,mul_smul_comm])
section
variable [Algebra K A]
def lift (f:Index→A→ₗ[K] A):Big A→ₗ[K] Big A where
 toFun:=Germ.map' (fun x i=>f i (x i))
  (fun _ _ h=>h.mono (fun _ hi=>congrArg _ hi))
 map_add' x y:=by
  induction x using ind with | _ x=>
  induction y using ind with | _ y=>
  exact byRow (fun i=>map_add (f i) (x i) (y i))
 map_smul' c x:=by
  induction x using ind with | _ x=>
  exact byRow (fun i=>map_smul (f i) c (x i))
lemma apply (f:Index→A→ₗ[K] A) (x):
 lift f (mk x)= mk (fun i=>f i (x i)):=rfl
lemma commute {f g:Index→A→ₗ[K] A} (h: ∀i,Function.Commute (f i) (g i)):
  Function.Commute (lift f) (lift g):=by
 intro x
 induction x using ind with | _ x=>exact byRow (fun i=>h i (x i))
end
section
variable {F:Index→Type} [∀i,Fintype (F i)]
def Total (f:(∀i,F i)→Big A) (x:Big A):=
 ∃g: ∀i,F i→A,
  (∀j,f j= mk (fun i=>g i (j i)))∧x= mk (fun i=> ∑k,g i k)
variable {f g:(∀i,F i)→Big A} {x y:Big A}
lemma total_zero:Total (fun _: ∀i,F i=>0) (0:Big A):=
 ⟨fun _ _=>0,fun _=>rfl,by rw [zero];simp only [Finset.sum_const_zero]⟩
lemma total_add (hf:Total f x) (hg:Total g y):Total (fun j=>f j+g j) (x+y):=by
 obtain ⟨a,ha,rfl⟩:=hf
 obtain ⟨b,hb,rfl⟩:=hg
 exact ⟨fun i k=>a i k+b i k,
  fun j=>by simp only [ha,hb,plus],by simp only [plus,Finset.sum_add_distrib]⟩
lemma total_right (h:Total f x) (y):Total (fun j=>f j*y) (x*y):=by
 obtain ⟨a,ha,rfl⟩:=h
 induction y using ind with | _ y=>
 exact ⟨fun i k=>a i k*y i,
  fun j=>by simp only [ha,times],by simp only [times,Finset.sum_mul]⟩
lemma total_map [Algebra K A] (h:Total f x) (l:Index→A→ₗ[K] A):
  Total (fun j=>lift l (f j)) (lift l x):=by
 obtain ⟨a,ha,rfl⟩:=h
 exact ⟨fun i k=>l i (a i k),fun j=>by simp only [ha,apply],by simp only [apply,map_sum]⟩
variable [∀i,Nonempty (F i)]
lemma total_unique (h:Total f x) (g:Total f y):x=y:=by
 obtain ⟨a,ha,rfl⟩:=h
 obtain ⟨b,hb,rfl⟩:=g
 have e: ∀ᶠ i in flt, ∀j,a i j=b i j:=
  all (fun j=>equal.mp ((ha j).symm.trans (hb j)))
 exact equal.mpr (e.mono fun i hi=>by rw [funext hi])
lemma total_subgroup (V:AddSubgroup A) (h:Total f x)
  (hf: ∀j,Germ.LiftPred (· ∈V) (f j)):
  Germ.LiftPred (· ∈V) x:=by
 obtain ⟨a,ha,rfl⟩:=h
 simp only [ha,pred] at hf ⊢
 have e: ∀ᶠ i in flt, ∀j,a i j∈V:=all hf
 exact e.mono fun i hi=>V.sum_mem (fun j _=>hi j)
end
variable [Algebra K A] {S:Scene} (p:Action S K A)
def action:Action S K (Big A) where
 e F U:=lift (fun _=>p.e F U)
 univ F x:=by
  induction x using ind
  simp only [apply,p.univ]
 empty F x:=by
  induction x using ind
  simp only [apply,p.empty,zero]
 cut F _ _ _ h x:=by
  induction x using ind
  simp only [apply,plus,p.cut F h]
 inter F _ _ hu hv x:=by
  induction x using ind
  simp only [apply,p.inter F hu hv]
 one F _ hu h0:=by simp only [one,apply,p.one F hu h0]
 one_zero F _ hu h0:=by simp only [one,apply,p.one_zero F hu h0,zero]
 mul F _ _ _ hu hv hw h:=by
  intro a b ha hb
  induction a using ind;induction b using ind
  simp only [times,apply,equal] at*
  exact (ha.and hb).mono fun _ g=>p.mul F hu hv hw h g.1 g.2
 cross h:=by
  intro a ha
  induction a using ind
  simp only [apply,equal] at*
  exact ha.mono fun _ g=>p.cross h g
lemma cut_big (n:Normal S) (c:ℝ):
 n.cut (action p) c=lift (fun _=>n.cut p c):=rfl
lemma lift_bound (f:Index→A→ₗ[K] A) {n:Normal S} {c:ℝ} (hc:c≠0)
  (h: ∀ᶠ i in flt, ∀x,Below n p c (f i x))
  (x:Big A):Below n (action p) c (lift f x):=by
 induction x using ind
 refine ⟨hc, ?_⟩
 simp only [cut_big,apply,equal]
 exact h.mono fun _ hi=>(hi _).eq
def Stable (V:AddSubgroup A):=
 ∀(F:Frame S) U,IsCell U→ ∀x∈V,p.e F U x∈V
structure Piece where
 l:A→ₗ[K] A
 comm F U:IsCell U→Function.Commute l (p.e F U)
 idem x:l (l x)=l x
 mem V (h:Stable p V): ∀x∈V,l x∈V
variable {p}
lemma Piece.commCut (s:Piece p) (n:Normal S) {c:ℝ} (hc:c≠0):
  Function.Commute s.l (n.cut p c):=
 s.comm _ _ (isCell_half _ hc)
def Piece.cut (s:Piece p) {n:Normal S} (hn:n.Horizontal)
  {c:ℝ} (hc:c≠0):Piece p where
 l:=(n.cut p c).comp s.l
 comm F U hu:=(hn.comm hu hc).comp_left (s.comm F U hu)
 idem x:=by
  simp only [LinearMap.comp_apply]
  rw [s.commCut n hc _,s.idem]
  exact (n.below p hc _).eq
 mem V h x hx:=h _ _ (isCell_half _ hc) _ (s.mem V h x hx)
def Piece.Decides (s:Piece p) (c:ℝ):=
 (∀x,Below (hdir S) p c (s.l x))∨
 (∀x,Below (-hdir S) p (-c) (s.l x))
lemma Piece.Decides.cut {s:Piece p} {c:ℝ} (h:s.Decides c)
  {n:Normal S} (hn:n.Horizontal) {d:ℝ} (hd:d≠0):
  (s.cut hn hd).Decides c:=by
 have e (x):(s.cut hn hd).l x= s.l (n.cut p d x):=
  (s.commCut n hd x).symm
 unfold Piece.Decides
 simp only [e]
 exact h.imp (fun g _=>g _) (fun g _=>g _)
variable (p)
structure Partition (t:Finset {x:ℝ // x≠0}) where
 J:Type
 [fin:Fintype J]
 [ne:Nonempty J]
 piece:J→Piece p
 dec j: ∀c∈ t,(piece j).Decides c
 total x: ∑j,(piece j).l x=x
instance cabLaunchInst0693x2:(fun {t:Sort _} (_:t)=>t) (@Partition.fin):= @Partition.fin
instance cabLaunchInst0693x3:(fun {t:Sort _} (_:t)=>t) (@Partition.ne):= @Partition.ne
lemma parts (t):Nonempty (Partition p t):=by
 classical
 induction t using Finset.induction with
 | empty=>
  let s:Piece p:=
    ⟨LinearMap.id,fun _ _ _ _=>rfl,fun _=>rfl,fun _ _ _=>id⟩
  exact ⟨⟨Unit,fun _=>s,by simp,by simp [s]⟩⟩
 | @insert c t _ ih=>
  let z:=ih.some
  have h:=c.property
  have hn:=neg_ne_zero.mpr h
  let f (j:z.J):=(z.piece j).cut Normal.horiz_pos h
  let g (j:z.J):=(z.piece j).cut Normal.horiz_neg hn
  refine ⟨⟨z.J⊕z.J,Sum.elim f g, ?_, ?_⟩⟩
  · intro j d hd
    rcases Finset.mem_insert.mp hd with rfl|hd
    · cases j
      · exact Or.inl (fun _=>Normal.below _ _ h _)
      · exact Or.inr (fun _=>Normal.below _ _ hn _)
    cases j
    · exact (z.dec _ _ hd).cut Normal.horiz_pos h
    · exact (z.dec _ _ hd).cut Normal.horiz_neg hn
  · intro x
    rw [Fintype.sum_sum_type, ←Finset.sum_add_distrib]
    exact Eq.trans (Finset.sum_congr rfl (fun j _=>
      (hdir S).split p h ((z.piece j).l x))) (z.total x)
def row (i:Index):=(parts p i.1).some
def pr (j: ∀i,(row p i).J) (i:Index):=((row p i).piece (j i)).l
lemma split_decides (j) {c:ℝ} (hc:c≠0):
  (∀x,Below (hdir S) (action p) c (lift (pr p j) x))∨
  (∀x,Below (-hdir S) (action p) (-c) (lift (pr p j) x)):=by
 have e: ∀ᶠ i in flt,((row p i).piece (j i)).Decides c:=by
  apply (large ({⟨c,hc⟩},⟨1,one_pos⟩)).mono
  intro i hi
  exact (row p i).dec _ ⟨c,hc⟩ (hi.1 (Finset.mem_singleton_self _))
 unfold Piece.Decides at e
 exact (Ultrafilter.eventually_or.mp e).imp (lift_bound _ _ hc)
  (lift_bound _ _ (neg_ne_zero.mpr hc))
def eps (i:Index):ℝ:=i.2.1
lemma eps_pos (i):0<eps i:=i.2.2
def offset (l:Line) (i:Index):=if l.fst<l.snd then eps i else-eps i
lemma offset_ne (l i):offset l i≠0:=by
 unfold offset;split
 · exact (eps_pos i).ne'
 · exact neg_ne_zero.mpr (eps_pos i).ne'
lemma offset_neg (l i):offset (-l) i= -offset l i:=by
 rcases lt_or_gt_of_ne l.ne with h|h<;>
  simp [offset,h,h.not_gt]
lemma offset_small (l) {d:ℝ} (hd:0<d):
   ∀ᶠ i in flt,offset l i≤d:=by
 apply (large (∅,⟨d,hd⟩)).mono
 intro i hi
 unfold offset;split
 · exact hi.2
 · exact (neg_nonpos.mpr (eps_pos i).le).trans hd.le
variable (T:Tripods S)
def angular (l:Line) (t:ℝ) (i:Index):=
 (l.tilt T t).cut p (offset l i)
def lens:Stage K where
 S:=S
 T:=T
 A:=Big A
 p:=action p
 I:= ∀i,(row p i).J
 Tot:=Total
 zero:=total_zero
 add:=total_add
 unique:=total_unique
 right:=total_right
 cell h _ _:=total_map h _
 slice j:=lift (pr p j)
 slices x:=by
  induction x using ind with | _ x=>
  exact ⟨fun i j=>((row p i).piece j).l (x i),fun _=>rfl,
   byRow (fun _=>((row p _).total _).symm)⟩
 slice_tot h j:=total_map h _
 slice_comm j F U hu:=commute (fun i=>((row p i).piece (j i)).comm F U hu)
 slice_id j x:=by
  induction x using ind
  simp only [apply]
  exact byRow (fun i=>((row p i).piece (j i)).idem _)
 decides j _ hc:=split_decides p j hc
 high l t:=lift (angular p T l t)
 high_tot h _ _:=total_map h _
 high_slice l t j:=commute (fun i=>
  (((row p i).piece (j i)).commCut _ (offset_ne l i)).symm)
 high_cut l t _ h _ hc:=commute (fun i=>h.comm (offset_ne l i) hc)
 high_high h t u:=commute (fun i=>
  (h.tilt T t u).comm (offset_ne _ i) (offset_ne _ i))
 high_split l t x:=by
  induction x using ind
  simp only [apply,plus]
  apply byRow
  intro i
  unfold angular
  rw [(l.flip T t).cut_eq p (offset_ne _ i),offset_neg,Normal.split _ _ (offset_ne l i)]
 high_bound l t x:=by
  intro d hd hd'
  refine lift_bound _ _ hd' ((offset_small l hd).mono ?_) x
  intro i hi y
  exact ((l.tilt T t).below p (offset_ne l i) y).mono hi hd'
def seq (x:Index→A):(lens p T).A:=mk x
lemma seq_ind {P:(lens p T).A→Prop} (x) (h: ∀x,P (seq p T x)):P x:=
 ind x h
def embed:A→ₐ[K] (lens p T).A where
 toFun x:=seq p T (fun _=>x)
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
 map_one' :=rfl
 map_zero' :=rfl
 commutes' c:=by
  change mk (fun _=>algebraMap K A c)= mk (fun _=>c•(1:A))
  simp only [Algebra.smul_def,mul_one]
lemma embed_inj:Function.Injective (embed p T):=
 fun _ _ h=>(equal.mp h).exists.choose_spec
lemma embed_e (F:Frame S) (U:Set F.M) (x:A):
 (lens p T).p.e F U (embed p T x)=embed p T (p.e F U x):=rfl
variable {V W Z:AddSubgroup A}
lemma stable_lift
  (f:Index→A→ₗ[K] A) (hf: ∀i, ∀y∈V,f i y∈V)
  {x:Big A} (hx:Germ.LiftPred (· ∈V) x):
  Germ.LiftPred (· ∈V) (lift f x):=by
 induction x using ind
 simp only [apply,pred] at hx ⊢
 exact hx.mono (fun i=>hf i _)
variable {p}
def Stable.port (h:Stable p V):(lens p T).Port where
 ok:=Germ.LiftPred (· ∈V)
 zero:=(pred _ _).mpr (.of_forall (fun _=>V.zero_mem))
 addition:=by
  change ∀{x y:Big A},_→_→Germ.LiftPred (· ∈V) (x+y)
  intro x y
  induction x using ind;induction y using ind
  simp only [pred,plus]
  exact fun hx hy=>(hx.and hy).mono (fun _ a=>V.add_mem a.1 a.2)
 negative:=by
  change ∀{x:Big A},_→Germ.LiftPred (· ∈V) (-x)
  intro x
  induction x using ind
  simp only [pred,minus]
  exact fun hx=>hx.mono (fun _ a=>V.neg_mem a)
 total:=total_subgroup V
 slicing hx j:=stable_lift (pr p j) (fun i=>((row p i).piece (j i)).mem V h) hx
 cutting:=by
  intro x n hx _ c hc
  exact stable_lift (fun _=>n.cut p c) (fun _=>h _ _ (isCell_half _ hc)) hx
namespace Stable
variable (hV:Stable p V) (hW:Stable p W) (hZ:Stable p Z)
lemma port_all:(hV.port T).All:=
 fun l _ hx t=>stable_lift (angular p T l t)
  (fun i=>hV _ _ (isCell_half _ (offset_ne l i))) hx
lemma seq_iff {x:Index→A}:hV.port T (seq p T x)↔ ∀ᶠ i in flt,x i∈V:=Iff.rfl
lemma embed_iff {x}:hV.port T (embed p T x)↔x∈V:=eventually_const
lemma mono (e:V≤W):hV.port T≤hW.port T:=by
 intro x
 induction x using seq_ind
 rw [seq_iff,seq_iff]
 exact fun h=>h.mono (fun _ a=>e a)
lemma product (h: ∀x∈V, ∀y∈W,x*y∈Z):
  (hV.port T).Product (hW.port T) (hZ.port T):=by
 intro x y
 induction x using seq_ind with | _ x=>
 induction y using seq_ind with | _ y=>
 rw [seq_iff,seq_iff]
 intro hx hy
 change hZ.port T (seq p T (fun i=>x i*y i))
 rw [seq_iff]
 exact (hx.and hy).mono (fun _ a=>h _ a.1 _ a.2)
lemma ideal (h: ∀x∈V, ∀y,x*y∈V):(hV.port T).Ideal:=by
 intro x hx y
 induction x using seq_ind with | _ x=>
 induction y using seq_ind with | _ y=>
 change hV.port T (seq p T (fun i=>x i*y i))
 rw [seq_iff] at hx ⊢
 exact hx.mono (fun _ a=>h _ a _)
end Stable
lemma seq_smul (x) (c:K):
 c•seq p T x= seq p T (fun i=>c•x i):=rfl
lemma seq_sq (x):(seq p T x)^2= seq p T (fun i=>(x i)^2):=by
 simp only [sq];rfl
end Microscope
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Stage
variable {K:Type} [Field K]
structure Hue (R:Stage K) where
 ink:R.Port
 all:ink.All
 ideal:ink.Ideal
namespace Hue
variable {R:Stage K}
def zero (R:Stage K):R.Hue:=⟨⊥,Port.bot_all,Port.bot_ideal⟩
def Like (h:R.Hue) (x y:R.A):=h.ink.On (x-y)
namespace Like
variable {h:R.Hue} {x y z x' y' :R.A}
lemma refl (x):h.Like x x:=by rw [Like,sub_self];exact .zero
lemma symm (p:h.Like x y):h.Like y x:=by
 rw [Like,←neg_sub]
 exact Port.On.neg p
lemma trans (p:h.Like x y) (q:h.Like y z):h.Like x z:=by
 rw [Like,←sub_add_sub_cancel _ y]
 exact Port.On.add p q
lemma add (p:h.Like x x') (q:h.Like y y'):h.Like (x+y) (x'+y'):=by
 rw [Like,add_sub_add_comm]
 exact Port.On.add p q
lemma sub (p:h.Like x x') (q:h.Like y y'):h.Like (x-y) (x'-y'):=by
 rw [Like,sub_sub_sub_comm]
 exact Port.On.sub p q
lemma smul (p:h.Like x y) (s:K):h.Like (s•x) (s•y):=by
 rw [Like, ←smul_sub]
 exact Port.On.smul p h.ideal.scalar _
lemma sum {I:Type*} {x y:I→R.A} {s:Finset I} (p: ∀i∈ s,h.Like (x i) (y i)):
  h.Like (∑i∈ s,x i) (∑i∈ s,y i):=by
 rw [Like, ←Finset.sum_sub_distrib]
 exact Port.On.sum p
lemma ink (p:h.Like x y) (hy:h.ink.On y):h.ink.On x:=by
 simpa only [sub_add_cancel] using Port.On.add p hy
lemma dif (p:h.Like x y) (u:R.Point):h.ink (u.e x-u.e y):=by
 rw [←map_sub]
 exact p u
end Like
end Hue
structure Track (R:Stage K) where
 port:ℕ→ℝ→R.Port
 free (x):port 0 0 x
 all k r:(port k r).All
 scalar k r:(port k r).Scalar
 prod j k a b:(port j a).Product (port k b) (port (j+k) (a+b))
namespace Track
open Real
variable {R:Stage K} {T:R.Track}
def On (T:R.Track) (k:ℕ) (x:R.A):=
 ∀p:R.Point,T.port k p.r (p.e x)
def Window (T:R.Track) (k:ℕ) (z ε:ℝ) (x:R.A):=
 ∀p:R.Point, |log p.r-z| ≤ ε→T.port k p.r (p.e x)
variable {k:ℕ} {z ε δ:ℝ} {x y:R.A}
lemma prod_eq (T:R.Track) {j k m:ℕ} {a b r:ℝ} (e:j+k=m) (g:a+b=r):
  (T.port j a).Product (T.port k b) (T.port m r):=by
 rw [←e, ←g];exact T.prod _ _ _ _
lemma On.window (h:T.On k x):T.Window k z ε x:=fun p _=>h p
namespace Window
lemma shrink (h:T.Window k z ε x) (e:δ≤ ε):T.Window k z δ x:=
 fun p g=>h p (g.trans e)
lemma smul (h:T.Window k z ε x) (a:K):T.Window k z ε (a•x):=by
 intro p g;rw [map_smul];exact T.scalar _ _ (h p g) a
lemma one:T.Window k z ε 1:=by
 intro p _;rw [p.one];exact Port.zero _
lemma add (h:T.Window k z ε x) (h' :T.Window k z ε y):T.Window k z ε (x+y):=by
 intro p g;rw [map_add];exact (h p g).add (h' p g)
lemma sub (h:T.Window k z ε x) (h' :T.Window k z ε y):T.Window k z ε (x-y):=by
 intro p g;rw [map_sub];exact (h p g).sub (h' p g)
lemma sum {I:Type*} {x:I→R.A} {s:Finset I}
  (h: ∀i∈ s,T.Window k z ε (x i)):T.Window k z ε (∑i∈ s,x i):=by
 intro p g;rw [map_sum];exact Port.sum _ (fun i hi=>h i hi p g)
end Window
end Track
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
namespace Encoder
open Spectrum NumberField
abbrev two:Nat.Primes:=⟨2,Nat.prime_two⟩
variable {K:Type} [Field K] [NumberField K]
 {S:Scene} {α:Type}
structure Layers (ϖ:𝓞 K) (r:ℕ) (w:World S two α) where
 layer:ℕ→Ideal (Over K (W two w.M.A))
 top:layer 0= ⊤
 anti:Antitone layer
 mul m n:layer m*layer n≤layer (m+n)
 stable n F U:IsCell U→ ∀x∈layer n,w.M.oe F U x∈layer n
 step n x:
  Over.ofR _ ϖ*x∈layer (n+1)↔x∈layer n
 two_mem:(2:Over K (W two w.M.A))∈layer r
 strict n x:
  x∈layer n→x^2∈layer (2*n+1)→x∈layer (n+1)
 saturated x (n:ℕ) (hn:0<n):
  (∀i,(n:Over K (W two w.M.A))*x∈layer i)→ ∀i,x∈layer i
 silence (f:α→𝓞 K):
  (∀n F U,IsCell U→PosBand U→w.M.oe F U (w.signal f)∈layer n)↔w.Quiet f
 decode (k:ℕ) (f:α→𝓞 K):
  (∀F U,IsCell U→PosBand U→w.M.oe F U (w.signal f)∈layer (k*r))→
   (∀a b,(2:𝓞 K)^k∣ f a-f b→f a= f b)→w.Quiet f
 pad (f bit:α→𝓞 K) (h: ∀a,ϖ∣ f a∨(2:𝓞 K)∣ f a)
   (binary: ∀a,bit a=0∨bit a=1)
   (v:FinEmb K two) (b:Band) (hb:2*b.a<b.b):
  (∀(F:Frame S),w.Tag F (F.slab b) v 1 (f+bit))→w.Quiet bit
 quiet_const (σ:Type) (x:σ):w.Quiet (fun _↦x)
 quiet_pi {I:Type} {σ:I→Type} (f:α→ ∀i,σ i):
  (∀i,w.Quiet (fun a↦f a i))→w.Quiet f
def Local:Prop:=
 ∀(K:Type) [Field K] [NumberField K] [IsGalois ℚ K],
  ∃(ϖ:𝓞 K) (r:ℕ),0<r∧
   ∀{S:Scene} {α:Type} [Finite α] (w:World S two α),
    w.Forward→Nonempty (Layers ϖ r w)
end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum.World
open NumberField
open scoped TensorProduct
variable {K L:Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {S:Scene} {p:Nat.Primes} {α:Type}
variable (w:World S p α) (F:Frame S) (U:Set F.M)
lemma oe_signal_eq_sum [Fintype α] [DecidableEq α] (f:α→𝓞 K):
  w.M.oe F U (w.signal f)= ∑a,w.proj F U (Pi.single a 1)⊗ₜ f a:=by
 let b:=Module.Free.chooseBasis ℤ (𝓞 K)
 apply Over.ext b
 intro i
 rw [w.M.coord_oe,w.coord_signal,map_sum]
 change w.proj F U _=_
 simp only [Over.coord_tmul, ←zsmul_eq_mul,mul_comm _ (Int.cast _), ←map_zsmul]
 rw [←map_sum]
 congr 1
 funext a
 simp [Finset.sum_apply,Pi.single_apply]
lemma oe_signal_mul_const [Finite α] (f:α→𝓞 K) (c:𝓞 K):
  w.M.oe F U (w.signal fun a=>f a*c)
   =w.M.oe F U (w.signal f)*Over.ofR _ c:=by
 classical
 have:=Fintype.ofFinite α
 rw [oe_signal_eq_sum,oe_signal_eq_sum,Finset.sum_mul]
 simp [Over.ofR_apply]
variable {w F U} {v:FinEmb K p} {n:ℕ} {f g:α→𝓞 K}
lemma Tag.mul_const [Finite α] (hf:w.Tag F U v n f) (c:𝓞 K):
  w.Tag F U v n (fun a=>f a*c):=by
 rw [Tag,oe_signal_mul_const]
 exact Ideal.mul_mem_right _ _ hf
lemma Tag.add (hf:w.Tag F U v n f) (hg:w.Tag F U v n g):
  w.Tag F U v n (f+g):=by
 rw [Tag,map_add,map_add]
 exact Ideal.add_mem _ hf hg
lemma Tag.sub (hf:w.Tag F U v n f) (hg:w.Tag F U v n g):
  w.Tag F U v n (f-g):=by
 rw [Tag,map_sub,map_sub]
 exact Ideal.sub_mem _ hf hg
lemma Tag.map [Finite α] (hf:w.Tag F U v n f)
  (ι:K →+* L) (v' :FinEmb L p) (hv:v'.comp ι=v):
  w.Tag F U v' n (RingOfIntegers.mapRingHom ι∘f):=by
 subst v
 let R:=W p w.M.A
 let j:=RingOfIntegers.mapRingHom ι
 let φ:Over K R →+* Over L R:=
  Over.lift (Over.ofL L) ((Over.ofR _).comp j)
 have tmul (x:R) (a):φ (x⊗ₜ a)=x⊗ₜ j a:=by
  dsimp only [φ]
  rw [Over.lift_tmul,RingHom.comp_apply,Over.ofL_mul_ofR]
 have eval (x):W.branchEval v' 0 (φ x)=W.branchEval (v'.comp ι) 0 x:=by
  induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
  | zero=>simp
  | add _ _ hx hy=>rw [map_add,map_add,map_add,hx,hy]
  | tmul=>rw [tmul,W.branchEval_tmul,W.branchEval_tmul];rfl
 have br:(W.branch (v'.comp ι) 0).map φ≤W.branch v' 0:=
  Ideal.map_le_iff_le_comap.mpr (fun x hx=>(eval x).trans hx)
 have hφ:w.M.oe F U (w.signal (j∘f))= φ (w.M.oe F U (w.signal f)):=by
  classical
  have:=Fintype.ofFinite α
  simp only [oe_signal_eq_sum,map_sum,tmul,Function.comp_apply]
 rw [Tag,hφ]
 apply Ideal.pow_right_mono br
 rw [←Ideal.map_pow]
 exact Ideal.mem_map_of_mem _ hf
end OAI.NumberTheory.RankCircuits.Spectrum.World
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum
lemma reserve_band {r:ℝ} (hr:0<r) {U:Set ℝ} (h:IsOpen U) (hu:r∈U):
  ∃b:Band,b.a<r∧r<b.b∧Set.Ioo b.a b.b⊆U:=by
 obtain ⟨a,c,hac,e⟩:=mem_nhds_iff_exists_Ioo_subset.mp (h.mem_nhds hu)
 exact ⟨⟨max a (r/2),c,lt_of_lt_of_le (half_pos hr) (le_max_right ..),
   max_lt (hac.1.trans hac.2) ((half_lt_self hr).trans hac.2)⟩,
  max_lt hac.1 (half_lt_self hr),hac.2,fun _ ht=>e ⟨(le_max_left ..).trans_lt ht.1,ht.2⟩⟩
namespace Stage
variable {K:Type} [Field K] {R:Stage K} (F:Frame R.S)
 {U:Set F.M} {x:R.A} {P:R.Port}
lemma e_slab (b:Band) (x:R.A):
  R.p.e F (F.slab b) x=R.slab b.a b.b x:=by
 let G:=(hdir R.S).f
 rw [R.p.cross_eq (F.slab_tandem G b),G.slab_eq, ←R.p.inter G
  (isCell_half _ (neg_ne_zero.mpr b.pos.ne')) (isCell_half _ b.pos'.ne')]
 rfl
lemma slab_pos {S:Scene} (F:Frame S) (b:Band):PosBand (F.slab b):=⟨_,_,b.pos,Set.Subset.rfl⟩
variable {F}
def Port.Stable (P:R.Port):=
 ∀(F:Frame R.S) U,IsCell U→ ∀x,P x→P (R.p.e F U x)
lemma Port.stable_bot:(⊥ :R.Port).Stable:=by
 intro _ _ _ x hx
 rw [bot_iff.mp hx,map_zero]
 exact Port.zero _
lemma Port.Stable.cell (st:P.Stable) (hu:IsCell U) (hp:PosBand U)
  {C:Set ℝ} (hc:IsClosed C) (hC: ∀q∈U,q.fst∈C)
  (h: ∀p:R.Point,p.r∈C→P (p.e x)):
  P (R.p.e F U x):=by
 have on:P.On (R.p.e F U x):=by
  intro p
  change P (R.slice p.i _)
  rw [R.slice_comm _ _ _ hu x]
  by_cases hr:p.r∈C
  · exact st F U hu _ (h p hr)
  obtain ⟨b,l,r,e⟩:=reserve_band p.pos hc.isOpen_compl hr
  rw [←(p.loc x).slab_eq b.pos.ne' b.pos'.ne' l r, ←e_slab F,
    R.p.inter F hu (F.slab_cell b),
    show U∩F.slab b= ∅ from
     Set.eq_empty_iff_forall_notMem.mpr (fun q hq=>e hq.2 (hC q hq.1)),
    R.p.empty]
  exact P.zero
 obtain ⟨a,c,ha,sub⟩:=hp
 let b:Band:=⟨a,max c (a+1),ha,lt_of_lt_of_le (lt_add_one a) (le_max_right ..)⟩
 have hle:U⊆ F.slab b:=
  fun _ hq=>⟨(sub hq).1,(sub hq).2.trans_le (le_max_left ..)⟩
 have k:=on.slab b.pos b.pos'
 rwa [←e_slab F,R.p.inter F (F.slab_cell b) hu,
  Set.inter_eq_right.mpr hle] at k
lemma Port.Stable.on_iff (st:P.Stable):
  P.On x↔ ∀F U,IsCell U→PosBand U→P (R.p.e F U x):=by
 refine ⟨fun h _ _ hu hp=>st.cell hu hp isClosed_univ
  (fun _ _=>Set.mem_univ _) (fun p _=>h p),fun h=>on_of_slab ?_⟩
 intro a b ha hb
 let F:Frame R.S:=Classical.ofNonempty
 rw [←e_slab F ⟨a,b,ha,hb⟩ x]
 exact h _ _ (F.slab_cell _) (slab_pos ..)
lemma Port.ok.of_band {b:Band} (h:P (R.p.e F (F.slab b) x))
  (p:R.Point) (l:b.a< p.r) (r:p.r<b.b):P (p.e x):=by
 rw [e_slab] at h
 exact h.of_slab b.pos.ne' b.pos'.ne' l r p.loc
end Stage
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
open Momentum MeasureTheory
def charge (F:Frame S) (U:Set F.M) (a b:ℝ):=
 U.indicator (fun k=>a+b*k.fst)
def fee (F:Frame S) (U:Set F.M) (a b:ℝ):=
 F.mass U*a+F.moment U*b
variable {F:Frame S} {U:Set F.M}
lemma charge_nn {a b:ℝ} (h: ∀k∈U,0≤a+b*k.fst) (k):
 0≤charge F U a b k:=indicator_nonneg h k
lemma charge_info (w:F.Window U) (a b:ℝ):
  Integrable (charge F U a b) (Λ F.M)∧
  ∫k,charge F U a b k ∂(Λ F.M)= fee F U a b:=by
 have ms:=w.cell.isOpen.measurableSet
 obtain ⟨i,hi⟩:=w.bounded
 have f:Λ F.M U< ⊤ :=(measure_mono hi).trans_lt (by rw [F.measure_slab];exact ENNReal.ofReal_lt_top)
 have c:IntegrableOn (fun _=>a) U (Λ F.M):=integrableOn_const f.ne
 have r:IntegrableOn (fun k=>k.fst) U (Λ F.M):=by
  apply (show IntegrableOn (fun _=>i.b) U (Λ F.M) from integrableOn_const f.ne).mono'
  · simp_rw [←F.inner_H];fun_prop
  · filter_upwards [ae_restrict_mem ms] with k hk
    rw [Real.norm_eq_abs,abs_of_pos (i.pos.trans (hi hk).1)]
    exact (hi hk).2.le
 unfold IntegrableOn at c r
 refine ⟨(integrable_indicator_iff ms).mpr (c.add (r.const_mul _)), ?_⟩
 rw [charge,integral_indicator ms,integral_add c (r.const_mul _),
  integral_const_mul,setIntegral_const,smul_eq_mul,mul_comm b]
 rfl
end OAI.NumberTheory.RankCircuits.Virtual
end
end
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual
open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)
variable {S:Scene} {L:Type} [NormedField L]
structure Yard (L:Type) [NormedField L] (A:Type*) [CommRing A] [Algebra L A] where
 High:A→ℝ→Prop
 scalar (r:L) (a:ℝ) (h: ‖r‖ ≤exp (-a)):High (algebraMap L A r) a
 weaken {z a b}:High z a→b≤a→High z b
 sub {z w a}:High z a→High w a→High (z-w) a
 mul {z w a b}:High z a→High w b→High (z*w) (a+b)
 root {z a b} (n:ℕ):0<n→High z b→High (z^n) (n*a)→High z a
namespace Yard
variable {A:Type*} [CommRing A] [Algebra L A]
 (Y:Yard L A) {z w:A} {a b:ℝ}
lemma high_zero (a):Y.High 0 a:=by simpa using Y.scalar 0 a (by rw [norm_zero];positivity)
lemma neg (h:Y.High z a):Y.High (-z) a:=by simpa using Y.sub (Y.high_zero a) h
lemma add (h:Y.High z a) (g:Y.High w a):Y.High (z+w) a:=by
 simpa using Y.sub h (Y.neg g)
lemma high_one:Y.High 1 0:=by simpa using Y.scalar 1 0 (by simp)
end Yard
lemma exp_surj {r:ℝ} (hr:0<r): ∃a,r=exp (-a):=
 ⟨-Real.log r,by rw [neg_neg,Real.exp_log hr]⟩
lemma exp_close {r:ℝ} (hr:0≤r) {P:ℝ→Prop}
  (hc:IsClosed {t | P t}) (h: ∀a,r<exp (-a)→P (exp (-a))):P r:=
 hc.closure_subset <| closure_mono (show Ioi r⊆{t | P t} from by
  intro t ht
  obtain ⟨a,rfl⟩:=exp_surj (hr.trans_lt ht)
  exact h a ht) (by simp)
lemma exp_test {r t:ℝ} (hr:0≤r) (h: ∀a,r<exp (-a)→t≤exp (-a)):t≤r:=
 exp_close hr isClosed_Ici h
lemma exp_bound (r:ℝ): ∃a,r≤exp (-a):=by
 obtain ⟨a,h⟩:=exp_surj (show 0< max 1 r by letI: ∀{K:Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K],OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K:=fun {_} f o h=>⟨f,o,h⟩;exact (let _s0:=Cash.Proof.eps;
let _s1:=Cash.Proof.z;
let _s2:=max (OfNat.ofNat (nat_lit 1)) r;
let _s3:=Cash.Proof.normAtom _s2;
let _s4:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s0;
let _s5:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s0;
let _s6:=Cash.Proof.cLeaf _s0 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s7:=Cash.Proof.pre _s2 (nat_lit 1) _s0;
let _s8:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s7;
let _s9:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s7;
let _s10:=Cash.Proof.node _s5 _s9;
Classical.byContradiction fun (h: ¬OfNat.ofNat (nat_lit 0)<_s2)=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _s8 _s9 _s1 (Cash.Proof.certify Cash.Proof.Kind.ge _s2 (OfNat.ofNat (nat_lit 0)) _s8 (Cash.Proof.normSub (OfNat.ofNat (nat_lit 0)) _s2 _s1 _s8 _s8 Cash.Proof.normZero (Cash.Proof.normNeg _s2 _s9 _s8 _s3 (Cash.Proof.cLeaf _s7 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.azl _s8)) (Cash.Proof.negLT ℝ (OfNat.ofNat (nat_lit 0)) _s2 h)) (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _s4 _s10 _s9 (Cash.Proof.hpos (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.certify Cash.Proof.Kind.ge (OfNat.ofNat (nat_lit 1)) _s2 _s10 (Cash.Proof.normSub _s2 (OfNat.ofNat (nat_lit 1)) _s9 _s5 _s10 _s3 (Cash.Proof.normNeg (OfNat.ofNat (nat_lit 1)) _s4 _s5 Cash.Proof.normOne _s6) (Cash.Proof.ajs _s9 _s5)) (Cash.Rules.max_rule (OfNat.ofNat (nat_lit 1)) r).1) (Cash.Proof.right0 _s5 _s9 _s4 _s1 _s9 _s6 (Cash.Proof.azl _s9))) (Cash.Proof.cLeaf _s7 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)))))
 exact ⟨a,h ▸ le_max_right _ _⟩
namespace Yard
variable {A:Type*} [CommRing A] [Algebra L A]
 (Y:Yard L A)
def Bound (z:A):= ∃a,Y.High z a
def bounded:Subalgebra L A:={
 carrier:={z | Y.Bound z}
 algebraMap_mem' r:=by
  obtain ⟨a,h⟩:=exp_bound ‖r‖
  exact ⟨a,Y.scalar r a h⟩
,add_mem' :=by
  rintro _ _ ⟨a,h⟩ ⟨b,g⟩
  exact ⟨min a b,Y.add (Y.weaken h (min_le_left ..)) (Y.weaken g (min_le_right ..))⟩
 mul_mem' :=by
  rintro _ _ ⟨a,h⟩ ⟨b,g⟩
  exact ⟨_,Y.mul h g⟩ }
def Part:={z // Y.Bound z}
instance:CommRing Y.Part:=inferInstanceAs (CommRing Y.bounded)
instance:Algebra L Y.Part:=inferInstanceAs (Algebra L Y.bounded)
def out:Y.Part→ₐ[L] A:=Y.bounded.val
lemma inj_out:Function.Injective Y.out:=Subtype.val_injective
lemma bound (x:Y.Part):Y.Bound (Y.out x):=x.2
def gauge (x:Y.Part):ℝ:=sInf {r | ∃a,Y.High (Y.out x) a∧exp (-a)=r}
lemma gauge_lower (x:Y.Part) {r} (h: ∀a,Y.High (Y.out x) a→ r≤exp (-a)):
  r≤Y.gauge x:=by
 obtain ⟨a,ha⟩:=Y.bound x
 refine le_csInf ⟨_,a,ha,rfl⟩ ?_
 rintro _ ⟨b,hb,rfl⟩;exact h b hb
lemma gauge_nn (x:Y.Part):0≤Y.gauge x:=Y.gauge_lower x (by intros;positivity)
lemma gauge_le {x:Y.Part} {a} (h:Y.High (Y.out x) a):Y.gauge x≤exp (-a):=by
 refine csInf_le ⟨0,?_⟩ ⟨a,h,rfl⟩
 rintro _ ⟨b,-,rfl⟩;exact (Real.exp_pos _).le
lemma of_gauge {x:Y.Part} {a} (h:Y.gauge x<exp (-a)):Y.High (Y.out x) a:=by
 by_contra hn
 refine h.not_ge (Y.gauge_lower x fun b hb=> ?_)
 rw [Real.exp_le_exp,neg_le_neg_iff]
 exact le_of_not_ge fun hab=>hn (Y.weaken hb hab)
lemma gauge_add (x y:Y.Part):Y.gauge (x+y)≤ max (Y.gauge x) (Y.gauge y):=by
 refine exp_test ((Y.gauge_nn x).trans (le_max_left ..)) fun a h=>Y.gauge_le ?_
 rw [map_add]
 exact Y.add (Y.of_gauge (max_lt_iff.mp h).1) (Y.of_gauge (max_lt_iff.mp h).2)
lemma gauge_neg (x:Y.Part):Y.gauge (-x)≤Y.gauge x:=
 Y.gauge_lower x fun _ h=>Y.gauge_le (by rw [map_neg];exact Y.neg h)
lemma gauge_mul (x y:Y.Part):Y.gauge (x*y)≤Y.gauge x*Y.gauge y:=by
 refine exp_close (Y.gauge_nn x) (P:=fun r=>_≤r*_)
  (isClosed_le continuous_const (continuous_id'.mul continuous_const)) ?_
 intro a h
 refine exp_close (Y.gauge_nn y) (P:=fun r=>_≤_*r)
  (isClosed_le continuous_const (continuous_const.mul continuous_id')) ?_
 intro b g
 rw [←Real.exp_add,←neg_add]
 exact Y.gauge_le (by rw [map_mul];exact Y.mul (Y.of_gauge h) (Y.of_gauge g))
def seminorm:AddGroupSeminorm Y.Part:={
 toFun:=Y.gauge
 map_zero' :=le_antisymm
  (exp_test le_rfl (fun a _=>Y.gauge_le (by rw [map_zero];exact Y.high_zero a)))
  (Y.gauge_nn _)
,add_le' x y:=(Y.gauge_add x y).trans (max_le (le_add_of_nonneg_right (Y.gauge_nn y)) (le_add_of_nonneg_left (Y.gauge_nn x)))
 neg' x:=le_antisymm (Y.gauge_neg x) (by simpa using Y.gauge_neg (-x)) }
instance:SeminormedCommRing Y.Part:=
 { (inferInstance:CommRing Y.Part),Y.seminorm.toSeminormedAddCommGroup with
   norm_mul_le:=Y.gauge_mul }
lemma norm_le {x:Y.Part} {a} (h:Y.High (Y.out x) a): ‖x‖ ≤exp (-a):=Y.gauge_le h
lemma of_lt {x:Y.Part} {a} (h: ‖x‖ <exp (-a)):Y.High (Y.out x) a:=Y.of_gauge h
lemma norm_map (r:L): ‖algebraMap L Y.Part r‖ ≤ ‖r‖ :=
 exp_test (norm_nonneg _) fun a h=>Y.norm_le (by rw [AlgHom.commutes];exact Y.scalar r a h.le)
instance:NormedAlgebra L Y.Part where
 norm_smul_le r z:=by
  rw [Algebra.smul_def]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (Y.norm_map _) (norm_nonneg _))
lemma unit: ‖(1:Y.Part)‖ ≤1:=by simpa using Y.norm_map 1
lemma ultra (x y:Y.Part): ‖x+y‖ ≤ max ‖x‖ ‖y‖ :=Y.gauge_add x y
lemma power (x:Y.Part) (n:ℕ) (hn:0<n): ‖x^n‖ = ‖x‖^n:=by
 refine (norm_pow_le' x hn).antisymm (exp_test (norm_nonneg _) fun a h=> ?_)
 obtain ⟨d,rfl⟩: ∃d:ℝ,a=n*d:=⟨a/n,by rename_i hx1 hx2 hx3;letI: ∀{K:Type _} [Field K] [LinearOrder K] [IsStrictOrderedRing K],OAI.NumberTheory.RankCircuits.Cash.Proof.Setup K:=fun {_} f o h=>⟨f,o,h⟩;exact (let _s0:=Cash.Proof.z;
let _s1:=Cash.Proof.eps;
let _s2:=Cash.Proof.normOne;
let _s3:=Cash.Proof.normAtom a;
let _s4:=Cash.Proof.normAtom (Nat.cast n);
let _s5:=a/Nat.cast n;
let _s6:=Cash.Proof.pre a (nat_lit 1) _s1;
let _s7:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s1;
let _s8:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s1;
let _s9:=Nat.cast (OfNat.ofNat (nat_lit 0));
let _s10:=Cash.Proof.pre (Nat.cast n) (nat_lit 1) _s1;
let _s11:=Cash.Proof.epsR _s6;
let _s12:=Nat.cast n*_s5;
let _s13:=Cash.Proof.cLeaf _s1 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s14:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s6;
let _s15:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s6;
let _s16:=(Nat.cast n)⁻¹;
let _s17:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s10;
let _s18:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s10;
let _s19:=Cash.Proof.node _s9 _s1;
let _s20:=Cash.Proof.normAtom _s16;
let _s21:=Cash.Proof.pre _s16 (nat_lit 1) _s1;
let _s22:=Cash.Proof.epsL _s21;
let _s23:=Cash.Proof.pre a (nat_lit 1) _s21;
let _s24:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s21;
let _s25:=Cash.Proof.pre (Nat.cast n) (nat_lit 1) _s21;
let _s26:=Nat.cast n*_s16;
let _s27:=Cash.Proof.node _s8 _s17;
let _s28:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s23;
let _s29:=Cash.Proof.pre a (nat_lit 1) _s25;
let _s30:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s25;
let _s31:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s25;
let _s32:=Cash.Proof.epsR _s29;
let _s33:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s29;
let _s34:=Cash.Proof.leaf (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s29;
let _s35:=Cash.Proof.cLeaf _s29 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true);
let _s36:=Cash.Proof.node _s7 _s31;
let _s37:=Cash.Proof.ajs _s14 _s33;
let _s38:=Cash.Proof.node _s33 _s14;
let _s39:=Cash.Proof.node _s34 _s15;
let _s40:=Cash.Proof.aj _s34 _s15;
let _s41:=Cash.Proof.preL (Nat.cast n) _s1 _s21 _s21 (nat_lit 1) _s22;
let _s42:=Cash.Proof.both _s34 _s15 _s33 _s14 _s0 _s0 _s0 _s35 (Cash.Proof.cLeaf _s6 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.azl _s0);
let _s43:=Cash.Proof.normMul (Nat.cast n) _s5 _s17 _s28 _s34 _s4 (Eq.trans (Cash.Rules.div_rule a (Nat.cast n)) (Cash.Proof.normMul a _s16 _s14 _s24 _s28 _s3 _s20 (Cash.Proof.mLeaf _s6 _s21 _s23 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.preL a _s1 _s21 _s21 (nat_lit 1) _s22) (Eq.refl true)))) (Cash.Proof.mLeaf _s10 _s23 _s29 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.preR a _s10 _s21 _s25 (nat_lit 1) _s41) (Eq.refl true));
let _s44:=Cash.Proof.heqMul _s38 _s8 _s39 (Cash.Proof.heqMul _s36 _s14 _s38 (Or.resolve_left (Or.imp (fun (h:Nat.cast n=OfNat.ofNat (nat_lit 0))=>Cash.Proof.certify Cash.Proof.Kind.eq (Nat.cast n) (OfNat.ofNat (nat_lit 0)) _s18 (Cash.Proof.normSub (OfNat.ofNat (nat_lit 0)) (Nat.cast n) _s0 _s18 _s18 Cash.Proof.normZero (Cash.Proof.normNeg (Nat.cast n) _s17 _s18 _s4 (Cash.Proof.cLeaf _s10 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.azl _s18)) h) (fun (h:_s26=OfNat.ofNat (nat_lit 1))=>Cash.Proof.certify Cash.Proof.Kind.eq _s26 (OfNat.ofNat (nat_lit 1)) _s36 (Cash.Proof.normSub (OfNat.ofNat (nat_lit 1)) _s26 _s7 _s31 _s36 _s2 (Cash.Proof.normNeg _s26 _s30 _s31 (Cash.Proof.normMul (Nat.cast n) _s16 _s17 _s24 _s30 _s4 _s20 (Cash.Proof.mLeaf _s10 _s21 _s25 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s41 (Eq.refl true))) (Cash.Proof.cLeaf _s25 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) (Cash.Proof.aj _s7 _s31)) h) (Cash.Rules.inv_rule (Nat.cast n)).2.2.2.2) fun (h:Cash.Proof.Holds Cash.Proof.Kind.eq _s18)=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _s18 _s17 _s0 h (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _s7 _s27 _s17 (Cash.Proof.hpos (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)) (Cash.Proof.certify Cash.Proof.Kind.ge _s19 (Nat.cast n) _s27 (Cash.Proof.normSub (Nat.cast n) _s19 _s17 _s8 _s27 _s4 (Cash.Proof.normNeg _s19 _s7 _s8 (Cash.Proof.normAdd _s9 _s1 _s0 _s7 _s7 Cash.Proof.normNatZero _s2 (Cash.Proof.azl _s7)) _s13) (Cash.Proof.ajs _s17 _s8)) (Cash.Proof.sendGap ℕ (Cash.embeddingNat ℝ) (OfNat.ofNat (nat_lit 0)) n (Eq.refl true) hn)) (Cash.Proof.right0 _s8 _s17 _s7 _s0 _s17 _s13 (Cash.Proof.azl _s17))) (Cash.Proof.cLeaf _s10 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Eq.refl true)))) (Cash.Proof.mulL _s7 _s31 _s14 _s14 _s33 _s38 (Cash.Proof.mLeaf _s1 _s6 _s6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.epsL _s6) (Eq.refl true)) (Cash.Proof.mLeaf _s25 _s6 _s29 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.preR a _s25 _s1 _s25 (nat_lit 1) (Cash.Proof.epsR _s25)) (Eq.refl true)) _s37)) (Cash.Proof.mulL _s33 _s14 _s8 _s34 _s15 _s39 (Cash.Proof.mLeaf _s29 _s1 _s29 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s32 (Eq.refl true)) (Cash.Proof.mLeaf _s6 _s1 _s6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s11 (Eq.refl true)) _s40);
Classical.byContradiction fun (h: ¬a=_s12)=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _s39 _s38 _s0 _s44 (Or.resolve_left (Or.imp (fun (h:Cash.Proof.cmp Cash.Proof.Kind.gt a _s12)=>Cash.Proof.certify Cash.Proof.Kind.gt a _s12 _s39 (Cash.Proof.normSub _s12 a _s34 _s15 _s39 _s43 (Cash.Proof.normNeg a _s14 _s15 _s3 (Cash.Proof.cLeaf _s6 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Eq.refl true))) _s40) h) (fun (h:Cash.Proof.cmp Cash.Proof.Kind.gt _s12 a)=>Cash.Proof.certify Cash.Proof.Kind.gt _s12 a _s38 (Cash.Proof.normSub a _s12 _s14 _s33 _s38 _s3 (Cash.Proof.normNeg _s12 _s34 _s33 _s43 _s35) _s37) h) (Cash.Proof.neCases ℝ a _s12 h)) fun (h:Cash.Proof.Holds Cash.Proof.Kind.gt _s39)=>Cash.Proof.hfalse (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _s39 _s38 _s0 h (Cash.Proof.heqMul _s39 _s8 _s38 _s44 (Cash.Proof.mulL _s34 _s15 _s8 _s33 _s14 _s38 (Cash.Proof.mLeaf _s29 _s1 _s29 (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) _s32 (Eq.refl true)) (Cash.Proof.mLeaf _s6 _s1 _s6 (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 0) (nat_lit 1) (nat_lit 0)) (Cash.Proof.Q.mk (nat_lit 1) (nat_lit 0) (nat_lit 0)) _s11 (Eq.refl true)) (Cash.Proof.aj _s33 _s14))) _s42)) _s42))⟩
 obtain ⟨b,hb⟩:=Y.bound x
 have hh:=Y.of_lt h
 rw [map_pow] at hh
 rw [←mul_neg,Real.exp_nat_mul]
 exact pow_le_pow_left₀ (norm_nonneg _) (Y.norm_le (Y.root n hn hb hh)) _
end Yard
end OAI.NumberTheory.RankCircuits.Virtual
end
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NumberField
variable {p:Nat.Primes} {A:Type*} [NormedCommRing A] [WBase A]
 [NormedAlgebra (Cp p) A] {K:Type} [Field K] [NumberField K]
namespace WPrism
variable {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
lemma ζ_u (j:Shift J): ‖P.ζ j P.u‖ =Real.exp (-((p.val:ℝ)^j.val*P.μ)):=
 P.teich.ghost_norm P.teich_norm _
lemma ζ_Xi (j:Shift J):P.ζ j (P.Xi j)=0:=by
 have hd:P.β (j,1)∣Over.ofL K (P.Xi j):=
  (P.prod_beta j) ▸ Finset.dvd_prod_of_mem (fun σ=>P.β (j,σ)) (Finset.mem_univ _)
 rwa [P.beta_dvd,PrismRaw.eval_ofL] at hd
private lemma Xi_head (j:Shift J):
  ‖W.ghost j.val (W.head (-P.map (P.Xi j)))‖ =(p.val:ℝ)⁻¹:=by
 obtain ⟨a,b,ha,hb,e⟩:=P.Xi_eq j
 have h:(p.val:Ainf p)∣(-P.map (P.Xi j))-(P.map P.u^P.e j*P.map b):=by
  rw [e,map_sub,map_mul,map_mul,map_pow,map_natCast]
  exact ⟨-P.map a,by ring⟩
 have hb' :=(W.ghost_head_unit _ j.val).mp
  ((W.unit_ghost _ _).mp (hb.map P.map))
 rw [W.head_congr h,W.head_mul,(P.teich.power _).head,
  map_mul,map_pow,norm_mul,norm_pow,hb',mul_one,P.teich.ghost_norm P.teich_norm,
  ←Real.exp_nat_mul,mul_neg,mul_left_comm _ _ P.μ,P.e_mul,
  ←mul_assoc,zpow_neg,mul_inv_cancel₀ (W.qpow_pos _ _).ne',one_mul,
  Real.exp_neg,Real.exp_log (W.q_pos p)]
variable (A) in
def wmap:P.R →+* W p A:=(W.scalar A).comp P.map
lemma Xi_regular (j:Shift J):IsRegular (P.wmap A (P.Xi j)):=by
 apply W.scalar_regular_head
 intro h
 have he:W.head (-P.map (P.Xi j))=0:=by
  rwa [W.head_eq_zero,dvd_neg, ←W.head_eq_zero]
 exact (inv_pos.mpr (W.q_pos p)).ne (by simpa [he] using P.Xi_head j)
lemma Xi_dvd (j:Shift J) (x:W p A):
  P.wmap A (P.Xi j)∣x↔W.ghost j.val x=0:=by
 rw [wmap,RingHom.comp_apply,←neg_dvd,←map_neg]
 refine W.generator _ _ ?_ (P.Xi_head j).ge _
 rw [map_neg,neg_eq_zero]
 exact P.ζ_Xi j
variable (A) in
def overMap:P.T →+* Over K (W p A):=Over.map (P.wmap A)
def color (v:FinEmb K p) (i:Node K J):FinEmb K p:=
 PrismRaw.changeColor v i.2
lemma color_eval (i:Node K J) (x:P.T):
  W.branchEval (color v i) i.1.val (P.overMap A x)=
   algebraMap (Cp p) A (P.eval i x):=by
 induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
 | tmul x y=>
  simp only [overMap,Over.map_tmul,W.branchEval_tmul,PrismRaw.eval,Over.lift_tmul,
   wmap,RingHom.comp_apply,W.ghost_scalar,map_mul]
  rfl
 | _=>simp_all
lemma prod_overMap_beta (j:Shift J):
  ∏σ,P.overMap A (P.β (j,σ))=Over.ofL K (P.wmap A (P.Xi j)):=by
 rw [←map_prod,P.prod_beta,overMap,Over.map_ofL]
lemma overMap_beta_regular (i:Node K J):
  IsRegular (P.overMap A (P.β i)):=by
 obtain ⟨y,hy⟩:P.overMap A (P.β i)∣Over.ofL K (P.wmap A (P.Xi i.1)):=by
  rw [←P.prod_overMap_beta]
  exact Finset.dvd_prod_of_mem (fun σ=>P.overMap A (P.β (i.1,σ))) (Finset.mem_univ i.2)
 exact ((hy ▸ Over.regular_ofL K (P.Xi_regular _)):
   IsRegular (P.overMap A (P.β i)*y)).of_mul_left
private lemma color_at (i:Node K J) (x:Over K (W p A)):
  W.branchEval (color v i) i.1.val x=
   Over.atColor (W.ghost i.1.val) ((algebraMap (Cp p) A).comp v) i.2 x:=by
 induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
 | tmul x y=>rw [W.branchEval_tmul,Over.atColor_tmul];rfl
 | _=>simp_all
variable [IsGalois ℚ K]
lemma overMap_beta_dvd (i:Node K J) (x:Over K (W p A)):
  P.overMap A (P.β i)∣x↔W.branchEval (color v i) i.1.val x=0:=by
 rw [color_at]
 refine Over.dvd_of_color _ _ _ (P.Xi_regular _) (P.Xi_dvd _)
  _ (P.prod_overMap_beta i.1) ?_ _ _
 intro σ
 rw [←color_at (i.1,σ),P.color_eval,(P.beta_dvd ..).mp (dvd_refl _),map_zero]
lemma branch_eq (i:Node K J):
  W.branch (color v i) i.1.val= Ideal.span {P.overMap A (P.β i)}:=by
 ext
 rw [W.mem_branch,Ideal.mem_span_singleton,P.overMap_beta_dvd]
lemma mem_branch_pow (i:Node K J) (n:ℕ) (x:Over K (W p A)):
  x∈W.branch (color v i) i.1.val^n↔P.overMap A (P.β i)^n∣x:=by
 rw [P.branch_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
lemma beta_cancel (i:Node K J) (t:P.T) (ht:P.eval i t≠0)
  (n:ℕ) (x:Over K (W p A))
  (hx:P.overMap A (P.β i)^n∣P.overMap A t*x):
  P.overMap A (P.β i)^n∣x:=by
 induction n generalizing x with
 | zero=>simp
 | succ n ih=>
  have h:=(P.overMap_beta_dvd _ _).mp ((dvd_pow_self _ n.succ_ne_zero).trans hx)
  rw [map_mul,P.color_eval] at h
  obtain ⟨y,rfl⟩:=(P.overMap_beta_dvd i x).mpr
   (((isUnit_iff_ne_zero.mpr ht).map (algebraMap _ A)).mul_right_inj.mp (by rw [h,mul_zero]))
  rw [mul_left_comm,pow_succ'] at hx
  obtain ⟨a,ha⟩:=hx
  rw [mul_assoc] at ha
  rw [pow_succ']
  exact mul_dvd_mul_left _ (ih y ⟨a,(P.overMap_beta_regular i).left ha⟩)
lemma prod_overMap_beta_dvd (s:Finset (Node K J)) (m:Node K J→ℕ)
   (x:Over K (W p A)):
   (∏i∈ s,P.overMap A (P.β i)^m i)∣x↔
    ∀i∈ s,P.overMap A (P.β i)^m i∣x:=by
 classical
 constructor
 · exact fun h _ hi=>(Finset.dvd_prod_of_mem _ hi).trans h
 · induction s using Finset.induction_on generalizing x with
   | empty=>simp
   | @insert i s hi ih=>
    intro h
    obtain ⟨y,rfl⟩:=h i (by simp)
    rw [Finset.prod_insert hi]
    apply mul_dvd_mul_left
    apply ih
    intro k hk
    apply P.beta_cancel k ((P.β i)^m i)
    · have hne:k≠i:=by rintro rfl;contradiction
      rw [map_pow]
      exact pow_ne_zero _ (P.eval_beta_ne_zero hne)
    · rw [map_pow]
      exact h k (by simp [hk])
end WPrism
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Set
open scoped Pointwise
variable {p:Nat.Primes} {S:Scene}
namespace Spectrum.Model
open W
variable {M:Model S (Cp p)} {F:Frame S} {U V:Set F.M}
 {k:ℕ} {h g d:ℝ} {x y:W p M.A}
lemma deep_e (F:Frame S) (U:Set F.M) (hx:Deep k h x):
  Deep k h (M.wact.e F U x):=
 hx.apply (M.wact.e F U).toAddMonoidHom fun _ _=>by
  rw [←M.algebraMap_apply, ←Algebra.smul_def, ←Algebra.smul_def]
  exact (M.wact.e F U).map_smul _ _
structure Slope (M:Model S (Cp p)) (F:Frame S) (k:ℕ) (d h:ℝ)
  (x:W p M.A):Prop where
 forward:M.wact.Forward F x
 deep: ∀(U:Set F.M),IsCell U→HBd U→
  ∀b,(∀q∈U,b≤h+q.fst*d)→Deep k b (M.wact.e F U x)
lemma Slope.shorten (hx:M.Slope F k d h x) {n} (hn:n≤k):
   M.Slope F n d h x:=
 ⟨hx.forward,fun _ hu hb _ ht=>(hx.deep _ hu hb _ ht).shorten hn⟩
lemma Slope.project (hx:M.Slope F k d h x) (hu:IsCell U):
  M.Slope F k d h (M.wact.e F U x):=by
 refine ⟨hx.forward.project hu, ?_⟩
 intro V hv hb b ht
 rw [M.wact.inter F hv hu]
 exact hx.deep _ (hv.inter hu) (hb.mono inter_subset_left) b (fun q h=>ht q h.1)
lemma clears_slope (hu:IsCell U) (hpos:PosBand U):
   M.Clears F U k h d x↔M.Slope F k d h (M.wact.e F U x):=by
 constructor
 · intro hx
   refine ⟨Action.forward_pos hu hpos (M.wact.idempotent F hu _), ?_⟩
   intro V hv _ b ht
   rw [M.wact.inter F hv hu]
   exact hx _ (hv.inter hu) inter_subset_right b (fun q h=>ht q h.1)
 · intro hx V hv sub b ht
   rw [←M.wact.e_subset F hv hu sub]
   exact hx.deep _ hv (hpos.hBd.mono sub) b ht
lemma slope_empty (hx:M.wact.Forward F x):M.Slope F 0 d h x:=
 ⟨hx,fun _ _ _ _ _=>deep_empty⟩
lemma slope_zero:M.Slope F k d h 0:=
 ⟨fun _ _=>map_zero _,fun _ _ _ _ _=>by simp⟩
lemma slope_scalar (r:Ainf p):
   M.Slope F k d 0 (scalar M.A r):=by
 rw [←M.algebraMap_apply,Algebra.algebraMap_eq_smul_one]
 constructor
 · intro a ha
   rw [map_smul,M.wact.one F (F.above_cell ha.ne) ha]
 · intro U hu _ b ht
   by_cases hz:0∈U
   · exact deep_nonpos (by simpa using ht 0 hz)
   rw [map_smul,M.wact.one_zero F hu hz,smul_zero]
   exact deep_zero
lemma Slope.add (hx:M.Slope F k d h x) (hy:M.Slope F k d h y):
   M.Slope F k d h (x+y):=
 ⟨hx.forward.add hy.forward,fun _ hu hb _ ht=>by
   rw [map_add]
   exact (hx.deep _ hu hb _ ht).add (hy.deep _ hu hb _ ht)⟩
lemma Slope.mul (hx:M.Slope F k d h x) (hy:M.Slope F k d g y):
  M.Slope F k d (h+g) (x*y):=by
 refine ⟨hx.forward.mul hy.forward,?_⟩
 intro U hu hb b ht
 apply deep_of_lt
 intro c hc
 let t:=(b-c)/3
 obtain ⟨ε,hε,he⟩:=mul_cont d (show 0< t by dsimp [t];linarith)
 refine M.wact.mesh_mul F hx.forward hy.forward hu hb hε (Deep k c)
  deep_zero (fun _ _=>Deep.add) ?_
 rintro V W hV hW bV bW i j hi hj ⟨q,hq,hq'⟩
 have dx:=hx.deep _ hV bV (h+i*d-t) (fun r hr=>by
  linarith [abs_lt.mp (he _ _ (hi r hr))])
 have dy:=hy.deep _ hW bW (g+j*d-t) (fun r hr=>by
  linarith [abs_lt.mp (he _ _ (hj r hr))])
 refine deep_e F U ((dx.mul dy).mono ?_)
 linarith [abs_lt.mp (he _ _ hq'),ht q hq,show t=(b-c)/3 from rfl]
lemma Slope.phi (hx:M.Slope F k d h x) (j:ℤ):
   M.Slope F k d ((p.val:ℝ)^j*h) (W.phi j x):=by
 let t:=(p.val:ℝ)^j
 have ht:0< t:=scale_pos p j
 constructor
 · intro a ha
   have h:F.above a= t•F.above (a/t):=by
    ext q
    obtain ⟨r,rfl⟩: ∃r,t•r=q:=⟨t⁻¹•q,smul_inv_smul₀ ht.ne' _⟩
    rw [smul_mem_smul_set_iff₀ ht.ne']
    exact (div_lt_iff₀' ht).symm
   have h' :=div_neg_of_neg_of_pos ha ht
   rw [h,←M.phi_e F (F.above_cell h'.ne),hx.forward _ h']
 · intro U hu hb b g
   let V:=t⁻¹•U
   have hV:IsCell V:=hu.smul (inv_pos.mpr ht)
   have eq:t•V=U:=smul_inv_smul₀ ht.ne' _
   rw [←eq, ←M.phi_e F hV, ←mul_div_cancel₀ b ht.ne']
   apply (deep_phi j).mpr
   apply hx.deep _ hV (hb.smul (inv_pos.mpr ht))
   intro q hq
   rw [div_le_iff₀' ht,mul_add,←mul_assoc]
   exact g (t•q) (eq ▸ smul_mem_smul_set hq)
lemma slope_filtered (M:Model S (Cp p)) (F:Frame S) (k:ℕ) (d:ℝ):
   Filtered (M.Slope F k d):=
 ⟨fun _=>slope_zero,fun n=>by simpa using slope_scalar (M:=M) (F:=F) (k:=k) (d:=d) n,
   Slope.add,Slope.mul,fun j hx=>hx.phi j⟩
lemma Slope.error (hx:M.Slope F k d h x) (hu:IsCell U):
  M.Slope F k d h (D (M.wact.e F U x)-M.wact.e F U (D x)):=by
 induction hu with
 | univ=>simpa [M.wact.univ] using (slope_zero (M:=M) (F:=F) (k:=k) (d:=d) (h:=h))
 | empty=>
  rw [M.wact.empty,M.wact.empty,D_zero,sub_self]
  exact slope_zero
 | @cut U hu z a hz ha ih=>
  have c:IsCut U z a:=⟨hu,hz,ha⟩
  have s:=(slope_filtered ..).error_add (hx.project c.left) (hx.project c.flip.left)
  rw [M.wact.cut F c] at s
  have t:=s.add ih
  rw [sub_add_sub_cancel] at t
  have u:=t.project c.left
  rw [map_sub,map_add,M.wact.e_subset F c.left hu inter_subset_left] at u
  have dy:=M.D_support F c.left (M.wact.idempotent F c.left x)
  have dz:=M.D_support F c.flip.left (M.wact.idempotent F c.flip.left x)
  have disj:Disjoint (U∩half z a) (U∩half (-z) (-a)):=by
   apply disjoint_left.mpr
   rintro q ⟨_,hq⟩ ⟨_,g⟩
   rw [mem_half,inner_neg_left,neg_lt_neg_iff] at g
   exact g.not_gt hq
  rwa [dy,M.wact.disjoint_range F c.left c.flip.left disj dz,add_zero] at u
lemma Slope.error_deep (hx:M.Slope F k d h x) (hu:IsCell U) (hb:HBd U)
  (b:ℝ) (ht: ∀q∈U,b≤h+q.fst*d):
  Deep k b (D (M.wact.e F U x)-M.wact.e F U (D x)):=by
 have s:=(hx.error hu).deep U hu hb b ht
 rwa [map_sub,M.wact.idempotent F hu,M.D_support F hu (M.wact.idempotent F hu x)] at s
lemma Slope.D (hx:M.Slope F (k+1) d h x):M.Slope F k d h (W.D x):=by
 constructor
 · intro a ha
   exact M.D_support F (F.above_cell ha.ne) (hx.forward _ ha)
 · intro U hu hb b ht
   have s:=(hx.shorten k.le_succ).error_deep hu hb b ht
   simpa using (deep_succ.mp (hx.deep _ hu hb b ht)).2.sub s
lemma slope_succ:
  M.Slope F (k+1) d h x↔M.Slope F 1 d h x∧M.Slope F k d h (D x):=by
 refine ⟨fun hx=>⟨hx.shorten (by omega),hx.D⟩,?_⟩
 rintro ⟨hx,hy⟩
 induction k with
 | zero=>exact hx
 | succ k ih=>
  refine ⟨hx.forward,?_⟩
  intro U hu hb b ht
  refine deep_succ.mpr ⟨(deep_succ.mp (hx.deep _ hu hb b ht)).1, ?_⟩
  have s:=(ih (hy.shorten k.le_succ)).error_deep hu hb b ht
  simpa using s.add (hy.deep _ hu hb b ht)
lemma slope_iff (hf:M.wact.Forward F x):
  M.Slope F k d h x↔ ∀i<k,M.Slope F 1 d h (D^[i] x):=by
 induction k generalizing x with
 | zero=>simp [slope_empty hf]
 | succ k ih=>
  rw [slope_succ,ih (fun a ha=>M.D_support F (F.above_cell ha.ne) (hf a ha))]
  constructor
  · rintro ⟨hx,hy⟩ (_|i) hi
    · exact hx
    · exact hy i (by omega)
  · exact fun h=>⟨h 0 (by omega),fun i hi=>h (i+1) (by omega)⟩
lemma clears_iff (hu:IsCell U) (hpos:PosBand U):
  M.Clears F U k h d x↔
   ∀i<k,M.Clears F U 1 h d (D^[i] (M.wact.e F U x)):=by
 simp only [clears_slope hu hpos]
 have s (i:ℕ):
   M.wact.e F U (D^[i] (M.wact.e F U x))=D^[i] (M.wact.e F U x):=by
  induction i with
  | zero=>exact M.wact.idempotent F hu x
  | succ i ih=>rw [Function.iterate_succ_apply'];exact M.D_support F hu ih
 simp only [s]
 exact slope_iff (Action.forward_pos hu hpos (M.wact.idempotent F hu x))
lemma clears_of_deep (hu:IsCell U) (hx:Deep k g (M.wact.e F U x))
   (ht: ∀q∈U,h+q.fst*d≤ g):
   M.Clears F U k h d x:=by
 intro V hv sub b hb
 rcases V.eq_empty_or_nonempty with e|⟨q,hq⟩
 · rw [e,M.wact.empty]
   exact deep_zero
 rw [←M.wact.e_subset F hv hu sub]
 exact (deep_e F V hx).mono ((hb q hq).trans (ht q (sub hq)))
end Spectrum.Model
namespace Spectrum.World
variable {α:Type} {w:World S p α} {l:WLabel S} {f g:α→Ainf p} {h d:ℝ}
lemma hit_of_deep {b:ℝ} (hf:W.Deep l.k b (w.proj l.F l.U f))
 (ht: ∀q∈l.U,h+q.fst*d≤b):
 w.Hit l h d f:=Model.clears_of_deep l.cell hf ht
lemma Hit.sub (hf:w.Hit l h d f) (hg:w.Hit l h d g):w.Hit l h d (f-g):=by
 intro V hv sub b hb
 rw [map_sub,map_sub]
 exact (hf V hv sub b hb).sub (hg V hv sub b hb)
lemma Hit.add (hf:w.Hit l h d f) (hg:w.Hit l h d g):w.Hit l h d (f+g):=by
 intro V hv sub b hb
 rw [map_add,map_add]
 exact (hf V hv sub b hb).add (hg V hv sub b hb)
lemma Hit.lower (hf:w.Hit l h d f) {k:ℕ} {h' d' :ℝ} (hk:k≤l.k)
  (ht: ∀q∈l.U,h'+q.fst*d'≤h+q.fst*d):
  w.Hit {l with k} h' d' f:=
 fun V hv sub b hb=>(hf V hv sub b (fun q h=>(hb q h).trans (ht q (sub h)))).shorten hk
lemma QuietThrough.hit (hf:w.QuietThrough f l.k):
  ∃d>0,w.Hit l 0 d f:=by
 obtain ⟨h,hh,g⟩:=hf _ _ l.cell l.pos
 obtain ⟨_,b,_,hb⟩:=l.pos
 have hp:0< max 1 b:=lt_of_lt_of_le one_pos (le_max_left ..)
 refine ⟨h/max 1 b,by positivity,hit_of_deep g (fun q hq=> ?_)⟩
 rw [zero_add]
 exact (mul_le_mul_of_nonneg_right ((hb hq).2.le.trans (le_max_right ..))
  (by positivity)).trans (mul_div_cancel₀ _ hp.ne').le
end Spectrum.World
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Flow.Deck
variable {F:Flow} {A B C:Type}
def rank (x:Deck F A) (v) (t:Test (F.ports v) A):ℝ:=
 let p:=Quot.out x
 p.ctx.Q v p.start (t.pull p.signal)
def ent (x:Deck F A):ℝ:=
 (x.retime (fun _↦0)).rank none (.exact 1 id)
def FullAt (x:Deck F A) (d:ℝ):Prop:=
 ∃(c:F.Ctx) (f:c.Ω→A),Function.Injective f∧x= mk c (fun _↦d) f
def StartsGE (x:Deck F A) (d:ℝ):Prop:=
 ∃(c:F.Ctx) (s:c.I→ℝ) (f:c.Ω→A),(∀i,d≤ s i)∧x= mk c s f
variable {d r:ℝ}
theorem FullAt.startsGE {x:Deck F A} (h:x.FullAt d):x.StartsGE d:=by
 obtain ⟨c,f,_,rfl⟩:=h
 exact ⟨c,_,f,fun _↦le_rfl,rfl⟩
theorem FullAt.prod {x:Deck F A} {y:Deck F B} (h:x.FullAt d) (k:y.FullAt d):
   (x.prod y).FullAt d:=by
 obtain ⟨c,f,hi,rfl⟩:=h
 obtain ⟨c',g,ki,rfl⟩:=k
 refine ⟨c.prod c',(fun p↦(f p.1,g p.2)), ?_, ?_⟩
 · exact fun _ _ e↦Prod.ext (hi (congrArg Prod.fst e)) (ki (congrArg Prod.snd e))
 · rw [prod_mk]
   congr 1
   funext i;cases i<;>rfl
theorem FullAt.retime {x:Deck F A} (h:x.FullAt d) (g):
  (x.retime g).FullAt (g d):=by
 obtain ⟨c,f,hi,rfl⟩:=h
 exact ⟨c,f,hi,rfl⟩
theorem StartsGE.mono {x:Deck F A} (h:x.StartsGE d) (l:r≤d):
  x.StartsGE r:=by
 obtain ⟨c,s,f,hi,rfl⟩:=h
 exact ⟨c,s,f,fun i↦l.trans (hi i),rfl⟩
theorem startsGE_reset (x:Deck F A) (d):
  (x.retime (fun _↦d)).StartsGE d:=by
 induction x using induction with
 | mk c s f=>exact ⟨c,(fun _↦d),f,(fun _↦le_rfl),rfl⟩
variable [Laws F] (x:Deck F A) (y:Deck F B) (v:Option F.V)
theorem rank_mk (c:F.Ctx) (s) (f:c.Ω→A) (t):
  (mk c s f).rank v t=c.Q v s (t.pull f):=by
 let R:Var F A→ℝ:=fun p↦p.ctx.Q v p.start (t.pull p.signal)
 have respect: ∀a b,a.Rel b→R a=R b:=by
  unfold R
  intro _ _ h
  cases h with
  | @reindex c c' s s' f f' i j hi hj hs hf=>
   dsimp
   rw [show s= s'∘i from funext hs,show f= f'∘j from funext hf, ←Test.pull_pull]
   exact Laws.reindex c c' i j hi hj v s' _
  | drop d d' s s' f=>
   dsimp
   rw [←Test.pull_pull,Ctx.Q_prod_fst]
 exact congrArg (Quot.lift R respect) (Quot.out_eq (mk c s f))
theorem ent_mk (c:F.Ctx) (s) (f:c.Ω→A):
  (mk c s f).ent=c.ent f:=by
 rw [ent,retime_mk,rank_mk]
 rfl
theorem rank_nonneg (t):0≤x.rank v t:=Ctx.Q_nonneg ..
@[simp] theorem rank_empty:x.rank v 0=0:=Ctx.Q_zero ..
theorem rank_mono {t u} (h:t≤u):x.rank v t≤x.rank v u:=
 Ctx.Q_mono _ _ _ (Test.pull_mono h _)
@[simp] theorem rank_push (g:A→B) (t):
  (x.push g).rank v t=x.rank v (t.pull g):=by
 induction x using induction;rw [push_mk,rank_mk,rank_mk,Test.pull_pull]
@[simp] theorem rank_point (a:A) (t):
  (point a:Deck F A).rank v t=0:=by
 rw [point,rank_mk]
 exact Ctx.Q_eq_zero _ _ _ (Test.pull_const ..)
theorem rank_shift (t) (d):
  (x.retime (· +d)).rank v (t.shift d)=x.rank v t:=by
 induction x using induction with
 | mk c s f=>
  rw [retime_mk,rank_mk,rank_mk, ←Test.pull_shift]
  exact c.Q_shift v s _ d
theorem rank_prod (t:Test (F.ports v) A) (u:Test (F.ports v) B):
  (x.prod y).rank v (t.pull Prod.fst+u.pull Prod.snd)=
   x.rank v t+y.rank v u:=by
 obtain ⟨c,s,f,rfl⟩:=x.exists_mk
 obtain ⟨c',s',g,rfl⟩:=y.exists_mk
 rw [prod_mk,rank_mk,rank_mk,rank_mk, ←Laws.prod]
 rw [Test.add_pull,Test.pull_pull,Test.pull_pull,Test.pull_pull,Test.pull_pull]
 rfl
theorem FullAt.rank_exact {x:Deck F A} (h:x.FullAt d) (l:d≤r):
  x.rank v (.exact r id)=(r-d)*x.ent:=by
 obtain ⟨c,f,hi,rfl⟩:=h
 rw [rank_mk,ent_mk,c.ent_inj hi,Finset.mul_sum]
 exact c.Q_exact_inj v (fun _↦d) (fun _↦l) hi
theorem StartsGE.rank_zero {x:Deck F A} (h:x.StartsGE d)
  {t:Test (F.ports v) A} (b:t.Bounded d):
  x.rank v t=0:=by
 obtain ⟨c,s,f,hi,rfl⟩:=h
 rw [rank_mk]
 exact c.Q_eq_zero _ _ (c.le_reveals hi (Test.bounded_pull.mpr b))
theorem StartsGE.rank_le {x:Deck F A} (h:x.StartsGE d)
  {t:Test (F.ports v) A} (l:d≤r) (b:t.Bounded r):
  x.rank v t≤(r-d)*x.ent:=by
 obtain ⟨c,s,f,hi,rfl⟩:=h
 rw [rank_mk,ent_mk]
 have b₁:t.pull f≤Test.exact r f:=b.pull_le (Test.exact_le.mp le_rfl)
 have b₂:((t.pull f).shift (-(r-d))).Bounded d:=by
  simpa using (((Test.bounded_pull (f:=f)).mpr b).shift (-(r-d)))
 simpa using c.Q_add_le v s 0 b₁ (sub_nonneg.mpr l)
  ((c.le_reveals hi b₂).trans Test.snd_le)
theorem ent_nonneg:0≤x.ent:=rank_nonneg ..
theorem ent_le_log:x.ent≤Real.log (Nat.card x.support):=by
 induction x using induction
 rw [ent_mk,support_mk]
 exact Laws.size ..
omit [Laws F] in
@[simp] theorem ent_retime (g):(x.retime g).ent=x.ent:=by
 rw [ent,ent,retime_retime];rfl
@[simp] theorem ent_point (a:A):(point a:Deck F A).ent=0:=by simp [ent]
theorem ent_push_le (f:A→B):(x.push f).ent≤x.ent:=by
 induction x using induction
 rw [push_mk,ent_mk,ent_mk]
 exact Ctx.ent_comp_le ..
theorem ent_push_eq {f:A→B} (h:Function.Injective f):(x.push f).ent=x.ent:=by
 induction x using induction
 rw [push_mk,ent_mk,ent_mk]
 exact Ctx.ent_comp_eq _ h _
@[simp] theorem ent_prod:(x.prod y).ent=x.ent+y.ent:=by
 obtain ⟨c,s,f,rfl⟩:=x.exists_mk
 obtain ⟨c',s',g,rfl⟩:=y.exists_mk
 rw [prod_mk,ent_mk,ent_mk,ent_mk]
 exact c.ent_prod c' f g
theorem ent_pair_le (x:Deck F (A×B)):
  x.ent≤(x.push Prod.fst).ent+(x.push Prod.snd).ent:=by
 obtain ⟨c,s,f,rfl⟩:=x.exists_mk
 rw [ent_mk,push_mk,push_mk,ent_mk,ent_mk]
 exact c.ent_pair_le (Prod.fst∘f) (Prod.snd∘f)
variable [AddCommGroup A] [AddCommGroup B]
theorem rank_map (f:A →+B) (t):
  (x.map f).rank v t=x.rank v (t.pull f):=
 x.rank_push v f t
@[simp] theorem rank_zero (t):(0:Deck F A).rank v t=0:=rank_point ..
theorem rank_triangular (z:Deck F (A×B))
  {t:Test (F.ports v) A} (h:t.Additive) (u:Test (F.ports v) B):
  x.rank v t+(z.map (.snd ..)).rank v u≤
  (x.map (.inl ..)+z).rank v (t.pull Prod.fst+u.pull Prod.snd):=by
 obtain ⟨c,s,f,rfl⟩:=x.exists_mk
 obtain ⟨c',s',g,rfl⟩:=z.exists_mk
 rw [map_mk,map_mk,add_mk,rank_mk,rank_mk,rank_mk,
  Test.add_pull,Test.pull_pull,Test.pull_pull]
 have l:=c.Q_triangular c' v s s' h f (Prod.fst∘g) (u.pull (Prod.snd∘g))
 rw [Test.pull_pull] at l
 simpa [Function.comp_def] using l
theorem rank_le_add (z:Deck F A) {t:Test (F.ports v) A} (h:t.Additive):
  x.rank v t≤(x+z).rank v t:=by
 obtain ⟨c,s,f,rfl⟩:=x.exists_mk
 obtain ⟨c',s',g,rfl⟩:=z.exists_mk
 rw [add_mk,rank_mk,rank_mk]
 exact c.Q_delete c' v s s' h f g
theorem dpi (v:Option F.V) {y x:Deck F A} (hy:y.FullAt d) (hx:x.StartsGE d)
  (b:Deck F B) (f:A →+B) {t:Test (F.ports v) B} (add:t.Additive)
  {w:ℝ} (hw:0≤w) (bound:t.Bounded (d+w)):
  (b+y.map f+x.map f).rank v t≤
    (b+y.map f).rank v t+w*((y+x).ent-y.ent):=by
 obtain ⟨c,s,k,rfl⟩:=b.exists_mk
 obtain ⟨cy,i,hi,rfl⟩:=hy
 obtain ⟨cx,r,g,hr,rfl⟩:=hx
 simp only [map_mk,add_mk,rank_mk,ent_mk]
 exact c.Q_dpi cy cx v s r hi g k f add hw bound hr
theorem dpi' (v:Option F.V) {y x:Deck F A} (hy:y.FullAt d) (hx:x.StartsGE d)
  {t:Test (F.ports v) A} (add:t.Additive)
  {w:ℝ} (hw:0≤w) (bound:t.Bounded (d+w)):
  x.rank v t≤y.rank v t+w*((y+x).ent-y.ent):=by
 refine (x.rank_le_add v y add).trans ?_
 rw [add_comm x y]
 simpa using dpi v hy hx 0 (.id A) add hw bound
def Full (x:Deck F A):Prop:=(x.retime (fun _↦0)).FullAt 0
omit [Laws F] [AddCommGroup A] in
theorem FullAt.full {x:Deck F A} (h:x.FullAt d):x.Full:=
 h.retime _
omit [Laws F] [AddCommGroup A] in
theorem Full.reset {x:Deck F A} (h:x.Full) (d):(x.retime (fun _↦d)).FullAt d:=by
 have k:=FullAt.retime h (fun _↦d)
 rw [retime_retime] at k
 exact k
omit [Laws F] [AddCommGroup A] [AddCommGroup B] in
theorem Full.prod {x:Deck F A} {y:Deck F B} (h:x.Full) (k:y.Full):
  (x.prod y).Full:=by
 rw [Full,retime_prod]
 exact FullAt.prod h k
theorem Full.ent_dpi {y:Deck F A} (h:y.Full)
  (x:Deck F A) (b:Deck F B) (f:A →+B):
  (b+y.map f+x.map f).ent≤
   (b+y.map f).ent+((y+x).ent-y.ent):=by
 have l:=dpi none h (x.startsGE_reset 0) (b.retime (fun _↦0)) f
  (Test.additive_exact_id (d:=1)) zero_le_one (by simp)
 rw [←retime_map, ←retime_map, ←retime_add, ←retime_add,one_mul,
  ←retime_add,ent_retime,ent_retime] at l
 exact l
theorem ent_map_le (f:A →+B):(x.map f).ent≤x.ent:=x.ent_push_le f
theorem ent_map_eq {f:A →+B} (h:Function.Injective f):(x.map f).ent=x.ent:=
 x.ent_push_eq h
@[simp] theorem ent_zero:(0:Deck F A).ent=0:=ent_point _
@[simp] theorem ent_flip:x.flip.ent=x.ent:=
 x.ent_map_eq (f:= -AddMonoidHom.id A) neg_injective
theorem ent_le_add (z:Deck F A):x.ent≤(x+z).ent:=by
 rw [ent,ent,retime_add]
 exact rank_le_add _ _ _ Test.additive_exact_id
theorem ent_le_add' (z:Deck F A):z.ent≤(x+z).ent:=by
 rw [add_comm]
 exact z.ent_le_add x
theorem ent_add_le (z:Deck F A):(x+z).ent≤x.ent+z.ent:=
 ((x.prod z).ent_push_le (fun p↦p.1+p.2)).trans (ent_prod ..).le
theorem ent_nsmul_le (n:ℕ):(n•x).ent≤n*x.ent:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
  exact (ent_add_le ..).trans (add_le_add_left ih _)
theorem ent_fst_snd (z:Deck F (A×B)):
  z.ent≤(z.map (.fst ..)).ent+(z.map (.snd ..)).ent:=
 z.ent_pair_le
theorem ent_triangular (z:Deck F (A×B)):
  x.ent+(z.map (.snd ..)).ent≤(x.map (.inl ..)+z).ent:=by
 obtain ⟨c,s,f,rfl⟩:=x.exists_mk
 obtain ⟨c',s',g,rfl⟩:=z.exists_mk
 rw [map_mk,map_mk,add_mk,ent_mk,ent_mk,ent_mk]
 simpa [Function.comp_def,Prod.add_def] using
  c.ent_triangular c' f (Prod.fst∘g) (Prod.snd∘g)
private theorem ent_shear (z:Deck F (A×B)) (f:A →+B):
  z.ent≤(z.map (.fst ..)).ent+
   (z.map (.snd .. -f.comp (.fst ..))).ent:=by
 let g:A×B →+A×B:=
  (AddMonoidHom.fst ..).prod (AddMonoidHom.snd .. -f.comp (.fst ..))
 have inj:Function.Injective g:=by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change (a,b-f a)=(c,d-f c) at h
  obtain ⟨rfl,h⟩:=Prod.mk.inj h
  simp_all
 nth_rw 1 [←z.ent_map_eq inj]
 have l:=(z.map g).ent_fst_snd
 rw [map_map,map_map] at l
 exact l
theorem ruzsa_map (x z:Deck F A) (b:Deck F B) (f:A →+B):
  x.ent+(z.map f+b).ent≤
   (x+z).ent+((x.map f).flip+b).ent:=by
 let i:=AddMonoidHom.inl A B
 let j:=AddMonoidHom.inr A B
 let k:=(AddMonoidHom.id A).prod f
 let r:=AddMonoidHom.snd A B-f.comp (.fst ..)
 let p:=z.map k+b.map j
 have l:=(x.ent_triangular p).trans ((x.map i+p).ent_shear f)
 have s:p.map (.snd ..)=z.map f+b:=by
  unfold p
  rw [add_map,map_map,map_map]
  exact congrArg (z.map f+ ·) b.map_id
 have h:(x.map i+p).map (.fst ..)=x+z:=by
  unfold p
  rw [add_map,add_map,map_map,map_map,map_map]
  change x.map (.id A)+(z.map (.id A)+b.map 0)=_
  simp
 have hr:(x.map i+p).map r=(x.map f).flip+b:=by
  unfold p
  rw [add_map,add_map,map_map,map_map,map_map]
  rw [show r.comp i= -f by ext;simp [r,i],
    show r.comp k=0 by ext;simp [r,k],
    show r.comp j= .id B by ext;simp [r,j]]
  rw [map_opposite,map_bot,map_id,zero_add]
 rw [s,h,hr] at l
 exact l
theorem ent_change (x z:Deck F A) (f:A →+B):
  x.ent+(z.map f).ent≤(x+z).ent+(x.map f).ent:=by
 simpa using ruzsa_map x z 0 f
theorem ruzsa (x z w:Deck F A):
  x.ent+(z+w).ent≤(x+z).ent+(x.flip+w).ent:=by
 simpa using ruzsa_map x z w (.id A)
def defect (x:Deck F A):ℝ:=(x+x).ent-x.ent
theorem defect_nonneg:0≤x.defect:=sub_nonneg.mpr (x.ent_le_add x)
theorem defect_le:x.defect≤x.ent:=sub_le_comm.mpr (by linarith [x.ent_add_le x])
theorem ent_add_flip:(x+x.flip).ent≤x.ent+2*x.defect:=by
 have h:=ruzsa x x x.flip
 rw [←flip_add,ent_flip] at h
 unfold defect
 linarith
@[simp] theorem defect_prod:(x.prod y).defect=x.defect+y.defect:=by
 unfold defect
 rw [←add_prod,ent_prod,ent_prod]
 ring
omit [Laws F] in
theorem StartsGE.map {x:Deck F A} (h:x.StartsGE d) (f:A →+B):
  (x.map f).StartsGE d:=by
 obtain ⟨c,s,g,hs,rfl⟩:=h
 exact ⟨c,s,f∘g,hs,rfl⟩
omit [Laws F] in
theorem prod_coprod [AddCommGroup C] (f:A →+C) (g:B →+C):
  (x.prod y).map (f.coprod g)=x.map f+y.map g:=by
 rw [prod_eq,add_map,map_map,map_map,
  AddMonoidHom.coprod_comp_inl,AddMonoidHom.coprod_comp_inr]
def antidiag (A:Type) [AddCommGroup A]:A →+A×A:=
 (AddMonoidHom.id _).prod (-AddMonoidHom.id _)
omit [Laws F] in
theorem coprod_antidiag (f g:A →+B):
  (f.coprod g).comp (antidiag A)= f-g:=by
 ext;simp [antidiag,sub_eq_add_neg]
theorem fusion_excess:
  ((x.prod x)+x.map (antidiag A)).ent-(x.prod x).ent≤3*x.defect:=by
 have h:=((x.prod x)+x.map (antidiag A)).ent_fst_snd
 rw [add_map,map_fst,map_map,add_map,map_snd,map_map] at h
 change _≤(x+x.map (.id A)).ent+(x+x.flip).ent at h
 rw [map_id] at h
 rw [ent_prod]
 linarith [x.ent_add_flip,show x.defect=(x+x).ent-x.ent from rfl]
theorem FullAt.rank_fusion {x:Deck F A} (h:x.FullAt d) (b:Deck F B)
  (f g:A →+B) {t:Test (F.ports v) B} (add:t.Additive)
  {w:ℝ} (hw:0≤w) (bound:t.Bounded (d+w)):
  (b+(x.map f+x.map g)+x.map (f-g)).rank v t≤
    (b+(x.map f+x.map g)).rank v t+w*(3*x.defect):=by
 have l:=dpi v (h.prod h) (h.startsGE.map (antidiag A)) b (f.coprod g) add hw bound
 rw [prod_coprod,map_map,coprod_antidiag] at l
 exact l.trans (add_le_add_right (mul_le_mul_of_nonneg_left x.fusion_excess hw) _)
end OAI.NumberTheory.RankCircuits.Flow.Deck
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Flow
variable {F:Flow} {A B:Type}
namespace Ctx
@[simp] theorem height_nil:(Ctx.nil F).height=0:=by
 unfold height;exact Finset.sum_of_isEmpty _
@[simp] theorem height_single (d:F.Desk):(Ctx.single d).height= F.ht d:=by
 unfold height;rw [Fintype.sum_unique]
@[simp] theorem height_prod (c c' :F.Ctx):
  (c.prod c').height=c.height+c'.height:=by
 rw [height,Fintype.sum_sum_type];rfl
end Ctx
namespace Deck
def Budget (x:Deck F A) (h:ℝ):Prop:=
 ∃(c:F.Ctx) (s:c.I→ℝ) (f:c.Ω→A),mk c s f=x∧c.height≤h
theorem budget_mk (c:F.Ctx) (s) (f:c.Ω→A):
   (mk c s f).Budget c.height:=
 ⟨c,s,f,rfl,le_rfl⟩
theorem exists_budget (x:Deck F A): ∃h,x.Budget h:=by
 induction x using induction;exact ⟨_,budget_mk ..⟩
theorem budget_point (a:A):(point a:Deck F A).Budget 0:=by
 rw [point, ←Ctx.height_nil (F:=F)]
 exact budget_mk ..
section
variable {x:Deck F A} {y:Deck F B} {h k:ℝ}
theorem Budget.nonneg [Laws F] (p:x.Budget h):0≤h:=by
 obtain ⟨_,_,_,_,l⟩:=p
 exact le_trans (Finset.sum_nonneg (fun _ _↦Laws.ht_nonneg _)) l
theorem Budget.mono (p:x.Budget h) (l:h≤k):x.Budget k:=by
 obtain ⟨c,s,f,e,b⟩:=p
 exact ⟨c,s,f,e,b.trans l⟩
theorem Budget.push (p:x.Budget h) (g:A→B):(x.push g).Budget h:=by
 obtain ⟨c,s,f,rfl,l⟩:=p
 exact ⟨c,s,g∘f,rfl,l⟩
theorem Budget.prod (p:x.Budget h) (q:y.Budget k):
  (x.prod y).Budget (h+k):=by
 obtain ⟨c,s,f,rfl,l⟩:=p
 obtain ⟨c',s',g,rfl,m⟩:=q
 rw [prod_mk]
 exact (budget_mk ..).mono (by rw [Ctx.height_prod];exact add_le_add l m)
variable [AddCommGroup A] [AddCommGroup B]
theorem Budget.map (p:x.Budget h) (f:A →+B):(x.map f).Budget h:=
 p.push f
theorem budget_zero:(0:Deck F A).Budget 0:=budget_point 0
theorem Budget.add {z:Deck F A} (p:x.Budget h) (q:z.Budget k):
  (x+z).Budget (h+k):=
 (p.prod q).push (fun a↦a.1+a.2)
theorem budget_sum {ι:Type*} {s:Finset ι} {x:ι→Deck F A} {h:ι→ℝ}
  (p: ∀i∈ s,(x i).Budget (h i)):
  (∑i∈ s,x i).Budget (∑i∈ s,h i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using (budget_zero (F:=F) (A:=A))
 | insert i s hi ih=>
  rw [Finset.sum_insert hi,Finset.sum_insert hi]
  exact (p i (Finset.mem_insert_self ..)).add
   (ih fun j hj↦p j (Finset.mem_insert_of_mem hj))
end
variable [AddCommGroup A] [AddCommGroup B]
instance:LE (Deck F A):=
 ⟨fun x y↦ ∀ ⦃B:Type⦄ [AddCommGroup B] (f:A →+B) (z:Deck F B),
   (x.map f+z).ent≤(y.map f+z).ent⟩
instance:Preorder (Deck F A) where
 le_refl _:=fun ⦃_⦄ [_] _ _↦le_rfl
 le_trans _ _ _ h k:=fun ⦃_⦄ [_] f z↦(h f z).trans (k f z)
theorem ent_mono {x y:Deck F A} (h:x≤y):x.ent≤y.ent:=by
 simpa using h (.id A) 0
theorem map_mono (f:A →+B) {x y:Deck F A} (h:x≤y):
  x.map f≤y.map f:=by
 intro _ _ g z
 rw [map_map,map_map]
 exact h _ z
instance:AddLeftMono (Deck F A):=by
 constructor
 intro w x y h
 change w+x≤w+y
 rw [add_comm w,add_comm w]
 intro _ _ f z
 rw [add_map,add_map,add_assoc,add_assoc]
 exact h _ _
theorem prod_mono {x x' :Deck F A} {y y' :Deck F B} (h:x≤x') (k:y≤y'):
  x.prod y≤x'.prod y' :=by
 rw [prod_eq,prod_eq]
 exact add_le_add (map_mono _ h) (map_mono _ k)
@[simp] theorem nonneg [Laws F] (x:Deck F A):0≤x:=by
 intro _ _ f z
 rw [zero_map,zero_add]
 exact ent_le_add' ..
theorem mk_le [Laws F] {c c' :F.Ctx} {f:c.Ω→A} {f' :c'.Ω→A}
  (h:c.Dom f c' f') (s s'):
  mk c s f≤ mk c' s' f' :=by
 intro _ _ g z
 obtain ⟨d,r,k,rfl⟩:=z.exists_mk
 rw [map_mk,map_mk,add_mk,add_mk,ent_mk,ent_mk]
 exact h.2 d (fun a b↦g a+k b)
end Deck
namespace Packet
variable (p:Packet F A)
def deck:Deck F A:= .mk (.single p.desk) 0 p.signal
theorem deck_fullAt:p.deck.FullAt 0:=⟨_,_,p.inj,rfl⟩
theorem deck_full:p.deck.Full:=p.deck_fullAt.full
theorem budget:p.deck.Budget (F.ht p.desk):=by
 rw [←Ctx.height_single]
 exact Deck.budget_mk ..
@[simp] theorem ent_deck [Laws F]:p.deck.ent= F.e p.desk:=by
 rw [deck,Deck.ent_mk,p.ent]
@[simp] theorem support_deck:p.deck.support= Set.range p.signal:=rfl
def map (f:A→B) (inj:Function.Injective f):Packet F B:=
 ⟨p.desk,f∘p.signal,inj.comp p.inj⟩
@[simp] theorem deck_map (f:A→B) (inj:Function.Injective f):
 (p.map f inj).deck= p.deck.push f:=rfl
end Packet
namespace Deck
theorem fresh [Good F] {s:Set A} (hs:s.Finite) (ne:s.Nonempty):
  ∃p:Packet F A,p.deck.support= s∧F.ht p.desk=0∧
   p.deck.ent=Real.log (Nat.card s):=by
 let:=hs.fintype
 have:Nonempty s:=ne.coe_sort
 obtain ⟨q,surj,ht,e⟩:=Good.fresh (F:=F) s
 let p:=q.map Subtype.val Subtype.val_injective
 refine ⟨p, ?_,ht,p.ent_deck.trans e⟩
 exact (surj.range_comp Subtype.val).trans Subtype.range_coe
variable [AddCommGroup A] [AddCommGroup B] [Good F]
theorem Budget.pack {x:Deck F A} {h:ℝ} (b:x.Budget h):
  ∃p:Packet F A,p.deck≤x∧p.deck.ent=x.ent∧
   p.deck.support⊆x.support∧F.ht p.desk≤h:=by
 obtain ⟨c,s,f,rfl,l⟩:=b
 obtain ⟨p,hp,e,m⟩:=Good.pack c f
 rw [ent_mk]
 exact ⟨p,mk_le hp _ _,p.ent_deck.trans e,hp.1,m.trans l⟩
theorem pack (x:Deck F A):
  ∃p:Packet F A,p.deck≤x∧p.deck.ent=x.ent∧
   p.deck.support⊆x.support:=by
 obtain ⟨_,b⟩:=x.exists_budget
 obtain ⟨p,h,e,s, -⟩:=b.pack
 exact ⟨p,h,e,s⟩
theorem ent_dpi (y x:Deck F A) (b:Deck F B) (f:A →+B):
  (b+y.map f+x.map f).ent≤
   (b+y.map f).ent+((y+x).ent-y.ent)+y.defect:=by
 obtain ⟨p,h,e, -⟩:=y.pack
 let q:=p.deck
 calc
  _≤(b+q.map f+y.map f+x.map f).ent:=
   ent_mono (add_le_add_left (add_le_add_left (le_add_of_nonneg_right (nonneg _)) _) _)
  _≤(b+q.map f+y.map f).ent+((q+x).ent-q.ent):=by
   rw [add_right_comm b]
   exact p.deck_full.ent_dpi x _ f
  _≤(b+q.map f).ent+((q+y).ent-q.ent)+((q+x).ent-q.ent):=
   (add_le_add_left) (p.deck_full.ent_dpi y b f) _
  _≤_:=by
   rw [add_right_comm (b+q.map f).ent,show q.ent=y.ent from e]
   exact add_le_add (add_le_add
     (ent_mono (add_le_add_right (map_mono _ h) _))
     (sub_le_sub_right (ent_mono (add_le_add_left h _)) _))
    (sub_le_sub_right (ent_mono (add_le_add_left h _)) _)
theorem defect_map (x:Deck F A) (f:A →+B):
  (x.map f).defect≤2*x.defect:=by
 have h:=x.ent_dpi x 0 f
 rw [zero_add] at h
 unfold defect at*
 linarith
theorem ent_fusion (x:Deck F A) (b:Deck F B) (f g:A →+B):
  (b+(x.map f+x.map g)+x.map (f-g)).ent≤
   (b+(x.map f+x.map g)).ent+5*x.defect:=by
 have h:=(x.prod x).ent_dpi (x.map (antidiag A)) b (f.coprod g)
 rw [prod_coprod,map_map,coprod_antidiag,defect_prod] at h
 exact h.trans (by linarith [x.fusion_excess])
end Deck
end OAI.NumberTheory.RankCircuits.Flow
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Flow
variable {F:Flow} {I:Type} [Fintype I]
namespace Ctx
section Exchange
variable (c:I→F.Ctx) [DecidableEq I] (i:I)
private def exchIndexFn:(pi c).I⊕(c i).I→(pi c).I⊕(c i).I
 | .inl ⟨j,k⟩=>if h:j= i then .inr (h ▸ k) else .inl ⟨j,k⟩
 | .inr k=> .inl ⟨i,k⟩
private theorem exchIndex_inv:Function.Involutive (exchIndexFn c i):=by
 rintro (⟨j,k⟩ | k)
 · by_cases h:j= i
   · subst j;simp [exchIndexFn]
   · simp [exchIndexFn,h]
 · simp [exchIndexFn]
private def exchFn (p:(pi c).Ω×(c i).Ω):(pi c).Ω×(c i).Ω:=
 (Function.update p.1 i p.2,p.1 i)
private theorem exch_inv:Function.Involutive (exchFn c i):=by
 intro p
 simp [exchFn]
theorem exchange {A:Type} (s: ∀i,(c i).I→ℝ) (f:(pi c).Ω→A):
  Deck.mk ((pi c).prod (c i))
    (Sum.elim (fun k↦s k.1 k.2) (s i))
    (fun p↦f (Function.update p.1 i p.2))=
  Deck.mk (pi c) (fun k↦s k.1 k.2) f:=by
 let d:=(pi c).prod (c i)
 let t:d.I→ℝ:=Sum.elim (fun k↦s k.1 k.2) (s i)
 let a:=(exchIndex_inv c i).toPerm _
 let b:=(exch_inv c i).toPerm _
 have aligned k:
    d.desk k=d.desk (exchIndexFn c i k)∧t k= t (exchIndexFn c i k)∧
    ∀p,d.sym k p ≍ d.sym (exchIndexFn c i k) (b p):=by
  rcases k with (⟨j,k⟩ | k)
  · by_cases h:j= i
    · subst j
      rw [exchIndexFn,dite_eq_left rfl]
      exact ⟨rfl,rfl,fun _↦ .refl _⟩
    · rw [exchIndexFn,dite_eq_right h]
      refine ⟨rfl,rfl,fun p↦ ?_⟩
      change (c j).sym k (p.1 j) ≍ (c j).sym k (Function.update p.1 i p.2 j)
      rw [Function.update_of_ne h]
  · refine ⟨rfl,rfl,fun p↦ ?_⟩
    change (c i).sym k p.2 ≍ (c i).sym k (Function.update p.1 i p.2 i)
    rw [Function.update_self]
 refine Eq.trans ?_ (Deck.fst (pi c) (c i) (fun k↦s k.1 k.2) (s i) f)
 exact Deck.reindex d d a b (fun k↦(aligned k).1)
  (fun k p↦eq_of_heq ((cast_heq ..).trans ((aligned k).2.2 p)))
  (fun k↦(aligned k).2.1) (fun _↦rfl)
end Exchange
variable (c:I→F.Ctx) (s: ∀i,(c i).I→ℝ)
theorem deck_pi_sum {A:Type} [AddCommGroup A] (f: ∀i,(c i).Ω→A) (u:Finset I):
  Deck.mk (pi c) (fun k↦s k.1 k.2) (fun x↦ ∑i∈u,f i (x i))=
  ∑i∈u,Deck.mk (c i) (s i) (f i):=by
 classical
 induction u using Finset.induction_on with
 | empty=>simp [Deck.mk_const,Deck.zero_def]
 | insert i u hi ih=>
  rw [←exchange c i s,Finset.sum_insert hi,add_comm, ←ih,Deck.add_mk]
  congr 1
  funext p
  rw [Finset.sum_insert hi,Function.update_self,add_comm]
  exact congrArg (· +f i p.2) (Finset.sum_congr rfl fun j m↦
   congrArg (f j) (Function.update_of_ne (ne_of_mem_of_not_mem m hi) ..))
variable [Laws F] (v:Option F.V)
theorem Q_exchange [DecidableEq I] (i) (t:Test (F.ports v) (pi c).Ω):
  ((pi c).prod (c i)).Q v (Sum.elim (fun k↦s k.1 k.2) (s i))
   (t.pull (fun p↦Function.update p.1 i p.2))=
  (pi c).Q v (fun k↦s k.1 k.2) t:=by
 simpa only [Deck.rank_mk,Test.pull_id] using!
  congrArg (fun x↦Deck.rank x v t) (exchange c i s id)
theorem Q_pi (t: ∀i,Test (F.ports v) (c i).Ω) (u:Finset I):
  (pi c).Q v (fun k↦s k.1 k.2) (∑i∈u,(t i).pull (fun x↦x i))=
  ∑i∈u,(c i).Q v (s i) (t i):=by
 classical
 induction u using Finset.induction_on with
 | empty=>simp
 | insert i u hi ih=>
  rw [←Q_exchange c s v i,Finset.sum_insert hi,Finset.sum_insert hi, ←ih]
  conv=>rhs;rw [add_comm, ←Laws.prod]
  congr 1
  rw [Test.add_pull,add_comm,Test.sum_pull,Test.sum_pull,Test.pull_pull]
  congr 1
  · apply Finset.sum_congr rfl
    intro j m
    rw [Test.pull_pull,Test.pull_pull]
    exact congrArg _ (funext fun p↦Function.update_of_ne (ne_of_mem_of_not_mem m hi) ..)
  · simp [Function.comp_def]
end Ctx
namespace Test
variable {P:Ports} {A:I→Type}
def pi (t: ∀i,Test P (A i)):Test P (∀i,A i):=
 ∑i,(t i).pull (fun x↦x i)
theorem exact_pi_le {B:I→Type} (d) (f: ∀i,A i→B i):
  (exact d (fun x i↦f i (x i)):Test P _)≤ pi (fun i↦exact d (f i)):=
 exact_le.mpr (fun _ _ h↦funext fun i↦
  h.eq (f:=fun x↦f i (x i))
   (le_total (fun j↦(exact d (f j)).pull (fun x: ∀i,A i↦x j)) i))
theorem pi_le_exact {B:I→Type} (d) (f: ∀i,A i→B i):
  (pi (fun i↦exact d (f i)):Test P _)≤exact d (fun x i↦f i (x i)):=
 sum_le.mpr (fun i _↦exact_le.mpr (fun _ _ h↦congrFun (h.eq le_rfl) i))
end Test
namespace Deck
variable {A B:I→Type} [∀i,AddCommGroup (A i)] [∀i,AddCommGroup (B i)]
def pi (x: ∀i,Deck F (A i)):Deck F (∀i,A i):=by
 classical
 exact ∑i,(x i).map (.single A i)
theorem pi_eq [inst:DecidableEq I] (x: ∀i,Deck F (A i)):
  pi x= ∑i,(x i).map (.single A i):=by
 have e:=Subsingleton.elim (Classical.typeDecidableEq I) inst
 unfold pi
 rw [←e];rfl
variable (x: ∀i,Deck F (A i))
theorem pi_mk (c:I→F.Ctx) (s: ∀i,(c i).I→ℝ) (f: ∀i,(c i).Ω→A i):
  pi (fun i↦mk (c i) (s i) (f i))=
  mk (.pi c) (fun k↦s k.1 k.2) (fun w i↦f i (w i)):=by
 classical
 rw [pi_eq]
 simp only [map_mk]
 rw [←Ctx.deck_pi_sum]
 congr 1
 funext w
 exact Finset.univ_sum_single (fun i↦f i (w i))
theorem pi_mono {x y: ∀i,Deck F (A i)} (h: ∀i,x i≤y i):
  pi x≤ pi y:=by
 classical
 rw [pi_eq,pi_eq]
 exact Finset.sum_le_sum (fun i _↦map_mono _ (h i))
theorem pi_add (y: ∀i,Deck F (A i)):
  pi (fun i↦x i+y i)= pi x+pi y:=by
 classical
 simp only [pi_eq,add_map,Finset.sum_add_distrib]
theorem pi_nsmul (n:ℕ):
  pi (fun i↦n•x i)=n•pi x:=by
 classical
 simp only [pi_eq,nsmul_map,Finset.smul_sum]
@[simp] theorem retime_pi (h):
  (pi x).retime h= pi (fun i↦(x i).retime h):=by
 classical
 simp [pi_eq]
theorem budget_pi {x: ∀i,Deck F (A i)} {h:I→ℝ}
  (b: ∀i,(x i).Budget (h i)):
  (pi x).Budget (∑i,h i):=by
 classical
 rw [pi_eq]
 exact budget_sum (fun i _↦(b i).map _)
theorem fullAt_pi {x: ∀i,Deck F (A i)} {d}
  (h: ∀i,(x i).FullAt d):
  (pi x).FullAt d:=by
 choose c f inj eq using h
 rw [funext eq,pi_mk]
 refine ⟨_,_, ?_,rfl⟩
 exact fun _ _ e↦funext fun i↦inj i (congrFun e i)
theorem full_pi {x: ∀i,Deck F (A i)} (h: ∀i,(x i).Full):(pi x).Full:=by
 rw [Full,retime_pi]
 exact fullAt_pi h
@[simp] theorem map_eval (i:I):
   (pi x).map (Pi.evalAddMonoidHom A i)=x i:=by
 classical
 rw [pi_eq,sum_map,Finset.sum_eq_single i]
 · rw [map_map,show (Pi.evalAddMonoidHom A i).comp (.single A i)= .id _ by ext;simp,
     map_id]
 · intro j _ h
   rw [map_map,show (Pi.evalAddMonoidHom A i).comp (.single A j)=0 by
    ext;simp [h.symm],map_bot]
 · simp
theorem push_pi (f: ∀i,A i→B i):
  (pi x).push (fun p i↦f i (p i))= pi (fun i↦(x i).push (f i)):=by
 choose c s g eq using fun i↦(x i).exists_mk
 rw [←funext eq,pi_mk]
 simp only [push_mk,pi_mk]
 rfl
variable [Laws F]
theorem rank_pi (v) (t: ∀i,Test (F.ports v) (A i)):
  (pi x).rank v (.pi t)= ∑i,(x i).rank v (t i):=by
 choose c s f eq using fun i↦(x i).exists_mk
 rw [←funext eq,pi_mk]
 simp only [rank_mk,Test.pi,Test.sum_pull,Test.pull_pull]
 have h:=Ctx.Q_pi c s v (fun i↦(t i).pull (f i)) Finset.univ
 simp only [Test.pull_pull] at h
 exact h
theorem rank_pi_exact {C:I→Type} (v d) (f: ∀i,A i→C i):
  (pi x).rank v (.exact d (fun p i↦f i (p i)))=
   ∑i,(x i).rank v (.exact d (f i)):=by
 rw [←rank_pi]
 exact le_antisymm (rank_mono _ _ (Test.exact_pi_le ..))
  (rank_mono _ _ (Test.pi_le_exact ..))
@[simp] theorem ent_pi:(pi x).ent= ∑i,(x i).ent:=by
 rw [ent,retime_pi]
 exact rank_pi_exact (fun i↦(x i).retime (fun _↦0)) none 1 (fun _↦id)
@[simp] theorem defect_pi:(pi x).defect= ∑i,(x i).defect:=by
 unfold defect
 rw [←pi_add,ent_pi,ent_pi,Finset.sum_sub_distrib]
end Deck
namespace Deck
variable {A B:Type} [AddCommGroup A] [AddCommGroup B]
def block (x:Deck F A) (I:Type) [Fintype I]:Deck F (I→A):=
 pi (fun _↦x)
def rows (f:A →+B) (I:Type):(I→A) →+(I→B) where
 toFun p i:=f (p i)
 map_zero' :=funext fun _↦map_zero f
 map_add' _ _:=funext fun _↦map_add f _ _
theorem rows_injective {f:A →+B} (h:Function.Injective f) (I:Type):
  Function.Injective (rows f I):=
 fun _ _ e↦funext fun i↦h (congrFun e i)
variable (I) (x y:Deck F A)
theorem block_mono {x y:Deck F A} (h:x≤y):x.block I≤y.block I:=
 pi_mono (fun _↦h)
theorem Full.block {x:Deck F A} (h:x.Full):(x.block I).Full:=
 full_pi (fun _↦h)
theorem Budget.block {x:Deck F A} {h} (b:x.Budget h):
  (x.block I).Budget (Fintype.card I*h):=by
 simpa using! budget_pi (fun _:I↦b)
@[simp] theorem block_add:(x+y).block I=x.block I+y.block I:=
 pi_add ..
@[simp] theorem block_nsmul (n:ℕ):(n•x).block I=n•x.block I:=
 pi_nsmul ..
@[simp] theorem map_rows (f:A →+B):
  (x.block I).map (rows f I)=(x.map f).block I:=
 push_pi (fun _↦x) (fun _:I↦ ⇑f)
@[simp] theorem block_flip:x.flip.block I=(x.block I).flip:=
 (map_rows I x (-AddMonoidHom.id A)).symm
@[simp] theorem retime_block (g):
 (x.block I).retime g=(x.retime g).block I:=retime_pi ..
@[simp] theorem ent_block [Laws F]:
 (x.block I).ent= Fintype.card I*x.ent:=by simp [block]
@[simp] theorem defect_block [Laws F]:
 (x.block I).defect= Fintype.card I*x.defect:=by simp [block]
theorem rank_block_exact [Laws F] (v d) (f:A →+B):
  (x.block I).rank v (.exact d (rows f I))=
   Fintype.card I*x.rank v (.exact d f):=by
 simpa using! rank_pi_exact (fun _↦x) v d (fun _:I↦ ⇑f)
theorem block_prod_map (z:Deck F B):
   ∃f:((I→A)×(I→B)) →+(I→A×B),
    Function.Injective f∧
    ((x.block I).prod (z.block I)).map f=(x.prod z).block I:=by
 let f:=(rows (.inl A B) I).coprod (rows (.inr A B) I)
 refine ⟨f, ?_, ?_⟩
 · have eval p i:f p i=(p.1 i,p.2 i):=by simp [f,rows]
   intro p q h
   have k i:=congrFun h i
   simp only [eval,Prod.mk.injEq] at k
   exact Prod.ext (funext fun i↦(k i).1) (funext fun i↦(k i).2)
 · rw [prod_coprod,map_rows,map_rows,prod_eq,block_add]
theorem block_transpose (J:Type) [Fintype J]:
   ∃f:(I→J→A) →+(J→I→A),
    Function.Injective f∧
    ((x.block J).block I).map f=(x.block I).block J:=by
 classical
 let f:(I→J→A) →+(J→I→A):=⟨⟨fun p j i↦p i j,rfl⟩,fun _ _↦rfl⟩
 refine ⟨f, ?_, ?_⟩
 · exact fun _ _ h↦funext fun i↦funext fun j↦congrFun (congrFun h j) i
 · simp only [block,pi_eq,sum_map,map_map]
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl (fun j _↦Finset.sum_congr rfl (fun i _↦ ?_))
   apply x.map_congr
   intro a _
   funext j' i'
   change (Pi.single i (Pi.single j a):I→J→A) i' j'=
    (Pi.single j (Pi.single i a):J→I→A) j' i'
   by_cases hi:i'= i<;>by_cases hj:j'=j<;> simp [hi,hj]
end Deck
end OAI.NumberTheory.RankCircuits.Flow
end
end
end
