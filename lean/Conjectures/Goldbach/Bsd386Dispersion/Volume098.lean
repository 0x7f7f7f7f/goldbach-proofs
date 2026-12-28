import Conjectures.Goldbach.Bsd386Dispersion.Volume087
import Conjectures.Goldbach.Bsd386Dispersion.Volume090
import Conjectures.Goldbach.Bsd386Dispersion.Volume093
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry Filter
variable {R:Type} [CommRing R] {X:Sch R}
namespace Sch
def asSection (a:X.Func):(1:LineBundle X).Section where
 app x:=X.eval x a
 naturality:=by
  rintro _ _ _ _ _ _ x _ i h rfl
  exact (eval_map_apply i h x a).symm
lemma finite_coords (X:Sch R) [X.Aff] [LocallyOfFiniteType X.scheme.hom]:
  ∃ (n:ℕ) (a:Fin n → X.Func), ∀ {S:Type} [CommRing S] {f:R →+* S}
   (x y:X.pt f),(∀ i,X.eval x (a i)=X.eval y (a i)) → x=y:=by
 have:=(isIso_scheme_iff (X.ofPt X.gpt)).mpr X.univ_gpt
 have:IsOpenImmersion (X.probe X.gpt):=
  (prop_probe_iff (@IsOpenImmersion) _).mpr inferInstance
 let c:X.AffChart:=⟨X.Func,algebraMap R _,X.gpt,inferInstance⟩
 obtain ⟨n,a,h⟩:=exists_generates c.finiteType
 exact ⟨n,a,fun x y e => eval_injective (congrArg Subtype.val
  (show (⟨X.eval x,eval_over x⟩:(spec c.a).pt _)=⟨X.eval y,eval_over y⟩ from
   h.injective_evalCoords (funext e)))⟩
end Sch
namespace LineBundle
variable {L:LineBundle X}
lemma contains_basicOpen_coord {S:Type} [CommRing S] {f:R →+* S}
  (s:L.Section) (u:L.Total f):
  s.basicOpen.contains u.point ↔ IsUnit (u.coord s):=LineMod.Generates.iff_coord u.frame
namespace Section
variable [IsProper X.scheme.hom] (s:L.Section)
lemma eventually_extend_func (a:s.basicOpen.obj.Func):
  ∀ᶠ n:ℕ in atTop, ∃ t:(L^n).Section,
   ∀ {S:Type} [CommRing S] {f:R →+* S} (u:(L^n).Total f) (h:s.basicOpen.contains u.point),
    u.coord t=s.basicOpen.obj.eval ⟨u.point,h⟩ a*u.coord (s.pow n):=by
 filter_upwards [s.eventually_extend (M:=1) (Sch.asSection a)] with n hn
 obtain ⟨v,hv⟩:=hn
 refine ⟨(Iso.lid _).sections v,fun u h => ?_⟩
 have e:v.app u.point =
   LineMod.tmul (M:=1) (s.basicOpen.obj.eval ⟨_,h⟩ a) ((s.pow n).app u.point):=
  congrArg (fun t => t.app ⟨_,h⟩) hv
 erw [Total.coord,Iso.sections_app,e,Iso.lid_app,LineMod.lid_tmul,map_smul]
 rfl
lemma eventually_separate [s.basicOpen.obj.Aff]:
  ∀ᶠ n:ℕ in atTop, ∀ {S:Type} [CommRing S] {f:R →+* S}
   (u v:(L^n).Total f),s.basicOpen.contains u.point →
   (∀ t,u.coord t=v.coord t) → u.point=v.point:=by
 have:LocallyOfFiniteType s.basicOpen.obj.scheme.hom:=by
  rw [← Over.w s.basicOpen.ι.scheme]; infer_instance
 obtain ⟨r,a,ha⟩:=s.basicOpen.obj.finite_coords
 filter_upwards [eventually_all.mpr (fun i => s.eventually_extend_func (a i)),
  eventually_gt_atTop 0] with n hn hpos
 intro S _ f u v hu e
 have h:IsUnit (u.coord (s.pow n)):=by
  rwa [← contains_basicOpen_coord,s.basicOpen_pow_pos n hpos]
 have hv:s.basicOpen.contains v.point:=by
  rwa [← s.basicOpen_pow_pos n hpos,contains_basicOpen_coord, ← e]
 refine congrArg Subtype.val (ha ⟨_,hu⟩ ⟨_,hv⟩ (fun i => ?_))
 obtain ⟨t,ht⟩:=hn i
 exact h.mul_left_inj.mp (by rw [← ht,e,e,ht v hv])
end Section
def AffineCover (L:LineBundle X):Prop:=
 ∀ p:X.scheme.left, ∃ s:L.Section,p∈s.basicOpen.opens∧s.basicOpen.obj.Aff
lemma AffineCover.eventually_veryAmple [IsProper X.scheme.hom] (h:L.AffineCover):
  ∀ᶠ n:ℕ in atTop,(L^n).IsVeryAmpleClosed:=by
 choose s hs hA using h
 have hg:Generated s:=(generated_iff_cover (L:=L) (s:=s)).mpr (fun p => ⟨p,hs p⟩)
 obtain ⟨I,hI⟩:=hg.exists_finite
 filter_upwards [eventually_all.mpr (fun i:I => (s i).eventually_separate),
  eventually_gt_atTop 0] with n hn hpos
 refine isVeryAmpleClosed_iff.mpr ⟨generated_iff_cover.mpr (fun p => ?_),fun u v e => ?_⟩
 · refine ⟨(s p).pow n,?_⟩
   rw [id_eq,Section.basicOpen_pow_pos _ n hpos]
   exact hs p
 · obtain ⟨i,hi⟩:=generated_iff_cover.mp hI (X.support u.point)
   exact hn i _ _ ((Sch.OpenSub.contains_local ..).mpr hi) e
lemma AffineCover.ample [IsProper X.scheme.hom] (h:L.AffineCover):
  L.IsAmpleClosed:=((eventually_gt_atTop 0).and h.eventually_veryAmple).exists
end LineBundle
variable {K:Type} [Field K]
namespace AV
variable (A:AV K)
lemma integral_space:AlgebraicGeometry.IsIntegral A.scheme.left:=
 GeometricallyIntegral.isIntegral_of_isLocallyNoetherian A.scheme.hom
end AV
section
open CurveBSD.BSD.Common.AV
variable (A:AV K)
lemma GS.neg_isIso (G:GS K):IsIso (-𝟙 G):=
 ⟨⟨-𝟙 G,by simp,by simp⟩⟩
end
namespace AV
variable (A:AV K)
lemma exists_translate_pair [IsAlgClosed K] (p:A.scheme.left)
  (U:A.scheme.left.Opens) (hu:(U:Set A.scheme.left).Nonempty):
  ∃ a:A.pts K,(A.translate a).scheme.left p∈U ∧
   (A.translate (-a)).scheme.left p∈U:=by
 have:=A.integral_space
 obtain ⟨x,hx⟩:=A.space.exists_support_specializes p
 let V:=(A.translate x).scheme.left ⁻¹ᵁ U
 let i:=(-𝟙 A.toGS)
 have:IsIso i.scheme.left:=(GS.isIso_scheme_iff _).mpr (GS.neg_isIso _)
 have hv:(V:Set A.scheme.left).Nonempty:=
  hu.preimage (A.translate x).scheme.left.surjective
 obtain ⟨a,ha,ha'⟩:=DenseRange.exists_mem_open (Sch.dense_support (X:=A.space))
  (V.isOpen.inter (i.scheme.left ⁻¹ᵁ V).isOpen)
  (nonempty_preirreducible_inter V.isOpen (i.scheme.left ⁻¹ᵁ V).isOpen hv (hv.preimage i.scheme.left.surjective))
 have aux (b:A.pts K) (hb:A.space.support b∈V):
   (A.translate b).scheme.left p∈U:=by
  apply (hx.map (A.translate b).scheme.left.continuous).mem_open U.isOpen
  rw [GS.translate_scheme,add_comm,← GS.translate_scheme]
  exact hb
 refine ⟨a,aux a ha,aux _ ?_⟩
 change A.pts K at a
 rw [show A.space.support (-a)=i.scheme.left (A.space.support a) from Sch.support_app i.space a]
 exact ha'
open LineBundle
lemma ample_ac [IsAlgClosed K] {L:LineBundle A.space} (s:L.Section)
  (hs:(s.basicOpen.opens:Set A.scheme.left).Nonempty) (hA:s.basicOpen.obj.Aff)
  (h:A.Cubical L.cl):L.IsAmpleClosed:=by
 suffices (L*L).AffineCover by
  refine IsAmpleClosed.of_pow 2 (by decide) (this.ample.of_cl_eq ?_)
  simp [two_smul]
 have haff:=s.basicOpen.isAffineOpen_opens.mpr hA.scheme
 intro p
 obtain ⟨a,ha,hb⟩:=A.exists_translate_pair p _ hs
 let f:=A.translate a
 let g:=A.translate (-a)
 obtain ⟨e⟩:Nonempty ((L.pull f*L.pull g).Iso (L*L)):=
  cl_eq.mp (h.translate_add_neg a)
 let t:=e.sections ((s.pull f).mul (s.pull g))
 have eq:t.basicOpen.opens=f.scheme.left ⁻¹ᵁ s.basicOpen.opens ⊓
   g.scheme.left ⁻¹ᵁ s.basicOpen.opens:=by
  simp only [t,Section.basicOpen_sections,Section.basicOpen_mul,Section.basicOpen_pull,
   Sch.OpenSub.opens_inf,Sch.OpenSub.opens_pull]
 refine ⟨t,by rw [eq]; exact ⟨ha,hb⟩,⟨t.basicOpen.isAffineOpen_opens.mp ?_⟩⟩
 have:IsSeparated (Limits.terminal.from A.scheme.left):=by
  rw [← Limits.terminal.comp_from A.scheme.hom]
  infer_instance
 rw [eq]
 exact (haff.preimage _).inf (haff.preimage _)
lemma projective_saw (h:A.space.SeeSaw):
  ∃ L:LineBundle A.space,L.IsVeryAmpleClosed:=by
 let x:A.pts K:=0
 obtain ⟨L,s,hs,ha⟩:=h.divisorial (A.space.support x)
 suffices L.IsAmpleClosed by
  obtain ⟨_,_,hv⟩:=this
  exact ⟨_,hv⟩
 let f:=algebraMap K (AlgebraicClosure K)
 apply IsAmpleClosed.of_bc f
 refine (A.bc f).ample_ac (s.bc f) ?_ ?_ ((A.cubical_saw h L.cl).bc f)
 · have hx:=(s.basicOpen.contains_local x).mpr hs
   let y:(A.space.bc f).pts _:=A.space.map f rfl x
   exact ⟨_,((s.bc f).basicOpen.contains_local y).mp (s.basicOpen.contains_map hx f rfl)⟩
 · change (s.basicOpen.bc f).obj.Aff
   rw [Sch.OpenSub.obj_bc]
   infer_instance
end AV
namespace LineBundle
end LineBundle
namespace Biext
open GS Var
variable {G H:GS R}
lemma diagonal_id (P:Biext G G):
  (P.diagonal (𝟙 _)).cl=pairCls (gen G) (gen G) P.line.cl:=rfl
end Biext
namespace AV
open LineBundle
variable {A:AV K} {L:LineBundle A.space}
lemma ample_symmetrization (h:L.IsAmpleClosed):
  (L*L.pull (-𝟙 A.toGS).space).IsAmpleClosed:=by
 have:IsIso (-𝟙 A.toGS).space:=(Sch.isIso_scheme_iff _).mp
  ((GS.isIso_scheme_iff _).mpr (GS.neg_isIso _))
 exact h.mul (h.pull_iso _)
lemma ample_cross_diagonal (h:L.IsAmpleClosed) (hc:A.Cubical L.cl)
  {P:Biext A.toGS A.toGS} (hp:P.line.cl=A.crossCls L.cl):
  (P.diagonal (𝟙 _)).IsAmpleClosed:=
 (ample_symmetrization h).of_cl_eq (by rw [Biext.diagonal_id,hp,hc.diagonal_cross]; rfl)
lemma exists_biext_ample_saw (hs:A.space.SeeSaw):
  ∃ P:Biext A.toGS A.toGS,(P.diagonal (𝟙 _)).IsAmpleClosed:=by
 obtain ⟨L,h⟩:=A.projective_saw hs
 have hc:=A.cubical_saw hs L.cl
 obtain ⟨P,hp⟩:=(Biext.exists_iff _).mpr hc.biPrimitive
 exact ⟨P,ample_cross_diagonal h.isAmpleClosed hc hp⟩
end AV
namespace AV
variable (A:AV K)
lemma seeSaw:A.space.SeeSaw:=
 have:=A.integral_space
 ⟨inferInstance,inferInstance,A.space.onlyScalars_of_point (0:A.pts K),
  Sch.divisorial_of_smooth,fun L => L.sections_finite_proper⟩
end AV
end CurveBSD.BSD.Common
end
section
namespace CurveBSD.BSD.H2
open CAT
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
  [Zero X] [Based X] [CAT0 X] [IsCone X]
variable {Y:Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y]
  [Zero Y] [Based Y] [CAT0 Y] [CompleteSpace Y] (R:Solar X Y)
namespace Solar
section
variable {x x':X} {y y':Y}
section
omit [Based X] [Based Y]
lemma J_diff_mono (hx:x≤x') (hy:y≤y'):
  R.J x' y-R.J x y≤R.J x' y'-R.J x y':=by
 rw [sub_le_iff_le_add]
 apply R.J_le _ _ (dist 0 y^2/2+dist 0 y'^2/2)
 intro t ht
 have h:=dist_sq_sort (R (scale t x)) (R (scale t x')) y' y
 have m:=R.monotone (scale_mono t hx)
 rw [inf_eq_left.mpr m,inf_eq_right.mpr hy,sup_eq_right.mpr m,sup_eq_left.mpr hy] at h
 have e:=R.J_le_pair ht x y'
 have a:=R.pair_le_J ht x y
 have b:=R.pair_le_J ht x' y'
 simp only [pair] at e a b ⊢
 linarith only [e,a,b,h]
lemma J_mono_right (hx:0≤x) (hy:y≤y'):R.J x y≤R.J x y':=by
 simpa using R.J_diff_mono hx hy
end
theorem J_incr_right {b : ℝ} (hx : x ≤ shift b 0) (hy : y ≤ y') :
  R.J x y'-R.J x y≤b*(vol y'-vol y):=by
 have h:=R.J_diff_mono hx hy
 simp [J_shift_left] at h
 linarith
lemma J_ind_of_le {H:ℝ} (hx:IsInd x) (hH:0≤H)
  (hy:0≤y) (hy':y≤R (scale H x)):
  R.J x y=vol y:=by
 apply le_antisymm
 · simpa using R.J_incr_right hx.le hy
 · have k:=R.J_incr_right hx.le hy'
   have p:=R.pair_le_map x (scale H x)
   rw [pair_scale_right hH,pair_self,hx.dist_sq] at p
   rw [vol_map,vol_scale hH] at k
   linarith
end
end Solar
variable [CompleteSpace X] [Tight X]
lemma IsInd.scale_clip {x:X} (hx:IsInd x)
  {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
  scale t x⊓shift s 0=scale s x:=by
 rcases hs.eq_or_lt with rfl|hs
 · simp [scale_nonneg t hx.nonneg]
 have ht:=hs.trans_le hst
 let u:Inds X:=⟨x,hx⟩
 change scale t u.val⊓shift s 0=scale s u.val
 apply score_injective
 apply P2.Score.ext
 intro a
 rw [score_inf,score_scalar,P2.Score.level_inf,P2.Score.level_const,level_score,level_score,
  threshold_scale _ ht,threshold_scale _ hs,threshold_ind,threshold_ind]
 simp only [div_le_iff₀ ht,div_le_iff₀ hs,
  zero_mul,one_mul]
 by_cases h : a ≤ s
 · simp [h,h.trans hst]
 · have e:=hs.trans (not_le.mp h)
   simp [h,e.not_ge]
namespace Solar
variable {x:X} {z:Y}
omit [Based Y] in
lemma J_clip {H:ℝ} (hx:IsInd x) (hH:0≤H)
  (hz : z ≤ shift H 0) :
  R.J x (R (scale H x)⊓z)=R.J x z:=by
 let c:=R (scale H x)⊓z
 refine le_antisymm (R.J_mono_right hx.nonneg inf_le_right) ?_
 apply R.J_le _ _ (dist 0 z^2/2)
 intro t ht
 have hd:dist (R (scale t x)) c≤dist (R (scale t x)) z:=by
  rcases le_total t H with h|h
  · have k:=R.monotone (scale_mono_nonneg hx.nonneg h)
    simpa [c,k] using dist_inf_left_le (R (scale H x)) (R (scale t x)) z
  · have e:c=R (scale t x)⊓z:=by
     unfold c
     rw [← hx.scale_clip hH h,R.map_inf_const,inf_assoc,inf_eq_right.mpr hz]
    rw [e]
    exact dist_inf_self_le ..
 change _≤t*R.J x c+_
 have k:=R.pair_le_J ht x c
 simp only [pair] at k ⊢
 linarith only [k,pow_le_pow_left₀ dist_nonneg hd 2]
lemma J_ind {H:ℝ} (hx:IsInd x) (hH:0≤H)
  (hz : 0 ≤ z) (hz' : z ≤ shift H 0) :
  R.J x z=vol (R (scale H x)⊓z):=by
 rw [← R.J_clip hx hH hz']
 refine R.J_ind_of_le hx hH (le_inf ?_ hz) inf_le_left
 simpa using R.monotone (scale_nonneg H hx.nonneg)
end CurveBSD.BSD.H2.Solar
end
section
namespace CurveBSD.BSD.H2
open CAT
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
  [Zero X] [Based X] [CAT0 X] [IsCone X]
section
omit [Based X]
lemma Near.plus_sort {x y:X} (h:Near x y):
  plus (x⊓y) (x⊔y)=plus x y:=by
 rw [plus,plus]
 congr 1
 symm
 apply dist_eq_zero.mp
 have a:=dist_mid_sq_le (mid x y) (x⊓y) (x⊔y)
 have b:=dist_sq_sort (mid x y) (mid x y) x y
 rw [dist_comm (x⊓y) (x⊔y),h.dist_sup_inf] at a
 rw [inf_idem,sup_idem,dist_comm (mid x y) x,dist_mid_left,dist_mid_right] at b
 nlinarith only [a,b]
lemma pair_lamp [Tight X] (x y:X):
  pair (x⊓0) y+pair (x⊔0) y=pair x y:=by
 apply le_antisymm
 · have h:=pair_plus y (x⊓0) (x⊔0)
   rw [(near x 0).plus_sort,plus_zero_right] at h
   simpa only [pair_comm y] using h
 · simpa using pair_supermod x 0 y
end
variable [Tight X] [CompleteSpace X]
namespace IsExpense
variable {g:X → WithTop ℝ} {slope:ℝ}
lemma lamp (H:IsExpense g slope) (x:X):
  g (x⊓0)+g (x⊔0)=g x:=by
 apply le_antisymm
 · simpa [H.zero] using H.submod x 0
 · simpa only [(near x 0).plus_sort,plus_zero_right] using H.subadd (x⊓0) (x⊔0)
def Contact (g:X → WithTop ℝ) (x:X):Prop:=
 g x = ↑(-pair x (prox g):ℝ)
lemma contact_prox (H:IsExpense g slope):Contact g (prox g):=by
 rw [Contact,pair_self]
 exact H.cone.prox_cost
lemma contact_shift (H:IsExpense g slope) {x:X} (hx:Contact g x) (t:ℝ):
  Contact g (shift t x):=by
 rw [Contact,H.map_shift,hx,pair_shift_left,H.vol_prox,←WithTop.coe_add]
 ring_nf
omit [Loose X] [Based X] [Tight X] [CompleteSpace X] in
lemma contact_scale (H:IsExpense g slope) {x:X} (hx:Contact g x)
  {t:ℝ} (ht:0≤t):Contact g (scale t x):=by
 rw [Contact,H.map_scale ht,hx,pair_scale_left ht,Cost.nn_smul_coe ht,mul_neg]
lemma contact_lamp (H:IsExpense g slope) {x:X} (hx:Contact g x):
  Contact g (x⊓0)∧Contact g (x⊔0):=by
 have a:=H.cone.support (x⊓0)
 have b:=H.cone.support (x⊔0)
 have e:g (x⊓0)+g (x⊔0) = ↑(-pair (x⊓0) (prox g):ℝ) +
   ↑(-pair (x⊔0) (prox g):ℝ):=by
  rw [H.lamp,hx,←WithTop.coe_add,←neg_add,pair_lamp]
 exact ⟨le_antisymm ((WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp
   ((add_le_add le_rfl b).trans_eq e)) a,
  le_antisymm ((WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp
   ((add_le_add a le_rfl).trans_eq e)) b⟩
lemma contact_closed (H:IsExpense g slope):IsClosed {x | Contact g x}:=by
 have k:Continuous (fun x:X => (x,(↑(-pair x (prox g):ℝ):WithTop ℝ))):=
  continuous_id.prodMk (WithTop.continuous_coe.comp (Continuous.catPair (f:=fun x:X => x) (g:=fun _ => (prox g)) continuous_id continuous_const).neg)
 have e:{x | Contact g x}={x | g x ≤ ↑(-pair x (prox g):ℝ)}:=by
  ext x
  exact ⟨fun (h:_=_) => h.le,fun h => le_antisymm h (H.cone.support x)⟩
 rw [e]
 exact H.lsc.isClosed_epigraph.preimage k
lemma contact_threshold (H:IsExpense g slope) {x:X} (hx:Contact g x) (t:ℝ):
  Contact g (threshold t x).val:=by
 refine H.contact_closed.mem_of_tendsto (tendsto_ramp t x) ?_
 filter_upwards [Filter.eventually_ge_atTop 0] with n hn
 rw [ramp, ← shift_inf]
 exact (H.contact_lamp (H.contact_shift
  (H.contact_lamp (H.contact_scale (H.contact_shift hx _) hn)).1 _)).2
lemma support_ind (H:IsExpense g slope) (t:ℝ):
  g (threshold t (prox g)).val = ↑(-pair (threshold t (prox g)).val (prox g):ℝ):=
 H.contact_threshold H.contact_prox t
lemma opt_ind (H:IsExpense g slope) (t:ℝ) (x:X) (hx:IsInd x):
  let y:=(threshold t (prox g)).val
  g y + ↑(t*vol y:ℝ)≤g x + ↑(t*vol x:ℝ):=by
 dsimp only
 rw [H.support_ind]
 refine le_trans ?_ (add_le_add (H.cone.support x) le_rfl)
 have k:=P2.Score.deg_shift_max (score_l1 (prox g)) t ⟨x,hx⟩
 rw [deg_score,level_score,deg_score,Inds.size_eq_vol,Inds.size_eq_vol] at k
 rw [←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_le_coe,pair_comm _ (prox g),pair_comm x]
 linarith only [k]
end CurveBSD.BSD.H2.IsExpense
end
noncomputable section
open Filter
namespace CurveBSD.BSD.H2
open CAT Filter Filter Topology Set
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
  [Zero X] [Based X] [CAT0 X] [IsCone X] [CompleteSpace X]
open SharedCat in
lemma tendsto_threshold_of_size {ι:Type*} {l:Filter ι}
  {f:ι → X} {x:X} {u:ι → ℝ} {t:ℝ}
  (hf:Tendsto f l (𝓝 x)) (hu:Tendsto u l (𝓝 t))
  (hs:Tendsto (fun i => size (threshold (u i) (f i))) l (𝓝 (size (threshold t x)))):
  Tendsto (fun i => threshold (u i) (f i)) l (𝓝 (threshold t x)):=by
 let v i:=threshold (u i) (f i)
 let z:=threshold t x
 have hj:Tendsto (fun i => size (v i⊔z)) l (𝓝 (size z)):=by
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le (size_mono le_sup_right),?_⟩
  intro b hb
  have h:Tendsto (fun n => vol (ramp n t x)) atTop (𝓝 (size z)):=
   continuous_vol.continuousAt.tendsto.comp (tendsto_ramp t x)
  obtain ⟨n,hn⟩:=(h.eventually_lt_const hb).exists
  have hc:Continuous (fun p:X×ℝ => ramp n p.2 p.1):=by
   have a:Continuous (fun p:X×ℝ => shift (-p.2) p.1):=
    CurveBSD.Continuous.h2Shift continuous_fst continuous_snd.neg
   have b:=CurveBSD.Continuous.catScale (continuous_const (y:=n)) a
   exact ((CurveBSD.Continuous.h2Shift b continuous_const).inf continuous_const).sup continuous_const
  have k:Tendsto (fun i => vol (ramp n (u i) (f i)⊔ramp n t x)) l
    (𝓝 (vol (ramp n t x))):=by
   apply continuous_vol.continuousAt.tendsto.comp
   simpa using (hc.continuousAt.tendsto.comp (hf.prodMk_nhds hu)).sup_nhds
    (tendsto_const_nhds (x:=ramp n t x))
  filter_upwards [k.eventually_lt_const hn] with i hi
  exact (vol_mono (sup_le_sup (threshold_le_ramp ..) (threshold_le_ramp ..))).trans_lt hi
 rw [tendsto_iff_dist_tendsto_zero]
 have hk:Tendsto (fun i => size (v i⊔z)-size (v i)+(size (v i⊔z)-size z))
   l (𝓝 0):=by
  change Tendsto (fun i => size (v i)) l (𝓝 (size z)) at hs
  simpa using (hj.sub hs).add (hj.sub_const (size z))
 refine hk.congr' (.of_forall fun i => ?_)
 change _=dist (v i) z
 rw [LengthLattice.dist_eq]
 linarith [size_inf_add_size_sup (v i) z]
namespace IsExpense
variable [Tight X] {g:X → WithTop ℝ} {slope:ℝ}
def bid (g:X → WithTop ℝ) (z x:X):WithTop ℝ:=
 g x + ↑(-pair x z:ℝ)
def reply (g:X → WithTop ℝ) (z:X):X:=
 prox (bid g z)
lemma support_bid (H:IsExpense g slope) (z x:X):
  ↑(pair x z-pair x (reply g z):ℝ)≤g x:=by
 rw [← WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a := -pair x z)),
  ← WithTop.coe_add,show _-_ + -pair x z = -pair x (reply g z) by ring]
 exact (H.sub_pair z).cone.support x
omit [Lattice X] [Shifted X] [Loose X] [Based X] [CompleteSpace X] [Tight X] [CAT0 X] [IsCone X] in
private lemma contact_bid {z x:X} (hx:Contact (bid g z) x):
  g x = ↑(pair x z-pair x (reply g z):ℝ):=by
 have h:=congrArg (fun a:WithTop ℝ => a + ↑(pair x z)) hx
 dsimp only [bid] at h
 rw [add_assoc,←WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,add_zero,←WithTop.coe_add] at h
 rw [sub_eq_neg_add]
 exact h
variable (g)
def radius (x:X) (n:ℝ):ℝ:=dist 0 (reply g (scale n x))
def radial (x:X) (n:ℝ):X:=
 scale (radius g x n)⁻¹ (reply g (scale n x))
variable {g} {x:X} {n:ℝ}
omit [Lattice X] [Shifted X] [Loose X] [Based X] [CompleteSpace X] [Tight X] in
private lemma norm_radial (hr:0<radius g x n):dist 0 (radial g x n)=1:=by
 rw [radial,dist_zero_scale (by positivity)]
 exact inv_mul_cancel₀ hr.ne'
omit [Lattice X] [Shifted X] [Loose X] [Based X] [CompleteSpace X] [Tight X] in
private lemma eq_radial (hr:0<radius g x n):
  reply g (scale n x)=scale (radius g x n) (radial g x n):=by
 rw [radial,scale_scale hr.le (by positivity),mul_inv_cancel₀ hr.ne',scale_one]
private lemma contact_radial (H:IsExpense g slope) (hr:0<radius g x n):
  Contact (bid g (scale n x)) (radial g x n):=
 let G:=H.sub_pair (scale n x)
 G.contact_scale G.contact_prox (inv_nonneg.mpr hr.le)
private lemma radial_cost (H:IsExpense g slope) (hx:dist 0 x=1)
  (hn:0≤n) (hr:0<radius g x n):
  g (radial g x n) =
   ↑((n-radius g x n)-n/2*dist (radial g x n) x^2:ℝ):=by
 rw [contact_bid (H.contact_radial hr),pair_scale_right hn,eq_radial hr,
  pair_scale_right hr.le,pair_self,pair,hx,norm_radial hr]
 ring_nf
lemma deficit_le (H:IsExpense g slope) (hx:dist 0 x=1) (hn:0≤n):
  ↑(n-radius g x n:ℝ)≤g x:=by
 refine le_trans ?_ (H.support_bid (scale n x) x)
 rw [WithTop.coe_le_coe,pair_scale_right hn,pair_self,hx,radius,one_pow,mul_one]
 exact sub_le_sub le_rfl (by
  simpa [hx] using (le_abs_self _).trans (pair_abs x (reply g (scale n x))))
variable {c:ℝ}
omit [Lattice X] [Shifted X] [Loose X] [Based X] [CompleteSpace X] [Tight X] in
private lemma radius_pos
  (hc : ∀ᶠ n in atTop,n-radius g x n≤c):
  ∀ᶠ n in atTop,0<radius g x n:=by
 filter_upwards [hc,eventually_gt_atTop c] with n hn hp
 linarith
lemma tendsto_radial (H:IsExpense g slope) (hx:dist 0 x=1)
  (hc : ∀ᶠ n in atTop,n-radius g x n≤c):
  Tendsto (radial g x) atTop (𝓝 x):=by
 obtain ⟨C,_,hC⟩:=H.cone.minorant
 rw [Metric.tendsto_nhds]
 intro ε hε
 filter_upwards [radius_pos hc,hc,eventually_ge_atTop 0,
  eventually_gt_atTop (2*(C+c)/ε^2)] with n hr hb hn hk
 have b:=hC (radial g x n)
 rw [H.radial_cost hx hn hr,norm_radial hr,WithTop.coe_le_coe] at b
 rw [div_lt_iff₀ (by positivity)] at hk
 by_contra! h
 have w:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2) hn
 linarith only [w,b,hb,hk]
lemma le_iff_deficit (H:IsExpense g slope) (hx:dist 0 x=1):
  g x ≤ ↑c ↔ ∀ᶠ n in atTop,n-radius g x n≤c:=by
 constructor
 · intro h
   filter_upwards [eventually_ge_atTop 0] with n hn
   exact WithTop.coe_le_coe.mp ((H.deficit_le hx hn).trans h)
 · intro hc
   refine H.lsc.isClosed_preimage (↑c) |>.mem_of_tendsto (H.tendsto_radial hx hc) ?_
   filter_upwards [hc,radius_pos hc,eventually_ge_atTop 0] with n hn hr hp
   change g _≤_
   rw [H.radial_cost hx hp hr,WithTop.coe_le_coe]
   exact (sub_le_self _ (by positivity)).trans hn
end IsExpense
variable [Tight X]
open MeasureTheory
lemma pair_threshold (x:X) (t:ℝ):
  pair (threshold t x).val x = ∫ z in Ici t,z ∂disp 0 x:=by
 rw [CAT.pair_comm, ← deg_score, ← level_score,P2.Score.deg,P2.Score.trace,
  P2.Score.law_restrict_own,law_score]
lemma pair_threshold_le {x y:X} (e:disp 0 x=disp 0 y) (t:ℝ):
  pair (threshold t x).val y ≤ ∫ z in Ici t,z ∂disp 0 y:=by
 have h:=P2.Score.deg_shift_max (score_l1 y) t (threshold t x)
 rw [deg_score,level_score,deg_score,size_threshold,size_threshold,e] at h
 rw [← pair_threshold,CAT.pair_comm _ y,CAT.pair_comm (threshold t y).val]
 exact (sub_le_sub_iff_right _).mp h
namespace IsExpense
variable {g:X → WithTop ℝ} {slope:ℝ} {x:X} {n t a:ℝ}
private lemma radial_cut_lower (H:IsExpense g slope) (hn:0≤n)
  (law:0<radius g x n → disp 0 (radial g x n)=disp 0 x)
  (moment:(∫ z in Ici t,z ∂disp 0 x)=a):
  ↑(a*(n-radius g x n):ℝ)≤g (threshold t x).val:=by
 refine le_trans ?_ (H.support_bid (scale n x) _)
 rw [pair_scale_right hn,pair_threshold,moment,WithTop.coe_le_coe]
 have hr:0≤radius g x n:=dist_nonneg
 rcases hr.eq_or_lt with e | hr
 · rw [← e,show reply g (scale n x)=0 from (dist_eq_zero.mp e.symm).symm]
   simp [mul_comm]
 rw [eq_radial hr,pair_scale_right hr.le]
 have h:=pair_threshold_le (law hr).symm t
 rw [law hr,moment] at h
 linarith only [mul_le_mul_of_nonneg_left h hr.le]
private lemma radial_cut_upper (H:IsExpense g slope) (hn:0≤n)
  (hr:0<radius g x n) (law:disp 0 (radial g x n)=disp 0 x)
  (moment:(∫ z in Ici t,z ∂disp 0 x)=a):
  g (threshold t (radial g x n)).val ≤ ↑(a*(n-radius g x n):ℝ):=by
 have hc:=(H.sub_pair (scale n x)).contact_threshold (H.contact_radial hr) t
 rw [contact_bid hc,WithTop.coe_le_coe,pair_scale_right hn,eq_radial hr,
  pair_scale_right hr.le,pair_threshold,law,moment]
 have h:=pair_threshold_le law t
 rw [moment] at h
 linarith only [mul_le_mul_of_nonneg_left h hn]
lemma shape (H:IsExpense g slope) (hx:dist 0 x=1)
  (law : ∀ᶠ n in atTop,0<radius g x n → disp 0 (radial g x n)=disp 0 x)
  (moment:(∫ z in Ici t,z ∂disp 0 x)=a) (ha:0<a):
  g (threshold t x).val=a.toNNReal•g x:=by
 have iff (c:ℝ):g (threshold t x).val ≤ ↑(a*c:ℝ) ↔ g x ≤ ↑c:=by
  rw [H.le_iff_deficit hx]
  constructor
  · intro h
    filter_upwards [eventually_ge_atTop 0,law] with n hn l
    exact le_of_mul_le_mul_left
     (WithTop.coe_le_coe.mp ((H.radial_cut_lower hn l moment).trans h)) ha
  · intro hc
    have hr:=radius_pos hc
    have ht:=H.tendsto_radial hx hc
    have hu:Tendsto (fun n => threshold t (radial g x n)) atTop (𝓝 (threshold t x)):=by
     apply tendsto_threshold_of_size ht tendsto_const_nhds
     refine tendsto_const_nhds.congr' ?_
     filter_upwards [hr,law] with n r l
     rw [size_threshold,size_threshold,l r]
    refine H.lsc.isClosed_preimage _ |>.mem_of_tendsto (Inds.tendsto_iff.mp hu) ?_
    filter_upwards [hc,hr,law,eventually_ge_atTop 0] with n h r l hn
    exact (H.radial_cut_upper hn r (l r) moment).trans
     (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left h ha.le))
 have e (b:ℝ):g (threshold t x).val ≤ ↑b ↔ a.toNNReal•g x ≤ ↑b:=by
  rw [← mul_div_cancel₀ b ha.ne',iff, ← Cost.nn_smul_coe ha.le,
   Cost.smul_le_iff (Real.toNNReal_pos.mpr ha).ne']
 exact le_antisymm (Cost.upper (fun b h => (e b).mpr h.le))
  (Cost.upper (fun b h => (e b).mp h.le))
end CurveBSD.BSD.H2.IsExpense
end
section
open Filter
namespace CurveBSD.BSD.H2
open CAT ProbabilityTheory MeasureTheory Set
lemma gaussian_tail_first (t:ℝ):
  (∫ x in Ici t,x ∂gaussianReal 0 1)=gaussianPDFReal 0 1 t:=by
 let f:=gaussianPDFReal 0 1
 let c:=(Real.sqrt (2*Real.pi))⁻¹
 have e:f=fun x => c*Real.exp (-(1/2)*x^2):=by
  funext x
  simp only [f,c,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  ring_nf
 have der (x:ℝ):HasDerivAt (-f) (f x*x) x:=by
  rw [e]
  have h:=((((hasDerivAt_id' x).pow 2).const_mul (-(1/2))).exp.const_mul c).neg
  convert! h using 1
  norm_num
  ring
 have int:IntegrableOn (fun x => f x*x) (Ioi t):=by
  rw [e]
  refine Integrable.integrableOn ?_
  convert (integrable_mul_exp_neg_mul_sq (by norm_num:(0:ℝ)<1/2)).const_mul c using 1
  funext; ring
 calc
  _ = ∫ x in Ici t,f x*x:=by
   rw [← integral_indicator measurableSet_Ici,integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator measurableSet_Ici]
   refine integral_congr_ae (.of_forall fun x => ?_)
   simp [indicator,f]
  _=_:=by
   rw [integral_Ici_eq_integral_Ioi,integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0)
    (fun x _ => der x) int]
   · simp [f]
   · exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => der x) int
      (integrable_gaussianPDFReal 0 1).neg.integrableOn
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
  [Zero X] [Based X] [CAT0 X] [IsCone X]
lemma gaussian_normalize {x:X} {σ:ℝ} (hσ:0<σ)
  (law:disp 0 x=gaussianReal 0 (σ^2).toNNReal):
  disp 0 (scale σ⁻¹ x)=gaussianReal 0 1:=by
 rw [disp_scale_right (by positivity),law,gaussianReal_map_const_mul,mul_zero]
 congr 1
 ext
 simp [Real.coe_toNNReal _ (sq_nonneg σ),hσ.ne']
variable [CompleteSpace X] [Tight X]
namespace IsExpense
open Filter Filter
variable {g:X → WithTop ℝ} {slope:ℝ}
lemma gaussian_threshold (H:IsExpense g slope) (x:X) (σ:ℝ)
  (hσ:0<σ) (hx:dist 0 x=σ)
  (law:disp 0 x=gaussianReal 0 (σ^2).toNNReal)
  (law_reply : ∀ a:ℝ,0≤a →
   let p:=reply g (scale a x)
   disp 0 p=gaussianReal 0 (dist 0 p^2).toNNReal)
  (t:ℝ):
  g (threshold t x).val=(gaussianPDFReal 0 1 (t/σ)/σ).toNNReal•g x:=by
 have hp:=gaussianPDFReal_pos 0 1 (t/σ) one_ne_zero
 have hi:0<σ⁻¹:=by positivity
 rw [show threshold t x=threshold (t/σ) (scale σ⁻¹ x) by
  rw [threshold_scale _ hi]; congr 1; field_simp]
 conv_rhs =>
  rw [div_eq_mul_inv _ σ,Real.toNNReal_mul hp.le,mul_smul, ← H.map_scale hi.le]
 apply H.shape _ _ _ hp
 · rw [dist_zero_scale hi.le,hx,inv_mul_cancel₀ hσ.ne']
 · filter_upwards [eventually_ge_atTop 0] with n hn
   intro hr
   rw [gaussian_normalize hσ law,radial]
   apply gaussian_normalize hr
   rw [radius,scale_scale hn hi.le]
   exact law_reply _ (mul_nonneg hn hi.le)
 · rw [gaussian_normalize hσ law,gaussian_tail_first]
end CurveBSD.BSD.H2.IsExpense
end
noncomputable section
namespace CurveBSD.BSD.H.Restrict.Body
section
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
variable (v:V)
def spec (z:Score X):A.L v:=A.R v (A.point z)
@[simp] theorem spec_score (c):A.spec v (A.score c)=A.R v c:=by simp [spec]
@[simp] theorem spec_zero:A.spec v 0=0:=by simp [spec]
@[simp] theorem spec_const (t):A.spec v (Score.const t)=shift t 0:=by
 rw [← A.score_const,A.spec_score]
 simp
@[simp] theorem spec_scale_ind (x) (t):
  A.spec v ((Score.ind x).scale t)=A.red v t x:=by
 rw [← A.score_χ, ← A.score_scale,A.spec_score]; rfl
variable [CompleteSpace X] {f z:Score X} {t:ℝ}
lemma vol_spec (hz:z.L2):vol (A.spec v z)=z.trace:=by simp [spec,A.vol_point hz]
lemma spec_shift (hz:z.L2) (t):A.spec v (z.shift t)=shift t (A.spec v z):=by
 obtain ⟨c,rfl⟩:=A.exists_score hz
 rw [← A.score_shift,A.spec_score,A.spec_score,Solar.map_shift]
lemma spec_mono (hf:f.L2) (hz:z.L2) (h:f≤z):
  A.spec v f≤A.spec v z:=
 (A.R v).monotone (A.score_le.mp (by rwa [A.score_point hf,A.score_point hz]))
lemma spec_nonneg (hz:z.L2) (h:0≤z):0≤A.spec v z:=by
 rw [← A.spec_zero v]
 exact A.spec_mono v (by simp) hz h
theorem spec_le (hz : z.L2) (h : z ≤ Score.const t) : A.spec v z ≤ shift t 0 := by
 rw [← A.spec_const]
 exact A.spec_mono v hz (by simp) h
lemma spec_le_red (ht:0≤t) (hz:z.L2) (h:z≤Score.const t)
  {x} (hx:z.strict 0≤x):
  A.spec v z≤A.red v t x:=by
 rw [← A.spec_scale_ind]
 exact A.spec_mono v hz ((Score.ind_L2 _).scale _) ((Score.le_scale_ind_iff ht _ _).mpr ⟨h,hx⟩)
lemma red_le_spec (ht:0≤t) (hz:z.L2) (h:0≤z)
  {x} (hx:x≤z.level t):
  A.red v t x≤A.spec v z:=by
 rw [← A.spec_scale_ind]
 exact A.spec_mono v ((Score.ind_L2 _).scale _) hz ((Score.scale_ind_le_iff ht _ _).mpr ⟨h,hx⟩)
end
section
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
variable (v:V) {t:ℝ}
theorem J_χ (ht : 0 ≤ t) {w : A.L v} (hw : 0 ≤ w) (hwt : w ≤ shift t 0) (x) :
  (A.R v).J (A.χ x) w=vol (A.red v t x⊓w):=by
 exact (A.R v).J_ind (A.χ_ind x) ht hw hwt
variable [CompleteSpace X] {z:Score X}
lemma charge₁_vol (ht:0≤t) (hz:0≤z) (hzt:z≤Score.const t) (x):
  A.charge₁ v x z=vol (A.red v t x⊓A.spec v z):=
 have h:z.L2:=Score.Bounded.l2 ⟨0,t,hz,hzt⟩
 A.J_χ v ht (A.spec_nonneg v h hz) (A.spec_le v h hzt) x
lemma charge₁_gap (ht:0≤t) (hz:0≤z) (hzt:z≤Score.const t) (x y):
  A.charge₁ v x z-A.charge₁ v y z≤t*dirDist x y:=by
 simp only [A.charge₁_vol v ht hz hzt]
 rw [← gap_sub_gap]
 exact (sub_le_self _ (gap_nonneg _ _)).trans
  ((gap_inf_le _ _ _).trans (A.gap_red v ht x y))
variable (S:Finset V)
lemma charge_gap (ht:0≤t) (hz:0≤z) (hzt:z≤Score.const t) (x y):
  A.charge S x z-A.charge S y z≤(∑ v∈S,wt v)*t*dirDist x y:=by
 unfold charge
 rw [← Finset.sum_sub_distrib,mul_assoc,Finset.sum_mul]
 exact Finset.sum_le_sum fun v _ => by
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (A.charge₁_gap v ht hz hzt x y) (A.ar.wt_pos v).le
lemma charge_mono (ht:0≤t) (hz:0≤z) (hzt:z≤Score.const t)
  {x y} (h:x≤y):A.charge S x z≤A.charge S y z:=by
 simpa [dirDist,h] using A.charge_gap S ht hz hzt x y
lemma charge_le (ht:0≤t) (hz:0≤z) (hzt:z≤Score.const t) (x):
  A.charge S x z≤(∑ v∈S,wt v)*t*size x:=by
 simpa [dirDist] using A.charge_gap S ht hz hzt x ⊥
end
section
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
variable (v:V) {z:Score X}
section
variable [CompleteSpace X]
lemma spec_inf_const (hz:z.L2) (t):
  A.spec v (z⊓Score.const t)=A.spec v z⊓shift t 0:=by
 obtain ⟨c,rfl⟩:=A.exists_score hz
 rw [← A.score_const, ← A.score_inf,A.spec_score,A.spec_score,Solar.map_inf_const]
lemma spec_sup_const (hz:z.L2) (t):
  A.spec v (z⊔Score.const t)=A.spec v z⊔shift t 0:=by
 obtain ⟨c,rfl⟩:=A.exists_score hz
 rw [← A.score_const, ← A.score_sup,A.spec_score,A.spec_score,Solar.map_sup_const]
end
theorem red_crop {s t} (hs : 0 ≤ s) (hst : s ≤ t) (x) :
  A.red v t x⊓shift s 0=A.red v s x:=by
 let:=A.cut_complete
 rw [← A.spec_scale_ind, ← A.spec_scale_ind,
  ← A.spec_inf_const v ((Score.ind_L2 _).scale _)]
 congr 1
 refine Score.ext fun a => ?_
 rw [Score.level_inf,Score.scale_ind_level hs,Score.scale_ind_level (hs.trans hst),
  Score.level_const]
 split_ifs <;> simp <;> linarith
lemma red_near (t x):Near 0 (A.red v t x):=by
 rw [red, ← (A.R v).map_zero]
 exact (A.R v).map_near (near _ _)
lemma spec_near (z):Near 0 (A.spec v z):=by
 rw [spec, ← (A.R v).map_zero]
 exact (A.R v).map_near (near _ _)
variable [CompleteSpace X]
end
end CurveBSD.BSD.H.Restrict.Body
section
open Filter
namespace CurveBSD.BSD.H.Restrict.Body
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
open Filter Filter Topology
variable [CompleteSpace X] (v:V) {x y c:X}
variable {z d:Score X} {L B:ℝ}
def clamp (B:ℝ) (c:X) (z:Score X):=
 (z⊔0)⊓(Score.ind c).scale B
lemma clamp_nonneg (B) (c:X) (z):0≤clamp B c z:=
 le_inf le_sup_right (by simpa using Score.scale_mono B (Score.ind_nonneg c))
lemma clamp_le (hB:0≤B) (c:X) (z):clamp B c z≤Score.const B:=
 ((Score.le_scale_ind_iff hB ..).mp (show clamp B c z≤_ from inf_le_right)).1
private def low (B L:ℝ) (c:X) (z:Score X):=
 z.shift L⊓(Score.ind c).scale (L+B)
private def raise (B L:ℝ) (c:X) (z:Score X):=
 low B L c z⊔(Score.ind c).scale L
def lamp (B:ℝ) (c:X) (z:Score X):=
 A.spec v (clamp B c z)
private lemma extend_raise (hB:0≤B) (hL:0≤L) (c:X) (z):
  raise B L c z⊔Score.const L=(clamp B c z).shift L:=by
 refine Score.ext fun t => ?_
 simp only [raise,low,clamp,Score.level_sup,Score.level_inf,
  Score.level_shift,Score.scale_ind_level hB,Score.scale_ind_level hL,
  Score.scale_ind_level (add_nonneg hL hB),Score.level_zero,Score.level_const]
 simp only [sub_nonpos,show t-L≤B ↔ t≤L+B by constructor <;> intro _ <;> linarith]
 by_cases ht:t≤L
 · simp [ht]
 · have h0 : ¬ t≤0:=by linarith
   simp [ht,h0]
private lemma low_l2 (hz:z.L2) (B L) (c):(low B L c z).L2:=
 (hz.shift _).inf ((Score.ind_L2 _).scale _)
private lemma raise_l2 (hz:z.L2) (B L) (c):(raise B L c z).L2:=
 (low_l2 hz ..).sup ((Score.ind_L2 _).scale _)
private lemma trace_raise (hB:0≤B) (hL:0≤L)
  (hz:z.L2) (hz₀:Score.const (-L)≤z) (c):
  (raise B L c z).trace-(low B L c z).trace = -(z⊓0).deg c:=by
 rw [← add_sub_add_right_eq_sub (c := -L*size (⊤:X)),
  ← Score.trace_shift (raise_l2 hz ..).l1, ← Score.trace_shift (low_l2 hz ..).l1,
  Score.trace_sub ((raise_l2 hz ..).l1.shift _) ((low_l2 hz ..).l1.shift _)]
 rw [Score.deg_layer (hz.l1.inf (by simp)), ← MeasureTheory.integral_neg]
 refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
 simp only [raise,low,Score.level_shift,Score.level_sup,Score.level_inf,
  Score.scale_ind_level (add_nonneg hL hB),Score.scale_ind_level hL,Score.level_zero,
  show t - -L-L=t by ring,show t - -L≤L ↔ t≤0 by constructor <;> intro _ <;> linarith,
  sub_nonpos]
 by_cases h:t ≤ -L
 · simp [h,h.trans (neg_nonpos.mpr hL),Score.level_top_of_le hz₀ h]
 rw [ite_eq_right h,ite_eq_right h]
 by_cases ht:t≤0
 · rw [ite_eq_left (show t - -L≤L+B by linarith)]
   simp [ht]
 · simp [ht]
lemma clamp_l2 (hB:0≤B) (c:X) (z):(clamp B c z).L2:=
 Score.Bounded.l2 ⟨_,_,clamp_nonneg _ _ _,clamp_le hB _ _⟩
lemma lamp_nonneg (hB:0≤B) (c) (z):0≤A.lamp v B c z:=
 A.spec_nonneg v (clamp_l2 hB ..) (clamp_nonneg _ _ _)
lemma lamp_le (hB:0≤B) (c) (z):A.lamp v B c z≤A.red v B c:=by
 rw [lamp, ← A.spec_scale_ind]
 exact A.spec_mono v (clamp_l2 hB ..) ((Score.ind_L2 _).scale _) inf_le_right
private lemma raise_gap (hB:0≤B) (hL:0≤L) (hz:z.L2)
  (hz₀:Score.const (-L)≤z) (c):
  gap (A.spec v (raise B L c z)) (shift L (A.spec v z)) ≤ -(z⊓0).deg c:=by
 have k:=low_l2 hz B L c
 have r:=raise_l2 hz B L c
 rw [← A.spec_shift v hz]
 refine (gap_mono le_rfl (A.spec_mono v k (hz.shift _) inf_le_left)).trans ?_
 rw [gap_of_ge (A.spec_mono v k r le_sup_left),
  A.vol_spec v r,A.vol_spec v k,trace_raise hB hL hz hz₀]
private lemma shifted (hB:0≤B) (hL:0≤L) (hz:z.L2) (c):
  shift L (A.lamp v B c z)=A.spec v (raise B L c z)⊔shift L 0:=by
 rw [lamp, ← A.spec_shift v (clamp_l2 hB ..), ← extend_raise hB hL,
  A.spec_sup_const v (raise_l2 hz ..)]
private lemma raise_upper (hB:0≤B) (hz:z.L2) (c):
  A.spec v (raise B L c z)≤A.red v (L+B) c:=by
 rw [← A.spec_scale_ind]
 refine A.spec_mono v (raise_l2 hz ..) ((Score.ind_L2 _).scale _) (sup_le inf_le_right ?_)
 rw [← A.score_χ, ← A.score_scale, ← A.score_scale,A.score_le]
 exact scale_mono_nonneg (A.χ_nonneg c) (le_add_of_nonneg_right hB)
private lemma joined_prefix (hB:0≤B) (hBL:B≤L) (hz:z.L2) (hd:d.L2) (c):
  A.red v (L+L) c⊓shift L (A.lamp v B c z⊔A.lamp v B c d) =
   A.spec v (raise B L c z)⊔A.spec v (raise B L c d):=by
 have hL:=hB.trans hBL
 have lo:A.red v L c≤A.spec v (raise B L c z):=by
  rw [← A.spec_scale_ind]
  exact A.spec_mono v ((Score.ind_L2 _).scale _) (raise_l2 hz ..) le_sup_right
 have hi:=(sup_le (A.raise_upper v hB hz c) (A.raise_upper v hB hd c)).trans
  (A.red_duration v (add_le_add (le_refl L) hBL) _)
 rw [shift_sup,A.shifted v hB hL hz,A.shifted v hB hL hd,
  sup_sup_sup_comm,sup_idem,inf_comm,
  (((A.spec_near v _).sup (A.spec_near v _)).symm.trans (A.red_near v _ _)).modular hi,
  inf_comm,A.red_crop v hL (le_add_of_nonneg_right hL),sup_eq_left.mpr (lo.trans le_sup_left)]
private def inc (x y:X) (u:A.L v):=
 (A.R v).J (A.χ y) u-(A.R v).J (A.χ x) u
omit [CompleteSpace X] in
private lemma inc_shift (x y) (u w:A.L v) (L):
  A.inc v x y (shift L u)-A.inc v x y (shift L w) =
  A.inc v x y u-A.inc v x y w:=by
 simp only [inc,Solar.J_shift_right]; ring
omit [CompleteSpace X] in
private lemma inc_gap (hxy:x≤y)
  {u w:A.L v} {T:ℝ} (hT:0≤T)
  (hu : 0 ≤ u) (hu' : u ≤ shift T 0)
  (hw : 0 ≤ w) (hw' : w ≤ shift T 0) :
  A.inc v x y u-A.inc v x y w≤gap (A.red v T y⊓u) w:=by
 let r:=A.red v T
 have h {z} (hn : 0 ≤ z) (hz : z ≤ shift T 0) :
   A.inc v x y z=gap (r y⊓z) (r x):=by
  rw [inc,A.J_χ v hT hn hz,A.J_χ v hT hn hz,gap_inf,
   inf_right_comm,inf_eq_right.mpr (A.red_mono v T hxy)]
 rw [h hu hu',h hw hw']
 apply (sub_le_iff_le_add.mpr (gap_triangle _ (r y⊓w) _)).trans
 rw [gap_inf,gap_inf, ← inf_assoc,inf_eq_left.mpr inf_le_left]
omit [CompleteSpace X] in
private lemma gap_join (u w t:A.L v):
  gap (u⊔w) t≤gap u t+gap w t:=by
 refine (gap_triangle _ (t⊔w) _).trans (add_le_add (gap_sup_le ..) ?_)
 rw [sup_comm,gap_sup_left]
private lemma cost_bd (hxy:x≤y) (hyc:y≤c) (hB:0≤B) (hBL:B≤L)
  (z₀:Score.const (-L)≤z) (z₁:z≤Score.const L)
  (d₀:Score.const (-L)≤d) (d₁:d≤Score.const L)
  (he:A.spec v z=A.spec v d):
  A.inc v x y (A.lamp v B c z⊔A.lamp v B c d)-A.inc v x y (A.spec v z) ≤
   -(z⊓0).deg c + -(d⊓0).deg c:=by
 have hz:=Score.Bounded.l2 ⟨_,_,z₀,z₁⟩
 have hd:=Score.Bounded.l2 ⟨_,_,d₀,d₁⟩
 have hL:=hB.trans hBL
 have k:=A.spec_mono v (.const _) hz z₀
 rw [A.spec_const] at k
 have j:=(sup_le (A.lamp_le v hB c z) (A.lamp_le v hB c d)).trans
  ((A.red_duration v hBL c).trans (A.red_le v hL c))
 rw [← A.inc_shift v _ _ _ _ L]
 refine (A.inc_gap v hxy (add_nonneg hL hL) ?_ ?_ ?_ ?_).trans ?_
 · simpa using shift_mono hL
    ((A.lamp_nonneg v hB c z).trans (le_sup_left (b:=A.lamp v B c d)))
 · simpa using shift_mono (le_refl L) j
 · simpa using shift_mono (le_refl L) k
 · simpa using shift_mono (le_refl L) (A.spec_le v hz z₁)
 · refine (gap_mono (inf_le_inf (A.red_mono v _ hyc) le_rfl) le_rfl).trans ?_
   rw [A.joined_prefix v hB hBL hz hd]
   refine (A.gap_join v ..).trans (add_le_add (A.raise_gap v hB hL hz z₀ c) ?_)
   rw [he]
   exact A.raise_gap v hB hL hd d₀ c
private lemma lamp_crop (hB:0≤B) (hBL:B≤L) (c) (a:A.C):
  A.lamp v B c (A.score (crop 0 L a))=A.lamp v B c (A.score a):=by
 rw [crop_inf_sup _ _ (hB.trans hBL),lamp,lamp]
 congr 1
 refine Score.ext fun t => ?_
 simp only [clamp,A.score_sup,A.score_inf,A.score_const,Score.level_inf,Score.level_sup,
  Score.level_const,Score.level_zero,Score.scale_ind_level hB]
 by_cases ht:t≤0
 · simp [ht]
 by_cases hk:t≤B
 · simp [ht,hk,hk.trans hBL,show ¬t ≤ -L by linarith]
 · simp [ht,hk]
def oil (B:ℝ) (c:X) (z d:Score X) (x):=
 (A.R v).J (A.χ x) (A.lamp v B c z⊔A.lamp v B c d)
lemma oil_vol (hB:0≤B) (c z d x):
  A.oil v B c z d x=vol (A.red v B x⊓(A.lamp v B c z⊔A.lamp v B c d)):=
 A.J_χ v hB ((A.lamp_nonneg v hB c z).trans le_sup_left)
  ((sup_le (A.lamp_le v hB c z) (A.lamp_le v hB c d)).trans (A.red_le v hB c)) _
lemma oil_cost (hxy:x≤y) (hyc:y≤c) (hB:0≤B)
  (hz:z.L2) (hd:d.L2) (he:A.spec v z=A.spec v d):
  (A.oil v B c z d y-A.oil v B c z d x)-(A.charge₁ v y z-A.charge₁ v x z) ≤
   -(z⊓0).deg c + -(d⊓0).deg c:=by
 obtain ⟨a,rfl⟩:=A.exists_score hz
 obtain ⟨b,rfl⟩:=A.exists_score hd
 have h₁:Continuous (fun a => A.inc v x y (A.spec v (A.score a))):=by
  simp only [inc,A.spec_score]
  exact ((A.R v).J_continuous continuous_const (A.R v).continuous).sub
   ((A.R v).J_continuous continuous_const (A.R v).continuous)
 have h₂:Continuous (fun a => -(A.score a⊓0).deg c):=by
  simp only [← A.score_zero, ← A.score_inf,A.deg_score]
  exact (CurveBSD.Continuous.catPair (continuous_id'.inf continuous_const) continuous_const).neg
 have ha:=(near 0 a).tendsto_crop
 have hb:=(near 0 b).tendsto_crop
 apply le_of_tendsto_of_tendsto
  (tendsto_const_nhds.sub ((h₁.tendsto a).comp ha))
  (((h₂.tendsto a).comp ha).add ((h₂.tendsto b).comp hb))
 filter_upwards [eventually_ge_atTop B] with L hBL
 have hL:=hB.trans hBL
 rw [oil,oil, ← A.lamp_crop v hB hBL c a, ← A.lamp_crop v hB hBL c b]
 apply A.cost_bd v hxy hyc hB hBL
 · exact A.const_le_score.mpr (crop_bounds _ _ hL).1
 · exact A.score_le_const.mpr (crop_bounds _ _ hL).2
 · exact A.const_le_score.mpr (crop_bounds _ _ hL).1
 · exact A.score_le_const.mpr (crop_bounds _ _ hL).2
 · rw [A.spec_score,A.spec_score] at he
   simp only [A.spec_score,crop_inf_sup _ _ hL,Solar.map_sup_const,Solar.map_inf_const,he]
end CurveBSD.BSD.H.Restrict.Body
end
namespace CurveBSD.BSD.H.Restrict.Body
section
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
variable (v:V)
def bonus (d:ℝ) (x y:X):ℝ:=
 vol (A.red v d x⊓A.red v d y)-d*size (x⊓y)
lemma excess (S:Finset V) (d:V → ℝ)
  (hd : ∀ v∈S,0≤d v) (x y):
  A.cost (x⊓y)+A.cost (x⊔y) +
   ↑(∑ v∈S,wt v*A.bonus v (d v) x y)
  ≤ A.cost x+A.cost y:=by
 let z:=fun v => A.red v (d v) y
 have sp:=A.ar.aug_submod S z (A.χ x) (A.χ y)
 rw [← A.χ_inf, ← A.χ_sup] at sp
 let q (u):=Jsum wt A.R S z (A.χ u)
 have eq : ∑ v∈S,wt v*A.bonus v (d v) x y =
   q x+q y-(q (x⊓y)+q (x⊔y)):=by
  simp only [q,Jsum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
   ← mul_add, ← mul_sub]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h:=hd v hv
  simp only [bonus,z,A.J_χ v h (A.red_nonneg v _ _) (A.red_le v h _)]
  rw [inf_idem,inf_eq_left.mpr (A.red_mono v _ inf_le_right),
   inf_eq_right.mpr (A.red_mono v _ le_sup_right),A.vol_red v h (x⊓y)]
  ring
 unfold aug at sp
 rw [add_add_add_comm,add_add_add_comm (A.h (A.χ x)), ← WithTop.coe_add,
  ← WithTop.coe_add, ← neg_add, ← neg_add] at sp
 apply (WithTop.add_le_add_iff_right
  (WithTop.coe_ne_top (a := -(q x+q y)))).mp
 rw [eq,add_assoc, ← WithTop.coe_add,show ∀ a b:ℝ,a-b + -a = -b from by intros; ring]
 exact sp
lemma excess_of (S:Finset V) (b:V → ℝ) (x y)
  (hb : ∀ v∈S, ∃ d:ℝ,0≤d∧b v≤A.bonus v d x y):
  A.cost (x⊓y)+A.cost (x⊔y) + ↑(∑ v∈S,wt v*b v) ≤
   A.cost x+A.cost y:=by
 choose! d h hd using hb
 apply le_trans _ (A.excess S d h x y)
 exact add_le_add le_rfl (WithTop.coe_le_coe.mpr <| Finset.sum_le_sum fun v hv =>
  mul_le_mul_of_nonneg_left (hd v hv) (A.ar.wt_pos _).le)
variable [CompleteSpace X] {d:ℝ} {g:Score X}
lemma bonus_lower (hd:0≤d) (hg₀:0≤g) (hg₁:g≤Score.const d) (x y):
  g.deg y-d*size (x⊓y)-gap (A.spec v g) (A.red v d x) ≤
   A.bonus v d x y:=by
 have hg:g.L2:=Score.Bounded.l2 ⟨_,_,hg₀,hg₁⟩
 have h:=A.deg_le_charge₁ v hg y
 rw [A.charge₁_vol v hd hg₀ hg₁,inf_comm] at h
 have k:=gap_inf_le (A.spec v g) (A.red v d x) (A.red v d y)
 rw [gap_inf] at k
 have l:=(vol_mono inf_le_right:
  vol ((A.spec v g⊓A.red v d y)⊓(A.red v d x⊓A.red v d y))≤_)
 unfold bonus
 linarith only [h,k,l]
end
section
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
variable [CompleteSpace X] (v:V)
variable {a l r:ℝ}
private def cap (l r:ℝ) (f:Score X):Score X:=
 (f⊔Score.const l)⊓Score.const r
private def win (a l r:ℝ) (f:Score X):Score X:=
 ((cap l r f).scale a).shift (-(a*l))
private lemma le_cap (hl:l≤r) (f:Score X):Score.const l≤cap l r f:=
 le_inf le_sup_right (Score.const_mono hl)
private lemma cap_le (l r:ℝ) (f:Score X):cap l r f≤Score.const r:=inf_le_right
private lemma cap_l2 (hl:l≤r) (f:Score X):(cap l r f).L2:=
 Score.Bounded.l2 ⟨_,_,le_cap hl f,cap_le l r f⟩
private lemma win_nonneg (ha:0≤a) (hl:l≤r) (f:Score X):
  Score.const 0≤win a l r f:=by
 have h:=Score.shift_mono (Score.scale_mono a (le_cap hl f)) (le_refl (-(a*l)))
 rwa [Score.scale_const ha,Score.shift_const,add_neg_cancel] at h
private lemma win_le (ha:0≤a) (f:Score X):
  win a l r f≤Score.const (a*(r-l)):=by
 have h:=Score.shift_mono (Score.scale_mono a (cap_le l r f)) (le_refl (-(a*l)))
 rwa [Score.scale_const ha,Score.shift_const, ← sub_eq_add_neg, ← mul_sub] at h
private lemma win_supp (ha:0<a) (f:Score X):
  (win a l r f).strict 0≤f.level l:=by
 rw [win,Score.strict_shift,Score.strict_scale _ ha,
  show (0 - -(a*l))/a=l by field_simp; ring,
  cap,Score.strict_inf,Score.strict_sup,Score.strict_const,
  ite_eq_right (lt_irrefl _),sup_bot_eq]
 exact inf_le_left.trans (f.strict_le_level _)
private lemma deg_win (ha:0≤a) (hl:l≤r) (f:Score X) (x):
  (win a l r f).deg x=a * ∫ t in l..r,size (f.level t⊓x):=by
 rw [win,Score.deg_shift ((cap_l2 hl f).scale _).l1,Score.deg_scale _ ha,
  Score.deg_interval hl (le_cap hl f) (cap_le l r f)]
 have h : ∫ t in l..r,size ((cap l r f).level t⊓x) =
   ∫ t in l..r,size (f.level t⊓x):=by
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall fun t ht => ?_
  rw [Set.uIoc_of_le hl] at ht
  simp [cap,ht.1.not_ge,ht.2]
 rw [h]; ring
variable {f g:Score X}
private lemma spec_win (ha:0≤a) (hl:l≤r) (hf:f.L2):
  A.spec v (win a l r f) =
   shift (-(a*l)) ((A.spec v (f.scale a)⊔shift (a*l) 0)⊓shift (a*r) 0):=by
 rw [win,A.spec_shift v ((cap_l2 hl f).scale _),cap,
  Score.scale_inf,Score.scale_sup,Score.scale_const ha,Score.scale_const ha,
  A.spec_inf_const v ((hf.scale _).sup (by simp)),A.spec_sup_const v (hf.scale _)]
private lemma gap_win (ha:0<a) (hl:l≤r) (hf:f.L2) (hg:g.L2) (x):
  gap (A.spec v (win a l r g)) (A.red v (a*(r-l)) x) ≤
   gap (A.spec v (g.scale a)) (A.spec v (f.scale a)) +
   a*(r-l)*dirDist (f.level l) x:=by
 have hd:=mul_nonneg ha.le (sub_nonneg.mpr hl)
 refine (gap_triangle _ (A.spec v (win a l r f)) _).trans (add_le_add ?_ ?_)
 · rw [spec_win A v ha.le hl hg,spec_win A v ha.le hl hf,gap_shift_shift]
   exact (gap_inf_le ..).trans (gap_sup_le ..)
 · apply le_trans _ (A.gap_red v hd (f.level l) x)
   exact gap_mono (A.spec_le_red v hd
    (((cap_l2 hl f).scale _).shift _) (win_le ha.le f) (win_supp ha f)) le_rfl
lemma bonus_window (ha:0<a) (hl:l≤r) (hf:f.L2) (hg:g.L2) (x y):
  a*((∫ t in l..r,size (g.level t⊓y)) -
   (r-l)*(size (x⊓y)+dirDist (f.level l) x)) -
   gap (A.spec v (g.scale a)) (A.spec v (f.scale a)) ≤
   A.bonus v (a*(r-l)) x y:=by
 have hb:=A.bonus_lower v (mul_nonneg ha.le (sub_nonneg.mpr hl))
  (win_nonneg ha.le hl g) (win_le ha.le g) x y
 rw [deg_win ha.le hl] at hb
 linarith only [hb,gap_win A v ha hl hf hg x]
end
end Body
namespace Twin
open H2 CAT SharedCat P2 ProbabilityTheory
open scoped BigOperators
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V:Type} {wt:V → ℝ}
variable {A:Body X wt} {B:Body Y wt} (T:Twin A B)
def G (f:Score X):Score Y:=B.score (T.lift (A.point f))
@[simp] theorem G_score (c):T.G (A.score c)=B.score (T.lift c):=by
 rw [G,A.point_score]
@[simp] theorem G_zero:T.G 0=0:=by simp [G]
@[simp] theorem point_G (f):B.point (T.G f)=T.lift (A.point f):=
 B.point_score _
include T in
lemma size_target:size (⊤:Y)=1:=by rw [← B.mass_eq,T.mass]
variable [CompleteSpace Y]
@[simp] theorem G_l2 (f):(T.G f).L2:=B.score_l2 _
@[simp] theorem G_l1 (f):(T.G f).L1:=B.score_l1 _
variable [CompleteSpace X] {f g:Score X}
lemma G_add (hf:f.L2) (hg:g.L2):T.G (f+g)=T.G f+T.G g:=by
 simp [G,A.point_add hf hg,T.lift_plus]
omit [CompleteSpace Y] in
lemma G_scale (hf:f.L2) (t:ℝ):T.G (f.scale t)=(T.G f).scale t:=by
 simp [G,A.point_scale hf,T.lift_scale]
lemma broad:Prob.Broad T.G:=by
 intro k
 obtain ⟨F⟩:=T.fan k
 refine ⟨fun f => B.score (F.g (fun i => A.point (f i))), ?_, ?_, ?_, ?_⟩
 · intro f _
   exact congrArg B.score (F.diag _)
 · intro f g hf hg
   rw [← B.score_plus, ← F.g_plus]
   exact congrArg (fun x => B.score (F.g x))
    (funext fun i => A.point_add (hf i) (hg i))
 · intro f t hf _
   rw [← B.score_scale, ← F.g_scale]
   exact congrArg (fun x => B.score (F.g x))
    (funext fun i => A.point_scale (hf i) t)
 · intro f hf
   rw [B.law_score,F.gaussian,F.norm_sq]
   simp only [A.norm_sq_point (hf _)]
end BSD.H.Restrict.Twin
section
namespace BSD.H.Restrict.Body
open H2 CAT SharedCat P2
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V:Type} {wt:V → ℝ}
variable (A:Body X wt)
variable [CompleteSpace X]
open MeasureTheory in
private lemma degree_cut {p:Score X} (hp:p.L1) (y) (t):
  p.deg (y⊔p.level t)-p.deg (p.level t) =
   (p⊓Score.const t).deg y-t*size (y⊓p.level t):=by
 have hk:(Score.const t:Score X).L1:=by simp
 rw [← Score.deg_const,Score.deg_layer hp,Score.deg_layer hp,Score.deg_layer (hp.inf hk),
  Score.deg_layer hk,
  ← integral_sub (hp.integrable_deg_layer _) (hp.integrable_deg_layer _),
  ← integral_sub ((hp.inf hk).integrable_deg_layer _) (hk.integrable_deg_layer _)]
 refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
 dsimp only
 rw [Score.level_inf,Score.level_const]
 have h:=size_inf_add_size_sup y (p.level t)
 by_cases hs:s≤t
 · have hs':=p.antitone hs
   rw [ite_eq_left hs,inf_top_eq,top_inf_eq,inf_eq_right.mpr hs']
   have ha:=size_inf_add_size_sup (p.level s) (y⊔p.level t)
   rw [← sup_assoc,sup_eq_left.mpr (hs'.trans le_sup_left)] at ha
   have hb:=size_inf_add_size_sup (p.level s) y
   split <;> linarith only [h,ha,hb]
 · have hs':=p.antitone (not_le.mp hs).le
   rw [ite_eq_right hs,inf_bot_eq,bot_inf_eq,bot_inf_eq,inf_eq_left.mpr hs',
    inf_eq_left.mpr (hs'.trans le_sup_right)]
   split <;> linarith only [h]
variable (S:Finset V)
def solve (f z:Score X):Score X:=
 A.score (A.mini S (A.point f) (A.point z))
@[simp] theorem solve_l2 (f z):(A.solve S f z).L2:=A.score_l2 _
@[simp] theorem solve_l1 (f z):(A.solve S f z).L1:=A.score_l1 _
variable {f z:Score X}
lemma solve_trace (hf:f.L2) (hz:z.L2):
  (A.solve S f z).trace=f.trace+(∑ v∈S,wt v)*z.trace:=by
 rw [solve,A.trace_score,mini,
  (A.ar.isExpense_expense S _ _).vol_prox]
 simp only [Solar.vol_map,A.vol_point hf,A.vol_point hz, ← Finset.sum_mul]
 ring
private lemma g_χ (hf:f.L2) (x):
  (expense wt A.R A.h S (fun v => A.R v (A.point z)) (A.point f)) (A.χ x)=A.cost x + ↑(-(f.deg x+A.charge S x z)):=by
 rw [expense,aug,pair_comm, ← A.deg_score,A.score_point hf,add_comm (f.deg x),
  neg_add,WithTop.coe_add, ← add_assoc]; rfl
private lemma g_eq (t:ℝ):
  (expense wt A.R A.h S (fun v => A.R v (A.point z)) (A.point f)) (A.χ ((A.solve S f z).level t)) = ↑(-(A.solve S f z).deg ((A.solve S f z).level t)):=by
 rw [solve,A.deg_score,A.χ_level,pair_comm]
 exact (A.ar.isExpense_expense S _ _).support_ind t
private lemma g_ge (x):
  ↑(-(A.solve S f z).deg x)≤(expense wt A.R A.h S (fun v => A.R v (A.point z)) (A.point f)) (A.χ x):=by
 rw [solve,A.deg_score,pair_comm]
 exact (A.ar.isExpense_expense S _ _).cone.support _
private lemma level_le (hf:f.L2) (t):
  (A.solve S f z).deg ((A.solve S f z).level t)≤(f.deg ((A.solve S f z).level t)+A.charge S ((A.solve S f z).level t) z):=by
 have hr:=g_eq (f:=f) (z:=z) A S t
 rw [A.g_χ S hf] at hr
 rw [← neg_le_neg_iff, ← WithTop.coe_le_coe, ← hr]
 exact le_add_of_nonneg_left (A.cost_nonneg _)
lemma master (hf:f.L2) (t:ℝ) (y:X):
  let x:=y⊓(A.solve S f z).level t
  A.cost x≤A.cost y +
   ↑((f.deg x+A.charge S x z)-(f.deg y+A.charge S y z)-t*size x+((A.solve S f z)⊓Score.const t).deg y):=by
 let l:=(A.solve S f z).level t
 let x:=y⊓l
 let u:=y⊔l
 have h:(A.cost x + ↑(-(f.deg x+A.charge S x z))) + ↑(-(A.solve S f z).deg u) ≤
   (A.cost y + ↑(-(f.deg y+A.charge S y z))) + ↑(-(A.solve S f z).deg l):=by
  rw [← A.g_χ S hf, ← A.g_χ S hf, ← g_eq A S t]
  refine (add_le_add le_rfl (g_ge A S u)).trans ?_
  unfold u x
  rw [A.χ_inf,A.χ_sup]
  exact (A.ar.isExpense_expense S _ _).submod _ _
 rw [add_assoc,add_assoc (A.cost y), ← WithTop.coe_add, ← WithTop.coe_add] at h
 dsimp only
 refine (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp (h.trans ?_)
 rw [add_assoc, ← WithTop.coe_add]
 apply add_le_add le_rfl
 rw [WithTop.coe_le_coe]
 unfold x u l
 linarith only [degree_cut (A.solve_l1 S f z) y t]
lemma solve_bounds {a b B:ℝ} (hB:0≤B)
  (hf₀:Score.const a≤f) (hf₁:f≤Score.const b)
  (hz₀:0≤z) (hz₁:z≤Score.const B):
  Score.const a≤(A.solve S f z) ∧
   (A.solve S f z)≤Score.const (b+(∑ v∈S,wt v)*B):=by
 have hf:f.L2:=Score.Bounded.l2 ⟨_,_,hf₀,hf₁⟩
 have hz:z.L2:=Score.Bounded.l2 ⟨_,_,hz₀,hz₁⟩
 constructor
 · rw [Score.const_le_iff,(A.solve S f z).left]
   refine top_unique (le_iInf₂ fun t ht => ?_)
   by_contra! h
   let x:=(A.solve S f z).level t
   have hs:size x<size (⊤:X):=size_strictMono (lt_of_le_not_ge le_top h)
   have h₁:=Score.deg_shift_max (A.solve_l1 S f z) t ⊤
   rw [Score.deg_top,A.solve_trace S hf hz, ← A.charge_top S hz, ← Score.deg_top] at h₁
   have h₂:=Score.deg_delta_mono (by simp) hf.l1 hf₀ (le_top (a:=x))
   rw [Score.deg_const,Score.deg_const] at h₂
   linarith only [h₁,h₂,level_le (z:=z) A S hf t,
    A.charge_mono S hB hz₀ hz₁ (le_top (a:=x)),
    mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)]
 · intro t
   rw [Score.level_const]
   split
   · exact le_top
   rename_i ht
   by_contra! h
   let x:=(A.solve S f z).level t
   have hs:0<size x:=
    (size_bot (X:=X)).symm.trans_lt (size_strictMono (lt_of_le_not_ge bot_le h))
   have h₁:=Score.deg_shift_max (A.solve_l1 S f z) t ⊥
   rw [size_bot,Score.deg_bot] at h₁
   have h₂:=Score.deg_mono hf.l1 (by simp) hf₁ x
   rw [Score.deg_const] at h₂
   linarith only [h₁,h₂,level_le (z:=z) A S hf t,
    A.charge_le S hB hz₀ hz₁ x,
    mul_lt_mul_of_pos_right (not_le.mp ht) hs]
end BSD.H.Restrict.Body
namespace BSD.H.Restrict.Twin
open P2 SharedCat
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V:Type} {wt:V → ℝ} {A:Body X wt} {B:Body Y wt}
variable (T:Twin A B) (S:Finset V)
lemma solve_G {f z:Score X} (hf:f.Bounded) (hz:z.Bounded):
  B.solve S (T.G f) (T.G z)=T.G (A.solve S f z):=by
 rw [Body.solve,Body.solve,T.point_G,T.point_G,T.G_score,
  T.prox S (A.bound_point hf) (A.bound_point hz)]
end BSD.H.Restrict.Twin
end
end CurveBSD
end
section
section
noncomputable section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.H.Bundles.Joint
open H2 Opposite
section Opposite
variable {C:Type} [SmallCategory C] [Preadditive C] {A B T:Cᵒᵖ}
def unframe (s:SumFrame A B T):SumFrame A.unop B.unop T.unop where
 inl:=s.fst.unop
 inr:=s.snd.unop
 fst:=s.inl.unop
 snd:=s.inr.unop
 inl_fst:=congrArg Quiver.Hom.unop s.inl_fst
 inl_snd:=congrArg Quiver.Hom.unop s.inr_fst
 inr_fst:=congrArg Quiver.Hom.unop s.inl_snd
 inr_snd:=congrArg Quiver.Hom.unop s.inr_snd
 total:=congrArg Quiver.Hom.unop s.total
variable {V:C → Type} [∀ A,PartialOrder (V A)] (P:Pred V)
abbrev OV (V:C → Type) (A:Cᵒᵖ):=(V A.unop)ᵒᵈ
def primal:Pred (OV V) where
 carry x f y:=P.carry y f.unop x
 carry_id:=P.carry_id
 comp h k:=P.comp k h
 zero _ _:=P.zero ..
 add:=P.add
 neg:=P.neg
lemma split_dual {x:OV V A} {y:OV V B} {z} {s:SumFrame A B T}:
  (primal P).Split s x y z ↔ P.Split (unframe s) x y z:=
 ⟨fun h => ⟨h.inl,h.inr,h.fst,h.snd⟩,fun h => ⟨h.inl,h.inr,h.fst,h.snd⟩⟩
lemma trans_dual {x:OV V A} {i:A ≅ B} {y}:
  (primal P).Trans x i y ↔ P.Trans x i.unop.symm y:=
 ⟨fun h => ⟨h.inv,h.hom⟩,fun h => ⟨h.inv,h.hom⟩⟩
lemma flexible_dual (p:P.Flexible):(primal P).Flexible where
 trans i x:=(p.trans i.unop.symm x).imp (fun _ => (trans_dual P).mpr)
 split s x y:=(p.split (unframe s) x y).imp (fun _ => (split_dual P).mpr)
lemma ranked_dual [∀ A,BoundedOrder (V A)] {l : ∀ {A},V A → ℝ} (p:P.Ranked l):
  (primal P).Ranked (fun {A} x => l (⊤:V A.unop)-l x) where
 bot _ _:=p.top ..
 top _ _:=p.bot ..
 strictMono h:=sub_lt_sub_left (p.strictMono h) _
 len_bot _:=sub_self _
 sorts x f y:=by
  obtain ⟨k,i,h,e⟩:=p.sorts y f.unop x
  exact ⟨i,k,⟨h.im,h.ker⟩,by linarith⟩
def tensor_dual [MonoidalCategory C] [BraidedCategory C] (m:P.Tensor):(primal P).Tensor where
 mul x y:=m.mul x y
 carry h k:=m.carry h k
 one:=m.one
 unit x:=(trans_dual _).mpr (m.unit x)
 assoc x y z:=(trans_dual _).mpr (m.assoc x y z)
 braid x y:=(trans_dual _).mpr (m.braid y x).symm
end Opposite
variable {P:H2.Places} {R:Rig} (S:HSystem P R)
def primalHue (R:Rig):Hue Rᵒᵖ (Grade R) where
 atObj A:=deg A.unop
 nz A h:=rig_id_ne_zero _ (congrArg Quiver.Hom.unop h)
 same h:=deg_eq.mpr (gd_of_ne_zero (mt (congrArg Quiver.Hom.op) h)).symm
 frame {A B} e:=by
  obtain ⟨T,⟨s⟩⟩:=(deg_eq.mp e).sum
  exact ⟨op T,⟨⟨s.inl.op,s.inr.op,s.fst.op,s.snd.op,
   congrArg Quiver.Hom.op s.inl_fst,congrArg Quiver.Hom.op s.inr_fst,
   congrArg Quiver.Hom.op s.inl_snd,congrArg Quiver.Hom.op s.inr_snd,
   congrArg Quiver.Hom.op s.total⟩⟩⟩
abbrev M:=OV (Refs S)
abbrev Mpred:=primal (Refs.pred S)
lemma Mflex:(Mpred S).Flexible:=
 flexible_dual _ ⟨fun i x => ⟨_,Refs.trans i x⟩,fun s x y => ⟨_,Refs.split s x y⟩⟩
def Mtensor:(Mpred S).Tensor:=tensor_dual _
 { mul:=Refs.ten
   carry:=Refs.carry_ten
   one:=0
   unit x:=by convert Refs.trans (ρ_ _) (x.ten 0); apply Refs.ext; funext u; simp
   assoc x y z:=by convert Refs.trans (α_ _ _ _) ((x.ten y).ten z); apply Refs.ext; funext u; simp
   braid x y:=by convert Refs.trans (β_ _ _) (x.ten y); apply Refs.ext; funext u; simp }
abbrev Ind (A:R):=Inds (S.gen.pt A)
abbrev K:=OV (Ind S)
abbrev Kpred:=primal S.gen.indPred
lemma Kflex:(Kpred S).Flexible:=
 flexible_dual _ ⟨fun i x => ⟨_,Raw.ind_trans i x⟩,fun s x y => ⟨_,Raw.ind_split s x y⟩⟩
scoped instance:MonoidalPreadditive Rᵒᵖ:=by
 constructor <;> unfold autoParam <;> intros <;> apply Quiver.Hom.unop_inj <;> simp
scoped instance:SymmetricCategory Rᵒᵖ where
 symmetry X Y:=Quiver.Hom.unop_inj (SymmetricCategory.symmetry X.unop Y.unop)
variable {S} {A B:R} {X Y:Rᵒᵖ}
open Raw SharedCat
def cup (x:Ind S A) (y:Ind S B):Ind S (A ⊗ B):=
 indTenZero B x⊔indZeroTen A y
lemma cup_val (x:Ind S A) (y:Ind S B):
  (cup x y).val=(BSD.H2.Device.ten _ x.val 0)⊔(BSD.H2.Device.ten _ 0 y.val):=rfl
lemma cup_bot (x:Ind S A) (B:R):
  cup x (⊥:Ind S B)=indTenZero B x:=by
 have e:indZeroTen A (⊥:Ind S B)=⊥:=by apply Inds.ext; simp
 rw [cup,e,sup_bot_eq]
lemma bot_cup (A:R) (y:Ind S B):
  cup (⊥:Ind S A) y=indZeroTen A y:=by
 have e:indTenZero B (⊥:Ind S A)=⊥:=by apply Inds.ext; simp
 rw [cup,e,bot_sup_eq]
variable (S) in
def Ktensor:(Kpred S).Tensor:=tensor_dual _
 { mul:=cup
   carry:=by
    simp only [indPred_carry,cup_val]
    exact fun h k => (h.tensor (S.gen.carry_origin _)).sup ((S.gen.carry_origin _).tensor k)
   one:=⊥
   unit x:=by
    rw [cup_bot]
    convert ind_trans _ _
    apply Inds.ext; simp
   assoc {A B C} x y z:=by
    convert ind_trans (α_ _ _ _) (cup (cup x y) z)
    apply Inds.ext
    rw [cup_val,cup_val,val_indAct,cup_val,cup_val,sup_ten,ten_sup,act_sup,act_sup,
     Device.act_assoc,Device.act_assoc,ten_zero_zero,
     ← S.gen.ten_zero_zero A B,Device.act_assoc,sup_assoc]
   braid x y:=by
    convert ind_trans (β_ _ _) (cup x y)
    apply Inds.ext; simp [cup_val,act_sup,sup_comm] }
def core (x:K S X):Ind S X.unop:=x
def mass (x:K S X):ℝ:=wt X.unop*size x
@[simp] lemma core_top:core (⊤:K S X)=⊥:=rfl
@[simp] lemma core_bot:core (⊥:K S X)=⊤:=rfl
@[simp] lemma core_inf (x y:K S X):core (x⊓y)=core x⊔core y:=rfl
@[simp] lemma core_sup (x y:K S X):core (x⊔y)=core x⊓core y:=rfl
lemma size_K (x:K S X):size x=1-size (core x):=by
 rw [size_dual]
 simp; rfl
@[simp] lemma mass_top:mass (⊤:K S X)=wt X.unop:=by simp [mass,size_K]
variable (S) in
lemma Kranked:(Kpred S).Ranked mass:=by
 convert ranked_dual _ S.gen.ind_ranked
 rw [mass,size_dual,mul_sub]; rfl
def L (Y:Rᵒᵖ) (x:K S X):K S (X ⊗ Y):=(Ktensor S).mul x ⊤
def Rgt (X:Rᵒᵖ) (y:K S Y):K S (X ⊗ Y):=(Ktensor S).mul ⊤ y
lemma core_L (x:K S X):
  core (L Y x)=indTenZero Y.unop (core x):=cup_bot ..
lemma core_R (y:K S Y):
  core (Rgt X y)=indZeroTen X.unop (core y):=bot_cup ..
lemma core_injective:Function.Injective (core (X:=X) (S:=S)):=fun _ _ h => h
lemma L_bot:L Y (⊥:K S X)=⊥:=by
 apply core_injective
 rw [core_L,core_bot,core_bot]
 apply Inds.ext
 rw [val_indTenZero,Inds.val_top,Inds.val_top,shift_ten,ten_zero_zero]
lemma L_top:L Y (⊤:K S X)=⊤:=by
 apply core_injective
 rw [core_L,core_top,core_top]
 apply Inds.ext
 rw [val_indTenZero,Inds.val_bot,Inds.val_bot,ten_zero_zero]
lemma L_inf (x y:K S X):L Y (x⊓y)=L Y x⊓L Y y:=by
 apply core_injective
 rw [core_L,core_inf,core_inf,core_L,core_L]
 exact Inds.val_injective (S.gen.sup_ten ..)
lemma L_sup (x y:K S X):L Y (x⊔y)=L Y x⊔L Y y:=by
 apply core_injective
 rw [core_L,core_sup,core_sup,core_L,core_L]
 exact Inds.val_injective (S.gen.inf_ten ..)
lemma size_L (x:K S X):size (L Y x)=size x:=by
 rw [size_K,size_K,core_L,size_indTenZero]
lemma size_R (y:K S Y):size (Rgt X y)=size y:=by
 rw [size_K,size_K,core_R,size_indZeroTen]
lemma size_rect (x:K S X) (y:K S Y):
  size (L Y x⊓Rgt X y)=size x*size y:=by
 have m:=size_inf_add_size_sup (L Y x) (Rgt X y)
 rw [size_L,size_R,size_K (_⊔_),core_sup,core_L,core_R,← indRect,size_indRect] at m
 rw [size_K x,size_K y] at m ⊢
 linarith
lemma mass_rect (x:K S X) (y:K S Y):
  mass (L Y x⊓Rgt X y)=mass x*mass y:=by
 rw [mass,size_rect,mass,mass]
 erw [wt_tensor]; ring
open scoped NNReal
open Filter Filter
def flip:WithTop ℝ → WithBot ℝ:=WithTop.recTopCoe ⊥ (fun r => ↑(-r))
@[simp] lemma flip_top:flip ⊤=⊥:=rfl
lemma flip_coe (r:ℝ):flip ↑r = ↑(-r):=rfl
@[simp] lemma flip_bot {a}:flip a=⊥ ↔ a=⊤:=by cases a <;> simp [flip_coe]
lemma flip_add (a b):flip (a+b)=flip a+flip b:=by
 cases a <;> cases b <;> simp [flip_coe,← WithTop.coe_add]
 exact add_comm ..
lemma flip_le {a b}:flip a≤flip b ↔ b≤a:=by
 cases a <;> cases b <;> simp [flip_coe]
def bill (z:Refs S A) (x:S.gen.pt A):WithTop ℝ:=
 S.h x + ↑(-z.charge x)
lemma bill_aug (z:Refs S A) : ∀ᶠ T in atTop,
  bill z=aug P.weight (S.solar A) S.h T z:=
 z.eventually_charge.mono (fun _ h => funext fun x => by rw [bill,h]; rfl)
def pay (z:Refs S A) (x:S.gen.pt A):WithBot ℝ:=
 flip ((cnt A:ℝ≥0)•(bill z x + ↑z.volume))
lemma c_smul (A:R) (r:ℝ):
  (cnt A:ℝ≥0)•(r:WithTop ℝ) = ↑(wt A*r):=by simp [Cost.smul_coe,wt]
lemma c_ne (A:R):(cnt A:ℝ≥0)≠0:=by exact_mod_cast (cnt_pos A).ne'
lemma pay_eq_bot {z:Refs S A} {x}:pay z x=⊥ ↔ S.h x=⊤:=by
 simp only [pay,bill,flip_bot,Cost.smul_eq_top,and_iff_right (c_ne _)]
 simp
lemma pay_real (z:Refs S A) {x:S.gen.pt A} {r:ℝ} (h:S.h x = ↑r):
  pay z x = ↑(wt A*(-r+z.charge x-z.volume)):=by
 rw [pay,bill,h,← WithTop.coe_add,← WithTop.coe_add,c_smul,flip_coe]
 congr 1
 ring
lemma pay_bound (z:Refs S A) (x:S.gen.pt A):
  pay z x ≤ ↑(wt A*(z.charge x-z.volume)):=by
 cases e:S.h x with
 | top => rw [pay_eq_bot.mpr e]; exact bot_le
 | coe r =>
   have hr:0≤r:=WithTop.coe_le_coe.mp (e ▸ S.h_nonneg x)
   rw [pay_real _ e,WithBot.coe_le_coe]
   exact mul_le_mul_of_nonneg_left (by linarith) (wt_pos _).le
lemma pay_act (i:A ≅ B) (z:Refs S A) (x:S.gen.pt A):
  pay (z.act i) ((BSD.H2.Device.act _ i x))=pay z x:=by
 classical
 obtain ⟨_,h,k⟩:=((bill_aug (z.act i)).and (bill_aug z)).exists
 rw [pay,pay,h,k,Refs.volume_act,← cnt_iso i]
 erw [S.aug_act]
lemma pay_blk {C:R} (s:SumFrame A B C) (z:Refs S A) (w:Refs S B)
  (x:S.gen.pt A) (y:S.gen.pt B):
  pay (z.blk s w) (BSD.H2.Raw.blk _ s x y)=pay z x+pay w y:=by
 classical
 obtain ⟨_,h,k,l⟩:=((bill_aug (z.blk s w)).and ((bill_aug z).and (bill_aug w))).exists
 rw [pay,pay,pay,h,k,l,← flip_add,smul_add,smul_add (cnt A:ℝ≥0),
  smul_add (cnt B:ℝ≥0),c_smul,c_smul,c_smul,Refs.volume_blk,WithTop.coe_add]
 erw [S.aug_blk,smul_add,← mul_smul,← mul_smul,s.cnt_shareN,s.swap.cnt_shareN, add_add_add_comm]

variable (S) in
def primalWeight:Weight (Mpred S) (Kpred S) (WithBot ℝ) where
 w z x:=pay z (core x).val
 trans {X Y z _ x _ e} h k:=by
  cases ((trans_dual _).mp h).unique (Refs.trans ..)
  cases ((trans_dual _).mp k).unique (ind_trans ..)
  exact pay_act ..
 split h k:=by
  cases ((split_dual _).mp h).unique (Refs.split ..)
  cases ((split_dual _).mp k).unique (ind_split ..)
  exact pay_blk ..
lemma charge_bound (z:Refs S A) (x:Ind S A):
  z.charge x.val ≤ ∑ v∈z.support,P.weight v*dist 0 (z v):=by
 have h:size x≤1:=by simpa using size_mono (show x≤⊤ from le_top)
 rw [Inds.size_eq_vol,← x.isInd.dist_sq] at h
 have t:dist 0 x.val≤1:=by nlinarith
 refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
  ((le_abs_self _).trans (((S.solar _ v).abs_J ..).trans ?_)) (P.pos v).le
 exact mul_le_of_le_one_left dist_nonneg t
lemma pay_ge (z:Refs S A) (x:S.gen.pt A) (r:ℝ):
  ↑r≤pay z x ↔ bill z x ≤ ↑(-r/wt A-z.volume):=by
 have e:(r:WithBot ℝ)=flip ((cnt A:ℝ≥0)•((-r/wt A:ℝ):WithTop ℝ)):=by
  rw [c_smul,mul_div_cancel₀ _ (wt_pos A).ne',flip_coe,neg_neg]
 rw [pay,e,flip_le,Cost.smul_le_iff (c_ne _)]
 conv_rhs =>
  rw [← WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a:=z.volume)),
   ← WithTop.coe_add,sub_add_cancel]
lemma pay_super (z:Refs S A) (x y:S.gen.pt A):
  pay z x+pay z y≤pay z (x⊔y)+pay z (x⊓y):=by
 unfold pay
 rw [← flip_add,← flip_add,flip_le,← smul_add,← smul_add, add_add_add_comm,add_add_add_comm (bill z x),add_comm (bill z (x⊔y))]

 exact Cost.smul_le (add_le_add ((S.isAR _).aug_submod ..) le_rfl) _
lemma pay_zero (z:Refs S A):
  pay z 0 = ↑(wt A * -z.volume):=by simpa using pay_real z (r:=0) (x:=0) (by simp)
lemma pay_one (z:Refs S A):pay z (shift 1 0)=0:=by
 simpa using pay_real z (r:=0) (x:=shift 1 0) (by simp)
def primalDegree (z:M S X):Degree (K S X) where
 toFun x:=pay z (core x).val
 bot:=pay_one _
 top:=by rw [core_top,Inds.val_bot]; exact (pay_zero (A:=X.unop) (S:=S) z).trans_ne WithBot.coe_ne_bot
 bounded:=
  ⟨_,fun x => (pay_bound ..).trans (WithBot.coe_le_coe.mpr
   (mul_le_mul_of_nonneg_left (sub_le_sub_right (charge_bound z (core x)) _) (wt_pos _).le))⟩
 supermodular _ _:=pay_super ..
 closed r:=by
  simp only [pay_ge (S:=S) (A:=X.unop) z]
  exact (((S.isAR _).isExpense_aug _ _).lsc.isClosed_preimage _).preimage Inds.continuous_val
end BSD.H.Bundles.Joint
end CurveBSD
end
end
end
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.H.Bundles.Joint
open H2 SharedCat Opposite
variable {P:H2.Places} {R:Rig} (S:HSystem P R)
structure Seed where
 C:Type
 [cat:SmallCategory C]
 [add:Preadditive C]
 [sums:HasBinaryBiproducts C]
 [mon:MonoidalCategory C]
 [sym:SymmetricCategory C]
 [madd:MonoidalPreadditive C]
 J:Rᵒᵖ ⥤ C
 [Jadd:J.Additive]
 [Jbraid:J.Braided]
 Mark:C → Type
 [order (X):PartialOrder (Mark X)]
 m:Pred Mark
 mark:Pred.Extends (Mpred S) m J
 flex:m.Flexible
 mt:m.Tensor
 mt_spec:mark.Compat (Mtensor S) mt
 zero (X):Mark X
 carry_zero {X Y} (f:X ⟶ Y):m.carry (zero X) f (zero Y)
 zero_spec (A):mark.app 0=zero (J.obj A)
 Cut:C → Type
 [po (X):PartialOrder (Cut X)]
 [bounded (X):BoundedOrder (Cut X)]
 k:Pred Cut
 cut:Pred.Extends (Kpred S) k J
 kflex:k.Flexible
 kt:k.Tensor
 kt_spec:cut.Compat (Ktensor S) kt
 rk {X}:Cut X → ℝ
 ranked:k.Ranked rk
 rk_spec {A} (x:K S A):rk (cut.app x)=mass x
 d:Weight m k (WithBot ℝ)
 d_spec {A} (z:M S A) (x:K S A):
  d.w (mark.app z) (cut.app x)=(primalWeight S).w z x
 induct (p:C → Prop):
  (∀ A,p (J.obj A)) →
  (∀ {X Y Z} (s:SumFrame X Y Z),m.Clear s → k.Clear s → p X → p Y → p Z) →
  ∀ X,p X
noncomputable instance projection2536L77p1:BsdAux.TypeOf (@Seed.cat) := @Seed.cat
noncomputable instance projection2536L77p2:BsdAux.TypeOf (@Seed.add) := @Seed.add
noncomputable instance projection2536L77p3:BsdAux.TypeOf (@Seed.sums) := @Seed.sums
noncomputable instance projection2536L77p4:BsdAux.TypeOf (@Seed.mon) := @Seed.mon
noncomputable instance projection2536L77p5:BsdAux.TypeOf (@Seed.sym) := @Seed.sym
noncomputable instance projection2536L77p6:BsdAux.TypeOf (@Seed.madd) := @Seed.madd
noncomputable instance projection2536L77p7:BsdAux.TypeOf (@Seed.Jadd) := @Seed.Jadd
noncomputable instance projection2536L77p8:BsdAux.TypeOf (@Seed.Jbraid) := @Seed.Jbraid
noncomputable instance projection2536L77p9:BsdAux.TypeOf (@Seed.order) := @Seed.order
noncomputable instance projection2536L77p10:BsdAux.TypeOf (@Seed.po) := @Seed.po
noncomputable instance projection2536L77p11:BsdAux.TypeOf (@Seed.bounded) := @Seed.bounded
lemma seed:Nonempty (Seed S):=by
 let d:=primalHue R
 let u:=Mpred S
 let v:=Kpred S
 have fu:=Column.flexible d u (Mflex S)
 have fv:=Column.flexible d v (Kflex S)
 obtain ⟨mt,mh⟩:=(Column.promotion_generates d u (Mflex S)).tensor fu (Mtensor S)
 obtain ⟨kt,kh⟩:=(Column.promotion_generates d v (Kflex S)).tensor fv (Ktensor S)
 exact ⟨{
  C:=Column d
  J:=Column.j d
  Mark:=Column.points d (M S)
  m:=Column.pred d u
  mark:=Column.promotion d u
  flex:=fu
  mt:=mt
  mt_spec:=mh
  zero:=Column.sectionOf d (fun _ => (0:M S _))
  carry_zero:=Column.section_carry d (fun _ => Refs.carry_zero _)
  zero_spec:=Column.section_single d u _
  Cut:=Column.points d (K S)
  k:=Column.pred d v
  cut:=Column.promotion d v
  kflex:=fv
  kt:=kt
  kt_spec:=kh
  rk:=Column.mass d mass
  ranked:=Column.ranked d (Kranked S)
  rk_spec:=Column.mass_single d v
  d:=Column.weight d (primalWeight S)
  d_spec:=Column.pay_single d (primalWeight S)
  induct p a b:=Column.induction p a
   (fun s h => b s (h.clear _ (Mflex S) _) (h.clear _ (Kflex S) _)) }⟩
variable {S} (p:Seed S)
structure Display where
 G:Type
 [cat:SmallCategory G]
 [ab:Abelian G]
 [length:Length G]
 F:p.C ⥤ G
 [additive:F.Additive]
 chart:p.k.Chart F
 sz {X} (x:p.Cut X):size (chart.sub x)=p.rk x
 generates (Y:G):
  ∃ (X:p.C) (Z:G) (i:Z ⟶ F.obj X) (q:Z ⟶ Y),Mono i∧Epi q
noncomputable instance projection2536L129p1:BsdAux.TypeOf (@Display.cat) := @Display.cat
noncomputable instance projection2536L129p2:BsdAux.TypeOf (@Display.ab) := @Display.ab
noncomputable instance projection2536L129p3:BsdAux.TypeOf (@Display.length) := @Display.length
noncomputable instance projection2536L129p4:BsdAux.TypeOf (@Display.additive) := @Display.additive
lemma Seed.display:Nonempty (Display p):=by
  let:Nonempty p.C:=⟨𝟙_ _⟩
  have sums:p.k.Sums:=by
    intro X Y x y
    let s:SumFrame X Y (X ⊞ Y):=(BinSum.std X Y).fixed
    exact ⟨_,s,p.kflex.split s x y⟩
  obtain ⟨z⟩:=p.ranked.realize sums
  exact ⟨{ G:=z.C
           F:=z.F
           chart:=z.chart
           sz:=z.size_sub
           generates:=z.generates }⟩
namespace Display
open Functor.Monoidal
variable {p} (g:Display p) {X Y Z:p.C} {A B:Rᵒᵖ}
abbrev Pcut:=Pred.subobject g.F
abbrev taut:=Pred.subobjectChart g.F
lemma sub_carry {x:p.Cut X} {y:p.Cut Y} {f}:
  g.Pcut.carry (g.chart.sub x) f (g.chart.sub y) ↔ p.k.carry x f y:=
 g.chart.mapsTo_iff
lemma sub_trans {x:p.Cut X} {y:p.Cut Y} {i:X ≅ Y}:
  g.Pcut.Trans (g.chart.sub x) i (g.chart.sub y) ↔ p.k.Trans x i y:=
 (g.taut.trans_iff).trans (g.chart.trans_iff.symm)
lemma sub_split {x:p.Cut X} {y:p.Cut Y} {z:p.Cut Z} {s}:
  g.Pcut.Split s (g.chart.sub x) (g.chart.sub y) (g.chart.sub z) ↔ p.k.Split s x y z:=
 (g.taut.split_iff).trans (g.chart.split_iff.symm)
lemma induct (r:p.C → Prop) (a : ∀ A,r (p.J.obj A))
  (b : ∀ {X Y Z} (s:SumFrame X Y Z),p.m.Clear s → g.Pcut.Clear s → r X → r Y → r Z):
  ∀ X,r X:=by
 refine p.induct r a (fun s m k => b s m ?_)
 intro c
 obtain ⟨z,rfl⟩:=g.chart.sub.surjective c
 obtain ⟨_,_,h⟩:=k z
 exact ⟨_,_,g.sub_split.mpr h⟩
def mul (a:Subobject (g.F.obj X)) (b:Subobject (g.F.obj Y)):
  Subobject (g.F.obj (X ⊗ Y)):=
 g.chart.sub (p.kt.mul (g.chart.sub.symm a) (g.chart.sub.symm b))
lemma mul_of_sub (x:p.Cut X) (y:p.Cut Y):
  g.mul (g.chart.sub x) (g.chart.sub y)=g.chart.sub (p.kt.mul x y):=by simp [mul]
def tensor:g.Pcut.Tensor where
 mul:=g.mul
 carry {X Y X' Y' x x' y y'}:=by
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective x
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective x'
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective y
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective y'
  simp only [sub_carry,mul_of_sub]; exact p.kt.carry
 one:=g.chart.sub p.kt.one
 unit x:=by
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective x
  rw [mul_of_sub,sub_trans]
  exact p.kt.unit _
 assoc x y z:=by
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective x
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective y
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective z
  rw [mul_of_sub,mul_of_sub,mul_of_sub,mul_of_sub,sub_trans]
  exact p.kt.assoc ..
 braid x y:=by
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective x
  obtain ⟨_,rfl⟩:=g.chart.sub.surjective y
  rw [mul_of_sub,mul_of_sub,sub_trans]
  exact p.kt.braid ..
def cut:K S A ≃o Subobject (g.F.obj (p.J.obj A)):=
 p.cut.app.trans g.chart.sub
lemma cut_def (x:K S A):g.cut x=g.chart.sub (p.cut.app x):=rfl
lemma cut_carry {x:K S A} {y:K S B} {f}:
  g.Pcut.carry (g.cut x) (p.J.map f) (g.cut y) ↔ (Kpred S).carry x f y:=
 g.sub_carry.trans (p.cut.carry ..)
lemma size_cut (x:K S A):size (g.cut x)=mass x:=
 (g.sz _).trans (p.rk_spec x)
lemma cut_mul (x:K S A) (y:K S B):
  g.Pcut.Trans (g.tensor.mul (g.cut x) (g.cut y)) (μIso p.J A B)
   (g.cut ((Ktensor S).mul x y)):=by
 change g.Pcut.Trans (g.mul _ _) _ _
 rw [cut_def,cut_def,cut_def,mul_of_sub,sub_trans]
 exact p.kt_spec.mul x y
lemma tensor_one:g.tensor.one=⊤:=by
 have h:g.Pcut.Trans g.tensor.one (εIso p.J) (g.cut ⊤):=
  g.sub_trans.mpr p.kt_spec.unit
 rw [map_top] at h
 exact h.symm.unique ⟨Subobject.MapsTo.top ..,Subobject.MapsTo.top ..⟩
def left (Y:p.C) (a:Subobject (g.F.obj X)):Subobject (g.F.obj (X ⊗ Y)):=
 g.tensor.mul a ⊤
def right (X:p.C) (b:Subobject (g.F.obj Y)):Subobject (g.F.obj (X ⊗ Y)):=
 g.tensor.mul ⊤ b
lemma cut_left (B:Rᵒᵖ) (x:K S A):
  g.Pcut.Trans (g.left (p.J.obj B) (g.cut x)) (μIso p.J A B) (g.cut (L B x)):=by
 simpa [left,L] using g.cut_mul x (⊤:K S B)
lemma cut_right (A:Rᵒᵖ) (y:K S B):
  g.Pcut.Trans (g.right (p.J.obj A) (g.cut y)) (μIso p.J A B) (g.cut (Rgt A y)):=by
 simpa [right,Rgt] using g.cut_mul (⊤:K S A) y
def raw (z:p.Mark X) (a:Subobject (g.F.obj X)):WithBot ℝ:=
 p.d.w z (g.chart.sub.symm a)
lemma raw_sub (z:p.Mark X) (x:p.Cut X):
  g.raw z (g.chart.sub x)=p.d.w z x:=by simp [raw]
lemma raw_trans {i:X ≅ Y} {z w a b} (h:p.m.Trans z i w) (k:g.Pcut.Trans a i b):
  g.raw w b=g.raw z a:=
 p.d.trans h (g.sub_trans.mp (by simpa))
lemma raw_split {s:SumFrame X Y Z} {x y z a b c}
  (h:p.m.Split s x y z) (k:g.Pcut.Split s a b c):
  g.raw z c=g.raw x a+g.raw y b:=
 p.d.split h (g.sub_split.mp (by simpa))
lemma raw_cut (z:M S A) (x:K S A):
  g.raw (p.mark.app z) (g.cut x)=primalDegree z x:=
 (g.raw_sub ..).trans (p.d_spec ..)
end Display
end BSD.H.Bundles.Joint
end CurveBSD
end
section
open CategoryTheory
open CurveBSD CategoryTheory Filter
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD
open SharedCat
namespace H2.Pred
variable {C G:Type} [SmallCategory C] [Preadditive C] [SmallCategory G] [Abelian G]
 {X Y Z:C} (F:C ⥤ G) [F.Additive] {i:X ≅ Y} {s:SumFrame X Y Z}
lemma trans_top:(subobject F).Trans ⊤ i ⊤:=
 ⟨Subobject.MapsTo.top ..,Subobject.MapsTo.top ..⟩
lemma trans_bot:(subobject F).Trans ⊥ i ⊥:=
 ⟨Subobject.MapsTo.bot ..,Subobject.MapsTo.bot ..⟩
lemma split_top:(subobject F).Split s ⊤ ⊤ ⊤:=by
 constructor <;> exact Subobject.MapsTo.top ..
lemma split_bot:(subobject F).Split s ⊥ ⊥ ⊥:=by
 constructor <;> exact Subobject.MapsTo.bot ..
variable {F}
lemma Trans.inf {a b a' b'} (h:(subobject F).Trans a i b)
  (k:(subobject F).Trans a' i b'):
  (subobject F).Trans (a⊓a') i (b⊓b'):=
 ⟨Subobject.MapsTo.inf h.hom k.hom,Subobject.MapsTo.inf h.inv k.inv⟩
lemma Split.inf {a b c a' b' c'} (h:(subobject F).Split s a b c)
  (k:(subobject F).Split s a' b' c'):
  (subobject F).Split s (a⊓a') (b⊓b') (c⊓c'):=
 ⟨Subobject.MapsTo.inf h.fst k.fst,Subobject.MapsTo.inf h.snd k.snd,
  Subobject.MapsTo.inf h.inl k.inl,Subobject.MapsTo.inf h.inr k.inr⟩
lemma Trans.sup {a b a' b'} (h:(subobject F).Trans a i b)
  (k:(subobject F).Trans a' i b'):
  (subobject F).Trans (a⊔a') i (b⊔b'):=
 ⟨Subobject.MapsTo.sup h.hom k.hom,Subobject.MapsTo.sup h.inv k.inv⟩
lemma Split.sup {a b c a' b' c'} (h:(subobject F).Split s a b c)
  (k:(subobject F).Split s a' b' c'):
  (subobject F).Split s (a⊔a') (b⊔b') (c⊔c'):=
 ⟨Subobject.MapsTo.sup h.fst k.fst,Subobject.MapsTo.sup h.snd k.snd,
  Subobject.MapsTo.sup h.inl k.inl,Subobject.MapsTo.sup h.inr k.inr⟩
lemma Trans.push_eq {a b} (h:(subobject F).Trans a i b):
  a.push (F.map i.hom)=b:=
 ((subobjectChart F).trans_iff.mp h).symm
lemma Split.sum_eq {a b c} (h:(subobject F).Split s a b c):
  (s.image F).bin.subobj a b=c:=
 ((subobjectChart F).split_iff.mp h).symm
lemma Split.left_eq {a b c} (h:(subobject F).Split s a b c):
  c.push (F.map s.fst)=a:=by
 rw [← h.sum_eq]
 exact (s.image F).bin.push_fst ..
lemma Split.right_eq {a b c} (h:(subobject F).Split s a b c):
  c.push (F.map s.snd)=b:=h.swap.left_eq
variable [Length G]
lemma Trans.size_eq {a b} (h:(subobject F).Trans a i b):size b=size a:=by
 rw [← h.push_eq,size_push_of_mono]
lemma Split.size_eq {a b c} (h:(subobject F).Split s a b c):
  size c=size a+size b:=by
 rw [← h.sum_eq]
 exact (len_iso (((s.image F).bin.subSum a b).iso (BinSum.std ..))).trans (len_biprod ..)
end H2.Pred
namespace H.Bundles.Joint.Display
open H2 Opposite
open Filter Filter Topology
private lemma sep {x y:WithBot ℝ} {r:ℝ} (h:x+y<r):
  ∃ s:ℝ,x<s∧y < ↑(r-s):=by
 cases y with
 | bot =>
   cases x with
   | bot => exact ⟨0,WithBot.bot_lt_coe _,WithBot.bot_lt_coe _⟩
   | coe a => exact ⟨a+1,WithBot.coe_lt_coe.mpr (by linarith),WithBot.bot_lt_coe _⟩
 | coe b =>
   cases x with
   | bot => exact ⟨r-b-1,WithBot.bot_lt_coe _,WithBot.coe_lt_coe.mpr (by linarith)⟩
   | coe a =>
     rw [← WithBot.coe_add,WithBot.coe_lt_coe] at h
     exact ⟨(a+r-b)/2,WithBot.coe_lt_coe.mpr (by linarith),WithBot.coe_lt_coe.mpr (by linarith)⟩
private lemma closed_add {α:Type*} [TopologicalSpace α] {f g:α → WithBot ℝ}
  (hf : ∀ r:ℝ,IsClosed {a | ↑r≤f a})
  (hg : ∀ r:ℝ,IsClosed {a | ↑r≤g a}) (r:ℝ):
  IsClosed {a | ↑r≤f a+g a}:=by
 rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
 intro a h
 obtain ⟨s,hs,ht⟩:=sep (lt_of_not_ge (show ¬ ↑r≤f a+g a from h))
 filter_upwards [(hf s).isOpen_compl.mem_nhds hs.not_ge,
  (hg (r-s)).isOpen_compl.mem_nhds ht.not_ge] with b h k
 have lh:f b<s:=lt_of_not_ge h
 have lk:g b < ↑(r-s):=lt_of_not_ge k
 exact (show f b+g b<r by
  simpa only [← WithBot.coe_add,add_sub_cancel] using (add_le_add lh.le le_rfl).trans_lt
   ((WithBot.add_lt_add_iff_left WithBot.coe_ne_bot).mpr lk)).not_ge
private lemma retract {α β:Type*} [UniformSpace α] [UniformSpace β]
  [CompleteSpace β] {f:α → β} {g:β → α}
  (hf:UniformContinuous f) (hg:Continuous g)
  (e:Function.LeftInverse g f):CompleteSpace α:=by
 constructor
 intro l h
 obtain ⟨x,k⟩:=CompleteSpace.complete (h.map hf)
 have a:map g (map f l)≤𝓝 (g x):=(map_mono k).trans (hg.tendsto x)
 exact ⟨_,by simpa [map_map,e.id] using a⟩
variable {P:H2.Places} {R:Rig} {S:HSystem P R} {p:Seed S}
 (g:Display p) {X Y Z:p.C} {A B:Rᵒᵖ}
lemma dist_cut (x y:K S A):
  dist (g.cut x) (g.cut y)=wt A.unop*dist x y:=by
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq,← g.cut.map_sup,← g.cut.map_inf,
  size_cut,size_cut,mass,mass,mul_sub]
lemma cut_uc:UniformContinuous (g.cut (A:=A)):=
 (LipschitzWith.of_dist_le_mul (K:=⟨wt A.unop,(wt_pos _).le⟩)
  (fun _ _ => (g.dist_cut ..).le)).uniformContinuous
lemma inv_uc:UniformContinuous (g.cut (A:=A)).symm:=
 (LipschitzWith.of_dist_le_mul (K:=⟨_,inv_nonneg.mpr (wt_pos A.unop).le⟩)
  (fun x y => by
   change _≤_⁻¹*_
   rw [← mul_le_mul_iff_right₀ (wt_pos A.unop),
    mul_inv_cancel_left₀ (wt_pos A.unop).ne',← g.dist_cut]
   simp)).uniformContinuous
lemma completeSpace : ∀ X,CompleteSpace (Subobject (g.F.obj X)):=by
 refine g.induct _ ?_ ?_
 · intro A
   exact retract g.inv_uc g.cut_uc.continuous (g.cut.apply_symm_apply)
 · intro X Y Z s _ h _ _
   let t:=(s.image g.F).bin
   refine retract ((lipschitzWith_push t.fst).uniformContinuous.prodMk
     (lipschitzWith_push t.snd).uniformContinuous)
    (g:=fun p => t.subobj p.1 p.2) ?_ ?_
   · exact ((continuous_push _).comp continuous_fst).sup
      ((continuous_push _).comp continuous_snd)
   · intro c
     change t.subobj (c.push (g.F.map s.fst)) (c.push (g.F.map s.snd))=c
     obtain ⟨_,_,e⟩:=h c
     rw [e.left_eq,e.right_eq]
     exact e.sum_eq
instance:Length.Complete g.G:=by
 apply Length.Complete.of_completeSpace
 intro Y
 obtain ⟨X,Z,i,q,_,_⟩:=g.generates Y
 have:=g.completeSpace X
 have:=retract (lipschitzWith_push i).uniformContinuous (continuous_pull i)
  (Subobject.pull_push_of_mono i)
 exact retract (lipschitzWith_pull q).uniformContinuous (continuous_push q)
  (Subobject.push_pull_of_epi q)
private def HasDeg (X:p.C):Prop:=
 ∀ z:p.Mark X, ∃ d:Degree (Subobject (g.F.obj X)), ∀ a,g.raw z a=d a
private lemma hasDeg_single (A:Rᵒᵖ):g.HasDeg (p.J.obj A):=by
 intro z
 obtain ⟨w,rfl⟩:=p.mark.app.surjective z
 let d:=primalDegree w
 refine ⟨{
  toFun:=fun a => d (g.cut.symm a)
  bot:=by simp
  top:=by simpa using d.top
  bounded:=d.bounded.imp fun _ h a => h _
  supermodular:=fun a b => by
   rw [g.cut.symm.map_inf,g.cut.symm.map_sup]
   exact d.supermodular ..
  closed:=fun r => (d.closed r).preimage g.inv_uc.continuous
  }, ?_⟩
 intro a
 change _=d (g.cut.symm a)
 obtain ⟨x,rfl⟩:=g.cut.surjective a
 rw [g.cut.symm_apply_apply,g.raw_cut]
private lemma hasDeg_split (s:SumFrame X Y Z)
  (hm:p.m.Clear s) (hc:g.Pcut.Clear s) (hx:g.HasDeg X) (hy:g.HasDeg Y):
  g.HasDeg Z:=by
 intro z
 obtain ⟨x,y,hs⟩:=hm z
 obtain ⟨d,hd⟩:=hx x
 obtain ⟨e,he⟩:=hy y
 have r {a b c} (h:g.Pcut.Split s a b c):g.raw z c=d a+e b:=by
  rw [g.raw_split hs h,hd,he]
 have formula (c):
   g.raw z c=d (c.push (g.F.map s.fst))+e (c.push (g.F.map s.snd)):=by
  obtain ⟨_,_,h⟩:=hc c
  rw [h.left_eq,h.right_eq,r h]
 refine ⟨⟨g.raw z,?_,?_,?_,?_,?_⟩,fun _ => rfl⟩
 · simp [r (Pred.split_bot g.F)]
 · rw [r (Pred.split_top _)]
   exact WithBot.add_ne_bot.mpr ⟨d.top,e.top⟩
 · obtain ⟨l,hl⟩:=d.bounded
   obtain ⟨m,hm⟩:=e.bounded
   exact ⟨l+m,fun c => by rw [formula,WithBot.coe_add]; exact add_le_add (hl _) (hm _)⟩
 · intro c t
   obtain ⟨_,_,h⟩:=hc c
   obtain ⟨_,_,k⟩:=hc t
   rw [r h,r k,r (h.inf k),r (h.sup k)]
   conv_lhs => rw [add_add_add_comm]
   conv_rhs => rw [add_add_add_comm]
   exact add_le_add (d.supermodular ..) (e.supermodular ..)
 · intro a
   simp only [formula]
   exact closed_add (fun t => (d.closed t).preimage (continuous_push _))
    (fun t => (e.closed t).preimage (continuous_push _)) a
private lemma hasDeg : ∀ X,g.HasDeg X:=
 g.induct _ g.hasDeg_single g.hasDeg_split
def deg (z:p.Mark X):Degree (Subobject (g.F.obj X)):=(g.hasDeg X z).choose
lemma deg_eq (z:p.Mark X) (a):
  g.deg z a=g.raw z a:=((g.hasDeg X z).choose_spec a).symm
lemma deg_split {s:SumFrame X Y Z} {x y z a b c}
  (h:p.m.Split s x y z) (k:g.Pcut.Split s a b c):
  g.deg z c=g.deg x a+g.deg y b:=by
 simpa only [deg_eq] using g.raw_split h k
lemma deg_trans {i:X ≅ Y} {x y a b}
  (h:p.m.Trans x i y) (k:g.Pcut.Trans a i b):
  g.deg y b=g.deg x a:=by
 simpa only [deg_eq] using g.raw_trans h k
lemma deg_cut (z:M S A) (x:K S A):
  g.deg (p.mark.app z) (g.cut x)=pay z (core x).val:=by
 rw [deg_eq,raw_cut]
 rfl
lemma rat_cut (z:M S A) (x:K S A):
  (g.deg (p.mark.app z)).Rat (g.cut x) ↔ S.h (core x).val≠⊤:=by
 rw [Degree.Rat,deg_cut,Ne]
 erw [pay_eq_bot]
lemma rat_split {s:SumFrame X Y Z} {x y z a b c}
  (h:p.m.Split s x y z) (k:g.Pcut.Split s a b c):
  (g.deg z).Rat c ↔ (g.deg x).Rat a∧(g.deg y).Rat b:=by
 rw [Degree.Rat,g.deg_split h k,WithBot.add_ne_bot]; rfl
lemma rat_iff (x y:p.Mark X) (a):(g.deg x).Rat a ↔ (g.deg y).Rat a:=by
 revert x y a
 induction X using g.induct with
 | a A =>
   intro x y a
   obtain ⟨_,rfl⟩:=p.mark.app.surjective x
   obtain ⟨_,rfl⟩:=p.mark.app.surjective y
   obtain ⟨_,rfl⟩:=g.cut.surjective a
   rw [rat_cut,rat_cut]
 | b s m c h k =>
   intro x y a
   obtain ⟨_,_,hx⟩:=m x
   obtain ⟨_,_,hy⟩:=m y
   obtain ⟨_,_,ha⟩:=c a
   rw [g.rat_split hx ha,g.rat_split hy ha]
   exact and_congr (h ..) (k ..)
end H.Bundles.Joint.Display
namespace H.Bundles.Joint
open H2
variable {P:H2.Places} {R:Rig} {S:HSystem P R} {p:Seed S}
 (g:Display p) {X Y Z:p.C} {A B:Rᵒᵖ}
lemma Seed.split_zero (p:Seed S) {X Y Z:p.C} (s:SumFrame X Y Z):
  p.m.Split s (p.zero _) (p.zero _) (p.zero _):=
 ⟨p.carry_zero _,p.carry_zero _,p.carry_zero _,p.carry_zero _⟩
namespace Display
lemma base_top (X:p.C):g.deg (p.zero X) ⊤=0:=by
 induction X using g.induct with
 | a A =>
   rw [← p.zero_spec, ← TopHomClass.map_top (g.cut (A:=A)),deg_cut,core_top,Inds.val_bot]
   erw [pay_zero]
   change ↑(_ * -Refs.volume (0:Refs S A.unop))=(0:WithBot ℝ)
   simp
 | b s _ _ h k =>
   rw [g.deg_split (p.split_zero s) (Pred.split_top _),h,k,zero_add]
lemma base_nonpos (X:p.C) (a):g.deg (p.zero X) a≤0:=by
 induction X using g.induct with
 | a A =>
   obtain ⟨_,rfl⟩:=g.cut.surjective a
   rw [← p.zero_spec,deg_cut]
   exact (pay_bound (0:Refs S _) _).trans (by simp)
 | b s _ c h k =>
   obtain ⟨_,_,ha⟩:=c a
   rw [g.deg_split (p.split_zero s) ha]
   exact add_nonpos (h _) (k _)
end Display
end H.Bundles.Joint
end BSD
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Filter MeasureTheory Set
namespace BSD.H2
open CAT Raw P2
variable {G:Rig} {A B:G}
structure Chance (X:Raw G) (A:G) where
 val:X.pt A
 nonneg:0≤val
 le : val ≤ shift 1 0
namespace Chance
variable {X:Raw G}
lemma rank_mem (x:Chance X A):vol x.val∈Icc 0 1:=
 ⟨by simpa using vol_mono x.nonneg,by simpa using vol_mono x.le⟩
def sd (x:Chance X A):ℝ:=
 dist x.val (shift (vol x.val) 0)
lemma sd_nonneg (x:Chance X A):0≤x.sd:=dist_nonneg
def ofInd (x:Inds (X.pt A)):Chance X A:=
 ⟨x.val,x.nonneg,x.le⟩
@[simp] theorem val_ofInd (x:Inds (X.pt A)):(ofInd x).val=x.val:=rfl
variable [X.Geo] [X.Conical]
def twice (x:Chance X A):Chance X (A ⊗ A) where
 val:=scale (1/2) ((Device.ten _ x.val x.val))
 nonneg:=scale_nonneg _ (by simpa using ten_mono x.nonneg x.nonneg)
 le:=by
  apply (scale_mono _ (ten_mono x.le x.le)).trans
  rw [shift_ten,ten_shift,ten_zero_zero,shift_shift,scale_shift (by norm_num)]
  norm_num
@[simp] theorem vol_twice (x:Chance X A):vol x.twice.val=vol x.val:=by
 unfold twice
 rw [vol_scale (by norm_num),vol_ten]
 ring
section
variable [X.Factor]
lemma sd_twice (x:Chance X A):x.twice.sd^2=x.sd^2/2:=by
 let z:X.pt A:=shift (vol x.val) 0
 have k:shift (vol x.twice.val) 0=scale (1/2) ((Device.ten _ z z)):=by
  unfold z
  rw [shift_ten,ten_shift,ten_zero_zero,shift_shift,vol_twice,scale_shift (by norm_num),
   show (1/2:ℝ)*(_+_)=vol x.val by ring]
  simp
 have h:vol z=vol x.val:=by simp [z]
 rw [sd,k,twice,dist_scale_scale (by norm_num),mul_pow,dist_ten_sq,Factor.eq,h]
 change _=dist _ z^2/2
 ring
lemma sd_mul_twice (x:Chance X A) (y:Chance X B):
  x.twice.sd*y.twice.sd=x.sd*y.sd/2:=by
 apply (sq_eq_sq₀ (mul_nonneg x.twice.sd_nonneg y.twice.sd_nonneg)
  (div_nonneg (mul_nonneg x.sd_nonneg y.sd_nonneg) (by norm_num))).mp
 rw [mul_pow,sd_twice,sd_twice]
 ring
end
end Chance
section
open CurveBSD.BSD.H2.Chance
variable {X:Raw G}
variable [X.Geo] [X.Conical]
variable [X.Factor]
lemma Raw.score_pair_cyl (x:X.pt A) (y:X.pt B):
  (score ((Device.ten _ x 0))).pair (score ((Device.ten _ 0 y)))=(score x).law.prod (score y).law:=by
 apply Score.ext_real_rect
 intro a b
 rw [Score.pair_rect,level_score,level_score,threshold_ten_zero,threshold_zero_ten,
  ← indRect,size_indRect,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
 rw [← level_score,← level_score,← Score.law_Ici,← Score.law_Ici]
 rfl
end
namespace Chance
variable {X:Raw G}
variable [X.Geo] [X.Conical]
section
variable [X.Factor]
end
variable [X.AllTight]
private def row (x:Chance X A) (B:G):=
 score ((Device.ten _ x.val (0:X.pt B)))
private def col (A:G) (y:Chance X B):=
 score ((Device.ten _ (0:X.pt A) y.val))
private lemma support (x:Chance X A) (y:Chance X B):
  ∀ᵐ z ∂(row x B).pair (col A y),z∈(Icc 0 1 ×ˢ Icc 0 1):=by
 have h := @Score.Grid.fst _ _ _ _ _ (row x B) (col A y)
 have k := @Score.Grid.snd _ _ _ _ _ (row x B) (col A y)
 have x0:0≤row x B:=
  score_nonneg.mpr (by simpa using ten_mono x.nonneg (le_refl (0:X.pt B)))
 have y0:0≤col A y:=
  score_nonneg.mpr (by simpa using ten_mono (le_refl (0:X.pt A)) y.nonneg)
 have x1:row x B≤Score.const 1:=
  score_le_const.mpr (by simpa [shift_ten] using ten_mono x.le (le_refl (0:X.pt B)))
 have y1:col A y≤Score.const 1:=
  score_le_const.mpr (by simpa [ten_shift] using ten_mono (le_refl (0:X.pt A)) y.le)
 filter_upwards [(Score.Grid.zero.le_iff h).mp x0,(Score.Grid.zero.le_iff k).mp y0,
   (h.le_iff (.const _)).mp x1,(k.le_iff (.const _)).mp y1]
  with z hx hy hx' hy' using ⟨⟨hx,hx'⟩,hy,hy'⟩
def win (b:Bool) (p q:ℝ):ℝ:=
 if b then p+q-p*q else p*q
def slope (b:Bool) (p:ℝ):ℝ:=
 if b then 1-p else p
def intercept (b:Bool) (p q:ℝ):ℝ:=
 if b then p*q else -(p*q)
variable (b:Bool)
lemma win_comm (p q:ℝ):win b p q=win b q p:=by
 simp [win,mul_comm,add_comm]
lemma slope_mem {p:ℝ} (hp:p∈Icc 0 1):slope b p∈Icc 0 1:=by
 unfold slope
 split
 · exact CAT.in_flip hp
 · exact hp
omit [X.Geo] [X.Conical] [X.AllTight] in
theorem slope_nonneg (x : Chance X A) : 0 ≤ slope b (vol x.val) :=
 (slope_mem b x.rank_mem).1
private lemma win_mono_left {p p' q:ℝ} (h:p≤p') (k:q∈Icc 0 1):
  win b p q≤win b p' q:=by
 have e:win b p' q-win b p q=(p'-p)*slope b q:=by
  unfold win slope; split <;> ring
 rw [← sub_nonneg,e]
 exact mul_nonneg (sub_nonneg.mpr h) (slope_mem b k).1
private lemma win_mono:
  MonotoneOn (fun z => win b z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1):=by
 rintro ⟨p,q⟩ ⟨-,hq⟩ ⟨p',q'⟩ ⟨hp',-⟩ ⟨h,k⟩
 refine (win_mono_left b h hq).trans ?_
 dsimp only
 rw [win_comm,win_comm b p' q']
 exact win_mono_left b k hp'
private lemma win_mem {z} (hz:z∈(Icc 0 1 ×ˢ Icc 0 1)):
  win b z.1 z.2∈Icc 0 1:=by
 have h₀:((0,0):ℝ×ℝ)∈(Icc 0 1 ×ˢ Icc 0 1):=by simp
 have h₁:((1,1):ℝ×ℝ)∈(Icc 0 1 ×ˢ Icc 0 1):=by simp
 constructor
 · simpa [win] using win_mono b h₀ hz ⟨hz.1.1,hz.2.1⟩
 · simpa [win] using win_mono b hz h₁ ⟨hz.1.2,hz.2.2⟩
private def offset (b:Bool) (a:ℝ):ℝ:=
 if b then 0 else -a
private lemma offer_le {q:ℝ} (hq:q∈Icc 0 1) (a p:ℝ):
  min p a+offset b a+slope b a*q≤win b p q:=by
 let t:=min p a
 have h:=(slope_mem b hq)
 have h₁:=mul_le_mul_of_nonneg_right (show t≤p from min_le_left ..) h.1
 have h₂:=mul_le_mul_of_nonneg_right (show t≤a from min_le_right ..) (sub_nonneg.mpr h.2)
 change t+_+_≤_
 unfold offset slope win
 unfold slope at h₁ h₂
 split <;> rename_i k <;> simp [k] at h₁ h₂ <;> linarith only [h₁,h₂]
private lemma win_lub {z} (hz:z∈(Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)):
  IsLUB (range fun a:Icc (0:ℝ) 1 => min z.1 (a:ℝ)+offset b a+slope b a*z.2)
   (win b z.1 z.2):=by
 constructor
 · rintro _ ⟨a,rfl⟩
   exact offer_le b hz.2 ..
 · intro t ht
   apply le_trans _ (ht (mem_range_self (⟨z.1,hz.1⟩:Icc (0:ℝ) 1)))
   simp only [offset,slope,win,min_self]
   split <;> exact le_of_eq (by ring)
variable (x:Chance X A) (y:Chance X B)
private lemma grid_exists:
  ∃ z:X.pt (A ⊗ B),
   (row x B).Grid (col A y) (score z) (fun p => win b p.1 p.2):=by
 have m:Continuous (fun p:ℝ×ℝ => win b p.1 p.2):=by
  cases b <;> simp [win] <;> fun_prop
 obtain ⟨f,h⟩:=Score.Grid.exists_of_monotoneOn m.aemeasurable (support x y) (win_mono b)
 have fb:f.Bounded:=
  ⟨0,1,((Score.Grid.const _).le_iff h).mpr
    ((support x y).mono fun _ hp => (win_mem b hp).1),
   (h.le_iff (.const _)).mpr
    ((support x y).mono fun _ hp => (win_mem b hp).2)⟩
 obtain ⟨z,rfl⟩:=exists_score fb.l2
 exact ⟨_,h⟩
def cross:X.pt (A ⊗ B):=
 (grid_exists b x y).choose
private lemma grid_cross:
  (row x B).Grid (col A y) (score (cross b x y)) (fun p => win b p.1 p.2):=
 (grid_exists b x y).choose_spec
private lemma score_ten (x:X.pt A) (y:X.pt B):
  score ((Device.ten _ x y))=score ((Device.ten _ x 0))+score ((Device.ten _ 0 y)):=by
 rw [← score_plus,plus_cyl]
omit [X.AllTight] in
private lemma score_left_scale (a:ℝ):
  score ((Device.ten _ (scale a x.val) (0:X.pt B)))=(row x B).scale a:=by
 rw [row,← score_scale,← ten_scale]
 simp
omit [X.AllTight] in
private lemma score_right_scale (a:ℝ):
  score ((Device.ten _ (0:X.pt A) (scale a y.val)))=(col A y).scale a:=by
 rw [col,← score_scale,← ten_scale]
 simp
section Envelope
private def base (a:ℝ):X.pt A:=
 shift (offset b a) (x.val⊓shift a 0)
private def offer (a:Icc (0:ℝ) 1):X.pt (A ⊗ B):=
 (Device.ten _ (base b x a) (scale (slope b a) y.val))
private lemma grid_offer (a:Icc (0:ℝ) 1):
  (row x B).Grid (col A y) (score (offer b x y a))
   (fun z => min z.1 (a:ℝ)+offset b a+slope b a*z.2):=by
 rw [offer,base,score_ten,score_right_scale,shift_ten,inf_ten,shift_ten,ten_zero_zero,
  score_shift,score_inf,score_scalar]
 exact ((Score.Grid.fst.inf (.const _)).shift _).add (.scale .snd (slope_mem b a.property).1)
private lemma score_lub:
  IsLUB (range fun a => score (offer b x y a)) (score (cross b x y)):=by
 refine (grid_cross b x y).isLUB (grid_offer b x y) ?_
  ((support x y).mono fun _ hz => win_lub b hz)
 refine Eventually.of_forall fun z => ?_
 cases b <;> simp [offset,slope] <;> fun_prop
private lemma offer_le_cross (a:Icc (0:ℝ) 1):
  offer b x y a≤cross b x y:=
 score_le_score.mp ((score_lub b x y).1 (mem_range_self a))
private lemma cross_le {z} (h : ∀ a,offer b x y a≤z):
  cross b x y≤z:=by
 apply score_le_score.mp
 apply (score_lub b x y).2
 rintro _ ⟨a,rfl⟩
 exact score_mono (h a)
private lemma offer_braid (a:Icc (0:ℝ) 1):
  (Device.act _ (β_ B A) (offer b y x a))≤cross b x y:=by
 have g:(row x B).Grid (col A y) (score ((Device.act _ (β_ B A) (offer b y x a))))
   (fun z => slope b a*z.1+(min z.2 (a:ℝ)+offset b a)):=by
  rw [offer,Device.act_braid,base,score_ten,score_left_scale,ten_shift,ten_inf,
   ten_shift,ten_zero_zero,score_shift,score_inf,score_scalar]
  exact (Score.Grid.fst.scale (slope_mem b a.property).1).add
   ((Score.Grid.snd.inf (.const _)).shift _)
 apply score_le_score.mp
 apply (g.le_iff (grid_cross b x y)).mpr
 filter_upwards [support x y] with z hz
 rw [add_comm,win_comm]
 exact offer_le b hz.1 ..
omit [X.Geo] [X.Conical] [X.AllTight] in
private lemma undo (z:X.pt (A ⊗ B)):(Device.act _ (β_ B A) ((Device.act _ (β_ A B) z)))=z:=by
 have h:β_ B A=(β_ A B).symm:=
  Iso.ext (SymmetricCategory.braiding_swap_eq_inv_braiding A B)
 rw [h,Device.symm_act_act]
private lemma cross_le_braid:
  cross b x y≤(Device.act _ (β_ B A) (cross b y x)):=
 cross_le _ _ _ fun a => by
  simpa only [undo] using X.act_mono (β_ B A) (offer_braid b y x a)
lemma cross_braid:
  (Device.act _ (β_ A B) (cross b x y))=cross b y x:=
 le_antisymm
  (by simpa only [undo] using X.act_mono (β_ A B) (cross_le_braid b x y))
  (cross_le_braid b y x)
end Envelope
variable [X.Factor]
lemma vol_cross:vol (cross b x y)=win b (vol x.val) (vol y.val):=by
 rw [← trace_score,(grid_cross b x y).trace,row,col]
 have f:=score_l2 ((Device.ten _ x.val (0:X.pt B)))
 have g:=score_l2 ((Device.ten _ (0:X.pt A) y.val))
 cases b
 · simp only [win,Bool.false_eq_true,↓reduceIte]
   rw [← Score.inner,inner_score,pair_ten]
   simp
 · simp only [win,↓reduceIte]
   rw [integral_sub (f:=fun p:ℝ×ℝ => p.1+p.2)
     ((f.l1.fst _).add (g.l1.snd _)) (f.integrable_mul g),
    integral_add (f.l1.fst _) (g.l1.snd _),
    ← Score.Grid.fst.trace,← Score.Grid.snd.trace,
    ← Score.inner,trace_score,trace_score,inner_score,pair_ten]
   simp
lemma cross_twice:
  let c:=(Device.act _ (α_ A B B) (((Device.ten _ (cross b x y) 0))))
  cross b x y.twice=mid c ((Device.act _ ((A ◁ᵢ (β_ B B))) c)):=by
 dsimp only
 suffices h : cross b x y.twice ≤ mid ((Device.act _ (α_ A B B) (((Device.ten _ (cross b x y) 0)))))
   ((Device.act _ ((A ◁ᵢ (β_ B B))) (((Device.act _ (α_ A B B) (((Device.ten _ (cross b x y) 0)))))))) by
  rcases h.eq_or_lt with h|h
  · exact h
  have v:=vol_strictMono h
  simp [vol_mid,vol_cross] at v
 apply cross_le
 intro a
 have lo:=X.act_mono (α_ A B B) (ten_mono (offer_le_cross b x y a)
  (le_refl (0:X.pt B)))
 apply le_trans _ (mid_mono lo (X.act_mono (A ◁ᵢ (β_ B B)) lo))
 have t:y.twice.val=mid ((Device.ten _ y.val 0)) ((Device.ten _ 0 y.val)):=by
  rw [← ten_mid,mid_comm y.val 0,mid,mix_zero_eq_scale in_half,ten_scale]
  rfl
 rw [offer,offer,Device.act_assoc,Device.act_whiskerLeft,Device.act_braid,
  ← ten_mid,mid_self,t,scale_mid,← ten_scale,← ten_scale]
 simp
def linear:X.pt (A ⊗ B):=
 shift (intercept b (vol x.val) (vol y.val))
  ((Device.ten _ (scale (slope b (vol y.val)) x.val) (scale (slope b (vol x.val)) y.val)))
omit [X.Factor] in
lemma variance:
  (∫ t,(t-vol x.val)^2 ∂(score x.val).law)=x.sd^2:=by
 rw [sd,← d₂_score,score_scalar,
  ← Score.pair_fst (score x.val) (score x.val),integral_map (by fun_prop) (by fun_prop),
  (Score.Grid.fst (g:=score x.val)).d₂ (.const _),
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
lemma dist_linear:
  dist (cross b x y) (linear b x y)=x.sd*y.sd:=by
 let p:=vol x.val
 let q:=vol y.val
 have g:(row x B).Grid (col A y) (score (linear b x y))
   (fun z => slope b q*z.1+slope b p*z.2+intercept b p q):=by
  rw [linear,score_shift,score_ten,score_left_scale,score_right_scale]
  exact ((Score.Grid.fst.scale (slope_nonneg b y)).add
   (.scale .snd (slope_nonneg b x))).shift _
 have e (u v:ℝ):
   (win b u v-(slope b q*u+slope b p*v+intercept b p q))^2 =
    (u-p)^2*(v-q)^2:=by
  unfold win slope intercept; split <;> ring
 rw [← d₂_score,(grid_cross b x y).d₂ g,row,col,score_pair_cyl]
 simp only [e]
 rw [integral_prod_mul (fun u => (u-vol x.val)^2) (fun v => (v-vol y.val)^2),
  variance,variance,← mul_pow,Real.sqrt_sq (mul_nonneg x.sd_nonneg y.sd_nonneg)]
omit [X.Factor] in
lemma cross_and_le:
  cross false x y≤(Device.ten _ x.val 0)⊓(Device.ten _ 0 y.val):=by
 rw [← score_le_score,score_inf]
 apply ((grid_cross false x y).le_iff (Score.Grid.fst.inf .snd)).mpr
 filter_upwards [support x y] with z hz
 exact le_min (mul_le_of_le_one_right hz.1.1 hz.2.2)
  (mul_le_of_le_one_left hz.2.1 hz.1.2)
omit [X.Factor] in
lemma le_cross_or:
  (Device.ten _ x.val 0)⊔(Device.ten _ 0 y.val)≤cross true x y:=by
 rw [← score_le_score,score_sup]
 apply ((Score.Grid.fst.sup .snd).le_iff (grid_cross true x y)).mpr
 filter_upwards [support x y] with z hz
 change max z.1 z.2≤z.1+z.2-z.1*z.2
 apply max_le
 · linarith only [mul_le_of_le_one_left hz.2.1 hz.1.2]
 · linarith only [mul_le_of_le_one_right hz.1.1 hz.2.2]
lemma cross_ind_and (x:Inds (X.pt A)) (y:Inds (X.pt B)):
  cross false (ofInd x) (ofInd y)=(Device.ten _ x.val 0)⊓(Device.ten _ 0 y.val):=by
 refine (near _ _).eq_of_vol (cross_and_le ..) ?_
 rw [vol_cross]
 exact (size_indRect x y).symm
lemma cross_ind_or (x:Inds (X.pt A)) (y:Inds (X.pt B)):
  cross true (ofInd x) (ofInd y)=(Device.ten _ x.val 0)⊔(Device.ten _ 0 y.val):=by
 symm
 refine (near _ _).eq_of_vol (le_cross_or (ofInd x) (ofInd y)) ?_
 have h:=vol_modular ((Device.ten _ x.val 0)) ((Device.ten _ 0 y.val))
 rw [← cross_ind_and] at h
 simp [vol_cross,win] at h ⊢
 linarith only [h]
end Chance
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Filter Topology
namespace BSD.H2
open CAT Raw
variable {P:Places} {G:Rig} {A B:G}
namespace Raw
variable {X:Raw G}
def rdisp (z:X.pt A):=
 dist ((Device.ten _ z 0)) ((Device.ten _ 0 z))
lemma rdisp_nonneg (z:X.pt A):0≤rdisp z:=dist_nonneg
variable [X.Geo]
lemma rdisp_eq (z:X.pt A):
  rdisp z^2=2*dist 0 z^2-2*cross 0 z 0 z:=by
 rw [rdisp,dist_ten_sq,cross_flip_left,dist_comm z]
 ring
lemma rdisp_ten (z:X.pt A) (w:X.pt B):
  rdisp ((Device.ten _ z w))^2=rdisp z^2+rdisp w^2:=by
 rw [rdisp_eq,rdisp_eq,rdisp_eq,norm_ten_sq,← X.ten_zero_zero A B,
  cross_ten_left,cross_ten_right,cross_ten_right,cross_comm 0 w 0 z]
 ring
end Raw
namespace HeightSystem
abbrev Refs (S:HeightSystem P G) (A:G) := ∀ v,(S.loc v).pt A
variable (S:HeightSystem P G) (v:P) (T:Finset P)
def cJ (x:S.gen.pt A) (z:(S.loc v).pt A):ℝ:=
 (S.solar A v).J x z-vol x*vol z
lemma cJ_double (x:S.gen.pt A) (z:(S.loc v).pt A):
  S.cJ v x z =
   (S.solar (A ⊗ A) v).J ((Device.ten _ x 0)) ((Device.ten _ z 0)) -
   (S.solar (A ⊗ A) v).J ((Device.ten _ x 0)) ((Device.ten _ 0 z)):=by
 simp [cJ,J_ten]
lemma cJ_lip (x y:S.gen.pt A) (z:(S.loc v).pt A):
  |S.cJ v x z-S.cJ v y z| ≤ dist x y*rdisp z:=by
 rw [cJ_double,cJ_double]
 exact ((S.solar _ v).J_mixed ..).trans_eq (by rw [Device.dist_ten_right,rdisp])
@[simp] theorem cJ_act (e:A ≅ B) (x:S.gen.pt A) (z:(S.loc v).pt A):
  S.cJ v ((Device.act _ e x)) ((Device.act _ e z))=S.cJ v x z:=by simp [cJ]
@[simp] theorem cJ_ten (x:S.gen.pt A) (y:S.gen.pt B)
  (z:(S.loc v).pt A) (w:(S.loc v).pt B):
  S.cJ v ((Device.ten _ x y)) ((Device.ten _ z w))=S.cJ v x z+S.cJ v y w:=by
 rw [cJ,cJ,cJ,J_ten,vol_ten,vol_ten]
 ring
@[simp] theorem cJ_shift (a:ℝ) (x:S.gen.pt A) (z:(S.loc v).pt A):
  S.cJ v (shift a x) z=S.cJ v x z:=by
 rw [cJ,cJ,Solar.J_shift_left,vol_shift,mass_eq]
 ring
lemma cJ_scale {a:ℝ} (ha:0≤a) (x:S.gen.pt A) (z:(S.loc v).pt A):
  S.cJ v (scale a x) z=a*S.cJ v x z:=by
 rw [cJ,cJ,Solar.J_scale _ ha,vol_scale ha]
 ring
variable {S}
def job (x:S.gen.pt A) (z:S.Refs A):ℝ:=
 ∑ v∈T,P.weight v*S.cJ v x (z v)
def joint (z:S.Refs A) (w:S.Refs B):S.Refs (A ⊗ B):=
 fun v => (Device.ten _ (z v) (w v))
@[simp] theorem job_act (e:A ≅ B) (x:S.gen.pt A) (z:S.Refs A):
  job T ((Device.act _ e x)) (fun v => (Device.act _ e (z v)))=job T x z:=by simp [job]
@[simp] theorem job_ten (x:S.gen.pt A) (y:S.gen.pt B) (z:S.Refs A) (w:S.Refs B):
  job T ((Device.ten _ x y)) (joint z w)=job T x z+job T y w:=by
 simp [job,joint,mul_add,Finset.sum_add_distrib]
@[simp] theorem job_shift (a:ℝ) (x:S.gen.pt A) (z:S.Refs A):
  job T (shift a x) z=job T x z:=by simp [job]
lemma job_scale {a:ℝ} (ha:0≤a) (x:S.gen.pt A) (z:S.Refs A):
  job T (scale a x) z=a*job T x z:=by
 simp only [job,cJ_scale _ _ ha,Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
def sensitivity (z:S.Refs A):=
 ∑ v∈T,P.weight v*rdisp (z v)
lemma job_le (x y:S.gen.pt A) (z:S.Refs A):
  job T x z-job T y z≤dist x y*sensitivity T z:=by
 rw [job,job,sensitivity,Finset.mul_sum,← Finset.sum_sub_distrib]
 apply Finset.sum_le_sum
 intro v _
 rw [← mul_sub,mul_left_comm]
 exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (S.cJ_lip ..)) (P.pos v).le
lemma sensitivity_twice (z:S.Refs A) (w:S.Refs B):
  sensitivity T (joint (joint z z) (joint w w)) =
   Real.sqrt 2*sensitivity T (joint z w):=by
 simp only [sensitivity,joint,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro v _
 rw [mul_left_comm]
 congr 1
 apply (sq_eq_sq₀ (rdisp_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (rdisp_nonneg _))).mp
 rw [mul_pow,Real.sq_sqrt (by norm_num),rdisp_ten,rdisp_ten,rdisp_ten,rdisp_ten]
 ring
end HeightSystem
namespace HSystem
variable (S:HSystem P G) (T:Finset P)
open CurveBSD.BSD.H2.HeightSystem
def cpay (z:S.Refs A) (x:S.gen.pt A):WithTop ℝ:=
 S.h x + ↑(-job T x z)
lemma isExpense_cpay (z:S.Refs A):IsExpense (S.cpay T z) 0:=by
 let w:S.Refs A:=fun v => shift (-vol (z v)) (z v)
 have hv (v):vol (w v)=0:=by simp [w]
 have e:S.cpay T z=aug P.weight (S.solar A) S.h T w:=by
  funext x
  simp [cpay,aug,job,cJ,Jsum,w,Solar.J_shift_right,mul_comm,sub_eq_add_neg]
 rw [e]
 simpa [hv] using (S.isAR A).isExpense_aug T w
@[simp] theorem cpay_zero (z:S.Refs A):S.cpay T z 0=0:=
 (S.isExpense_cpay T z).zero
@[simp] theorem cpay_act (e:A ≅ B) (z:S.Refs A) (x:S.gen.pt A):
  S.cpay T (fun v => (Device.act _ e (z v))) ((Device.act _ e x))=S.cpay T z x:=by simp [cpay]
@[simp] theorem cpay_ten (z:S.Refs A) (w:S.Refs B)
  (x:S.gen.pt A) (y:S.gen.pt B):
  S.cpay T (joint z w) ((Device.ten _ x y))=S.cpay T z x+S.cpay T w y:=by
 simp only [cpay,h_ten,job_ten,neg_add,WithTop.coe_add]
 exact add_add_add_comm ..
lemma cpay_scale (z:S.Refs A) {a:ℝ} (ha:0≤a) (x:S.gen.pt A):
  S.cpay T z (scale a x)=a.toNNReal•S.cpay T z x:=
 (S.isExpense_cpay T z).map_scale ha _
@[simp] theorem cpay_shift (z:S.Refs A) (a:ℝ) (x:S.gen.pt A):
  S.cpay T z (shift a x)=S.cpay T z x:=by simp [cpay]
lemma cpay_mid (z:S.Refs A) (x:S.gen.pt A) (e:A ≅ A)
  (he : ∀ v,(Device.act _ e (z v))=z v):
  S.cpay T z (mid x ((Device.act _ e x)))≤S.cpay T z x:=by
 have f:=S.isExpense_cpay T z
 have k:=S.cpay_act T e z x
 rw [funext he] at k
 apply (mix_convex_cost _ _ f.lsc f.submod f.map_shift (near _ _) in_half).trans
 rw [k,← add_smul,← Real.toNNReal_add (by norm_num) (by norm_num),
  sub_add_cancel,Real.toNNReal_one,one_smul]
section Trials
open Chance
variable (b:Bool) (x:Chance S.gen A) (y:Chance S.gen B)
variable (z:S.Refs A) (w:S.Refs B)
private lemma swap_trial:
  S.cpay T (joint z w) (Chance.cross b x y) =
   S.cpay T (joint w z) (Chance.cross b y x):=by
 rw [← S.cpay_act T (β_ A B),cross_braid]
 simp [joint]
 rfl
private lemma half_trial:
  S.cpay T (joint z (joint w w)) (Chance.cross b x y.twice) ≤
   S.cpay T (joint z w) (Chance.cross b x y):=by
 rw [cross_twice]
 apply (S.cpay_mid T _ _ _ (fun v => by simp [joint])).trans
 have p:joint z (joint w w) =
   (fun v => (Device.act _ (α_ A B B) (joint (joint z w) w v))):=by ext; simp [joint]
 rw [p,cpay_act,cpay_ten,cpay_zero,add_zero]
private lemma step_trial:
  S.cpay T (joint (joint z z) (joint w w)) (Chance.cross b x.twice y.twice) ≤
   S.cpay T (joint z w) (Chance.cross b x y):=by
 apply (S.half_trial ..).trans
 rw [swap_trial]
 exact (S.half_trial ..).trans_eq (S.swap_trial ..)
private lemma job_linear:
  job T (linear b x y) (joint z w) =
   Chance.slope b (vol y.val)*job T x.val z+Chance.slope b (vol x.val)*job T y.val w:=by
 rw [linear,job_shift,job_ten,job_scale T (slope_nonneg ..),job_scale T (slope_nonneg ..)]
private lemma job_twice:
  job T (linear b x.twice y.twice) (joint (joint z z) (joint w w)) =
   job T (linear b x y) (joint z w):=by
 rw [job_linear,job_linear,vol_twice,vol_twice,twice,twice,
  job_scale T (by norm_num),job_scale T (by norm_num),job_ten,job_ten]
 ring
private lemma twice_orbit {t:ℝ} (ht:0≤t):
  S.gen.orb (scale (2*t) (linear b x.twice y.twice)) =
   S.gen.orb (scale t (linear b x y))^2:=by
 have h (C:G) (u:Chance S.gen C) (r:ℝ) (hr:0≤r):
   scale (2*t) (scale r u.twice.val) =
    (Device.ten _ (scale t (scale r u.val)) (scale t (scale r u.val))):=by
  rw [twice,ten_scale,ten_scale,scale_scale ht hr,
   scale_scale (by positivity) hr,scale_scale (by positivity) (by norm_num),
   show 2*t*r*(1/2)=t*r by ring]
 have s (C:G) (u:S.gen.pt C) (a:ℝ):
   shift (2*t*a) ((Device.ten _ u u))=(Device.ten _ (shift (t*a) u) (shift (t*a) u)):=by
  rw [shift_ten,ten_shift,shift_shift]
  congr 1
  ring
 rw [linear,linear,vol_twice,vol_twice,
  scale_shift (by positivity),scale_shift ht,← ten_scale,← ten_scale,
  h _ x _ (slope_nonneg ..),h _ y _ (slope_nonneg ..),
  ← shift_ten,s]
 conv_rhs => rw [← shift_ten]
 simp only [orb_ten,pow_two]
 exact mul_mul_mul_comm ..
private lemma trials (k:ℕ):
  ∃ (C D:G) (x':Chance S.gen C) (y':Chance S.gen D)
   (z':S.Refs C) (w':S.Refs D),
   S.gen.orb (scale (2^k) (linear b x' y'))=S.gen.orb (linear b x y)^(2^k) ∧
   job T (linear b x' y') (joint z' w')=job T (linear b x y) (joint z w) ∧
   sensitivity T (joint z' w')=Real.sqrt (2^k)*sensitivity T (joint z w) ∧
   2^k*(x'.sd*y'.sd)=x.sd*y.sd ∧
   S.cpay T (joint z' w') (Chance.cross b x' y') ≤
    S.cpay T (joint z w) (Chance.cross b x y):=by
 induction k with
 | zero => exact ⟨A,B,x,y,z,w,by simp⟩
 | succ k ih =>
   obtain ⟨_,_,x',y',z',w',horb,hj,hs,hd,h⟩:=ih
   refine ⟨_,_,x'.twice,y'.twice,joint z' z',joint w' w',?_,?_,?_,?_,
    (S.step_trial ..).trans h⟩
   · rw [pow_succ',twice_orbit _ _ _ _ (by positivity),horb,← pow_mul,pow_succ]
   · rw [job_twice,hj]
   · rw [sensitivity_twice,hs,pow_succ',Real.sqrt_mul (by norm_num),mul_assoc]
   · rw [pow_succ,sd_mul_twice,mul_assoc,mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0),hd]
lemma cpay_le_coe (z:S.Refs A) (u:S.gen.pt A) (r:ℝ):
  S.cpay T z u ≤ ↑r ↔ S.h u ≤ ↑(r+job T u z):=by
 rw [cpay,← WithTop.add_le_add_iff_right (WithTop.coe_ne_top (a:=job T u z)), add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,add_zero,← WithTop.coe_add]

private lemma sqrt_squeeze (a r c:ℝ)
  (h : ∀ k:ℕ,2^k*a≤2^k*r+Real.sqrt (2^k)*c):
  a≤r:=by
 by_contra! lt
 obtain ⟨k,hk⟩:=((Real.tendsto_sqrt_atTop.comp
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2))).eventually
   (eventually_gt_atTop (c/(a-r)))).exists
 have p:c<Real.sqrt (2^k)*(a-r):=
  (div_lt_iff₀ (sub_pos.mpr lt)).mp hk
 have e:=mul_lt_mul_of_pos_left p (by positivity:0<Real.sqrt (2^k))
 rw [← mul_assoc _ _ (a-r),← pow_two,Real.sq_sqrt (by positivity)] at e
 linarith only [e,h k]
lemma cpay_cross_ge:
  S.cpay T (joint z w) (linear b x y) ≤
   S.cpay T (joint z w) (Chance.cross b x y):=by
 refine Cost.upper fun r hr => ?_
 rw [cpay_le_coe]
 refine Cost.lower fun a ha => WithTop.coe_le_coe.mpr ?_
 obtain ⟨C,_,amp⟩:=S.amplify ha
 refine sqrt_squeeze _ _ ((C+sensitivity T (joint z w))*(x.sd*y.sd)) fun k => ?_
 obtain ⟨_,_,x',y',z',w',horb,hj,hs,hd,h⟩:=S.trials T b x y z w k
 have hh:=(S.cpay_le_coe ..).mp (h.trans hr.le)
 have h₂:0≤(2:ℝ)^k:=by positivity
 have hi:=Cost.smul_le hh ((2:ℝ)^k).toNNReal
 rw [← S.h_scale h₂,Cost.nn_smul_coe h₂] at hi
 have gap:=amp (2^k) _ _ horb _ hi
 rw [dist_scale_scale h₂,dist_comm,dist_linear,hd,Nat.cast_pow,Nat.cast_ofNat] at gap
 have err:=mul_le_mul_of_nonneg_left
  (job_le T (Chance.cross b x' y') (linear b x' y') (joint z' w')) h₂
 rw [hj,hs,dist_linear,← mul_assoc _ _ (Real.sqrt (2^k)*_),hd] at err
 linarith only [gap,err]
lemma cpay_cross_lower:
  (Chance.slope b (vol y.val)).toNNReal•S.cpay T z x.val +
   (Chance.slope b (vol x.val)).toNNReal•S.cpay T w y.val ≤
    S.cpay T (joint z w) (Chance.cross b x y):=by
 apply le_trans _ (S.cpay_cross_ge ..)
 rw [linear,cpay_shift,cpay_ten,
  S.cpay_scale _ _ (slope_nonneg ..),S.cpay_scale _ _ (slope_nonneg ..)]
end Trials
section Rect
open SharedCat
variable {x:Inds (S.gen.pt A)} {y:Inds (S.gen.pt B)}
@[simp] theorem cpay_finite (z:S.Refs A) (x:S.gen.pt A):
  S.cpay T z x≠⊤ ↔ S.h x≠⊤:=by simp [cpay]
private lemma split_tensor {a b c d:WithTop ℝ} {p q:ℝ}
  (hp:p∈Set.Icc 0 1) (hq:q∈Set.Icc 0 1) (ha:a≠⊤) (hb:b≠⊤)
  (h:c+d≤a+b) (hc:q.toNNReal•a+p.toNNReal•b≤c)
  (hd:(1-q).toNNReal•a+(1-p).toNNReal•b≤d):
  c=q.toNNReal•a+p.toNNReal•b∧d=(1-q).toNNReal•a+(1-p).toNNReal•b:=by
 have s:q.toNNReal•a+p.toNNReal•b +
   ((1-q).toNNReal•a+(1-p).toNNReal•b)=a+b:=by
  rw [add_add_add_comm,← add_smul,← add_smul,
   ← Real.toNNReal_add hp.1 (sub_nonneg.mpr hp.2),
   ← Real.toNNReal_add hq.1 (sub_nonneg.mpr hq.2)]
  simp
 rw [← s] at h
 constructor
 · apply le_antisymm _ hc
   exact (WithTop.add_le_add_iff_right (by simp [Cost.smul_eq_top,ha,hb])).mp
    ((add_le_add le_rfl hd).trans h)
 · apply le_antisymm _ hd
   exact (WithTop.add_le_add_iff_left (by simp [Cost.smul_eq_top,ha,hb])).mp
    ((add_le_add hc le_rfl).trans h)
lemma cpay_rect (hx:S.h x.val≠⊤) (hy:S.h y.val≠⊤)
  (z:S.Refs A) (w:S.Refs B):
  S.cpay T (joint z w) ((Device.ten _ x.val 0)⊓(Device.ten _ 0 y.val)) =
   (size y).toNNReal•S.cpay T z x.val+(size x).toNNReal•S.cpay T w y.val ∧
  S.cpay T (joint z w) ((Device.ten _ x.val 0)⊔(Device.ten _ 0 y.val)) =
   (1-size y).toNNReal•S.cpay T z x.val+(1-size x).toNNReal•S.cpay T w y.val:=by
 apply split_tensor (Chance.ofInd x).rank_mem (Chance.ofInd y).rank_mem
  ((S.cpay_finite ..).mpr hx) ((S.cpay_finite ..).mpr hy)
 · simpa using (S.isExpense_cpay T (joint z w)).submod ((Device.ten _ x.val 0)) ((Device.ten _ 0 y.val))
 · rw [← Chance.cross_ind_and]
   exact S.cpay_cross_lower T false (Chance.ofInd x) (Chance.ofInd y) z w
 · rw [← Chance.cross_ind_or]
   exact S.cpay_cross_lower T true (Chance.ofInd x) (Chance.ofInd y) z w
@[simp] theorem cpay_empty (z:S.Refs A):S.cpay ∅ z=S.h:=by
 funext x; simp [cpay,job]
lemma h_indRect (hx:S.h x.val≠⊤) (hy:S.h y.val≠⊤):
  S.h (indRect x y).val =
   (size y).toNNReal•S.h x.val+(size x).toNNReal•S.h y.val:=by
 simpa using (S.cpay_rect ∅ hx hy 0 0).1
lemma h_indUnion (hx:S.h x.val≠⊤) (hy:S.h y.val≠⊤):
  S.h ((Device.ten _ x.val 0)⊔(Device.ten _ 0 y.val)) =
   (1-size y).toNNReal•S.h x.val+(1-size x).toNNReal•S.h y.val:=by
 simpa using (S.cpay_rect ∅ hx hy 0 0).2
private lemma cJ_split {r:S.gen.pt (A ⊗ B)} {p q:ℝ}
  (hx:S.h x.val≠⊤) (hy:S.h y.val≠⊤) (hp:0≤p) (hq:0≤q)
  (h : ∀ U (z:S.Refs A) (w:S.Refs B),S.cpay U (joint z w) r =
   q.toNNReal•S.cpay U z x.val+p.toNNReal•S.cpay U w y.val)
  (v:P) (z:(S.loc v).pt A) (w:(S.loc v).pt B):
  S.cJ v r ((Device.ten _ z w))=q*S.cJ v x.val z+p*S.cJ v y.val w:=by
 classical
 let u:S.Refs A:=Function.update 0 v z
 let t:S.Refs B:=Function.update 0 v w
 obtain ⟨a,ha⟩:=Cost.get hx
 obtain ⟨b,hb⟩:=Cost.get hy
 have e:S.h r = ↑(q*a+p*b):=by
  simpa [ha,hb,Cost.nn_smul_coe hp,Cost.nn_smul_coe hq] using h ∅ u t
 have k:=h {v} u t
 simp only [cpay,e,ha,hb,← WithTop.coe_add,Cost.nn_smul_coe hp,
  Cost.nn_smul_coe hq,WithTop.coe_eq_coe,job,Finset.sum_singleton,joint,u,t,
  Function.update_self] at k
 apply mul_left_cancel₀ (P.pos v).ne'
 linarith only [k]
variable (hx:S.h x.val≠⊤) (hy:S.h y.val≠⊤)
variable (v:P) (z:(S.loc v).pt A) (w:(S.loc v).pt B)
include hx hy
lemma cJ_indRect:
  S.cJ v (indRect x y).val ((Device.ten _ z w)) =
   size y*S.cJ v x.val z+size x*S.cJ v y.val w:=
 S.cJ_split hx hy (Chance.ofInd x).rank_mem.1 (Chance.ofInd y).rank_mem.1
  (fun U z w => (S.cpay_rect U hx hy z w).1) v z w
lemma cJ_indUnion:
  S.cJ v ((Device.ten _ x.val 0)⊔(Device.ten _ 0 y.val)) ((Device.ten _ z w)) =
   (1-size y)*S.cJ v x.val z+(1-size x)*S.cJ v y.val w:=
 S.cJ_split hx hy (sub_nonneg.mpr (Chance.ofInd x).rank_mem.2)
  (sub_nonneg.mpr (Chance.ofInd y).rank_mem.2)
  (fun U z w => (S.cpay_rect U hx hy z w).2) v z w
lemma J_indRect:
  (S.solar (A ⊗ B) v).J (indRect x y).val ((Device.ten _ z w)) =
   size y*(S.solar A v).J x.val z+size x*(S.solar B v).J y.val w:=by
 have k:=S.cJ_indRect hx hy v z w
 rw [cJ,← Inds.size_eq_vol,size_indRect,vol_ten,cJ,← Inds.size_eq_vol,cJ,
  ← Inds.size_eq_vol] at k
 linarith only [k]
lemma J_indUnion:
  (S.solar (A ⊗ B) v).J ((Device.ten _ x.val 0)⊔(Device.ten _ 0 y.val)) ((Device.ten _ z w)) =
   (1-size y)*(S.solar A v).J x.val z +
   (1-size x)*(S.solar B v).J y.val w +
   size y*vol z+size x*vol w:=by
 have e:vol ((Device.ten _ x.val 0)⊔(Device.ten _ 0 y.val))=size x+size y-size x*size y:=by
  rw [← Chance.cross_ind_or,Chance.vol_cross]; rfl
 have k:=S.cJ_indUnion hx hy v z w
 rw [cJ,e,vol_ten,cJ,← Inds.size_eq_vol,cJ,← Inds.size_eq_vol] at k
 linarith only [k]
end Rect
end HSystem
end BSD.H2
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory Filter
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.H.Bundles.Joint
open H2 SharedCat Opposite
section Homo
open Filter Filter Raw
variable {P:H2.Places} {R:Rig} {S:HSystem P R}
 {A B:R} (z:Refs S A) (w:Refs S B)
 {x:Ind S A} {y:Ind S B} {r s:ℝ}
 (hx:S.h x.val = ↑r) (hy:S.h y.val = ↑s)
include hx hy
private lemma charge_rect:
  (z.ten w).charge (indRect x y).val =
   size y*z.charge x.val+size x*w.charge y.val:=by
 classical
 obtain ⟨_,a,b,c⟩:=((z.ten w).eventually_charge.and
  (z.eventually_charge.and w.eventually_charge)).exists
 rw [a,b,c,Jsum,Jsum,Jsum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl (fun v _ => ?_)
 rw [Refs.ten_apply,S.J_indRect (by rw [hx]; simp) (by rw [hy]; simp)]
 ring
private lemma charge_cup:
  (z.ten w).charge (cup x y).val =
   (1-size y)*z.charge x.val+(1-size x)*w.charge y.val +
   size y*z.volume+size x*w.volume:=by
 classical
 obtain ⟨_,a,⟨b,b'⟩,c,c'⟩:=((z.ten w).eventually_charge.and
  ((z.eventually_charge.and z.eventually_volume).and
   (w.eventually_charge.and w.eventually_volume))).exists
 rw [a,b,c,b',c']
 simp only [Jsum,Finset.mul_sum,← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl (fun v _ => ?_)
 rw [Refs.ten_apply,cup_val,S.J_indUnion (by rw [hx]; simp) (by rw [hy]; simp)]
 ring
private lemma pay_cup:
  pay (z.ten w) (cup x y).val =
   ↑(wt (A ⊗ B)*((1-size y)*(-r+z.charge x.val-z.volume) +
    (1-size x)*(-s+w.charge y.val-w.volume))):=by
 have px:0≤1-size x:=sub_nonneg.mpr (by simpa using size_mono (show x≤⊤ from le_top))
 have py:0≤1-size y:=sub_nonneg.mpr (by simpa using size_mono (show y≤⊤ from le_top))
 have h:S.h (cup x y).val = ↑((1-size y)*r+(1-size x)*s):=by
  rw [cup_val,S.h_indUnion (by rw [hx]; simp) (by rw [hy]; simp),
   hx,hy,Cost.nn_smul_coe px,Cost.nn_smul_coe py,WithTop.coe_add]
 rw [pay_real _ h,charge_cup z w hx hy,Refs.volume_ten]
 congr 1
 ring
private lemma pay_join:
  pay (z.ten w) (cup x y).val+pay (z.ten w) (indRect x y).val =
   pay (z.ten w) (indTenZero B x).val+pay (z.ten w) (indZeroTen A y).val:=by
 have h:S.h (indRect x y).val = ↑(size y*r+size x*s):=by
  rw [S.h_indRect (by rw [hx]; simp) (by rw [hy]; simp),
   hx,hy,Cost.nn_smul_coe (size_nonneg x),Cost.nn_smul_coe (size_nonneg y),WithTop.coe_add]
 have h0 (C:R):S.h (⊥:Ind S C).val = ↑(0:ℝ):=by simp
 rw [pay_cup z w hx hy,pay_real _ h,charge_rect z w hx hy,Refs.volume_ten,
  ← cup_bot,← bot_cup,pay_cup z w hx (h0 B),pay_cup z w (h0 A) hy,
  ← WithBot.coe_add,← WithBot.coe_add]
 simp only [size_bot,Inds.val_bot,Refs.charge_zero]
 congr 1
 ring
end Homo
namespace Display
variable {P:H2.Places} {R:Rig} {S:HSystem P R} {p:Seed S}
 (g:Display p) {X Y Z:p.C} {A B:Rᵒᵖ}
structure Cell (x:p.Mark X) (a b:Subobject (g.F.obj X)) (r:ℝ):Prop where
 rect:g.deg x (a⊓b) = ↑r
 join:g.deg x (a⊓b)+g.deg x (a⊔b)=g.deg x a+g.deg x b
structure Pair (X Y:p.C):Prop where
 bot:g.left (X:=X) Y ⊥=⊥
 top:g.left (X:=X) Y ⊤=⊤
 inf (a b):g.left (X:=X) Y (a⊓b)=g.left Y a⊓g.left Y b
 sup (a b):g.left (X:=X) Y (a⊔b)=g.left Y a⊔g.left Y b
 size (a b):size (g.left Y a⊓g.right X b)=size a*size b
 cell {x:p.Mark X} {y:p.Mark Y} {a b} (ha:(g.deg x).Rat a) (hb:(g.deg y).Rat b):
  g.Cell (p.mt.mul x y) (g.left Y a) (g.right X b)
   ((g.deg x).val a*SharedCat.size b+SharedCat.size a*(g.deg y).val b)
private lemma val_cut (z:M S A) (x:K S A) {r:ℝ}
  (h:S.h (core x).val = ↑r):
  (g.deg (p.mark.app z)).val (g.cut x) =
   wt A.unop*(-r+Refs.charge z (core x).val-Refs.volume z):=by
 erw [Degree.val,deg_cut,pay_real z h]
 rfl
private lemma pair_single (A B:Rᵒᵖ):g.Pair (p.J.obj A) (p.J.obj B) where
 bot:=by
  have h:=g.cut_left B (⊥:K S A)
  rw [L_bot,BotHomClass.map_bot,BotHomClass.map_bot] at h
  exact h.symm.unique (Pred.trans_bot g.F)
 top:=by
  have h:=g.cut_left B (⊤:K S A)
  rw [L_top,TopHomClass.map_top,TopHomClass.map_top] at h
  exact h.symm.unique (Pred.trans_top g.F)
 inf a b:=by
  obtain ⟨x,rfl⟩:=g.cut.surjective a
  obtain ⟨y,rfl⟩:=g.cut.surjective b
  have h:=g.cut_left B (x⊓y)
  rw [L_inf,g.cut.map_inf,g.cut.map_inf] at h
  exact h.symm.unique ((g.cut_left ..).inf (g.cut_left ..)).symm
 sup a b:=by
  obtain ⟨x,rfl⟩:=g.cut.surjective a
  obtain ⟨y,rfl⟩:=g.cut.surjective b
  have h:=g.cut_left B (x⊔y)
  rw [L_sup,g.cut.map_sup,g.cut.map_sup] at h
  exact h.symm.unique ((g.cut_left ..).sup (g.cut_left ..)).symm
 size a b:=by
  obtain ⟨x,rfl⟩:=g.cut.surjective a
  obtain ⟨y,rfl⟩:=g.cut.surjective b
  rw [← ((g.cut_left B x).inf (g.cut_right A y)).size_eq,
   ← g.cut.map_inf,size_cut,size_cut,size_cut,mass_rect]
 cell {z w a b} ha hb:=by
  obtain ⟨z,rfl⟩:=p.mark.app.surjective z
  obtain ⟨w,rfl⟩:=p.mark.app.surjective w
  obtain ⟨x,rfl⟩:=g.cut.surjective a
  obtain ⟨y,rfl⟩:=g.cut.surjective b
  obtain ⟨r,hx⟩:=Cost.get ((g.rat_cut ..).mp ha)
  obtain ⟨s,hy⟩:=Cost.get ((g.rat_cut ..).mp hb)
  have m:=p.mt_spec.mul z w
  have l:=g.cut_left B x
  have k:=g.cut_right A y
  constructor
  · rw [← g.deg_trans m (l.inf k), ← g.cut.map_inf,deg_cut,
     g.val_cut z x hx,g.val_cut w y hy,size_cut,size_cut,mass,mass,size_K,size_K,
     core_inf,core_L,core_R]
    erw [pay_cup z w hx hy,wt_tensor]
    congr 1
    ring
  · rw [← g.deg_trans m (l.inf k), ← g.deg_trans m (l.sup k),
     ← g.deg_trans m l, ← g.deg_trans m k, ← g.cut.map_inf, ← g.cut.map_sup,
     deg_cut,deg_cut,deg_cut,deg_cut,core_inf,core_sup,core_L,core_R]
    exact pay_join z w hx hy
lemma val_split {s:SumFrame X Y Z} {x y z a b c}
  (h:p.m.Split s x y z) (k:g.Pcut.Split s a b c) (r:(g.deg z).Rat c):
  (g.deg z).val c=(g.deg x).val a+(g.deg y).val b:=by
 obtain ⟨l,u⟩:=(g.rat_split h k).mp r
 rw [← WithBot.coe_eq_coe,r.coe,WithBot.coe_add,l.coe,u.coe,g.deg_split h k]
variable {g} {s:SumFrame X Y Z}
private lemma Cell.split {x y z a b c d e f r r'}
  (h:g.Cell x a d r) (k:g.Cell y b e r')
  (m:p.m.Split s x y z) (l:g.Pcut.Split s a b c) (u:g.Pcut.Split s d e f):
  g.Cell z c f (r+r') where
 rect:=by rw [g.deg_split m (l.inf u),h.rect,k.rect,WithBot.coe_add]
 join:=by
  rw [g.deg_split m (l.inf u),g.deg_split m (l.sup u),g.deg_split m l,g.deg_split m u, add_add_add_comm,h.join,k.join,add_add_add_comm]

variable (g) {W:p.C}
lemma splitLeft (W:p.C) {a b c} (h:g.Pcut.Split s a b c):
  g.Pcut.Split (s.right W) (g.left W a) (g.left W b) (g.left W c):=
 g.tensor.right h ⊤
lemma splitRight (s:SumFrame X Y Z) (a:Subobject (g.F.obj W)):
  g.Pcut.Split (s.left W) (g.left X a) (g.left Y a) (g.left Z a):=
 g.tensor.left a (Pred.split_top g.F)
variable {g}
lemma right_split (W:p.C) {a b c} (h:g.Pcut.Split s a b c):
  g.Pcut.Split (s.left W) (g.right W a) (g.right W b) (g.right W c):=
 g.tensor.left ⊤ h
lemma right_dist (g:Display p) (s:SumFrame X Y Z) (a:Subobject (g.F.obj W)):
  g.Pcut.Split (s.right W) (g.right X a) (g.right Y a) (g.right Z a):=
 g.tensor.right (Pred.split_top g.F) a
private lemma combine_left (s:SumFrame X Y Z)
  (m:p.m.Clear s) (k:g.Pcut.Clear s) (u:g.Pair X W) (v:g.Pair Y W):
  g.Pair Z W where
 bot:=by
  have h:=g.splitLeft W (s:=s) (Pred.split_bot _)
  rw [u.bot,v.bot] at h
  exact h.unique (Pred.split_bot _)
 top:=by
  have h:=g.splitLeft W (s:=s) (Pred.split_top _)
  rw [u.top,v.top] at h
  exact h.unique (Pred.split_top _)
 inf a b:=by
  obtain ⟨_,_,x⟩:=k a
  obtain ⟨_,_,y⟩:=k b
  have h:=g.splitLeft W (x.inf y)
  rw [u.inf,v.inf] at h
  exact h.unique ((g.splitLeft W x).inf (g.splitLeft W y))
 sup a b:=by
  obtain ⟨_,_,x⟩:=k a
  obtain ⟨_,_,y⟩:=k b
  have h:=g.splitLeft W (x.sup y)
  rw [u.sup,v.sup] at h
  exact h.unique ((g.splitLeft W x).sup (g.splitLeft W y))
 size a b:=by
  obtain ⟨_,_,x⟩:=k a
  rw [((g.splitLeft W x).inf (g.right_dist s b)).size_eq,u.size,v.size,x.size_eq,add_mul]
 cell {z w a b} ha hb:=by
  obtain ⟨_,_,d⟩:=m z
  obtain ⟨_,_,x⟩:=k a
  obtain ⟨h,i⟩:=(g.rat_split d x).mp ha
  rw [g.val_split d x ha,x.size_eq,add_mul,add_mul,add_add_add_comm]
  exact (u.cell h hb).split (v.cell i hb) (p.mt.right d w) (g.splitLeft W x)
   (g.right_dist s b)
private lemma combine_right (s:SumFrame X Y Z)
  (m:p.m.Clear s) (k:g.Pcut.Clear s) (u:g.Pair W X) (v:g.Pair W Y):
  g.Pair W Z where
 bot:=by
  have h:=g.splitRight (W:=W) s ⊥
  rw [u.bot,v.bot] at h
  exact h.unique (Pred.split_bot _)
 top:=by
  have h:=g.splitRight (W:=W) s ⊤
  rw [u.top,v.top] at h
  exact h.unique (Pred.split_top _)
 inf a b:=by
  have h:=g.splitRight s (a⊓b)
  rw [u.inf,v.inf] at h
  exact h.unique ((g.splitRight s a).inf (g.splitRight s b))
 sup a b:=by
  have h:=g.splitRight s (a⊔b)
  rw [u.sup,v.sup] at h
  exact h.unique ((g.splitRight s a).sup (g.splitRight s b))
 size a b:=by
  obtain ⟨_,_,x⟩:=k b
  rw [((g.splitRight s a).inf (right_split W x)).size_eq,u.size,v.size,x.size_eq,mul_add]
 cell {w z a b} ha hb:=by
  obtain ⟨_,_,d⟩:=m z
  obtain ⟨_,_,x⟩:=k b
  obtain ⟨h,i⟩:=(g.rat_split d x).mp hb
  rw [g.val_split d x hb,x.size_eq,mul_add,mul_add,add_add_add_comm]
  exact (u.cell ha h).split (v.cell ha i) (p.mt.left w d) (g.splitRight s a)
   (right_split W x)
variable (g)
lemma pair (X Y:p.C):g.Pair X Y:=by
 revert X
 refine g.induct _ ?_ (fun s => combine_left s)
 intro A
 revert Y
 exact g.induct _ (g.pair_single A) (fun s => combine_right s)
def cyl:Cyl g.F where
 left:=g.left
 left_bot X Y:=(g.pair X Y).bot
 left_top X Y:=(g.pair X Y).top
 left_inf _:=(g.pair _ _).inf
 left_sup _:=(g.pair _ _).sup
 left_maps _ _ _ h:=g.tensor.carry h (Subobject.MapsTo.top ..)
 left_unit a:=by
  have h:=g.tensor.unit a
  rw [tensor_one] at h
  exact h.push_eq
 left_assoc {X} Y Z a:=by
  have e:g.tensor.mul (A:=Y) (B:=Z) ⊤ ⊤=⊤:=(g.pair Y Z).top
  have h:=g.tensor.assoc (A:=X) (B:=Y) (T:=Z) a ⊤ ⊤
  rw [e] at h
  exact h.push_eq
lemma cyl_right (X:p.C) (b:Subobject (g.F.obj Y)):
  g.cyl.right X b=g.right X b:=
 (g.tensor.braid b ⊤).push_eq
lemma len_single (A:Rᵒᵖ):len (g.F.obj (p.J.obj A))=wt A.unop:=by
 simpa using g.size_cut (⊤:K S A)
lemma len_unit:len (g.F.obj (𝟙_ _))=1:=by
 rw [len_iso (g.F.mapIso (Functor.Monoidal.εIso p.J)),len_single]
 exact wt_unit _
lemma retains:g.cyl.Retains (fun _ => Set.univ) where
 closed _:=isClosed_univ
 bot _:=trivial
 top _:=trivial
 sup _ _:=trivial
 inf _ _:=trivial
 pull _ _ _:=trivial
 left _ _ _:=trivial
 len_unit:=g.len_unit
 size_rect _ _:=by
  rw [Cyl.rect,cyl_right]
  exact (g.pair ..).size ..
structure WithTensor where
 [mon:MonoidalCategory g.G]
 [sym:SymmetricCategory g.G]
 [tex:TensorExact g.G]
 [mult:Length.Multiplicative g.G]
 [braid:g.F.Braided]
 leftCut_eq {X:p.C} (Y:p.C) (a:Subobject (g.F.obj X)):leftCut g.F Y a=g.left Y a
 rightCut_eq (X:p.C) {Y:p.C} (b:Subobject (g.F.obj Y)):rightCut g.F X b=g.right X b
variable {g} (t:g.cyl.Tensorization) (h:t.cuts=fun _ => Set.univ)
def refreshIso (h:t.cuts=fun _ => Set.univ):
  Subobject (t.E.obj X) ≃o Subobject (g.F.obj X) where
 toEquiv:=Equiv.ofBijective t.cut ⟨t.cut_injective,fun a =>
  show a∈t.cuts X by rw [h]; trivial⟩
 map_rel_iff':=t.cut_le_cut
lemma refreshCut (a:Subobject (g.F.obj X)):t.cut ((refreshIso t h).symm a)=a:=
 (refreshIso t h).apply_symm_apply a
def refresh (h:t.cuts=fun _ => Set.univ):Display p where
 G:=t.G
 F:=t.E
 chart:=
  { sub:=g.chart.sub.trans (refreshIso t h).symm
    carry_iff:=by
     intros
     rw [g.chart.carry_iff,← t.cut_le_cut,t.cut_push]
     simp only [OrderIso.trans_apply,refreshCut] }
 sz x:=by rw [← t.size_cut]; erw [refreshCut t h]; exact g.sz x
 generates:=t.subquot
lemma refreshMul (a:Subobject (t.E.obj X)) (b:Subobject (t.E.obj Y)):
  t.cut ((refresh t h).tensor.mul a b)=g.tensor.mul (t.cut a) (t.cut b):=
 refreshCut t h (g.tensor.mul (t.cut a) (t.cut b))
def refreshTensor:WithTensor (refresh t h) where
 mon:=t.monoidal
 sym:=t.symmetric
 tex:=t.tensorExact
 mult:=t.multiplicative
 braid:=t.braided
 leftCut_eq {X} Y a:=by
  refine t.cut_injective ((t.cut_leftCut Y a).trans
   ((congrArg (g.tensor.mul (t.cut a)) (t.cut_top (X:=Y))).symm.trans
    (refreshMul t h a ⊤).symm))
 rightCut_eq X {Y} b:=by
  refine t.cut_injective ((t.cut_rightCut X b).trans ((g.cyl_right ..).trans
   ((congrArg (fun z => g.tensor.mul z (t.cut b)) (t.cut_top (X:=X))).symm.trans
    (refreshMul t h ⊤ b).symm)))
lemma exists_tensor (p:Seed S):
  ∃ g:Display p,Nonempty g.WithTensor:=by
 obtain ⟨g⟩:=p.display
 obtain ⟨t,h⟩:=g.retains.tensorize
 exact ⟨_,⟨refreshTensor t h⟩⟩
end Display
end BSD.H.Bundles.Joint
end CurveBSD
end
end
