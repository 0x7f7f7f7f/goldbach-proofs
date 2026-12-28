import Conjectures.Goldbach.Bsd386Dispersion.Volume098
import Conjectures.Goldbach.Bsd386Dispersion.Volume099
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles
open CurveBSD
open CategoryTheory CategoryTheory Limits Opposite MonoidalCategory Functor.LaxMonoidal
 Functor.OplaxMonoidal Subobject
open SharedCat CAT H2 P2.H
variable {P:H2.Places} {R:Rig} {A:Arith.{0}}
section
namespace Refs
variable (S:HSystem P R)
def const (v:P) (t:ℝ) (X:R):Refs S X:=
 single v (shift t 0) (bound_shift _ t)
variable {S} {X Y:R}
lemma const_ten (v:P) (s t:ℝ):
  ((const S v s X).ten (const S v t (𝟙_ R))).act (ρ_ X)=const S v (s+t) X:=by
 apply Refs.ext; funext u
 rcases eq_or_ne u v with rfl | h
 · simp [const,Raw.shift_ten,Raw.ten_shift,Raw.act_shift,add_comm]
 · simp [const,h]
lemma single_nonneg {v:P} {x:(S.loc v).pt X} (hx:0≤x) {h}:
  0 ≤ single v x h := by
 intro u
 rcases eq_or_ne u v with rfl | e
 · simpa
 · simp [e]
lemma const_nonneg (v:P) {t:ℝ} (ht:0≤t):
  0≤const S v t X:=
 single_nonneg (le_shift_self ht _)
lemma act_nonneg (e:X ≅ Y) {z:Refs S X} (hz:0≤z):
  0≤z.act e:=fun v => by simpa using Raw.act_mono _ e (hz v)
lemma ten_nonneg {z:Refs S X} {w:Refs S Y} (hz:0≤z) (hw:0≤w):
  0≤z.ten w:=by simpa using ten_mono hz hw
lemma blk_nonneg {Z:R} (s:SumFrame X Y Z)
  {z:Refs S X} {w:Refs S Y} (hz:0≤z) (hw:0≤w):
  0≤z.blk s w:=fun v => by simpa using Raw.blk_mono s (hz v) (hw v)
end Refs
structure View (S:HSystem P R) (A:Arith.{0}) extends Horizontal S.toSystem S.h A where
 L {X:R}:Refs S X → Subobject (F.obj (op X))
 L_zero (X:R):L (0:Refs S X)=⊤
 full {X:R} {z:Refs S X} (hz:0≤z):liftCut (L z)=⊤
 L_carry {X Y:R} {z:Refs S X} {w:Refs S Y} {f:X ⟶ Y}
   (hz:0≤z) (hw:0≤w) (hf:(Refs.pred S).carry z f w):
   (L w).MapsTo (F.map f.op) (L z)
 L_ten {X Y:R} {z:Refs S X} {w:Refs S Y}
   (hz:0≤z) (hw:0≤w):
   L (z.ten w)=((L z).tensor (L w)).push (μ F (op X) (op Y))
 invertible (v:P) {t:ℝ} (ht:0≤t):
   (tensorRight (L (Refs.const S v t (𝟙_ R)):A.C)).IsEquivalence
 degree {X:R} {z:Refs S X} (hz:0≤z)
   {x:S.gen.pt X} {U} (hx:Matches x U):
   subdeg (sat U⊓L z)=cutDeg U+wt X*(z.charge x-z.volume)
end
namespace View
variable {S:HSystem P R} (r:View S A) {X Y:R} {s t:ℝ}
private lemma L_anti {z w:Refs S X} (hz:0≤z) (h:z≤w):r.L w≤r.L z:=by
 simpa [MapsTo.id_iff] using r.L_carry hz (hz.trans h) ((Refs.pred S).carry_id.mpr h)
private lemma L_act {z:Refs S X} (hz:0≤z) (e:X ≅ Y):
  r.L (z.act e)=(r.L z).push (r.F.map e.inv.op):=by
 have h₁:=r.L_carry hz (Refs.act_nonneg e hz) (z.trans e).hom
 have h₂:=r.L_carry (Refs.act_nonneg e hz) hz (z.trans e).inv
 refine le_antisymm ?_ h₂.push_le
 simpa [← push_comp, ← Functor.map_comp, ← op_comp] using
  push_mono (r.F.map e.inv.op) h₁.push_le
private lemma subdeg_L {z:Refs S X} (hz:0≤z):subdeg (r.L z) = -(wt X*z.volume):=by
 simpa [cutDeg_top,deg_eq_zero] using r.degree hz (r.matches_zero X)
private lemma iso_of_liftCut_top {X:A.C} {T:Subobject X} (h:liftCut T=⊤):
  IsIso (A.η.map T.arrow):=by
 rw [liftCut_eq_mk, ← imageSubobject_mono,image_eq_top_iff] at h
 exact isIso_of_mono_of_epi _
private lemma tensor_depth {X:A.C} (T:Subobject X) (d:Depth A):
  d.onSub T=(T.tensor d.sub).push (ρ_ X).hom:=by
 unfold Depth.onSub Depth.down Depth.tr
 rw [Subobject.tensor,
   ← image_comp, ← image_comp,tensorHom_def',Category.assoc,Category.assoc,
   rightUnitor_naturality]
variable (v:P)
private def depth (t:ℝ):Depth A where
 sub:=(r.L (Refs.const S v (max t 0) (𝟙_ R))).push (η r.F)
 full:=by
  apply iso_of_liftCut_top
  rw [liftCut_push,r.full (Refs.const_nonneg v (le_max_right ..)),pushCut,
    push_top,image_eq_top_iff]
  infer_instance
 isEquivalence:=by
  rw [push,imageSubobject_mono]
  have:=r.invertible v (le_max_right t 0)
  exact Functor.isEquivalence_of_iso
   ((tensoringRight A.C).mapIso (underlyingIso _)).symm
private lemma sub_depth (ht:0≤t):
  (r.depth v t).sub=(r.L (Refs.const S v t (𝟙_ R))).push (η r.F):=by
 simp [depth,max_eq_left ht]
private lemma cost_depth (t:ℝ):(r.depth v t).cost=P.weight v*max t 0:=by
 change -subdeg ((r.L _).push _)=_
 rw [subdeg_push_mono,r.subdeg_L (Refs.const_nonneg v (le_max_right ..))]
 simp [Refs.const]
private lemma L_add (X : R) (hs : 0 ≤ s) (ht : 0 ≤ t) :
  r.L (Refs.const S v (s+t) X)=(r.depth v t).onSub (r.L (Refs.const S v s X)):=by
 rw [tensor_depth,Functor.LaxMonoidal.right_unitality r.F,push_comp,push_comp,
   push_tensor_whiskerLeft,r.sub_depth v ht, ← push_comp (η _)]
 simp only [Functor.Monoidal.η_ε,push_id]
 rw [← Refs.const_ten,r.L_act (Refs.ten_nonneg (Refs.const_nonneg v hs)
  (Refs.const_nonneg v ht)),r.L_ten (Refs.const_nonneg v hs) (Refs.const_nonneg v ht)]
 rfl
private def place:Shift A where
 weight:=P.weight v
 weight_pos:=P.pos v
 toFun:=r.depth v
 of_nonpos' s hs:=by rw [← Depth.cost_eq_zero,r.cost_depth,max_eq_right hs,mul_zero]
 cost_apply':=r.cost_depth v
 map_add' s t hs ht:=by
  apply Depth.ext
  rw [r.sub_depth _ (add_nonneg hs ht),r.L_add _ _ hs ht, ← Depth.onSub_push,
    ← r.sub_depth _ hs,Depth.add_sub]
private lemma down_place (X:R) (ht:0≤t):
  (r.place v t).down (r.F.obj (op X))=r.L (Refs.const S v t X):=by
 have e:Refs.const S v 0 X=0:=by
  apply Refs.ext; funext u
  rcases eq_or_ne u v with rfl | h
  · simp [Refs.const]
  · simp [Refs.const,h]
 simpa [e,r.L_zero,place] using (r.L_add v X le_rfl ht).symm
private lemma pull_diag (d:SumFrame X X Y) {z w:Refs S X} (hz:0≤z) (hw:0≤w):
  (r.L (z.blk d w)).pull (r.F.map (d.fst+d.snd).op)=r.L z⊓r.L w:=by
 have hb:=Refs.blk_nonneg d hz hw
 have h:=Refs.split d z w
 have hp:=MapsTo.pull (r.F.map (d.fst+d.snd).op) (r.L (z.blk d w))
 refine le_antisymm (le_inf ?_ ?_) ?_
 · have:=hp.comp (r.L_carry hz hb h.inl)
   rwa [← Functor.map_comp, ← op_comp,Preadditive.comp_add,d.inl_fst,
    d.inl_snd,add_zero,op_id,r.F.map_id,MapsTo.id_iff] at this
 · have:=hp.comp (r.L_carry hw hb h.inr)
   rwa [← Functor.map_comp, ← op_comp,Preadditive.comp_add,d.inr_fst,
    d.inr_snd,zero_add,op_id,r.F.map_id,MapsTo.id_iff] at this
 · rw [op_add,Functor.map_add]
   exact (((r.L_carry hb hz h.fst).mono_left inf_le_left).add
    ((r.L_carry hb hw h.snd).mono_left inf_le_right)).le_pull
private lemma diagonal_law (d:SumFrame X X Y):
  ∃ x:S.gen.pt Y, ∀ {z w:Refs S X},0≤z → 0≤w →
   subdeg (r.L z⊓r.L w) =
    subdeg (r.L z)+subdeg (r.L w)+wt Y*(z.blk d w).charge x:=by
 let d':=d.shear (-𝟙 X)
 have hd:d'.fst=d.fst+d.snd:=by simp [d',SumFrame.shear]
 have h:=(r.matches_zero X).blk (r.matches_one X) d'
 rw [hd,pushCut_bot,sup_bot_eq] at h
 refine ⟨S.gen.blk d' 0 (shift 1 0), ?_⟩
 intro z w hz hw
 have e:=r.degree (Refs.blk_nonneg d hz hw) h
 let f:=r.F.map (d.fst+d.snd).op
 have:Mono f:=mono_of_mono_fac (show f ≫ r.F.map d.inl.op=𝟙 _ by
  simp [f, ← Functor.map_comp, ← op_comp])
 rw [((clear_top _).push f).cutDeg_zero,zero_add,(clear_top _).sat_push,sat_top,push_top,
  ← push_pull,subdeg_push_mono,r.pull_diag d hz hw,
  mul_sub,Refs.volume_blk] at e
 rw [e,r.subdeg_L hz,r.subdeg_L hw,sub_eq_add_neg,neg_add,add_comm]
private lemma disjoint_sup {z w:Refs S X} (hz:0≤z) (hw:0≤w)
  (h : ∀ u,z u=0∨w u=0):
  r.L z⊔r.L w=⊤:=by
 classical
 obtain ⟨Y,⟨d⟩⟩:=(Gd.refl X).sum
 obtain ⟨x,e⟩:=r.diagonal_law d
 have q:(z.blk d w).charge x =
   (z.blk d 0).charge x+(Refs.blk d 0 w).charge x:=by
  obtain ⟨_,h₁,h₂,h₃⟩:=((z.blk d w).eventually_charge.and
   ((z.blk d 0).eventually_charge.and (Refs.blk d 0 w).eventually_charge)).exists
  rw [h₁,h₂,h₃,Jsum,Jsum,Jsum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases h u with hu | hu <;> simp [hu]
 have e₁:=e hz le_rfl
 have e₂:=e le_rfl hw
 simp only [r.L_zero,inf_top_eq,top_inf_eq,subdeg_top,deg_eq_zero] at e₁ e₂
 apply eq_of_subdeg_le le_top
 · rw [liftCut_sup,r.full hz,top_sup_eq,liftCut_top]
 · rw [subdeg_top,deg_eq_zero]
   have k:=subdeg_modular (r.L z) (r.L w)
   rw [e hz hw,q,mul_add] at k
   linarith only [e₁,e₂,k]
private lemma coprm {v w:P} (h:v≠w):(r.place v).Coprm (r.place w):=by
 intro s t
 change (r.depth v s).sub⊔(r.depth w t).sub=⊤
 simp only [depth]
 rw [← push_sup,r.disjoint_sup (Refs.const_nonneg v (le_max_right ..))
   (Refs.const_nonneg w (le_max_right ..)),push_top,image_eq_top_iff]
 · infer_instance
 · intro u
   rcases eq_or_ne u v with rfl | e
   · simp [Refs.const,h]
   · simp [Refs.const,e]
private lemma dirDist_spec_push {B:A.C} (d:Depth A) (U:Cut B) {T:Subobject B}
  (h:d.down B≤T):
  dirDist (d.spec U) (T.push (d.π B))=cutDeg U-subdeg (sat U⊓T):=by
 have e:(T.push (d.π B)).pull (d.π B)=T:=by
  rw [pull_push, ← pull_bot,Depth.π,pull_proj_bot,sup_eq_right.mpr h]
 rw [dirDist,Depth.spec, ← push_inf_pull,e,d.size_push_π,d.size_push_π,
   inf_assoc,inf_eq_right.mpr h,sub_sub_sub_cancel_right,subdeg_sat]
private lemma test (ht:0≤t) {z:(S.loc v).pt X} (hz:z∈Set.Icc 0 (shift t 0)):
  ∃ b:Subobject ((r.place v t).red (r.F.obj (op X))),
   size b=wt X*P.weight v*(t-vol z) ∧
   ∀ {x:S.gen.pt X} {U},r.Matches x U →
    dirDist ((r.place v t).spec U) b =
    wt X*P.weight v*gap z (S.R v (scale t x)):=by
 let y:=Refs.single v z
  (Bound.of_window (a:=0) (by simpa using hz.1) hz.2)
 have hy:0≤y:=Refs.single_nonneg hz.1
 have h:(r.place v t).down _≤r.L y:=by
  rw [r.down_place v X ht]
  apply r.L_anti hy
  intro u
  rcases eq_or_ne u v with rfl | e
  · simpa [y,Refs.const] using hz.2
  · simp [y,Refs.const,e]
 refine ⟨(r.L y).push ((r.place v t).π _), ?_, ?_⟩
 · rw [Depth.size_push_π,inf_eq_right.mpr h,r.down_place v X ht,
     r.subdeg_L hy,r.subdeg_L (Refs.const_nonneg v ht)]
   simp [y,Refs.const]; ring
 · intro x U hx
   rw [dirDist_spec_push _ _ h,r.degree hy hx,
     Refs.charge_single,Refs.volume_single,
     Solar.J_ind _ hx.ind ht hz.1 hz.2,HeightSystem.solar_apply,gap_inf,inf_comm]
   ring
variable {x y k:S.gen.pt X} {U V K:Cut (r.F.obj (op X))}
private lemma range (ht:0≤t) (hx:IsInd x):
  S.R v (scale t x)∈Set.Icc 0 (shift t 0):=by
 constructor
 · simpa using S.monotone_R v X (scale_nonneg t hx.nonneg)
 · simpa [scale_shift ht] using S.monotone_R v X (scale_mono t hx.le)
private lemma size_spec (ht:0≤t) (hx:r.Matches x U):
  size ((r.place v t).spec U)=wt X*P.weight v*(t-vol (S.R v (scale t x))):=by
 rw [Depth.size_spec _ hx.rational,hx.size_cut,(r.place v).cost_apply ht,
   HeightSystem.vol_R,vol_scale ht]
 change _*(P.weight v*t)=_
 ring
private lemma pair (ht:0≤t) (hx:r.Matches x U) (hy:r.Matches y V):
  dirDist ((r.place v t).spec U) ((r.place v t).spec V) =
  wt X*P.weight v*gap (S.R v (scale t y)) (S.R v (scale t x)):=by
 obtain ⟨b,hb,test⟩:=r.test v ht (range v ht hy.ind)
 have e:(r.place v t).spec V=b:=eq_of_le_of_size_le
  (dirDist_eq_zero.mp (by rw [test hy,gap_self,mul_zero]))
  (by rw [hb,r.size_spec v ht hy])
 rw [e,test hx]
private lemma triple (ht:0≤t) (hx:r.Matches x U) (hy:r.Matches y V)
  (hk:r.Matches k K):
  dirDist ((r.place v t).spec K) ((r.place v t).spec U⊔(r.place v t).spec V) =
  wt X*P.weight v*gap (S.R v (scale t x)⊓S.R v (scale t y)) (S.R v (scale t k)):=by
 obtain ⟨b,hb,test⟩:=r.test v ht
  ⟨le_inf (range v ht hx.ind).1 (range v ht hy.ind).1,
   inf_le_left.trans (range v ht hx.ind).2⟩
 have e:(r.place v t).spec U⊔(r.place v t).spec V=b:=by
  apply eq_of_le_of_size_le
  · apply sup_le
    · rw [← dirDist_eq_zero,test hx,gap_of_le inf_le_left,mul_zero]
    · rw [← dirDist_eq_zero,test hy,gap_of_le inf_le_right,mul_zero]
  · have p:=r.pair v ht hx hy
    rw [dirDist_eq_size_sup_sub,r.size_spec v ht hy,gap_inf,inf_comm] at p
    linarith only [p,hb]
 rw [e,test hk]
def realize:Realization S.toSystem S.h A where
 toHorizontal:=r.toHorizontal
 place:=r.place
 weight _:=rfl
 coprm:=r.coprm
 dirDist_spec_sup hx hy hk v _ ht:=r.triple v ht hx hy hk
lemma realize_horizontal:r.realize.toHorizontal=r.toHorizontal:=by rfl
end View
end CurveBSD.BSD.H.Bundles
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter
namespace BSD.P2.Assembly
open Primary SharedCat
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι}
  {r:Option Level → ℝ}
namespace Lab
open CategoryTheory CategoryTheory Subobject CurveBSD.BSD.P2.Count
variable {Q:Pole}
lemma slide_period (R:Register p) (h:R.world.Local r R.coords)
  (hq:Pin R.F Q) {w} (ew:p.W-Q.width=w) (hw:0<w):
  Period r (Set.Iic R.F) w R.loc (fun B => R.cut (Q+B)):=by
 have e:p.W-w=Q.width:=ew ▸ sub_sub_cancel ..
 have le:=sub_nonneg.mp (e.symm ▸ hq.width)
 let i:=R.world.slide R.coords w p.W Q
 have mi:Mono i:=R.world.mono_slide _ hq e
 have maps:(R.world.loc R.coords w).Maps R.loc (push i):=by
  have:=mono_feed (hq.at_gap R.coords e) (scalar_inj ..)
  exact h.push _
 have anchor (a:Pole) (ha:a.IsAnchor):
   R.cut (Q+a)=push i (R.world.cut R.coords w a):=by
  rw [splitCut _ hq.val.1 ha,Register.cut,
   World.cut_pin _ _ _ hq.val.1,World.cut_anchor _ _ _ ha,World.cut_anchor _ _ _ ha]
  have hp:pull i (R.world.anchor R.coords p.W a)=R.world.anchor R.coords w a:=
   R.world.pull_anchor hw.le le (hq.at_gap _ e) (scalar_inj ..) a
  rw [← hp,push_pull,R.world.image_slide _ hq e]
 have pin (a:Pole) (ha:Pin R.F a):
   R.cut (Q+a)=push i (R.world.cut R.coords w a):=by
  rw [Register.cut,World.cut_pin _ _ _ (hq.add ha).val.1,
   World.cut_pin _ _ _ ha.val.1,R.world.push_slide_pin _ hq ha e]
 have box (B:FreqBox) (t):=anchor _ (B.isAnchor_pole t)
 let per:=h.period hw
 refine {cost := ?_,span := ?_,cross := ?_,digit := ?_}
 · intro B t hw ok
   rw [box]
   exact maps.costLe (per.cost B t hw ok)
 · intro _ B _ s t C f test hs act ok
   let hom:InfHom _ _:=⟨push i,push_inf i⟩
   have e':=map_finset_inf' hom hs (fun j => R.world.cut R.coords w ((C j).pole (f j)))
   simp_rw [anchor 0 (.zero),box]
   exact e' ▸ (maps.span (per.span test hs act ok))
 · intro a j B C u ok b lt act
   rw [box,box]
   exact maps.le (per.cross a j B C u ok b lt act)
 · intro a x t s ok ht lt hw
   have hs:=ht.trans lt
   rw [pin _ ⟨smul_nonneg hs.le (Sector.pole_nonneg _),
    (a.target.isPin_pole.smul _),(a.atLevel_target ok).smul _⟩,
    anchor _ ((a.pool_isAnchor x).smul _)]
   exact maps.le (per.digit a x ok ht lt ((mul_le_of_le_one_right hs.le a.target_width_le).trans hw))
variable (l:Lab p r) {A:Pole}
lemma growsTint (t:Tint):
  ∀ᶠ n in l.u,t.Allowed (Set.Iic (l.reg n).F):=by
 cases t with
 | all => exact .of_forall (fun _ => trivial)
 | single F _ => exact l.grows.eventually (eventually_ge_atTop F)
lemma period (hq:0≤Q) (hp:Q.IsPin)
  (hw:0<p.W-Q.width):
  ∀ᶠ n in l.u,Period r (Set.Iic (l.reg n).F) (p.W-Q.width)
   (l.reg n).loc (fun B => (l.reg n).cut (Q+B)):=by
 filter_upwards [l.growsPole Q] with n hn
 exact slide_period _ (l.tests n) ⟨hq,hp,hn⟩ rfl hw
lemma cost_pin (n) (hp:A.IsPin):
  (l.reg n).loc.costLe ((l.reg n).cut A) 0:=by
 rw [Register.cut,World.cut_pin _ _ _ hp]
 exact (l.tests n).costLe_fmap _ _
lemma cost_jet (n i x a):
  (l.reg n).loc.costLe (((l.reg n).jet i x).level a) 0:=by
 rw [Register.jet_level]
 exact (l.tests n).costLe_fmap _ _
end Lab
def Fee (r:Option Level → ℝ) (w:ℝ) (A:Pole) (c:ℝ):=
 0≤A ∧ ∀ {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι}
  (l:Lab p r) {Q:Pole},0≤Q → Q.IsPin → p.W-Q.width=w →
   ∀ᶠ n in l.u,(l.reg n).loc.costLe ((l.reg n).cut (Q+A)) c
namespace Fee
variable {w:ℝ} {A B:Pole}
lemma pin (ha:0≤A) (h:A.IsPin):Fee r w A 0:=
 ⟨ha,fun l _ _ hp _ => .of_forall (fun n => l.cost_pin n (hp.add h))⟩
lemma box {b:FreqBox} (hw:b.μ≤w) (t):
  Fee r w (b.pole t) (b.bound t r w):=by
 refine ⟨b.pole_nonneg _,fun l _ hq hp e => ?_⟩
 subst w
 filter_upwards [l.period hq hp (b.μ_pos.trans_le hw),l.growsTint t]
  with n hn ht
 exact hn.cost b t hw ht
lemma empty (ha:0≤A) (hw:w≤0):Fee r w A 0:=by
 refine ⟨ha,fun l Q hq hp e => ?_⟩
 filter_upwards [l.growsPole Q,l.growsPole (Q+A)] with n h1 h2
 have h:=sub_nonpos.mp (e.trans_le hw)
 have h':=h.trans (Pole.width_le_width (le_add_of_nonneg_right ha))
 rw [Register.cut_bot _ (add_nonneg hq ha) h2 h',← Register.cut_bot _ hq h1 h]
 exact l.cost_pin n hp
lemma sup {a b:ℝ} (ha:Fee r w A a) (hb:Fee r w B b):
  Fee r w (A⊔B) (a+b):=by
 refine ⟨ha.1.trans le_sup_left,fun l Q hq hp e => ?_⟩
 filter_upwards [ha.2 l hq hp e,hb.2 l hq hp e,l.growsPole (Q+A),l.growsPole (Q+B)]
  with n h1 h2 h3 h4
 rw [add_sup,Register.cut_sup _ (add_nonneg hq ha.1) h3 (add_nonneg hq hb.1) h4]
 exact (l.tests n).costLe_inf h1 h2
lemma sup_ex (ha : ∃ a,Fee r w A a) (hb : ∃ b,Fee r w B b):
  ∃ c,Fee r w (A⊔B) c:=by
 obtain ⟨a,ha⟩:=ha
 obtain ⟨b,hb⟩:=hb
 exact ⟨_,ha.sup hb⟩
open FreqBox in
lemma exists_fee (r:Option Level → ℝ) (w) (ha:0≤A):
  ∃ c,Fee r w A c:=by
 rcases le_or_gt w 0 with hw|hw
 · exact ⟨_,empty ha hw⟩
 have e:A=A.pin⊔A.anchor:=by
  apply Pole.ext'
  · intro x
    simpa using (sup_eq_left.mpr (ha (.inl x))).symm
  · intro x
    simpa using (sup_eq_right.mpr (ha (.inr x))).symm
 rw [e]
 refine sup_ex ⟨_,pin (Pole.pin_nonneg ha) (by simp)⟩ ?_
 obtain ⟨_,hl⟩:=A.anchor.exists_atLevel
 obtain ⟨s,t,h⟩:=exists_tiling_small (Pole.anchor_nonneg ha) (by simp) hl hw
 rcases s.eq_empty_or_nonempty with rfl|hne
 · rw [t.eq_sum,Finset.sum_empty]
   exact ⟨_,pin le_rfl (.zero)⟩
 rw [t.eq_sup' hne]
 exact Finset.sup'_induction (p:=fun B => ∃ c,Fee r w B c)
  hne Tile.pole (fun _ ha _ hb => sup_ex ha hb) (fun i hi => ⟨_,box (h i hi) _⟩)
end Fee
open Classical in
def tariff (r:Option Level → ℝ):Tariff where
 r:=r
 fee w A:=if h:0≤A then (Fee.exists_fee r w h).choose else 0
lemma Price.ok {A w c} (h:Price (tariff r) w A c):Fee r w A c:=by
 cases h with
 | fee ha =>
   simp only [tariff,dite_eq_left ha]
   exact Exists.choose_spec _
 | pin ha hp => exact .pin ha hp
 | box hw => exact .box hw _
namespace Lab
variable (l:Lab p r) {Q A B:Pole}
lemma fee (ha:0≤A):
  ∃ c, ∀ᶠ n in l.u,(l.reg n).loc.costLe ((l.reg n).cut A) c:=by
 obtain ⟨c,h⟩:=Fee.exists_fee r p.W ha
 exact ⟨c,by simpa using h.2 l le_rfl (.zero) (by simp)⟩
lemma test_span (hq:0≤Q) (hp:Q.IsPin)
  {v} (h:Span (p.W-Q.width) v A B):
  ∀ᶠ n in l.u,(l.reg n).loc.span v ((l.reg n).cut Q)
   ((l.reg n).cut (Q+A)) ((l.reg n).cut (Q+B)):=by
 cases h with
 | @test _ D _ s t C f test hs act =>
   have hw:=(mul_pos D.pos (logPeriod_pos _)).trans_le act
   filter_upwards [l.growsPole Q,l.period hq hp hw,l.growsTint t,
    eventually_all.mpr (fun i:s => l.growsPole ((C i).pole (f i)))]
    with n hl per ht hm
   let R:=l.reg n
   have e:=(inf_sup' (fun P => 0≤P∧P.AtLevel R.F) (fun P => R.cut (Q+P))
    (fun hx hy => ⟨⟨hx.1.trans le_sup_left,hx.2.sup hy.2⟩,by
     rw [add_sup]
     exact R.cut_sup (add_nonneg hq hx.1) (hl.add hx.2) (add_nonneg hq hy.1) (hl.add hy.2)⟩)
    hs (fun i => (C i).pole (f i))
    (fun i hi => ⟨(C i).pole_nonneg _,hm ⟨i,hi⟩⟩)).2
   rw [e]
   simpa using per.span test hs act ht
end Lab
end BSD.P2.Assembly
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Model
open CAT H2 Ink P2 Count Filter Filter
variable {σ:Scale} {F:Level} {G:Rig} {T:Set ℝ}
structure Sketch (U:Burner (places F) G σ T) (v:FPlace F) where
 mark {D:CountCat σ} (f:Trace v.p D):U.st (some v) (tag D)
 centered {D:CountCat σ} (f:Trace v.p D):Centered (mark f)
 full {D:CountCat σ} (h : ∀ n,Dies v.p (D n)) {t:ℝ} (ht:0≤t):
  mark (Trace.full h t)=U.c (some v) t (tag D)
 dist_mark {D:CountCat σ} (f g:Trace v.p D):dist (mark f) (mark g)^2=f.energy g
 emits {D E:CountCat σ} (f:Trace v.p D) (g:Trace v.p E) (e : ∀ n,D n →+ E n)
  (h : ∀ᶠ n in σ.f, ∀ r∈belt v.p,
   f.ker n r≤(g.ker n r).comap (Bits.map v.p (e n))):
  U.emits (mark f) (asTag D E fun n => e n) (mark g)
structure Request (σ:Scale) (F:Level) where
 s:Shade F
 B:FreqBox
 c:Coords σ
 bound:ℝ
 generators:Generators s.K bound
namespace Request
variable (r:Request σ F)
abbrev reel (M:Radix σ):=spool r.s.K r.c M
def rank:=r.c.volume*r.B.μ
def price (t:Tariff) (w:ℝ):=t.price r.s r.bound r.B r.c.volume w
abbrev wash (v:FPlace F):=Wash.basic (r.s.branch v)
abbrev margin (v:FPlace F):=Wash.high v.p r.B
abbrev pad (v:FPlace F) (h:ℝ):=digits r.s.K r.c v.p (r.margin v h)
def mask (v:FPlace F) (h:ℝ):Trace v.p (r.pad v h):=
 (r.wash v).sketch r.B r.c (r.margin v h) h
def readTag (v:FPlace F) (M:Radix σ) (h:ℝ):Label.Map (tag (r.reel M)) (tag (r.pad v h)):=
 asTag _ _ fun n z =>
  pack _ _ (pRadix σ v.p (r.margin v h)) n (unpack _ _ M n z)
end Request
structure Palette (U:Burner (places F) G σ T) (S:Set (FPlace F)) where
 sketch (v:FPlace F) (hv:v∈S):Sketch U v
variable {U:Burner (places F) G σ T} {S:Set (FPlace F)}
def Sketch.Writes {v:FPlace F} (s:Sketch U v)
  (r:Request σ F) (M:Radix σ) (h:ℝ)
  (z:U.st (some v) (tag (r.reel M))):Prop:=
 U.emits z (fun _ => id) (U.c (some v) 0 (tag (r.reel M))) ∧
 U.emits z (r.readTag v M h) (s.mark (r.mask v h))
namespace Palette
structure Runner (P:Palette U S) (t:Tariff)
  (r:Request σ F) (M:Radix σ)
  (x:U.st none (tag (r.reel M))):Prop where
 centered:Centered x
 norm:dist 0 x^2≤r.rank
 height:U.h x≤(r.price t M.width:ℝ)
 writes (v) (hv:v∈S) (h:ℝ) (hp:0<h):
  (P.sketch v hv).Writes r M h (U.R v (scale h x))
def Broad (P:Palette U S) (t:Tariff):Prop:=
 ∀ (r:Request σ F) (w:ℝ), ∃ M:Radix σ,w≤M.width ∧ ∃ x,P.Runner t r M x
end Palette
def FD (t:Tariff) (σ:Scale) (F:Level) (S:Set (FPlace F))
  (o:Ornament (places F)):Prop:=
 ∃ G:Rig, ∃ U:PRE (places F) G σ,
  o.On U.toHSystem ∧ ∃ P:Palette U S,P.Broad t
namespace Sketch
variable {v:FPlace F} (s:Sketch U v) {D:CountCat σ} (f g:Trace v.p D)
lemma norm:dist 0 (s.mark f)^2=(Trace.full f.dies 0).energy f:=by
 rw [← s.dist_mark,s.full _ le_rfl,U.c_zero]
variable {f g} in
lemma mark_eq (h:f.Matches g):s.mark f=s.mark g:=by
 simpa [h.energy_zero] using s.dist_mark f g
lemma dist_shift {t} (ht:0≤t):
  dist (s.mark (f.shift t)) (s.mark (g.shift t))=dist (s.mark f) (s.mark g):=by
 apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
 rw [s.dist_mark,s.dist_mark,f.energy_shift_both g ht]
lemma ray:CAT.Ray (fun t => s.mark (f.shift t)) √(tag D).rate:=by
 intro x y hx hy
 apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
 rw [s.dist_mark,f.energy_shift _ hx,f.energy_comm,f.energy_shift _ hy,
  ← s.dist_mark,dist_self,f.cost_shift hy,rate_tag,mul_pow,
  sq_abs,Real.sq_sqrt ENNReal.toReal_nonneg]
 ring
lemma mark_shift {t} (ht:0≤t):
  s.mark (f.shift t)=(U.hot (some v) _).flow (s.mark f) t:=by
 let D':=U.hot (some v) (tag D)
 refine (s.ray f).unique (C:=dist (s.mark f) 0+dist 0 (s.mark f))
  (D'.ray (s.mark f)) ?_ ?_ ht
 · rw [Direction.flow_zero,s.mark_eq f.shift_zero]
 filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
 apply (dist_triangle _ (D'.flow 0 z) _).trans
 refine add_le_add ?_ (D'.short ..)
 have hm:(Trace.full f.dies z).Matches ((Trace.full f.dies 0).shift z):=
  Eventually.of_forall fun _ _ hr => by
   simp [Trace.ker_full _ _ _ hr,Trace.ker_shift _ _ _ hr,slide_zero]
 rw [show D'.flow 0 z=_ from U.hot_flow _ hz _,← s.full f.dies hz,
   s.mark_eq hm,s.dist_shift _ _ hz,s.full _ le_rfl,U.c_zero]
lemma hot_dist {t} (ht:0≤t):
  dist ((U.hot (some v) _).flow (s.mark f) t) ((U.hot (some v) _).flow (s.mark g) t) =
   dist (s.mark f) (s.mark g):=by
 rw [← s.mark_shift _ ht,← s.mark_shift _ ht,s.dist_shift _ _ ht]
variable {f g} in
lemma emits_id (h:f.Forces g):U.emits (s.mark f) (fun _ => id) (s.mark g):=by
 have e:=s.emits f g (fun _ => AddMonoidHom.id _)
  (h.mono fun n hn r hr => by simpa using hn r hr)
 convert e using 1
 funext n x
 exact ((enc D n).apply_symm_apply x).symm
lemma emits_self:U.emits (s.mark f) (fun _ => id) (s.mark f):=
 s.emits_id (Trace.Matches.refl f).forces
lemma emits_zero:U.emits (s.mark f) (fun _ => id) (U.c (some v) 0 (tag D)):=by
 rw [← s.full f.dies le_rfl]
 exact s.emits_id <| Eventually.of_forall fun _ _ hr => by
  simp [Trace.ker_full _ _ _ hr,slide_zero]
end Sketch
namespace Sketch
variable {A:Anchored (places F) G σ} {v:FPlace F}
 (s:Sketch A.toBurner v) {D:CountCat σ} (f:Trace v.p D)
lemma mark_shift_spin {t} (ht:0≤t):
  s.mark (f.shift t)=(A.spin (some v) _).shift t (s.mark f):=by
 rw [s.mark_shift _ ht,A.hot_eq_spin _ _ _ ht]
lemma coord:(A.spin (some v) _).coord 0 (s.mark f)=f.cost:=by
 have e:=(A.spin (some v) _).dist_shift_sq 0 (s.mark f) 1
 rw [← s.mark_shift_spin _ zero_le_one,s.norm,s.norm,Trace.energy_comm,Trace.energy_shift _ _ zero_le_one,
  f.energy_comm,Trace.cost_full _ le_rfl,A.spin_speed,rate_tag,Real.sq_sqrt ENNReal.toReal_nonneg] at e
 linarith
end Sketch
namespace Request
variable (r:Request σ F)
lemma price_nonneg (t:Tariff) {w} (h:0≤w):0≤r.price t w:=
 mul_nonneg (mul_nonneg r.c.volume_nonneg r.B.ν_pos.le)
  (add_nonneg h (mul_nonneg r.B.pos.le (t.error_pos r.B r.generators).le))
lemma readTag_rep (v:FPlace F) (M:Radix σ) (h:ℝ):
  Lab.Rep ((CC σ).map (digit _ _ M _ _:r.reel M ⟶ r.pad v h)) (r.readTag v M h):=
 CC_rep (digit_rep ..)
end Request
namespace Sketch
variable {A:Anchored (places F) G σ} {v:FPlace F} (s:Sketch A.toBurner v)
def Selected (Q:Bouquet A):Prop:=
 ∀ {D:CountCat σ} (f:Trace v.p D),s.mark f∈Q.set (some v) (tag D)
end Sketch
namespace Palette
def shrink (P:Palette U S) (S':Set (FPlace F)) (h:S'⊆S):Palette U S':=
 ⟨fun v hv => P.sketch v (h hv)⟩
lemma Runner.finite {P:Palette U S} {t r M x} (h:P.Runner t r M x):
  U.h x<⊤:=
 h.height.trans_lt (WithTop.coe_lt_top _)
def Complete (P:Palette U S) (t:Tariff):Prop:=
 ∀ (r:Request σ F) (M:Radix σ),r.B.h*Real.log 2≤M.width → ∃ x,P.Runner t r M x
variable {A:Anchored (places F) G σ}
def Selected (P:Palette A.toBurner S) (Q:Bouquet A):Prop:=
 ∀ v hv,(P.sketch v hv).Selected Q
def Finished (P:Palette A.toBurner S) (t:Tariff) (Q:Bouquet A):Prop:=
 P.Selected Q ∧ ∀ (r:Request σ F) (M:Radix σ),r.B.h*Real.log 2≤M.width →
  ∃ x∈Q.set none (tag (r.reel M)),P.Runner t r M x
end CurveBSD.BSD.H.Model.Palette
end
end
section
open Filter
namespace CurveBSD.BSD.H.Model
open H2 P2 Count Filter Filter
def Closes {F:Level} (o:Set (FPlace F) → Ornament (places F)):Prop:=
 ∀ (u:Ultrafilter ℕ) (s:ℕ → Set (FPlace F)) (_hs : ∀ v, ∀ᶠ n in u,v∈s n)
  {G:ℕ → Rig} (S : ∀ n,HSystem (places F) (G n)),
  (∀ n,(o (s n)).On (S n)) → (o Set.univ).On (HSystem.ul u S)
def Input:Prop:=
 ∃ t:Tariff, ∀ F:Level,
  ∃ o:Set (FPlace F) → Ornament (places F),
   Approx.Warm (o Set.univ).theory ∧
   (∀ {G:Rig} (S:HSystem (places F) G),
    (o Set.univ).On S → Sync.Markable Set.univ S.toSystem S.h) ∧
   Closes o ∧
   ∀ (σ:Scale) (s:Finset (FPlace F)),s.Nonempty → FD t σ F s (o s)
end CurveBSD.BSD.H.Model
end
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
namespace Canvas.DisplayImpl
open CategoryTheory CategoryTheory Limits SharedCat CurveBSD.BSD.P2.Count CountCat Filter Topology
variable {F L:Level}
structure Deck (F L:Level) where
 d:ℕ
 degree:F.degree*d=L.degree
 le:F≤L
 r:Fin d → Qbar
 mem (i):r i∈L.toIntermediateField
 ind:LinearIndependent F r
lemma Deck.nonempty (h:F≤L):Nonempty (Deck F L):=by
 let:Algebra F L:=(Level.incl h).toAlgebra
 have:IsScalarTower F L Qbar := .of_algebraMap_eq fun _ => rfl
 haveI:Module.Free F L:=Module.Free.of_divisionRing F L
 let b:=Module.finBasis F L
 let g:=IsScalarTower.toAlgHom F L Qbar
 exact ⟨⟨_,Module.finrank_mul_finrank ..,h,fun i => b i,fun i => (b i).2,
  b.linearIndependent.map' g.toLinearMap (LinearMap.ker_eq_bot.mpr g.injective)⟩⟩
private lemma Deck.inj (D:Deck F L) {x y:Fin D.d → Qbar}
  (hx : ∀ i,x i∈F.toIntermediateField) (hy : ∀ i,y i∈F.toIntermediateField)
  (h : ∑ i,x i*D.r i = ∑ i,y i*D.r i) (i):x i=y i:=by
 let g (i):F:=⟨_,sub_mem (hx i) (hy i)⟩
 have hz : ∑ j,g j•D.r j=0:=by
  change ∑ j,(x j-y j)*D.r j=0
  simp only [sub_mul,Finset.sum_sub_distrib,h,sub_self]
 exact sub_eq_zero.mp (congrArg Subtype.val (Fintype.linearIndependent_iff.mp D.ind g hz i))
private lemma bound_const {r:Qbar} (σ:Scale) (I:ℕ → Type)
  (hr:r∈L.toIntermediateField):
  Bound σ L 0 (fun n (_:I n) => r) where
 mem:=Eventually.of_forall fun _ _ => hr
 point v ε hε:=(σ.le_rad hε (v.abs r)).mono fun n hn _ => by simpa
 outside:=by
  let p:=(Pole.growth r)⁺
  refine ⟨p.finite_baseSupport.toFinset,Eventually.of_forall fun _ _ v hv => ?_⟩
  have h:p (.inl v)=0:=by
   by_contra h'
   exact hv ((Set.Finite.mem_toFinset _).mpr (Pole.mem_baseSupport h'))
  exact (Pole.fits_posPart_growth r v).trans (by rw [h,Real.exp_zero])
private lemma bound_sum {σ:Scale} {I:ℕ → Type} {J:Type} [Fintype J] {p:Pole}
  {x:J → ∀ n,I n → Qbar} (h : ∀ j,Bound σ L p (x j)):
  Bound σ L p (fun n i => ∑ j,x j n i):=by
 classical
 generalize (Finset.univ:Finset J)=s
 induction s using Finset.induction_on with
 | empty => simp only [Finset.sum_empty]; exact (Bound.zero (σ:=σ) (F:=L) (p:=p) (I:=I))
 | insert _ _ ha ih =>
   simp only [Finset.sum_insert ha]
   exact (h _).add ih
abbrev target (C:Canvas) (L:Level):Canvas:=⟨C.u,L,1,zero_lt_one⟩
variable {C:Canvas} {ι:Type}
abbrev Deck.copies (D:Deck C.F L) (ι:Type):
  Copies (C.scale ι) ((target C L).scale ι) where
 blocks:=⟨fun _ => Fin D.d⟩
 factor:=C.c
 pos:=C.c_pos
 same:=rfl
 k:=rfl
 limit:=by
  apply tendsto_const_nhds.congr
  intro n
  rw [eq_div_iff (((target C L).scale ι).s_pos n).ne',scale_s,scale_s]
  change C.c*(_*((L.degree:ℝ)*1))=_*(Fintype.card (Fin D.d):ℝ)
  rw [Fintype.card_fin,← D.degree,Nat.cast_mul]
  ring
namespace Deck
variable {p s:Pole} (D:Deck C.F L) (A:ℕ → Qbar) (J:ℕ → Type)
private def assemble (n):(Fin D.d → J n → Qbar) →+ (J n → Qbar) where
 toFun x j:=(∑ b,x b j*D.r b)*A n
 map_zero':=by funext j; simp
 map_add' x y:=by funext j; simp [add_mul,Finset.sum_add_distrib]
private lemma faithful (n) (hA:A n≠0):
  Set.InjOn (D.assemble A J n) {x | ∀ b j,x b j∈C.F.toIntermediateField}:=by
 intro x hx y hy h
 funext b j
 exact D.inj (fun b => hx b j) (fun b => hy b j)
  (mul_right_cancel₀ hA (congrFun h j)) b
private lemma safe (hA:ScalarBound ((target C L).scale ι) L s A)
  {I:Index} {x : ∀ n,I n → Fin D.d → J n → Qbar}
  (hx:BB (C.scale ι) C.F p ((D.copies ι).flat x)):
  BB ((target C L).scale ι) L (p+s) (fun n i => D.assemble A J n (x n i)):=by
 let y (b:Fin D.d) (n) (i:I n×J n):=x n i.1 b i.2*D.r b
 have hy (b):Bound ((target C L).scale ι) L p (y b):=by
  have ht:=((D.copies ι).resize_bound hx).extend D.le
  rw [← add_zero p]
  exact (ht.reindex (fun n (i:I n×J n) => ((i.1,b),i.2))).mul (bound_const _ _ (D.mem b))
 exact (bound_sum hy).mul (Bound.reindex hA (fun _ _ => ()))
private lemma square [∀ n,Fintype (J n)] (K:ℕ → Type) (n)
  (M:Matrix (K n) (J n) Qbar) (x):
  D.assemble A K n (fun b => M.mulVec (x b))=M.mulVec (D.assemble A J n x):=by
 funext k
 change (∑ b,(∑ j,M k j*x b j)*D.r b)*A n =
   ∑ j,M k j*((∑ b,x b j*D.r b)*A n)
 simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
 exact Finset.sum_comm
def carry [Fintype ι] [DecidableEq ι] (P:ι → Pencil) (a:ι → ℚ)
  (hs:s.Valid L) (hw:s.width=0):
  Carry (D.copies ι) s id P a a:=by
 let A:=fun n => balance L s (((target C L).scale ι).k n)
 have hA:=(balance_spec hs hw).scalarBound ((target C L).scale ι)
 have ha (n):A n≠0:=(balance_spec hs hw).nonzero _
 refine ⟨D.le,hs,hw,?_,D.assemble A (Box P a),?_,?_,?_⟩
 · change volume a⁺ / C.c*C.c=volume a⁺ / 1
   rw [div_mul_cancel₀ _ C.c_pos.ne',div_one]
 · exact fun hp => ⟨hp,(hp.mono D.le).add hs,D.safe _ _ hA⟩
 · exact Eventually.of_forall fun n => D.faithful _ _ _ (ha n)
 · intro i t
   refine ⟨D.assemble A (C.slice P a i t),?_,?_,?_⟩
   · exact fun hp => ⟨hp,(hp.mono D.le).add hs,D.safe _ _ hA⟩
   · exact Eventually.of_forall fun n => D.faithful _ _ _ (ha n)
   · exact fun x n z => D.square A (C.coords P a) (C.slice P a i t) n (C.blade P a i t x n) z
end Deck
variable [Fintype ι] [DecidableEq ι] {P:ι → Pencil}
 [∀ i,(P i).IsArith] {p q:Pole} {e:Term (Marker P)}
private lemma rise (h:C.F≤L) (hp:p.Valid C.F) (hq:q.Valid L) (hw:q.width=p.width)
  (a:ι → ℚ) (he : ∀ m∈e.vars,m.AtLevel C.F) (t:ℝ):
  (target C L).levelLength P a q e t =
   size ((e.eval (C.mark P a p)).level t)*C.c:=by
 have het : ∀ m∈e.vars,m.AtLevel L:=by
  intro m hm
  specialize he m hm
  cases m with
  | pin => exact fun hd => Pole.AtLevel.mono (he hd) h
  | jet => exact Pencil.GoodPoint.mono he h
 obtain ⟨D⟩:=Deck.nonempty h
 let A:=D.carry P a (hq.sub (hp.mono h)) (by rw [Pole.width_sub,hw,sub_self])
 rw [levelLength_eq (C:=target C L) hq het]
 have ht:=A.size_eval hp e he t
 rw [Term.eval_rename,add_sub_cancel] at ht
 have hid:Marker.map (P:=P∘id) (Q:=P) id (fun _ => rfl)=id:=by
  funext m; cases m <;> rfl
 rw [hid] at ht
 exact ht
lemma size_eval (a:ι → ℚ) (hp:p.Valid C.F) (he : ∀ m∈e.vars,m.AtLevel C.F)
  (t:ℝ):
  size ((e.eval (C.mark P a p)).level t) =
   volume a/C.c*reference C.u P a p.width e t:=by
 by_cases hv:volume a=0
 · have : ¬ ∀ i,0<a i:=fun h => (volume_pos h).ne' hv
   push Not at this
   obtain ⟨i,hi⟩:=this
   rw [hv,zero_div,zero_mul,eq_bot_of_nonpos (U:=(e.eval (C.mark P a p)).level t) hi,size_bot]
 have ht:Tendsto
   (fun L => (target C L).levelLength P a (p.width•Pole.H) e t)
   atTop (𝓝 (size ((e.eval (C.mark P a p)).level t)*C.c)):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop C.F] with L h
  exact (rise h hp (Pole.Valid.H.smul _) (by simp) a he t).symm
 rw [reference,ht.limUnder_eq]
 have:=C.c_pos.ne'
 field_simp
end CurveBSD.BSD.P2.Canvas.DisplayImpl
end
section
namespace CurveBSD.BSD.P2
open SharedCat
namespace Canvas
variable {C:Canvas} {ι:Type} [Fintype ι] [DecidableEq ι] {P:ι → Pencil}
 [∀ i,(P i).IsArith] {p:Pole} {e:Term (Marker P)}
lemma size_eval (a:ι → ℚ) (hp:p.Valid C.F) (he : ∀ m∈e.vars,m.AtLevel C.F)
  (t:ℝ):
  size ((e.eval (C.mark P a p)).level t) =
   volume a/C.c*reference C.u P a p.width e t:=by
 exact DisplayImpl.size_eval a hp he t
end CurveBSD.BSD.P2.Canvas
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter CategoryTheory CategoryTheory
open scoped Classical
namespace BSD.P2.Collision
open SharedCat CurveBSD.BSD.P2.Count
def Uses (q:Marker family → Prop) (e:Expr) := ∀ a∈e.vars,q a
abbrev Here (F:Level):=Uses (fun a => a.AtLevel F)
lemma uses_inf (q) (e d:Expr):Uses q (e.inf d) ↔ Uses q e∧Uses q d:=by
 simp [Uses]; grind
lemma Uses.meet {q} {ι:Type*} {s:Finset ι} (hs:s.Nonempty) {f:ι → Expr}
  (h : ∀ i∈s,Uses q (f i)):Uses q (meet s f):=
 (all_meet hs f _ (uses_inf q)).2 h
namespace Uses
variable {q:Marker family → Prop} {e d:Expr}
lemma add (he:Uses q e) (hd:Uses q d):Uses q (e.add d):=
 show Uses q (e.inf d) from (uses_inf _ _ _).2 ⟨he,hd⟩
lemma scale (he:Uses q e) (r):Uses q (e.scale r):=he
end Uses
lemma good {F:Level} (x:F):(family ()).GoodPoint (some x) F:=by
 change Pencil.line.GoodPoint _ _
 constructor
 · intro n
   simp [PowerSeries.coeff_C,PowerSeries.coeff_X]
   apply add_mem <;> split <;> simp
 · intro n; simp [PowerSeries.coeff_one]; split <;> simp
 · intro _ n; simp [PowerSeries.coeff_one]; split <;> simp
lemma here_atX {F:Level} (x:F):Here F (atX x):=by
 simp [Here,Uses,atX]
 exact good _
lemma here_jet {F:Level} (x:F) (a):Here F (jet a x):=
 (here_atX x).scale _
lemma here_pin {F:Level} {d:Pole} (h:d.Valid F):Here F (pin d):=by
 simp [Here,Uses,pin]
 exact fun _ => h.2
structure Desk where
 u:Factorial
 F:Level
 a:ℚ
 ha:0<a
namespace Desk
variable (D:Desk)
lemma pos:(0:ℝ)<D.a:=by exact_mod_cast D.ha
abbrev widths:Unit → ℚ:=fun _ => D.a
def canvas:Canvas:=⟨D.u,D.F,Canvas.volume D.widths,Canvas.volume_pos (fun _ => D.ha)⟩
abbrev σ:=D.canvas.scale Unit
abbrev c:=D.canvas.coords family D.widths
abbrev obj:=D.canvas.obj family D.widths
abbrev read:=D.canvas.read family D.widths
lemma vol:Canvas.volume D.widths/D.canvas.c=1:=div_self D.canvas.c_pos.ne'
lemma length (p):len (D.obj p)=p.width⁺ := by
 rw [Canvas.len_obj,posPart_of_nonneg (fun i => D.ha.le:0≤D.widths),
  D.vol,one_mul]
def cut (p) (e:Expr):=(e.eval (D.canvas.mark family D.widths p)).level
variable {D} {p d:Pole} {e b:Expr} {s t w:ℝ}
lemma size_cut (hp:p.Valid D.F) (he:Here D.F e) (t):
  size (D.cut p e t)=reference D.u family D.widths p.width e t:=by
 rw [cut,Canvas.size_eval (C:=D.canvas) (e:=e) D.widths hp he,D.vol,one_mul]; rfl
lemma lower (h:s≤t):D.cut p e t≤D.cut p e s:=
 (e.eval _).antitone h
lemma scale {r} (hr:0<r):
  D.cut p (e.scale r) t=D.cut p e (t/r):=
 Score.level_scale _ hr _
lemma cut_jet (x:Qbar):
  D.cut p (jet D.a x) t=D.cut p (atX x) (t*D.a):=by
 rw [jet,scale (inv_pos.mpr D.pos),div_inv_eq_mul]
lemma meet_iff {ι:Type*} {S:Finset ι} (hne:S.Nonempty) {X:Subobject (D.obj p)} {f:ι → Expr}:
  X≤D.cut p (meet S f) t ↔ ∀ i∈S,X≤D.cut p (f i) t:=
 all_meet hne f (fun e => X≤D.cut p e t) (fun _ _ => le_inf_iff)
lemma add_iff {X:Subobject (D.obj p)}:
  X≤D.cut p (e.add b) t ↔ ∀ r s,r+s<t → X≤D.cut p e r⊔D.cut p b s:=by
 simp [cut,Term.eval,Score.level_add]
lemma add_least {X:Subobject (D.obj p)} (he:D.cut p e 0=⊤) (hb:D.cut p b 0=⊤)
  (h : ∀ r s,0<r → 0<s → r+s<t → X≤D.cut p e r⊔D.cut p b s):
  X≤D.cut p (e.add b) t:=by
 refine add_iff.mpr fun r s hlt => ?_
 rcases le_or_gt r 0 with hr|hr
 · exact le_sup_of_le_left (le_trans (by rw [he]; exact le_top) (lower hr))
 rcases le_or_gt s 0 with hs|hs
 · exact le_sup_of_le_right (le_trans (by rw [hb]; exact le_top) (lower hs))
 exact h _ _ hr hs hlt
lemma atX_zero (hp:p.Valid D.F) (x:D.F):D.cut p (atX x) 0=⊤:=
 Canvas.jetScore_zero hp (good x)
lemma jet_zero (hp:p.Valid D.F) (x:D.F):D.cut p (jet D.a x) 0=⊤:=by
 rw [cut_jet,zero_mul,atX_zero hp]
lemma cut_pin (hp:p.Valid D.F) (hd:d.Valid D.F) (hd':0<d) (ht:0≤t):
  D.cut p (pin d) t=roomCut D.c D.F p (p-t•d):=by
 simpa only [posPart_of_nonneg ht] using! pinScore_level (c:=D.c) hp hd hd' t
lemma pin_zero (hp:p.Valid D.F) (hd:d.Valid D.F) (hd':0<d):
  D.cut p (pin d) 0=⊤:=by
 rw [cut_pin hp hd hd' le_rfl,zero_smul,sub_zero]; exact roomCut_self hp
lemma size_drop (hp:p.Valid D.F) (hd:d.Valid D.F) (h:d≤p):
  size (roomCut D.c D.F p d)=d.width⁺ := by
 rw [size_roomCut hp hd h,← len_room]
 exact D.length _
lemma pin_bot (hp:p.Valid D.F) (hd:d.Valid D.F) (hd':0<d) (ht:0≤t)
  (h:p.width≤t*d.width):
  D.cut p (pin d) t=⊥:=by
 apply size_eq_zero.mp
 rw [cut_pin hp hd hd' ht]
 change size (roomCut D.c D.F _ _)=_
 rw [size_drop hp (hp.sub (hd.smul _)) (sub_le_self _ (smul_nonneg ht hd'.le)),
  Pole.width_sub,Pole.width_smul,posPart_of_nonpos (sub_nonpos.mpr h)]
lemma report (D:Desk) (he:Here D.F e) (hb:Here D.F b)
  (h:D.cut (w•Pole.H) e s≤D.cut (w•Pole.H) b t):
  LevelLe D.u D.a w e s b t:=by
 have hc:Here D.F (e.inf (b.shift (s-t))):=
  (uses_inf _ _ _).mpr ⟨he,hb⟩
 have hp:(w•Pole.H).Valid D.F:=Pole.Valid.H.smul _
 have hh:D.cut (w•Pole.H) (e.inf (b.shift (s-t))) s=D.cut _ e s:=by
  simp only [cut,Term.eval,Score.level_inf,Score.level_shift,sub_sub_cancel]
  exact inf_of_le_left h
 have:=congrArg size hh
 rw [size_cut hp hc,size_cut hp he,Pole.width_smul,Pole.width_H,mul_one] at this
 exact this
end Desk
end BSD.P2.Collision
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Polynomial Real Filter
open scoped Classical
namespace BSD.P2.Collision.Desk
open SharedCat CurveBSD.BSD.P2.Count CountCat
variable (D:Desk)
abbrev Page (n):=D.c n → Qbar
abbrev Sheet (I:Index):=Lists I D.c
abbrev ord (n):=Canvas.degrees family D.widths n ()
lemma ord_eventually:
  ∀ᶠ n in D.u.f,(D.ord n:ℝ)=n.factorial*(D.a:ℝ):=by
 filter_upwards [D.u.toFilter_le (Factorial.eventually_floor D.ha.le)] with n hn
 rw [mul_comm]
 simp [ord,Canvas.degrees,Pencil.power,widths,family]
 rw [show PencilData.projectiveLine.deg=1 from rfl,Nat.cast_one,div_one]
 exact_mod_cast hn
variable {D} {n:ℕ} {p:Pole} {x:D.Page n}
abbrev Paid (D:Desk) (n:ℕ) (p:Pole) (s:ℝ):=
 Price D.F n.factorial (D.ord n) p s
lemma lift_exact (h : ∀ i,Exact D.σ D.F p n (x i)):
  ∃ y,y.map (val D.F)=poly x∧D.Paid n p 0 y:=by
 have hh (i):Exact D.σ D.F p n ((poly x).coeff i):=by
  rw [coeff_poly]
  split
  · exact h _
  · exact .zero
 obtain ⟨y,hy⟩:poly x∈lifts (val D.F):=
  (lifts_iff_coeff_lifts ..).mpr fun i => ⟨⟨_,(hh i).1⟩,rfl⟩
 change y.map (val D.F)=_ at hy
 refine ⟨y,hy,?_,fun v i => ?_⟩
 · rw [← natDegree_map_eq_of_injective (val D.F).injective,hy]
   exact deg_poly _
 rw [zero_mul,add_zero,Pole.down_eq]
 have:=(hh i).2 (D.F.above v)
 rw [← hy,coeff_map] at this
 exact this
variable {y:D.F[X]} {s:ℝ}
lemma image_paid (hp:p.Valid D.F) (hy:y.map (val D.F)=poly x)
  (h:D.Paid n p s y) (i):
  x i∈D.F.toIntermediateField ∧ ∀ v:AbsPlace,v.abs (x i) ≤
   exp (s*Pole.H (.inl v))*D.σ.rad n (p (.inl v)):=by
 rw [← coeff_poly_coord x i,← hy,coeff_map,val_apply]
 refine ⟨(y.coeff _).2,fun v => ?_⟩
 have:=h.paid (v.res D.F) (coord i)
 rw [gauge_res,hp.2.down_res,← down_H,(Pole.atLevel_H _).down_res,exp_add] at this
 rw [mul_comm]
 exact this
lemma paid_exact (hp:p.Valid D.F) (hy:y.map (val D.F)=poly x)
  (h:D.Paid n p 0 y) (i):Exact D.σ D.F p n (x i):=by
 obtain ⟨h₁,h₂⟩:=image_paid hp hy h i
 exact ⟨h₁,by simpa using h₂⟩
variable {I:Index} {x:D.Sheet I}
lemma bb_paid (hp:p.Valid D.F)
  (h : ∀ᶠ n in D.σ.f, ∀ i, ∃ y,y.map (val D.F)=poly (x n i)∧D.Paid n p s y):
  BB D.σ D.F p x where
 mem:=h.mono fun n hn ⟨i,j⟩ => by
  obtain ⟨y,hy,h⟩:=hn i
  exact (image_paid hp hy h j).1
 point v ε hε:=by
  filter_upwards [h,D.σ.mul_rad_le
   (show p (.inl v)<p (.inl v)+ε by exact lt_add_of_pos_right _ hε)
   (exp (s*Pole.H (.inl v)))] with n hn hrad ⟨i,j⟩
  obtain ⟨y,hy,h⟩:=hn i
  exact ((image_paid hp hy h j).2 v).trans hrad
 outside:=by
  refine ⟨(Pole.H.finite_baseSupport.union p.finite_baseSupport).toFinset,
   h.mono fun n hn ⟨i,j⟩ v hv => ?_⟩
  rw [Set.Finite.mem_toFinset] at hv
  obtain ⟨y,hy,h⟩:=hn i
  have h₁:Pole.H (.inl v)=0:=
   by_contra fun h => hv (.inl (Pole.mem_baseSupport h))
  have h₂:p (.inl v)=0:=
   by_contra fun h => hv (.inr (Pole.mem_baseSupport h))
  simpa [h₁,h₂] using (image_paid hp hy h j).2 v
variable {q:Pole} {z:D.F} {t:ℝ}
abbrev count (t:ℝ) (K:ℕ) := ⌊K*t⌋₊
lemma in_atX (hp:p.Valid D.F) (hx:BB D.σ D.F p x):
  In (D.read p I x) (D.cut p (atX z) t) ↔
   ∀ᶠ r in pairs D.σ I,Vanish (poly (delta x r)) z.val (count t r.n.factorial):=by
 simp_rw [vanish_iff_canvas]
 exact Canvas.in_jetScore hp (good z) hx t
lemma in_of_vanish (hp:p.Valid D.F) (hx:BB D.σ D.F p x)
  (h : ∀ᶠ n in D.σ.f, ∀ i,Vanish (poly (x n i)) z.val (count t n.factorial)):
  In (D.read p I x) (D.cut p (atX z) t):=
 (in_atX hp hx).mpr (((pairs_tendsto ..).eventually h).mono fun _ hr => by
  rw [delta,poly_sub]; exact (hr _).sub (hr _))
private lemma in_split (hp:p.Valid D.F) (hx:BB D.σ D.F p x)
  (hq:q.Valid D.F) (hqp:q≤p)
  {Y:Subobject (D.obj p)} (extra:ℕ → Qbar[X] → Prop)
  (criterion : ∀ y:D.Sheet I,BB D.σ D.F q y →
   (∀ᶠ n in D.σ.f, ∀ i,extra n (poly (y n i))) → In (D.read p I y) Y)
  (h : ∀ᶠ r in pairs D.σ I, ∃ y,D.Paid r.n q s y∧extra r.n (y.map (val D.F)) ∧
   Vanish (poly (delta x r)-y.map (val D.F)) z.val (count t r.n.factorial)):
  In (D.read p I x) (D.cut p (atX z) t⊔Y):=by
 obtain ⟨g,hg,h⟩:=pairs_center h
 let b:=center g x
 have hb:BB D.σ D.F p b:=hx.sub (hx.reindex g)
 let prop (n) (i:I n) (a:D.Page n):=
  (∃ y,y.map (val D.F)=poly a∧D.Paid n q s y)∧extra n (poly a) ∧
  Vanish (poly (b n i-a)) z.val (count t n.factorial)
 let y:D.Sheet I:=fun n i => Classical.epsilon (prop n i)
 have he : ∀ᶠ n in D.σ.f, ∀ i,prop n i (y n i):=by
  filter_upwards [h] with n hn i
  obtain ⟨v,hv,ha,hb⟩:=hn i
  apply Classical.epsilon_spec
  refine ⟨vec (v.map (val D.F)),?_⟩
  dsimp only [prop]
  rw [poly_sub,poly_vec (natDegree_map_le.trans hv.deg)]
  exact ⟨⟨_,rfl,hv⟩,ha,hb⟩
 have hy:BB D.σ D.F q y:=bb_paid hq (he.mono fun _ hh i => (hh i).1)
 have hb':=hb.sub (hy.mono hqp)
 refine in_sup.mpr ⟨_,_,in_of_vanish hp hb' (he.mono fun _ hh i => (hh i).2.2),
  criterion _ hy (he.mono fun _ hh i => (hh i).2.1),?_⟩
 have eq:=Canvas.read_add (C:=D.canvas) (P:=family) (a:=D.widths) hp hb' (hy.mono hqp)
 rw [sub_add_cancel] at eq
 exact eq.symm.trans ((Canvas.read_eq hp hx hb).mpr (cost_sub_center hg x)).symm
lemma drop_jets (hp:p.Valid D.F) (hq:q.Valid D.F) (hqp:q≤p)
  (z w:D.F) (s t r:ℝ)
  (h : ∀ᶠ K:ℕ in atTop, ∀ n:ℕ,(n:ℝ)=K * (D.a:ℝ) →
   ∀ x,Price D.F K n q 0 x → ∃ y,
    Price D.F K n p r y∧Vanish (x-y) z (count s K)∧Vanish y w (count t K)):
  roomCut D.c D.F p q≤D.cut p (atX z) s⊔D.cut p (atX w) t:=by
 refine le_of_in fun I b hb => ?_
 obtain ⟨x,hx,rfl⟩:=Canvas.read_surj (C:=D.canvas) (P:=family) (a:=D.widths) hp b
 refine in_split (D:=D) (t:=s) (s:=r) (z:=z) hp hx hp le_rfl
  (fun n f => Vanish f w.val (count t n.factorial))
  (fun y hy => in_of_vanish hp hy) ?_
 filter_upwards [(in_roomCut_exact (c:=D.c) hp hq hqp hx).mp hb,(pairs_tendsto D.σ I).eventually
  (D.ord_eventually.and (D.u.tendsto_factorial.eventually h))]
  with i hi ⟨hi₁,hi₂⟩
 obtain ⟨f,hf,hf'⟩:=lift_exact (D:=D) hi
 obtain ⟨y,hy,hy₁,hy₂⟩:=hi₂ _ hi₁ f hf'
 refine ⟨_,hy,(vanish_map_iff (val D.F)).mpr hy₂,?_⟩
 rw [← hf,← Polynomial.map_sub]
 exact (vanish_map_iff (val D.F)).mpr hy₁
lemma jet_jet_drop (hp:p.Valid D.F) (hq:q.Valid D.F) (hqp:q≤p)
  (z w:D.F) (s t r:ℝ)
  (h : ∀ᶠ K:ℕ in atTop, ∀ n:ℕ,(n:ℝ)=K * (D.a:ℝ) →
   ∀ x,Price D.F K n p 0 x → Vanish x z (count s K) → ∃ y,
    Price D.F K n q r y∧Vanish (x-y) w (count t K)):
  D.cut p (atX z) s≤D.cut p (atX w) t⊔roomCut D.c D.F p q:=by
 refine le_of_in fun I b hb => ?_
 obtain ⟨x,hx,rfl⟩:=Canvas.read_surj (C:=D.canvas) (P:=family) (a:=D.widths) hp b
 refine in_split (D:=D) (t:=t) (s:=r) (z:=w) hp hx hq hqp
  (fun _ _ => True) (fun y hy _ => (in_roomCut hp hq hqp (hy.mono hqp)).mpr
   ⟨_,by simp,hy⟩) ?_
 filter_upwards [(in_atX (z:=z) hp hx).mp hb,BB.pairs_exact D.c hx hp,
  (pairs_tendsto D.σ I).eventually (D.ord_eventually.and (D.u.tendsto_factorial.eventually h))]
  with i hz hi ⟨hi₁,hi₂⟩
 obtain ⟨f,hf,hf'⟩:=lift_exact (D:=D) hi
 rw [← hf] at hz
 obtain ⟨y,hy,hy₁⟩:=hi₂ _ hi₁ f hf' ((vanish_map_iff (val D.F)).mp hz)
 refine ⟨_,hy,trivial,?_⟩
 rw [← hf,← Polynomial.map_sub]
 exact (vanish_map_iff (val D.F)).mpr hy₁
private lemma split_of_in (hp:p.Valid D.F) (hx:BB D.σ D.F p x)
  {z w:D.F} {s t:ℝ} (h:In (D.read p I x) (D.cut p (atX z) s⊔D.cut p (atX w) t)):
  ∀ᶠ r in pairs D.σ I, ∀ f,f.map (val D.F)=poly (delta x r) → ∃ g,
   D.Paid r.n p 0 g∧Vanish (f-g) z (count s r.n.factorial)∧Vanish g w (count t r.n.factorial):=by
 obtain ⟨a,b,ha,hb,h⟩:=in_sup.mp h
 obtain ⟨y,hy,rfl⟩:=Canvas.read_surj hp b
 have sub:D.read p I (x-y)=a:=by
  rw [← add_left_inj (D.read p I y),h]
  have eq:=Canvas.read_add (C:=D.canvas) (P:=family) (a:=D.widths) hp (hx.sub hy) hy
  rw [sub_add_cancel] at eq
  exact eq.symm
 rw [← sub] at ha
 filter_upwards [(in_atX hp (hx.sub hy)).mp ha,(in_atX hp hy).mp hb,
  BB.pairs_exact D.c hy hp] with r hr₁ hr₂ hr f hf
 obtain ⟨g,hg,hg'⟩:=lift_exact (D:=D) hr
 refine ⟨_,hg',(vanish_map_iff (val D.F)).mp ?_,(vanish_map_iff (val D.F)).mp ?_⟩
 · rw [Polynomial.map_sub,hf,hg, ← poly_sub]
   rwa [delta_sub] at hr₁
 · rwa [hg]
lemma splits_drop (hp:p.Valid D.F) (hq:q.Valid D.F) (hqp:q≤p)
  {ι:Type*} (S:Finset ι) (z w:ι → D.F) (s t:ℝ)
  {X:Subobject (D.obj p)}
  (hX : ∀ i∈S,X≤D.cut p (atX (z i)) s⊔D.cut p (atX (w i)) t)
  (h : ∀ᶠ K:ℕ in atTop, ∀ n:ℕ,(n:ℝ)=K * (D.a:ℝ) →
   ∀ x,Price D.F K n p 0 x →
   (∀ i∈S, ∃ y,Price D.F K n p 0 y∧Vanish (x-y) (z i) (count s K) ∧
    Vanish y (w i) (count t K)) →
   Price D.F K n q 0 x):
  X≤roomCut D.c D.F p q:=by
 refine le_of_in fun I b hb => ?_
 obtain ⟨x,hx,rfl⟩:=Canvas.read_surj (C:=D.canvas) (P:=family) (a:=D.widths) hp b
 refine (in_roomCut_exact hp hq hqp hx).mpr ?_
 filter_upwards [BB.pairs_exact D.c hx hp,(eventually_all_finset S).mpr
  (fun i hi => split_of_in hp hx (hb.mono (hX _ hi))),
  (pairs_tendsto D.σ I).eventually (D.ord_eventually.and (D.u.tendsto_factorial.eventually h))]
  with r hr hr' ⟨hr₁,hr₂⟩
 obtain ⟨f,hf,hf'⟩:=lift_exact (D:=D) hr
 exact paid_exact hq hf (hr₂ _ hr₁ f hf' (fun _ hi => hr' _ hi f hf))
end BSD.P2.Collision.Desk
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
namespace Speed
def δ (d:ℕ):=power d/4
def roots (d N:ℕ) := ⌈(N:ℝ)^power d⌉₊
def micro (d N:ℕ):=Showcase.rel N (δ d)/16
def tau (N:ℕ):=(N:ℝ)^(-(1/4):ℝ)
variable (d:ℕ)
lemma power_pos:0<power d:=by unfold power; positivity
lemma δ_pos:0<δ d:=div_pos (power_pos d) (by norm_num)
lemma small:power d*((d:ℝ)+1)=1/8:=by unfold power; field_simp
lemma little:power d≤1/8:=by
 rw [← small d]
 exact le_mul_of_one_le_right (power_pos d).le (by simp)
lemma little':δ d≤1/32:=by unfold δ; linarith only [little d]
lemma roots_pos {N} (h:0<N):0<roots d N:=by unfold roots; positivity
lemma micro_pos {N} (h : 0 < N) : 0 < micro d N := by unfold micro Showcase.rel; positivity
lemma micro_le {N} (h:0<N):micro d N≤1:=by
 have hn:(1:ℝ)≤N:=by exact_mod_cast h
 exact (div_le_one (by norm_num)).mpr
  ((rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr (δ_pos d).le)).trans (by norm_num))
lemma tau_spec {N} (h:0<N):0<tau N∧tau N≤1∧1 / √N=tau N^2:=by
 have hn:(1:ℝ)≤N:=by exact_mod_cast h
 unfold tau
 refine ⟨by positivity,rpow_le_one_of_one_le_of_nonpos hn (by norm_num),?_⟩
 rw [sqrt_eq_rpow,one_div, ← rpow_neg (by positivity), ← rpow_mul_natCast (by positivity)]
 norm_num
lemma roots_upper {N} (h:0<N):(roots d N:ℝ)≤2*(N:ℝ)^power d:=by
 have hn:(1:ℝ)≤N:=by exact_mod_cast h
 refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
 rw [two_mul]
 gcongr
 exact one_le_rpow hn (power_pos d).le
lemma apart (x y C:ℝ) (h:x<y):
  ∀ᶠ N:ℕ in atTop,C*(N:ℝ)^x≤(N:ℝ)^y:=by
 filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop).eventually
  (eventually_ge_atTop C),eventually_gt_atTop 0] with N hn pos
 rwa [← le_div_iff₀ (by positivity), ← rpow_sub (by positivity)]
lemma apart_micro (x C:ℝ) (h:x < -δ d):
  ∀ᶠ N : ℕ in atTop, C * (N : ℝ)^x ≤ micro d N / 2 := by
 filter_upwards [apart _ _ (32*C) h] with N hn
 unfold micro Showcase.rel
 linarith only [hn]
omit [Fintype ι] in
lemma enough (K:ℕ) : ∀ᶠ N in atTop,K * roots d N≤Showcase.qty ι N:=by
 filter_upwards [apart (power d) 1 (K*2) ((little d).trans_lt (by norm_num)),
  eventually_gt_atTop 0] with N hn hp
 have lt:(K:ℝ)*roots d N≤N:=by
  rw [rpow_one,mul_assoc] at hn
  exact le_trans (mul_le_mul_of_nonneg_left (roots_upper d hp) (by positivity)) hn
 exact (show K*roots d N≤N by exact_mod_cast lt).trans (Nat.le_self_pow (by omega) N)
lemma rates (C : ℝ) : ∀ᶠ N in atTop, tau N * C ≤ micro d N / 2 := by
 filter_upwards [apart_micro d (-(1/4)) C (by linarith only [little' d])] with N hn
 rwa [mul_comm]
lemma prices (K:ℕ) {C:ℝ} (hc:0≤C):
  ∀ᶠ N in atTop, C * ((K * roots d N : ℕ) : ℝ)^d / √N ≤ micro d N / 2 := by
 have lt:power d*d-1/2 < -δ d:=by linarith only [small d,power_pos d,little' d]
 filter_upwards [apart_micro d _ (C*(K*2)^d) lt,eventually_gt_atTop 0] with N hn pos
 rw [rpow_sub (by positivity),rpow_mul_natCast (by positivity),← sqrt_eq_rpow,
  ← mul_div_assoc,mul_assoc, ← mul_pow,mul_assoc] at hn
 rw [Nat.cast_mul]
 refine le_trans ?_ hn
 gcongr
 exact roots_upper d pos
lemma night_exp : ∀ᶠ N:ℕ in atTop,exp (2/(N:ℝ))≤1+micro d N:=by
 filter_upwards [apart_micro d (-1) 4 (by linarith only [little' d]),
  eventually_ge_atTop 4] with N hn h
 rw [rpow_neg_one, ← div_eq_mul_inv] at hn
 have ge:(4:ℝ)≤N:=by exact_mod_cast h
 have pos:0<N:=by omega
 have half:2/(N:ℝ)≤1/2:=(div_le_iff₀ (by positivity)).mpr (by linarith only [ge])
 have lt:=half.trans_lt (show (1:ℝ)/2<1 by norm_num)
 refine (exp_bound_div_one_sub_of_interval (by positivity) lt).trans
  ((div_le_iff₀ (sub_pos.mpr lt)).mpr ?_)
 have div : 2/(N:ℝ) ≤ micro d N / 2 :=
  le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hn
 linarith only [div,mul_le_mul_of_nonneg_left half (micro_pos d pos).le]
omit [Fintype ι] in
lemma low_weights (C:ℝ) {W:ℝ} (w:0<W):
  ∀ᶠ N in atTop, C * (log (2*Showcase.qty ι N) / roots d N) ≤ micro d N * W := by
 have p:0<power d-δ d:=by unfold δ; linarith only [power_pos d]
 have tends:Tendsto (fun x:ℝ ↦ C *
   ((log 2)/x^(power d-δ d) +
    ((200*dimAxes ι+1:ℕ):ℝ)*(log x/x^(power d-δ d)))) atTop (𝓝 0):=by
  have a:=tendsto_const_nhds (x:=log 2) |>.div_atTop (tendsto_rpow_atTop p)
  have b:=(isLittleO_log_rpow_atTop p).tendsto_div_nhds_zero.const_mul
   ((200*dimAxes ι+1:ℕ):ℝ)
  simpa only [mul_zero,add_zero] using (a.add b).const_mul C
 filter_upwards [(tends.comp tendsto_natCast_atTop_atTop).eventually
  (eventually_le_nhds (show 0<W/16 by positivity)),eventually_gt_atTop 0] with N hn pos
 have mp:=roots_pos d pos
 rw [← mul_div_assoc,div_le_iff₀ (by positivity),Showcase.qty,Nat.cast_pow,
  log_mul (by norm_num) (by positivity),log_pow]
 simp only [Function.comp_apply, ← mul_div_assoc, ← add_div,
  div_le_iff₀ (show 0<(N:ℝ)^(power d-δ d) by positivity)] at hn
 refine hn.trans ?_
 rw [sub_eq_add_neg,rpow_add (by positivity),show
  W/16*((N:ℝ)^power d*(N:ℝ)^(-δ d))=micro d N*W*(N:ℝ)^power d by
   unfold micro Showcase.rel; ring]
 exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (mul_pos (micro_pos d pos) w).le
omit [Fintype ι] in
lemma dark {W:ℝ} (w:0<W):
  ∀ᶠ N in atTop,exp (-(Showcase.range ι N/2))*(8*W)≤Showcase.tiny ι N:=by
 let a:=300*dimAxes ι
 let b:=500*dimAxes ι
 have ab:a<b:=by unfold a b dimAxes; omega
 filter_upwards [apart (a:ℝ) b 4 (by exact_mod_cast ab),
  apart 0 b (4*log (8*W)) (by exact_mod_cast Nat.zero_lt_of_lt ab)] with N h₁ h₂
 rw [rpow_natCast,rpow_natCast] at h₁
 rw [rpow_zero,mul_one,rpow_natCast] at h₂
 rw [← exp_log (show 0<8*W by positivity),← exp_add,Showcase.tiny,exp_le_exp]
 change -((N:ℝ)^b/2)+_ ≤ -((N:ℝ)^a)
 linarith only [h₁,h₂]
lemma star (C:ℝ) (hc:0<C) : ∀ᶠ N:ℕ in atTop,(1:ℝ)/log N≤C:=
 (tendsto_const_nhds.div_atTop
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_le_nhds hc)
lemma slopes {C:ℝ} (hc:0<C) : ∀ᶠ N:ℕ in atTop,(1:ℝ) / √N≤C:=
 (tendsto_const_nhds.div_atTop
  (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_le_nhds hc)
end Speed
end CurveBSD.BSD.P2.Primary.Prepare
end
namespace CurveBSD.BSD.P7.Energy
section
open P2 SharedCat Obs MeasureTheory
def part {ι:Type} (s:Finset ι) (x:ι → ℝ):ℝ := ∑ i∈s,x i
lemma part_meas {ι:Type} (s:Finset ι):Measurable (part s):=by
 unfold part; fun_prop
abbrev iid (ι:Type) [Fintype ι] (v:ℝ):Measure (ι → ℝ):=
 Measure.pi fun _ => Gaussian.law v
def loss (V a:ℝ):=a + √a * √(V+a)
def charge (q:ℕ) (n:ℝ) (d:ℕ):=Real.log d/(Real.log q*n)
structure Session (X:Type*) [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  (α β:Type) (q:ℕ) (n V:ℝ) extends Plane X where
 q_min:2≤q
 n_pos:0<n
 mosaic:Mosaic toPlane
 digit:Obs (α×β) → Score Y
 variance:Obs (α×β) → ℝ
 var_pos (o):0≤variance o
 var_le (o):variance o≤V
 var_digits {o:Obs (α×β)} {k} (ho:o.Digits q k):variance o=k/n
 law (o):(digit o).law=Gaussian.law (variance o)
 list_pair {o p:Obs (α×β)} {d} (h:o.ListBound p d):
  |(digit o).inner (digit p)-variance o| ≤ loss V (charge q n d)
 mutual_list {o p:Obs (α×β)} {d} (h₁:o.ListBound p d) (h₂:p.ListBound o d):
  (digit o).d₂ (digit p)≤2 * √(charge q n d)
 permY (e:Equiv.Perm (α×β)):Y ≃o Y
 permZ (e:Equiv.Perm (α×β)):Z ≃o Z
 perm_level (e o a):permY e ((digit o).level a)=(digit (o.comap e)).level a
 perm_size (e z):size (permZ e z)=size z
 perm_block (e x y):permZ e (toPlane.block x y)=toPlane.block x (permY e y)
 flat {ι:Type} [Fintype ι] (e:DigitCode α ι q):Studio Y (iid ι (1/n))
 flat_part {ι:Type} [Fintype ι] (e:DigitCode α ι q) (s:Finset ι):
  (flat e).flag (part s)=digit (ofCode e s).fst
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β:Type} {q d:ℕ} {n V h:ℝ}
lemma log_nat_nonneg (d:ℕ):0≤Real.log d:=by
 cases d with
 | zero => simp
 | succ d => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos d)
lemma charge_nonneg (hn:0<n):0≤charge q n d:=
 div_nonneg (log_nat_nonneg _) (mul_nonneg (log_nat_nonneg _) hn.le)
lemma loss_nonneg (V) {a} (ha:0≤a):0≤loss V a:=by unfold loss; positivity
namespace Session
variable (R:Session X α β q n V)
lemma digit_l2 (o):(R.digit o).L2:=by
 rw [Score.L2,R.law]; exact Gaussian.memLp
lemma clip_trace {h} (hh:0≤h) (o):
  (clip h (R.digit o)).trace=0:=by
 rw [Score.trace,law_clip,R.law,integral_map (Gaussian.clip_continuous h).aemeasurable (by fun_prop)]
 exact Gaussian.integral_clip hh
lemma clip_l2 (h o):(clip h (R.digit o)).L2:=
 ((R.digit_l2 o).inf (Score.L2.const _)).sup (Score.L2.const _)
private lemma clip_d₁ (h o p):
  (clip h (R.digit o)).d₁ (clip h (R.digit p))≤(R.digit o).d₂ (R.digit p):=by
 have ho:=(R.digit_l2 o).l1
 have hp:=(R.digit_l2 p).l1
 apply (Score.d₁_sup (ho.inf (Score.L1.const h)) (hp.inf (Score.L1.const h))
  (Score.L1.const _)).trans
 apply (Score.d₁_inf ho hp (Score.L1.const h)).trans
 apply le_of_sq_le_sq _ (Score.d₂_nonneg ..)
 simpa [R.topY] using Score.d₁_sq_le (R.digit_l2 o) (R.digit_l2 p)
abbrev arena:Arena X (α×β) n where
 toPlane:=R.toPlane
 level h o:=(clip h (R.digit o)).level
 level_antitone _ _:=Score.antitone _
 level_int h hh o:=by
  have e:=Score.trace_interval (show -h≤h by linarith)
   (le_clip (R.digit o) h) (clip_le (R.digit o) hh)
  rw [R.topY,R.clip_trace hh] at e
  linarith
 level_error h hh o p d ho hp:=by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h₁:=R.clip_d₁ h o p
  apply (setIntegral_le_integral
   (Score.integrable_gap (R.clip_l2 h o).l1 (R.clip_l2 h p).l1)
   (Filter.Eventually.of_forall fun _ => dist_nonneg)).trans
  apply h₁.trans
  apply (R.mutual_list ho hp).trans
  rw [charge,div_div]
  have hq:=R.q_min
  have hn:=R.n_pos
  have hd:=log_nat_nonneg d
  gcongr
  exact_mod_cast hq
 action:=R.permZ
 action_size:=R.perm_size
 action_block e x h o a:=by
  simp only [R.perm_block,clip,Score.level_sup,Score.level_inf,Score.level_const,
   map_sup,map_inf,R.perm_level]
  split_ifs <;> simp
lemma clip_pair (hh:0<h) (o p):
  |(clip h (R.digit o)).inner (clip h (R.digit p))-(R.digit o).inner (R.digit p)| ≤
   tail V h:=
 clip_pair_error _ _ hh (R.var_pos _) (R.var_pos _) (R.var_le _) (R.var_le _)
  (R.law _) (R.law _)
variable {I:Type} [Fintype I]
def read (h) (K:I → X) (o:I → Obs (α×β)):=
 R.mosaic.play h K fun i => clip h (R.digit (o i))
lemma box (hh:0≤h) (K:I → X) (o):Box h (R.read h K o):=
 R.mosaic.box hh K fun _ => clip_box _ hh
lemma trace (hh:0≤h) (K:I → X) (o):
  |(R.read h K o).trace| ≤ h*deficit K:=by
 simpa [read,R.clip_trace hh] using R.mosaic.trace hh K
  (fun i => clip_box (R.digit (o i)) hh)
lemma levels (h) (K:I → X) (o) (t):
  (R.read h K o).level t=if t≤h then R.arena.reading h K o t else ⊥:=
 R.mosaic.levels ..
lemma reads (hh:0≤h) {K:I → X} (hk:Finset.univ.inf K=⊥) (o):
  (R.read h K o).level=R.arena.reading h K o:=
 funext fun t => R.mosaic.levels_eq hk (fun _ => clip_box _ hh) t
end Session
section
open ProbabilityTheory
variable {ι:Type} [Fintype ι] {v:ℝ}
lemma iid_eval (i:ι):
  MeasurePreserving (fun x => x i) (iid ι v) (Gaussian.law v):=
 measurePreserving_eval _ _
lemma iid_mem (i:ι):MemLp (fun x => x i) 2 (iid ι v):=
 Gaussian.memLp.comp_measurePreserving (iid_eval i)
lemma part_mem (s:Finset ι):MemLp (part s) 2 (iid ι v):=
 memLp_finsetSum s fun i _ => iid_mem i
variable [DecidableEq ι]
lemma iid_mul (hv:0≤v) (i j:ι):
  ∫ x,x i*x j ∂iid ι v=if i=j then v else 0:=by
 by_cases h:i=j
 · subst j
   have hv':=Gaussian.second hv
   rw [← (iid_eval i).map_eq,integral_map (iid_eval (v:=v) i).measurable.aemeasurable
    (by fun_prop)] at hv'
   simpa [sq] using hv'
 · have ind:iIndepFun (fun i x => x i) (iid ι v):=
    iIndepFun_pi (X:=fun _ => id) fun _ => aemeasurable_id
   rw [(ind.indepFun h).integral_fun_mul_eq_mul_integral
    (iid_mem i).aestronglyMeasurable (iid_mem j).aestronglyMeasurable,ite_eq_right h]
   apply mul_eq_zero_of_left
   have uz : ∫ x,x ∂Gaussian.law v=0:=by simp [Gaussian.law]
   rwa [← (iid_eval i).map_eq,integral_map (iid_eval (v:=v) i).measurable.aemeasurable
    (by fun_prop)] at uz
lemma part_mul (hv:0≤v) (s t:Finset ι):
  ∫ x,part s x*part t x ∂iid ι v=(s∩t).card*v:=by
 have step (i:ι):
   ∫ x,x i*part t x ∂iid ι v=if i∈t then v else 0:=by
  simp_rw [part,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => by exact (iid_mem i).integrable_mul (iid_mem j))]
  simp [iid_mul hv]
 change ∫ x:ι → ℝ,(∑ i∈s,x i)*_ ∂_=_
 simp_rw [Finset.sum_mul]
 rw [integral_finsetSum _ (fun i _ => by exact (iid_mem i).integrable_mul (part_mem t))]
 simp_rw [step]
 rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul]
lemma Session.overlap (R:Session X α β q n V)
  (e:DigitCode α ι q) (s t:Finset ι):
  (R.digit (ofCode e s).fst).inner (R.digit (ofCode e t).fst)=(s∩t).card/n:=by
 have hn:=R.n_pos
 rw [← R.flat_part, ← R.flat_part,Studio.inner _ (part_meas _) (part_meas _),
  part_mul (by positivity),mul_one_div]
end
end
section
open Obs P2 SharedCat MeasureTheory
open scoped BigOperators
section
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
 {I:Type*} [Fintype I] [Nonempty I] {h c:ℝ} (E:Ensemble L I h)
lemma Ensemble.energy_bound (htr : -c≤E.d ⊤) (T:Score L) (hT:T.L2) (ht:T.trace=0)
  (hd : ∀ U,E.d U ≤ -T.deg U+2*c):
  E.energy≤T.inner T+10*h*c:=by
 have h₁:=neg_le_self E.nonneg
 have lo:=E.mean_box.lo
 have hi:=E.mean_box.hi
 have k:E.mean.inner E.mean+T.inner E.mean≤h*c+(h - -h)*(2*c):=by
  have i₁:=E.mean_l2.intervalIntegrable_deg h₁ lo hi
  have i₂:=hT.intervalIntegrable_deg h₁ lo hi
  rw [Score.inner_interval E.mean_l2 h₁ lo hi,Score.inner_interval hT h₁ lo hi,
   ht,mul_zero,zero_add, ← E.d_top,add_assoc, ← intervalIntegral.integral_add i₁ i₂]
  apply add_le_add
  · rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le.mpr htr) E.nonneg
  · rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono h₁ (i₁.add i₂) intervalIntegrable_const
    intro t
    simp only [← E.d_mean]
    linarith only [hd (E.mean.level t)]
 rw [E.energy_sq]
 have b:=(neg_le_abs _).trans (Score.abs_inner hT E.mean_l2)
 have y:=sq_nonneg (T.d₂ 0-E.mean.d₂ 0)
 rw [sub_sq,Score.d₂_zero_sq,Score.d₂_zero_sq] at y
 linarith only [k,b,y]
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]
omit [Nonempty I] [IsFiniteMeasure μ] in
private lemma integral_avg (f:I → Ω → ℝ) (hi : ∀ i,Integrable (f i) μ):
  (∫ x,𝔼 i,f i x ∂μ)=𝔼 i, ∫ x,f i x ∂μ:=by
 simp_rw [Finset.expect_eq_sum_div_card]
 rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
lemma via_offset (htr : -c≤E.d ⊤) (S:Studio L μ)
  (r:Ω → ℝ) (hr:Measurable r) (hr₂:MemLp r 2 μ)
  (f:I → Ω → ℝ) (hf : ∀ i,Measurable (f i)) (hf₂ : ∀ i,MemLp (f i) 2 μ)
  (hm : ∀ i,(∫ x,f i x ∂μ)=0)
  (hd : ∀ i U,(S.flag r).deg U+(E.f i).deg U≤(S.flag (r+f i)).deg U+2*c):
  E.energy≤(𝔼 i,𝔼 j, ∫ x,f i x*f j x ∂μ)+10*h*c:=by
 let y x:=𝔼 i,f i x
 have hy:Measurable y:=by
  simp_rw [y,Finset.expect_eq_sum_div_card]; fun_prop
 have hy₂:MemLp y 2 μ:=by
  simp_rw [y,Finset.expect_eq_sum_div_card,div_eq_inv_mul]
  exact (memLp_finsetSum _ (fun i _ => hf₂ i)).const_mul _
 have hT:=(S.l2_iff hy.neg).mpr hy₂.neg
 have ht:(S.flag (-y)).trace=0:=by
  rw [S.trace hy.neg,integral_neg',integral_avg f (fun i => (hf₂ i).integrable (by simp))]
  simp [hm]
 have bound U:E.d U ≤ -(S.flag (-y)).deg U+2*c:=by
  have h₁:(S.flag r).deg U+E.d U≤(S.flag (r+y)).deg U+2*c:=by
   have e:r+y=fun x => 𝔼 i,(r+f i) x:=by
    ext; simp [y,Finset.expect_add_distrib]
   rw [e]
   apply le_trans _ (add_le_add (S.deg_expect (fun i => hr.add (hf i))
    (fun i => (S.l2_iff (hr.add (hf i))).mpr (hr₂.add (hf₂ i))) U) le_rfl)
   simpa [Ensemble.d,Finset.expect_add_distrib] using
    Finset.expect_le_expect (s:=Finset.univ) fun i _ => hd i U
  have h₂:=Score.deg_add ((S.l2_iff (hr.add hy)).mpr (hr₂.add hy₂)).l1 hT.l1 U
  rw [← S.flag_add (hr.add hy) hy.neg,show (fun x => (r+y) x+(-y) x)=r by
   ext; simp] at h₂
  linarith only [h₁,h₂]
 apply (E.energy_bound htr _ hT ht bound).trans_eq
 congr 1
 rw [S.inner hy.neg hy.neg]
 simp only [Pi.neg_apply,neg_mul_neg]
 have e x:y x*y x=𝔼 i,f i x*y x:=Finset.expect_mul ..
 simp_rw [e]
 rw [integral_avg _ (fun i => by exact (hf₂ i).integrable_mul hy₂)]
 refine Finset.expect_congr rfl fun i _ => ?_
 rw [← integral_avg _ (fun j => by exact (hf₂ i).integrable_mul (hf₂ j))]
 simp_rw [← Finset.mul_expect]
 rfl
end
variable {ι:Type} [Fintype ι] (time:ι → ℕ)
namespace Prefix
open Finset
def before (t):=({i | time i<t}:Finset ι)
def comb:(ι → ℝ) → ℝ:=
 (∑ t∈univ.image time,part (before time t))+part univ
lemma comb_meas:Measurable (comb time):=by unfold comb part; fun_prop
lemma comb_mem {v:ℝ}:MemLp (comb time) 2 (iid ι v):=by
 exact (memLp_finsetSum' _ (fun _ _ => part_mem _)).add (part_mem _)
lemma positive_span (P:((ι → ℝ) → ℝ) → Prop) (zero:P 0)
  (add : ∀ x y,P x → P y → P (x+y)) (hp : ∀ t,P (part (before time t)))
  (s:Finset ι) (hs : ∀ i j,time i=time j → i∈s → j∈s):
  P (comb time)∧P (comb time+part s):=by
 classical
 have last:P (part univ):=by
  rw [show univ=before time (univ.sup time+1) by
   ext i; simpa [before,Nat.lt_succ_iff] using le_sup (f:=time) (mem_univ i)]
  exact hp _
 refine ⟨add _ _ (sum_induction _ P add zero (fun t _ => hp t)) last, ?_⟩
 rw [comb,add_right_comm]
 apply add _ _ _ last
 let f t:=if t∈s.image time then t+1 else t
 suffices h:(∑ t∈univ.image time,part (before time t))+part s =
   ∑ t∈univ.image time,part (before time (f t)) by
  rw [h]; exact sum_induction _ P add zero (fun _ _ => hp _)
 ext x
 have e u:part u x = ∑ i,if i∈u then x i else 0:=by simp [part]
 simp only [Pi.add_apply,Finset.sum_apply,e,before,mem_filter,mem_univ,true_and]
 rw [sum_comm, ← sum_add_distrib]
 conv_rhs => rw [sum_comm]
 refine sum_congr rfl fun i _ => ?_
 rw [show (if i∈s then x i else 0) = ∑ t∈univ.image time,
  if time i=t then (if i∈s then x i else 0) else 0 by simp, ← sum_add_distrib]
 refine sum_congr rfl fun t _ => ?_
 by_cases he:time i=t
 · subst t
   have:time i∈s.image time ↔ i∈s:=by
    rw [mem_image]
    exact ⟨by rintro ⟨j,hj,h⟩; exact hs j i h hj,fun h => ⟨i,h,rfl⟩⟩
   by_cases hi:i∈s <;> simp [-mem_image,f,this,hi]
 have:time i<f t ↔ time i<t:=by unfold f; split <;> omega
 simp [this,he]
end Prefix
variable {time}
def signal (h:ℝ) (s:Finset ι) (x:ι → ℝ):=Gaussian.clip h (part s x)
omit [Fintype ι] in
lemma signal_meas (h:ℝ) (s:Finset ι):Measurable (signal h s):=by
 unfold signal; exact (Gaussian.clip_continuous h).measurable.comp (part_meas s)
lemma signal_mem {h v:ℝ} (hh:0≤h) (s:Finset ι):MemLp (signal h s) 2 (iid ι v):=
 MemLp.of_bound (signal_meas h s).aestronglyMeasurable h
  (.of_forall fun _ => Gaussian.clip_abs hh _)
def prefixError (V δ h:ℝ):=tail V h+10*h^2*δ
namespace Session
open Prefix
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β:Type} {q:ℕ} {n V h δ:ℝ}
variable (R:Session X α β q n V)
variable {base:DigitCode α ι q} {s:Finset ι}
lemma signal_digit (h) (base:DigitCode α ι q) (s):
  (R.flat base).flag (signal h s)=clip h (R.digit (ofCode base s).fst):=by
 rw [← R.flat_part]; exact Studio.flag_clip _ (part_meas _) h
lemma recover {o:Obs α} (ho:DigitEncoded base time o s) (h):
  (R.flat base).flag (comb time)+clip h (R.digit o.fst) =
   (R.flat base).flag (comb time+signal h s):=by
 obtain ⟨e,rfl,he⟩:=ho.exists_eq_ofCode
 let P f:=Measurable f∧(R.flat base).flag f=(R.flat e).flag f
 have pre (t):P (part (before time t)):=by
  have same:ofCode e (before time t)=ofCode base (before time t):=by
   apply Obs.ext; funext u v; apply propext; simp [before,he]
  exact ⟨part_meas _,by rw [R.flat_part,R.flat_part,same]⟩
 have zero:P 0:=⟨measurable_const,by simp [Pi.zero_def]⟩
 have add : ∀ f g,P f → P g → P (f+g):=by
  intro f g hf hg
  refine ⟨hf.1.add hg.1, ?_⟩
  simp [Pi.add_def,Studio.flag_add _ hf.1 hg.1,hf.2,hg.2]
 obtain ⟨comb_common,both⟩:=positive_span time P zero add pre s ho.1
 have clamp (c:DigitCode α ι q):
   (R.flat c).flag (comb time+signal h s) =
    ((R.flat c).flag (comb time)+Score.const (-h)) ⊔
    (((R.flat c).flag (comb time)+Score.const h) ⊓
     (R.flat c).flag (comb time+part s)):=by
  have aux:comb time+signal h s=fun x =>
    max (comb time x + -h) (min (comb time x+h) ((comb time+part s) x)):=by
   ext; simp [signal,Gaussian.clip,add_max,add_min]
  have ca (a:ℝ):Measurable (fun x => comb time x+a):=
   (comb_meas time).add measurable_const
  rw [aux,Studio.flag_max _ (ca (-h)) ((ca h).min both.1),
   Studio.flag_min _ (ca h) both.1]
  simp_rw [Studio.flag_add _ (comb_meas _) measurable_const,Studio.flag_const]
 rw [← R.signal_digit,comb_common.2, ← Studio.flag_add _ (comb_meas _) (signal_meas _ _)]
 change (R.flat e).flag (comb time+signal h s)=_
 rw [clamp,clamp,comb_common.2,both.2]
def high (base:DigitCode α ι q):Studio R.Z (iid ι (1/n)):=
 (R.flat base).across R.cylY R.toPlane.cylY_size
lemma high_flag {f:(ι → ℝ) → ℝ} (hf:Measurable f):
  (R.high base).flag f=raise R.toPlane ((R.flat base).flag f):=by
 apply Score.ext; intro t; exact Studio.level_across _ _ _ hf _
def Emits (base:DigitCode α ι q) (time:ι → ℕ) (δ h:ℝ)
  (s:Finset ι) (F:Score R.Z):Prop:=
 ∃ (J:Type) (_:Fintype J) (K:J → X) (o:J → Obs α),
  deficit K≤δ ∧
  (∀ j,DigitEncoded base time (o j) s) ∧
  F=R.read h K (fun j => (o j).fst)
omit [Fintype ι] in
lemma emits_trace (hh:0≤h) {F} (he:R.Emits base time δ h s F):
  -(h*δ)≤F.trace:=by
 obtain ⟨J,_,K,o,hd,_,rfl⟩:=he
 exact (abs_le.mp ((R.trace hh K _).trans (mul_le_mul_of_nonneg_left hd hh))).1
lemma emits_deg (hh:0≤h) {F} (he:R.Emits base time δ h s F) (U):
  ((R.high base).flag (comb time)).deg U+F.deg U ≤
   ((R.high base).flag (comb time+signal h s)).deg U+2*(h*δ):=by
 obtain ⟨J,_,K,o,hd,ho,rfl⟩:=he
 have m:=(comb_meas time).add (signal_meas h s)
 rw [R.high_flag (comb_meas _),R.high_flag m, ← mul_assoc]
 apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity)))
 have flag_eq:(R.flat base).flag (comb time+signal h s) =
   (R.flat base).flag (comb time)+clip h (R.digit (ofCode base s).fst):=by
  rw [← R.signal_digit, ← Studio.flag_add _ (comb_meas time) (signal_meas _ _)]
  rfl
 refine R.mosaic.conserve hh K
  ((Studio.l2_iff _ (comb_meas time)).mpr (comb_mem _))
  ((Studio.l2_iff _ m).mpr ((comb_mem _).add (signal_mem hh _)))
  ?_ ?_ (fun _ => clip_box _ hh) (fun i => R.recover (ho i) _) U
 · rw [← Score.add_const,flag_eq]; exact Score.add_mono le_rfl (clip_box _ hh).lo
 · rw [← Score.add_const,flag_eq]; exact Score.add_mono le_rfl (clip_box _ hh).hi
variable [DecidableEq ι]
include R in
lemma signal_pair (base:DigitCode α ι q) (hh:0<h) (s t:Finset ι):
  (∫ x,signal h s x*signal h t x ∂iid ι (1/n)) ≤
   (s∩t).card/n+tail V h:=by
 rw [← (R.flat base).inner (signal_meas _ _) (signal_meas _ _),R.signal_digit,
  R.signal_digit, ← R.overlap base]
 exact le_add_of_sub_left_le ((le_abs_self _).trans (R.clip_pair hh _ _))
lemma prefix_bound {I:Type*} [Fintype I] [Nonempty I]
  (hh:0<h) (E:Ensemble R.Z I h) (s:I → Finset ι)
  (hs : ∀ i,R.Emits base time δ h (s i) (E.f i)):
  E.energy≤(𝔼 i,𝔼 j,(s i∩s j).card/n)+prefixError V δ h:=by
 have tr : -(h*δ)≤E.d ⊤:=by
  refine Finset.le_expect Finset.univ_nonempty fun i _ => ?_
  rw [Score.deg_top]
  exact R.emits_trace hh.le (hs i)
 have ht (i) : ∫ x,signal h (s i) x ∂iid ι (1/n)=0:=by
  rw [← (R.flat base).trace (signal_meas _ _),R.signal_digit,R.clip_trace hh.le]
 apply (via_offset E tr (R.high base) _ (comb_meas _) (comb_mem _) _
  (fun _ => signal_meas _ _) (fun _ => signal_mem hh.le _) ht
  (fun i => R.emits_deg hh.le (hs i))).trans
 apply (add_le_add (Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
  R.signal_pair base hh _ _) le_rfl).trans_eq
 simp_rw [Finset.expect_add_distrib,Fintype.expect_const]
 unfold prefixError
 ring
end Session
end
section
open Obs P2 SharedCat MeasureTheory
open scoped BigOperators
section
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
 {h:ℝ}
lemma inner_gap {f g f' g':Score L}
  (hf:Box h f) (hg:Box h g) (hf':Box h f') (hg':Box h g'):
  |f.inner g-f'.inner g'| ≤ h*(f.d₁ f'+g.d₁ g'):=by
 apply (abs_sub_le _ (f'.inner g) _).trans
 rw [mul_add]
 refine add_le_add (Score.abs_inner_sub_le_d₁ hf.l2 hf'.l2 hg.lo hg.hi) ?_
 rw [Score.inner_comm f',Score.inner_comm f']
 exact Score.abs_inner_sub_le_d₁ hg.l2 hg'.l2 hf'.lo hf'.hi
variable {I:Type*} [Fintype I] [Nonempty I] (E F:Ensemble L I h)
private lemma energy_step {δ:ℝ} (hd : ∀ i,(E.f i).d₁ (F.f i)≤δ):
  E.energy-F.energy≤2*h*δ:=by
 have g:E.cross E.mean-F.cross E.mean≤h*δ:=by
  rw [Ensemble.cross,Ensemble.cross, ← Finset.expect_sub_distrib]
  refine Finset.expect_le Finset.univ_nonempty fun i _ => ?_
  apply (le_abs_self _).trans
  exact (Score.abs_inner_sub_le_d₁ (E.box i).l2 (F.box i).l2 E.mean_box.lo E.mean_box.hi).trans
   (mul_le_mul_of_nonneg_left (hd i) E.nonneg)
 rw [E.energy_sq,F.energy_sq]
 linarith only [g,F.maximal E.mean_l2,E.cross_mean,F.cross_mean]
lemma energy_gap {δ:ℝ} (hd : ∀ i,(E.f i).d₁ (F.f i)≤δ):
  |E.energy-F.energy| ≤ 2*h*δ:=
 abs_sub_le_iff.mpr ⟨energy_step E F hd,energy_step F E fun i =>
  (Score.d₁_comm ..).trans_le (hd i)⟩
end
def pairError (V δ h a:ℝ):=
 25*h^2*δ+2*(loss V a+tail V h)+2*δ*V
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  {α β:Type} {q d:ℕ} {n V h δ:ℝ}
namespace Session
variable (R:Session X α β q n V)
section
variable {I:Type} [Fintype I]
lemma change_kernel (hh:0≤h) {K K':I → X} (hk:K≤K') (o):
  (R.read h K o).d₁ (R.read h K' o) ≤
   2*h * ∑ i,(codim (K i)-codim (K' i)):=by
 let d := ∑ i,(codim (K i)-codim (K' i))
 have b:=R.box hh K o
 have b':=R.box hh K' o
 calc
  _ ≤ ∫ t,(Set.Ioc (-h) h).indicator (fun _ => d) t:=by
   refine integral_mono (Score.integrable_gap b.l2.l1 b'.l2.l1)
    ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))) ?_
   intro t
   dsimp only
   rcases le_or_gt t (-h) with ht | ht
   · rw [Score.level_top_of_le b.lo ht,Score.level_top_of_le b'.lo ht,dist_self,
      Set.indicator_of_notMem (fun (e:t∈Set.Ioc (-h) h) => ht.not_gt e.1)]
   rw [R.levels,R.levels]
   split
   next ht' =>
    rw [Set.indicator_of_mem (show t∈Set.Ioc _ _ from ⟨ht,ht'⟩)]
    apply (dist_finset_inf_le ..).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [R.toPlane.block_dist_left]
    apply (mul_le_of_le_one_left dist_nonneg
     (sub_le_self 1 (size_nonneg _))).trans
    rw [LengthLattice.dist_eq,inf_eq_left.mpr (hk i),sup_eq_right.mpr (hk i)]
    unfold codim; linarith
   next ht' =>
    rw [dist_self,Set.indicator_of_notMem (fun (e:t∈Set.Ioc (-h) h) => ht' e.2)]
  _=_:=by
   rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le
    (neg_le_self hh),intervalIntegral.integral_const,smul_eq_mul]
   rw [sub_neg_eq_add, ← two_mul]
def OneWay (d:ℕ) (v:ℝ) (o p:Obs α):=
 (o.ListBound p d∧R.variance o.fst=v) ∨
  (p.ListBound o d∧R.variance p.fst=v)
lemma oneWay_pair {v} {o p} (hw:R.OneWay d v o p):
  |(R.digit o.fst).inner (R.digit p.fst)-v| ≤ loss V (charge q n d):=by
 rcases hw with ⟨hw,rfl⟩ | ⟨hw,rfl⟩
 · exact R.list_pair hw.fst
 · rw [Score.inner_comm]
   exact R.list_pair hw.fst
lemma output_pair (hh:0<h) (K:I → X) (o p:I → Obs α)
  {v} (hw : ∀ i,K i≠⊤ → R.OneWay d v (o i) (p i)):
  |(R.read h K (fun i => (o i).fst)).inner (R.read h K (fun i => (p i).fst)) -
   (∑ i,codim (K i))*v| ≤
   3*h^2*deficit K+(∑ i,codim (K i))*(loss V (charge q n d)+tail V h):=by
 refine (abs_sub_le ..).trans (add_le_add (R.mosaic.inner hh.le K
  (fun _ => clip_box _ hh.le) (fun _ => clip_box _ hh.le)) ?_)
 rw [Finset.sum_mul,Finset.sum_mul, ← Finset.sum_sub_distrib]
 apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
 rw [← mul_sub,abs_mul,abs_of_nonneg (codim_nonneg _)]
 by_cases e:K i=⊤
 · simp [e,codim_top]
 apply mul_le_mul_of_nonneg_left _ (codim_nonneg _)
 rw [add_comm]
 exact (abs_sub_le ..).trans (add_le_add (R.clip_pair hh _ _) (R.oneWay_pair (hw i e)))
def Thin (δ:ℝ) (K:I → X):=
 1-codim (Finset.univ.inf K)≤2*δ ∧ ∑ x,codim (K x)≤1+δ
lemma Thin.error (hX:size (⊤:X)=1) {K:I → X} (h:Thin δ K):
  deficit K≤5*δ:=by
 obtain ⟨lb,mass⟩:=h
 rw [codim,hX] at lb
 unfold deficit
 linarith
lemma Thin.of_bot (hX:size (⊤:X)=1) (hδ:0≤δ) {K:I → X}
  (hk:Finset.univ.inf K=⊥) (hm : ∑ x,codim (K x)≤1+δ):Thin δ K:=by
 refine ⟨?_,hm⟩
 rw [hk,codim_bot,hX,sub_self]
 positivity
lemma compare_pair (hh:0<h) (hδ:δ<1/2) (K:I → X) (s t:I → Obs α)
  (thin:Thin δ K)
  {f g:Score R.Z} (hf:Box h f) (hg:Box h g)
  (hs:f.d₁ (R.read h K (fun x => (s x).fst))≤4*h*δ)
  (ht:g.d₁ (R.read h K (fun x => (t x).fst))≤6*h*δ)
  {v} (list : ∀ x,K x≠⊤ → R.OneWay d v (s x) (t x)):
  |f.inner g-v| ≤ pairError V δ h (charge q n d):=by
 let m := ∑ x,codim (K x)
 have hd:=thin.error R.topX
 have ub:m≤1+δ:=thin.2
 have lb:=thin.1
 have ml : 1 - 2 * δ ≤ m := by
  have : codim (Finset.univ.inf K) ≤ m := codim_finset_inf_le _ _
  linarith
 have mv : |m-1| ≤ 2*δ:=abs_le.mpr (by constructor <;> linarith)
 have hv : |v| ≤ V:=by
  obtain ⟨x,hx⟩ : ∃ x,K x≠⊤:=by
   by_contra! he
   have:m=0:=by simp [m,he,codim_top]
   linarith
  rcases list x hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
   rw [abs_of_nonneg (R.var_pos _)] <;> exact R.var_le _
 rw [pairError,show 25*h^2*δ=h*(4*h*δ+6*h*δ)+3*h^2*(5*δ) by ring]
 refine (abs_sub_le _ (m*v) _).trans (add_le_add ?_ ?_)
 · rw [add_assoc]
   refine (abs_sub_le ..).trans (add_le_add ?_ ((R.output_pair hh K s t list).trans ?_))
   · apply (inner_gap hf hg (R.box hh.le K _) (R.box hh.le K _)).trans
     exact mul_le_mul_of_nonneg_left (add_le_add hs ht) hh.le
   · exact add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
      (mul_le_mul_of_nonneg_right (show m≤2 by linarith)
       (add_nonneg (loss_nonneg _ (charge_nonneg R.n_pos)) (tail_nonneg _ hh.le)))
 · rw [← sub_one_mul,abs_mul]
   exact mul_le_mul mv hv (abs_nonneg _) ((abs_nonneg _).trans mv)
end
def solo (h) (p:Obs α):=R.read h (fun _:Unit => ⊥) (fun _ => p.fst)
lemma solo_exact (hh:0<h) (p):
  R.solo h p=raise R.toPlane (clip h (R.digit p.fst)):=
 R.mosaic.play_const (by simp) (clip_box _ hh.le)
lemma solo_box (hh:0<h) (p):Box h (R.solo h p):=R.box hh.le _ _
variable {I J A B:Type} [Fintype A] [Fintype B] {g:Bip I J A B δ}
 (D:Diagram g X)
def source (hh:0<h) (o:I×A → Obs α):Ensemble R.Z I h where
 f i:=R.read h (fun a => D.S (i,a)) (fun a => (o (i,a)).fst)
 box _:=R.box hh.le _ _
 nonneg:=hh.le
def target (h:ℝ) (j:J) (p:B → Obs α):Score R.Z:=
 R.read h (fun b => D.T (j,b)) (fun b => (p b).fst)
lemma target_box (hh:0<h) (j p):Box h (R.target D h j p):=
 R.box hh.le _ _
lemma source_price [Fintype I] (hh:0<h) (o t):
  (R.source D hh o).price t=cost h t (R.arena.bySide h D.S (fun y => (o y).fst)):=by
 unfold Ensemble.price
 congr 1
 exact funext fun i => R.reads hh.le (D.inf_S i) _
def refined (hh:0<h) (j:J) (o:I×A → Obs α):Ensemble R.Z I h where
 f i:=R.read h (D.edges i j) (fun x => (o (i,x.1)).fst)
 box _:=R.box hh.le _ _
 nonneg:=hh.le
lemma refined_price [Fintype I] (hh:0<h) (j:J) (o t):
  (R.refined D hh j o).price t=R.arena.edgeCost h t D j (fun y => (o y).fst):=by
 unfold Ensemble.price Arena.edgeCost cost
 refine iInf_congr (fun U => ?_)
 unfold objective
 congr 1
 refine Finset.expect_congr rfl (fun i _ => intervalIntegral.integral_congr (fun s hs => ?_))
 rw [Set.uIcc_of_le (neg_le_self hh.le)] at hs
 simp only [refined,R.levels,ite_eq_left hs.2]
 rfl
lemma thin_edges (i:I) (j:J):Thin δ (D.edges i j):=by
 constructor
 · rw [← Finset.univ_product_univ,Finset.inf_product_left]
   exact D.inf_E_codim i j
 · rw [Fintype.sum_prod_type]
   exact D.sum_E_le i j
section
variable {ι:Type} (base:DigitCode α ι q) (time:ι → ℕ)
lemma solo_emits (hδ:0≤δ) {p s} (hp:DigitEncoded base time p s):
  R.Emits base time δ h s (R.solo h p):=
 ⟨Unit,inferInstance,fun _ => ⊥,fun _ => p,
  by simpa [deficit,codim_bot,R.topX],fun _ => hp,rfl⟩
lemma refined_emits (hh:0<h) (j:J) (o:I×A → Obs α) (i:I) {s}
  (ho : ∀ a,DigitEncoded base time (o (i,a)) s):
  R.Emits base time (5*δ) h s ((R.refined D hh j o).f i):=
 ⟨A×B,inferInstance,_,_,(thin_edges D i j).error R.topX,fun x => ho x.1,rfl⟩
lemma target_emits (hδ:0≤δ) (j:J) (p:B → Obs α) {s}
  (hp : ∀ b,DigitEncoded base time (p b) s):
  R.Emits base time (5*δ) h s (R.target D h j p):=
 ⟨B,inferInstance,_,p,
  (Thin.of_bot R.topX hδ (D.inf_T j) (D.sum_T_le j)).error R.topX,hp,rfl⟩
end
lemma compatible [Fintype I] [Nonempty I] (hh:0<h)
  {J' B':Type} [Fintype B'] {δ':ℝ} {g':Bip I J' A B' δ'}
  (D':Diagram g' X) (hle:D.S≤D'.S) (o):
  |(R.source D hh o).energy-(R.source D' hh o).energy| ≤ 4*h^2*δ:=by
 rw [show 4*h^2*δ=2*h*(2*h*δ) by ring]
 exact energy_gap _ _ fun i =>
  (R.change_kernel hh.le (fun a => hle (i,a)) _).trans
   (mul_le_mul_of_nonneg_left (D.sum_S_diff D' i) (by positivity))
variable (i:I) (j:J)
lemma copy_source (hh:0<h) (o):
  ((R.source D hh o).f i).d₁
   (R.read h (D.edges i j) (fun x => (o (i,x.1)).fst))≤4*h*δ:=by
 let F a:=Finset.univ.inf fun b => (D.edges i j) (a,b)
 have eq:R.read h (D.edges i j) (fun x => (o (i,x.1)).fst) =
   R.read h F (fun a => (o (i,a)).fst):=by
  apply Score.ext; intro t
  simp only [levels,Arena.reading,F, ← Finset.univ_product_univ,Finset.inf_product_left,
   Plane.block_finset_inf_left]
 rw [eq]
 have step:(fun a => D.S (i,a))≤F:=fun _ => Finset.le_inf fun _ _ => D.S_le_E _ _
 apply (R.change_kernel hh.le step _).trans
 exact (mul_le_mul_of_nonneg_left (D.sum_erasure i j) (by positivity)).trans_eq (by ring)
lemma refine_energy [Fintype I] [Nonempty I] (hh:0<h) (o):
  |(R.source D hh o).energy-(R.refined D hh j o).energy| ≤ 8*h^2*δ:=
 (energy_gap (R.source D hh o) (R.refined D hh j o) (δ:=4*h*δ)
  (fun i => R.copy_source D i j hh o)).trans_eq (by ring)
lemma copy_target (hh:0<h) (p):
  (R.target D h j p).d₁
   (R.read h (D.edges i j) (fun x => (p x.2).fst))≤6*h*δ:=by
 let F b:=Finset.univ.inf fun a => (D.edges i j) (a,b)
 have eq:R.read h (D.edges i j) (fun x => (p x.2).fst) =
   R.read h F (fun b => (p b).fst):=by
  apply Score.ext; intro t
  simp only [levels,Arena.reading,F, ← Finset.univ_product_univ,Finset.inf_product_right,
   Plane.block_finset_inf_left]
 rw [eq]
 have step:(fun b => D.T (j,b))≤F:=fun _ => Finset.le_inf fun _ _ => D.T_le_E _ _
 have gap : ∑ b,(codim (D.T (j,b))-codim (F b))≤3*δ:=by
  rw [Finset.sum_sub_distrib]
  have lb:=codim_finset_inf_le Finset.univ F
  have er:1-codim (Finset.univ.inf F)≤2*δ:=by
   unfold F
   rw [Finset.inf_comm]
   exact D.inf_E_codim i j
  linarith [D.sum_T_le j]
 apply (R.change_kernel hh.le step _).trans
 exact (mul_le_mul_of_nonneg_left gap (by positivity)).trans_eq (by ring)
lemma pair (hh:0<h) (hδ:δ<1/2) (o:I×A → Obs α) (p:B → Obs α)
  {v} (hw : ∀ a b,0<g.f (i,a) (j,b) → R.OneWay d v (o (i,a)) (p b)):
  |((R.source D hh o).f i).inner (R.target D h j p)-v| ≤
   pairError V δ h (charge q n d):=by
 refine R.compare_pair hh hδ (D.edges i j) _ _ (thin_edges D i j) ((R.source D hh o).box i)
  (R.target_box D hh j p) (R.copy_source D i j hh o) (R.copy_target D i j hh p) ?_
 exact fun x hx => hw _ _ (by_contradiction fun hn => hx (D.E_eq_top _ _ hn))
lemma pair_solo (hh:0<h) (hδ:δ<1/2) (o:I×A → Obs α) (p:Obs α)
  {v} (hw : ∀ a,R.OneWay d v (o (i,a)) p):
  |((R.source D hh o).f i).inner (R.solo h p)-v| ≤
   pairError V δ h (charge q n d):=by
 have:0≤δ:=by linarith [D.sum_S_le i,D.ge_one_sum_S i]
 refine R.compare_pair hh hδ (fun a => D.S (i,a)) (fun a => o (i,a)) (fun _ => p) ?_
  ((R.source D hh o).box i) (R.solo_box hh p) ?_ ?_ (fun a _ => hw a)
 · exact Thin.of_bot R.topX this (D.inf_S i) (D.sum_S_le i)
 · rw [show (R.source D hh o).f i=R.read _ _ _ from rfl,Score.d₁_self]
   positivity
 · rw [R.solo_exact hh,read,R.mosaic.play_const (D.inf_S i) (clip_box _ hh.le),Score.d₁_self]
   positivity
end Session
end
section
open Obs P2 SharedCat
open scoped BigOperators
lemma via_test
  {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {h} (E:Ensemble L I h) (F:Ensemble L J h) {D A e e':ℝ}
  (ha:0≤A) (hu:A^2*F.energy≤D+e)
  (hp:D-e'≤A*𝔼 j,E.cross (F.f j)):
  D-(e+2*e')≤E.energy:=by
 have hi:=hp.trans (mul_le_mul_of_nonneg_left (E.pair_energy F) ha)
 have b:=sq_nonneg (√E.energy-A * √F.energy)
 have e₀:0≤E.energy:=by rw [E.energy_sq, ← Score.d₂_zero_sq]; positivity
 have e₁:0≤F.energy:=by rw [F.energy_sq, ← Score.d₂_zero_sq]; positivity
 rw [sub_sq,mul_pow,Real.sq_sqrt e₀,Real.sq_sqrt e₁] at b
 linarith only [hi,hu,b]
namespace Test
variable (p:Plan) (n:ℕ)
def omega:=(p.b n:ℝ)/p.free n
def total:=1+p.r*omega p n
def bound:=
 (p.T n-2*(p.b n:ℝ)+omega p n*p.b n)/p.score n
abbrev Aux:=Option (Fin p.r)
abbrev Draw:=Fin (p.free n-p.b n)⊕(Aux p×Fin (p.b n))
def pick:Draw p n → Option (Aux p):=
 Sum.elim (fun _ => none) (fun x => some x.1)
lemma draw_nonempty (hb:0<p.b n):Nonempty (Draw p n):=
 ⟨.inr (none,⟨0,hb⟩)⟩
lemma omega_nonneg:0≤omega p n:=by unfold omega; positivity
lemma omega_le:omega p n≤1:=
 div_le_one_of_le₀ (by exact_mod_cast p.b_le_free n) (by positivity)
lemma total_pos:0<total p n:=by
 unfold total
 have:=omega_nonneg p n
 positivity
lemma total_le:total p n≤1+p.r:= add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (omega_le p n))

variable {p n} (hb:0<p.b n)
include hb
lemma balance:omega p n*p.free n=p.b n:=
 div_mul_cancel₀ _ (by exact_mod_cast (hb.trans_le (p.b_le_free n)).ne')
lemma mix (v:Option (Aux p) → ℝ):
  total p n*(𝔼 d,v (pick p n d)) =
   (1-omega p n)*v none+omega p n * ∑ j,v (some j):=by
 have card:(Fintype.card (Draw p n):ℝ)=total p n*p.free n:=by
  simp only [Draw,Aux,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_option,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
   Nat.cast_sub (p.b_le_free n),total, ← balance hb]
  ring
 rw [Finset.expect_eq_sum_div_card,Fintype.sum_sum_type,Fintype.sum_prod_type]
 simp only [pick,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
  Fintype.card_fin,nsmul_eq_mul, ← Finset.mul_sum]
 rw [card, ← mul_div_assoc,mul_div_mul_left _ _ (total_pos _ _).ne',Nat.cast_sub (p.b_le_free n)]
 rw [div_eq_iff (by exact_mod_cast (hb.trans_le (p.b_le_free n)).ne'), ← balance hb]
 ring
variable {ι:Type} [Fintype ι] (s:Aux p → Finset ι)
def mask:Option (Aux p) → Finset ι
 | none => Finset.univ
 | some j => s j
def sizeTest (p:Plan) (n:ℕ) {ι:Type} (s:Aux p → Finset ι):
  Option (Aux p) → ℝ
 | none => p.T n-(p.b n:ℝ)
 | some j => (s j).card
variable (card:Fintype.card ι=p.T n)
 (dis:Pairwise (fun i j => Disjoint (s i) (s j)))
 (sum : ∑ j,((s j).card:ℝ)=p.T n-(p.free n:ℝ))
include sum
omit [Fintype ι] in
lemma mean_size:total p n*(𝔼 d,sizeTest p n s (pick p n d)/p.score n) =
  bound p n:=by
 rw [← Finset.expect_div, ← mul_div_assoc,mix hb,bound]
 simp only [sizeTest,sum]
 congr 1
 linarith only [balance hb]
include card dis
lemma mean_overlap [DecidableEq ι] (a):
  total p n*(𝔼 d,((mask s a∩mask s (pick p n d)).card:ℝ)) =
   sizeTest p n s a:=by
 rw [mix hb (fun b => (mask s a∩mask s b).card)]
 cases a with
 | none =>
   simp only [mask,Finset.univ_inter,Finset.card_univ,card,sum,sizeTest]
   linarith only [balance hb]
 | some i =>
   simp only [mask,sizeTest,Finset.inter_univ]
   rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
   · rw [Finset.inter_self]
     ring
   · intro j _ h
     simp [Finset.disjoint_iff_inter_eq_empty.mp (dis h.symm)]
lemma overlap [DecidableEq ι]:
  total p n^2*(𝔼 x,𝔼 y,
   (mask s (pick p n x)∩mask s (pick p n y)).card/p.score n) =
   bound p n:=by
 rw [sq,mul_assoc]
 conv_lhs =>
  rhs
  rw [Finset.mul_expect]
 simp_rw [← Finset.expect_div, ← mul_div_assoc,mean_overlap hb s card dis sum]
 exact mean_size hb s sum
end Test
def preErr (p:Plan) (n:ℕ) (V h:ℝ):=prefixError V (5*p.nearErr n) h
def agreeErr (p:Plan) (n:ℕ) (V h:ℝ):=
 pairError V (p.nearErr n) h (charge p.q (p.score n) (p.cap n))
def initErr (p:Plan) (n:ℕ) (V h:ℝ):=
 Test.total p n^2*preErr p n V h+2*(Test.total p n*agreeErr p n V h)
def idealBound (p:Plan) (n:ℕ):=
 (p.T n-2*(p.short n:ℝ)+p.short n/p.N)/p.score n
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
abbrev Stage (X:Type*) [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  (p:Plan) (n:ℕ) (V:ℝ):=
 Session X (p.Active n) (p.W (p.s n)) p.q (p.score n) V
namespace Stage
open Test
variable {p:Plan} {n:ℕ}
variable {Y Z:Type} [Fintype Y] [Fintype Z]
  {S:Source p n Y}
  {g:Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
variable {V h:ℝ}
  (R:Stage X p n V) (D:Diagram g X)
section
variable (aux:Obs (p.Active n)) (row:Fin p.r×Z → Obs (p.Active n))
def test (h:ℝ):Option (Aux p) → Score R.Z
 | none => R.solo h full
 | some none => R.solo h aux
 | some (some j) => R.target D h j fun b => row (j,b)
def lawTest (hh:0<h):Ensemble R.Z (Draw p n) h where
 f d:=R.test D aux row h (pick p n d)
 box d:=by
  rcases pick p n d with _ | (_ | j)
  · exact R.solo_box hh _
  · exact R.solo_box hh _
  · exact R.target_box D hh j _
 nonneg:=hh.le
variable {ι:Type} [Fintype ι] (base:DigitCode (p.Active n) ι p.q) (time:ι → ℕ)
  (s:Aux p → Finset ι)
  (ha:DigitEncoded base time aux (s none))
  (hr : ∀ z,DigitEncoded base time (row z) (s (some z.1)))
  (la : ∀ y,aux.ListBound (S.initial y) 1)
  (lr : ∀ y z,0<g.f y z → (row z).ListBound (S.initial y) (p.cap n))
include ha hr
lemma test_emits (a):
  R.Emits base time (5*p.nearErr n) h (mask s a) (R.test D aux row h a):=by
 have hδ:=(p.nearErr_pos n).le
 have h5:0≤5*p.nearErr n:=by positivity
 rcases a with _ | (_ | j)
 · exact R.solo_emits base time h5 (digitEncoded_full _ _)
 · exact R.solo_emits base time h5 ha
 · exact R.target_emits D base time hδ j _ fun b => hr (j,b)
include la lr
omit [Fintype ι] in
lemma test_pairs (hh:0<h) (he:p.nearErr n<1/2) (i) (a):
  |((R.source D hh S.initial).f i).inner (R.test D aux row h a) -
   sizeTest p n s a/p.score n| ≤ agreeErr p n V h:=by
 have cap:1≤p.cap n:=p.cap_pos n
 rcases a with _ | (_ | j)
 · refine R.pair_solo D i hh he S.initial full fun y => Or.inl ⟨?_, ?_⟩
   · apply ListBound.mono _ cap
     exact listBound_of_forall _ _ (by rintro x _ rfl; exact Obs.refl ..)
   · rw [sizeTest,R.var_digits (S.initial_digits _).fst,Nat.cast_sub (p.b_le_T n)]
 · refine R.pair_solo D i hh he S.initial aux fun y =>
    Or.inr ⟨(la _).mono cap,R.var_digits ha.digits.fst⟩
 · exact R.pair D i j hh he S.initial (fun b => row (j,b)) fun y b hyb =>
    Or.inr ⟨lr _ _ hyb,R.var_digits (hr (j,b)).digits.fst⟩
end
lemma initial {G:Near S g} (hc:G.InitialCert)
  (hh:0<h) (he:p.nearErr n<1/2) (hb:0<p.b n):
  bound p n-initErr p n V h≤(R.source D hh S.initial).energy:=by
 obtain ⟨ι,_,_,base,time,s,aux,row,card,dis,counts,counts',
  ha,hr,la,lr⟩:=hc
 have sum : ∑ j,((s j).card:ℝ)=p.T n-(p.free n:ℝ):=by
  rw [eq_sub_iff_add_eq,Fintype.sum_option]
  simp_rw [counts,counts',Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  rw [add_comm]
  exact_mod_cast p.free_aux n
 have:=draw_nonempty p n hb
 refine via_test _ (R.lawTest D aux row hh) (total_pos p n).le ?_ ?_
 · have hu:=R.prefix_bound hh (R.lawTest D aux row hh) _ (fun d =>
    R.test_emits D aux row base time s ha hr (pick p n d))
   apply (mul_le_mul_of_nonneg_left hu (sq_nonneg (total p n))).trans_eq
   rw [mul_add,overlap hb s card dis sum]
   rfl
 · rw [← mean_size hb s sum, ← mul_sub]
   apply mul_le_mul_of_nonneg_left _ (total_pos p n).le
   have comm {x y z:ℝ}:x-y≤z ↔ x-z≤y:=by constructor <;> intro <;> linarith
   rw [comm, ← Finset.expect_sub_distrib]
   refine Finset.expect_le Finset.univ_nonempty fun d _ => comm.mp ?_
   refine Finset.le_expect Finset.univ_nonempty fun i _ => comm.mp ?_
   exact (abs_sub_le_iff.mp (R.test_pairs D aux row base time s ha hr la lr hh he i _)).2
private lemma ideal_overlap {ι:Type} [Fintype ι] [DecidableEq ι]
  (s:Fin p.N → Finset ι) (card:Fintype.card ι=p.T n)
  (dis:Pairwise fun i j => Disjoint (s i) (s j))
  (counts : ∀ i,(s i).card=p.short n) (i):
  (𝔼 j,((s i)ᶜ∩(s j)ᶜ).card/p.score n)=idealBound p n:=by
 have eq (j):(((s i)ᶜ∩(s j)ᶜ).card:ℝ) =
   p.T n-2*(p.short n:ℝ)+if i=j then (p.short n:ℝ) else 0:=by
  rw [← Finset.compl_union,Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _),card]
  by_cases he:i=j
  · subst j
    rw [Finset.union_idempotent,counts,ite_eq_left rfl]
    ring
  · rw [Finset.card_union_of_disjoint (dis he),counts,counts,ite_eq_right he,Nat.cast_add]
    ring
 rw [← Finset.expect_div]
 simp_rw [eq]
 rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_eq_sum_div_card]
 simp [idealBound]
lemma ideal {G:Near S g} (hc:G.IdealCert) (hh:0<h):
  (R.refined D hh 0 G.ideal).energy ≤ idealBound p n + preErr p n V h := by
 obtain ⟨ι,_,_,base,time,s,card,dis,counts,pick⟩:=hc
 apply (R.prefix_bound hh _ (fun i => (s i)ᶜ) fun i =>
  R.refined_emits D base time hh 0 G.ideal i (fun y => pick (i,y))).trans_eq
 simp_rw [ideal_overlap s card dis counts,Fintype.expect_const]
 rfl
end Stage
end
end CurveBSD.BSD.P7.Energy
section
open Filter
namespace CurveBSD.BSD.P7.Transport
open P2 SharedCat Set MeasureTheory Filter
open scoped Topology BigOperators
variable {ι X:Type*} [CompleteLattice X]
structure Closed (P:X → Prop):Prop where
 inf {α:Type} (f:α → X):(∀ i,P (f i)) → P (⨅ i,f i)
 sup {α:Type} (f:α → X):(∀ i,P (f i)) → P (⨆ i,f i)
namespace Closed
variable {P:X → Prop} (hp:Closed P)
include hp
private lemma top:P ⊤:=by simpa [iInf_of_empty] using hp.inf (α:=Empty) Empty.elim (by simp)
private lemma bot:P ⊥:=by simpa [iSup_of_empty] using hp.sup (α:=Empty) Empty.elim (by simp)
private lemma join {x y} (hx:P x) (hy:P y):P (x⊔y):=by
 simpa [iSup_bool_eq] using hp.sup (fun b:Bool => if b then x else y) (by simp [hx,hy])
variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] [Fintype ι] [Nonempty ι]
private lemma mean {T:Score X} (F:ι → Score X) (hF : ∀ i,(F i).L2)
  (hf : ∀ i t,P ((F i).level t)) (hT:T.L2)
  (min : ∀ R:Score X,R.L2 → (𝔼 i,T.d₂ (F i)^2)≤𝔼 i,R.d₂ (F i)^2)
  (t:ℝ):P (T.level t):=by
 let S:={R:Score X // R.L2 ∧ ∀ t,P (R.level t)}
 have:Nonempty S := ‹Nonempty ι›.map fun i => ⟨F i,hF i,hf i⟩
 let m:=𝔼 i,T.d₂ (F i)^2
 let a := ⨅ R:S,R.val.d₂ T^2
 have low (R:S):a≤R.val.d₂ T^2:=
  ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; exact sq_nonneg _⟩ R
 have close:a≤0:=by
  apply ge_of_tendsto (f:=fun s => s*m) (b:=a) (x:=𝓝[>] 0)
  · simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
     ((show Tendsto id (𝓝 (0:ℝ)) _ from tendsto_id).mul_const m)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s ⟨hs,hs'⟩
  have hs'':0<1-s:=sub_pos.mpr hs'
  have ub:a-s^2*m≤a*(1-s):=by
   rw [← div_le_iff₀ hs'']
   refine le_ciInf fun ⟨R,hR,hr⟩ => (div_le_iff₀ hs'').mpr ?_
   have avg:a≤𝔼 i,((1-s)*R.d₂ T^2+s*T.d₂ (F i)^2 -
     s*(1-s)*R.d₂ (F i)^2):=by
    refine Finset.le_expect Finset.univ_nonempty fun i _ => ?_
    rw [Score.d₂_comm T]
    apply le_trans _ (Score.cat hR (hF i) hT ⟨hs.le,hs'.le⟩)
    refine low ⟨_,(hR.scale (1-s)).add ((hF i).scale s),fun u => ?_⟩
    rw [Score.level_add]
    refine hp.inf _ fun b => ?_
    rw [iInf_subtype']
    refine hp.inf _ fun c => ?_
    rw [Score.level_scale _ hs'',Score.level_scale _ hs]
    exact hp.join (hr _) (hf ..)
   rw [Finset.expect_sub_distrib,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect, ← Finset.mul_expect] at avg
   linarith only [avg,mul_le_mul_of_nonneg_left (min R hR) (mul_pos hs hs'').le]
  apply le_of_mul_le_mul_left _ hs
  linarith only [ub]
 refine (LengthLattice.isClosed {x | P x} hp.sup hp.inf).closure_subset ?_
 refine Metric.mem_closure_iff.mpr fun ε hε => ?_
 by_contra! hdist
 obtain ⟨b,hb,hb'⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp
  (T.tendsto_level_left t (Metric.ball_mem_nhds _ (half_pos hε)))
 have ht:0<t-b:=sub_pos.mpr hb
 have hn:0<size (⊤:X)+1:=by linarith [size_nonneg (⊤:X)]
 have lb:((t-b)*(ε/2))^2/(size (⊤:X)+1)≤a:=by
  refine le_ciInf fun ⟨R,hR,hr⟩ => (div_le_iff₀ hn).mpr ?_
  have hd:(t-b)*(ε/2)≤R.d₁ T:=by
   have hi:=Score.integrable_gap hR.l1 hT.l1
   calc
    _ = ∫ _ in Ioo b t,ε/2:=by simp [Real.volume_real_Ioo_of_le (show b<t from hb).le]
    _ ≤ ∫ s in Ioo b t,dist (R.level s) (T.level s):=by
     refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hi.integrableOn
      measurableSet_Ioo fun s hs => ?_
     have h:dist (T.level s) (T.level t)<ε/2:=hb' hs
     have hd:=hdist _ (hr s)
     rw [dist_comm] at hd
     linarith only [h,hd,dist_triangle (R.level s) (T.level s) (T.level t)]
    _≤_:=setIntegral_le_integral hi (.of_forall fun _ => dist_nonneg)
  refine (pow_le_pow_left₀ (by positivity) hd _).trans ((Score.d₁_sq_le hR hT).trans ?_)
  linarith [sq_nonneg (R.d₂ T)]
 exact not_lt_of_ge (lb.trans close) (by positivity)
end Closed
variable (q:Cut) (K:Test ι X)
namespace Cut
variable (i:ι)
private def clip (s:ℝ):=
 if s ≤ -q.h then (⊤:X) else if s≤q.h then readTest K i s else ⊥
private lemma clip_anti:Antitone (q.clip K i):=by
 intro a b h
 unfold clip
 split_ifs <;> first | exact le_top | exact bot_le | exact readTest_anti _ _ h | exfalso; linarith
private lemma clip_top:q.clip K i (-q.h)=⊤:=ite_eq_left le_rfl
private lemma clip_bot {s} (h:q.h<s):q.clip K i s=⊥:=by
 rw [clip,ite_eq_right (q.lo.trans_lt h).not_ge,ite_eq_right h.not_ge]
private def testScore:Score X:=
 .ofAnti _ (q.clip_anti K i) (top_unique (le_iSup_of_le _ (q.clip_top K i).ge))
  (bot_unique (iInf_le_of_le (q.h+1) (q.clip_bot K i (by linarith)).le))
private lemma level (s:ℝ):(q.testScore K i).level s = ⨅ b<s,q.clip K i b:=rfl
private lemma le_level (s:ℝ):q.clip K i s≤(q.testScore K i).level s:=
 le_iInf₂ fun _ h => q.clip_anti _ _ h.le
private lemma lo_score:Score.const (-q.h)≤q.testScore K i:=
 (Score.const_le_iff ..).mpr (top_unique ((q.clip_top ..).ge.trans (q.le_level ..)))
private lemma hi_score:q.testScore K i≤Score.const q.h:=
 (Score.le_const_iff ..).mpr (by
  rw [testScore,Score.strict_ofAnti]
  exact bot_unique (iSup₂_le fun _ h => (q.clip_bot _ _ h).le))
private lemma closed_level {P:X → Prop} (hp:Closed P) (h : ∀ s,P (readTest K i s)) (s:ℝ):
  P ((q.testScore K i).level s):=by
 rw [level,iInf_subtype']
 refine hp.inf _ fun b => ?_
 rw [clip]
 split_ifs
 · exact hp.top
 · exact h _
 · exact hp.bot
private lemma agree [MetricSpace X] [LengthLattice X]:
  (q.testScore K i).level =ᵐ[volume.restrict (Ioc (-q.h) q.h)] readTest K i:=by
 have : ∀ᵐ s ∂volume,ContinuousAt (size∘q.clip K i) s:=
  ae_iff.mpr ((size_mono.comp_antitone (q.clip_anti K i)).countable_not_continuousAt.measure_zero _)
 refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
 filter_upwards [this] with s hs hi
 rw [← show q.clip K i s=readTest K i s by rw [clip,ite_eq_right hi.1.not_ge,ite_eq_left hi.2]]
 by_contra hne
 apply (size_strictMono ((q.le_level ..).lt_of_ne (Ne.symm hne))).not_ge
 refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s:=Iio s) hs) ?_
 filter_upwards [self_mem_nhdsWithin] with b hb
 rw [level]
 exact size_mono (iInf_le_of_le b (iInf_le _ hb))
end Cut
variable [MetricSpace X] [LengthLattice X] [CompleteSpace X] [Fintype ι] [Nonempty ι]
lemma Cut.attain_closed {P:X → Prop} (hp:Closed P) (K:Test ι X)
  (h : ∀ i s,P (readTest K i s)):
  ∃ U,P U∧q.value K=q.fee U+q.gap (fixed U) K:=by
 let E:Energy.Ensemble X ι q.h:=
  ⟨q.testScore K,fun i => ⟨q.lo_score K i,q.hi_score K i⟩,q.nonneg⟩
 let U:=E.mean.level q.t
 have hu:P U:=hp.mean E.f (fun i => (E.box i).l2)
  (fun i => q.closed_level K i hp (h i)) E.mean_l2 (fun _ => E.minimal) q.t
 refine ⟨U,hu,(q.value_le K U).antisymm (q.le_value _ fun V => ?_)⟩
 have e (x:X):q.fee x+q.gap (fixed x) K =
   objective q.h q.t (fun i => (E.f i).level) x:=by
  simp only [Cut.fee,Cut.gap,readTest_fixed,objective,add_right_inj]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le q.lo,intervalIntegral.integral_of_le q.lo]
  exact integral_congr_ae ((q.agree K i).symm.fun_comp (dirDist x))
 rw [e,e,E.obj,E.obj]
 exact sub_le_sub le_rfl (E.best ..)
lemma Cut.attain (K:Test ι X):
  ∃ U,q.value K=q.fee U+q.gap (fixed U) K:=by
 obtain ⟨U, -, he⟩:=q.attain_closed (P:=fun _ => True)
  ⟨by intros; trivial,by intros; trivial⟩ K (fun _ _ => trivial)
 exact ⟨U,he⟩
end CurveBSD.BSD.P7.Transport
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P7.Transport
open CurveBSD
open SharedCat CategoryTheory CategoryTheory Limits Subobject
variable {ι:Type*} {J:Type} [Fintype J]
 {C:Type*} [Category* C] [Abelian C] {W:J → C}
def direct (K : ∀ j,ExchangeTest ι (W j)):ExchangeTest ι (⨁ W):=fun i =>
 ⟨fun s => directSum (fun j => K j i s),
  fun _ _ h => directSum_mono (fun j => (K j i).monotone h)⟩
lemma read_direct (K : ∀ j,ExchangeTest ι (W j)) (i:ι) (s:ℝ):
  readTest (direct K) i s=directSum (fun j => readTest (K j) i s):=rfl
namespace Cut
variable [Length C] [Fintype ι] (q:Cut)
private lemma dir_direct (U V : ∀ j,Subobject (W j)):
  dirDist (directSum U) (directSum V) = ∑ j,dirDist (U j) (V j):=by
 simp only [dirDist, ← directSum_inf,size_directSum,Finset.sum_sub_distrib]
lemma fee_direct (U : ∀ j,Subobject (W j)):
  q.fee (directSum U) = ∑ j,q.fee (U j):=by
 unfold fee
 rw [← directSum_top,dir_direct,Finset.mul_sum]
lemma gap_direct (K : ∀ j,ExchangeTest ι (W j)) (U : ∀ j,Subobject (W j)):
  q.gap (fixed (directSum U)) (direct K) = ∑ j,q.gap (fixed (U j)) (K j):=by
 simp only [gap,readTest_fixed,read_direct,dir_direct]
 rw [← Finset.expect_sum_comm]
 exact Finset.expect_congr rfl (fun i _ =>
  intervalIntegral.integral_finsetSum (fun j _ => q.intTest (fixed (U j)) (K j) i))
lemma value_direct [Length.Complete C] [Nonempty ι] (K : ∀ j,ExchangeTest ι (W j)):
  q.value (direct K) = ∑ j,q.value (K j):=by
 apply le_antisymm
 · choose U hU using (fun j => q.attain (K j))
   refine (q.value_le _ (directSum U)).trans ?_
   rw [q.fee_direct,q.gap_direct, ← Finset.sum_add_distrib]
   exact Finset.sum_le_sum (fun j _ => (hU j).ge)
 · have hp:Closed (fun V:Subobject (⨁ W) => ∃ U,directSum U=V):=by
    constructor
    · intro _ f h; choose U he using h
      exact ⟨_,by rw [directSum_iInf U]; simp only [he]⟩
    · intro _ f h; choose U he using h
      exact ⟨_,by rw [directSum_iSup U]; simp only [he]⟩
   obtain ⟨_,⟨U,rfl⟩,he⟩:=q.attain_closed hp (direct K) (fun _ _ => ⟨_,rfl⟩)
   rw [he,q.fee_direct,q.gap_direct, ← Finset.sum_add_distrib]
   exact Finset.sum_le_sum (fun _ _ => q.value_le ..)
end Cut
variable {X:C} (A:J → Subobject X)
def Based {Z:Type*} [Lattice Z] (a:J → Z) (K:J → Test ι Z):=
 ∀ j,fixed (a j)≤K j
def descend (a:Subobject X) (K:ExchangeTest ι X):ExchangeTest ι a.quot:=fun i =>
 ⟨fun s => push a.proj (K i s),fun _ _ h => push_mono _ ((K i).monotone h)⟩
lemma descend_back {a:Subobject X} {K:ExchangeTest ι X} (h:fixed a≤K):
  pullTest a.proj (descend a K)=K:=by
 refine test_ext (fun i s => pull_push_of_le ?_)
 rw [← pull_bot,pull_proj_bot]
 exact test_le.mp h i s
def stack (K:J → ExchangeTest ι X):ExchangeTest ι (⨁ fun j => (A j).quot):=
 direct fun j => descend (A j) (K j)
def diag:X ⟶ ⨁ fun j => (A j).quot:=
 biproduct.lift fun j => (A j).proj
lemma stack_back {K:J → ExchangeTest ι X} (h:Based A K):
  pullTest (diag A) (stack A K)=Finset.univ.inf K:=by
 refine test_ext (fun i s => ?_)
 rw [read_pullTest,stack,read_direct,diag,pull_lift_directSum,readTest_finset_inf]
 refine Finset.inf_congr rfl (fun j _ => ?_)
 rw [← read_pullTest,descend_back (h j)]
lemma stack_inf (K:J → ExchangeTest ι X) {L:J → ExchangeTest ι X} (h:Based A L):
  stack A (fun j => K j⊓L j)=stack A K⊓stack A L:=by
 refine test_ext (fun i s => ?_)
 simp only [readTest_inf,stack,read_direct, ← directSum_inf]
 refine congrArg directSum (funext fun j => push_inf_of_le _ ?_)
 rw [← pull_bot,pull_proj_bot]
 exact test_le.mp (h j) i s
namespace Cut
variable [Length C] [Fintype ι] (q:Cut)
lemma fee_diag:
  q.fee (push (diag A) ⊤)=(∑ j,q.fee (A j))-q.fee (Finset.univ.inf A):=by
 have hk:kernelSubobject (diag A)=Finset.univ.inf A:=by
  rw [← pull_bot, ← directSum_bot,diag,pull_lift_directSum]
  simp only [pull_proj_bot]
 rw [fee_def,codim,size_push_eq_dirDist,hk,mul_sub]
 simp only [fee_def,dirDist_top_eq_codim,codim,size_top,len_biproduct,len_quot,
  Finset.mul_sum]
lemma value_stack [Length.Complete C] [Nonempty ι] {K:J → ExchangeTest ι X}
  (h:Based A K):
  q.value (stack A K) = ∑ j,q.value (K j):=by
 rw [stack,q.value_direct]
 refine Finset.sum_congr rfl (fun j _ => ?_)
 rw [← q.value_pull_epi (A j).proj,descend_back (h j)]
variable {Z:Type*} [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z]
 [Nonempty ι]
lemma joint_vs_sum (rich:Rich Z) (a:J → Z) (L:J → Test ι Z) (h:Based a L):
  q.value (Finset.univ.inf L) ≤ ∑ j,q.value (L j) ∧
  ∑ j,q.value (L j)≤q.value (Finset.univ.inf L) +
   ((∑ j,q.fee (a j))-q.fee (Finset.univ.inf a)):=by
 cases rich
 rw [← q.value_stack a h, ← stack_back a h, ← q.fee_diag a]
 exact ⟨q.value_pull_le .., q.value_pull_ge ..⟩
lemma transfer_stack (rich:Rich Z) (a:J → Z) (K:Test ι Z) (L:J → Test ι Z)
  (N:Test ι Z) (M:J → Test ι Z) (h : ∀ j,K≤L j) (hL:Based a L) (hM:Based a M):
  q.value (N⊓K)-q.value K ≤
   (∑ j,(q.value (M j⊓L j)-q.value (L j)))+q.gap (Finset.univ.inf M) N:=by
 cases rich
 have hML:Based a (fun j => M j⊓L j):=fun j => le_inf (hM j) (hL j)
 rw [← stack_back a hM,Finset.sum_sub_distrib,
  ← q.value_stack a hL, ← q.value_stack a hML,stack_inf a M hL]
 apply q.transfer
 rw [stack_back a hL]
 exact Finset.le_inf (fun j _ => h j)
end Cut
end CurveBSD.BSD.P7.Transport
end
namespace CurveBSD
namespace BSD.P7.Transport
open SharedCat Finset
open scoped Classical
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Ω:Type} {n:ℝ} (q:Cut) (A:Arena X Ω n)
variable {I Y:Type}
def atom (i:I) (x:X) (o:Obs Ω):Test I A.Z:=fun j =>
 if j=i then
  ⟨fun s => A.block x (A.level q.h o s),
   fun _ _ h => A.block_mono le_rfl (A.level_antitone _ _ h)⟩
 else ⊤
lemma read_atom (i:I) (x:X) (o:Obs Ω) (j:I) (s:ℝ):
  readTest (atom q A i x o) j s =
   if j=i then A.block x (A.level q.h o s) else ⊤:=by
 unfold readTest atom
 split <;> rfl
lemma atom_mono (i:I) {x x':X} (h:x≤x') (o:Obs Ω):
  atom q A i x o≤atom q A i x' o:=by
 refine test_le.mpr (fun j s => ?_)
 rw [read_atom,read_atom]
 split
 · exact A.block_mono h le_rfl
 · exact le_rfl
lemma atom_top (i:I) (o:Obs Ω):atom q A i ⊤ o=⊤:=by
 refine test_ext (fun j s => ?_)
 simp [read_atom,readTest_top]
lemma atom_inf {α:Type*} (i:I) (T:Finset α) (f:α → X) (o:Obs Ω):
  atom q A i (T.inf f) o=T.inf fun a => atom q A i (f a) o:=by
 refine test_ext (fun j s => ?_)
 rw [read_atom,readTest_finset_inf]
 by_cases h:j=i
 · simp [read_atom,h,A.block_finset_inf_left]
 · simp [read_atom,h]
def joint (S:I×Y → X) (o:I×Y → Obs Ω) (U:Finset (I×Y)):=
 U.inf fun y => atom q A y.1 (S y) (o y)
lemma joint_mono {S S':I×Y → X} (h:S≤S') (o:I×Y → Obs Ω) (U:Finset (I×Y)):
  joint q A S o U≤joint q A S' o U:=
 inf_mono_fun (fun y _ => atom_mono q A _ (h y) _)
lemma fixed_le_atom (i:I) {x x':X} (h:x≤x') (o:Obs Ω):
  fixed (A.cylX x)≤atom q A i x' o:=by
 refine test_le.mpr (fun j s => ?_)
 rw [readTest_fixed,read_atom]
 split
 · exact (OrderHomClass.mono A.cylX h).trans le_sup_left
 · exact le_top
lemma fixed_le_joint {x:X} {S:I×Y → X} (h : ∀ y,x≤S y)
  (o:I×Y → Obs Ω) (U:Finset (I×Y)):
  fixed (A.cylX x)≤joint q A S o U:=by
 exact Finset.le_inf (fun y _ => fixed_le_atom q A _ (h y) _)
def rate (I:Type) [Fintype I] (h:ℝ):=h/Fintype.card I
def noise (n:ℝ) (d:ℕ):=2*Real.sqrt (Real.log d/Real.log 2/n)
lemma noise_nonneg (n:ℝ) (d:ℕ):0≤noise n d:=by unfold noise; positivity
variable [Fintype I]
lemma rate_nonneg {h:ℝ} (hh:0≤h):0≤rate I h:=
 div_nonneg hh (by positivity)
lemma rate_mul_sum_le [Nonempty I] [Fintype Y] {h b:ℝ} (hh:0≤h)
  {f:I×Y → ℝ} (hf : ∀ i, ∑ y,f (i,y)≤b):
  rate I h * ∑ y,f y≤h*b:=by
 rw [Fintype.sum_prod_type]
 apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hf i)) (rate_nonneg hh)).trans
 rw [rate,sum_const,card_univ,nsmul_eq_mul, ← mul_assoc,div_mul_cancel₀]
 exact_mod_cast (Fintype.card_pos (α:=I)).ne'
open intervalIntegral
private lemma gap_atom (i:I) (x x':X) (o o':Obs Ω):
  q.gap (atom q A i x o) (atom q A i x' o') =
   rate I (∫ s in -q.h..q.h,
    dirDist (A.block x (A.level q.h o s)) (A.block x' (A.level q.h o' s))):=by
 rw [Cut.gap,expect_eq_sum_div_card,card_univ,sum_eq_single i]
 · simp [read_atom,rate]
 · intro j _ h
   simp [read_atom,h,dirDist]
 · exact fun h => (h (mem_univ _)).elim
lemma gap_atom_left (i:I) (x x':X) (o:Obs Ω):
  q.gap (atom q A i x o) (atom q A i x' o)=rate I q.h*dirDist x x':=by
 have h (y:A.Y):
   dirDist (A.block x y) (A.block x' y)=(1-size y)*dirDist x x':=by
  rw [dirDist, ← A.block_inf_left,A.block_size,A.block_size,dirDist]
  ring
 have hi:IntervalIntegrable (fun s => size (A.level q.h o s)) MeasureTheory.volume (-q.h) q.h:=
  (size_mono.comp_antitone (A.level_antitone _ _)).intervalIntegrable
 simp only [gap_atom,h,rate]
 rw [integral_mul_const,integral_sub intervalIntegrable_const hi,integral_const,
  A.level_int _ q.nonneg,smul_eq_mul]
 ring
lemma gap_atom_right (i:I) (x:X) (o o':Obs Ω) (d:ℕ)
  (close:x≠⊤ → o.ListBound o' d∧o'.ListBound o d):
  q.gap (atom q A i x o) (atom q A i x o')≤rate I (noise n d)*codim x:=by
 by_cases hx:x=⊤
 · rw [hx,atom_top,atom_top,q.gap_eq_zero le_rfl,codim_top,mul_zero]
 rw [gap_atom,rate,rate,div_mul_eq_mul_div]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have hanti (u:Obs Ω):Antitone fun s => A.block x (A.level q.h u s):=
  fun _ _ h => A.block_mono le_rfl (A.level_antitone _ _ h)
 apply (integral_mono q.lo (dirInt (hanti o) (hanti o') ..)
  (distInt (hanti o) (hanti o') ..) (fun _ => dirDist_le_dist ..)).trans
 simp only [A.block_dist_right]
 rw [integral_const_mul, ← A.topX, ← codim,mul_comm (noise n d)]
 exact mul_le_mul_of_nonneg_left
  (A.level_error _ q.nonneg o o' d (close hx).1 (close hx).2) (codim_nonneg x)
def pay (S:I×Y → X) (o:I×Y → Obs Ω) (U:Finset (I×Y)):=
 q.value (joint q A S o U)
variable (S:I×Y → X) (o:I×Y → Obs Ω)
lemma increment_pay (U:Finset (I×Y)) (y:I×Y):
  increment (pay q A S o) U y =
   q.value (atom q A y.1 (S y) (o y)⊓joint q A S o U) -
   q.value (joint q A S o U):=by
 rw [increment_eq,pay,joint,inf_insert]
 rfl
lemma subcost_pay:Subcost (pay q A S o) where
 empty:=by rw [pay,joint,inf_empty,q.value_top]
 mono _ _ h:=q.value_anti (inf_mono h)
 diminishing h y:=by
  rw [increment_pay,increment_pay]
  exact q.exchange A.rich (inf_mono h) _
lemma increment_pay_le (U:Finset (I×Y)) (y:I×Y):
  increment (pay q A S o) U y≤rate I q.h*codim (S y):=by
 rw [increment_pay, ← dirDist_top_eq_codim, ← gap_atom_left q A y.1 _ _ (o y),atom_top]
 simpa only [top_inf_eq] using
  q.value_inf_compare (atom q A y.1 (S y) (o y)) ⊤ (joint q A S o U)
def act:Activation (I×Y) (Obs Ω) where
 C:=pay q A S
 sub:=subcost_pay q A S
 congr U o₁ o₂ h:=by
  unfold pay joint
  exact congrArg _ (inf_congr rfl (fun y hy => by rw [h y hy]))
 cap y:=rate I q.h*codim (S y)
 cap_nonneg y:=mul_nonneg (rate_nonneg q.nonneg) (codim_nonneg _)
 cap_bound:=increment_pay_le q A S
lemma act_budget [Fintype Y]:(act q A S).budget=rate I q.h * ∑ y,codim (S y):=by
 rw [mul_sum]
 rfl
lemma pay_equiv (o':I×Y → Obs Ω) (e:Equiv.Perm Ω)
  (h : ∀ y,S y≠⊤ → o' y=(o y).comap e):
  pay q A S o=pay q A S o':=by
 funext U
 refine q.value_equiv (A.action e) (A.action_size e) _ _ (fun i s => ?_)
 rw [joint,joint,readTest_finset_inf,readTest_finset_inf,map_finset_inf]
 refine inf_congr rfl (fun y _ => ?_)
 rw [Function.comp_apply]
 by_cases hy:S y=⊤
 · simp only [hy,atom_top,readTest_top,map_top]
 · rw [h y hy,read_atom,read_atom]
   split
   · exact A.action_block ..
   · exact map_top _
lemma pay_diff_obs (U:Finset (I×Y)) (o':I×Y → Obs Ω) (d:ℕ)
  (h : ∀ y,S y≠⊤ → (o y).ListBound (o' y) d∧(o' y).ListBound (o y) d):
  |pay q A S o U-pay q A S o' U| ≤ rate I (noise n d) * ∑ y∈U,codim (S y):=by
 rw [abs_sub_le_iff,mul_sum]
 constructor
 · exact (q.value_compare ..).trans ((q.gap_finset_inf ..).trans (sum_le_sum
    (fun y _ => gap_atom_right q A _ _ _ _ _ (fun hy => (h y hy).symm))))
 · exact (q.value_compare ..).trans ((q.gap_finset_inf ..).trans (sum_le_sum
    (fun y _ => gap_atom_right q A _ _ _ _ _ (h y))))
lemma pay_univ [Fintype Y]:
  pay q A S o univ=cost q.h q.t (A.bySide q.h S o):=by
 rw [pay,Cut.value]
 congr 1
 funext i s
 rw [joint,readTest_finset_inf,Arena.bySide,Arena.reading]
 apply le_antisymm
 · refine Finset.le_inf (fun y _ => (inf_le (mem_univ (i,y))).trans ?_)
   rw [read_atom]
   simp
 · refine Finset.le_inf ?_
   rintro ⟨j,y⟩ _
   rw [read_atom]
   by_cases h:i=j
   · subst j
     simpa using (inf_le (mem_univ y))
   · simp [h]
end BSD.P7.Transport
namespace BSD.P7.Diagram
open SharedCat Transport Finset
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Ω:Type} {n:ℝ}
variable {I J Y Z:Type} [Fintype Y] [Fintype Z] {δ:ℝ} {g:Bip I J Y Z δ}
section
variable (D:Diagram g X) (q:Cut) (A:Arena X Ω n)
def incident (z:J×Z) (y:I×Y):=D.E y z
variable [Fintype I]
lemma pay_incident_inv (z:J×Z) (o o':I×Y → Obs Ω) (e:Equiv.Perm Ω)
  (h : ∀ y,0<g.f y z → o y=(o' y).comap e):
  pay q A (D.incident z) o=pay q A (D.incident z) o':=
 (pay_equiv q A _ _ _ e (fun y hy => h y (of_not_not (mt (D.E_eq_top y z) hy)))).symm
lemma keep [Nonempty I] (o:I×Y → Obs Ω) (U:Finset (I×Y)) (y:I×Y) (T:Finset (J×Z)):
  increment (pay q A D.S o) U y ≤
   (∑ z∈T,increment (pay q A (D.incident z) o) U y) +
    rate I q.h*g.μ y*(max (1 - ∑ z∈T,g.f y z) 0+δ):=by
 let K:=joint q A D.S o U
 let x:=T.inf (D.E y)
 have hx:D.S y≤x:=Finset.le_inf (fun _ _ => D.S_le_E ..)
 simp only [increment_pay]
 refine (q.transfer_stack A.rich (fun z:T => A.cylX (D.T z)) K
  (fun z => joint q A (D.incident z.val) o U)
  _ (fun z => atom q A y.1 (D.E y z) (o y))
  (fun z => joint_mono q A (fun _ => D.S_le_E ..) _ _)
  (fun z => fixed_le_joint q A (fun _ => D.T_le_E ..) _ _)
  (fun z => fixed_le_atom q A _ (D.T_le_E ..) _)).trans ?_
 apply add_le_add
 · rw [← sum_attach T]
   exact le_rfl
 rw [← atom_inf,show univ=T.attach from rfl,inf_attach]
 rw [gap_atom_left,dirDist_eq_codim_sub hx,mul_assoc]
 exact mul_le_mul_of_nonneg_left (D.erasure y T) (rate_nonneg q.nonneg)
omit [Fintype I] in
private lemma fee_defect (hδ:0≤δ) (j:J):
  (∑ z,q.fee (A.cylX (D.T (j,z)))) -
   q.fee (univ.inf fun z => A.cylX (D.T (j,z)))≤2*q.h*δ:=by
 have hcyl (x:X):codim (A.cylX x)=codim x:=by
  rw [codim,codim,A.cylX_size,A.topZ,A.topX]
 have hinf:
   (univ.inf fun z => A.cylX (D.T (j,z)))=A.cylX ⊥:=by
  rw [← D.inf_T j,map_finset_inf]
  rfl
 simp only [hinf,Cut.fee_def,hcyl,codim_bot,D.size_top]
 rw [← mul_sum, ← mul_sub]
 have h:(∑ z,codim (D.T (j,z)))-1≤δ:=sub_le_iff_le_add'.mpr (D.sum_T_le j)
 exact (mul_le_mul_of_nonneg_left h q.weight_nonneg).trans
  (mul_le_mul_of_nonneg_right q.weight_le hδ)
def localSum (j:J) (o:I×Y → Obs Ω):=
 ∑ z,pay q A (D.incident (j,z)) o univ
private lemma edge_joint (j:J) (o:I×Y → Obs Ω):
  A.edgeCost q.h q.t D j o =
   q.value (univ.inf fun z => joint q A (D.incident (j,z)) o univ):=by
 rw [Arena.edgeCost, ← pay_univ,pay]
 congr 1
 unfold joint
 apply le_antisymm
 · refine Finset.le_inf fun z _ => Finset.le_inf ?_
   rintro ⟨i,y⟩ _
   exact inf_le (mem_univ (i,y,z))
 · refine Finset.le_inf ?_
   rintro ⟨i,y,z⟩ _
   exact (inf_le (mem_univ z)).trans (inf_le (mem_univ (i,y)))
variable [Nonempty I]
lemma edge_local (hδ:0≤δ) (j:J) (o:I×Y → Obs Ω):
  A.edgeCost q.h q.t D j o≤D.localSum q A j o ∧
   D.localSum q A j o≤A.edgeCost q.h q.t D j o+2*q.h*δ:=by
 rw [D.edge_joint]
 obtain ⟨lo,hi⟩:=q.joint_vs_sum A.rich (fun z => A.cylX (D.T (j,z)))
  (fun z => joint q A (D.incident (j,z)) o univ)
  (fun _ => fixed_le_joint q A (fun _ => D.T_le_E ..) _ _)
 exact ⟨lo,hi.trans (add_le_add le_rfl (D.fee_defect q A hδ j))⟩
lemma sum_incident_pay_le (hδ:0≤δ) (j:J) (o:I×Y → Obs Ω):
  ∑ z,pay q A (D.incident (j,z)) o univ≤pay q A D.S o univ+2*q.h*δ:=by
 apply (D.edge_local q A hδ j o).2.trans
 rw [D.edge_joint]
 apply add_le_add _ le_rfl
 exact q.value_anti (Finset.le_inf (fun _ _ => joint_mono q A (fun _ => D.S_le_E ..) _ _))
private lemma rate_sum_source (hδ:δ≤1) {a:ℝ} (ha:0≤a):
  rate I a * ∑ y,codim (D.S y)≤2*a:=by
 rw [mul_comm 2]
 exact rate_mul_sum_le ha (fun i => (D.sum_S_le i).trans (by linarith))
private lemma rate_sum_incident (hδ:δ≤1) (j:J) {a:ℝ} (ha:0≤a):
  ∑ z,rate I a * ∑ y,codim (D.incident (j,z) y)≤2*a:=by
 rw [← mul_sum,sum_comm,mul_comm 2]
 exact rate_mul_sum_le ha (fun i => (D.sum_E_le i j).trans (by linarith))
lemma budget_source (hδ:δ≤1):(act q A D.S).budget≤2*q.h:=by
 rw [act_budget]
 exact D.rate_sum_source hδ q.nonneg
lemma cost_close (hδ:δ≤1) (o o':I×Y → Obs Ω) (d:ℕ)
  (h : ∀ y,(o y).ListBound (o' y) d∧(o' y).ListBound (o y) d):
  |pay q A D.S o univ-pay q A D.S o' univ| ≤ 2*noise n d:=
 (pay_diff_obs q A _ _ _ _ d (fun y _ => h y)).trans
  (D.rate_sum_source hδ (noise_nonneg n d))
lemma cost_close_local (hδ:δ≤1) (j:J) (o o':I×Y → Obs Ω) (d:ℕ)
  (h : ∀ z:Z, ∃ e:Equiv.Perm Ω, ∀ y,0<g.f y (j,z) →
   ((o y).comap e).ListBound (o' y) d∧(o' y).ListBound ((o y).comap e) d):
  |D.localSum q A j o-D.localSum q A j o'| ≤ 2*noise n d:=by
 rw [localSum,localSum, ← sum_sub_distrib]
 apply (abs_sum_le_sum_abs ..).trans
 refine le_trans (sum_le_sum ?_) (D.rate_sum_incident hδ j (noise_nonneg n d))
 intro z _
 obtain ⟨e,he⟩:=h z
 rw [pay_equiv q A _ o (fun y => (o y).comap e) e (fun _ _ => rfl)]
 exact pay_diff_obs q A _ _ _ _ d (fun y hy =>
  he y (of_not_not (mt (D.E_eq_top y (j,z)) hy)))
end
variable {κ:Type*} [LinearOrder κ] [Fintype I]
  {g₂:Bip I (Fin 2) Y Z δ} (D:Diagram g₂ X)
  (q:Cut) (A:Arena X Ω n) (o:I×Y → Obs Ω) (k:I×Y ↪ κ)
private lemma spread [Nonempty I] (hδ:δ∈Set.Icc 0 1) (y:I×Y):
  ∑ z, |(fun z => marginal k (pay q A (D.incident z) o)) z y-g₂.f y z*(marginal k (pay q A D.S o)) y| ≤
   3*((∑ z,(fun z => marginal k (pay q A (D.incident z) o)) z y)-2*(marginal k (pay q A D.S o)) y) +
   16*((rate I q.h*g₂.μ y)*δ) +
   6*((rate I q.h*g₂.μ y) * |(∑ z,g₂.f y z)-2|):=by
 have hr:=rate_nonneg (I:=I) q.nonneg
 have hμ:=(g₂.μ_pos y).le
 have h₀:=(subcost_pay q A D.S o).marginal_nonneg k y
 have hm (z):=(subcost_pay q A (D.incident z) o).marginal_nonneg k y
 have h₀':(marginal k (pay q A D.S o)) y≤2*(rate I q.h*g₂.μ y):=by
  apply (increment_pay_le ..).trans
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((D.S_le y).trans
   (mul_le_mul_of_nonneg_left (by linarith only [hδ.2]) hμ)) hr
 have hm0 (z) (hz:g₂.f y z=0):(fun z => marginal k (pay q A (D.incident z) o)) z y=0:=by
  refine le_antisymm ((increment_pay_le ..).trans ?_) (hm z)
  rw [incident,D.codim_E,hz,mul_zero,mul_zero]
 rw [← mul_assoc 16, ← mul_assoc 6]
 exact median_bound (g₂.f y) (fun z => (fun z => marginal k (pay q A (D.incident z) o)) z y) hδ.1 (mul_nonneg hr hμ) h₀ h₀'
  (g₂.f_nonneg y) (g₂.f_le y) hm hm0 (D.keep q A o _ y)
private lemma excess [Nonempty I] (hδ:0≤δ):
  ∑ y,((∑ z,(fun z => marginal k (pay q A (D.incident z) o)) z y)-2*(marginal k (pay q A D.S o)) y)≤4*q.h*δ:=by
 have hm (z):(∑ y,(fun z => marginal k (pay q A (D.incident z) o)) z y)=pay q A (D.incident z) o univ:=
  (subcost_pay ..).sum_marginal k
 rw [sum_sub_distrib,sum_comm, ← mul_sum,(subcost_pay ..).sum_marginal]
 simp only [hm]
 rw [Fintype.sum_prod_type,Fin.sum_univ_two]
 linarith only [D.sum_incident_pay_le q A hδ 0 o,D.sum_incident_pay_le q A hδ 1 o]
omit [Fintype I] in
private lemma outgoing_total (i:I):
  ∑ y,(g₂.μ (i,y) * |(∑ z,g₂.f (i,y) z)-2|)≤2*δ:=by
 rw [two_mul]
 refine le_trans ?_ (add_le_add (g₂.outgoing i 0) (g₂.outgoing i 1))
 rw [← sum_add_distrib]
 refine sum_le_sum (fun y _ => ?_)
 rw [← mul_add,Fintype.sum_prod_type,Fin.sum_univ_two,
  show (2:ℝ)=1+1 by norm_num,add_sub_add_comm]
 exact mul_le_mul_of_nonneg_left (abs_add_le ..) (g₂.μ_pos _).le
variable [Nonempty I]
lemma distribution (hδ:δ∈Set.Icc 0 1):
  ∑ y, ∑ z, |(fun z => marginal k (pay q A (D.incident z) o)) z y-g₂.f y z*(marginal k (pay q A D.S o)) y| ≤ 40*q.h*δ:=by
 apply (sum_le_sum (fun y _ => D.spread q A o k hδ y)).trans
 have h₁:=D.excess q A o k hδ.1
 have h₂:(∑ y,rate I q.h*g₂.μ y*δ)≤q.h*δ:=by
  simp only [mul_assoc]
  rw [← mul_sum]
  exact rate_mul_sum_le q.nonneg (fun i => by rw [← sum_mul,g₂.μ_sum,one_mul])
 have h₃:(∑ y,rate I q.h*g₂.μ y * |(∑ z,g₂.f y z)-2|)≤q.h*(2*δ):=by
  simp only [mul_assoc]
  rw [← mul_sum]
  exact rate_mul_sum_le q.nonneg outgoing_total
 rw [sum_add_distrib,sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
 linarith only [h₁,h₂,h₃]
lemma distribution_first (hδ:δ∈Set.Icc 0 1):
  ∑ y, ∑ z, |(fun z => marginal k (pay q A (D.incident z) o)) (0,z) y-g₂.f y (0,z)*(marginal k (pay q A D.S o)) y| ≤ 40*q.h*δ:=by
 refine le_trans (sum_le_sum ?_) (D.distribution q A o k hδ)
 intro y _
 rw [Fintype.sum_prod_type,Fin.sum_univ_two]
 exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))
end BSD.P7.Diagram
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.P7.Transport
open Cube Filter Topology
universe u
private def err (p:Plan) (n:ℕ):=2*noise (p.score n) (p.cap n)
variable (p:Plan)
private lemma err_nonneg (n:ℕ):0≤err p n:=
 mul_nonneg (by norm_num) (noise_nonneg ..)
private lemma err_tendsto:Tendsto (err p) atTop (𝓝 0):=by
 unfold err noise
 simp only [div_right_comm _ (Real.log 2)]
 have c:Tendsto (fun n => Real.log (p.cap n)/p.score n) atTop (𝓝 0):=by
  have:=p.cap_small.mul_const (Real.log p.q)
  simpa only [mul_comm (Real.log _) (p.score _), ← div_div,zero_mul,
   div_mul_cancel₀ _ p.log_pos.ne'] using this
 simpa using ((c.div_const (Real.log 2)).sqrt.const_mul 2).const_mul 2
variable {d:Type} [Fintype d] (e:Arch p.E ≃L[ℝ] (d → ℝ))
private def grid (n:ℕ):Grid (Arch p.E) d:=⟨e, ⌈p.score n⌉₊, Nat.ceil_pos.mpr (p.score_pos n)⟩
private lemma deficit:Tendsto (fun n => (grid p e n).deficit) atTop (𝓝 0):=by
 unfold Grid.deficit
 exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => by
  dsimp [grid]
  linarith [p.score_pos n,Nat.le_ceil (p.score n)]) p.score_tendsto)
private def movement (h:ℝ) (n:ℕ):=
 (40*h*p.farErr n)*((grid p e n).lip*p.vel n)
private lemma movement_tendsto (h:ℝ):Tendsto (movement p e h) atTop (𝓝 0):=by
 have hf:Tendsto (fun n => (⌈p.score n⌉₊ : ℝ)/(p.score n*p.B n)) atTop (𝓝 0):=by
  apply squeeze_zero (fun n => by have:=p.score_pos n; have:=p.B_pos n; positivity) _
   (p.B_tendsto.const_div_atTop 2)
  intro n
  rw [← div_div]
  gcongr
  · exact (p.B_pos n).le
  · exact (div_le_iff₀ (p.score_pos n)).mpr (by
     linarith [p.score_ge n,Nat.ceil_lt_add_one (p.score_pos n).le])
 let k:=(40*h*Fintype.card d*4 * ‖e.toContinuousLinearMap‖)
 rw [← mul_zero k]
 apply (hf.const_mul k).congr
 intro n
 simp only [movement,Grid.lip,grid,k]
 rw [div_eq_mul_inv, ← p.farErr_vel]
 ring
private def bound (h:ℝ) (n:ℕ):=
 p.u*(2*(2*h*(grid p e n).deficit+err p n)+movement p e h n)
private lemma far [Nonempty d] (n:ℕ) (h ε:ℝ)
  (good:p.Good n) (he : ‖e.symm.toContinuousLinearMap‖ ≤ p.B n)
  (hf:p.farErr n≤1) (hb:bound p e h n≤ε):
  TransportBound.{u} p n h ε:=by
 intro Y Z _ _ X _ _ _ S g G D A t ht
 let q:Cut:=⟨h,t,ht⟩
 have compat:Shift.Compatible p n g (act q A D.S)
   (fun z => act q A (D.incident (0,z))) (40*h*p.farErr n) (err p n):=
  ⟨fun z => D.pay_incident_inv q A (0,z),
   fun o k => D.distribution_first q A o k ⟨(p.farErr_pos n).le,hf⟩,
   fun o o' => D.cost_close q A hf o o' (p.cap n)⟩
 have hd:0≤40*h*p.farErr n:=
  mul_nonneg (mul_nonneg (by norm_num) q.nonneg) (p.farErr_pos n).le
 change |cost q.h q.t (A.bySide q.h _ _)-cost q.h q.t (A.bySide q.h _ _)| ≤ ε
 rw [← pay_univ, ← pay_univ]
 apply (Shift.transport (grid p e n) G compat good he hd (err_nonneg p n)).trans
 refine le_trans ?_ hb
 unfold bound movement
 have:0≤(grid p e n).deficit:=by unfold Grid.deficit; positivity
 gcongr
 exact D.budget_source q A hf
private lemma far_eventually [Nonempty d] (e:Arch p.E ≃L[ℝ] (d → ℝ))
  (h ε:ℝ) (hε:0<ε):
  ∀ᶠ n in atTop,TransportBound.{u} p n h ε:=by
 have hb:Tendsto (bound p e h) atTop (𝓝 0):=by
  unfold bound
  simpa only [mul_zero,add_zero] using
   (((((deficit p e).const_mul (2*h)).add (err_tendsto p)).const_mul 2).add
    (movement_tendsto p e h)).const_mul (p.u:ℝ)
 filter_upwards [p.eventually_good,
  p.B_tendsto.eventually (eventually_ge_atTop ‖e.symm.toContinuousLinearMap‖),
  p.farErr_tendsto.eventually (ge_mem_nhds one_pos),
  hb.eventually (ge_mem_nhds hε)] with n good he hf heps
 exact far p e n h ε good he hf heps
lemma result (h ε:ℝ) (_:0<h) (hε:0<ε):
  ∀ᶠ n in atTop,TransportBound.{u} p n h ε:=by
 have:NeZero (deg p.E):=⟨Module.finrank_pos.ne'⟩
 exact far_eventually p (Arch.coords _) h ε hε
private lemma near (n:ℕ) (h ε:ℝ) (good:p.Good n)
  (hf:p.nearErr n≤1) (hb:2*h*p.nearErr n+2*err p n≤ε):
  ShearBound.{u} p n h ε:=by
 intro Y Z _ _ X _ _ _ S g G D A t ht
 let q:Cut:=⟨h,t,ht⟩
 have hδ:=(p.nearErr_pos n).le
 constructor
 · change |cost q.h q.t (A.bySide q.h _ _)-cost q.h q.t (A.bySide q.h _ _)| ≤ ε
   rw [← pay_univ, ← pay_univ]
   apply (D.cost_close q A hf _ _ _ (fun y => (close_reference good S y).fst)).trans
   change err p n≤ε
   have:0≤h:=q.nonneg
   linarith only [hb,mul_nonneg this hδ,err_nonneg p n]
 let o (f:Fin p.N×Y → Obs (p.Active n)) (y):Obs (p.Strings n):=(f y).fst
 have h₁ : |D.localSum q A 0 (o S.reference)-D.localSum q A 0 (o G.spare)| ≤ err p n:=
  D.cost_close_local q A hf 0 _ _ _
   (fun z => ⟨(Shear.perm G z).prodCongr (Equiv.refl _),
    fun y hy => (Shear.close G z y good hy).fst⟩)
 have h₂ : |D.localSum q A 0 (o G.spare)-D.localSum q A 0 (o G.ideal)| ≤ err p n:=
  D.cost_close_local q A hf 0 _ _ _ (fun _ => ⟨Equiv.refl _,fun y _ => (close_ideal G y).fst⟩)
 have hr:=D.edge_local q A hδ 0 (o S.reference)
 have hi:=D.edge_local q A hδ 0 (o G.ideal)
 change |A.edgeCost q.h q.t D 0 (o S.reference)-A.edgeCost q.h q.t D 0 (o G.ideal)| ≤ ε
 change 2*q.h*p.nearErr n+2*err p n≤ε at hb
 rw [abs_le] at h₁ h₂ ⊢
 constructor <;> linarith only [h₁,h₂,hr,hi,hb]
lemma shear_result (h ε:ℝ) (_:0<h) (hε:0<ε):
  ∀ᶠ n in atTop,ShearBound.{u} p n h ε:=by
 have hb:Tendsto (fun n => 2*h*p.nearErr n+2*err p n) atTop (𝓝 0):=by
  simpa using (p.nearErr_tendsto.const_mul (2*h)).add ((err_tendsto p).const_mul 2)
 filter_upwards [p.eventually_good,p.nearErr_tendsto.eventually (ge_mem_nhds one_pos),
  hb.eventually (ge_mem_nhds hε)] with n good hf he
 exact near p n h ε good hf he
end CurveBSD.BSD.P7.Transport
end
end
section
open Filter
namespace CurveBSD.BSD.P7
open Filter
universe u
lemma transport (p:Plan) (h ε:ℝ) (hh:0<h) (hε:0<ε):
  ∀ᶠ n in atTop,TransportBound.{u} p n h ε:=by
 exact Transport.result p h ε hh hε
lemma shear_transport (p:Plan) (h ε:ℝ) (hh:0<h) (hε:0<ε):
  ∀ᶠ n in atTop,ShearBound.{u} p n h ε:=by
 exact Transport.shear_result p h ε hh hε
end CurveBSD.BSD.P7
end
