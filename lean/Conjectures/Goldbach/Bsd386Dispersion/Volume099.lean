import Conjectures.Goldbach.Bsd386Dispersion.Volume093
import Conjectures.Goldbach.Bsd386Dispersion.Volume094
import Conjectures.Goldbach.Bsd386Dispersion.Volume095
import Conjectures.Goldbach.Bsd386Dispersion.Volume096
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Measure.Prokhorov
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.P2.Tape
open SharedCat H
variable {A:Arith} {F:Level} {X Y Z:A.C}
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good] [T.Detection]
private lemma near_knot (P:T.Shuttle F (T.obj 1 ⊗ X)) (k:Knot F X) (D:Finset TimeAxis)
  {ε:ℝ} (h:0<ε):
  ∃ Q:T.Shuttle F (T.obj 1 ⊗ X), ∀ y∈D,
   DNear (Q.thread y) (P.thread y⊓(Subobject.tensor ⊤ (k.place y))) ε:=by
 have hm : 0 < P2.H.mass k.Y + 1 := add_pos_of_nonneg_of_pos (mass_nonneg _) one_pos
 obtain ⟨R,_,hr⟩:=T.amphitheater k.v k.pos D (div_pos h hm)
 refine ⟨P.splice (_ ◁ k.f) ((R.amplify k.Y).adjust (β_ _ _)), ?_⟩
 intro y hy
 rw [Shuttle.thread_splice]
 have e:=amplify_near (hr y hy) k.Y (β_ _ _)
 rw [down_amplify k.Y] at e
 rw [Knot.place,Subobject.top_tensor,Subobject.fmap_pull, ← Subobject.top_tensor]
 refine ((e.pull _).inf_left _).weaken ?_
 rw [← mul_div_assoc,div_le_iff₀ hm]
 linarith only [h]
private lemma near (P:T.Shuttle F X) (K:Finset (Knot F X)) (D:Finset TimeAxis)
  {ε:ℝ} (h:0<ε):
  ∃ Q:T.Shuttle F (T.obj 1 ⊗ X), ∀ y∈D,
   DNear (Q.thread y) ((Subobject.tensor ⊤ (patch K y⊓P.thread y))) ε:=by
 classical
 induction K using Finset.induction generalizing ε with
 | empty =>
   refine ⟨P.amplify _,fun y _ => ?_⟩
   rw [Shuttle.thread_amplify,patch_empty,top_inf_eq]
   exact (DNear.refl _).weaken h.le
 | insert k K _ ih =>
   obtain ⟨R,r⟩:=ih (half_pos h)
   obtain ⟨Q,q⟩:=near_knot R k D (half_pos h)
   refine ⟨Q,fun y hy => ?_⟩
   rw [patch_insert,inf_assoc,inf_comm,Subobject.top_tensor,Subobject.fmap_inf,
    ← Subobject.top_tensor, ← Subobject.top_tensor]
   exact ((q y hy).trans ((r y hy).inf_right _)).weaken (add_halves ε).le
variable [Neutral X]
omit [T.Detection] in
private lemma lift_patch (P:T.Shuttle F X) (hp:liftCut P.web=⊤)
  (K:Finset (Knot F X)) (y:TimeAxis):
  liftCut (patch K y⊓P.thread y)=⊤:=by
 rw [liftCut_inf,liftCut_patch,Shuttle.lift_thread,hp,tr_top,inf_idem]
lemma orbit_tone (P:T.Shuttle F X) (hp:liftCut P.web=⊤)
  (K:Finset (Knot F X)) (t:ℝ):
  T.Orbit F ((tone (patch K 1⊓P.thread 1)).level t)
   (fun y => (tone (patch K y⊓P.thread y)).level (y.R*t)):=by
 classical
 have hm : 0 < P2.H.mass (T.obj 1) := by simp [T.mass_obj]
 have lv (y a):cylR (T.obj 1) ((tone (patch K y⊓P.thread y)).level a) =
   (tone ((Subobject.tensor ⊤ (patch K y⊓P.thread y)))).level a:=by
  have:=tensorSlope_good A
  rw [tone_tensor (liftCut_top _) (lift_patch P hp K y),tone_top,pitch_neutral,
   Score.zero_boxtimes,Score.level_rightCy]
  rfl
 refine Orbit.uncyl ?_ hm
 simp_rw [lv]
 refine orbit_of_shuttle (fun y => (Subobject.tensor ⊤ (patch K y⊓P.thread y))) ?_ ?_ t
 · intro y
   rw [liftCut_tensor,liftCut_top,lift_patch P hp,tensorCut_top_top]
 · intro y r hr
   obtain ⟨Q,q⟩:=near P K {1,y} hr
   exact ⟨Q,by simpa using q 1 (by simp),q y (by simp)⟩
lemma dgap_wind (P:T.Shuttle F X) (hp:liftCut P.web=⊤)
  (v:Place F) {s:ℝ} (hs:0<s) (y:TimeAxis):
  dgap (P.thread y) ((wind A F v s y).down X) =
   y.R*dgap P.web ((A.shiftAt F v s).down X):=by
 let k:Knot F X:=⟨X,inferInstance,𝟙 _,v,s,hs⟩
 let K:Finset (Knot F X):={k}
 have t:=subdeg_of_orbit _ (lift_patch P hp K) (orbit_tone P hp K) y
 have eq (z):patch K z=(wind A F v s z).down X:=by simp [patch,K,k,Knot.place]
 rw [eq,eq,wind_one,Shuttle.thread_one] at t
 rw [dgap_eq,inf_comm,t,P.subdeg_thread, ← mul_sub,inf_comm,dgap_eq]
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology
namespace BSD.P2.Edges.Opp.Boost
open CurveBSD.BSD.P2.H hiding Cut
open SharedCat
open BSD.H.Bundles ALimit
universe v
variable {A:Arith.{v}} {m:Scale} {U V W:Glass A}
namespace Pad
private lemma propagate {d} {x y z:Cut U} (h:UpperPart d y z)
  {Y:A.C} (s:SlopesGE Y (-d)) (f:Y ⟶ U.obj) [Mono f]
  (e:liftCut (imageSubobject f)=pr x) (le:y≤x):z≤x:=by
 have lo:Subobject.mk f≤Subobject.mk (sat (pr y)).arrow:=by
  rw [Subobject.mk_arrow, ← imageSubobject_mono,(saturated_sat _).le_iff,e,
   h.lo.primal.liftCut_sat]
  exact le
 let f':=Subobject.ofMkLEMk _ _ lo
 have zero:f' ≫ (sat (pr z)).gradeπ (sat (pr y))=0:=
  s.hom_eq_zero h.slopes (f' ≫ (sat (pr z)).gradeπ (sat (pr y)))
 change pr x≤pr z
 rw [← e, ← h.hi.primal.liftCut_sat, ← (saturated_sat _).le_iff,
  ← Subobject.kernel_proj (sat (pr z)),Subobject.image_le_kernel_iff,← Subobject.ofMkLEMk_comp lo,
  Category.assoc,← Subobject.gradeπ_gradeι,← Category.assoc,zero,zero_comp]
variable (P:Pad A m) (S:Frame m W)
private lemma part [TensorSlope A] (n:ℕ) {x:Cut W} {d} (hx:Ceiling d x):
  ∃ (Y:A.C) (f:Y ⟶ (P.piece S n).obj),Mono f∧SlopesGE Y (-d) ∧
   pushCut f ⊤=pr (P.sample S n x):=by
 let g:=(sat (pr x)).arrow ≫ proj S n
 have hy:SlopesGE (image g) (-d):=
  ((ceiling_sat hx.rat).mp hx).of_epi (factorThruImage g)
 have hit:pushCut (image.ι g) ⊤=pr (sift S n x):=by
  rw [pushCut,Subobject.push_top,← liftCut_image,imageSubobject_mono]
  change liftCut (imageSubobject ((sat (pr x)).arrow ≫ proj S n))=_
  rw [Subobject.image_comp,imageSubobject_mono,Subobject.mk_arrow,liftCut_push,
   hx.rat.primal.liftCut_sat]
  rfl
 have:=Bundle.of_mono (image.ι g) inferInstance
 have eq:pushCut (image.ι g ▷ (P.band n).obj) ⊤ =
   (BSD.P2.H.tensorCut (pr (sift S n x)) ((⊤:H.Cut (P.band n).obj))):=by
  rw [← tensorCut_top_top,pushCut_whiskerRight,hit]
 refine ⟨_,image.ι g ▷ (P.band n).obj,
  inferInstanceAs (Mono (image.ι g ▷ (P.band n).obj)), ?_,eq⟩
 simpa only [add_zero] using hy.tensor (semistable_zero (P.band n).obj).ge
lemma ceiling [FrameCompat A] (r:Stock A) (x:Series W) {d y z}
  (hx : ∀ n,Ceiling d (x n)) (h:UpperPart d y z)
  (le:y≤P.keep S r x):z≤P.keep S r x:=by
 have:=FrameCompat.tensorSlope A
 choose Y f monoF slope hit using fun n => P.part S n (hx n)
 have hi (n):SlopesLE (Y n) 0:=(semistable_zero _).le.of_mono (f n)
 let F:Batch A:={
  rep i:=Y i.down
  bundle _:=Bundle.of_mono (f _) inferInstance
  bound:=(P.batch S).bound.imp fun _ hb => hb.mono
   (fun i hi => (mass_le_of_mono (f i.down)).trans hi)
  h0 := .of_zero (-0) (tendsto_const_nhds.congr fun _ => (hi _).H0_zero.symm)
  h1 := .of_zero _ (tendsto_const_nhds.congr fun _ => (slope _).H1_zero.symm)
 }
 let w:F ⟶ P.batch S:=⟨fun i => f i.down⟩
 have s:SlopesGE (r.F.obj F) (-d):=
  tendsto_nhds_unique (r.tendsto_H1 F _)
   (tendsto_const_nhds.congr fun _ => (slope _).H1_zero.symm)
 have:=r.mono_map w (.of_forall fun _ => monoF _)
 have eq:pushCut (r.F.map w) ⊤=pr (P.keep S r x):=by
  rw [← r.cut_top, ← r.cut_pushCut]
  exact r.cut_congr _ (.of_forall fun _ => hit _)
 exact propagate h s (r.F.map w) (by rwa [liftCut_image, ← Subobject.push_top]) le
private abbrev passive (k:Series V) (n:ℕ):A.C:=
 (sat (pr (k n)):A.C) ⊗ (P.band n).obj
private lemma cold_part (k:Series V) (n:ℕ) (h:Ratl (k n)):
  P2.H.mass (P.passive k n)=cod (k n)/m n ∧
  H0 (P.passive k n) 0=0∧H1 (P.passive k n) 0=cost (k n)/m n:=by
 have hi:=(semistable_zero _).le.of_mono ((sat (pr (k n))).arrow ▷ (P.band n).obj)
 unfold SlopesLE at hi
 rw [neg_zero] at hi
 unfold passive
 refine ⟨?_,hi,?_⟩
 · rw [mass_tensor,mass_eq,h.primal.mass_sat,cod_pr,div_eq_mul_inv]
 · rw [H1,hi,chi,zero_mul,add_zero,deg_tensor,mass_eq,
    deg_eq_zero (P.band n).obj,mul_zero,zero_add,div_eq_mul_inv,
    zero_sub, ← neg_mul]
   rfl
private def attach (f:Drop W ((pair U V))) (k:Series V) (n:ℕ):
  U.obj ⊗ P.passive k n ⟶ (P.piece S n).obj:=
 (α_ _ _ _).inv ≫
  ((U.obj ◁ (sat (pr (k n))).arrow) ≫ f.emb ≫ proj S n) ▷ (P.band n).obj
private lemma attach_hit (f:Drop W ((pair U V))) (k:Series V) (n:ℕ)
  (h:Ratl (k n)) (x:Cut U):
  pushCut (P.attach S f k n) ((BSD.P2.H.tensorCut (pr x) ⊤))=pr (P.sample S n (pre f ((plus x (k n))))):=by
 have e:pushCut (sat (pr (k n))).arrow ⊤=pr (k n):=by
  rw [pushCut,Subobject.push_top,← liftCut_image,imageSubobject_mono,Subobject.mk_arrow,
   h.primal.liftCut_sat]
 unfold attach passive piece pair
 rw [← tensorCut_top_top,pushCut_comp,pushCut_associator_inv,pushCut_whiskerRight,
  pushCut_comp,pushCut_whiskerLeft,e,pushCut_comp]
 rfl
private lemma full_rank {W V:Glass A} (q:V.obj ⟶ W.obj)
  (h:size (pushCut q ⊤)=dim V):Mono q:=by
 rw [size_pushCut,size_top,top_inf_eq,pullCut,Subobject.pull_bot,dim_mass] at h
 change P2.H.mass _-_=_ at h
 rwa [sub_eq_self,size_eq_zero,Subobject.kernel_eq_bot_iff,mono_generic_iff] at h
lemma cover [FrameCompat A] (r:Stock A) (f:Drop W ((pair U V))) (k:Series V)
  (cheap:Cheap m k)
  (unit:m.Goes (fun n => cod (k n)) 1)
  (fill:cod (P.keep S r (fun n => pre f ((plus ⊥ (k n)))))=dim U):
  ∃ B:Amp U r.arith, ∃ d:Drop (P.box S r) B.room,
   ∀ x,pre d (B.view x)=P.keep S r (fun n => pre f ((plus x (k n)))):=by
 have c n:=P.cold_part k n (cheap.rat n)
 let Y (i:Idx.{v}):=P.passive k i.down
 have hm:Tendsto (fun i => P2.H.mass (Y i)) uf (𝓝 1):=
  tendsto_uf.mpr (unit.lim.congr fun n => (c n).1.symm)
 have h0:Tendsto (fun i => H0 (Y i) 0) uf (𝓝 0):=
  tendsto_const_nhds.congr fun i => (c i.down).2.1.symm
 have h1:Tendsto (fun i => H1 (Y i) 0) uf (𝓝 0):=
  tendsto_uf.mpr (cheap.cheap.lim.congr fun n => (c n).2.2.symm)
 let K:Cooler r:={
  cold:=⟨Y,fun i => by unfold Y passive; infer_instance,
   ⟨2,hm.eventually (ge_mem_nhds one_lt_two)⟩, .of_zero _ h0, .of_zero _ h1⟩
  cool:=r.neutral_of_tendsto _ h0 h1
  unit:=tendsto_nhds_unique (r.tendsto_mass _) hm
 }
 let g:K.fam U.obj ⟶ P.batch S:=⟨fun i => P.attach S f k i.down⟩
 let B:=K.amp U
 let q:B.room.obj ⟶ (P.box S r).obj:=r.F.map g
 have eq (x):pushCut q (pr (B.view x))=pr (P.keep S r (fun n => pre f ((plus x (k n))))):=
  (r.cut_pushCut g (fun i => (BSD.P2.H.tensorCut (pr x) ⊤))).symm.trans
   (r.cut_congr _ (.of_forall fun i => P.attach_hit S f k _ (cheap.rat _) x))
 have qm:Mono q:=by
  apply full_rank q
  rw [show ⊤=pr (B.view ⊥) by rw [B.full]; rfl,eq, ← cod_pr,fill]
  simpa [B.full] using (B.view.cod_eq ⊥).symm
 exact ⟨B,⟨q⟩,eq⟩
end Pad
structure Sizes (A:Arith) where
 glass (a:ℝ) (h:0<a):Glass A
 size (a h):P2.H.mass (glass a h).obj=a
def Sizes.pad (w:Sizes A):(m:Scale) → Pad A m
 | .atom f h => ⟨fun n => w.glass _ (inv_pos.mpr (h n)),fun _ => w.size ..⟩
 | .pair m k => ⟨fun n => (pair ((w.pad m).band n) ((w.pad k).band n)),fun n =>
    (mass_tensor ((w.pad m).band n).obj _).trans
     (by rw [Pad.mass_eq,Pad.mass_eq,← mul_inv];rfl)⟩
lemma gigs [FrameCompat A] (w:Sizes A):Nonempty (Gigs A):=by
 obtain ⟨r⟩:Nonempty (Stock A):=exists_receipt ..
 exact ⟨{
  limit:=r.arith
  carrier S:=(w.pad _).box S r
  res S:=(w.pad _).keep S r
  res_bot S:=(w.pad _).bot S r
  res_top S:=(w.pad _).top S r
  res_inf S:=(w.pad _).inf S r
  size_res S:=(w.pad _).size_go S r
  cost_res S:=(w.pad _).bill S r
  ceiling_res S x:=(w.pad _).ceiling S r x
  realize_drop f:=(w.pad _).drop _ r _ f
  cover S:=(w.pad _).cover S r
 }⟩
end BSD.P2.Edges.Opp.Boost
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology MeasureTheory
namespace BSD.P2.Edges.Opp.Stage
open SharedCat Film
namespace Grid
def dy (n:ℕ):Mesh where
 d:=(1/2:ℝ)^(n+1)
 pos:=by positivity
 le:=by
  have h:(1/2:ℝ)^n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  rw [pow_succ]
  linarith only [h]
lemma lim:Tendsto (fun n => (dy n).d) atTop (𝓝 0):=
 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num:(1/2:ℝ)<1)).comp
  (tendsto_add_atTop_nat 1)
variable {F:Level} {n m:ℕ} {z z':TimeAxis}
lemma coarsen (h : n ≤ m)
  (e:(dy m).index F z=(dy m).index F z'):
  (dy n).index F z=(dy n).index F z':=by
 induction m,h using Nat.le_induction with
 | base => exact e
 | succ m _ ih =>
   apply ih
   have q:(dy m).d=(dy (m+1)).d*(↑(2:ℕ):ℝ):=by
    simp only [dy,Nat.cast_ofNat]
    rw [pow_succ _ (m+1)]
    ring
   rw [Mesh.index,Mesh.index,Prod.mk.injEq] at e ⊢
   rw [q, ← div_div, ← div_div]
   simp only [Int.floor_div_natCast,e.1,e.2,true_and]
variable {p:Profile}
lemma inner_lower (hp:p.Basic) (A:Step F (dy n)) (ha:A.prof≤p)
  (h : n ≤ m) : A.prof ≤ (hp.inner F (dy m)).prof := by
 intro z
 rw [Step.prof_apply (hp.inner ..)]
 refine le_csInf (Stripe.nonempty_set _ |>.image p) ?_
 rintro _ ⟨y,hy,rfl⟩
 exact le_trans (le_of_eq (by
  rw [A.prof_apply z,A.prof_apply y,coarsen h (((dy m).index_eq ..).mpr hy)])) (ha y)
lemma mono_inner (hp:p.Basic) (F:Level):Monotone (fun n => (hp.inner F (dy n)).prof):=
 fun _ _ h => inner_lower hp _ (hp.inner_le _ _) h
def sub (A:Step F (dy n)) (j:ℕ):Step F (dy (n+j)):=
 A.prof_basic.inner _ _
lemma prof_sub (A:Step F (dy n)) (j:ℕ):(sub A j).prof=A.prof:=
 le_antisymm (A.prof_basic.inner_le _ _) (inner_lower _ _ le_rfl (Nat.le_add_right ..))
end Grid
namespace Patch
variable {O:H.Arith} {S:Stage O} {m:Mesh} (P:S.Patch)
variable (A:Step S.F m)
def rate (i) (τ:ℝ):=cost (P.grade A τ i)/τ
def charge (i):=liminf (P.rate A i) (𝓝[>] 0)
def density:Profile:=
 ∑ i∈A.supp,(m.stripe i).packet (P.charge A i/(m.stripe i).κ)
def Often (k:Profile) (C:ℝ):=
 ∃ᶠ τ in 𝓝[>] (0:ℝ),cost (P.J (τ•k))/τ≤C
variable {k:Profile} {C:ℝ} [S.Laws] [S.Local]
lemma rate_nn (i) {τ} (h:0<τ):0≤P.rate A i τ:=
 div_nonneg (P.grade_rat _ h.le _).nonneg h.le
namespace Often
variable {P A} (h:P.Often k C) (ha:A.prof≤k)
include h ha
lemma rates : ∃ᶠ τ in 𝓝[>] (0:ℝ), ∑ i∈A.supp,P.rate A i τ≤C:=by
 unfold Often at h
 refine (h.and_eventually self_mem_nhdsWithin).mono ?_
 rintro τ ⟨b,(ht:0<τ)⟩
 simp only [rate,← Finset.sum_div]
 exact (div_le_div_of_nonneg_right (P.graded_cost _ ht.le ha) ht.le).trans b
lemma cob {i} (hi:i∈A.supp):IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) (P.rate A i):=by
 refine ⟨C,fun x (hx : ∀ᶠ τ in 𝓝[>] 0,x≤P.rate A i τ) => ?_⟩
 obtain ⟨τ,b,l,ht⟩:=((h.rates ha).and_eventually (hx.and self_mem_nhdsWithin)).exists
 exact (l.trans (Finset.single_le_sum (fun j _ => P.rate_nn A j ht) hi)).trans b
lemma nonneg:0≤P.density A:=by
 refine Finset.sum_nonneg (fun i hi => Stripe.packet_nonneg _ (div_nonneg ?_ (Stripe.κ_pos _).le))
 exact le_liminf_of_le (h.cob ha hi)
  (Eventually.mono self_mem_nhdsWithin fun τ => P.rate_nn A i)
lemma integral:(P.density A).mu≤C:=by
 have t (i):Tendsto (fun ε => P.charge A i-ε) (𝓝[>] 0) (𝓝 (P.charge A i)):=by
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi 0)
   (tendsto_id (α:=ℝ) (x:=𝓝 0))).const_sub (P.charge A i)
 simp only [density,Profile.mu_sum,Stripe.mu_packet,div_mul_cancel₀ _ (Stripe.κ_pos _).ne']
 refine le_of_tendsto (tendsto_finsetSum _ (fun i _ => t i)) ?_
 filter_upwards [self_mem_nhdsWithin] with ε he
 have lo : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ i∈A.supp,P.charge A i-ε<P.rate A i τ:=
  A.supp.eventually_all.mpr (fun i _ => eventually_lt_of_lt_liminf (sub_lt_self _ he)
   ⟨0,show ∀ᶠ τ in 𝓝[>] 0,0≤P.rate A i τ from
    Eventually.mono self_mem_nhdsWithin fun _ => P.rate_nn A i⟩)
 obtain ⟨τ,b,l⟩:=((h.rates ha).and_eventually lo).exists
 exact (Finset.sum_le_sum (fun i hi => (l i hi).le)).trans b
end Often
variable {z:TimeAxis} {a:ℝ}
omit [S.Laws] [S.Local] in
lemma at_cell (ha:0<a) (e:A.prof z=a):
  let i:=m.index S.F z
  i∈A.supp∧P.density A z=P.charge A i/(m.stripe i).κ:=by
 intro i
 have hi:i∈A.supp:=(A.mem_supp i).mpr (by simpa [← e,A.prof_apply] using ha)
 have hz:=m.mem_stripe S.F z
 refine ⟨hi,?_⟩
 rw [density,Profile.sum_apply,Finset.sum_eq_single_of_mem i hi,Stripe.packet_of_mem _ hz]
 exact fun j _ h => Stripe.packet_of_notMem _ (Set.disjoint_right.mp (m.disjoint h) hz) _
omit [S.Laws] [S.Local] in
private lemma p_le {F:Level} (I:Stripe F) {τ a:ℝ} (h:0<τ*a):
  (I.box h).pulse F I.g≤τ•I.packet a:=by
 rw [Stripe.packet,smul_smul]
 change _≤I.packet _
 intro z
 rw [FreqBox.pulse_apply]
 split
 · next hz =>
    exact (I.packet_of_mem (z:=z) ((I.mem_set _).mpr
     ⟨⟨hz.1.1.le,hz.1.2⟩,hz.2⟩) _).ge
 · exact I.packet_nonneg h.le z
lemma Often.ping {P:S.Patch} {A:Step S.F m} (h:P.Often k C) (ha:A.prof≤k)
  (pos:0<a) (e:A.prof z=a)
  {r:ℝ} (low:P.density A z<a*r):
  ∃ B:FreqBox, ∃ Y:Cut P.Room,let l:=B.pulse S.F (S.F.res z.g)
   dist B.x z.t ≤ m.d ∧ B.len = m.d ∧ B.h/B.len ≤ m.d ∧
   P.J l ≤ Y ∧ dirDist Y (P.J l) / l.mu ≤ m.d ∧ Ratl Y ∧ cost Y / l.mu ≤ r := by
 let i:=m.index S.F z
 let I:=m.stripe i
 let b:=a*I.κ
 have pb:0<b:=mul_pos pos I.κ_pos
 obtain ⟨hi,eq⟩:=P.at_cell A pos e
 have fr : ∃ᶠ τ in 𝓝[>] (0:ℝ),P.rate A i τ<r*b:=by
  rw [eq,div_lt_iff₀ I.κ_pos] at low
  apply frequently_lt_of_liminf_lt (h.cob ha hi)
  rw [show r*b=a*r*I.κ by unfold b; ring]
  exact low
 obtain ⟨τ,t,(ht:0<τ),thin,lack⟩:=(fr.and_eventually
  (Eventually.and self_mem_nhdsWithin
   (Eventually.and (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos (mul_pos m.pos m.pos) pos)))
    ((P.deficit_lim A hi).eventually (ge_mem_nhds (mul_pos m.pos pb)))))).exists
 let B:=I.box (mul_pos ht pos)
 let l:=B.pulse S.F (S.F.res z.g)
 have hl:0≤l:=FreqBox.pulse_nonneg _ _ _
 have val:A.h i=a:=(A.prof_apply z).symm.trans e
 have le:l≤τ•A.tile i:=by
  rw [Step.tile,val]
  exact p_le I _
 have mass:l.mu=τ*b:=by
  simp only [l,B,FreqBox.mu_pulse,Stripe.box_μ,b,Stripe.κ]
  ring
 have jl:P.J l=P.J (τ•A.tile i):=by
  have hn:=hl.trans le
  refine congrArg (· ⊓ _) (S.tri_congr_slot _ _ hl hn (cod_eq_of_le (S.slot_mono _ hl le) ?_))
  rw [S.cod_slot _ hl,S.cod_slot _ hn,mass,Profile.mu_smul,Step.tile,val,Stripe.mu_packet]
 have len:B.len=m.d:=m.stripe_len _
 refine ⟨B,P.grade A τ i, ?_,len,?_,jl.symm ▸ P.in_grade A τ i, ?_,P.grade_rat A ht.le i,?_⟩
 · have hh:B.x≤z.t∧z.t<B.y:=(m.mem_stripe S.F z).1
   rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hh.1),neg_sub,← len]
   exact sub_le_sub hh.2.le le_rfl
 · rw [len,div_le_iff₀ m.pos]
   exact (le_div_iff₀ pos).mp thin
 · rw [mass,jl,← div_div]
   exact (div_le_iff₀ pb).mpr lack
 · rw [mass,← div_div]
   exact (div_le_iff₀ pb).mpr t.le
open CurveBSD.BSD.P2.Edges.Opp.Stage.Grid
lemma Often.pointwise {P:S.Patch} [Gigs O] (h:P.Often k C)
  {n:ℕ} {A:Step S.F (dy n)} (ha:A.prof≤k) {r}
  (hr:r<A.prof z*cost (P.merged z)):
  ∀ᶠ j in atTop,r<P.density (sub A j) z:=by
 have je j:(sub A j).prof≤k:=by rw [prof_sub]; exact ha
 rcases (show 0≤A.prof z from A.prof_nonneg z).eq_or_lt with e|hp
 · rw [← e,zero_mul] at hr
   exact Eventually.of_forall fun j => hr.trans_le (h.nonneg (je j) z)
 by_contra! bad
 obtain ⟨b,lo,hi⟩:=exists_between ((div_lt_iff₀' hp).mpr hr)
 obtain ⟨q,qm,low⟩:=extraction_of_frequently_atTop bad
 choose B Y left len thin contains small rat price using fun j =>
  h.ping (je (q j)) hp (z:=z) (by rw [prof_sub])
   ((low j).trans_lt ((div_lt_iff₀' hp).mp lo))
 have t:Tendsto (fun j => (dy (n+q j)).d) atTop (𝓝 0):=
  Grid.lim.comp (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) qm.tendsto_atTop)
 have needle:ThinBox z.t B:=by
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) left t),
   t.congr (fun j => (len j).symm),squeeze_zero (fun j => ?_) thin t⟩
  exact div_nonneg (B j).pos.le (B j).len_pos.le
 let N:S.Needle z:=⟨B,needle⟩
 refine hi.not_ge (P.lower_pulse N contains ?_ (fun j => ⟨rat j,price j⟩))
 exact squeeze_zero (fun j => div_nonneg (dirDist_nonneg ..) (N.m.pos j).le) small t
end Patch
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
end
section
open Filter
namespace CurveBSD
open Filter Topology MeasureTheory
open scoped ENNReal
namespace BSD.P2.Edges.Opp.Stage
open SharedCat
variable {O:H.Arith} {S:Stage O} {f g k:Profile}
private lemma scheffe (p:TimeAxis → Profile) (hp : ∀ y,0≤p y) (z:TimeAxis)
  (hm:Tendsto (fun y => (p y).mu) (𝓝 z) (𝓝 (p z).mu))
  (ha : ∀ᵐ x,ContinuousAt (fun y => p y x) z):
  Tendsto (fun y => |p y-p z|.mu) (𝓝 z) (𝓝 0):=by
 have hi:Tendsto (fun y => (p y⊓p z).mu) (𝓝 z) (𝓝 (p z).mu):=by
  refine tendsto_integral_filter_of_dominated_convergence (p z)
   (Eventually.of_forall fun _ => (Profile.integrable _).1)
   (Eventually.of_forall fun y => Eventually.of_forall fun x => ?_)
   (p z).integrable ?_
  · rw [Real.norm_of_nonneg ((le_inf (hp y) (hp z)) x)]
    exact min_le_right ..
  · filter_upwards [ha] with x hx
    simpa only [min_self,Profile.inf_apply] using hx.tendsto.min (tendsto_const_nhds (x:=p z x))
 have t:=(hm.add_const (p z).mu).sub (hi.add hi)
 rw [sub_self] at t
 refine t.congr fun y => ?_
 have eq : |p y-p z| = p y+p z-((p y⊓p z)+(p y⊓p z)):=by
  apply Profile.ext; intro z
  simp
  grind
 rw [eq,Profile.mu_sub,Profile.mu_add,Profile.mu_add]
lemma lsc_combine [S.Laws] [S.Tame] (hf:f.Phase S.F) (hg:g.Phase S.F):
  LowerSemicontinuous (fun z => S.E (combine z f g)):=by
 intro z r hr
 have hp y:=phase_combine y hf hg
 refine S.E_lsc (hp z) (Eventually.of_forall hp) (scheffe _ (fun y => (hp y).nonneg)
  z ?_ ?_) ?_ hr
 · simp only [mu_combine]
   exact (show Continuous (fun y:TimeAxis => f.mu+y.R*g.mu) from continuous_const.add (TimeType.continuous_R.mul continuous_const)).tendsto z
 · filter_upwards [(measurePreserving_mul_left volume z).quasiMeasurePreserving.ae
    hg.bv.ae_continuousAt] with x hx
   have h:ContinuousAt (fun y => g (y*x)) z:=ContinuousAt.comp hx
    (continuousAt_id.mul continuousAt_const)
   simp [combine]
   exact continuousAt_const.add (TimeType.continuous_R.continuousAt.mul h)
 · simpa only [nu_combine] using tendsto_const_nhds (x:=f.nu+g.nu)
private lemma fatou {h:TimeAxis → ℝ}
  {p:ℕ → Profile} (hp : ∀ n,0≤p n)
  {C:ℝ} (up : ∀ n,(p n).mu≤C)
  (lo : ∀ᵐ z, ∀ r<h z, ∀ᶠ n in atTop,r<p n z):
  ∫⁻ z,ENNReal.ofReal (h z)≤ENNReal.ofReal C:=by
 refine le_trans ?_ ((lintegral_liminf_le (μ:=volume) (u:=atTop)
  (fun n => (p n).measurable.ennreal_ofReal)).trans ?_)
 · refine lintegral_mono_ae (lo.mono fun z hz => ?_)
   refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto (h z)).mono_left
    (nhdsWithin_le_nhds (s:=Set.Iio (h z)))) ?_
   filter_upwards [self_mem_nhdsWithin] with r hr
   exact le_liminf_of_le (h:=(hz r hr).mono fun _ hi => ENNReal.ofReal_le_ofReal hi.le)
 · refine liminf_le_of_frequently_le (Eventually.of_forall fun n => ?_).frequently
   rw [← ofReal_integral_eq_lintegral_ofReal (p n).integrable (Eventually.of_forall (hp n))]
   exact ENNReal.ofReal_le_ofReal (up n)
variable [S.Laws] [Gigs O] [S.Local] [S.Affine]
namespace Patch
open CurveBSD.BSD.P2.Edges.Opp.Stage.Grid Film
variable (P:S.Patch)
omit [S.Affine] in
private lemma step {n} (A:Step S.F (dy n)) {C} (h:P.Often k C) (ha:A.prof≤k):
  ∫⁻ z,ENNReal.ofReal (A.prof z*cost (P.merged z))≤ENNReal.ofReal C:=by
 have e j:(Grid.sub A j).prof≤k:=by rw [prof_sub]; exact ha
 exact fatou (fun j => h.nonneg (e j)) (fun j => h.integral (e j))
  (Eventually.of_forall fun _ _ => h.pointwise ha)
lemma lower (hk:k.Phase S.F) {C:ℝ}
  (h : ∃ᶠ τ in 𝓝[>] (0:ℝ),cost (P.J (τ•k))/τ≤C):
  Integrable (fun z => k z*S.E (combine z P.f P.g)) ∧
   P.c*(P.x*k.mu+P.y*k.nu) + ∫ z,k z*S.E (combine z P.f P.g)≤C:=by
 let X:=fun z => P.c*(P.x*k z+P.y*(z.R*k z))
 have hx:=k.integrable.const_mul P.x
 have hy:=k.integrable_R.const_mul P.y
 have i:Integrable X:=(hx.add hy).const_mul P.c
 let Y:=fun z => k z*S.E (combine z P.f P.g)
 let Z:=fun z => k z*cost (P.merged z)
 have m (p:Profile):Measurable (fun z => p z*cost (P.merged z)):=by
  simp only [P.cost_merged]
  have mk:=p.measurable
  have my:=(lsc_combine P.hf P.hg).measurable
  exact mk.mul ((measurable_const.mul
   (measurable_const.add (TimeType.measurable_R.mul measurable_const))).add my)
 have nz:0 ≤ᵐ[volume] Z:=
  Eventually.of_forall fun z => mul_nonneg (hk.nonneg z) (P.rat_merged z).nonneg
 have cn:0≤C:=by
  obtain ⟨τ,b,(ht:0<τ)⟩:=(h.and_eventually self_mem_nhdsWithin).exists
  exact (div_nonneg (P.rat_J (smul_nonneg ht.le hk.nonneg)).nonneg ht.le).trans b
 have eq:Z=X+Y:=by
  ext z
  simp only [Z,X,Y,Pi.add_apply,P.cost_merged]; ring
 have le : ∫⁻ z,ENNReal.ofReal (Z z)≤ENNReal.ofReal C:=by
  obtain ⟨p,l,f,u,e⟩:=hk.exists_lower
  let A n:=l.toBasic.inner S.F (dy n)
  have r:p.Rises (fun n => (A n).prof):=l.rises_inner f Grid.lim
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
   (fun n => (m (A n).prof).ennreal_ofReal.aemeasurable) ?_ ?_)
    (fun n => P.step (A n) h ((r.le n).trans u))
  · exact Eventually.of_forall fun z _ _ a => ENNReal.ofReal_le_ofReal
     (mul_le_mul_of_nonneg_right (mono_inner _ _ a z) (P.rat_merged z).nonneg)
  · filter_upwards [e] with z ez
    simp only [Z,← ez]
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((r.lim z).mul_const _)
 have j:Integrable Z:=(lintegral_ofReal_ne_top_iff_integrable (m k).aestronglyMeasurable nz).mp
  (le.trans_lt ENNReal.ofReal_lt_top).ne
 rw [← ofReal_integral_eq_lintegral_ofReal j nz,ENNReal.ofReal_le_ofReal_iff cn] at le
 rw [eq] at j le
 have jy:Integrable Y:=by simpa using j.sub i
 rw [integral_add' i jy] at le
 unfold X at le
 rw [integral_const_mul,integral_add hx hy,integral_const_mul,integral_const_mul] at le
 exact ⟨jy,le⟩
variable {u v:ℝ}
omit [Gigs O] [S.Affine] in
private lemma room (hk:k.Phase S.F) (hu:0<u) (hv:0<v)
  (h:S.E k<u*v) {τ:ℝ} (hτ:0<τ):
  0<cod (S.tri (τ*(k.nu+v)) (τ*(k.mu+u)) (τ•k)):=by
 refine lt_of_lt_of_le ?_ (S.cod_tri_lower (hk.smul hτ.le) ?_ ?_)
 · rw [Profile.nu_smul,Profile.mu_smul,S.E_scale hk hτ.le]
   linear_combination τ^2*h
 · rw [Profile.nu_smul]
   exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv.le) hτ.le
 · rw [Profile.mu_smul]
   exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu.le) hτ.le
lemma bound (hk:k.Phase S.F) (hu:0<u) (hv:0<v)
  (h:S.E k<u*v):
  Integrable (fun z => k z*S.E (combine z P.f P.g)) ∧
   ∫ z,k z*S.E (combine z P.f P.g) ≤
    P.c*(P.x*u+P.y*v)+(k.mu+u)*S.E P.f+(k.nu+v)*S.E P.g:=by
 rw [← add_le_add_iff_left (P.c*(P.x*k.mu+P.y*k.nu))]
 apply P.lower hk
 refine Eventually.frequently ?_
 have t (c:ℝ):Tendsto (fun τ => τ*c) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  nth_rw 3 [← zero_mul c]
  exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const c
 filter_upwards [self_mem_nhdsWithin,
  (t (k.nu+v)).eventually (gt_mem_nhds P.hx),
  (t (k.mu+u)).eventually (gt_mem_nhds P.hy)] with τ (hτ:0<τ) hx hy
 have hd:=mul_pos hτ (add_pos_of_nonneg_of_pos hk.nu_nonneg hv)
 have he:=mul_pos hτ (add_pos_of_nonneg_of_pos hk.mu_nonneg hu)
 rw [div_le_iff₀ hτ]
 linear_combination P.upper (hk.smul hτ.le) hd he hx hy (room hk hu hv h hτ) +
  mul_nonneg P.c_nn (mul_pos hd he).le
end Patch
private lemma bound_BX808aa7b0f30e (hf:f.Phase S.F) (hg:g.Phase S.F) (hk:k.Phase S.F)
  {u v:ℝ} (hu:0<u) (hv:0<v) (h:S.E k<u*v):
  Integrable (fun z => k z*S.E (combine z f g)) ∧
   ∫ z,k z*S.E (combine z f g)≤(k.mu+u)*S.E f+(k.nu+v)*S.E g:=by
 have b {x:ℝ} (hx:0<x):=Patch.bound ⟨f,g,hf,hg,x,x,hx,hx⟩ hk hu hv h
 simp only [Patch.c] at b
 refine ⟨(b one_pos).1,?_⟩
 have t:Tendsto (fun x:ℝ => x) (𝓝[>] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 have t:=(((t.mul_const u).add (t.mul_const v)).const_mul (f.nu+g.nu)).add_const
  ((k.mu+u)*S.E f) |>.add_const ((k.nu+v)*S.E g)
 rw [zero_mul,zero_mul,zero_add,mul_zero,zero_add] at t
 exact ge_of_tendsto t (Eventually.mono self_mem_nhdsWithin fun _ h => (b h).2)
private lemma optimize {a b c r:ℝ} (ha:0≤a) (hb:0≤b) (hc:0<c)
  (h : ∀ (u v:ℝ),0<u → 0<v → u*v=c → r≤u*a+v*b):
  r≤2*Real.sqrt (a*b*c):=by
 have z (d):Tendsto (fun x:ℝ => x*d) (𝓝[>] 0) (𝓝 0):=by
  nth_rw 3 [← zero_mul d]
  exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const d
 rcases ha.eq_or_lt with e|p
 · rw [← e,zero_mul,zero_mul,Real.sqrt_zero,mul_zero]
   refine ge_of_tendsto (z b) ?_
   filter_upwards [self_mem_nhdsWithin] with v (hv:0<v)
   simpa [← e] using h _ v (div_pos hc hv) hv (div_mul_cancel₀ _ hv.ne')
 rcases hb.eq_or_lt with e|q
 · rw [← e,mul_zero,zero_mul,Real.sqrt_zero,mul_zero]
   refine ge_of_tendsto (z a) ?_
   filter_upwards [self_mem_nhdsWithin] with u (hu:0<u)
   simpa [← e] using h u _ hu (div_pos hc hu) (mul_div_cancel₀ _ hu.ne')
 have t:=Real.sqrt_pos.mpr (mul_pos (mul_pos p q) hc)
 have hh:=h _ _ (div_pos t p) (div_pos t q) (by
  rw [div_mul_div_comm,← sq,Real.sq_sqrt (by positivity),
   mul_div_cancel_left₀ _ (mul_pos p q).ne'])
 rw [two_mul]
 rwa [div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ q.ne'] at hh
lemma restriction (hf:f.Phase S.F) (hg:g.Phase S.F) (hk:k.Phase S.F):
  Integrable (fun z => k z*S.E (combine z f g)) ∧
   ∫ z,k z*S.E (combine z f g) ≤
    k.mu*S.E f+k.nu*S.E g+2*Real.sqrt (S.E f*S.E g*S.E k):=by
 have p:=S.E_nonneg hk
 constructor
 · exact (bound_BX808aa7b0f30e hf hg hk one_pos (p.trans_lt (lt_add_one _)) (by rw [one_mul]; exact lt_add_one _)).1
 rw [← sub_le_iff_le_add']
 have t:Tendsto id (𝓝[>] (S.E k)) (𝓝 (S.E k)):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
 refine ge_of_tendsto ((t.const_mul _).sqrt.const_mul 2) ?_
 filter_upwards [self_mem_nhdsWithin] with c (hc:S.E k<c)
 refine optimize (S.E_nonneg hf) (S.E_nonneg hg) (p.trans_lt hc) ?_
 intro u v hu hv he
 linarith only [(bound_BX808aa7b0f30e hf hg hk hu hv (he.symm ▸ hc)).2]
end BSD.P2.Edges.Opp.Stage
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Row
open H2 MeasureTheory CategoryTheory MonoidalCategory
open Flat Filter Filter Topology
open scoped Classical
variable {I R J K:Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
 {M:Menu I}
namespace SiteMap
variable (s:SiteMap I R J K) (X Y:M.rig R)
abbrev venue (M:Menu I):Venue s.Sample K M R where
 hub:=s.hub
 axis:=rev s.e
 index:=s.view
 cast:=s.ϕ
 good:=s.good
def perform (x:s.RowType X):(s.venue M).room.pt X:=
 if h : ∃ p,s.Reads x p then (s.venue M).point X h.choose else 0
variable {x y x':s.RowType X} {z w:s.RowType Y}
 {p q p':(s.venue M).Planes X}
lemma reads_pair (h:s.Pair y x) (hx:s.Reads x p) (hy:s.Reads y q):
  (s.venue M).Pair p q:=
 hx.opp X.pos ((s.venue M).size_pos X) hy ((s.venue M).fits X) h
lemma pair_of (hx:s.Reads x p) (hy:s.Reads y q)
  (nx:s.Near x) (ny:s.Near y) (h:(s.venue M).Pair p q):
  s.Pair y x:=hx.pair X.pos ((s.venue M).size_pos X) hy nx ny h
lemma reads_fit (h:s.Aligned x) (hx:s.Reads x p):
  (s.venue M).Fit p:=
 (hx.aligned X.pos ((s.venue M).size_pos X) ((s.venue M).fits X) h).frayed
lemma perform_eq (h:s.Aligned x) (hx:s.Reads x p):
  s.perform X x=(s.venue M).point X p:=by
 obtain ⟨y,h⟩:=h
 obtain ⟨_,hy⟩:=exists_reads h.near_left
 have he : ∃ p,s.Reads x p:=⟨_,hx⟩
 rw [perform,dite_eq_left he]
 exact (s.venue M).point_eq (s.reads_pair X h he.choose_spec hy) (s.reads_pair X h hx hy)
lemma perform_congr (h:s.Aligned x) (e : ∀ᶠ j in s.u,x j=x' j):
  s.perform X x=s.perform X x':=by
 obtain ⟨_,h⟩:=h
 obtain ⟨_,hx⟩:=exists_reads h.near_right
 rw [s.perform_eq X h.aligned hx,
  s.perform_eq X (h.congr (.of_forall fun _ => rfl) e).aligned (hx.congr e)]
lemma pair_shift (h:s.Pair y x) (c:ℝ):
  s.Pair (y.shift (fun j => s.L j * -c)) (x.shift (fun j => s.L j*c)):=by
 obtain ⟨_,hx⟩:=exists_reads h.near_right
 obtain ⟨_,hy⟩:=exists_reads h.near_left
 exact s.pair_of X (hx.shift c) (hy.shift (-c))
  (h.near_right.shift _) (h.near_left.shift _) ((s.reads_pair X h hx hy).shift c)
lemma perform_shift (h:s.Aligned x) (c:ℝ):
  s.perform X (x.shift (fun j => s.L j*c))=shift c (s.perform X x):=by
 obtain ⟨_,h⟩:=h
 obtain ⟨_,hx⟩:=exists_reads h.near_right
 rw [s.perform_eq X (s.pair_shift X h c).aligned (hx.shift c),s.perform_eq X h.aligned hx]
 exact (s.venue M).point_shift (s.reads_fit X h.aligned hx) _
lemma pair_tensor (h:s.Pair y x) (k:s.Pair w z):
  s.Pair (y.tensor w) (x.tensor z):=by
 obtain ⟨_,hx⟩:=exists_reads h.near_right
 obtain ⟨_,hy⟩:=exists_reads h.near_left
 obtain ⟨_,hz⟩:=exists_reads k.near_right
 obtain ⟨_,hw⟩:=exists_reads k.near_left
 exact s.pair_of (X ⊗ Y) (hx.tensor hz) (hy.tensor hw)
  (h.near_right.tensor k.near_right) (h.near_left.tensor k.near_left)
  ((s.reads_pair X h hx hy).ten (s.reads_pair Y k hz hw))
lemma perform_tensor (h:s.Aligned x) (k:s.Aligned z):
  s.perform (X ⊗ Y) (x.tensor z)=(BSD.H2.Device.ten _ (s.perform X x) (s.perform Y z)):=by
 obtain ⟨_,h⟩:=h
 obtain ⟨_,k⟩:=k
 obtain ⟨_,hx⟩:=exists_reads h.near_right
 obtain ⟨_,hz⟩:=exists_reads k.near_right
 rw [s.perform_eq (X ⊗ Y) (s.pair_tensor X Y h k).aligned (hx.tensor hz),
  s.perform_eq X h.aligned hx,s.perform_eq Y k.aligned hz]
 exact (s.venue M).point_ten (s.reads_fit X h.aligned hx) (s.reads_fit Y k.aligned hz)
variable {X Y}
lemma pair_act (e:X ≅ Y) (h:s.Pair y x):
  s.Pair (y.act (s.map (Reg.mat e.inv).tr)) (x.act (s.map (Reg.mat e.hom))):=by
 obtain ⟨_,hx⟩:=exists_reads h.near_right
 obtain ⟨_,hy⟩:=exists_reads h.near_left
 refine s.pair_of Y (hx.act _) (hy.act _) (h.near_right.act _) (h.near_left.act _) ?_
 unfold Venue.Pair
 rw [← (s.venue M).lot_eq (gd_iso e)]
 exact (s.reads_pair X h hx hy).basis ((s.venue M).frame e).basis
lemma perform_act (e:X ≅ Y) (h:s.Aligned x):
  s.perform Y (x.act (s.map (Reg.mat e.hom)))=(BSD.H2.Device.act _ e (s.perform X x)):=by
 obtain ⟨_,h⟩:=h
 obtain ⟨_,hx⟩:=exists_reads h.near_right
 rw [s.perform_eq Y (s.pair_act e h).aligned (hx.act _),s.perform_eq X h.aligned hx]
 exact (s.venue M).point_act (s.reads_fit X h.aligned hx) e
variable (X Y) {B C:Shape I}
lemma pair_table (e:Coords X.shape B R) (f:Score B):
  s.Pair (s.table e.dual (-f)) (s.table e f):=
 s.pair_of X (s.reads_table _ _ X.pos) (s.reads_table _ _ X.pos)
  (s.near_table _ _) (s.near_table _ _) (s.chart_opp e f ((s.venue M).fits X) _)
lemma table_fit (e:Coords X.shape B R) (f:Score B):
  (s.venue M).Fit (X:=X) (s.chart e f):=
 s.reads_fit X (s.pair_table X e f).aligned (s.reads_table _ _ X.pos)
lemma perform_table (e:Coords X.shape B R) (f:Score B):
  s.perform X (s.table e f)=(s.venue M).point X (s.chart e f):=
 s.perform_eq X (s.pair_table X e f).aligned (s.reads_table _ _ X.pos)
lemma perform_table_zero (e:Coords X.shape B R):
  s.perform X (s.table e 0)=0:=by
 rw [perform_table,chart_zero]
 exact (s.venue M).point_base X
lemma perform_origin:s.perform X (.origin _)=0:=by
 rw [← s.table_refl_zero,s.perform_table_zero]
lemma table_le {d:Coords X.shape B R} {f:Score B}
  {e:Coords X.shape C R} {g:Score C} (h:s.Carries d f e g):
  s.perform X (s.table d f) ≤ s.perform X (s.table e g) := by
 rw [perform_table,perform_table]
 exact (s.venue M).point_le (s.table_fit X d f) (s.table_fit X e g) (s.chart_le h)
variable {X Y} in
lemma table_blk {Z:M.rig R} (t:SumFrame X Y Z)
  (d:Coords X.shape B R) (e:Coords Y.shape C R) (f:Score B) (g:Score C):
  s.perform Z (s.table ((Coords.frame t).mul (d.bidi e)) (f.concat g)) =
   (BSD.H2.Raw.blk _ t (s.perform X (s.table d f)) (s.perform Y (s.table e g))):=by
 have he:s.mapped (Coords.frame t).mat=(s.venue M).joinMat t:=
  (s.venue M).scalarMap_cols _ _
 rw [perform_table,perform_table,perform_table,chart_mul,chart_bidi,he]
 exact (s.venue M).point_blk (s.table_fit X d f) (s.table_fit Y e g) t
lemma performance (h:s.Pair y x) (k:s.Aligned x') (d:ℝ) (hd:0<d):
  Integrable (fun z => Real.exp (z/d)) (disp (s.perform X x) (s.perform X x')) ∧
  0 < ∫ z,Real.exp (z/d) ∂disp (s.perform X x) (s.perform X x') ∧
  s.quote y x' d=(↑(d*Real.log
   (∫ z,Real.exp (z/d) ∂disp (s.perform X x) (s.perform X x'))):EReal):=by
 obtain ⟨p,hx⟩:=exists_reads h.near_right
 obtain ⟨q,hy⟩:=exists_reads h.near_left
 obtain ⟨r,hz⟩:=exists_reads k.choose_spec.near_right
 have ho:=s.reads_pair X h hx hy
 have hr:=s.reads_fit X k hz
 rw [s.perform_eq X h.aligned hx,s.perform_eq X k hz]
 obtain ⟨hi,e⟩:=(s.venue M).mellin ho hr hd
 have hp:=(s.venue M).positive ho hr hd
 rw [e]
 refine ⟨hi,hp,?_⟩
 have he:ENNReal.ofReal (Q (s.venue M).axis ((s.venue M).lot X) d r q/wt X) =
   rate (rev s.e) (s.shape X.shape).card d r q:=by
  rw [Q_size hd ((s.venue M).fits X) ((s.venue M).size_pos X),(s.venue M).size_wt,
   mul_div_cancel_left₀ _ (wt_pos X).ne']
  exact ENNReal.ofReal_toReal
   ((hz.aligned X.pos ((s.venue M).size_pos X) ((s.venue M).fits X) k).good.finite_row ho.right hd
    ((s.venue M).size_pos X))
 rw [hz.quote hy hd, ← he,ENNReal.log_ofReal,ite_eq_right hp.not_ge,EReal.coe_mul]
variable (e:Coords X.shape B R) (f g:Score B)
private lemma bill_table {I R J K:Type} [Nonempty I] [CommRing R] [CharZero R]
  [NormedField K] {M:Menu I} (s:SiteMap I R J K) (X:M.rig R) {B:Shape I}
  (e:Coords X.shape B R) (f g:Score B) (d:ℝ) (hd:0<d) (j):
  s.bill (s.table e.dual (-f)) (s.table e g) d j =
   wbIncl (lse (s.L j*d)
    (fun b => ↑(s.L j*(-f (s.σ j) b)+s.L j*g (s.σ j) b)))/s.L j -
   (↑(d*Real.log (B.card (s.σ j))):EReal):=by
 have h:(Mat.mm ((s.map e.dual.mat).tr) (s.map e.mat))=1:=by
  rw [← map_tr,← map_mm,Coords.mat_dual,Mat.tr_tr,e.inv_mat,map_one]
 have ed:(s.p j).dist (s.offset d j 0) 0=s.L j*d:=by
  rw [s.realizes j]
  change dist (Space.ofBase _ (0+_)) (Space.ofBase _ 0)=_
  rw [Space.isometry_ofBase.dist_eq,zero_add,dist_zero_right,norm_smul,s.e.property,
   mul_one,norm_neg,Real.norm_of_nonneg (mul_pos (s.L_pos j) hd).le]
 erw [Setup.bill,Setup.test,table_apply,table_apply,Factor.map_of,
  Layout.map_leg,Factor.of_mul,Factor.price_of,(s.p j).price_eq_eval,
  show (X.shape.pull s.σ).card j=B.card (s.σ j) from e.card _]
 simp only [finsum_eq_sum_of_fintype]
 have he:=(s.p j).eval_wire (s.offset d j 0) 0 (fun b => s.L j*(-f) (s.σ j) b)
  (fun b => s.L j*g (s.σ j) b)
 rw [ed] at he
 simp only [Score.neg_apply] at he ⊢
 rw [← he]
 refine congrArg (fun a => wbIncl ((s.p j).eval _ a)/_-_) ?_
 funext i
 change ((Mat.mm ((s.map e.dual.mat).tr) (s.map e.mat))) j i.1 i.2=_
 rw [h,Mat.one_apply,Matrix.one_apply]
private lemma exp_bill (d:ℝ) (hd:0<d) (j):
  Real.exp ((s.bill (s.table e.dual (-f)) (s.table e g) d j).toReal/d) =
   (∑ b,Real.exp ((g (s.σ j) b-f (s.σ j) b)/d))/B.card (s.σ j):=by
 have hb:0<B.card (s.σ j):=by rw [← e.card]; exact X.pos _
 obtain ⟨b⟩:=Fintype.card_pos_iff.mp hb
 let w (b):=s.L j*(-f (s.σ j) b)+s.L j*g (s.σ j) b
 have hl:lse (s.L j*d) (fun b => ↑(w b))≠⊥:=
  ((WithBot.bot_lt_coe (w b)).trans_le (le_lse _ (fun b => ↑(w b)) b)).ne'
 obtain ⟨c,hc⟩:=WithBot.ne_bot_iff_exists.mp hl
 rw [s.bill_table X e f g d hd, ← hc,wbIncl_coe, ← EReal.coe_div,← EReal.coe_sub,
  EReal.toReal_coe,sub_div,show c/s.L j/d=c/(s.L j*d) by ring,mul_div_cancel_left₀ _ hd.ne',
  Real.exp_sub,Real.exp_log (by positivity)]
 congr 1
 apply (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp
 rw [← fire_coe,hc,fire_lse (mul_pos (s.L_pos j) hd),
  ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
 refine Finset.sum_congr rfl fun b _ => ?_
 rw [fire_coe]
 congr 2
 have:=s.L_pos j
 unfold w
 field_simp
 ring
private lemma mgf_pos (t:ℝ) (ht:0<t):
  Integrable (fun z => Real.exp (t*z)) (disp (s.perform X (s.table e f)) (s.perform X (s.table e g))) ∧
  Tendsto (fun j => (∑ b,Real.exp (t*(g (s.σ j) b-f (s.σ j) b)))/B.card (s.σ j))
   s.u (𝓝 (∫ z,Real.exp (t*z) ∂disp (s.perform X (s.table e f)) (s.perform X (s.table e g)))):=by
 obtain ⟨hi,hp,h⟩:=s.performance X (s.pair_table X e f) (s.pair_table X e g).aligned
  t⁻¹ (by positivity)
 have u:=s.tendsto_quote (s.table e.dual (-f)) (s.table e g) t⁻¹
 rw [h] at u
 have k:=(((EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp
  u).div_const t⁻¹).rexp
 rw [EReal.toReal_coe,mul_div_cancel_left₀ _ (by positivity),Real.exp_log hp] at k
 have w:=k.congr (s.exp_bill X e f g _ (by positivity))
 simpa [div_eq_inv_mul] using And.intro hi w
private lemma mgf (t:ℝ):
  Integrable (fun z => Real.exp (t*z)) (disp (s.perform X (s.table e f)) (s.perform X (s.table e g))) ∧
  Tendsto (fun j => (∑ b,Real.exp (t*(g (s.σ j) b-f (s.σ j) b)))/B.card (s.σ j))
   s.u (𝓝 (∫ z,Real.exp (t*z) ∂disp (s.perform X (s.table e f)) (s.perform X (s.table e g)))):=by
 rcases lt_trichotomy 0 t with ht|ht|ht
 · exact s.mgf_pos X e f g t ht
 · have:=disp_prob ((s.venue M).room.mass_eq X) (s.perform X (s.table e f)) (s.perform X (s.table e g))
   subst t
   have h (i):(B.card i:ℝ)≠0:=by
    rw [← e.card]; exact_mod_cast (X.pos i).ne'
   simp
   exact tendsto_const_nhds.congr (fun j => (div_self (h (s.σ j))).symm)
 · have k:=s.mgf_pos X e g f (-t) (neg_pos.mpr ht)
   rw [disp_swap (s.perform X (s.table e f)) (s.perform X (s.table e g)),
    integral_map (by fun_prop) (by fun_prop)] at k
   refine ⟨?_, ?_⟩
   · simpa [Function.comp_def] using k.1.comp_measurable (by fun_prop)
   · simpa only [show ∀ a b:ℝ, -t*(a-b)=t*(b-a) by intros; ring,neg_mul_neg] using k.2
private lemma moment_limit (u:Ultrafilter J) (A:Shape J) (ha : ∀ j,0<A.card j)
  (w : ∀ j,A j → ℝ) (C) (hw : ∀ j a, |w j a| ≤ C) (μ:Measure ℝ)
  (h : ∀ t:ℝ,Integrable (fun z => Real.exp (t*z)) μ ∧
   Tendsto (fun j => (∑ a,Real.exp (t*w j a))/A.card j) u
    (𝓝 (∫ z,Real.exp (t*z) ∂μ))) (n:ℕ):
  Tendsto (fun j => (∑ a,w j a^n)/A.card j) u (𝓝 (∫ z,z^n ∂μ)):=by
 let S:=Set.Icc (-C) C
 let x (j) (a):S:=⟨w j a,abs_le.mp (hw j a)⟩
 let m j:=(A.card j:ENNReal)⁻¹•(∑ a,Measure.dirac (x j a))
 have hm j:IsProbabilityMeasure (m j):=by
  constructor
  simp [m,Measure.finsetSum_apply]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (ha j).ne') (by simp)
 let M j:ProbabilityMeasure S:=⟨m j,hm j⟩
 let l:ProbabilityMeasure S:=(u.map M).lim
 have hl:Tendsto M u (𝓝 l):=(u.map M).le_nhds_lim
 have limit (r:ℝ → ℝ) (hr:Continuous r):
   Tendsto (fun j => (∑ a,r (w j a))/A.card j) u (𝓝 (∫ z:S,r z ∂l)):=by
  have k:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl
   (.mkOfCompact ⟨_,hr.comp continuous_subtype_val⟩)
  refine k.congr fun j => ?_
  change (∫ z:S,r z ∂(m j))=_
  rw [integral_smul_measure,integral_finsetSum_measure (by intros; exact integrable_dirac (by simp))]
  simp [x,div_eq_inv_mul]
 have e:ProbabilityTheory.mgf id μ =
   ProbabilityTheory.mgf (fun z:S => (z:ℝ)) l:=by
  funext t
  exact tendsto_nhds_unique (h t).2 (limit (fun z => Real.exp (t*z)) (by fun_prop))
 have hu:ProbabilityTheory.integrableExpSet id μ=Set.univ:=
  Set.eq_univ_of_forall fun t => (h t).1
 have hv:ProbabilityTheory.integrableExpSet (fun z:S => (z:ℝ)) l=Set.univ:=by
  refine Set.eq_univ_of_forall fun t => ?_
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
 have ei:=congrArg (fun q => iteratedDeriv n q 0) e
 rw [ProbabilityTheory.iteratedDeriv_mgf_zero (by simp [hu]),
  ProbabilityTheory.iteratedDeriv_mgf_zero (by simp [hv])] at ei
 simp only [Pi.pow_apply,id_eq] at ei
 rw [ei]
 exact limit (fun z => z^n) (by fun_prop)
lemma moment_table (n:ℕ):
  Tendsto (fun j => (∑ b,(g (s.σ j) b-f (s.σ j) b)^n)/B.card (s.σ j)) s.u
   (𝓝 (∫ z,z^n ∂disp (s.perform X (s.table e f)) (s.perform X (s.table e g)))):=by
 obtain ⟨C,hC⟩:=(g-f).bound
 exact moment_limit s.u (B.pull s.σ) (fun j =>
  show 0<B.card (s.σ j) from e.card (s.σ j) ▸ X.pos _)
  (fun j b => g (s.σ j) b-f (s.σ j) b) C (fun _ _ => hC ..)
  _ (s.mgf X e f g) n
lemma vol_table:
  Tendsto (fun j => (∑ b,f (s.σ j) b)/B.card (s.σ j)) s.u
   (𝓝 (vol (s.perform X (s.table e f)))):=by
 simpa [disp_mean,perform_table_zero] using s.moment_table X e 0 f 1
lemma dist_table:
  Tendsto (fun j => (∑ b,(f (s.σ j) b-g (s.σ j) b)^2)/B.card (s.σ j)) s.u
   (𝓝 (dist (s.perform X (s.table e f)) (s.perform X (s.table e g))^2)):=by
 rw [dist_comm, ← (H2.near _ _).disp_sq]
 exact s.moment_table X e g f 2
end SiteMap
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Row
open CategoryTheory MonoidalCategory H2 Filter Filter Topology
variable {I R J K:Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
def buildStage (s:SiteMap I R J K) (m:Menu I):Stage s m where
 geo:=(s.venue m).room
 eval:=s.perform
 dist_ten_sq:=by
  intros
  rw [dist_ten_sq,Raw.Factor.eq]
  ring
 pair_table:=s.pair_table
 pair_tensor:=fun X Y _ _ _ _ h k => s.pair_tensor X Y h k
 pair_shift:=fun X _ _ h => s.pair_shift X h
 pair_act:=fun e _ _ h => s.pair_act e h
 eval_congr:=s.perform_congr
 eval_origin:=s.perform_origin
 eval_tensor:=s.perform_tensor
 eval_shift:=s.perform_shift
 eval_act:=fun e _ h => s.perform_act e h
 table_le:=s.table_le
 table_blk:=fun t _ _ d e f g => s.table_blk t d e f g
 vol_table:=s.vol_table
 dist_table:=s.dist_table
lemma exact_buildStage (s:SiteMap I R J K) (m:Menu I):
  (buildStage s m).Exact where
 mellin:=fun X _ _ _ h k d hd =>
  ⟨(s.performance X h k d hd).1,(s.performance X h k d hd).2.2⟩
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Row
open CategoryTheory MonoidalCategory H2 Filter Filter Topology
variable {I R J K:Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
noncomputable def SiteMap.stage [CharZero K] (s:SiteMap I R J K) (m:Menu I):Stage s m:=by
 exact buildStage s m
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Row
open CategoryTheory MonoidalCategory H2 Filter Filter Topology
variable {I R J K:Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
lemma stage_eq [CharZero K] (s:SiteMap I R J K) (m:Menu I):
  s.stage m=buildStage s m:=by
 rfl
end CurveBSD.BSD.H.Row
end
namespace CurveBSD.BSD.H.Row
variable {I R J K:Type} [Nonempty I] [CommRing R] [CharZero R]
 [NormedField K] [CharZero K]
lemma SiteMap.exact_stage (s:SiteMap I R J K) (m:Menu I):
  (s.stage m).Exact:=by
 rw [stage_eq]; exact exact_buildStage ..
noncomputable instance projection2408L26p1:BsdAux.TypeOf (@SiteMap.exact_stage) := @SiteMap.exact_stage
end CurveBSD.BSD.H.Row
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Row
namespace Stage
open CategoryTheory MonoidalCategory H2 Filter Filter Topology
variable {I R J K:Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
 {s:SiteMap I R J K} {m:Menu I} (p:Stage s m) {X Y:m.rig R}
instance:p.geo.Geo where
 complete:=p.complete
 cat _:=cat0
instance:p.geo.AllTight where
 tight:=p.tight
instance:p.geo.Factor where
 eq _ _ _ _:=by rw [cross,p.dist_ten_sq]; ring
section
include p
variable (X Y)
end
end Stage
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Flat
open Mat hiding pull pull_one
open Band Plane Filter Filter Topology MeasureTheory
open scoped Classical
variable {J K:Type} [Field K] {A B C D E F:Shape J} {m:Hub J K}
variable {g:Lot J} {e:Axis} {d:ℝ}
namespace gain
variable {x:Band m A} {y:Band m B} {z:Band m C} {w:Band m D}
lemma triple (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e g z) (hw:Ready e g w)
  {i:Mat C A K} {p:Mat B D K} {a:Mat D C K}
  (hi:m.Limited i) (hp:m.Limited p) (ha:m.Limited a):
  gain e g x ((Mat.mm p (Mat.mm a i))) y ≤
   gain e g z a w+gain e g x i z+gain e g w p y:=by
 rw [add_comm _ (gain e g x i z)]
 exact (mm hx hw hy (ha.mm hi) hp).trans (add_le_add (mm hx hz hw hi ha) le_rfl)
lemma erase (hx:Ready e g x) (hy:Ready e g y)
  {a b c:Mat B A K} (ha:m.Limited a) (hb:m.Limited b) (h:b+c=a)
  (ha':push a x≤y):
  gain e g x c y≤gain e g x b y:=by
 rw [show c=a+ -b by rw [← h];abel]
 simpa [neg,vanishes ha'] using add hx hy ha hb.neg
variable {i:Mat A E K} {b:Mat D A K} {p:Mat E A K} {u:Mat A D K}
variable {c:Mat B C K} {q:Mat F B K} {v:Mat C B K} {j:Mat B F K}
variable {a:Mat F E K}
lemma cut (h:m.Parts i b p u) (k:m.Parts c q v j)
  (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e g z) (hw:Ready e g w)
  (ha:m.Limited a):
  gain e g (x⊓pull b w) ((Mat.mm j (Mat.mm a p))) (y⊔push c z) ∈
   Set.Icc (gain e g (pull i x) a (push q y))
    (gain e g (pull i x) a (push q y)+gain e g w u x+gain e g y v z):=by
 have hX:=hx.inf_pull hw h.hp.limited
 have hY:=hy.sup_push hz k.hi.limited
 have H:=hx.restrict h.split
 have G:=hy.proj k.split
 constructor
 · have hi:push i (pull i x)≤x⊓pull b w:=le_inf (push_pull_le _ _)
    (by rw [← push_le,push_push,h.pi,push_zero]; exact bot_le)
   have hq:push q (y⊔push c z)≤push q y:=by simp [k.pi]
   simpa [k.pj_assoc,h.ri,vanishes hi,vanishes hq] using triple H G hX hY
    h.hi.limited k.hp.limited (k.hj.limited.mm (ha.mm h.hr.limited))
 · refine (triple hX hY H G h.hr.limited k.hj.limited ha).trans
    (add_le_add (add_le_add le_rfl ?_) ?_)
   · rw [into hX hx H h.hi.limited h.hr.limited]
     apply (erase hX hx (m.limited_one _) (h.hj.limited.mm h.hp.limited)
      h.swap.total (by simp)).trans
     refine (mm hX hw hx h.hp.limited h.hj.limited).trans ?_
     rw [vanishes,zero_add]; rw [push_le]; exact inf_le_right
   · rw [out]
     apply (erase hy hY (m.limited_one _) (k.hi.limited.mm k.hr.limited)
      k.total (by simp)).trans
     refine (mm hy hz hY k.hr.limited k.hi.limited).trans ?_
     rw [vanishes (a:=c) le_sup_right,add_zero]
end gain
lemma pull_cash (t) {w:Band m D} (hw:Ready e g w) (b:Mat D A K):
  pull (m.cash t•b) w=pull b (raise (-t) w):=by
 rw [← hw.smul (-t) (m.pays_cash t).inv,← (m.cash_basis D t).pull_eq]
 simp
variable {i:Mat A E K} {b:Mat D A K} {p:Mat E A K} {u:Mat A D K}
variable {c:Mat B C K} {q:Mat F B K} {v:Mat C B K} {j:Mat B F K}
variable {a:Mat F E K}
lemma earnings.primary (h:m.Parts i b p u) (k:m.Parts c q v j)
  {x:Band m A} {y:Band m B} {z:Band m C} {w:Band m D}
  (hx:Ready e g x) (hy:Ready e g y) (hz:Ready e g z) (hw:Ready e g w)
  (ha:m.Limited a) (hd:0<d):
  Tendsto (fun t => earnings e g d (blockSum x z)
   (block ((Mat.mm j (Mat.mm a p))) (m.cash t•c) (m.cash t•b) 0)
   (blockSum y w)-earnings e g d x (m.cash t•b) w
   - earnings e g d z (m.cash t•c) y) atTop
   (𝓝 (earnings e g d (pull i x) a (push q y))):=by
 let f t s:=kernel d s*gain e g (raise s x⊓pull b (raise (-t) w))
  ((Mat.mm j (Mat.mm a p))) (y⊔push c (raise (t+s) z))
 have l:=k.hj.limited.mm (ha.mm h.hr.limited)
 have info t:Integrable (f t) ∧
   earnings e g d (blockSum x z) (block ((Mat.mm j (Mat.mm a p))) (m.cash t•c) (m.cash t•b) 0)
    (blockSum y w)-earnings e g d x (m.cash t•b) w
    - earnings e g d z (m.cash t•c) y = ∫ s,f t s:=by
  have lb:=h.hp.limited.cash t
  have lc:=k.hi.limited.cash t
  have P:=curve.integrable (hx.blocks hz) (hy.blocks hw) (l.block lc lb (m.limited_zero ..)) hd
  have B:=curve.integrable hx hw lb hd
  have C:=curve.integrable hz hy lc hd
  unfold earnings
  rw [← integral_sub' P B, ← integral_sub (P.sub B) C]
  suffices h:(fun s => kernel d s*curve e g (blockSum x z)
    (block ((Mat.mm j (Mat.mm a p))) (m.cash t•c) (m.cash t•b) 0) (blockSum y w) s
    - kernel d s*curve e g x (m.cash t•b) w s
    - kernel d s*curve e g z (m.cash t•c) y s)=f t by
   rw [← h]; exact ⟨(P.sub B).sub C,rfl⟩
  funext s
  unfold f curve
  rw [← mul_sub,← mul_sub,raise_blockSum,gain.block (hx.raise s) hy (hz.raise s) hw l lb lc,
   pull_cash t hw,push_cash, ← push_raise,hz.raise_raise]
 simp_rw [(info _).2]
 have X s t:=(hx.raise s).inf_pull (hw.raise (-t)) h.hp.limited
 have Y (s t:ℝ):=hy.sup_push (hz.raise (t+s)) k.hi.limited
 refine tendsto_integral_filter_of_dominated_convergence (f 0)
  (.of_forall fun t => (info t).1.aestronglyMeasurable) ?_ (info 0).1 ?_
 · filter_upwards [eventually_ge_atTop 0] with t ht
   refine .of_forall fun s => ?_
   rw [Real.norm_of_nonneg
    (mul_nonneg (kernel_nonneg ..) (gain.nonneg (X s t) (Y s t) l))]
   exact mul_le_mul_of_nonneg_left
    ((gain.mono (X s t) (X s 0) (Y s t) l
      (inf_le_inf le_rfl (pull_mono _ (hw.raise_le (by linarith))))).trans
     (gain.anti (X s 0) (Y s 0) (Y s t) l
      (sup_le_sup le_rfl (push_mono _ (hz.raise_le (by linarith))))))
    (kernel_nonneg ..)
 · refine .of_forall fun s => Tendsto.const_mul _ ?_
   have h₁:Tendsto (fun t => gain e g (raise (-t) w) u (raise s x)) atTop (𝓝 0):=
    (curve.tendsto hw (hx.raise s) h.hj.limited).comp tendsto_neg_atTop_atBot
   have h₂:Tendsto (fun t => gain e g y v (raise (t+s) z)) atTop (𝓝 0):=by
    suffices eq : ∀ t,gain e g y v (raise (t+s) z)=curve e g y v z (-(t+s)) by
     simp_rw [eq]
     exact (curve.tendsto hy hz k.hr.limited).comp
      (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ s tendsto_id))
    intro t
    rw [← gain.raised (-(t+s)) hy (hz.raise _) k.hr.limited,
     hz.raise_raise,neg_add_cancel,hz.raise_zero,curve]
   have cut t:=gain.cut h k (hx.raise s) hy (hz.raise (t+s)) (hw.raise (-t)) ha
   rw [curve,← pull_raise]
   exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (h₁.const_add _).add h₂)
    (fun t => (cut t).1) (fun t => (cut t).2)
section Fees
variable {x:Band m A} {y:Band m B} {z:Band m C}
 {f:Mat B A K} {h:Mat C B K}
lemma earnings.into (hx:Ready e g x) (hz:Ready e g z)
  (hy:Ready e g (pull h z)) (hh:m.Limited h) (hf:m.Limited f):
  earnings e g d x f (pull h z)=earnings e g d x ((Mat.mm h f)) z:=by
 unfold earnings curve
 simp_rw [gain.into (hx.raise _) hz hy hh hf]
end Fees
namespace Venue
open H2
variable {I R:Type} [Nonempty I] {M:Menu I} [CommRing R] [CharZero R]
 {v:Venue J K M R} {X:M.rig R} {y z:v.Bands X}
private lemma curve_at_one (hy:v.Valid X y) (hz:v.Valid X z)
  (hd:0<d):
  curve v.axis (v.lot X) z 1 y d≤d*earnings v.axis (v.lot X) d z 1 y:=by
 have h:=v.holds_usher X hy
 have k:=v.holds_usher X hz
 apply (div_le_div_iff_of_pos_right (wt_pos X)).mp
 obtain ⟨i,q⟩:=mgf_earnings k h hd
 have c:=disp_call (v.raw.cmp (v.usher X hy)) (v.raw.cmp (v.usher X hz)) (-d)
 rw [← Raw.cmp_shift,H2.gap,← Raw.cmp_sup,Raw.vol_cmp,Raw.vol_cmp,← H2.gap,k.call h,neg_neg] at c
 rw [← c,mul_div_assoc,← q,← integral_const_mul]
 refine integral_mono (((disp_integrable ..).sub (integrable_const _)).pos_part)
  (i.const_mul d) fun t => max_le ?_ (by positivity)
 have:=Real.add_one_le_exp (t/d)
 field_simp at this
 linarith
lemma ramp (hy:v.Valid X y) {x:Band v.hub A}
  (hx:Ready v.axis (v.lot X) x) {f} (hf:v.hub.Limited f) {h}
  (hd:0<d) (hk:d≤h):
  curve v.axis (v.lot X) x f y (d-h) ≤
   d*(earnings v.axis (v.lot X) d x f (raise h y)+Real.exp (-h/d)*wt X):=by
 have hz:=hy.raise h
 have k:=hy.sup_push hx hf
 refine le_trans ?_ ((curve_at_one hz k hd).trans (mul_le_mul_of_nonneg_left ?_ hd.le))
 · rw [curve, ← gain.raised h (hx.raise _) hy hf,hx.raise_raise,add_sub_cancel,
    curve,gain,gain,raise_sup,push_raise,push_one, ← sup_assoc,
    sup_eq_left.mpr (hy.raise_le hk)]
 · rw [show y⊔push f x=push (cols f 1) (blockSum x y) from by simp [sup_comm],
    ← earnings.out,one_mm,cols_eq,
    ← v.size_wt, ← earnings.unit hz hd, ← earnings.raised hz,
    hy.raise_raise,neg_add_cancel,hy.raise_zero]
   have hb:=hx.blocks hy
   apply (earnings.add hb hz (hf.mm (v.hub.limited_fst ..))
    ((v.hub.limited_one _).mm (v.hub.limited_snd ..)) hd).trans
   rw [earnings.out,fst_blockSum,earnings.out,snd_blockSum]
end Venue
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row
open Mat hiding pull pull_one
open Flat Filter Filter Topology Band Plane
open scoped Classical
variable {J K:Type} [Field K] {m:Hub J K}
 {A B C D:Shape J}
namespace Pulse
variable {r:Pulse m} {g:Lot J}
structure Send (r:Pulse m) (g:Lot J) where
 {row:Shape J}
 {key:Shape J}
 F:Col m key
 mat:Mat row key K
 good:Frayed r.axis g (span F mat)
structure Get (r:Pulse m) (g:Lot J) where
 {row:Shape J}
 {key:Shape J}
 F:Col m key
 mat:Mat row key K
 actual:Plane m row
 opp:Opp r.axis g actual (span F mat)
section
variable (X:r.Send g) (Y:r.Get g)
def Send.band (X:r.Send g):=sheet (span X.F X.mat)
def Get.band (Y:r.Get g):=sheet Y.actual
lemma Send.ready:Ready r.axis g X.band:=X.good.ready
lemma Get.ready:Ready r.axis g Y.band:=Y.opp.aligned.frayed.ready
def credit (r:Pulse m) (g:Lot J):=m.pay (-tariff g.val r.d)
def Send.signal:=r.credit g•X.mat
def contract (L:Mat Y.row X.row K):=(Mat.mm Y.mat.tr (Mat.mm L X.signal))
variable {L:Mat Y.row X.row K}
lemma bid_contract:
  r.bid Y.F X.F (contract X Y L) =
   rate r.axis g.val r.d (act L (span X.F X.mat)) (span Y.F Y.mat):=by
 rw [bid,contract,Send.signal,credit,mm_smul,mm_smul,
  ← neg_add_cancel (tariff g.val r.d),(m.pays_pay _).w_smul,
  ← rate_rev r.pos,act_span,rate_span r.pos]
 rfl
lemma finite_contract (h:m.Limited L):
  r.FiniteBid Y.F X.F (contract X Y L):=by
 constructor
 rw [bid_contract]
 exact (X.good.full.good.act Y.opp.fits h).finite Y.opp.right r.pos
lemma val_contract (h:m.Limited L):
  r.val Y.F X.F (contract X Y L)=earnings r.axis g r.d X.band L Y.band:=by
 rw [Send.band,Get.band,Y.opp.earnings_eq X.good h r.pos,val,bid_contract,Q]
lemma contract_smul (t:J → K):
  contract X Y (t•L)=t•contract X Y L:=by simp [contract]
def Send.add (Z:r.Send g):r.Send g:=
 ⟨X.F.sum Z.F,bidi X.mat Z.mat,by rw [← sum_span]; exact X.good.sum Z.good⟩
def Get.add (W:r.Get g):r.Get g:=
 ⟨Y.F.sum W.F,bidi Y.mat W.mat,Y.actual.sum W.actual,
  by rw [← sum_span]; exact Y.opp.sum W.opp⟩
variable (Z:r.Send g) (W:r.Get g)
lemma Send.band_add:(X.add Z).band=blockSum X.band Z.band:=by
 simp [band,add,← sum_span,sheet_sum]
lemma Get.band_add:(Y.add W).band=blockSum Y.band W.band:=sheet_sum ..
lemma contract_block (c:Mat Y.row Z.row K) (b:Mat W.row X.row K):
  contract (X.add Z) (Y.add W) (block L c b 0) =
   block (contract X Y L) (contract Z Y c) (contract X W b) 0:=by
 unfold contract Send.signal
 change (Mat.mm ((bidi Y.mat W.mat).tr) ((Mat.mm (block L c b 0) (r.credit g•bidi X.mat Z.mat)))) =
  (block _ _ _ _:Mat (_+_) (_+_) K)
 apply ext_rows <;> apply ext_cols <;> simp
lemma contract_residual {b:Mat W.row X.row K} {c:Mat Y.row Z.row K}
  (h:m.Limited L) (hb:m.Limited b) (hc:m.Limited c):
  r.oldResidual Y.F X.F W.F Z.F (contract X Y L) (contract X W b) (contract Z Y c) =
   earnings r.axis g r.d (blockSum X.band Z.band) (block L c b 0) (blockSum Y.band W.band) -
    earnings r.axis g r.d X.band b W.band -
    earnings r.axis g r.d Z.band c Y.band:=by
 unfold oldResidual
 refine congrArg₂ _ (congrArg₂ _ ?_ (val_contract _ _ hb)) (val_contract _ _ hc)
 rw [← contract_block, ← Send.band_add, ← Get.band_add]
 exact val_contract (X.add Z) (Y.add W) (h.block hc hb (m.limited_zero ..))
end
structure Draw (r:Pulse m) (g:Lot J) (u:Band m A) where
 x:r.Send g
 w:r.Get g
 i:Mat x.row A K
 p:Mat A x.row K
 b:Mat w.row x.row K
 aux:Mat x.row w.row K
 parts:m.Parts i b p aux
 eq:pull i x.band=u
structure Pay (r:Pulse m) (g:Lot J) (v:Band m B) where
 {temp:Shape J}
 {extra:Shape J}
 y:r.Get g
 z:r.Send g
 q:Mat temp y.row K
 j:Mat y.row temp K
 c:Mat y.row z.row K
 aux:Mat z.row y.row K
 parts:m.Parts c q aux j
 into:Mat temp B K
 rem:Mat extra temp K
 split:m.Split into rem
 eq:pull into (push q y.band)=v
variable {u:Band m A} {v:Band m B} (x:r.Draw g u) (y:r.Pay g v)
lemma drawable (h:Ready r.axis g u):Nonempty (r.Draw g u):=by
 obtain ⟨T,p,hp,e⟩:=h.out
 induction p using Plane.induction with
 | _ F M =>
   let X:r.Send g:=⟨F,M,hp⟩
   let W:r.Get g:=⟨m.here T,1,base m T,Opp.origin hp.fits.right⟩
   exact ⟨X,W,_,_,_,_,m.parts_left A T,e⟩
lemma payable (h:Ready r.axis g v):Nonempty (r.Pay g v):=by
 obtain ⟨T,p,hp,e⟩:=h.out
 obtain ⟨D,q,⟨q',hq⟩,rfl⟩:=hp.out
 rw [← (m.split_right ..).pushes] at e
 induction q' using Plane.induction with
 | _ F M =>
   let Y:r.Get g:=⟨F,M,q,hq⟩
   let Z:r.Send g:=
    ⟨m.here D,1,(Aligned.origin hq.fits.right).frayed⟩
   exact ⟨Y,Z,_,_,_,_,(m.parts_left _ D).swap,_,_,m.split_left B T,e⟩
include x in
lemma Draw.ready:Ready r.axis g u:=by
 rw [← x.eq]
 exact x.x.ready.restrict x.parts.split
lemma Pay.ready_temp:Ready r.axis g (push y.q y.y.band):=
 y.y.ready.proj y.parts.split
lemma Pay.ready_output:Ready r.axis g (pull y.into (push y.q y.y.band)):=
 y.ready_temp.restrict y.split
def Draw.port:Port m A:=
 ⟨x.x.F,x.w.F,(Mat.mm x.p x.x.signal),contract x.x x.w x.b⟩
def Pay.port:Port m B:=
 ⟨y.y.F,y.z.F,((Mat.mm y.y.mat.tr (Mat.mm y.j y.into))).tr,(contract y.z y.y y.c).tr⟩
def circuit:r.Circuit A B:=
 ⟨x.port,y.port,
  finite_contract _ _ x.parts.hp.limited,finite_contract _ _ y.parts.hi.limited⟩
variable {L:Mat B A K}
lemma lift_eq:
  (circuit x y).lift L=contract x.x y.y ((Mat.mm y.j ((Mat.mm (((Mat.mm y.into L))) x.p)))):=by
 simp [Circuit.lift,circuit,Draw.port,Pay.port,contract]
lemma rank (h:m.Limited L):
  (circuit x y).Rank L (earnings r.axis g r.d u L v):=by
 have i:=y.split.hi.limited
 have l:=i.mm h
 have l':=y.parts.hj.limited.mm (l.mm x.parts.hr.limited)
 constructor
 · rw [lift_eq]; exact finite_contract _ _ l'
 have t:=earnings.primary x.parts y.parts x.x.ready y.y.ready y.z.ready x.w.ready l r.pos
 rw [x.eq,← earnings.into x.ready y.ready_temp y.ready_output i h,y.eq] at t
 refine t.congr' (.of_forall fun τ => ?_)
 rw [Circuit.debt,lift_eq,← contract_residual x.x y.y y.z x.w
  l' (x.parts.hp.limited.cash τ) (y.parts.hi.limited.cash τ),
  contract_smul x.x x.w,contract_smul y.z y.y]
 rfl
end Pulse
@[simp] theorem Lot.mul_one (g:Lot J):g*1=g:=Subtype.ext (funext fun j => Nat.mul_one (g.val j))
def batch (u:Band m A) (α:Type) [Fintype α]:=
 bind u (blank m (gray α))
lemma Ready.batch {e:Axis} {g:Lot J} {u:Band m A}
  (h:Ready e g u) (α:Type) [Fintype α]:
  Ready e g (batch u α):=by
 simpa [Row.batch] using h.bound (.origin (Lot.fits_gray α))
namespace Pulse
variable {r:Pulse m} {g:Lot J}
 (X:r.Send g) (Y:r.Get g)
 {u:Band m A} {v:Band m B} (x:r.Draw g u) (y:r.Pay g v)
 (α:Type) [Fintype α]
def tile (x:Mat A B K) (α:Type) [Fintype α]:=
 (Mat.kron x ((1:Mat (gray α) (gray α) K)))
abbrev Send.chord:r.Send g:=
 ⟨X.F.prod (m.here (gray α)),tile X.mat α,by
  simpa [base,tile] using X.good.ten (Aligned.origin (Lot.fits_gray α)).frayed⟩
abbrev Get.chord:r.Get g:=
 ⟨Y.F.prod (m.here (gray α)),tile Y.mat α,
  Y.actual.ten (base m (gray α)),by
   simpa [base,tile] using Y.opp.ten (Opp.origin (Lot.fits_gray α))⟩
lemma Send.signal_chord:(X.chord α).signal=tile X.signal α:=
 (smul_kron ..).symm
def Draw.chord:r.Draw g (batch u α):=
 ⟨x.x.chord α,x.w.chord α,_,_,_,_,x.parts.kronR (gray α),by
  rw [batch]
  conv_rhs => rw [← x.eq]
  unfold Send.band blank
  rw [← pull_one (sheet (base _ _)),bind_presentation x.parts.split
   (m.frame_one _).splitIncl,base,ten_span]
  rfl⟩
def Pay.chord:r.Pay g (batch v α):=
 ⟨y.y.chord α,y.z.chord α,_,_,_,_,y.parts.kronR (gray α),_,_,y.split.kronR (gray α),
  by
   rw [batch]
   conv_rhs => rw [← y.eq]
   unfold Get.band blank
   rw [(y.parts.split.kronR (gray α)).pushes,y.parts.split.pushes,
    ← pull_one (sheet (base _ _)),bind_presentation y.split
    (m.frame_one _).splitIncl]
   simp⟩
lemma contract_chord (a:Mat Y.row X.row K):
  contract (X.chord α) (Y.chord α) (tile a α)=tile (contract X Y a) α:=by
 rw [contract,Send.signal_chord]
 simp [contract,tile,Get.chord,kron_mm]
lemma Draw.check:(x.chord α).port.check=tile x.port.check α:=
 contract_chord ..
lemma Draw.head:(x.chord α).port.head=tile x.port.head α:=by
 change (Mat.mm (tile x.p α) ((x.x.chord α).signal))=tile ((Mat.mm x.p x.x.signal)) α
 simp [Send.signal_chord,tile,kron_mm]
lemma Pay.check:(y.chord α).port.check=tile y.port.check α:=by
 change (contract (y.z.chord α) (y.y.chord α) (tile y.c α)).tr =
  tile (contract y.z y.y y.c).tr α
 rw [contract_chord]; simp [tile]
lemma Pay.head:(y.chord α).port.head=tile y.port.head α:=by
 change ((Mat.mm ((tile y.y.mat α).tr) ((Mat.mm (tile y.j α) (tile y.into α))))).tr =
  tile ((Mat.mm y.y.mat.tr (Mat.mm y.j y.into))).tr α
 unfold tile
 rw [kron_mm,tr_kron,tr_one,kron_mm,tr_kron]; simp
variable {α}
def Draw.plug (i:α):Plug x.port (x.chord α).port:=
 ⟨slot A i,_,_,x.port.F.free_slot i,x.port.G.free_slot i,by
   rw [x.head]; exact slot_kron ..,
  by rw [x.check]; exact slot_kron ..⟩
def Pay.plug (i:α):Plug y.port (y.chord α).port:=
 ⟨slot B i,_,_,y.port.F.free_slot i,y.port.G.free_slot i,by
   rw [y.head]; exact slot_kron ..,
  by rw [y.check]; exact slot_kron ..⟩
variable {β I:Type} [Fintype β] [Fintype I]
lemma contraction (t:r.Tune I) (T:r.Mono I)
  (hu:Ready r.axis g u) (hv:Ready r.axis g v)
  {W} (h:m.Limited W) {d:I → Mat B A K} (hd : ∀ i,m.Limited (d i))
  {L} (k:m.Limited L)
  {s:I → Mat (gray β:Shape J) (gray α) K} (hs : ∀ i,m.OK (s i))
  (eq : ∀ i,
   catchMat (slot A) (slot B) L (s i)=d i+T.ink i•W):
  earnings r.axis g r.d u W v*t.price (root m) (root m) T.scalar ≤
   earnings r.axis g r.d (batch u α) L (batch v β) *
    t.price (m.here (gray β)) (m.here (gray α)) s +
   ∑ i,earnings r.axis g r.d u (d i) v*t.note i:=by
 obtain ⟨x⟩:=drawable (r:=r) hu
 obtain ⟨y⟩:=payable (r:=r) hv
 exact Circuit.yield_bound (z:=circuit x y) (z':=circuit (x.chord α) (y.chord β))
  (d:=d) (v:=fun i => earnings r.axis g r.d u (d i) v) t T x.plug y.plug (rank x y h)
  (rank (x.chord α) (y.chord β) k) (fun i => rank x y (hd i)) hs eq
end Pulse
end CurveBSD.BSD.H.Row
end
section
open CategoryTheory
namespace CurveBSD.BSD.H.Row
open Mat hiding pull pull_one
open Flat Band
open scoped Classical
section
variable {J K α:Type} [Field K] {m:Hub J K} {e:Axis} {g:Lot J}
  {A B:Shape J} {x:Band m A}
lemma Ready.small (hx:Ready e g x) {c} (h:m.Small c):
  push (c•1) x≤x:=by
 obtain ⟨D,p,_,rfl⟩:=hx.out
 rw [push_le,pull_pull,mm_smul,mm_one,← one_mm (inl A D K),← smul_mm,← pull_pull]
 rw [pull_one, ← pull_pull]
 apply pull_mono
 rw [Plane.le_pull _ _ ((m.ok_one _).smul h).limited]
 exact p.scale_small h
lemma push_sum {f:α → Mat B A K} {y:Band m B}
  (h : ∀ i,push (f i) x≤y) (s:Finset α):
  push (∑ i∈s,f i) x≤y:=by
 induction s using Finset.induction_on with
 | empty => simp
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi]; exact (push_add _ _ _).trans (sup_le (h i) ih)
lemma Ready.base_unit (hx:Ready e g x):
  bind x (blank m 1)=pull ((Reindex.unitR A).mat K) x:=by
 obtain ⟨D,p,_,rfl⟩:=hx.out
 rw [blank,← pull_one (Plane.sheet (Plane.base _ 1)),
  bind_presentation (m.split_left ..) (m.frame_one _).splitIncl,pull_pull]
 conv_rhs =>
  rw [← Reindex.unitR_nat,← pull_pull]
 congr 1
 conv_rhs =>
  rw [← Plane.ten_unitR p,(m.frame_mat _).basis.sheet_pull]
 simp
variable [Fintype α]
lemma Ready.slot_le (hx:Ready e g x) (i:α):
  push (slot A i) x≤Row.batch x α:=by
 rw [slot_eq, ← push_push,Reindex.tr_mat,
  ← (m.frame_mat _).pull_eq, ← hx.base_unit]
 exact (bind_push_R (m.ok_stem i).limited _ _).trans (bind_mono le_rfl (m.ok_stem i).blank_le)
lemma Ready.tr_slot_le (hx:Ready e g x) (i:α):
  push (slot A i).tr (Row.batch x α)≤x:=by
 rw [slot_eq,tr_mm,tr_tr,tr_kron,tr_one,← push_push,push_le,← hx.base_unit]
 exact (bind_push_R (m.ok_stem i).tr.limited _ _).trans (bind_mono le_rfl (m.ok_stem i).tr.blank_le)
end
namespace Venue
open H2 CategoryTheory
variable {I J K R:Type} [Nonempty I] [Field K] {G:Menu I} [CommRing R] [CharZero R]
 {X A B C:G.rig R}
variable {v:Venue J K G R} {a b:ℕ}
lemma Holds.rep (p:Copies X a A) {x:v.raw.pt X} {w} (h:Holds x w):
  ∃ y,Holds (p.rep x) y ∧
   ∀ i,push (v.mat (p.ι i)) w≤y∧push (v.mat (p.π i)) y≤w:=by
 induction p with
 | one =>
   rw [Copies.rep]
   exact ⟨_,h,by simp; rw [mat_id,push_one]⟩
 | more p s ih =>
   obtain ⟨y,k,f⟩:=ih
   rw [Copies.rep]
   refine ⟨_,h.blk s k,fun i => ?_⟩
   cases i using Fin.cases with
   | zero => simp [pair]; rw [← mat_comp,← mat_comp,s.inl_fst,s.inr_fst,mat_id]; simp
   | succ j =>
     constructor
     · rw [Copies.ι_succ,mat_comp,← push_push]
       exact le_sup_of_le_right (push_mono _ (f j).1)
     · simp [pair]; rw [← mat_comp,← mat_comp]; simpa using (f j).2
variable (v) (p:Copies X a A) (q:Copies X b B) (s:SumFrame A B C)
def pen (M:Matrix (Fin b) (Fin a) ℤ):=v.mat (p.mat q M)
lemma limited_pen (M):v.hub.Limited (v.pen p q M):=(v.ok _).limited
variable {v}
lemma Holds.img {x:v.raw.pt X} {w} {z:v.raw.pt A} {u}
  (h:Holds (q.rep x) w) (k:Holds z u) (M):
  Holds (Law.img p q s x z M) (push (v.pen p q M) u⊔w):=by
 have t:=((k.blk s h).act (s.shearIso (p.mat q M))).proj s.swap
 simp [pair,show s.swap.fst=s.snd from rfl] at t
 rw [← mat_comp,← mat_comp,← mat_comp,← mat_comp] at t
 simp at t
 rw [mat_id,push_one] at t
 exact t
lemma Holds.stack {x:v.raw.pt X} {w} (h:Holds x w)
  {f:Fin a → v.raw.pt X} {g} (k : ∀ i,Holds (f i) (g i)):
  Holds (Law.stack x f) (Law.stack w g):=by
 induction a with
 | zero => rw [Law.stack,Law.stack]; exact h
 | succ _ ih =>
   rw [Law.stack,Law.stack]
   exact (k 0).sup (ih (fun i => k i.succ))
structure Test (v:Venue J K G R) (L:Law) (h:ℝ)
  (p:Copies X L.a A) (q:Copies X L.b B)
  (x:v.Bands X) (u:v.Bands A) (y:v.Bands B):Prop where
 pos:0<h
 hx:Ready v.axis (v.lot B) x
 hu:Ready v.axis (v.lot B) u
 hy:v.Valid B y
 input i:push (v.mat (p.π i)) u≤raise h x
 output i:push (v.mat (q.ι i)) x≤y
 sub i:push (v.pen p q (L.M i)) u≤y
lemma obeys_test (L:Law) (hk:0≤L.k)
  (bound : ∀ {h X A B} {p:Copies X L.a A} {q:Copies X L.b B}
   {x u y},v.Test L h p q x u y →
    curve v.axis (v.lot B) u (v.pen p q L.W) y (-L.k*h)≤L.c*h*wt X):
  v.raw.Obeys L:=by
 intro X A B C p q s x z h hp _ hz
 have xx:=Seat.holds (v:=v) x
 have zz:=Seat.holds (v:=v) z
 obtain ⟨d,hd,kd⟩:=xx.rep p
 obtain ⟨w,hw,kw⟩:=xx.rep q
 let u:=Seat.rep z⊓raise h d
 have hu:Holds z u:=by
  simpa only [inf_eq_left.mpr hz] using zz.inf (hd.shift h)
 let f i:=push (v.pen p q (L.M i)) u⊔w
 let y:=Law.stack w f
 have hy:Holds (L.den p q s x z) y:=
  hw.stack (fun i => hw.img p q s hu (L.M i))
 obtain ⟨wy,fy⟩:=(Law.stack_le w f y).mp le_rfl
 have t:v.Test L h p q (Seat.rep x) u y:=by
  refine ⟨hp,?_,?_,hy.ok,fun i => ?_,fun i => (kw i).1.trans wy,
   fun i => le_sup_left.trans (fy i)⟩
  · rw [← v.lot_eq q.gd]; exact xx.ok
  · rw [← v.lot_eq q.gd,v.lot_eq p.gd]; exact hu.ok
  · refine (push_mono _ (show u≤raise h d from inf_le_right)).trans ?_
    rw [push_raise]; exact raise_mono _ (kd i).2
 have hn:Holds (L.num p q s x z h)
   (y⊔push (v.pen p q L.W) (raise (-L.k*h) u)):=by
  have m:=hy.sup ((hw.img p q s hu L.W).shift (-L.k*h))
  have g:raise (-L.k*h) w≤y:=
   ((hw.ok.raise_le (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hp.le)).trans_eq
    hw.ok.raise_zero).trans wy
  rw [raise_sup,← push_raise,← sup_assoc,sup_eq_left.mpr (le_sup_of_le_left g)] at m
  exact m
 rw [hn.vol,hy.vol,← sub_div]
 apply le_of_mul_le_mul_right _ (wt_pos X)
 rw [mul_assoc,← q.wt_eq,div_mul_cancel₀ _ (wt_pos B).ne']
 exact bound t
section
variable (v)
lemma pen_eq (M):
  v.pen p q M =
   ∑ k, ∑ j,(↑(M k j):J → K)•((Mat.mm (v.mat (q.ι k)) (v.mat (p.π j)))):=by
 rw [pen,Copies.mat,Finset.sum_comm,map_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [mat_comp,map_sum,sum_mm]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [map_zsmul,← Int.cast_smul_eq_zsmul (J → K),smul_mm]
lemma pen_ratio (M D W) (t:ℤ)
  (e : ∀ k j,M k j=D k j+t*W k j):
  v.pen p q M=v.pen p q D+(t:J → K)•v.pen p q W:=by
 simp only [pen_eq,e,Int.cast_add,Int.cast_mul,add_smul,mul_smul,
  Finset.sum_add_distrib,Finset.smul_sum]
lemma pen_multiple (M W) (n:ℕ)
  (e : ∀ k j,M k j=(n:ℤ)*W k j):
  v.pen p q M=(n:J → K)•v.pen p q W:=by
 simp only [pen_eq,e,Int.cast_mul,Int.cast_natCast,mul_smul,Finset.smul_sum]
def readMap := ∑ j,(Mat.mm (v.mat (p.π j)) ((slot (v.shape A) j).tr))
def writeMap := ∑ k,(Mat.mm (slot (v.shape B) k) (v.mat (q.ι k)))
def relay:=(Mat.mm (v.writeMap q) (v.readMap p))
lemma limited_read:v.hub.Limited (v.readMap p):=
 (Hub.OK.sum (fun j => (v.ok _).mm (v.hub.ok_slot j).tr) _).limited
lemma limited_write:v.hub.Limited (v.writeMap q):=
 (Hub.OK.sum (fun k => (v.hub.ok_slot k).mm (v.ok _)) _).limited
lemma limited_relay:v.hub.Limited (v.relay p q):=
 (v.limited_write q).mm (v.limited_read p)
lemma read_slot (i):(Mat.mm (v.readMap p) (slot (v.shape A) i))=v.mat (p.π i):=by
 simp [readMap,apply_ite (mm _)]
lemma slot_write (i):(Mat.mm ((slot (v.shape B) i).tr) (v.writeMap q))=v.mat (q.ι i):=by
 rw [writeMap,mm_sum]
 simp_rw [← mm_assoc,tr_slot]
 rw [Finset.sum_eq_single i]
 · simp
 · intro _ _ h; simp [Ne.symm h]
 · simp
end
end Venue
section
variable {J K α β:Type} [Field K] [Fintype α] [Fintype β]
def cloth (M:Matrix α β ℤ):Mat (gray α:Shape J) (gray β) K:=
 fun _ => Matrix.of fun i j => ↑(M i j)
lemma ink_cloth (M:Matrix α β ℤ) (i j):
  (ink (cloth M) i j:J → K) = ↑(M i j):=by funext; simp [ink,cloth]
lemma ok_cloth (m:Hub J K) (M:Matrix α β ℤ):
  m.OK (cloth M):=Hub.ok_of_ev (.of_forall (fun _ _ _ => logVal_int ..))
end
namespace Venue
open H2 CategoryTheory
variable {I J K R:Type} [Nonempty I] [Field K] {G:Menu I} [CommRing R] [CharZero R]
 {X A B C:G.rig R}
variable {v:Venue J K G R} {a b:ℕ}
lemma relay_pen (v:Venue J K G R) (p:Copies X a A) (q:Copies X b B) (M):
  Pulse.catchMat (slot _) (slot _) (v.relay p q) (cloth M)=v.pen p q M:=by
 rw [Pulse.catchMat,relay,pen_eq]
 refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
 rw [ink_cloth,mm_assoc,read_slot,← mm_assoc,slot_write]
namespace Test
variable {L:Law} {h:ℝ} {p:Copies X L.a A} {q:Copies X L.b B}
 {x u y} (t:v.Test L h p q x u y)
include t
lemma relay {d} (hd:0<d):
  earnings v.axis (v.lot B) d (batch u (Fin L.a)) (v.relay p q)
   (batch (raise h y) (Fin L.b))≤wt X:=by
 have hy:=t.hy.raise h
 refine le_trans (earnings.via (t.hu.batch _) (t.hx.raise h) (hy.batch _)
  (v.limited_read _) (v.limited_write _) ?_ (r:=0) ?_ hd) ?_
 · apply push_sum (f:=fun j => _)
   intro j; rw [← push_push]
   exact (push_mono _ (t.hu.tr_slot_le j)).trans (t.input j)
 · rw [(t.hx.raise h).raise_zero]
   apply push_sum
   intro k; rw [← push_push,push_raise]
   exact (push_mono _ (raise_mono _ (t.output k))).trans (hy.slot_le k)
 · rw [← v.lot_eq q.gd,v.size_wt]; simp
lemma cheap (i) {d} (hd:0<d):
  earnings v.axis (v.lot B) d u (v.pen p q (L.M i)) (raise h y) ≤
   wt X*(Real.exp (-h/d)*L.b):=by
 rw [← one_mm (v.pen p q (L.M i))]
 apply (earnings.via t.hu t.hy (t.hy.raise h) (v.limited_pen ..)
  (v.hub.limited_one _) (t.sub i) (r:=h) (by simp) hd).trans
 rw [v.size_wt,q.wt_eq]; exact le_of_eq (by ring)
end Test
end Venue
end CurveBSD.BSD.H.Row
end
section
open Filter
namespace CurveBSD.BSD.H.Row.Pinboard
open Pulse Mat
open scoped Classical
variable {J K I:Type} [Field K] {m:Hub J K} {r:Pulse m}
 {P Q R P' Q':Slot} {A B C D:Shape J}
 {F:Col m A} {G:Col m B} {H:Col m C} {L:Col m D}
open Flat Filter Strip Sheet
open scoped ENNReal Topology
variable {Z:Type} [Fintype I] (g:Stereo m Z) (r:Pulse m) (S:Format Z I)
abbrev sample (x:I → Mat A B K) (j:J):Ten Z K:=
 .of (((Format.leg (g.inc 0) (A j)).prod S).prod (Format.leg (g.inc r.remote) (B j)))
  fun t => x t.1.2 j t.1.1 t.2
lemma play_sample (x:I → Mat A B K):
    g.play r S x=weight m.u r.d 0 (fun j => g.p j (sample g r S x j)):=by
  rw [g.play_eq,Market.taste,Market.w]
  let f:=(Deck.leg (g.inc 0) A).prod (Stereo.shelf S)
  let b:=Deck.leg (g.inc r.remote) B
  congr 1
  funext j
  apply (g.p j).iso
  exact { toFun:=fun t => t,invFun:=fun t => t,agrees_iff:=Iff.rfl
          val_eq:=fun t => (f.pad_apply b (tray x) j t.1 t.2).symm }
abbrev repeatFmt (n:ℕ):=Format.pi (fun _:Fin n => S)
private lemma weight_nsmul (x:J → WithBot ℝ) (n:ℕ):
  weight m.u r.d 0 (fun j => n•x j)=weight m.u r.d 0 x^n:=by
 refine tendsto_nhds_unique (weight_lim ..)
  ((ENNReal.Tendsto.pow (weight_lim ..)).congr (fun j => ?_))
 simp only [Pi.zero_apply,neg_zero,WithBot.coe_zero,add_zero]
 induction n with
 | zero => simp
 | succ n ih => rw [pow_succ,ih,succ_nsmul,fire_add]
lemma play_repeats (x:I → Mat A B K) (n:ℕ):
    g.play r (repeatFmt S n) (repeats x n)=g.play r S x^n:=by
  rw [play_sample,play_sample,← weight_nsmul]
  congr 1; funext j; rw [← TF.pow]
  apply (g.p j).iso
  refine { toFun:=fun t i => ((t.1.1 i,t.1.2 i),t.2 i)
           invFun:=fun f => ((fun i => (f i).1.1,fun i => (f i).1.2),fun i => (f i).2)
           agrees_iff := ?_,val_eq := ?_ }
  · exact ⟨fun h => ⟨⟨fun e => funext (fun i => (h i).1.1 e),fun i => (h i).1.2⟩,
      fun e => funext (fun i => (h i).2 e)⟩,
      fun h i => ⟨⟨fun e => congrFun (h.1.1 e) i,h.1.2 i⟩,fun e => congrFun (h.2 e) i⟩⟩
  · intro; rw [Ten.pow_val]; rfl
private def orderRows (n:ℕ) (A:Shape J):
  Reindex (words n A*marker (lanes n)) (marker (lanes n)*words n A):=fun _ =>
 { toFun:=fun p => (p.2,p.1∘p.2.symm)
   invFun:=fun p => (p.2∘p.1,p.1)
   left_inv:=fun _ => Prod.ext (by funext; simp) rfl
   right_inv:=fun _ => Prod.ext rfl (by funext; simp) }
private lemma free_order (m:Hub J K) (n:ℕ) (A:Shape J):
  ((m.here (marker (lanes n))).prod (m.here (words n A))).Free
   (bindTag (lanes n) (m.here (words n A))) ((orderRows n A).mat K):=by
 simpa using (m.free_prod_here ..).mm
  ((m.ok_mat (orderRows n A)).free.mm (m.free_prod_here ..).tr)
variable {r} {x:I → Mat A B K}
omit [Fintype I] in
private lemma shuffle (h:r.Sound (m.here A) (m.here B) x)
  (n:ℕ) (c:Fin n → I) (j:J) (a b):
  unpin (roll h n) c j a b =
   ((Mat.kron 1 (repeats x n c))) j (orderRows n A j a) (orderRows n B j b):=by
 obtain ⟨a,e⟩:=a; obtain ⟨b,f⟩:=b
 change straight x n (numbered e f c) j a b=_
 have:(numbered e f c).wire=Equiv.refl _ ↔ e=f:=by
  constructor
  · intro h; apply Equiv.ext; intro i
    have t:(numbered e f c).wire i=i:=by rw [h]; rfl
    exact f.symm_apply_eq.mp t
  · rintro rfl; simp [numbered]
 simp [straight,this,orderRows,Matrix.one_apply]
 split
 · subst f; simp [repeats,numbered]
   exact Fintype.prod_equiv e _ _ (fun i => by simp)
 · simp
lemma bid_identity (r:Pulse m) (I:Type) [Fintype I]:
  r.bid (m.here (gray I)) (m.here (gray I)) 1=Fintype.card I:=by
 have z:=rate_mass (m:=m) (e:=rev r.axis) r.pos (Lot.fits_gray I)
 rw [Lot.size_eq (c:=Fintype.card I) (fun j => (mul_one _).symm),
  Plane.base,rate_span r.pos,tr_one,one_mm] at z
 have e:tariff (1:Lot J).val r.d=0:=by
  funext j; unfold tariff; change r.d*Real.log ((1:ℕ):ℝ)=0; simp
 simpa only [e,bid,remote,ENNReal.ofReal_natCast] using z
private lemma bid_marker (r:Pulse m) (P:Slot):
  r.bid (m.here (marker P)) (m.here (marker P)) 1=(Fintype.card P).factorial:=by
 unfold marker; rw [bid_identity,Fintype.card_perm]
lemma soundings_roll (hx:r.Sound (m.here A) (m.here B) x)
  (fin:g.play r S x ≠ ∞) (n:ℕ):
  soundings (P:=lanes n) g (repeatFmt S n) (roll hx n) =
   n.factorial*g.play r S x^n:=by
 refine (g.perm r (repeatFmt S n) (free_order m n A) (free_order m n B)
  (unpin (roll hx n)) (fun c => Mat.kron 1 (repeats x n c)) (shuffle hx n)).trans ?_
 have h:=play_repeats g r S x n
 unfold Stereo.play at h
 rw [g.cross,bid_marker,h]
 · rw [show Fintype.card (lanes n)=n from Fintype.card_fin _]; rfl
 · constructor; rw [bid_marker]; simp
 · rw [h]; exact ENNReal.pow_ne_top fin
private lemma soundings_aux (hx:r.Sound (m.here A) (m.here B) x)
  (fin:g.play r S x ≠ ∞) {c} (h:r.FiniteBid H L c) (n:ℕ):
  soundings (P:=lanes n) g (repeatFmt S n) (withOld h (roll hx n)) =
   n.factorial*(g.play r S x^n*r.bid H L c):=by
 rw [soundings_old,soundings_roll _ _ _ fin]
 · ring
 · rw [soundings_roll _ _ _ fin]
   exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top fin)
lemma protect {y} (hx:r.Sound (m.here A) (m.here B) x)
  (hy:r.Sound (m.here C) (m.here D) y)
  (op:Opens (m.here C) (m.here D) y)
  {a b:ℝ} (ha:0≤a) (hb:0<b)
  (xv:g.play r S x=ENNReal.ofReal a) (yv:g.play r S y≤ENNReal.ofReal b):
  ∃ q:Score r I,q (edge hy).cl≤1∧a/b≤q (edge hx).cl:=by
 refine score ⟨edge_one hx,edge_one hy,opens_make hy op,by positivity,?_⟩
 have xf:g.play r S x ≠ ∞ := by rw [xv]; simp
 have yf:g.play r S y ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top yv
 rintro _ _ _ _ hu hv n bound
 obtain ⟨u⟩:=(show Priced _ _ from hu)
 obtain ⟨v⟩:=(show Priced _ _ from hv)
 have e:(withOld u (roll hx n)).cl≤(withOld v (roll hy n)).cl:=by
  simpa [mul_comm] using bound
 have k:=soundings_mono (P:=lanes n) g (repeatFmt S n) e
 rw [soundings_aux g S hx xf,soundings_aux g S hy yf,xv] at k
 have kw:=k.trans (mul_le_mul_right (mul_le_mul_left (pow_le_pow_left' yv n) _) _)
 have kw':=(ENNReal.mul_le_mul_iff_right (by positivity) (by simp)).mp kw
 have cost:=ENNReal.toReal_mono
  (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) v.ne) kw'
 rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (b^n)]
 simpa [ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb.le,val] using cost
lemma tuner {y} (hx:r.Sound (m.here A) (m.here B) x)
  (hy:r.Sound (m.here C) (m.here D) y)
  (op:Opens (m.here C) (m.here D) y)
  {a b:ℝ} (ha:0≤a) (hb:0<b)
  (xv:g.play r S x=ENNReal.ofReal a) (yv:g.play r S y≤ENNReal.ofReal b):
  ∃ t:r.Tune I,
   a/b≤t.price (m.here A) (m.here B) x ∧
   t.price (m.here C) (m.here D) y≤1:=by
 obtain ⟨q,h,k⟩:=protect g S hx hy op ha hb xv yv
 exact ⟨q.tune,by rw [q.tune_price hx]; exact k,by rw [q.tune_price hy]; exact h⟩
end CurveBSD.BSD.H.Row.Pinboard
end
namespace CurveBSD.BSD.P2.GPencilData
open Common
open scoped PowerSeries
variable {X:Curve (AlgebraicClosure ℚ)} {L:LineBundle X.toSch}
 {x y:L.Section} (G:GPencilData X L x y)
lemma order_eq (d:ℕ) (s:(L^d).Section) (p:X.pts (AlgebraicClosure ℚ)):
  s.order p=(G.taylor p d s).order:=
 s.order_param (G.param p) _
variable {F:Type} [Field F] (i:AlgebraicClosure ℚ →+* F)
def basisBC (d:ℕ):
  Module.Basis (G.P.HMon d) F ((L.bc i)^d).Section:=
 LineBundle.basisBC i (G.basis d)
@[simp] theorem basisBC_apply (d:ℕ) (m:G.P.HMon d):
  G.basisBC i d m=(G.basis d m).bc i:=LineBundle.basisBC_apply ..
end GPencilData
section
open Common Common.LineBundle
open scoped PowerSeries
namespace GPencilData
variable {X:Curve (AlgebraicClosure ℚ)} {L:LineBundle X.toSch}
 {x y:L.Section} (G:GPencilData X L x y)
def uSec (d:ℕ):(L^d).Section →ₗ[(AlgebraicClosure ℚ)] G.P.USec:=
 G.P.uEquiv.symm.toLinearMap ∘ₗ G.P.inflate d ∘ₗ (G.sections d).symm.toLinearMap
variable {d:ℕ}
lemma uni_uSec (s:(L^d).Section):
  (G.uSec d s).uni=G.P.inflate d ((G.sections d).symm s):=
 G.P.uEquiv.apply_symm_apply _
lemma pure_uSec (s:(L^d).Section):
  (G.uSec d s).Pure (fun _ => d):=by
 rw [← Sec.pure_uni_iff,uni_uSec]
 exact G.P.pure_inflate _ _
lemma exists_uSec {s:G.P.USec} (hs:s.Pure (fun _ => d)):
  ∃ t,G.uSec d t=s:=by
 refine ⟨G.sections d (fun m => s.uni m.1),Sec.uni_injective _ ?_⟩
 rw [uni_uSec,LinearEquiv.symm_apply_apply]
 exact G.P.inflate_of_pure _ ((Sec.pure_uni_iff ..).mpr hs)
lemma uExpansion_uSec (p:X.pts (AlgebraicClosure ℚ)) (s:(L^d).Section):
  G.P.uExpansion (G.points p) (G.uSec d s)=G.taylor p d s:=by
 rw [Pencil.uExpansion_apply,uni_uSec, ← G.taylor_sections,LinearEquiv.apply_symm_apply]
lemma order_uSec (p:X.pts (AlgebraicClosure ℚ)) (s:(L^d).Section):
  (G.P.uExpansion (G.points p) (G.uSec d s)).order=s.order p:=by
 rw [uExpansion_uSec,G.order_eq]
lemma uSec_gmul {m n:ℕ} (s:(L^m).Section) (t:(L^n).Section):
  G.uSec (m+n) (s.gmul t)=G.uSec m s*G.uSec n t:=by
 obtain ⟨r,hr⟩:=G.exists_uSec (d:=m+n) ((G.pure_uSec s).mul (G.pure_uSec t))
 rw [← hr]
 let p:=G.points.symm Classical.ofNonempty
 apply congrArg
 apply G.taylor_injective p
 nth_rw 2 [← uExpansion_uSec]
 rw [hr,map_mul,uExpansion_uSec,uExpansion_uSec]
 exact Total.read_gmul ⟨(G.param p).arc,G.frame p⟩ s t
lemma isFull:G.P.IsFull:=by
 intro n m s t hs ht _ h
 rw [add_comm] at ht
 obtain ⟨s,rfl⟩:=G.exists_uSec hs
 obtain ⟨t,rfl⟩:=G.exists_uSec ht
 let e:=Iso.powAdd L m n
 obtain ⟨u,hu⟩:=Section.divides (s:=s) (e.symm.sections t) fun p => by
  rw [Iso.order_sections, ← G.order_uSec, ← G.order_uSec]
  exact h _
 have ht:t=s.gmul u:=by
  change t=e.sections _
  rw [← hu,Iso.symm_sections,LinearEquiv.apply_symm_apply]
 exact ⟨_,G.pure_uSec u,by rw [ht,uSec_gmul,mul_comm]⟩
end GPencilData
lemma Pencil.IsGeom.isFull {P:Pencil} (h:P.IsGeom):P.IsFull:=by
 obtain ⟨G,rfl⟩:=h
 exact G.isFull
end
end CurveBSD.BSD.P2
section
open CategoryTheory
namespace CurveBSD.BSD.P2
open Common Module PencilBG LineBundle CategoryTheory
private lemma pencil_ext {P Q:Pencil} (e:P.toPencilData=Q.toPencilData):
  P=Q:=by
 cases P; cases Q; cases e; rfl
lemma Pencil.line_isGeom_impl:Pencil.line.IsGeom:=by
 obtain ⟨A,h⟩:=line_geo
 exact ⟨A.bundle,pencil_ext h⟩
variable {F:Type} [Field F] (i:F →+* AlgebraicClosure ℚ)
 {X:Curve F} {L:LineBundle X.toSch} {x y:L.Section}
structure DefinedBasis (X:Curve F) (L:LineBundle X.toSch) (x y:L.Section) where
 G:GPencilData (X.bc i) (L.bc i) (x.bc i) (y.bc i)
 split (g:G.P.Gen):(L^G.P.start g).Section
 bc (g):(split g).bc i=G.split g
 basis (d:ℕ):Basis (G.P.HMon d) F (L^d).Section
 eq (d:ℕ) (m:G.P.HMon d):
  basis d m =
   ((split m.1.gen).gmul (x.pow m.1.x)).gmul' (y.pow m.1.y) m.2
namespace DefinedBasis
variable {i} (B:DefinedBasis i X L x y)
end DefinedBasis
end CurveBSD.BSD.P2
end
end
section
open Filter
namespace CurveBSD
open Filter Topology Set
namespace BSD.P2.Primary.Transport
open SharedCat Score
variable {u:Ultrafilter ℕ} {X:ℕ → Type*}
  [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
  [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
  {Y:Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
  {tr:Transport u X Y}
  {x x' : ∀ n,X n} {y y':Y} {f : ∀ n,Score (X n)} {a:ℝ}
def Mark (tr:Transport u X Y) (z:tr.Z) (y:Y):=
 ∃ f,tr.Rec f∧(tr.bar f).level 0=z∧(tr.send f).level 0=y
lemma Rec.mark (hf:tr.Rec f) (a):
  tr.Mark ((tr.bar f).level a) ((tr.send f).level a):=by
 refine ⟨_,hf.shift (-a),?_,?_⟩
 · simp [tr.bar_shift hf.uniform]
 · simp [tr.send_shift hf.uniform]
namespace Mark
variable {z z':tr.Z}
lemma size_eq (h:tr.Mark z y):size y=size z:=by
 obtain ⟨_,hf,rfl,rfl⟩:=h
 exact hf.size_level _
lemma inf (h:tr.Mark z y) (h':tr.Mark z' y'):tr.Mark (z⊓z') (y⊓y'):=by
 obtain ⟨_,hf,rfl,rfl⟩:=h
 obtain ⟨_,hg,rfl,rfl⟩:=h'
 exact ⟨_,hf.inf hg,by rw [tr.bar_inf hf.uniform hg.uniform]; rfl,
  by rw [tr.send_inf hf hg]; rfl⟩
lemma le (h:tr.Mark z y) (h':tr.Mark z' y') (hz:z≤z'):y≤y':=by
 apply inf_eq_left.mp
 apply eq_of_le_of_size_eq inf_le_left
 rw [(h.inf h').size_eq,h.size_eq,inf_eq_left.mpr hz]
end Mark
lemma Pair.mark (h:tr.Pair x y):tr.Mark (tr.cut x) y:=by
 obtain ⟨_,hf,_,e,rfl⟩:=h
 exact ⟨_,hf,e,rfl⟩
lemma Pair.tendsto (h:tr.Pair x y):Tendsto (fun n => size (x n)) ↑u (𝓝 (size y)):=
 h.mark.size_eq.symm ▸ tr.tendsto x
lemma Pair.size_eq (h:tr.Pair x y) {b} (hb : ∀ᶠ n in u,size (x n)=b):
  size y=b:=
 tendsto_nhds_unique h.tendsto
  (tendsto_const_nhds.congr' (hb.mono fun _ => Eq.symm))
lemma Pair.le (h:tr.Pair x y) (h':tr.Pair x' y')
  (hx : ∀ᶠ n in u,x n≤x' n):y≤y':=
 h.mark.le h'.mark (tr.cut_mono hx)
lemma Pair.eq (h:tr.Pair x y) (h':tr.Pair x' y')
  (hx : ∀ᶠ n in u,x n=x' n):y=y':=
 le_antisymm (h.le h' (hx.mono fun _ => Eq.le)) (h'.le h (hx.mono fun _ => Eq.ge))
lemma Pair.congr (h:tr.Pair x y) (hx : ∀ᶠ n in u,x n=x' n):tr.Pair x' y:=by
 obtain ⟨_,hf,e,E,rfl⟩:=h
 refine ⟨_,hf,?_,E.trans (tr.cut_congr hx),rfl⟩
 filter_upwards [hx,e] with n hn
 rw [hn]
 exact id
lemma Pair.inf (h:tr.Pair x y) (h':tr.Pair x' y'):
  tr.Pair (fun n => x n⊓x' n) (y⊓y'):=by
 obtain ⟨_,hf,e,E,rfl⟩:=h
 obtain ⟨_,hg,d,D,rfl⟩:=h'
 refine ⟨_,hf.inf hg,?_,?_,by rw [tr.send_inf hf hg]; rfl⟩
 · filter_upwards [e,d] with n hn hn'
   exact ⟨inf_le_of_left_le hn.1,by rw [level_inf,hn.2,hn'.2]⟩
 · rw [tr.bar_inf hf.uniform hg.uniform,level_inf,E,D,tr.cut_inf]
def Lever (tr:Transport u X Y) (x : ∀ n,X n) (y:Y):=
 ∃ f,tr.Rec f ∧
  (∀ᶠ n in u,(f n).Split) ∧
  (∀ᶠ n in u,f n≤0∧(f n).level 0=x n) ∧
  (tr.bar f).level 0=tr.cut x ∧
  (tr.send f).level 0=y
lemma Lever.pair (h:tr.Lever x y):tr.Pair x y:=by
 obtain ⟨_,hf,_,h⟩:=h; exact ⟨_,hf,h⟩
lemma Rec.lever (hf:tr.Rec f)
  (hs : ∀ᶠ n in u,(f n).Split)
  (m:ℝ → ℝ) (hm : ∀ᶠ n in u, ∀ t,size ((f n).level t)=m t)
  (hx : ∀ᶠ n in u,(f n).level a=x n):
  tr.Lever x ((tr.send f).level a):=by
 refine ⟨_,(hf.shift (-a)).inf (.zero tr), ?_, ?_, ?_, ?_⟩
 · filter_upwards [hs] with n hn t
   rcases le_or_gt t 0 with h|h
   · simp [h]; exact hn _
   · simp [h.not_ge]; exact ⟨_,isCompl_bot_top⟩
 · filter_upwards [hx] with n hn
   exact ⟨inf_le_right,by simpa⟩
 · rw [tr.bar_inf (hf.uniform.shift _) .zero]
   simp [tr.bar_shift hf.uniform]
   exact (tr.level_bar_stable hf.uniform m hm a).1.symm.trans (tr.cut_congr hx)
 · rw [tr.send_inf (hf.shift _) (.zero tr)]
   simp [tr.send_shift hf.uniform]
lemma Pair.bot (tr:Transport u X Y):tr.Pair (fun _ => ⊥) ⊥:=by
 refine ⟨_,.const tr (-1),.of_forall fun _ => ⟨const_mono (by norm_num),by simp⟩,
  by simp [tr.cut_bot],by simp⟩
lemma Lever.top (tr:Transport u X Y):tr.Lever (fun _ => ⊤) ⊤:=
 ⟨_, .zero tr, .of_forall fun _ _ => by
   rw [level_zero]; split
   · exact ⟨_,isCompl_top_bot⟩
   · exact ⟨_,isCompl_bot_top⟩,
  .of_forall fun _ => ⟨le_rfl,by simp⟩,by simp [tr.cut_top],by simp⟩
variable {M:Type*}
private lemma rank_mask (F:Option M → Score Y)
  (hb : ∀ i,(F i).Bounded) (hg:(F none).level 0⊓y=y')
  (e:Term M) (b):
  Tendsto (fun k => size (((Term.maskWith (.atom none) (fun i => .atom (some i)) e k).eval
   (fun i => (F i).restrict y)).level b)) atTop
   (𝓝 (size ((e.eval (fun i => (F (some i)).restrict y')).level b))):=by
 have hle:y'≤y:=hg ▸ inf_le_right
 let φ:Iic y' → Iic y:=fun x => ⟨x,le_trans x.prop hle⟩
 have enc:IsEnlargement φ:=⟨rfl,fun _ _ => rfl,fun _ _ => rfl,
  (show Isometry φ from fun _ _ => rfl).continuous⟩
 exact (continuous_size.tendsto _).comp ((e.masked_maskWith enc
  (w:=fun i => (F i).restrict y) (Z := .atom none)
  (k:=fun i => .atom (some i))
  (Subtype.ext hg)
  (fun i _ => (hb (some i)).map (isMap_restrict _))
  (fun i _ t => Subtype.ext (show ((F (some i)).level t⊓y)⊓y'=_ by
   rw [inf_assoc,inf_eq_right.mpr hle]; rfl))).tendsto b)
private lemma Lever.rank (h:tr.Lever x y)
  (z:M → ∀ n,Score (X n)) (hz : ∀ i,tr.Rec (z i))
  (hs : ∀ e:Term M, ∀ᶠ n in u,
   (e.eval (fun i => (z i n).restrict (x n))).Split)
  (e:Term M) (b):
  size ((e.eval (fun i => (tr.send (z i)).restrict y)).level b) =
   size ((e.eval (fun i => (tr.bar (z i)).restrict (tr.cut x))).level b):=by
 obtain ⟨R,hR,hs',hr,hp,rfl⟩:=h
 rw [← hp]
 refine (tr.boost R hR (hr.mono fun _ => And.left) hs'
  ((tr.cut_congr (hr.mono fun _ => And.right)).trans hp.symm)
  z hz ?_ e e).1 b
 intro e
 filter_upwards [hr,hs e] with n hn hn'
 rwa [hn.2]
lemma Lever.law {r:Term M → ℝ → ℝ} (h:tr.Lever x y)
  (z:Option M → ∀ n,Score (X n))
  (hz : ∀ i,tr.Rec (z i))
  (hs : ∀ e:Term (Option M), ∀ᶠ n in u,
   (e.eval (fun i => (z i n).restrict (x n))).Split)
  (gate:(tr.bar (z none)).level 0⊓tr.cut x=tr.cut x')
  (hp:tr.Pair x' y')
  (g : ∀ n,M → Score (Iic (x' n)))
  (hr : ∀ e:Term M, ∀ᶠ n in u, ∀ a,size ((e.eval (g n)).level a)=r e a)
  (hl : ∀ i, ∀ᶠ n in u,(z (some i) n).restrict (x' n)=g n i)
  {d:M → ℝ → Y}
  (hd : ∀ i a,tr.Pair (fun n => (g n i).level a) (d i a)):
  Law r y' d:=by
 have gate':(tr.send (z none)).level 0⊓y=y':=by
  have q:=((hz none).mark 0).inf h.pair.mark
  exact le_antisymm (q.le hp.mark gate.le) (hp.mark.le q gate.ge)
 let F i:=(tr.send (z (some i))).restrict y'
 have rank (e:Term M) (a):size ((e.eval F).level a)=r e a:=by
  refine (tendsto_nhds_unique
   (rank_mask _ (fun i => tr.send_bounded (hz i).uniform) gate' e a)
   ((rank_mask _ (fun i => tr.bar_bounded (hz i).uniform) gate e a).congr
    (fun k => (h.rank z hz hs _ _).symm))).trans ?_
  refine (stable_of_tracks
   (Tracks.eval (fun i => (tr.tracks (hz (some i)).uniform).restrict x') e)
   (fun v => tr.tendsto (fun n => (v n).1)) _ ?_ a).2
  filter_upwards [eventually_all.mpr (fun i:e.vars => hl i),hr e] with n hn hn'
  rwa [e.eval_congr (fun i hi => hn ⟨i,hi⟩)]
 refine ⟨F,fun i a => ?_,rank⟩
 symm
 apply eq_of_le_of_size_eq
 · have hq:=(hd i a).mark
   apply le_inf
   · refine hq.le ((hz (some i)).mark a)
      (le_trans ?_ (tr.cut_le_level_bar (hz (some i)).uniform a))
     apply tr.cut_mono
     filter_upwards [hl i] with n hn
     rw [← hn]; exact inf_le_left
   · exact hq.le hp.mark (tr.cut_mono (.of_forall fun n => ((g n i).level a).2))
 · rw [← size_Iic]
   exact ((hd i a).size_eq ((hr (.atom i)).mono fun _ hn => hn a)).trans
    (rank (.atom i) a).symm
end BSD.P2.Primary.Transport
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count Pencil SharedCat Adapt
variable {ι:Type} [Fintype ι]
abbrev Problem.coords [DecidableEq ι] (p:Problem ι) (F:Level):Coords (p.scale F):=
 (p.canvas F).coords p.P p.a
structure Mux (p:Problem ι) (C:ι → ℝ) (F:Level) (S:Finset Nat.Primes) where
 d (i:ι):Drum (p.P i) (p.a i) (C i) F (p.scale F) S
lemma muxed (p:Problem ι) (hp : ∀ i,(p.P i).IsFull):
  ∃ C:ι → ℝ,(∀ i,0<C i) ∧ ∀ᶠ F in atTop,
   ∀ S,Nonempty (Mux p C F S):=by
 choose C pos h using fun i ↦ ready (hp i) (p.a_pos i)
 refine ⟨C,pos,?_⟩
 filter_upwards [eventually_all.mpr h] with F hf S
 exact ⟨⟨fun i ↦ (hf i _ S).some⟩⟩
lemma van_taylor_iff (P:Pencil) (x:P.Point) (n r) (c:Row P n):
  (P.taylor x n r).mulVec c=0 ↔ van x r c:=by
 rw [P.taylor_mulVec_eq_zero_iff,van,P.order_unit,P.uExpansion_apply,Grid.uni_assemble]
variable [DecidableEq ι] {p:Problem ι} {C:ι → ℝ} {F:Level}
 {S:Finset Nat.Primes}
namespace Mux
variable (μ:Mux p C F S)
def loom:Loom ι (p.coords F) where
 reel i:=(μ.d i).reel
 e _:=Equiv.refl _
lemma good:μ.loom.Good F:=fun i ↦ (μ.d i).good
variable (i:ι)
private lemma solo_zero (M:(μ.loom.reel i).EndMat) (n) (c):
  (μ.loom.solo i M n).mulVec c=0 ↔ ∀ m,(M n).mulVec (fun b ↦ c (μ.loom.insert i m b))=0:=by
 constructor
 · intro h m
   funext v
   have e:=congrFun h (μ.loom.insert i m v)
   rw [Loom.solo_mulVec] at e
   exact (congrArg ((M n).mulVec (fun b => c (μ.loom.insert i m b)))
    (μ.loom.get_insert i m v).symm).trans (by simpa only [Loom.insert_insert,Pi.zero_apply] using e)
 · intro h
   funext m
   rw [Loom.solo_mulVec,h m]
   rfl
variable (x:Adapt.Label (p.P i) F)
def head (y:ℝ):(μ.loom.reel i).EndMat:=
 (μ.loom.reel i).head (p.scale F) x y
def solo (y:ℝ):Mat (p.coords F) (p.coords F):=
 μ.loom.solo i (μ.head i x y)
variable {y:ℝ}
lemma detect (hy:y<1):
  ∀ᶠ n in p.u.f, ∀ z,Canvas.Vanish p.P (Canvas.degrees p.P p.a n) i x.val
   (Canvas.rows (p.a i*y) n) z ↔ (μ.solo i x y n).mulVec z=0:=by
 have ht:=mul_lt_of_lt_one_right (show (0:ℝ)<p.a i by exact_mod_cast p.a_pos i) hy
 filter_upwards [Drum.safe (P:=p.P i) (σ:=p.scale F) ht] with n safe z
 have hn:=(μ.d i).data x n
 rw [solo,solo_zero]
 refine forall_congr' fun m ↦ ?_
 rw [van_taylor_iff]
 let c:=fun b ↦ z (μ.loom.insert i m b)
 change van x.val _ c ↔ (μ.head i x y n).mulVec c=0
 let k:=Canvas.rows (p.a i*y) n
 have pick (j):(μ.loom.reel i).Pick (p.scale F) y (n:=n) j ↔ index j<k:=
  or_iff_right hy.not_ge
 refine (hn.toFlag.van_iff_rows (μ.d i).full (r:=k) safe c).trans (Iff.trans ?_ funext_iff.symm)
 refine forall_congr' fun j ↦ ?_
 change (index j<k → _) ↔ μ.head i x y n j ⬝ᵥ c=0
 by_cases hj:index j<k
 · have e:μ.head i x y n j=(μ.d i).J x n j:=
    funext fun _ ↦ ite_eq_left ((pick _).mpr hj)
   rw [e,imp_iff_right hj]
   rfl
 · have e:μ.head i x y n j=0:=
    funext fun _ ↦ ite_eq_right (mt (pick _).mp hj)
   simp [hj,e]
lemma inj_one:Inj (p.scale F) (μ.solo i x 1):=by
 refine .of_forall fun n ↦ ?_
 have hn:=(μ.d i).data x n
 intro a b he
 have h:(μ.solo i x 1 n).mulVec (a-b)=0:=by rw [Matrix.mulVec_sub,he,sub_self]
 rw [solo,solo_zero] at h
 apply sub_eq_zero.mp
 funext m
 have eq:μ.head i x 1 n=(μ.d i).J x n:=by ext; exact ite_eq_left (Or.inl le_rfl)
 have ne:(μ.head i x 1 n).det≠0:=by rw [eq]; exact hn.ne
 have z:(fun b' ↦ (a-b) (μ.loom.insert i m b'))=0:=
  by_contra fun g ↦ ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,g,h m⟩)
 exact (congrArg (a-b) (μ.loom.insert_get i m).symm).trans (congrFun z (μ.loom.e n m i))
lemma widest (y:ℝ):
  (μ.loom.reel i).Costs (p.scale F) F x y (rate x.val (p.a i) (C i) 1):=
 (μ.d i).costs_all x y
end Mux
lemma Register.jet_eq (r:Register p) (μ:Mux p C r.F S) (i) [(p.P i).IsArith]
  (x:Adapt.Label (p.P i) r.F) (hx:(p.P i).GoodPoint x r.F)
  {y:ℝ} (hy:y≤1)
  {V} (cost:(μ.loom.reel i).Costs (p.scale r.F) r.F x y (V-p.W)):
  (r.jet i x).level (p.a i*y) =
   kernelSubobject (r.world.through p.W V (μ.solo i x y)):=by
 have g:Allowed _ r.F (V-p.W) (μ.solo i x y):=μ.loom.solo_allowed i cost
 rcases hy.eq_or_lt with rfl|lt
 · rw [mul_one,r.jet_end hx]
   exact (Subobject.kernel_eq_bot_iff.mpr
    (r.world.mono_through g (μ.inj_one i x))).symm
 rw [r.jet_level,Canvas.jetScore_level (valH _) hx,World.through, ← fmap_kernel]
 exact congrArg (fmap r.world.inc) ((Canvas.jetTest_kernel
  (valH _) (valH _) g.mb (μ.detect i x lt)).jetCut (valH _))
lemma World.flood {σ:Scale} (w:World σ F) [w.Good] (c:Coords σ)
  {u} (hu:0≤u) {J:Type} [Fintype J] (B:J → FreqBox)
  (hd:Pairwise (fun i j ↦ Disjoint (B i).band (B j).band))
  (sum:u ≤ ∑ i,(B i).μ):
  (⨅ i, ⨅ g,w.box c u (B i) g)=⊥:=by
 have h:=World.Good.size_joint (w:=w) c hu (Finset.univ (α:=J×F.G))
  (fun i ↦ B i.1) (fun i ↦ i.2)
  (fun _ _ _ _ ne e ↦ hd (fun f ↦ ne (Prod.ext f e)))
 rw [Fintype.sum_prod_type] at h
 have:(F.degree:ℝ)≠0:=by exact_mod_cast F.degree_pos.ne'
 have card:Fintype.card F.G=F.degree:=by rw [← Nat.card_eq_fintype_card,F.card_G]
 have cancel (t:ℝ):(F.degree:ℝ)*(t/F.degree)=t:=by field_simp
 simp [iInf_prod,card,cancel,posPart_eq_zero.mpr (sub_nonpos.mpr sum)] at h
 exact h
namespace Loom.Thread
variable (r:Register p) {μ:Mux p C r.F S}
 {rateLocal:Option Level → ℝ} {k:ℕ}
 {e:Effects r.Lᵒᵈ (FPlace r.F)} {g:Layout (μ.loom.ink r.F) r.Lᵒᵈ}
 (h:μ.loom.Thread rateLocal k r.world p.W e g)
 (i:ι) [(p.P i).IsArith] (x:Adapt.Label (p.P i) r.F)
 (hx:(p.P i).GoodPoint x r.F)
include h hx
lemma jet_le {y:ι → ℝ} (hy:Cube y) (full : ∀ j,j≠i → y j=1)
  {b:(μ.loom.ink r.F).Labels} (hb:b i=x)
  (c:r.F.G) {B:FreqBox} (hB:B.μ≤p.W):
  (r.jet i x).level (p.a i*y i)≤(g.rect c B b y).ofDual:=by
 subst x
 let z:Adapt.Label (p.P i) r.F:=b i
 let V:=p.W+rate z.val (p.a i) (C i) 1
 have ge:p.W≤V:=le_add_of_nonneg_right
  (rate_nonneg (p.a_pos i).le (μ.d i).Cpos.le zero_le_one)
 have cost:(μ.loom.reel i).Costs r.scale r.F (b i) (y i) (V-p.W):=by
  rw [show V=_ from rfl,add_sub_cancel_left]
  exact μ.widest ..
 rw [h.single c hB b i hy full ge cost,r.jet_eq μ i _ hx (hy.2 i) cost]
 exact kernel_le_pull _ _
lemma le_jet {J:Type} [Fintype J]
  (B:J → FreqBox) (hB : ∀ j,(B j).μ≤p.W)
  (hd:Pairwise (fun i j ↦ Disjoint (B i).band (B j).band))
  (sum:p.W+rate x.val (p.a i) (C i) 1 ≤ ∑ j,(B j).μ)
  {y:ι → ℝ} (hy:Cube y) (full : ∀ j,j≠i → y j=1)
  {U:r.L}
  (le : ∀ j c, ∃ b:(μ.loom.ink r.F).Labels,b i=x∧U≤(g.rect c (B j) b y).ofDual):
  U≤(r.jet i x).level (p.a i*y i):=by
 let V:=p.W+rate x.val (p.a i) (C i) 1
 have ge:p.W≤V:=le_add_of_nonneg_right
  (rate_nonneg (p.a_pos i).le (μ.d i).Cpos.le zero_le_one)
 have cost:(μ.loom.reel i).Costs r.scale r.F x (y i) (V-p.W):=by
  rw [show V=_ from rfl,add_sub_cancel_left]
  exact μ.widest ..
 rw [r.jet_eq μ i x hx (hy.2 i) cost, ← pull_bot, ← push_le_iff_le_pull,
  ← r.world.flood r.coords (p.W_pos.le.trans ge) B hd sum]
 refine le_iInf₂ fun j c ↦ ?_
 obtain ⟨b,hb,hU⟩:=le j c
 subst x
 rw [push_le_iff_le_pull]
 rwa [h.single c (hB _) b i hy full ge cost] at hU
end Loom.Thread
end BSD.P2.Primary
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat Adapt Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {p:Problem ι} {C:ι → ℝ}
lemma tint_frac {F:Level} {t:Tint} (ht:t.Good F):
  ((t.fiber F).card:ℝ)/(Fintype.card F.G)=(t.deg:ℝ)⁻¹:=by
 rw [← Nat.card_eq_fintype_card,F.card_G]
 let B:FreqBox:=Classical.ofNonempty
 have h:=congrArg Pole.width (Tint.tiling_tiles ht B).eq_sum
 rw [B.width_pole] at h
 simp [Tint.tiles,Finset.sum_image,FreqBox.Tile.width_pole] at h
 apply mul_left_cancel₀ B.μ_pos.ne'
 rw [← div_eq_mul_inv,h]
 ring
structure Prep (p:Problem ι) (C:ι → ℝ) where
 F:Level
 S:Finset Nat.Primes
 μ:Mux p C F S
 s:Showcase (μ.loom.ink F)
namespace Prep
variable (D:Prep p C)
abbrev ink:=D.μ.loom.ink D.F
abbrev scale:=p.scale D.F
abbrev coords:=p.coords D.F
def Ready (r:Option Level → ℝ) (k N:ℕ) (δ:ℝ):=
 ∀ (w:World D.scale D.F) {e:w.Display D.coords p.W},
  w.Displays r k e → ∀ {g},D.μ.loom.Thread r k w p.W e g → D.s.Good g e p.W N δ
def Tests (i) (x:(p.P i).Point):Prop:=
 ∃ y:Adapt.Label (p.P i) D.F,y.val=x∧(fun _ ↦ y)∈D.s.tests i
def TestsTint (t:Tint):Prop:=t.fiber D.F∈D.s.tints
def dye (i) (x:(p.P i).Point):Adapt.Label (p.P i) D.F:=
 if h:D.Tests i x then h.choose else (Classical.ofNonempty:D.ink.Label i)
lemma dye_spec (i x) (h:D.Tests i x):
  (D.dye i x).val=x∧(fun _ ↦ D.dye i x)∈D.s.tests i:=by
 have hd:D.dye i x=h.choose:=by unfold dye; exact dif_pos h
 rw [hd]
 exact h.choose_spec
def blot (B:FreqBox) (t:Tint) (k:ι → ℝ) (x : ∀ i,(p.P i).Point):Blob D.ink:=
 ⟨B,t.fiber D.F,fun i _ ↦ D.dye i (x i),k⟩
lemma blot_OK {B:FreqBox} (hB:B.μ≤p.W) (t:Tint)
  {k:ι → ℝ} (hk : ∀ i,0<k i) (x):(D.blot B t k x).OK p.W:=
 ⟨hB,fun i ↦ (hk i).le⟩
end Prep
structure Cover (D:ℕ → Prep p C):Prop where
 grows:Tendsto (fun n ↦ (D n).F) atTop atTop
 tests (i x) : ∀ᶠ n in atTop,(D n).Tests i x
 tint (t) : ∀ᶠ n in atTop,(D n).TestsTint t
def Preparation (p:Problem ι) (r:Option Level → ℝ) (k:ℕ):=
 ∃ (C:ι → ℝ) (D:ℕ → Prep p C) (δ:ℝ),Cover D∧0<δ ∧
  ∀ᶠ n in atTop,(D n).Ready r k n δ
structure Scene (p:Problem ι) (C:ι → ℝ) extends Prep p C where
 world:World (p.scale F) F
 [good:world.Good]
 r:Option Level → ℝ
 num:ℕ
 e:world.Display (p.coords F) p.W
 g:Layout (μ.loom.ink F) (Subobject (world.tape (p.coords F) p.W))ᵒᵈ
 thread:μ.loom.Thread r num world p.W e g
namespace Scene
noncomputable instance projection2045L108p1:BsdAux.TypeOf (@good) := @good
variable (D:Scene p C)
abbrev reg:Register p:=⟨D.F,D.world⟩
abbrev L:=D.reg.L
def flash (A:ℝ) (a:Blob D.ink):Score D.L:=
 ((D.g.simplex a).op.shift 1).scale A
variable {A:ℝ} (hA:0<A) {a:Blob D.ink} (ha:a.OK p.W)
include hA
lemma flash_le (a):D.flash A a≤Score.const A:=by
 have h:=(Score.op_le_op ..).mpr (D.g.simplex_nonneg a)
 rw [Score.op_zero,Score.zero_eq] at h
 have h':=Score.scale_mono A (Score.shift_mono h (le_refl (1:ℝ)))
 rw [Score.shift_const,Score.scale_const hA.le,zero_add,mul_one] at h'
 exact h'
include ha
lemma le_flash {U:D.L} {y:ℝ} (hy:y≤1):
  U≤(D.flash A a).level (A*y) ↔
   ∀ q:a.Piece,1-y<q.val → U≤(D.g.piece q).ofDual:=by
 rw [flash,Score.level_scale _ hA,mul_div_cancel_left₀ _ hA.ne',Score.level_shift,
  Score.level_op,neg_sub,D.g.simplex_strict ha (sub_nonneg.mpr hy)]
 change (⨆ q:a.Piece, ⨆ (_:1-y<q.val),D.g.piece q)≤OrderDual.toDual U ↔ _
 exact iSup₂_le_iff
omit ha
variable {J:Type} [Fintype J] [Nonempty J]
lemma approx {f:Score D.L} (hf:0≤f) (hf':f≤Score.const A)
  (a:J → Blob D.ink) (ha : ∀ j,(a j).OK p.W)
  {ε:ℝ} (hε:0<ε)
  (lo : ∀ y∈Set.Ioc (0:ℝ) 1, ∀ j (q:(a j).Piece),1-y<q.val →
   f.level (A*y)≤(D.g.piece q).ofDual)
  (hi : ∀ y∈Set.Ioc (0:ℝ) 1, ∀ U:D.L,
   (∀ j (q:(a j).Piece),1-y-ε/A<q.val → U≤(D.g.piece q).ofDual) →
   U≤f.level (A*y)):
  let g:=univ.inf' univ_nonempty (fun j ↦ D.flash A (a j))
  f≤g.shift ε∧g≤f.shift ε:=by
 intro g
 constructor
 · suffices h:f≤g from by simpa using Score.shift_mono h hε.le
   apply le_inf'
   intro j _ t
   by_cases ht:t≤A
   · have hy:t/A≤1:=(div_le_one hA).mpr ht
     rw [← mul_div_cancel₀ t hA.ne',D.le_flash hA (ha _) hy]
     intro q hq
     exact lo _ ⟨by linarith only [hq,q.val_lt_one (ha j)],hy⟩ _ q hq
   · exact (hf' t).trans (by simp [ht])
 · have hg (j):g≤D.flash A (a j):=inf'_le _ (mem_univ j)
   intro t
   rw [Score.level_shift]
   by_cases ht:t≤A
   · rcases le_or_gt (t-ε) 0 with he|he
     · exact le_trans (by simp [he]) (hf (t-ε))
     · have hy:(t-ε)/A∈Set.Ioc (0:ℝ) 1:=
        ⟨div_pos he hA,(div_le_one hA).mpr ((sub_le_self _ hε.le).trans ht)⟩
       rw [← mul_div_cancel₀ (t-ε) hA.ne']
       refine hi _ hy _ (fun j q hq ↦ ?_)
       have h:g.level t≤(D.flash A (a j)).level (A*(t/A)):=by
        rw [mul_div_cancel₀ _ hA.ne']; exact hg j t
       exact (D.le_flash hA (ha j) ((div_le_one hA).mpr ht)).mp h q (by
        rwa [sub_div, ← sub_add,add_sub_cancel_right] at hq)
   · have h:g≤Score.const A:=(hg Classical.ofNonempty).trans (D.flash_le hA _)
     exact (h t).trans (by simp [ht])
end Scene
variable {D:ℕ → Scene p C} {u:Ultrafilter ℕ} {Y:Type} [CompleteLattice Y]
 [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
 {tr:Transport u (fun n ↦ (D n).L) Y}
structure Yields (D:ℕ → Scene p C) (tr:Transport u (fun n ↦ (D n).L) Y):Prop where
 cover:Cover (fun n ↦ (D n).toPrep)
 le:(u:Filter ℕ)≤atTop
 reaches:Reaches tr (fun n ↦ (D n).g) (fun n ↦ (D n).s) p.W
namespace Yields
lemma rec_flash (h:Yields D tr) (A)
  {B:FreqBox} (hB:B.μ≤p.W) (t:Tint)
  {k:ι → ℝ} (hk : ∀ i,0<k i) (x):
  tr.Rec (fun n ↦ (D n).flash A ((D n).blot B t k x)):=by
 apply Transport.Rec.scale
 apply Transport.Rec.shift
 apply h.reaches _ B k hk (t.deg:ℝ)⁻¹ (by have:=t.cast_deg_pos; positivity)
 have H : ∀ᶠ n in atTop, ∀ i,(D n).Tests i (x i):=
  eventually_all.mpr fun i ↦ h.cover.tests i (x i)
 filter_upwards [H,h.cover.tint t,h.cover.grows.eventually t.good_eventually] with n hx ht hg
 exact ⟨⟨ht,fun i ↦ ((D n).dye_spec i _ (hx i)).2⟩,(D n).blot_OK hB t hk _,rfl,rfl,tint_frac hg⟩
lemma rec_batch (h:Yields D tr) (A) {J:Type} [Fintype J] [Nonempty J]
  (B:J → FreqBox) (hB : ∀ j,(B j).μ≤p.W) (t:J → Tint)
  {k:ι → ℝ} (hk : ∀ i,0<k i) (x):
  tr.Rec (fun n ↦ univ.inf' univ_nonempty
   (fun j ↦ (D n).flash A ((D n).blot (B j) (t j) k x))):=
 Transport.Rec.inf' tr _ _ (fun j n ↦ (D n).flash A ((D n).blot (B j) (t j) k x))
  (fun j _ ↦ h.rec_flash A (hB j) _ hk x)
end Yields
omit [LinearOrder ι] in
lemma exists_flat {ε:ℝ} (he:0<ε):
  ∃ k:ι → ℝ,(∀ i,0<k i) ∧ ∑ i,k i<ε:=by
 refine ⟨fun _ ↦ ε/(Fintype.card ι+1:ℝ),fun _ ↦ by positivity,?_⟩
 simp only [sum_const,card_univ,nsmul_eq_mul, ← mul_div_assoc]
 rw [div_lt_iff₀ (by positivity)]
 linarith
end BSD.P2.Primary
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat Adapt Finset
variable {ι:Type} [Fintype ι] [LinearOrder ι] {p:Problem ι} {C:ι → ℝ}
open FreqBox
private def tip (B:FreqBox) {s:ℝ} (hs:0<s):=
 B.resize (s*B.h) (mul_pos hs B.pos)
private lemma tip_le (B:FreqBox) {s:ℝ} (hs:0<s) (hs':s≤1):
  tip B hs≤B:=
 (resize_le_self ..).mpr (mul_le_of_le_one_left B.pos.le hs')
private lemma tip_frac (B:FreqBox) {s:ℝ} (hs:0<s):
  (tip B hs).h/B.h=s:=
 mul_div_cancel_right₀ s B.pos.ne'
private lemma fill (V:ℝ) {W s:ℝ} (hw:0<W) (hs:0<s):
  ∃ (J:Type) (_:Fintype J) (_:Nonempty J) (B:J → FreqBox),
   (∀ j,(B j).μ≤W)∧Pairwise (fun i j ↦ Disjoint (B i).band (B j).band) ∧
   V ≤ ∑ i,(tip (B i) hs).μ:=by
 obtain ⟨n,hn⟩:=exists_nat_gt (V/(s*W))
 let B (i:Fin (n+1)):=FreqBox.ofLen i.val 0.5 (2*W)
  (by norm_num) (by norm_num) (by positivity)
 refine ⟨Fin (n+1),inferInstance,inferInstance,B,?_,?_,?_⟩
 · intro i; apply le_of_eq; simp [μ,B]; ring
 · have sep {i j:Fin (n+1)} (h:i<j):(B i).y≤(B j).x:=by
    have:(i.val:ℝ)+1≤j.val:=by exact_mod_cast (show i.val+1≤j.val from h)
    change (i.val:ℝ)+0.5≤j.val
    linarith only [this]
   intro i j ne
   rw [band_disjoint]
   exact (lt_or_gt_of_ne ne).imp sep sep
 · have cost (i):(tip (B i) hs).μ=s*W:=by
    simp [μ,tip,B]; ring
   simp only [cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   rw [← div_le_iff₀ (by positivity)]
   push_cast
   linarith only [hn]
private lemma jet_flat (i:ι) {s:ℝ} (hs:0<s):
  ∃ k:ι → ℝ,(∀ j,0<k j)∧k i=1 ∧
   ∀ y:ι → ℝ,Cube y → (∑ j,k j*y j)<y i+s:=by
 obtain ⟨k,pos,sum⟩:=exists_flat (ι:=ι) hs
 refine ⟨fun j ↦ if j=i then 1 else k j,
  fun j ↦ by beta_reduce; split; exact zero_lt_one; exact pos _,ite_eq_left rfl,fun y hy ↦ ?_⟩
 calc
  _ ≤ ∑ j,((if j=i then y i else 0)+k j):=by
   apply sum_le_sum
   intro j _
   beta_reduce
   split
   · subst j; simpa using (pos i).le
   · rw [zero_add]; exact mul_le_of_le_one_right (pos _).le (hy.2 _)
  _<_:=by simpa [sum_add_distrib]
omit [Fintype ι] in
private lemma ray (i:ι) {y:ℝ} (hy:y∈Set.Ioc (0:ℝ) 1):
  ∃ z:ι → ℝ,z i=y∧Cube z ∧ ∀ j,j≠i → z j=1:=by
 refine ⟨fun j ↦ if j=i then y else 1,ite_eq_left rfl,⟨fun j ↦ ?_,fun j ↦ ?_⟩,fun _ h ↦ ite_eq_right h⟩
 · beta_reduce; split; exact hy.1.le; exact zero_le_one
 · beta_reduce; split; exact hy.2; exact le_rfl
namespace Scene
private lemma jet_batch (D:Scene p C)
  (i:ι) [(p.P i).IsArith] (x : ∀ i,(p.P i).Point)
  (hx:(p.P i).GoodPoint (x i) D.F) (ht:D.Tests i (x i))
  {ε:ℝ} (he:0<ε) {s:ℝ} (hs:0<s) (hs':s≤1) (hs'':s+s≤ε/p.a i)
  {k:ι → ℝ} (hk : ∀ j,0<k j) (hki:k i=1)
  (flat : ∀ y:ι → ℝ,Cube y → (∑ j,k j*y j)<y i+s)
  {J:Type} [Fintype J] [Nonempty J]
  (B:J → FreqBox) (hB : ∀ j,(B j).μ≤p.W)
  (hd:Pairwise (fun i j ↦ Disjoint (B i).band (B j).band))
  (sum:p.W+rate (x i) (p.a i) (C i) 1 ≤ ∑ j,(tip (B j) hs).μ):
  let f:=D.reg.jet i (x i)
  let g:=univ.inf' univ_nonempty
   (fun j ↦ D.flash (p.a i) (D.blot (B j) .all k x))
  f≤g.shift ε∧g≤f.shift ε:=by
 let a (j):=D.blot (B j) .all k x
 have ha (j):(a j).OK p.W:=D.blot_OK (hB j) _ hk x
 let ℓ:=D.dye i (x i)
 have eq:x i=ℓ.val:=(D.dye_spec i _ ht).1.symm
 rw [eq] at hx sum ⊢
 have hA:(0:ℝ)<p.a i:=by exact_mod_cast p.a_pos i
 apply D.approx hA (D.reg.jet_nonneg hx) (D.reg.jet_le hx) a ha he
 · intro y hy j q hq
   change 1-y<1-q.B.h/(B j).h - ∑ t,k t*q.y t at hq
   have qi:q.y i<y:=by
    have h:k i*q.y i ≤ ∑ t,k t*q.y t:=
     single_le_sum (fun t _ ↦ mul_nonneg (hk t).le (q.cube.1 t)) (mem_univ i)
    rw [hki,one_mul] at h
    linarith only [hq,h,div_pos q.B.pos (B j).pos]
   obtain ⟨z,hz,cube,full⟩:=ray i hy
   rw [← hz]
   have le:q.y≤z:=by
    intro t
    by_cases h:t=i
    · subst t; exact qi.le.trans hz.ge
    · exact (q.cube.2 t).trans (full _ h).ge
   have hb:=q.usable (ha j)
   refine le_trans (D.thread.jet_le D.reg i ℓ hx cube full
    (b:=(a j).labels q.c) rfl q.c hb) ?_
   exact D.thread.good.rect_le q.c le_rfl hb q.cube.1 le cube.2 (fun _ _ ↦ rfl)
 · intro y hy U hU
   obtain ⟨z,hz,cube,full⟩:=ray i hy
   rw [← hz]
   refine D.thread.le_jet D.reg i ℓ hx (fun j ↦ tip (B j) hs)
    (fun j ↦ (μ_mono (tip_le _ hs hs')).trans (hB j)) hd sum cube full ?_
   intro j c
   let q:(a j).Piece:=⟨c,tip (B j) hs,z,Tint.mem_fiber_all c,tip_le _ hs hs',cube⟩
   refine ⟨(a j).labels c,rfl,hU j q ?_⟩
   change _<1-(tip (B j) hs).h/(B j).h - ∑ t,k t*z t
   rw [tip_frac]
   linarith only [flat z cube,hz,hs'']
end Scene
variable {D:ℕ → Scene p C} {u:Ultrafilter ℕ} {Y:Type} [CompleteLattice Y]
 [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
 {tr:Transport u (fun n ↦ (D n).L) Y}
lemma Yields.jet_all (h:Yields D tr) (i) [(p.P i).IsArith]
  (x : ∀ i,(p.P i).Point):tr.Rec (fun n ↦ (D n).reg.jet i (x i)):=by
 have hx : ∀ᶠ n in u,(p.P i).GoodPoint (x i) (D n).F:=
  h.le (h.cover.grows.eventually ((p.P i).eventually_goodPoint _))
 have ht : ∀ᶠ n in u,(D n).Tests i (x i):=h.le (h.cover.tests i _)
 refine Transport.Rec.of_approx ⟨0,p.a i,?_⟩
  (.of_forall fun _ ↦ Register.jet_split _ _ _) (fun ε he ↦ ?_)
 · filter_upwards [hx] with n hn
   exact ⟨(D n).reg.jet_nonneg hn,(D n).reg.jet_le hn⟩
 have hA:(0:ℝ)<p.a i:=by exact_mod_cast p.a_pos i
 obtain ⟨s,hs,hss⟩ := exists_between (show (0:ℝ) < min 1 (ε / p.a i / 2) by positivity)
 obtain ⟨hs',hs''⟩:=le_min_iff.mp hss.le
 replace hs'':s+s≤ε/p.a i:=by linarith only [hs'']
 obtain ⟨k,hk,hki,flat⟩:=jet_flat i hs
 obtain ⟨J,_,_,B,hB,hd,sum⟩:=fill (p.W+rate (x i) (p.a i) (C i) 1) p.W_pos hs
 refine ⟨_,h.rec_batch (p.a i) B hB (fun _ ↦ .all) hk x,?_⟩
 filter_upwards [hx,ht] with n hn hm
 exact (D n).jet_batch i x hn hm he hs hs' hs'' hk hki flat B hB hd sum
lemma Yields.jet (h:Yields D tr) (i) [(p.P i).IsArith] (x):
  tr.Rec (fun n ↦ (D n).reg.jet i x):=by
 simpa using h.jet_all i (Function.update (fun _ ↦ Classical.ofNonempty) i x)
namespace Register
variable (r:Register p) {E:Level}
 {s:Finset (Tile E)}
private lemma tileEq (he:E≤r.F) {y:ℝ} (hy:0≤y) (hs:s.Nonempty):
  let D:=y•s.sup' hs Tile.pole
  0≤D∧D.AtLevel r.F∧r.cut D = ⨅ i∈s,r.cut (y•i.pole):=by
 have h0 (i:Tile E):0≤y•i.pole:=smul_nonneg hy i.pole_nonneg
 have hf (i:Tile E):=(i.atLevel_pole.mono he).smul y
 induction hs using Finset.Nonempty.cons_induction with
 | singleton i =>
    simp only [sup'_singleton]
    exact ⟨h0 i,hf i,by simp⟩
 | cons i s hi hs ih =>
    have sm (A B:Pole):y•(A⊔B)=y•A⊔y•B:=by
     apply Pole.ext; intro x
     exact mul_max_of_nonneg _ _ hy
    dsimp only
    simp_rw [cons_eq_insert,sup'_insert hs,sm]
    refine ⟨(h0 i).trans le_sup_left,(hf i).sup ih.2.1,?_⟩
    rw [r.cut_sup (h0 i) (hf i) ih.1 ih.2.1,ih.2.2]
    apply eq_of_forall_le_iff; simp [or_imp,forall_and]
private def shade {E:Level} (i:Tile E):=Tint.single E i.g
private lemma depth_tile (he:E≤r.F)
  {d:Pole} (hd:0<d) (hf:d.AtLevel r.F)
  {A:ℝ} (hA:0<A) (hs:s.Nonempty) (ht:Tiling s (A•d))
  {y:ℝ} (hy:0<y) (U:r.L):
  U≤(r.depth d).level (A*y) ↔ ∀ i:s, ∀ c∈(shade i.val).fiber r.F,
   U≤r.world.box r.coords p.W (tip i.val.slot hy) c:=by
 rw [r.depth_level hd hf,posPart_eq_self.mpr (mul_pos hA hy).le,mul_comm A,
  ← smul_smul,ht.eq_sup' hs,(r.tileEq he hy.le hs).2.2,le_iInf₂_iff,
  Subtype.forall]
 refine forall₂_congr fun i _ ↦ ?_
 rw [Tile.pole,smul_pole _ _ hy,cut,
  r.world.cut_dye _ p.W_pos.le _ (show (Tint.single E i.g).Good r.F from he),
  World.dye,le_iInf₂_iff]
 rfl
end Register
open Register (shade)
lemma Yields.anchor (h:Yields D tr)
  {d:Pole} (hanc:d.IsAnchor) (hd:0<d):
  tr.Rec (fun n ↦ (D n).reg.depth d):=by
 let A:=p.W/d.width
 have hA:0<A:=div_pos p.W_pos (Pole.width_pos hd)
 obtain ⟨E,hE⟩:=d.exists_atLevel
 have hi : ∀ᶠ n in u,E≤(D n).F:=
  h.le (h.cover.grows.eventually (eventually_ge_atTop E))
 refine Transport.Rec.of_approx ⟨0,A,?_⟩ ?_ (fun ε hε ↦ ?_)
 · filter_upwards [hi] with n hn
   exact ⟨(D n).reg.depth_nonneg hd (hE.mono hn),(D n).reg.depth_le hd (hE.mono hn)⟩
 · filter_upwards [hi] with n hn
   exact (D n).reg.depth_split hd (hE.mono hn)
 have hpos:0<A•d:=
  lt_of_le_of_ne' (smul_nonneg hA.le hd.le) (smul_ne_zero hA.ne' hd.ne')
 obtain ⟨s,ht,hB⟩:=exists_tiling_small hpos.le (hanc.smul A) (hE.smul A) p.W_pos
 have hs:=ht.nonempty hpos.ne'
 have:Nonempty (↥s):=hs.to_subtype
 obtain ⟨k,hk,sum⟩:=exists_flat (ι:=ι) (div_pos hε hA)
 let x (i):(p.P i).Point:=Classical.ofNonempty
 refine ⟨_,h.rec_batch A (fun i:s ↦ i.val.slot) (fun i ↦ hB _ i.property)
  (fun i ↦ shade i.val) hk x,?_⟩
 filter_upwards [hi] with n hn
 let a (i:s):=(D n).blot i.val.slot (shade i.val) k x
 have ha (i):(a i).OK p.W:=(D n).blot_OK (hB _ i.property) _ hk _
 have hf:=hE.mono hn
 apply (D n).approx hA ((D n).reg.depth_nonneg hd hf) ((D n).reg.depth_le hd hf) a ha hε
 · intro y hy i q hq
   have sub:q.B≤tip i.val.slot hy.1:=by
    refine ⟨q.sub.1,?_⟩
    change _≤y*i.val.slot.h
    rw [← div_le_iff₀ i.val.slot.pos]
    have nn:0 ≤ ∑ j,k j*q.y j:=
     sum_nonneg (fun j _ ↦ mul_nonneg (hk j).le (q.cube.1 j))
    change 1-y<1-q.B.h/i.val.slot.h - ∑ j,k j*q.y j at hq
    linarith only [hq,nn]
   have us:=(μ_mono (tip_le _ hy.1 hy.2)).trans (hB _ i.property)
   have le:=((D n).reg.depth_tile hn hd hf hA hs ht hy.1 _).mp le_rfl i _ q.mem
   rw [← (D n).thread.col _ us] at le
   exact le.trans ((D n).thread.good.rect_le_col q.c sub us _ q.cube)
 · intro y hy U hU
   refine ((D n).reg.depth_tile hn hd hf hA hs ht hy.1 _).mpr fun i c hc ↦ ?_
   let q:(a i).Piece:=⟨c,tip i.val.slot hy.1,1,hc,tip_le _ hy.1 hy.2,cube_one⟩
   have us:=(μ_mono (tip_le _ hy.1 hy.2)).trans (hB _ i.property)
   rw [← (D n).thread.col c us, ← (D n).thread.good.rect_one c us ((a i).labels c)]
   apply hU i q
   change _<1-(tip i.val.slot hy.1).h/i.val.slot.h - ∑ j,k j*1
   simpa [tip_frac]
end BSD.P2.Primary
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.P2.Assembly
open Primary SharedCat
variable {ι:Type} [Fintype ι] [DecidableEq ι] {p:Problem ι}
  {r:Option Level → ℝ}
structure Lab (p:Problem ι) (r:Option Level → ℝ) where
 j:ι
 line:Pencil.line=p.P j
 reg:ℕ → Register p
 tests (n):(reg n).world.Local r (reg n).coords
 u:Ultrafilter ℕ
 grows:Tendsto (fun n => (reg n).F) ↑u atTop
 Y:Type
 [lat:CompleteLattice Y]
 [met:MetricSpace Y]
 [ll:LengthLattice Y]
 [cp:CompleteSpace Y]
 tr:Transport u (fun n => (reg n).L) Y
 receives:tr.Receives (fun n => (reg n).loc)
 jet (i x):tr.Rec (fun n => (reg n).jet i x)
 anchor {d:Pole} (h:d.IsAnchor) (hd:0<d):tr.Rec (fun n => (reg n).depth d)
noncomputable instance projection2081L40p1:BsdAux.TypeOf (@Lab.lat) := @Lab.lat
noncomputable instance projection2081L40p2:BsdAux.TypeOf (@Lab.met) := @Lab.met
noncomputable instance projection2081L40p3:BsdAux.TypeOf (@Lab.ll) := @Lab.ll
noncomputable instance projection2081L40p4:BsdAux.TypeOf (@Lab.cp) := @Lab.cp
lemma splitCut (R:Register p) {A B:Pole} (ha:A.IsPin) (hb:B.IsAnchor):
  R.cut (A+B)=R.cut A⊓R.cut B:=by
 simp [Register.cut,World.cut,ha.pin_eq,hb.anchor_eq,ha.anchor_eq,hb.pin_eq,
  World.anchor_zero,World.pin_zero]
namespace Lab
variable (l:Lab p r)
open Classical in
def sheet:Table p.P l.Y where
 cut A:=if A=0 then ⊤ else (l.tr.send (fun n => (l.reg n).depth A)).level 1
 jet i x:=(l.tr.send (fun n => (l.reg n).jet i x)).level
lemma sheet_zero:l.sheet.cut 0=⊤:=by simp [sheet]
lemma growsPole (A:Pole) : ∀ᶠ n in l.u,A.AtLevel (l.reg n).F:=
 l.grows.eventually A.eventually_atLevel
lemma growsMarker [∀ i,(p.P i).IsArith] (m:Marker p.P):
  ∀ᶠ n in l.u,m.AtLevel (l.reg n).F:=by
 cases m with
 | pin d => exact (l.growsPole d).mono fun _ h _ => h
 | jet i x => exact l.grows.eventually ((p.P i).eventually_goodPoint x)
variable {A:Pole}
lemma split_depth (ha:0<A):
  ∀ᶠ n in l.u,((l.reg n).depth A).Split:=
 (l.growsPole A).mono fun _ h => Register.depth_split _ ha h
lemma uniform_depth (ha:0<A):
  Uniform l.u (fun n => (l.reg n).depth A):=
 ⟨0,_,(l.growsPole A).mono fun _ h =>
  ⟨Register.depth_nonneg _ ha h,Register.depth_le _ ha h⟩⟩
lemma lever_depth (ha:0<A) (hr:l.tr.Rec (fun n => (l.reg n).depth A)) (a:ℝ):
  l.tr.Lever (fun n => (l.reg n).cut (a⁺ • A))
   ((l.tr.send (fun n => (l.reg n).depth A)).level a):=by
 refine hr.lever (l.split_depth ha) (fun t => (p.W-(t⁺ • A).width)⁺) ?_ ?_
 · filter_upwards [l.growsPole A] with n hn t
   rw [(l.reg n).depth_level ha hn]
   exact Register.size_cut _ (smul_nonneg (posPart_nonneg _) ha.le) (hn.smul _)
 · exact (l.growsPole A).mono fun _ h => Register.depth_level _ ha h _
end Lab
end BSD.P2.Assembly
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory Limits SharedCat CurveBSD.BSD.P2.Count CountCat Filter Topology
namespace Canvas
variable {ι κ:Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
abbrev slice (C:Canvas) (P:ι → Pencil) (a:ι → ℚ) (i:ι) (t:ℝ):=
 C.window P a i (Rows.rows C t)
abbrev blade (C:Canvas) (P:ι → Pencil) (a:ι → ℚ) (i:ι) (t:ℝ)
  (x:(P i).Point):Mat (C.coords P a) (C.slice P a i t):=
 fun n => matrix P a i x n 0 (rows t n)
variable {C D:Canvas} {P:ι → Pencil} {a:ι → ℚ} {i:ι} {x:(P i).Point} {s p q:Pole} {t:ℝ}
lemma blade_kernel [(P i).IsArith] (hx:(P i).GoodPoint x C.F)
  (hp:p.Valid C.F) (hq:q.Valid C.F)
  (h:MatBound (C.scale ι) C.F (q-p) (C.blade P a i t x)):
  (C.jetScore P a p i x).level t =
   kernelSubobject (roomMap _ _ C.F p q (C.blade P a i t x)):=by
 rw [jetScore_level hp hx]
 apply JetTest.jetCut hp
 exact jetTest_kernel hp hq h (Eventually.of_forall fun _ _ => vanish_matrix ..)
lemma blade_bound [(P i).IsArith] (a:ι → ℚ) (t)
  (hx:(P i).GoodPoint x C.F):
  ∃ p:Pole,(∀ L,p.Valid L)∧MatBound (C.scale ι) C.F p (C.blade P a i t x):=by
 obtain ⟨q,hq,-,hm⟩:=matrix_bound a hx t⁺
 obtain ⟨p,hp,-,he⟩:=q.exists_valid_envelope
 have hd:q≤p:=by
  rintro (v|z)
  · exact he v
  · rw [hq.1 z,(hp C.F).1 z]
 exact ⟨p,hp,(hm (.rows _ _) le_rfl (fun _ => 0)).mono hd⟩
structure Carry (R:Copies (C.scale ι) (D.scale κ)) (s:Pole)
  (f:ι → κ) (Q:κ → Pencil) (a:ι → ℚ) (b:κ → ℚ) where
 le:C.F≤D.F
 valid:s.Valid D.F
 width:s.width=0
 vol:volume a⁺ / C.c*R.factor=volume b⁺ / D.c
 move:R.Move (C.coords (Q∘f) a) (D.coords Q b)
 safe {p:Pole}:p.Valid C.F → move.Safe C.F p D.F (p+s)
 faithful:move.Faithful C.F
 blade (i:ι) (t:ℝ):
  ∃ o:R.Move (C.slice (Q∘f) a i t) (D.slice Q b (f i) t),
  (∀ {p:Pole},p.Valid C.F → o.Safe C.F p D.F (p+s))∧o.Faithful C.F ∧
  ∀ x n z,o n (fun j => (C.blade (Q∘f) a i t x n).mulVec (z j)) =
   (D.blade Q b (f i) t x n).mulVec (move n z)
namespace Carry
variable {R:Copies (C.scale ι) (D.scale κ)} {f:ι → κ} {Q:κ → Pencil} {b:κ → ℚ}
variable (A:Carry R s f Q a b)
lemma iso (hp:p.Valid C.F):IsIso (A.move.arrow C.F p D.F (p+s)):=by
 have:=(A.safe hp).mono A.faithful
 apply isIso_of_mono_of_len_le
 rw [R.len_obj,len_obj,len_obj,Pole.width_add,A.width,add_zero,← A.vol]
 exact le_of_eq (by ring)
def transfer (hp:p.Valid C.F):Transfer (C.obj (Q∘f) a p) (D.obj Q b (p+s)):=
 letI:=A.iso hp
 R.transfer (asIso (A.move.arrow C.F p D.F (p+s)))
lemma pin (hp:p.Valid C.F) {d:Pole} (hd:d.Valid C.F) (hn:0<d) (t):
  (A.transfer hp).cut ((pinScore (C.coords (Q∘f) a) C.F p d).level t) =
  (pinScore (D.coords Q b) D.F (p+s) d).level t:=by
 let q:=p-t⁺ • d
 have hq:q.Valid C.F:=hp.sub (hd.smul _)
 have h:q≤p:=depress_le p hn.le t
 rw [pinScore_level hp hd hn,pinScore_level (A.safe hp).output (hd.mono A.le) hn,
  show p+s-t⁺ • d=q+s by dsimp [q]; abel]
 let aq:(A.transfer hp).func.obj (C.obj (Q∘f) a q) ⟶ D.obj Q b (q+s):=
  (A.transfer hq).iso.hom
 haveI:Epi aq:=inferInstanceAs (Epi (A.transfer hq).iso.hom)
 exact (A.transfer hp).cut_image _ _ aq
  ((A.safe hq).incl (A.safe hp) h (add_le_add_left h _))
lemma map (hp:p.Valid C.F):Score.IsMap (A.transfer hp).cut:=
 let T:=A.transfer hp
 .of_continuous T.monotone_cut T.continuous_cut T.cut_bot T.cut_top
variable [∀ j,(Q j).IsArith]
lemma jet (hp:p.Valid C.F) (i:ι) (t:ℝ)
  {x:(Q (f i)).Point} (hx:(Q (f i)).GoodPoint x C.F):
  (A.transfer hp).cut ((C.jetScore (Q∘f) a p i x).level t) =
   (D.jetScore Q b (p+s) (f i) x).level t:=by
 have:((Q∘f) i).IsArith:=by dsimp; infer_instance
 have hy:=hx.mono A.le
 obtain ⟨d,hd,hdm⟩:=blade_bound (P:=Q∘f) (i:=i) a t hx
 obtain ⟨e,he,hem⟩:=blade_bound b t hy
 let q:=p+(d⊔e)
 have hq:q.Valid C.F:=hp.add ((hd _).sup (he _))
 have hl:d≤q-p:=by rw [add_sub_cancel_left]; exact le_sup_left
 have hr:e≤q+s-(p+s):=by rw [add_sub_add_right_eq_sub,add_sub_cancel_left]; exact le_sup_right
 obtain ⟨o,ho,hf,hm⟩:=A.blade i t
 rw [blade_kernel (P:=Q∘f) (i:=i) hx hp hq (hdm.mono hl),
   blade_kernel hy (A.safe hp).output (A.safe hq).output (hem.mono hr)]
 let a':(A.transfer hp).func.obj (room (C.slice (Q∘f) a i t) C.F q) ⟶
   room (D.slice Q b (f i) t) D.F (q+s):=o.arrow C.F q D.F (q+s)
 have:Mono a':=(ho hq).mono hf
 exact (A.transfer hp).cut_kernel _ _ a'
  ((A.safe hp).square (ho hq) (hdm.mono hl) (hem.mono hr) (hm x))
lemma marker (hp:p.Valid C.F) (m:Marker (Q∘f)) (hm:m.AtLevel C.F):
  (C.mark (Q∘f) a p m).map _ (A.map hp) =
   D.mark Q b (p+s) (Marker.map f (fun _ => rfl) m):=by
 cases m with
 | jet i x =>
   apply Score.ext; intro t; rw [Score.level_map]
   exact A.jet hp i t hm
 | pin d =>
   simp only [Marker.map,mark]
   by_cases h:d.IsPin∧0<d
   · apply Score.ext; intro t; rw [Score.level_map]
     exact A.pin hp ⟨h.1,hm h⟩ h.2 t
   · rw [pinScore_eq_zero h,pinScore_eq_zero h,Score.map_zero]
include A in
lemma size_eval (hp:p.Valid C.F) (e:Term (Marker (Q∘f)))
  (he : ∀ m∈e.vars,m.AtLevel C.F) (t:ℝ):
  size (((e.rename (Marker.map f (fun _ => rfl))).eval (D.mark Q b (p+s))).level t) =
   size ((e.eval (C.mark (Q∘f) a p)).level t)*R.factor:=by
 let T:=A.transfer hp
 have hs:
   (e.eval (C.mark (Q∘f) a p)).map _ (A.map hp) =
   (e.rename (Marker.map f (fun _ => rfl))).eval (D.mark Q b (p+s)):=by
  rw [e.map_eval _ _ _ T.cut_inf T.cut_sup,e.eval_rename]
  exact e.eval_congr fun m hm => A.marker hp m (he m hm)
 rw [← hs,Score.level_map]
 exact T.size_cut _
end Carry
end CurveBSD.BSD.P2.Canvas
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Finset Filter Real
open scoped Classical Topology
variable {ι:Type} [Fintype ι]
structure Agenda (p:Problem ι) where
 k:ℕ
 r:Option Level → ℝ
 tariff:0≤r
 C:ι → ℝ
 cpos (i):0<C i
 full (i):(p.P i).IsFull
 L:Level
 table (i):(p.P i).AtLevel L
 mux : ∀ F≥L, ∀ S,Nonempty (Mux p C F S)
 tests (i:ι):Finset (p.P i).Point
 tester (i):(tests i).Nonempty
 based (i) : ∀ x∈tests i,(p.P i).Based x L
 tints:Finset Tint
 good : ∀ t∈tints,t.Good L
 star:Tint.single L 1∈tints
 all:Tint.all∈tints
def priceExp (ι:Type) [Fintype ι] (k:ℕ):=Fintype.card ι*k
def power (d:ℕ):ℝ:=1/(8*(d+1))
def save (ι:Type) [Fintype ι] (k:ℕ):ℝ:=power (priceExp ι k)/4
variable {p:Problem ι} [LinearOrder ι]
def Agenda.Works (A:Agenda p) (N:ℕ):=
 ∃ D:Prep p A.C,D.Ready A.r A.k N (save ι A.k)∧A.L≤D.F ∧
  (∀ i, ∀ x∈A.tests i,D.Tests i x)∧(∀ t∈A.tints,D.TestsTint t)
private lemma diagonal {I X:Type} [SemilatticeSup I] [Nonempty I] [Countable I]
  (P:ℕ → I → X → Prop) (h : ∀ i, ∀ᶠ n in atTop, ∃ x,P n i x):
  ∃ (i:ℕ → I) (x:ℕ → X),Tendsto i atTop atTop ∧ ∀ᶠ n in atTop,P n (i n) (x n):=by
 obtain ⟨a,ha⟩:=exists_seq_tendsto (atTop:Filter I)
 let g n:=Nat.findGreatest (fun j ↦ ∃ x,P n (a j) x) n
 have hg:Tendsto g atTop atTop:=tendsto_atTop.2 fun j ↦
  ((eventually_ge_atTop j).and (h (a j))).mono fun _ h' ↦ Nat.le_findGreatest h'.1 h'.2
 have ev : ∀ᶠ n in atTop, ∃ x,P n (a (g n)) x:=
  (h (a 0)).mono fun n hn ↦ Nat.findGreatest_spec (P:=fun j ↦ ∃ x,P n (a j) x) (Nat.zero_le n) hn
 have:Nonempty X:=by obtain ⟨_,x,_⟩:=ev.exists; exact ⟨x⟩
 exact ⟨a∘g,fun n ↦ Classical.epsilon (P n (a (g n))),ha.comp hg,
  ev.mono fun _ e ↦ Classical.epsilon_spec e⟩
private lemma tint_countable:Countable Tint:=by
 let f:Option ((F:Level)×F.G) → Tint
  | none => .all
  | some ⟨F,g⟩ => .single F g
 apply Function.Surjective.countable (f:=f)
 intro t
 cases t with
 | all => exact ⟨none,rfl⟩
 | single F g => exact ⟨some ⟨F,g⟩,rfl⟩
lemma sufficient (full : ∀ i,(p.P i).IsFull)
  (works : ∀ A:Agenda p, ∀ᶠ n in atTop,A.Works n)
  (r:Option Level → ℝ) (hr:0≤r) (k:ℕ):Preparation p r k:=by
 obtain ⟨C,c,m⟩:=muxed p full
 obtain ⟨F,m⟩:=eventually_atTop.mp m
 let I:=Level×(∀ i,Finset (p.P i).Point)×Finset Tint
 have:=tint_countable
 let P n (b:I) (D:Prep p C):=D.Ready r k n (save ι k)∧b.1≤D.F ∧
  (∀ i, ∀ x∈b.2.1 i,D.Tests i x)∧(∀ t∈b.2.2,D.TestsTint t)
 have ev (b) : ∀ᶠ n in atTop, ∃ D,P n b D:=by
  let X i:=insert Classical.ofNonempty (b.2.1 i)
  have based i : ∀ᶠ L in atTop, ∀ x∈X i,(p.P i).Based x L:=
   (X i).eventually_all.mpr fun x _ ↦ (p.P i).eventually_based x
  obtain ⟨L,ge,f,t,ch,good⟩:=Eventually.exists <|
   (eventually_ge_atTop b.1).and <| (eventually_ge_atTop F).and <|
   (eventually_all.mpr (fun i ↦ (p.P i).eventually_atLevel)).and <|
   (eventually_all.mpr based).and <| b.2.2.eventually_all.mpr fun t _ ↦ t.good_eventually
  let A:Agenda p:=
   ⟨k,r,hr,C,c,full,L,t,fun G h ↦ m G (f.trans h),X,fun i ↦ insert_nonempty ..,ch,
    insert (.single L 1) (insert .all b.2.2),fun z hz ↦ by
     rcases mem_insert.mp hz with rfl|hz
     · exact le_refl L
     rcases mem_insert.mp hz with rfl|hz
     · trivial
     exact good z hz,
    mem_insert_self .., by simp⟩
  filter_upwards [works A] with n hn
  obtain ⟨D,g,h,pts,tt⟩:=hn
  exact ⟨D,g,ge.trans h,fun i x hx ↦ pts i x (mem_insert_of_mem hx),
   fun z hz ↦ tt z (mem_insert_of_mem (mem_insert_of_mem hz))⟩
 obtain ⟨b,D,hb,h⟩:=diagonal P ev
 refine ⟨C,D,save ι k,⟨tendsto_atTop.2 (fun E ↦ ?_),fun i x ↦ ?_,fun t ↦ ?_⟩,
  by unfold save power; positivity,h.mono fun _ hn ↦ hn.1⟩
 · filter_upwards [h,tendsto_atTop.1 hb (E,(fun _ ↦ ∅),∅)] with n hn m
   exact m.1.trans hn.2.1
 · filter_upwards [h,tendsto_atTop.1 hb (F,Function.update (fun _ ↦ ∅) i {x},∅)] with n hn m
   exact hn.2.2.1 i x (m.2.1 i (by simp))
 · filter_upwards [h,tendsto_atTop.1 hb (F,(fun _ ↦ ∅),{t})] with n hn m
   exact hn.2.2.2 t (m.2.2 (mem_singleton_self t))
end CurveBSD.BSD.P2.Primary.Prepare
end
end
