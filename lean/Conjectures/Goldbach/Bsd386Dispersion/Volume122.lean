import Conjectures.Goldbach.Bsd386Dispersion.Volume108
import Conjectures.Goldbach.Bsd386Dispersion.Volume121
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.P2.Tape
open H Splitting CategoryTheory CategoryTheory
variable {A:Arith} [Shifts A] (T:Tape A) {F:Level} {ι:Type*}
def jointKernel (s:Finset ι) (w:ι → Place F) (W:ℝ) (D P:Rx)
  (Q:ι → Rx):Subobject (T.obj W):=
 joint s w (T.lat W D) (fun i ↦ T.sumKernel W D P (Q i))
structure Selection (s:Finset ι) (w:ι → Place F) (W:ℝ) (D P:Rx)
  (Q:ι → Rx):Prop where
 inj:Set.InjOn w s
 prior:D.Reg F
 left:P.Reg F
 square : ∀ i∈s,Square F W D P (Q i)
variable {s:Finset ι} {w:ι → Place F} {W:ℝ} {D P R:Rx} {Q:ι → Rx}
namespace Selection
lemma first (h:Selection s w W D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F):
  Selection s w W D P Q:=
 ⟨h.inj,h.prior,hp,fun i hi ↦ (h.square i hi).first hp hr⟩
lemma second (h:Selection s w W D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F):
  Selection s w W (D+P) R Q:=
 ⟨h.inj,h.prior.add hp,hr,fun i hi ↦ (h.square i hi).second hp hr⟩
variable [H.Good A] [T.Good] [T.Detection]
section
variable (h:Selection s w W D P Q)
include h
lemma admits:Admits s w (T.lat W D) (fun i ↦ T.sumKernel W D P (Q i)):=
 ⟨h.inj,fun i hi ↦ (h.square i hi).full T⟩
omit [T.Detection] in
lemma le_prior:T.lat W (D+P)≤T.lat W D:=
 T.lat_antitone W h.prior.mixed (h.prior.add h.left).mixed
  (le_add_of_nonneg_right h.left.nonneg)
lemma gap:
  dgap (T.lat W D) (T.jointKernel s w W D P Q) =
   ∑ i∈s,P.localContact (Q i) (w i):=by
 have:=H.Good.walk A
 exact ((h.admits T).gap le_rfl).trans (Finset.sum_congr rfl
  fun i hi ↦ (h.square i hi).placeLen_eq T (w i))
lemma pay (d:ι → Depth A) (paid : ∀ i∈s,
  (A.shiftAt F (w i)).localGap ((d i).onSub (T.lat W D)) (T.sumKernel W D P (Q i))=0):
  (∑ i∈s,d i).onSub (T.lat W D)≤T.jointKernel s w W D P Q:=by
 have:=H.Good.walk A
 apply (h.admits T).inside (Depth.onSub_le ..)
 intro i hi
 refine le_antisymm (le_trans ?_ (paid i hi).le) (Shift.localGap_nonneg ..)
 have le:d i ≤ ∑ j∈s,d j:=Finset.single_le_sum (fun _ _ ↦ Depth.nonneg _) hi
 refine Shift.localGap_left _ ?_ (Depth.onSub_anti le _)
 rw [Depth.liftCut_onSub]
 exact (h.square i hi).full T
end
lemma above (h:Selection s w W D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F):
  T.lat W (D+P)⊔T.jointKernel s w W D (P+R) Q=T.jointKernel s w W D P Q:=by
 have:=H.Good.walk A
 rw [jointKernel,(h.admits T).joint_sup ((h.first hp hr).le_prior T)]
 exact joint_congr (fun i hi ↦ (h.square i hi).sum_first T hp hr)
lemma below (h:Selection s w W D (P+R) Q) (hp:P.Reg F) (hr:R.Reg F):
  T.lat W (D+P)⊓T.jointKernel s w W D (P+R) Q=T.jointKernel s w W (D+P) R Q:=by
 have:=H.Good.walk A
 rw [jointKernel,(h.admits T).joint_inf ((h.first hp hr).le_prior T)]
 exact joint_congr (fun i hi ↦ (h.square i hi).sum_second T hp hr)
end Selection
lemma Square.joint_all [H.Good A] [T.Good] [T.Detection] {q:Rx}
  (h:Square F W D P q) (V:Finset (Place F))
  (off : ∀ v∉V,P.localContact q v=0):
  T.jointKernel V id W D P (fun _ ↦ q)=T.sumKernel W D P q:=by
 have:=H.Good.walk A
 apply joint_exhausted (Function.injective_id.injOn) (h.full T) (h.sum_le T)
 refine HasSum.unique ?_ (h.exhausted T)
 refine hasSum_sum_of_ne_finset_zero (fun v hv ↦ ?_)
 exact (h.placeLen_eq T v).trans (off v hv)
end CurveBSD.BSD.P2.Tape
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H.Sync
open CAT H2 CategoryTheory MonoidalCategory Topology Filter Filter
open BSD.P2.Count (Scale)
variable {σ:Scale}
private lemma coil_limit
  {X Y:Device (Label σ)}
  {c:ℝ → X.Family} {d:ℝ → Y.Family}
  (h:Device.Coil (Set.Ici 0) d)
  (f:ℝ → ∀ A,X.pt A → Y.pt A)
  (lim : ∀ ⦃A⦄ (x y:X.pt A),
   Tendsto (fun t => dist (f t A x) (f t A y)/t) atTop (𝓝 (dist x y)))
  (act : ∀ ⦃A B⦄ (e:A ≅ B) x t,f t B ((BSD.H2.Device.act _ e x))=(BSD.H2.Device.act _ e (f t A x)))
  (ten : ∀ ⦃A B⦄ x y t,f t (A ⊗ B) ((BSD.H2.Device.ten _ x y))=(BSD.H2.Device.ten _ (f t A x) (f t B y)))
  (fc : ∀ A s, 0 ≤ s → ∀ t, 0 ≤ t → f t A (c s A) = d (t*s) A) :
  Device.Coil (Set.Ici 0) c:=by
 have inj {A} {x y:X.pt A}
   (h : ∀ t,0≤t → f t A x=f t A y):x=y:=
  dist_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq (lim x y) tendsto_const_nhds
   ((eventually_ge_atTop 0).mono fun t ht => by dsimp; rw [h _ ht,dist_self,zero_div]))
 refine ⟨fun s hs => ⟨fun e => inj fun t ht => ?_,fun A B => inj fun t ht => ?_⟩,?_,?_⟩
 · rw [act,fc _ _ hs _ ht,fc _ _ hs _ ht]
   exact (h.coherent _ (mul_nonneg ht hs)).act e
 · rw [ten,fc _ _ hs _ ht,fc _ _ hs _ ht,fc _ _ hs _ ht]
   exact (h.coherent _ (mul_nonneg ht hs)).tensor ..
 · intro s r hs hr hl A B g
   refine inj fun t ht => ?_
   rw [act,ten,fc _ _ hs _ ht,fc _ _ hr _ ht]
   exact h.control (mul_nonneg ht hs) (mul_nonneg ht hr)
    (mul_le_mul_of_nonneg_left hl ht) g
 · intro s hs A B C a b x
   apply le_of_tendsto_of_tendsto (lim _ _) ((lim _ _).const_mul 4)
   filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
   rw [act,act,ten,ten,fc _ _ hs _ ht,fc _ _ hs _ ht,← mul_div_assoc]
   exact div_le_div_of_nonneg_right (h.ea _ (mul_nonneg ht hs) a b _) ht
namespace Bowl
variable {R:Rig} (D:Bowl R) (m:D.Ink) (L:Assignment R σ)
private lemma coil
  {c:ℝ → (L.dev (D.mixSpace m)).Family}
  (d : ∀ i w,ℝ → (L.dev (D.X i w)).Family)
  (hd : ∀ i w,Device.Coil (Set.Ici 0) (d i w))
  (hc : ∀ t,0≤t → ∀ A,Sung (c t A) (fun i w => d i w t A)):
  Device.Coil (Set.Ici 0) c where
 coherent t ht:={
  act:=fun {A B} e =>
   ((hc _ ht A).act (L.F.mapIso e)).eq_of_ae (hc _ ht B) <|
    .of_forall fun i w _ => ((hd i w).coherent t ht).act e
  tensor A B:=
   (hc _ ht (A ⊗ B)).eq_of_ae
    (((hc _ ht A).ten (hc _ ht B)).act (Functor.Monoidal.μIso L.F A B)) <|
    .of_forall fun i w _ => ((hd i w).coherent t ht).tensor ..
 }
 control:=by
  intro s t hs ht hl A B g
  have h:=((hc _ hs A).ten (hc _ ht B)).act (Functor.Monoidal.μIso L.F A B)
  exact (h.act (L.F.mapIso _)).eq_of_ae h (.of_forall fun i w _ =>
   (hd i w).control hs ht hl g)
 ea:=by
  intro t ht A B C f g x
  have hb:=((sung x).ten (hc _ ht B)).act (Functor.Monoidal.μIso L.F A B)
  have hc:=((sung x).ten (hc _ ht C)).act (Functor.Monoidal.μIso L.F A C)
  have lf:=(hb.act (L.F.mapIso (Label.S f))).dist_lim hb
  have lg:=(hc.act (L.F.mapIso (Label.S (fun n => g n∘f n)))).dist_lim hc
  unfold displacement
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) dist_nonneg)
  rw [mul_pow]
  refine le_of_tendsto_of_tendsto' lg (lf.const_mul _) (fun i => ?_)
  rw [← Ash.cmul]
  refine (m i).mono fun w => ?_
  dsimp
  rw [← mul_pow]
  exact pow_le_pow_left₀ dist_nonneg ((hd i w).ea _ ht f g _) _
end Bowl
open Approx Row
open BSD.P2 (Level)
open Raw
namespace Stock
variable {F:Level} (D:Stock F)
private abbrev slot:Assignment (G F) D.σ where
 F:=labels D.σ F
 count _:=cnt_labels ..
private abbrev dot (A:Label D.σ):=D.slot.F.obj A
private structure Kindling where
 trail (A:Label D.σ):D.Path (D.dot A)
 gen (A):Gen (trail A) 0
 coil (v:D.Spot) (z:Site v.val):
  Device.Coil (X:=D.slot.dev (stage D.σ z).geo) (Set.Ici 0)
   (fun t A => trail A v z t)
 centered (A) : ∀ᶠ n in D.σ.f, ∀ v s,vol (trail A v ⟨n,s⟩ 1)=0
 norm (A) : ∃ f:ℕ → ℝ,Tendsto f D.σ.f (𝓝 A.rate) ∧
  ∀ᶠ n in D.σ.f, ∀ v s,dist 0 (trail A v ⟨n,s⟩ 1)^2=f n
namespace Kindling
variable {D} (k:Kindling D) (A:Label D.σ)
private def heat:D.hall.gen.pt (D.dot A):=
 (D.hovers_gen (k.gen A)).choose
private lemma hovers:D.Hovers (k.heat A) (k.trail A):=
 (D.hovers_gen (k.gen A)).choose_spec
private lemma speed:dist 0 (k.heat A) = √A.rate:=by
 obtain ⟨f,lf,hf⟩:=k.norm A
 rw [← (k.hovers A).norm_sq lf hf,Real.sqrt_sq dist_nonneg]
private lemma free:D.hall.h (k.heat A)=0:=
 le_antisymm ((k.hovers A).price (k.gen A)) (D.hall.h_nonneg _)
private lemma heart (t):Centered (scale t (k.heat A)):=
 ((k.hovers A).centered (k.centered A)).scale t
private lemma coil_dock (s:D.Color):
  Device.Coil (X:=D.slot.dev (D.dock s).loc) (Set.Ici 0)
   (fun t A => (D.dock s).R (scale t (k.heat A))):=
 D.pot.coil s.ink D.slot
  (fun i w t A => k.trail A w.1 ⟨i.1,w.2⟩ t)
  (fun i w => k.coil w.1 ⟨i.1,w.2⟩)
  (fun _ ht A => D.dock_has s (k.hovers A) ht)
private lemma coil_heat:
  Device.Coil (X:=D.slot.dev D.norms) (Set.Ici 0)
   (fun t A => (scale t (k.heat A):D.norms.pt (D.dot A))):=by
 let s:=D.spot (Classical.arbitrary D.Spot)
 refine coil_limit (k.coil_dock s)
  (fun t _ x => (D.dock s).R (scale t x)) ?_ ?_ ?_ ?_
 · intro A x y
   have z:=limit_dist_ev ((D.project s).map x.1) ((D.project s).map y.1)
   rw [D.full.isometry_on D.strong s x.2 y.2] at z
   refine z.congr' (.of_forall fun t => ?_)
   exact congrArg₂ (fun a b => dist a b/t)
    (D.dock_scale s t (A:=D.dot A) x).symm
    (D.dock_scale s t (A:=D.dot A) y).symm
 · intro A B e x t
   erw [Assignment.dev_act,Assignment.dev_act,← D.slot.act_scale]
   exact (D.dock s).R_act _ _
 · intro A B x y t
   erw [Assignment.dev_ten,Assignment.dev_ten,← D.slot.ten_scale]
   rw [Assignment.ten,Assignment.ten,(D.dock s).R_act,(D.dock s).R_ten]
 · intro A r hr t ht
   rw [scale_scale ht hr]
private lemma coil_port (v:FPlace F):
  Device.Coil (X:=D.slot.dev (D.port v).loc) (Set.Ici 0)
   (fun t A => (D.port v).R (scale t (k.heat A))):=by
 by_cases h:v∈D.s
 · rw [show D.port v=_ from D.port_spot ⟨v,h⟩]
   exact k.coil_dock _
 · rw [D.port_out h]
   exact k.coil_heat
private abbrev pre:PRE (places F) (G F) D.σ where
 toHSystem:=D.hall
 toAssignment:=D.slot
 c:=Option.rec
  (fun t A => (scale t (k.heat A):D.norms.pt (D.dot A)))
  (fun v t A => D.hall.R v (scale t (k.heat A)))
 c_zero:=by
  rintro (_|v) A
  · exact scale_zero _
  · exact (congrArg _ (scale_zero _)).trans (D.hall.R_zero _ _)
 coil:=by
  rintro (_|v)
  · exact k.coil_heat
  · exact k.coil_port v
 ray_c:=by
  rintro (_|v) A <;> rw [← k.speed]
  · exact ray_scale _
  · exact (D.hall.solar _ v).ray _
 centered_c:=by
  rintro (_|v) t _ A
  · exact k.heart A t
  · exact (D.hall.centered_R _ _).mpr (k.heart A t)
 h_c:=by
  intro t ht A
  exact (D.hall.h_scale ht (k.heat A)).trans (by rw [k.free,smul_zero])
 R_c _ _ _:=rfl
private lemma anchor (v:D.Spot) {t} (ht:0≤t):
  D.Heard v (k.pre.c (some v.val) t A) (D.stop (k.trail A) t v):=
 (k.hovers A).hears_scale v ht
end Kindling
variable {D}
private lemma Heard.emits {A B:Label D.σ} {v:D.Spot}
  {a:(D.port v.val).loc.pt (D.dot A)}
  {b:(D.port v.val).loc.pt (D.dot B)}
  {u:D.Bar v (D.dot A)} {w:D.Bar v (D.dot B)}
  (ha:D.Heard v a u) (hb:D.Heard v b w)
  {f:Label.Map A B}
  (h : ∀ᶠ n in D.σ.f, ∀ s,D.slot.emits (u ⟨n,s⟩) f (w ⟨n,s⟩)):
  D.slot.emits a f b:=
 let j:=(ha.ten hb).act (Functor.Monoidal.μIso D.slot.F A B)
 (j.act (D.slot.F.mapIso _)).eq j h
open Model P2.Count
private lemma norm_law {A:Label D.σ} {x:D.Path (D.dot A)} {r:ℝ}
  (h:Loops.Law (A:=A) x r):
  ∃ f:ℕ → ℝ,Tendsto f D.σ.f (𝓝 r) ∧
   ∀ᶠ n in D.σ.f, ∀ v s,dist 0 (x v ⟨n,s⟩ 1)^2=f n:=by
 obtain ⟨f,hf,e⟩:=h.dist
 refine ⟨f,hf,.of_forall fun n v s => ?_⟩
 simpa [h.zero] using e v ⟨n,s⟩ 0 1 le_rfl zero_le_one
variable (D) {t:Tariff} (p:Loops.Portfolio t D.σ F D.s)
private abbrev kindle:D.Kindling where
 trail:=p.anchor
 gen:=p.anchor_gen
 coil:=p.coil
 centered A := .of_forall fun _ v _ => (p.anchor_law A).vol v _ _ zero_le_one
 norm A:=norm_law (p.anchor_law A)
section
variable (v:D.Spot) {E:P2.CountCat D.σ} (f:Trace v.val.p E)
private lemma page : ∃ x,D.Heard v x (fun z => p.page v z f):=by
 obtain ⟨a,ha,e⟩:=p.page_dist v (.full f.dies 0) f
 refine D.exists_heard v _ (c:=(Trace.full f.dies 0).energy f+1) ?_
 filter_upwards [ha.eventually (ge_mem_nhds (lt_add_one _))] with n hn s
 have b:=e ⟨n,s⟩
 rw [p.page_full _ _ _ le_rfl,(p.anchor_law _).zero] at b
 exact b.trans_le hn
private def leaf:=(D.page p v f).choose
private lemma leaf_heard:
  D.Heard v (D.leaf p v f) (fun z => p.page v z f):=
 (D.page p v f).choose_spec
private def sketch:Sketch (D.kindle p).pre v.val where
 mark f:=D.leaf p v f
 centered f:=(D.leaf_heard p v f).centered (.of_forall fun _ _ => p.page_vol ..)
 full {E} d _ ht:=(D.leaf_heard p v _).eq ((D.kindle p).anchor _ v ht)
  (.of_forall fun _ _ => p.page_full v _ d ht)
 dist_mark f g:=by
  obtain ⟨_,ha,e⟩:=p.page_dist v f g
  exact (D.leaf_heard p v f).dist_sq (D.leaf_heard p v g) ha (.of_forall fun _ _ => e _)
 emits f g e h:=
  (D.leaf_heard p v f).emits (D.leaf_heard p v g)
   (h.mono fun _ hn _ => p.page_emit _ _ f g e hn)
end
private abbrev palette:Palette (D.kindle p).pre D.s where
 sketch v hv:=D.sketch p ⟨v,hv⟩
private lemma broad:(D.palette p).Broad t:=by
 intro r w
 obtain ⟨M,b,x,hx,g,e⟩:=p.box r w
 obtain ⟨a,ha⟩:=D.hovers_gen g
 obtain ⟨f,hf,ef⟩:=norm_law (D:=D) hx
 refine ⟨M,b,a,
  ha.centered (.of_forall fun _ v _ => hx.vol v _ _ zero_le_one),
  (ha.norm_sq hf ef).le,
  ha.price g,?_⟩
 intro v hv h hp
 let q:D.Spot:=⟨v,hv⟩
 have m:=ha.hears_scale q hp.le
 exact ⟨m.emits ((D.kindle p).anchor _ q le_rfl) (.of_forall fun _ _ => (e q _ h hp).1),
  m.emits (D.leaf_heard p q _) (.of_forall fun _ _ => (e q _ h hp).2)⟩
private lemma bordered:(border (F:=F) (code F) D.s).On D.hall:=
 ⟨D.markable,fun _ h => D.obeys (fun _ _ => h _ _ _ _)⟩
private lemma finite_data (p:Loops.Portfolio t D.σ F D.s):
  FD t D.σ F D.s (border (code F) D.s):=
 ⟨G F,(D.kindle p).pre,D.bordered,D.palette p,D.broad p⟩
end Stock
lemma do_input:Model.Input:=by
 obtain ⟨t,port⟩:=Loops.exists_portfolio
 refine ⟨t,fun F => ⟨border (code F),warm_code F,fun _ h => h.1,?_,?_⟩⟩
 · intro u s hs G S h
   exact border_ul u h (fun v _ => hs v)
 · intro σ s hs
   exact Stock.finite_data (F:=F) ⟨σ,s,hs⟩ (port σ F s hs).some
end CurveBSD.BSD.H.Sync
end
end
namespace CurveBSD.BSD.H.Sync
lemma input:Model.Input:=by
 exact do_input
end CurveBSD.BSD.H.Sync
noncomputable section
section
open MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
namespace Sash
open Rx Tape
variable {F:Level} {D P Q:Rx} {v u z:Place F}
structure Chart (v u:Place F) (P:Rx):Prop where
 seam {x:F.Time}:P.seam.down F x≠0 → x.g•v=u
 pin {z:Place F}:P.x.down F z≠0 → z=u
lemma Chart.add (cp:Chart v u P) (cq:Chart v u Q):Chart v u (P+Q):=by
 constructor
 · intro x h
   by_contra ne
   exact h (by rw [seam_add,Profile.down_add,not_ne_iff.mp (mt cp.seam ne),
    not_ne_iff.mp (mt cq.seam ne),zero_add])
 · intro z h
   by_contra ne
   exact h (by rw [x_add,Pole.down_add,not_ne_iff.mp (mt cp.pin ne),
    not_ne_iff.mp (mt cq.pin ne),zero_add])
lemma rx_ext (hp:P.Reg F) (hq:Q.Reg F)
  (s : ∀ x,P.seam.down F x=Q.seam.down F x)
  (d : ∀ z,P.x.down F z=Q.x.down F z):P=Q:=by
 apply Rx.ext
 · apply Profile.ext; intro x
   rw [← hp.reg.atLevel.down_resTime,← hq.reg.atLevel.down_resTime,s]
 · rw [← hp.pin.pin_eq,← hq.pin.pin_eq,hp.level.x.pin_eq_ofPlaces,hq.level.x.pin_eq_ofPlaces]
   exact congrArg _ (Finsupp.ext d)
 · rw [hp.y,hq.y]
lemma apart_down (hp:P.Reg F) (hq:Q.Reg F)
  (s : ∀ x,P.seam.down F x≠0 → Q.seam.down F x≠0 → False)
  (d : ∀ z,P.x.down F z≠0 → Q.x.down F z≠0 → False):
  P⊓Q=0:=by
 have aux {x y:ℝ} (a:0≤x) (b:0≤y) (h:x≠0 → y≠0 → False):
   min x y=0:=by grind
 apply rx_ext (hp.inf hq) .zero
 · exact fun x => aux (hp.reg.nonneg _) (hq.reg.nonneg _) (s x)
 · intro z
   rw [x_inf,Pole.down_inf,x_zero,Pole.down_zero]
   exact aux (Pole.down_nonneg hp.x _) (Pole.down_nonneg hq.x _) (d z)
open MeasureTheory MeasureTheory
lemma contact_zero
  (seam : ∀ x:F.Time, ∀ᵐ y ∂gamma F v,
   P.seam.down F x≠0 → Q.seam.down F (x*y)≠0 → False)
  (p : ∀ x:F.Time,P.seam.down F x≠0 → Q.x.down F (x.g•v)≠0 → False)
  (q : ∀ x:F.Time,Q.seam.down F x≠0 → P.x.down F (x.g•v)≠0 → False):
  P.localContact Q v=0:=by
 have aux {x y:ℝ} (h:x≠0 → y≠0 → False):x*y=0:=by grind
 rw [localContact,integral_eq_zero_of_ae,mul_zero]
 refine .of_forall fun x => ?_
 have a:P.seamTerm Q v x=0:=
  integral_eq_zero_of_ae ((seam x).mono fun _ h => aux h)
 simp [integrand,pinTerm,a,aux (p x),aux (q x)]
lemma chart_apart (hp:P.Reg F) (hq:Q.Reg F)
  (cp:Chart v u P) (cq:Chart v z Q) (ne:u≠z):
  Apart v P Q:=by
 refine ⟨hp,hq,apart_down hp hq (fun _ a b => ne ((cp.seam a).symm.trans (cq.seam b)))
  (fun _ a b => ne ((cp.pin a).symm.trans (cq.pin b))),contact_zero ?_
  (fun _ a b => ne ((cp.seam a).symm.trans (cq.pin b)))
  (fun _ a b => ne ((cp.pin b).symm.trans (cq.seam a)))⟩
 intro x
 filter_upwards [ae_gamma_smul F v] with y hy a b
 apply ne
 rw [← cp.seam a,← cq.seam b,TimeType.mul_g,mul_smul,hy]
open scoped Classical
lemma pin_down (u z:Place F) (s:ℝ):
  (pin u s).x.down F z=if z=u then s else 0:=by
 by_cases h:z=u <;> simp [pin,Pole.down_place,h]
lemma pin_repr (hp:P.Reg F) (cp:Chart v u P):
  P=ofSeam P.seam+pin u (P.x.down F u):=by
 have rp:=Reg.ofSeam hp.reg
 refine rx_ext hp (rp.add (pin_reg u (Pole.down_nonneg hp.x _))) (by simp [pin]) fun z => ?_
 rw [x_add,Pole.down_add,pin_down,x_ofSeam,Pole.down_zero,zero_add]
 split_ifs with e
 · rw [e]
 exact not_ne_iff.mp (mt cp.pin e)
lemma piece (hp:P.Reg F) (v u:Place F):
  ∃ Q:Rx,Q.Reg F ∧
   (∀ x:F.Time,Q.seam.down F x=if x.g•v=u then P.seam.down F x else 0) ∧
   (∀ z,Q.x.down F z=if z=u then P.x.down F z else 0):=by
 obtain ⟨c,hc⟩:=P.seam.bounded
 let U:Set F.G:={g | g•v=u}
 let S:=tsupport (P.seam.down F)∩(TimeType.g ⁻¹' U)
 have cs:IsCompact S:=(hp.reg.compact.hasCompactSupport_down F).inter_right
  ((isClosed_discrete U).preimage TimeType.continuous_g)
 obtain ⟨q,k,tube,floor⟩:=plateau cs one_pos ((abs_nonneg _).trans (hc 1))
 refine ⟨_,(Reg.ofSeam (hp.reg.inf k.reg)).add (pin_reg u (Pole.down_nonneg hp.x u)),
  fun x => ?_,fun z => ?_⟩
 · simp only [pin,seam_add,seam_ofSeam,seam_ofX,add_zero]
   change min (P.seam.down F x) (q.down F x)=_
   split_ifs with e
   · apply min_eq_left
     by_cases n:P.seam.down F x=0
     · rw [n]; exact k.down_nn _
     exact (le_trans (le_abs_self _) (hc _)).trans
      (floor ⟨subset_tsupport _ n,e⟩)
   have zero:q.down F x=0:=by
    by_contra n
    obtain ⟨y,hy,z,hz,rfl⟩:=tube n
    exact e (by rw [TimeType.mul_g,hy.2,one_mul]; exact hz.2)
   rw [zero]
   exact min_eq_right (hp.reg.nonneg _)
 · rw [x_add,Pole.down_add,pin_down,x_ofSeam,Pole.down_zero,zero_add]
   split_ifs with e
   · rw [e]
   rfl
lemma parts (hp:P.Reg F) (v:Place F) (s:Finset (Place F)):
  ∃ p:Place F → Rx,(∀ u,Chart v u (p u)) ∧
  ∃ t,s⊆t∧Parts v P t p:=by
 choose p rp x z using piece hp v
 have cp : ∀ u,Chart v u (p u):=by
  intro u
  exact ⟨fun h => by_contra fun ne => h (by rw [x,ite_eq_right ne]),
   fun h => by_contra fun ne => h (by rw [z,ite_eq_right ne])⟩
 let t:=s∪(Set.finite_range (fun g:F.G => g•v)).toFinset ∪
  (P.x.finite_support_down F).toFinset
 refine ⟨p,cp,t,fun u h => by simp [t,h],fun u _ => rp u, ?_,
  fun u _ i _ => chart_apart (rp u) (rp i) (cp u) (cp i)⟩
 apply rx_ext (reg_sum fun u _ => rp u) hp
 · intro y
   have m:y.g•v∈t:=Finset.mem_union_left _
    (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨_,rfl⟩))
   simp [x,m]
 · intro i
   by_cases n:P.x.down F i=0
   · simp [z,n]
   have m:i∈t:=Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr n)
   simp [z,m]
lemma Chart.zero (hp:P.Reg F) (cp:Chart v u P)
  (s : ∀ x:F.Time,x.g•v=u → P.seam.down F x=0) (d:P.x.down F u=0):
  P=0:=by
 refine rx_ext hp .zero (fun x => by_contra fun n => n (s x (cp.seam n))) ?_
 intro z
 rw [x_zero,Pole.down_zero]
 exact by_contra fun n => n (by rw [cp.pin n,d])
universe u
open H
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
variable {w s:ℝ}
open Guard (Budget)
def One (v:Place F) (s:ℝ):Prop:=
 ∀ (k:F.G), ∀ {w D P Q},Square F w D P Q →
  Chart v (k•v) D → Chart v (k•v) P → Chart v (k•v) Q →
  P≠0 → Q≠0 →
  Budget v P Q (ENNReal.ofReal s) → Paid T v w D P Q s
variable {T}
lemma One.chart (h:One T v s)
  (sq:Square F w D P Q)
  (d:Chart v u D) (p:Chart v u P) (q:Chart v u Q)
  (b:Budget v P Q (ENNReal.ofReal s)):Paid T v w D P Q s:=by
 by_cases hp:P=0
 · rw [hp]; exact Paid.zero ..
 by_cases hq:Q=0
 · rw [hq]; exact (Paid.zero ..).symm
 by_cases c : ∃ k:F.G,k•v=u
 · obtain ⟨k,rfl⟩:=c
   exact h k sq d p q hp hq b
 have a:Apart v P Q:=⟨sq.left,sq.right,sq.apart,
  contact_zero (fun _ => .of_forall fun _ hx _ => c ⟨_,p.seam hx⟩)
   (fun _ hx _ => c ⟨_,p.seam hx⟩) (fun _ hx _ => c ⟨_,q.seam hx⟩)⟩
 exact a.paid T sq
lemma One.prior (h:One T v s)
  (sq:Square F w D P Q) (p:Chart v u P) (q:Chart v u Q)
  (b:Budget v P Q (ENNReal.ofReal s)):Paid T v w D P Q s:=by
 obtain ⟨d,cd,t,sub,pieces⟩:=parts sq.prior v {u}
 have ut:=sub (Finset.mem_singleton_self u)
 have rd:=pieces.reg u ut
 let R := ∑ z∈t.erase u,d z
 have e:D=d u+R:=by rw [← pieces.sum,Finset.add_sum_erase _ _ ut]
 have small:Square F w (d u) P Q:=
  ⟨rd,sq.left,sq.right,sq.apart,
   (mu_mono (add_le_add (add_le_add (pieces.le ut) le_rfl) le_rfl)).trans_lt sq.wide⟩
 have a {P} (rp:Reg F P) (cp:Chart v u P):Apart v R P:=
  Apart.sum rp fun z hz => chart_apart (pieces.reg z (Finset.mem_erase.mp hz).2)
   rp (cd z) cp (Finset.mem_erase.mp hz).1
 rw [e] at sq ⊢
 exact (a sq.left p).prior (a sq.right q) rd sq (h.chart small (cd u) p q b)
lemma One.paid (h:One T v s) (sq:Square F w D P Q)
  (b:Budget v P Q (ENNReal.ofReal s)):Paid T v w D P Q s:=by
 obtain ⟨p,cp,t,-,a⟩:=parts sq.left v ∅
 obtain ⟨q,cq,y,-,d⟩:=parts sq.right v ∅
 refine a.pairs d sq fun u hu z hz k => ?_
 by_cases eq:u=z
 · subst z
   exact h.prior k (cp u) (cq u) (b.mono (a.le hu) (d.le hz))
 exact (chart_apart k.left k.right (cp u) (cq z) eq).paid T k
open Guard
open scoped ENNReal
def Bill (v:Place F) (k:F.G) (P Q:Rx) (c:ℝ≥0∞):Prop:=
 match v with
 | .finite v => ∀ b:F.Time,b.g•Place.finite v=k•Place.finite v →
    finCharge v b P Q+finCharge v b Q P≤c
 | .infinite v => ∃ f,Splits v k P Q f∧archCharge v k f P+archCharge v k f Q≤c
variable {k:F.G} {c:ℝ≥0∞}
lemma chart_mem {v:IPlace F} {x:F.Time}:
  x∈chart v k ↔ x.g•Place.infinite v=k•Place.infinite v:=by
 rw [Guard.mem_chart]
 simp [Place.smul_infinite]
lemma arch_nonempty {v:IPlace F} (hp:P.Reg F) (nz:P≠0)
  (cp:Chart (.infinite v) (k•Place.infinite v) P):
  (archPts v k P).Nonempty:=by
 by_contra n
 apply nz
 refine cp.zero hp (fun x hx => le_antisymm (not_lt.mp fun q => n
  ⟨some x,some_mem_points.mpr (chart_mem.mpr hx),q⟩) (hp.reg.nonneg _)) ?_
 exact le_antisymm (not_lt.mp fun q => n ⟨none,none_mem_points _,q⟩) (Pole.down_nonneg hp.x _)
lemma bill (hp:P.Reg F) (hq:Q.Reg F)
  (cp:Chart v (k•v) P) (cq:Chart v (k•v) Q) (p:P≠0) (q:Q≠0)
  (b:Budget v P Q c):
  Bill v k P Q c:=by
 cases v with
 | finite => exact fun x _ => b x
 | infinite => exact b k (arch_nonempty hp p cp) (arch_nonempty hq q cq)
variable (T)
def Plain (v:Place F) (k:F.G) (s:ℝ):Prop:=
 ∀ {w D P Q},Square F w D P Q → D.x=0 → P.x=0 → Q.x=0 →
  Chart v (k•v) P → Chart v (k•v) Q →
  Bill v k P Q (ENNReal.ofReal s) → Paid T v w D P Q s
end Sash
end Wild
end CurveBSD.BSD.P2
end
section
open MeasureTheory
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set MeasureTheory MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F:Level} {I J Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Sides F I Y} {T:Sides F J Z}
variable {bad:Finset Nat.Primes} {R L X C W H δ:ℝ}
lemma energy_sum {ι:Type} {p:ι → Profile} (hr : ∀ i,(p i).Regular F)
  (ha:Pairwise fun i j => Apart (p i) (p j)) (v:Finset ι):
  (∑ i∈v,p i).energy ≤
   (∑ i∈v,(p i).energy)+(∑ i∈v,p i).mu*(∑ i∈v,p i).nu:=by
 have hs:(∑ i∈v,p i).Regular F := .sum fun i _ => hr i
 have hb (i) (_:i∈v):=(hr i).bv
 have hc : -2 * ∑ i∈v,(p i).energy≤(∑ i∈v,p i).contact (∑ i∈v,p i):=by
  rw [Profile.BV.contact_sum_left hb hs.bv,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [(hr i).bv.contact_sum_right hb]
  calc
   _≤(p i).contact (p i):=by
    rw [Profile.contact_self]
    linarith only [mul_nonneg (Profile.mu_nonneg (hr i).nonneg)
     (Profile.nu_nonneg (hr i).nonneg)]
   _ = ∑ j∈({i}:Finset ι),(p i).contact (p j):=by rw [Finset.sum_singleton]
   _≤_:=by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hi)
     (fun j _ hj => ?_)
    exact (hr i).phase.contact_nonneg (hr j).phase
     (ha (Ne.symm (mt Finset.mem_singleton.mpr hj))).ae
 rw [Profile.contact_self] at hc
 linarith only [hc]
lemma first_moment {ι:Type} [Fintype ι] {m f:ι → ℝ} {c:ℝ}
  (hm : ∀ i, 0 ≤ m i) (hm' : ∑ i, m i ≤ c)
  (hf : ∑ i,f i^2*m i≤c):
  ∑ i,f i*m i≤c:=by
 have h : ∑ i,2*(f i*m i) ≤ ∑ i,(f i^2*m i+m i):=by
  refine Finset.sum_le_sum fun i _ => ?_
  linarith only [mul_nonneg (sq_nonneg (f i-1)) (hm i)]
 rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
 linarith only [h,hf,hm']
structure Probe (S:Sides F I Y) (T:Sides F J Z) (C:ℝ) where
 i:I
 j:J
 u:Y → ℝ
 v:Z → ℝ
 u_nn : ∀ y,0≤u y
 v_nn : ∀ z,0≤v z
 u_sq : ∑ y,u y^2*S.mass (i,y)≤1
 v_sq : ∑ z,v z^2*(T.cell (j,z)).vol≤C
namespace Probe
variable (d:Probe S T C)
def p (y):=d.u y•S.P (d.i,y)
def P := ∑ y,d.p y
def P2 := ∑ y,(d.u y^2)•S.P (d.i,y)
lemma p_reg (y):(d.p y).Regular F:=(S.regP _).smul (d.u_nn _)
lemma P_reg:d.P.Regular F := .sum fun _ _ => d.p_reg _
lemma P2_reg:d.P2.Regular F := .sum fun _ _ => (S.regP _).smul (sq_nonneg _)
lemma p_apart:Pairwise fun y y' => Apart (d.p y) (d.p y'):=
 fun _ _ h => ((S.apartP d.i h).smul_left _).smul_right _
def q (z):=d.v z•T.Q (d.j,z)
def Q := ∑ z,d.q z
def Q2 := ∑ z,(d.v z^2)•T.Q (d.j,z)
lemma q_reg (z):(d.q z).Regular F:=(T.regQ _).smul (d.v_nn _)
lemma Q_reg:d.Q.Regular F := .sum fun _ _ => d.q_reg _
lemma Q2_reg:d.Q2.Regular F := .sum fun _ _ => (T.regQ _).smul (sq_nonneg _)
lemma q_apart:Pairwise fun z z' => Apart (d.q z) (d.q z'):=
 fun _ _ h => ((T.apartQ d.j h).smul_left _).smul_right _
lemma P_mu:d.P.mu = ∑ y,d.u y*S.mass (d.i,y):=by
 simp only [P,p,Profile.mu_sum,Profile.mu_smul,S.muP]
lemma Q_nu:d.Q.nu = ∑ z,d.v z*(T.cell (d.j,z)).vol:=by
 simp only [Q,q,Profile.nu_sum,Profile.nu_smul,T.nuQ]
lemma P2_mu:d.P2.mu≤1:=by
 simp only [P2,Profile.mu_sum,Profile.mu_smul,S.muP]
 exact d.u_sq
lemma Q2_nu:d.Q2.nu≤C:=by
 simp only [Q2,Profile.nu_sum,Profile.nu_smul,T.nuQ]
 exact d.v_sq
private lemma sum_val {ι:Type} [Fintype ι] {r:ι → Profile}
  (ha:Pairwise fun y z => Apart (r y) (r z)) (u:ι → ℝ) {x}
  (hx:(∑ y,u y•r y).down F x≠0):
  ∃ y,(r y).down F x≠0 ∧
   ∀ v:ι → ℝ,(∑ z,v z•r z).down F x=v y*(r y).down F x:=by
 rw [Profile.down_sum] at hx
 obtain ⟨y,_,hy⟩:=Finset.exists_ne_zero_of_sum_ne_zero hx
 rw [Profile.down_smul] at hy
 refine ⟨y,right_ne_zero_of_mul hy,fun v => ?_⟩
 rw [Profile.down_sum,Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
 · rw [Profile.down_smul]
 · intro z _ hn
   have hz:(r z).down F x=0:=
    (mul_eq_zero.mp (ha hn (F.liftTime x))).resolve_right (right_ne_zero_of_mul hy)
   rw [Profile.down_smul,hz,mul_zero]
lemma P_val {x} (hx:d.P.down F x≠0):
  ∃ y,x∈(S.cell (d.i,y)).region ∧
   d.P.down F x=d.u y*S.ρ (d.i,y) ∧
   d.P2.down F x=d.u y^2*S.ρ (d.i,y):=by
 obtain ⟨y,hy,h⟩:=sum_val (S.apartP d.i) d.u hx
 refine ⟨y,S.downP_mem hy,?_⟩
 rw [← S.downP_eq (S.downP_mem hy)]
 exact ⟨h d.u,h (fun y => d.u y^2)⟩
lemma Q_val {x} (hx:d.Q.down F x≠0):
  ∃ z,x∈(T.cell (d.j,z)).region ∧
   d.Q.down F x=d.v z*x.R⁻¹ ∧
   d.Q2.down F x=d.v z^2*x.R⁻¹:=by
 obtain ⟨z,hz,h⟩:=sum_val (T.apartQ d.j) d.v hx
 refine ⟨z,T.downQ_mem hz,?_⟩
 rw [← T.downQ_eq (T.downQ_mem hz)]
 exact ⟨h d.v,h (fun z => d.v z^2)⟩
lemma mu_le:d.P.mu≤1:=by
 rw [d.P_mu]
 exact first_moment (fun _ => (S.mass_pos _).le) (S.mass_sum d.i).le d.u_sq
variable (s:Scene S T bad R L X C W H δ)
include s
lemma apart_cell (y z):Apart (d.p y) (d.q z):=
 ((s.apart _ _).smul_left _).smul_right _
lemma apart:Apart d.P d.Q:=by
 intro x
 rw [P,Profile.sum_apply,Finset.sum_mul]
 exact Finset.sum_eq_zero fun y _ => Apart.sum_right (fun z _ => d.apart_cell s y z) x
lemma nu_le:d.Q.nu≤C:=by
 rw [d.Q_nu]
 exact first_moment (fun _ => (Cell.vol_pos _).le) (s.g.vol d.j) d.v_sq
lemma P_nu:d.P.nu≤2:=calc
 _≤2*d.P.mu:=by
  rw [d.P_mu,P,Profile.nu_sum,Finset.mul_sum]
  refine Finset.sum_le_sum (fun y _ => ?_)
  rw [p,Profile.nu_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.nuP _) (d.u_nn _)
 _≤_:=mul_le_of_le_one_right (by norm_num) d.mu_le
lemma Q_mu:d.Q.mu≤(C/L)*C:=calc
 _≤(C/L)*d.Q.nu:=by
  rw [d.Q_nu,Q,Profile.mu_sum,Finset.mul_sum]
  refine Finset.sum_le_sum (fun z _ => ?_)
  rw [q,Profile.mu_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.muQ _) (d.v_nn _)
 _≤_:=mul_le_mul_of_nonneg_left (d.nu_le s) (div_pos s.b.c0 s.b.l0).le
lemma P_energy:d.P.energy≤2*s.b.S:=calc
 _≤(∑ y,(d.p y).energy)+d.P.mu*d.P.nu:=
  energy_sum d.p_reg d.p_apart _
 _ ≤ s.b.S + 2 := by
  apply add_le_add
  · calc
     _ ≤ ∑ y,s.b.S*(d.u y^2*S.mass (d.i,y)):=by
      refine Finset.sum_le_sum (fun y _ => ?_)
      rw [p,Profile.energy_smul,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (s.energyP _) (sq_nonneg _)
     _≤_:=by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right s.b.s0.le d.u_sq
  · exact (mul_le_of_le_one_left (Profile.nu_nonneg d.P_reg.nonneg) d.mu_le).trans (d.P_nu s)
 _≤_:=by
  have h : C ≤ s.b.S := (le_mul_of_one_le_right s.b.c0.le s.b.r1).trans s.b.cr_le
  linarith only [h,s.b.cr]
private lemma Q_mu_mul {a} (ha : a ≤ C) : d.Q.mu * a ≤ s.b.T := by
 have h:C^3≤W*C^4:=
  (pow_le_pow_right₀ s.b.c1 (by decide:3≤4)).trans
   (le_mul_of_one_le_left (pow_nonneg s.b.c0.le _) s.b.w1)
 calc
  _≤d.Q.mu*C:=mul_le_mul_of_nonneg_left ha (Profile.mu_nonneg d.Q_reg.nonneg)
  _≤(C/L)*C*C:=mul_le_mul_of_nonneg_right (d.Q_mu s) s.b.c0.le
  _=C^3/L:=by ring
  _≤_:=div_le_div_of_nonneg_right h s.b.l0.le
lemma Q_energy:d.Q.energy≤2*s.b.T:=calc
 _≤(∑ z,(d.q z).energy)+d.Q.mu*d.Q.nu:=
  energy_sum d.q_reg d.q_apart _
 _≤_:=by
  rw [two_mul]
  exact add_le_add (s.energyQ_sum d.j d.v_sq) (d.Q_mu_mul s (d.nu_le s))
lemma contact:
  |d.P.contact d.Q-d.P.mu*d.Q.nu| ≤ 5*s.b.gap:=by
 have hc : |d.P.cross d.Q| ≤ 4*s.b.gap:=by
  refine (d.P_reg.bv.abs_cross_le d.Q_reg.bv).trans ?_
  calc
   _≤2 * √(2*s.b.S) * √(2*s.b.T):=by
    gcongr
    · exact d.P_energy s
    · exact d.Q_energy s
   _=2 * √((2*s.b.S)*(2*s.b.T)):=by
    rw [mul_assoc,sqrt_mul (mul_pos (by norm_num) s.b.s0).le]
   _=2 * √((2*s.b.gap)^2):=by
    rw [← s.b.gap_mul]
    unfold Budget.gap
    ring_nf
   _=4*s.b.gap:=by
    rw [sqrt_sq (mul_pos (by norm_num) s.b.gap_pos).le]
    ring
 have he:=d.Q_mu_mul s ((d.P_nu s).trans (by linarith only [s.b.cr]))
 have hp:=mul_nonneg (Profile.mu_nonneg d.Q_reg.nonneg) (Profile.nu_nonneg d.P_reg.nonneg)
 rw [abs_le] at hc
 rw [Profile.contact,abs_le]
 constructor <;> linarith only [he,hp,hc,s.b.t_gap]
end Probe
end CurveBSD.BSD.P7.Graph
end
section
open Filter
open MeasureTheory
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set MeasureTheory MeasureTheory Filter
open scoped Pointwise ENNReal
variable {F:Level} {I J Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Sides F I Y} {T:Sides F J Z}
variable {bad:Finset Nat.Primes} {R L X C W H δ:ℝ}
private lemma unram_inertia (v:FPlace F) (h:F.Unram v.p):v.inertiaOver ℚ=⊥:=by
 rw [← Subgroup.card_eq_one,FPlace.card_inertiaOver]
 exact (Level.unram_iff_ramificationIdx v).mp h
private lemma ae_power (v:FPlace F):
  ∀ᵐ d ∂gamma F (.finite v),1<exp d.t →
   ∃ k:ℕ,k≠0∧exp d.t=size v.p^k ∧
    (k=1 → F.Unram v.p → d.g=v.frobOver ℚ):=by
 filter_upwards [ae_gamma_mem_deck v] with d hd
 intro h
 obtain ⟨j,hj,hg⟩:=hd
 rw [one_lt_exp_iff,hj,mul_pos_iff_of_pos_right (show 0<Guard.period v from log_pos (one_lt_size v.p))] at h
 have hj':0<j:=by exact_mod_cast h
 lift j to ℕ using hj'.le
 refine ⟨j,by omega,?_,?_⟩
 · rw [hj,Int.cast_natCast,exp_nat_mul]
   exact congrArg (· ^ j) (exp_log (size_pos v.p))
 · rintro rfl hu
   rw [FPlace.mem_frobCoset,unram_inertia v hu,Subgroup.mem_bot,inv_mul_eq_one] at hg
   simpa using hg.symm
namespace Cell
def disp (y z:Cell F):=y.strip.set⁻¹*z.strip.set
def jump (y z:Cell F) (q:Nat.Primes):F.Time:=
 ⟨log (size q),y.ratio z⟩
variable {y z:Cell F} {q:Nat.Primes} {d x:F.Time}
lemma mem_disp (hx:x∈y.region) (hd:x*d∈z.region):d∈y.disp z:=
 ⟨x⁻¹,by simpa using y.region_subset hx,x*d,z.region_subset hd,inv_mul_cancel_left ..⟩
lemma disp_spec (h:d∈y.disp z):y.Touch z d.t∧d.g=y.ratio z:=by
 obtain ⟨a,ha,b,hb,rfl⟩:=h
 change a⁻¹∈y.strip.set at ha
 refine ⟨⟨_,ha.1, ?_⟩, ?_⟩
 · rw [TimeType.inv_t,TimeType.mul_t,neg_add_cancel_left]
   exact hb.1
 · have ha':a.g=y.g⁻¹:=inv_eq_iff_eq_inv.mp ha.2
   rw [TimeType.mul_g,ha',hb.2]
   rfl
lemma measurable_disp (y z:Cell F):MeasurableSet (y.disp z):=
 (y.strip.compact.inv.mul z.strip.compact).measurableSet
lemma jump_mem (h:y.Hit z (log (size q))) (hx:x∈y.region):
  x*y.jump z q∈z.region:=
 ⟨h _ (y.sub hx.1),by change x.g*(y.g⁻¹*z.g)=_; rw [hx.2,mul_inv_cancel_left]⟩
lemma jump_disp (h:y.Hit z (log (size q))):y.jump z q∈y.disp z:=
 have hm:(⟨y.mid,y.g⟩:F.Time)∈y.region:=⟨y.mid_mem,rfl⟩
 mem_disp hm (jump_mem h hm)
end Cell
namespace Scene
variable (s:Scene S T bad R L X C W H δ)
include s
variable {y:I×Y} {z:J×Z} {q:Nat.Primes}
lemma radius {d} (hd:d∈(S.cell y).disp (T.cell z)):
  exp d.t∈Icc (L/C) (C*L):=
 s.g.touch_bounds (Cell.disp_spec hd).1
lemma radius_one {d} (hd:d∈(S.cell y).disp (T.cell z)):1<exp d.t:=
 ((by norm_num:(1:ℝ)<2).trans s.b.lower_div).trans_le (s.radius hd).1
private lemma ae_good (v:FPlace F) (hv:v.p∉bad) (h : √(C*L)<size v.p):
  ∀ᵐ d ∂gamma F (.finite v), ∀ y z,d∈(S.cell y).disp (T.cell z) →
   d.t=log (size v.p)∧d.g=v.frobOver ℚ:=by
 filter_upwards [ae_power v] with d hd'
 intro y z hd
 obtain ⟨k,hk,he,hg⟩:=hd' (s.radius_one hd)
 obtain ⟨hl,hr⟩:=s.radius hd
 have hk1:k=1:=by
  by_contra hn
  exact ((sqrt_lt' (size_pos _)).mp h).not_ge (calc
   _ ≤ size v.p ^ k := pow_le_pow_right₀ (one_lt_size _).le (by omega)
   _≤_:=he.symm.trans_le hr)
 rw [hk1,pow_one] at he
 exact ⟨by rw [← he,log_exp],hg hk1 (s.unram _ hv)⟩
lemma ae_edge {w:Place F} (h:Good bad (C*L) w):
  ∀ᵐ d ∂gamma F w, ∀ y z,d∈(S.cell y).disp (T.cell z) → 0<s.g.flow bad y z:=by
 obtain ⟨v,rfl,hv,hp⟩:=h
 filter_upwards [s.ae_good v hv hp] with d hd
 intro y z hm
 obtain ⟨ht,hg⟩:=hd y z hm
 obtain ⟨ht',hr⟩:=Cell.disp_spec hm
 rw [ht] at ht'
 refine Geom.Edge.pos (q:=v.p) ⟨hv,s.g.k_pos_of_mem (w:=.finite v) ?_⟩
 exact Cell.mem_links.mpr ⟨s.g.align _ _ _ ht',v,rfl,rfl,hg.symm.trans hr⟩
lemma ae_isolate (h:s.g.Edge bad y z q) (w:Place F):
  ∀ᵐ d ∂gamma F w,d∈(S.cell y).disp (T.cell z) →
   w∈(S.cell y).links (T.cell z) q∧d=(S.cell y).jump (T.cell z) q:=by
 have ht:=h.hit
 have hb:=s.g.hit_bounds ht
 cases w with
 | infinite w =>
   filter_upwards [ae_gamma_infinite_sq w] with d hd hm
   rw [(Cell.disp_spec hm).2] at hd
   exact (s.noArch q h.1 hb.2 _ (h.conj (s.unram q h.1)) hd).elim
 | finite v =>
   by_cases hq:v.p=q
   · subst q
     filter_upwards [s.ae_good v h.1 (s.b.sqrt_lt.trans_le hb.1)] with d hd hm
     obtain ⟨he,hg⟩:=hd y z hm
     have hr:=(Cell.disp_spec hm).2
     exact ⟨Cell.mem_links.mpr ⟨ht,v,rfl,rfl,hg.symm.trans hr⟩,TimeType.ext he hr⟩
   filter_upwards [ae_power v] with d hd hm
   exfalso
   obtain ⟨k,hk,he,_⟩:=hd (s.radius_one hm)
   have he':q.val=v.p.val^k:=
    s.g.touch_unique ht.touch (Cell.disp_spec hm).1 (exp_log (size_pos _))
     (by rw [Nat.cast_pow]; exact he)
   exact hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.prop q.prop).mp
    (he' ▸ dvd_pow_self _ hk)))
open scoped Classical
lemma gamma_disp (h:s.g.Edge bad y z q) (w:Place F):
  (gamma F w).restrict ((S.cell y).disp (T.cell z)) =
   if w∈(S.cell y).links (T.cell z) q then
    ENNReal.ofReal (log (size q))•Measure.dirac ((S.cell y).jump (T.cell z) q)
   else 0:=by
 split
 next hw =>
  obtain ⟨ht,v,rfl,rfl,hg⟩:=Cell.mem_links.mp hw
  let D:=(S.cell y).disp (T.cell z)
  let E:={d:F.Time | d.t=log (size v.p)}
  have he:D =ᵐ[gamma F (.finite v)] (D∩E:Set F.Time):=by
   rw [Filter.eventuallyEqSet_iff]
   filter_upwards [s.ae_isolate h (.finite v)] with d hd
   exact ⟨fun hm => ⟨hm,by rw [(hd hm).2]; rfl⟩,And.left⟩
  have hm:MeasurableSet D:=Cell.measurable_disp ..
  have hu:(gamma F (.finite v)).restrict E =
    ENNReal.ofReal (log (size v.p))•Measure.dirac ((S.cell y).jump (T.cell z) v.p):=by
   rw [Cell.jump, ← hg]
   exact gamma_unram_log v (unram_inertia v (s.unram _ h.1))
  rw [Measure.restrict_congr_set he, ← Measure.restrict_restrict hm,hu,
   Measure.restrict_smul,Measure.restrict_eq_self_of_ae_mem (s:=D)
    ((ae_dirac_iff hm).mpr (Cell.jump_disp ht))]
 next hw =>
  rw [Measure.restrict_eq_zero, ← compl_compl ((S.cell y).disp (T.cell z))]
  change ∀ᵐ d ∂gamma F w,d∉(S.cell y).disp (T.cell z)
  exact (s.ae_isolate h w).mono fun _ hd hm => hw (hd hm).1
omit s in
private lemma seam_eq {P Q:Profile} (h:P.Regular F) (w:Place F) (a:ℝ)
  (hp : ∀ x,P.down F x≠0 → potential F w Q x=a):
  seamContact F w P Q=F.mass w*(P.mu*a):=by
 rw [seamContact,h.atLevel.mu_eq, ← integral_mul_const]
 congr 1
 refine integral_congr_ae (Eventually.of_forall fun x => ?_)
 by_cases hx:P.down F x=0
 · simp [hx]
 · simp only [hp x hx]
private lemma edge_seam (h:s.g.Edge bad y z q) (w:Place F):
  seamContact F w (S.P y) (T.Q z) =
   F.mass w*((S.P y).mu *
    if w∈(S.cell y).links (T.cell z) q then weight q else 0):=by
 refine seam_eq (S.regP y) _ _ (fun x hx => ?_)
 have hm:=S.downP_mem hx
 have hv : ∀ d∉(S.cell y).disp (T.cell z),(T.Q z).down F (x*d)=0:=by
  intro d hd
  by_contra hn
  exact hd (Cell.mem_disp hm (T.downQ_mem hn))
 rw [potential, ← setIntegral_eq_integral_of_forall_compl_eq_zero hv,s.gamma_disp h]
 split
 · have he:((S.cell y).jump (T.cell z) q).R=size q:=exp_log (size_pos _)
   rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal
     (log_pos (one_lt_size q)).le,smul_eq_mul,
     T.downQ_eq (Cell.jump_mem h.hit hm),TimeType.mul_R,he,weight]
   have:=x.R_pos
   have:=size_pos q
   field_simp
 · simp
omit s in
private lemma contact_sum {P Q:Profile} (hp:P.Regular F) (hq:Q.Regular F)
  (ha:Apart P Q) (u:Finset (Place F))
  (hz : ∀ w∉u,seamContact F w P Q=0):
  P.contact Q = ∑ w∈u,seamContact F w P Q:=
 (hp.phase.hasSum_seamContact hq.phase ha.ae).tsum_eq.symm.trans (tsum_eq_sum hz)
lemma edge_contact (h:0<s.g.flow bad y z):
  (S.P y).contact (T.Q z)=S.mass y*s.g.step bad y z:=by
 obtain ⟨q,hq⟩:=s.g.edge_of_pos h
 rw [contact_sum (S.regP y) (T.regQ z) (s.apart y z) ((S.cell y).links (T.cell z) q)]
 · rw [hq.step_eq,Geom.k,Finset.mul_sum,Finset.mul_sum]
   refine Finset.sum_congr rfl (fun w hw => ?_)
   rw [s.edge_seam hq,ite_eq_left hw,S.muP]
   ring
 · intro w hw
   rw [s.edge_seam hq,ite_eq_right hw,mul_zero,mul_zero]
private lemma nonedge_seam (h : ¬ 0<s.g.flow bad y z) {w:Place F}
  (hw:Good bad (C*L) w):
  seamContact F w (S.P y) (T.Q z)=0:=by
 rw [seam_eq (S.regP y) w 0]
 · simp
 · intro x hx
   unfold potential
   rw [integral_eq_zero_of_ae,mul_zero]
   filter_upwards [s.ae_edge hw] with d hd
   by_contra hn
   exact h (hd _ _ (Cell.mem_disp (S.downP_mem hx) (T.downQ_mem hn)))
lemma cell_error (u:Finset (Place F))
  (hu : ∀ w∉u,Good bad (C*L) w) (y z):
  |(S.P y).contact (T.Q z)-S.mass y*s.g.step bad y z| ≤
   ∑ w∈u,seamContact F w (S.P y) (T.Q z):=by
 rcases (s.g.flow_nonneg bad y z).eq_or_lt with h | h
 · have he:s.g.step bad y z=0:=(mul_eq_zero.mp h.symm).resolve_left (T.pos z).ne'
   rw [he,mul_zero,sub_zero,abs_of_nonneg ((S.regP y).phase.contact_nonneg
    (T.regQ z).phase (s.apart y z).ae)]
   exact (contact_sum (S.regP y) (T.regQ z) (s.apart y z) u
    (fun w hw => s.nonedge_seam (not_lt.mpr h.ge) (hu w hw))).le
 · rw [s.edge_contact h,sub_self,abs_zero]
   exact Finset.sum_nonneg fun w _ => seamContact_nonneg
    (S.regP y).nonneg (T.regQ z).nonneg w
end Scene
open Guard Rank
section Pair
variable {v:FPlace F} {b:F.Time}
end Pair
namespace Scene
variable (s:Scene S T bad R L X C W H δ)
include s
variable {y:I×Y} {z:J×Z} {q:Nat.Primes} {v:FPlace F}
open scoped Classical
end Scene
end CurveBSD.BSD.P7.Graph
end
section
open Filter
open MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
namespace Sash
open Rx Tape Guard
open Filter Topology MeasureTheory MeasureTheory
open scoped ENNReal
variable {F:Level} {v u:Place F} {k:F.G} {P Q:Rx} {p:Profile}
variable {s r b a ε:ℝ} {c:ℝ≥0∞}
structure Tail (v:Place F) (k:F.G) (s a:ℝ) (p:Profile):Prop where
 reg:p.Regular F
 late ⦃x:F.Time⦄:p.down F x≠0 → a≤x.t∧x.g•v=k•v
 bound : p.mu ≤ s * F.mass (k • v)
 fee (w:FPlace F) (h:v = .finite w) (x):
  ∑' y:orbit w x,ENNReal.ofReal
   (Guard.period w/Guard.index w*p.down F y)≤ENNReal.ofReal s
lemma active_add (v:Place F) (S:Set F.Time):
  active v S (P+Q)⊆active v S P∪active v S Q:=by
 rintro x ⟨hx,lt⟩
 rw [depth_add] at lt
 by_cases h:0<Guard.depth v P x
 · exact .inl ⟨hx,h⟩
 exact .inr ⟨hx,by linarith⟩
section Finite
variable (w:FPlace F)
lemma late {x y:F.Time} (lt:y.t<x.t):
  M w (some x) (some y)≤M w none (some y):=by
 by_contra! h
 apply lt_irrefl _
  (lt_M_trans w (x:=none) _ h)
 rw [M_none,M_none]
 gcongr
 · exact (index_inv_pos w).ne'
 · exact ENNReal.inv_ne_top.mpr (index_pos' w).ne'
 · exact (period_pos' w).ne'
 · exact ENNReal.ofReal_ne_top
 · exact (ENNReal.ofReal_lt_ofReal_iff x.R_pos).mpr (Real.exp_lt_exp.mpr lt)
lemma finCharge_add {R:Rx} (x) (hp:0≤P) (hr:0≤R):
  finCharge w x (P+R) Q=finCharge w x P Q+finCharge w x R Q:=by
 simp only [finCharge,weight_add _ _ hp hr,add_mul,ENNReal.tsum_add]
lemma finite_tail (hp:0≤P) (n:Q.x=0)
  (early : ∀ y:F.Time,Q.seam.down F y≠0 → y.t<a)
  (hs : 0 < s) (lt : b ≤ s) (t : Tail (.finite w) k b a p)
  (bill:Bill (.finite w) k (P+pin (k•Place.finite w) s) Q c):
  Bill (.finite w) k (P+ofSeam p) Q c:=by
 classical
 intro x e
 let u:=k•Place.finite w
 have hp':=Reg.ofSeam t.reg
 have hu:=pin_reg u hs.le
 have tail {z y} (hz:z∈finPts w x (ofSeam p)) (hy:y∈finPts w x Q):
   M w z y≤M w none y:=by
  rcases z with _|z
  · exact le_rfl
  rcases y with _|y
  · have h:=hy.2
    simp [Guard.depth,n] at h
  exact late w ((early y hy.2.ne').trans_le (t.late hz.2.ne').1)
 let v:=x.g•Place.finite w
 have fee:(∑' z:points (orbit w x),weight w v (ofSeam p) z) ≤
   weight w v (pin u s) none:=by
  rw [tsum_points,weight_none,weight_none,pin_down,ite_eq_left e]
  simp only [x_ofSeam,Pole.down_zero,ENNReal.ofReal_zero,mul_zero,
   ENNReal.zero_div,zero_add,weight_some,seam_ofSeam]
  have f:=(t.fee w rfl x).trans (ENNReal.ofReal_le_ofReal lt)
  have i : (0:ℝ) < index w := by exact_mod_cast index_pos w
  simp only [ENNReal.ofReal_mul (div_nonneg (period_pos w).le i.le),
   ENNReal.ofReal_div_of_pos i,ENNReal.ofReal_natCast,ENNReal.tsum_mul_left] at f
  rw [div_eq_mul_inv,mul_right_comm, ← div_eq_mul_inv] at f
  rwa [ENNReal.le_div_iff_mul_le (Or.inl (period_pos' w).ne') (Or.inl ENNReal.ofReal_ne_top),
   mul_comm,mul_comm (index w:ℝ≥0∞), ← ENNReal.div_le_iff
    (index_pos' w).ne' (by simp)]
 refine le_trans (add_le_add ?_ ?_) (bill x e)
 · rw [finCharge_add w x hp hp'.nonneg,finCharge_add w x hp hu.nonneg]
   apply add_le_add le_rfl
   unfold finCharge
   refine le_trans ?_ (ENNReal.le_tsum (a:=⟨none,none_mem_points _⟩))
   refine le_trans ?_ (mul_le_mul' fee le_rfl)
   rw [← ENNReal.tsum_mul_right]
   refine ENNReal.tsum_le_tsum fun z => ?_
   rcases eq_or_ne (weight w v (ofSeam p) z) 0 with e0|pos
   · rw [e0,zero_mul,zero_mul]
   have hz:(z:Point F)∈finPts w x (ofSeam p):=
    ⟨z.prop,(weight_pos ..).mp (pos_iff_ne_zero.mpr pos)⟩
   exact mul_le_mul' le_rfl (iSup₂_le fun y hy => (tail hz hy).trans (le_peak w x hy _))
 refine ENNReal.tsum_le_tsum fun y => ?_
 rcases eq_or_ne (weight w v Q y) 0 with e0|pos
 · rw [e0,zero_mul,zero_mul]
 have hy:(y:Point F)∈finPts w x Q:=⟨y.prop,(weight_pos ..).mp (pos_iff_ne_zero.mpr pos)⟩
 refine mul_le_mul' le_rfl (iSup₂_le fun z hz => ?_)
 rcases active_add _ _ hz with h|h
 · exact le_peak w x (active_mono _ _ (le_add_of_nonneg_right hu.nonneg) h) _
 rw [M_comm]
 refine (tail h hy).trans ?_
 rw [M_comm]
 refine le_peak w x (active_mono _ _ (le_add_of_nonneg_left hp) ⟨none_mem_points _,?_⟩) _
 rw [Guard.depth,pin_down,ite_eq_left e]; exact hs
end Finite
section Arch
variable (w:IPlace F)
lemma tail_volume (t:Tail (.infinite w) k s a p):
  (∫ x, p.down F ⟨x,k⟩) + (∫ x, p.down F ⟨x,k * w.conjOver ℚ⟩) ≤ s * 2 := by
 classical
 let:=Fintype.ofFinite F.G
 have d:(0:ℝ)<F.degree:=by exact_mod_cast F.degree_pos
 have m:F.mass (k•Place.infinite w)=2/F.degree:=by
  rw [Place.smul_infinite]
  have h:(k•w).localDegree=2:=
   (IPlace.localDegree_eq_two_iff _).mpr
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr (NumberField.IsTotallyComplex.isComplex _))
  change ((k•w).localDegree:ℝ)/F.degree=_
  rw [h]; norm_num
 have b:=t.bound
 rw [t.reg.atLevel.mu_eq,TimeType.integral_eq_sum (p.integrable_down F),smul_eq_mul,
  ← Nat.card_eq_fintype_card,F.card_G,m,mul_div_assoc',← div_eq_inv_mul,
  div_le_div_iff_of_pos_right d] at b
 rw [← Finset.sum_pair (mul_conj_ne w k).symm (f:=fun g => ∫ x,p.down F ⟨x,g⟩)]
 exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun g _ _ =>
  integral_nonneg fun _ => t.reg.nonneg _) b
lemma arch_tail (hp:0≤P) (hs:0<s) (hr:0<r) (lt:r<1)
  (bill:Bill (.infinite w) k (P+pin (k•Place.infinite w) s) Q c):
  ∀ᶠ a in atTop, ∀ p,Tail (.infinite w) k (s*r) a p →
   Bill (.infinite w) k (P+ofSeam p) Q c:=by
 classical
 obtain ⟨f,sp,b⟩:=bill
 have z:0<f 0:=by
  apply sp.left (x:=none)
  exact active_mono _ _ (le_add_of_nonneg_left hp)
   ⟨none_mem_points _,by rw [Guard.depth,pin_down,ite_eq_left rfl]; exact hs⟩
 have d:0<f 0*r:=mul_pos z hr
 filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually
  (gt_mem_nhds (sub_pos.mpr (mul_lt_of_lt_one_right z lt)))] with a ha p t
 have radius {x:F.Time} (hx:p.down F x≠0):f 0*r≤f (coord k (some x)):=by
  have q:=sp.lip.dist_le_mul 0 (coord k (some x))
  have e : |coord k (some x)| = Real.exp (-x.t):=by
   rw [coord]; split <;> simp
  rw [Real.dist_eq,Real.dist_eq,zero_sub,abs_neg,e,abs_le] at q
  norm_num at q
  change Real.exp (-a)<_ at ha
  linarith [Real.exp_le_exp.mpr (neg_le_neg (t.late hx).1)]
 have u:=pin_reg (k•Place.infinite w) hs.le
 refine ⟨f,⟨sp.lip,?_,sp.right⟩,le_trans (add_le_add ?_ le_rfl) b⟩
 · intro x hx
   rcases active_add _ _ hx with h|h
   · exact sp.left (active_mono _ _ (le_add_of_nonneg_right u.nonneg) h)
   rcases x with _|x
   · exact z
   exact d.trans_le (radius h.2.ne')
 rw [archCharge_add _ _ sp.lip.continuous hp (Reg.ofSeam t.reg).nonneg,
  archCharge_add _ _ sp.lip.continuous hp u.nonneg]
 apply add_le_add le_rfl
 have m (g):(∫⁻ x,meter k f (ofSeam p) g x) ≤
   ENNReal.ofReal (∫ x,p.down F ⟨x,g⟩)/ENNReal.ofReal (f 0*r):=by
  rw [ofReal_integral_eq_lintegral_ofReal
   ((TimeType.integrable_iff_finite.mp (p.integrable_down F)) g) (.of_forall fun _ => t.reg.nonneg _),
   div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr d).ne')]
  refine lintegral_mono fun x => ?_
  rw [meter,seam_ofSeam, ← div_eq_mul_inv]
  by_cases n:p.down F ⟨x,g⟩=0
  · simp [n]
  exact ENNReal.div_le_div le_rfl (ENNReal.ofReal_le_ofReal
   ((radius n).trans (le_abs_self _)))
 rw [archCharge,archCharge,x_ofSeam,Pole.down_zero,ENNReal.ofReal_zero,ENNReal.zero_div,zero_add,
  pin_down,ite_eq_left rfl,abs_of_pos z]
 refine le_trans (ENNReal.div_le_div_right (add_le_add (m _) (m _)) _) (le_trans ?_ le_self_add)
 have nn (g):0 ≤ ∫ x,p.down F ⟨x,g⟩:=integral_nonneg fun _ => t.reg.nonneg _
 rw [← ENNReal.add_div,← ENNReal.ofReal_add (nn _) (nn _)]
 refine le_trans (ENNReal.div_le_div_right
  (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (tail_volume w t)) _) _) ?_
 rw [← ENNReal.ofReal_div_of_pos d, ← ENNReal.ofReal_div_of_pos z,
  ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (by norm_num)]
 exact ENNReal.ofReal_le_ofReal (by field_simp; exact le_rfl)
end Arch
open H Realm
universe u
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
variable {t g w:ℝ}
lemma pin_zero (v:Place F):pin v 0=0:=by simp [pin]
lemma pulse (v:Place F) (k:F.G) (S:Set ℝ) (fin:S.Finite)
  (ht:0≤t) (hg:0<g):
  ∃ r, 0 < r ∧ r < 1 ∧ ∀ᶠ a in atTop, ∃ p, ∀ s ∈ S, 0 ≤ s →
   Tail v k (s*r) a (s•p)∧Replaces T (k•v) s (t•coin A F v) (s•p) g:=by
 let B:=palette (k•v) v
 let Near s b a ε := ∀ R:Pack F,R.Harmonic (toll v) 1 B (s*b) a ε →
  Replaces T (k•v) s (t•coin A F v) R.p g
 have lift : ∀ᶠ b in 𝓝[<] (1:ℝ), ∀ s∈S,0<s → ∀ᶠ a in atTop,
   ∀ᶠ ε in 𝓝[>] 0,Near s b a ε:=
  fin.eventually_all.mpr fun s _ => eventually_all.mpr fun hs =>
   replaces T (trueLight T) rfl hs ht hg
 obtain ⟨b,⟨pos,lt⟩,near⟩:=((show ∀ᶠ b in 𝓝[<] (1:ℝ),0<b∧b<1 from
  Ioo_mem_nhdsLT one_pos).and lift).exists
 obtain ⟨r,br,lt⟩:=exists_between lt
 refine ⟨r,pos.trans br,lt, ?_⟩
 filter_upwards [fin.eventually_all.mpr (fun s hs => eventually_all.mpr (near s hs))] with a ok
 have ev : ∀ᶠ ε in 𝓝[>] 0, ∀ s∈S,0<s → Near s b a ε∧s*b+ε ≤ s*r:=by
  refine fin.eventually_all.mpr fun s hs => eventually_all.mpr fun n => ?_
  filter_upwards [ok s hs n,eventually_nhdsWithin_of_eventually_nhds
   (ge_mem_nhds (sub_pos.mpr (mul_lt_mul_of_pos_left br n)))] with ε h e
  exact ⟨h,(le_sub_iff_add_le').mp e⟩
 obtain ⟨ε,e,good⟩:=((show ∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε from self_mem_nhdsWithin).and ev).exists
 let W:={w:FPlace F | v = .finite w}
 have ws:W.Subsingleton:=
  fun _ hx _ hy => Place.finite.inj (hx.symm.trans hy)
 obtain ⟨p,hp⟩:=(toll_rate v).exists_pulse B a e _ (fin.image (· * b)) W ws.finite
 refine ⟨b•p,fun s hs nn => ?_⟩
 rcases nn.eq_or_lt with eq|n
 · rw [← eq,zero_smul,zero_mul]
   refine ⟨⟨.zero,by simp,by simp,by simp⟩,by simp,?_⟩
   intro d w _ _
   rw [pin_zero,add_zero,add_zero]
   exact ⟨(GLE.of_le le_rfl).weaken hg.le,(GLE.of_le le_rfl).weaken hg.le⟩
 obtain ⟨R,h,e,tax⟩:=hp _ ⟨s,hs,rfl⟩ (mul_pos n pos)
 rw [smul_smul,← e]
 obtain ⟨replace,lt⟩:=good s hs n
 refine ⟨⟨R.reg,fun _ => h.support,h.upper.trans ?_,fun w hw x =>
  (tax w hw x).trans (ENNReal.ofReal_le_ofReal lt)⟩,replace R h⟩
 unfold B
 rw [palette_volume (g:=k) rfl]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left br.le n.le) (F.mass_pos _).le
variable {T}
def redo (u:Place F) (p:Profile) (P:Rx):=
 ofSeam (P.seam+P.x.down F u•p)
lemma redo_add (u:Place F) (p) (P Q):redo u p (P+Q)=redo u p P+redo u p Q:=by
 unfold redo
 rw [seam_add,x_add,Pole.down_add,add_smul,add_add_add_comm,ofSeam_add]
lemma redo_eq (hp:P.Reg F) (cp:Chart v u P) (e:P.x.down F u=0) (p):
  redo u p P=P:=by
 rw [redo,e,zero_smul,add_zero]
 conv_rhs => rw [pin_repr hp cp,e,pin_zero,add_zero]
abbrev Runs (v:Place F) (k:F.G) (r a:ℝ) (p:Profile) (P:Rx):=
 Tail v k (P.x.down F (k•v)*r) a (P.x.down F (k•v)•p)
lemma Runs.reg' (h:Runs v k r a p P) (hp:P.Reg F):(redo (k•v) p P).Reg F:=
 Reg.ofSeam (hp.reg.add h.reg)
lemma Runs.chart (h:Runs v k r a p P) (cp:Chart v (k•v) P):
  Chart v (k•v) (redo (k•v) p P):=by
 constructor
 · intro x n
   by_cases e:P.seam.down F x=0
   · rw [redo,seam_ofSeam,Profile.down_add,e,zero_add] at n
     exact (h.late n).2
   exact cp.seam e
 simp [redo]
lemma early (hq:Q.Reg F):
  ∀ᶠ a in atTop, ∀ y:F.Time,Q.seam.down F y≠0 → y.t<a:=by
 obtain ⟨d,le⟩:=(hq.reg.compact.hasCompactSupport_down F).bddAbove_image
  TimeType.continuous_t.continuousOn
 filter_upwards [eventually_gt_atTop d] with a ha y n
 exact (le ⟨y,subset_tsupport _ n,rfl⟩).trans_lt ha
lemma Runs.apart (h:Runs v k r a p P) (hp:P.Reg F) (hq:Q.Reg F)
  (apart:P⊓Q=0) (early : ∀ y:F.Time,Q.seam.down F y≠0 → y.t<a):
  redo (k•v) p P⊓Q=0:=by
 apply apart_down (h.reg' hp) hq _ (by simp [redo])
 intro x hx n
 have z:min (P.seam.down F x) (Q.seam.down F x)=0:=by
  rw [← Profile.down_inf,← seam_inf,apart]; rfl
 have e:P.seam.down F x=0:=by grind
 rw [redo,seam_ofSeam,Profile.down_add,e,zero_add] at hx
 exact (early x n).not_ge (h.late hx).1
lemma Bill.run (bill:Bill v k P Q c) (hp:P.Reg F)
  (cp:Chart v (k•v) P) (hq:Q.Reg F) (n:Q.x=0) (hr:0<r) (lt:r<1):
  ∀ᶠ a in atTop, ∀ p,Runs v k r a p P → Bill v k (redo (k•v) p P) Q c:=by
 rcases (Pole.down_nonneg hp.x (k•v)).eq_or_lt with e|s
 · exact .of_forall fun _ p _ => by rw [redo_eq hp cp e.symm]; exact bill
 rw [pin_repr hp cp] at bill
 simp only [redo,ofSeam_add]
 have pos:=(Reg.ofSeam hp.reg).nonneg
 cases v with
 | finite w =>
   exact (early hq).mono fun _ f _ h =>
    finite_tail w pos n f s (mul_lt_of_lt_one_right s lt).le h bill
 | infinite w =>
   exact (arch_tail w pos s hr lt bill).mono fun _ f _ h => f _ h
variable {D:Rx}
lemma Plain.redo_paid (h:Plain T v k s)
  (sq:Square F w D P Q)
  (cd:Chart v (k•v) D) (cp:Chart v (k•v) P) (cq:Chart v (k•v) Q)
  (e:Q.x.down F (k•v)=0) (bill:Bill v k P Q (ENNReal.ofReal s)):
  Paid T v w D P Q s:=by
 refine paid_of_near sq fun t ht g hg => ?_
 let u:=k•v
 let S:Set Rx:={P,D,D+P,D+Q,D+P+Q}
 have fin:S.Finite:=by simp [S]
 have n:Q.x=0:=by rw [← redo_eq sq.right cq e 0]; rfl
 obtain ⟨r,hr,lt,ev⟩:=pulse T v k _ (fin.image (fun R => R.x.down F u)) ht hg
 obtain ⟨a,⟨f,b⟩,p,lift⟩:=
  (((early sq.right).and (bill.run sq.left cp sq.right n hr lt)).and ev).exists
 have lp {R} (m:R∈S) (reg:Reg F R):=lift _ ⟨R,m,rfl⟩ (Pole.down_nonneg reg.x _)
 have near {R} (m:R∈S) (reg:Reg F R) (c:Chart v u R) (wide:R.mu<w):
   NearRed T w (t•coin A F v) R (redo u p R) g:=by
  nth_rw 1 [pin_repr reg c]
  exact (lp m reg).2.2 reg.reg (by rwa [← pin_repr reg c])
 refine ⟨redo u p D,redo u p P,redo u p Q,
  near (by simp [S]) sq.prior cd sq.wide_prior,?_,?_,?_⟩
 · rw [← redo_add]
   exact near (by simp [S]) (sq.prior.add sq.left) (cd.add cp) sq.wide_left
 · rw [← redo_add]
   exact near (by simp [S]) (sq.prior.add sq.right) (cd.add cq) sq.symm.wide_left
 have cost {R} (m:R∈S) (reg:Reg F R) (c:Chart v u R):
   (redo u p R).mu≤R.mu:=by
  conv_rhs => rw [pin_repr reg c,mu_add,pin_mu,mu_ofSeam]
  rw [redo,mu_ofSeam,Profile.mu_add]
  exact add_le_add le_rfl (lp m reg).2.1
 have wide:(redo u p D+redo u p P+redo u p Q).mu<w:=by
  rw [← redo_add,← redo_add]
  exact (cost (by simp [S]) ((sq.prior.add sq.left).add sq.right)
   ((cd.add cp).add cq)).trans_lt sq.wide
 rw [redo_eq sq.right cq e] at wide ⊢
 have d:Runs v k r a p D:=(lp (by simp [S]) sq.prior).1
 have l:Runs v k r a p P:=(lp (by simp [S]) sq.left).1
 exact h ⟨d.reg' sq.prior,l.reg' sq.left,sq.right,
  l.apart sq.left sq.right sq.apart f,wide⟩ rfl rfl n (l.chart cp) cq (b p l)
lemma one_plain (h : ∀ k,Plain T v k s):One T v s:=by
 intro k w D P Q sq d p q a c b
 by_cases e:Q.x.down F (k•v)=0
 · exact Plain.redo_paid (h k) sq d p q e (bill sq.left sq.right p q a c b)
 have e':P.x.down F (k•v)=0:=by
  have z:min (P.x.down F (k•v)) (Q.x.down F (k•v))=0:=by
   rw [← Pole.down_inf,← x_inf,sq.apart,x_zero,Pole.down_zero]
  rcases min_choice (P.x.down F (k•v)) (Q.x.down F (k•v)) with g|g
  · exact g.symm.trans z
  · exact (e (g.symm.trans z)).elim
 exact (Plain.redo_paid (h k) sq.symm d q p e' (bill sq.right sq.left q p c a b.symm)).symm
end Sash
end Wild
end CurveBSD.BSD.P2
end
section
open Filter
open MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
namespace Sash
open Rx Tape Guard H
open Filter Topology MeasureTheory MeasureTheory
open scoped ENNReal
variable {F:Level} {G:Fence} {v:Place F} {k:F.G} {D P Q:Rx}
structure Bars (v:Place F) (k:F.G) (G:Fence) where
 top:Rx
 reg:top.Reg F
 chart:Chart v (k•v) top
 S:Finset (Strip F)
 h:Strip F → ℝ
 slit ⦃I⦄:I∈S → G.Slit I
 pos ⦃I⦄:I∈S → 0<h I
 floor ⦃I x⦄:I∈S → x∈I.set → h I≤top.seam.down F x
 le:(∑ I∈S,I.panel (h I))≤top
namespace Bars
variable {I J:Strip F}
variable (L R:Bars v k G)
def bar (I:Strip F):=I.panel (L.h I)
def total := ∑ I∈L.S,L.bar I
lemma ok (i:I∈L.S):(L.bar I).Reg F:=(I.steps_panel (L.pos i).le).toReg
lemma ok_total:L.total.Reg F:=reg_sum (fun _ i => L.ok i)
lemma pin:L.total.x=0:=by simp [total,bar,Strip.panel]
lemma lit (i:I∈L.S) {x} (hx:x∈I.set):0<L.top.seam.down F x:=
 (L.pos i).trans_le (L.floor i hx)
lemma loc (i:I∈L.S):I.g•v=k•v:=
 L.chart.seam (x:=I.tip) (L.lit i I.right_mem).ne'
lemma disjoint (sep:L.top⊓R.top=0) (i:I∈L.S) (j:J∈R.S):
  Disjoint I.set J.set:=by
 refine Set.disjoint_left.mpr fun x hx hy => ?_
 have h:=lt_min (L.lit i hx) (R.lit j hy)
 rw [← Profile.down_inf,← seam_inf,sep] at h
 exact lt_irrefl _ h
lemma bars (hp:P.Reg F) (c:Chart v (k•v) P) (G:Fence):
  ∃ L:Bars v k G,L.top=P∧L.total.seam =ᵐ[volume] G.lower P.seam:=by
 obtain ⟨S,h,m,trim⟩:=Fence.panels (G.cuts_lower hp.reg.lsc) (G.lower_reg hp.reg)
 refine ⟨⟨P,hp,c,S,h,(fun _ i => (m _ i).1),(fun _ i => (m _ i).2.1),?_,
  trim.le.trans ⟨G.lower_le hp.reg.lsc,hp.nonneg.2⟩⟩,rfl,trim.ae⟩
 intro I x i hx
 exact (m _ i).2.2.trans_le (Fence.lower_closed hp.reg.lsc (m _ i).1 hx)
lemma fills (hp:P.Reg F) (c:Chart v (k•v) P) (n:P.x=0) {d} (hd:0<d):
  ∃ L : ∀ m,Bars v k (Fence.dyadic hd m),(∀ m,(L m).top=P) ∧
   Fills F P (fun m => (L m).total):=by
 choose L eq ae using fun m => bars hp c (Fence.dyadic hd m)
 refine ⟨L,eq,fun m => (L m).ok_total,fun m => (L m).le.trans_eq (eq m), ?_,
  fun m => (L m).pin.trans n.symm⟩
 rw [← F.ae_resTime]
 filter_upwards [ae_all_iff.mpr ae] with x hx
 simp only [fun m => (L m).ok_total.reg.atLevel.down_resTime,hp.reg.atLevel.down_resTime,hx]
 exact Fence.tendsto_lower hd hp.reg.lsc x
end Bars
universe u
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
variable {w s:ℝ}
def OnBars (v:Place F) (k:F.G) (G:Fence) (s:ℝ):Prop:=
 ∀ (L R:Bars v k G),L.top⊓R.top=0 →
  Bill v k L.top R.top (ENNReal.ofReal s) →
  ∀ ⦃w D⦄,Square F w D L.total R.total → D.x=0 →
  Paid T v w D L.total R.total s
variable {T}
lemma plain_bars {d} (hd:0<d)
  (h : ∀ᶠ m in atTop,OnBars T v k (Fence.dyadic hd m) s):
  Plain T v k s:=by
 intro w D P Q sq n p q c d b
 obtain ⟨L,e,f⟩:=Bars.fills sq.left c p hd
 obtain ⟨R,E,g⟩:=Bars.fills sq.right d q hd
 refine f.paid g sq (h.mono fun m hm k => hm (L m) (R m) ?_ ?_ k n)
 · rw [e,E]; exact sq.apart
 rwa [e,E]
namespace Bars
variable (L R:Bars v k G)
variable {I:Strip F}
omit [T.Detection] in
lemma fee_grid {U V:Finset (Strip F)} (u:U⊆L.S) (v':V⊆R.S)
  (sq:Square F w D (∑ I∈U,L.bar I) (∑ J∈V,R.bar J)) (no:D.x=0)
  (hs : 0 ≤ s) {a b : Strip F → ℝ≥0∞}
  (le : ∑ I∈U,a I + ∑ J∈V,b J≤ENNReal.ofReal s)
  (h : ∀ I∈U, ∀ J∈V,a I≠⊤ → b J≠⊤ →
   Pays T v (L.bar I) (a I).toReal (R.bar J) (b J).toReal):
  Paid T v w D (∑ I∈U,L.bar I) (∑ J∈V,R.bar J) s:=by
 obtain ⟨fa,fb⟩:=ENNReal.add_ne_top.mp (le.trans_lt ENNReal.ofReal_lt_top).ne
 have A':=ENNReal.sum_ne_top.mp fa
 have B':=ENNReal.sum_ne_top.mp fb
 have r:=ENNReal.toReal_mono ENNReal.ofReal_ne_top le
 rw [ENNReal.toReal_ofReal hs,ENNReal.toReal_add fa fb,
  ENNReal.toReal_sum A',ENNReal.toReal_sum B'] at r
 exact ((grid (a:=fun i => (a i).toReal) (b:=fun j => (b j).toReal)
  (fun i hi => ⟨L.ok (u hi),rfl,ENNReal.toReal_nonneg⟩)
  (fun j hj => ⟨R.ok (v' hj),rfl,ENNReal.toReal_nonneg⟩)
  (fun i hi j hj => h i hi j hj (A' i hi) (B' j hj))).paid sq no).more r
lemma core {x} (nz:(L.bar I).seam.down F x≠0):x∈I.core:=by
 classical
 rw [bar,Strip.panel_down] at nz
 exact by_contra fun n => nz (ite_eq_right n)
lemma on:On (L.bar I).seam I.set:=fun _ nz => I.core_sub (L.core nz)
lemma cap (i:I∈L.S):Cap F (L.bar I).seam (L.h I):=by
 classical
 refine ⟨(L.ok i).reg,fun x => ?_⟩
 rw [bar,Strip.panel_down]
 split
 · exact le_rfl
 exact (L.pos i).le
end Bars
section Finite
open scoped Classical Pointwise
variable {u:FPlace F} {I J:Strip F}
lemma fin_bound (o:SameOrbit u I.tip J.tip)
  (i:I.len<Guard.period u) (j:J.len<Guard.period u):
  ENNReal.ofReal (ratio (.finite u) I J)≤M u (some I.tip) (some J.tip):=by
 by_cases e:I.tip=J.tip
 · rw [e,M_self]; exact le_top
 rw [M_eq_gamma u o e,ratio,ENNReal.ofReal_mul (Real.exp_pos _).le]
 refine mul_le_mul' le_rfl ((ENNReal.ofReal_toReal_le).trans (measure_mono_ae ?_))
 filter_upwards [ae_gamma_mem_deck u] with z hz
 rw [← Strip.set_inv, ← Strip.set_mul]
 intro h
 let b:=I.tip⁻¹*J.tip
 have a:SameOrbit u z b:=(deckGroup u).mul_mem ((deckGroup u).inv_mem hz) o
 have lt : |b.t-z.t| < Guard.period u:=by
  have low : -I.b+J.a≤z.t:=h.1.1
  have high:z.t ≤ -I.a+J.b:=h.1.2
  change |-I.b+J.b-z.t| < _
  unfold Strip.len at i j
  rw [abs_lt]
  constructor <;> linarith
 exact TimeType.ext (a.t_eq lt) h.2
def orbitID (u:FPlace F) (I:Strip F):=orbit u I.tip
lemma orbitID_eq (rep:G.Repeats (Guard.period u)) (i:G.Slit I) (j:G.Slit J)
  {x y} (hx:x∈I.core) (hy:y∈J.core) (o:SameOrbit u x y):
  orbitID u I=orbitID u J:=by
 apply SameOrbit.orbit_eq
 obtain ⟨m,eq,g⟩:=(sameOrbit_iff u).mp o
 rw [hx.2,hy.2] at g
 refine (sameOrbit_iff u).mpr ⟨m,?_,g⟩
 have e:=(j.eq (rep.gap i m) hy.1 (by constructor <;> linarith [hx.1.1,hx.1.2])).2
 exact (show J.b-I.b=_ by linarith)
namespace Bars
variable (L R:Bars (.finite u) k G)
def fiber (o):=L.S.filter (fun i => orbitID u i=o)
lemma sub (o):L.fiber o⊆L.S:=Finset.filter_subset _ _
def chunk (o) := ∑ I∈L.fiber o,L.bar I
lemma split (rep:G.Repeats (Guard.period u)) {a b} (ne:a≠b):
  Apart (.finite u) (L.chunk a) (R.chunk b):=by
 have reg:=reg_sum (fun J h => R.ok (R.sub b h))
 refine Apart.sum reg fun I i => (Apart.sum (L.ok (L.sub a i)) fun J j => ?_).symm
 obtain ⟨hi,rfl⟩:=Finset.mem_filter.mp i
 obtain ⟨hj,rfl⟩:=Finset.mem_filter.mp j
 refine Apart.symm ⟨L.ok hi,R.ok hj,
  apart_down (L.ok hi) (R.ok hj) ?_ (by simp [bar,Strip.panel]),
  contact_zero ?_ (by simp [bar,Strip.panel]) (by simp [bar,Strip.panel])⟩
 · exact fun _ h g => ne (orbitID_eq rep (L.slit hi) (R.slit hj)
    (L.core h) (R.core g) (.refl ..))
 intro x
 filter_upwards [ae_gamma_mem_deck u] with y hy h g
 apply ne
 refine orbitID_eq rep (L.slit hi) (R.slit hj) (L.core h) (R.core g) ?_
 rwa [sameOrbit_def,inv_mul_cancel_left]
lemma parts (rep:G.Repeats (Guard.period u)):
  Parts (.finite u) L.total (L.S.image (orbitID u)) L.chunk where
 reg a _:=reg_sum fun _ h => L.ok (L.sub a h)
 sum:=Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem _) _
 apart _ _ _ _:=L.split L rep
variable (x:F.Time)
def tab (I:Strip F):=
 weight u (x.g•Place.finite u) L.top (some I.tip)*peak u x R.top (some I.tip)
lemma tip_orbit (i:I∈L.fiber (orbit u x)):SameOrbit u x I.tip:=
 show I.tip∈orbit u x by rw [← (Finset.mem_filter.mp i).2]; exact self_mem_orbit ..
lemma active (i:I∈L.fiber (orbit u x)):
  some I.tip∈finPts u x L.top:=
 ⟨some_mem_points.mpr (L.tip_orbit x i),L.lit (L.sub _ i) I.right_mem⟩
lemma tabs:
  ∑ I∈L.fiber (orbit u x),L.tab R x I≤finCharge u x L.top R.top:=by
 let t:=L.fiber (orbit u x)
 let f:t → points (orbit u x):=fun i => ⟨_,(L.active x i.prop).1⟩
 rw [← t.sum_attach,Finset.attach_eq_univ, ← tsum_fintype (L := .unconditional _)]
 unfold finCharge
 refine Summable.tsum_le_tsum_of_inj f ?_ (fun _ _ => zero_le) (fun _ => le_rfl)
  ENNReal.summable ENNReal.summable
 intro i j e
 exact Subtype.ext ((L.slit (L.sub _ i.prop)).tip (L.slit (L.sub _ j.prop))
  (Option.some.inj (congrArg Subtype.val e)))
lemma pay (i:I∈L.fiber (orbit u x)) (j:J∈R.fiber (orbit u x))
  {r} (bound:ENNReal.ofReal r≤M u (some I.tip) (some J.tip))
  (fin:L.tab R x I≠⊤):
  L.h I*r≤(L.tab R x I).toReal:=by
 rw [← ENNReal.ofReal_le_iff_le_toReal fin,ENNReal.ofReal_mul (L.pos (L.sub _ i)).le]
 exact mul_le_mul' (ENNReal.ofReal_le_ofReal (L.floor (L.sub _ i) I.right_mem))
  (bound.trans (le_peak _ _ (R.active x j) _))
end Bars
variable (T)
lemma finite_bars (rep:G.Repeats (Guard.period u))
  (fine : G.Fine (Guard.period u/2)) (hs : 0 ≤ s) :
  OnBars T (.finite u) k G s:=by
 intro L R sep b w D sq no
 refine (L.parts rep).pairs (R.parts rep) sq fun a ha d _ e => ?_
 by_cases ne:a≠d
 · exact (L.split R rep ne).paid T e
 obtain rfl:=not_ne_iff.mp ne
 obtain ⟨K,hK,eq⟩:=Finset.mem_image.mp ha
 subst a
 let x:=K.tip
 refine L.fee_grid R (L.sub _) (R.sub _) e no hs (le_trans
  (add_le_add (L.tabs R x) (R.tabs L x)) (b x (L.loc hK))) fun I i J j f g => ?_
 have hi:=L.sub _ i
 have hj:=R.sub _ j
 have short {I:Strip F} (h:G.Slit I):I.len<Guard.period u:=
  (fine.gap h).trans_lt (half_lt_self (period_pos _))
 have bound:=fin_bound ((L.tip_orbit x i).symm.trans (R.tip_orbit x j))
  (short (L.slit hi)) (short (R.slit hj))
 exact box_pays T (L.cap hi) (R.cap hj) L.on R.on (L.disjoint R sep hi hj)
  (L.pay R x i j bound f) (R.pay L x j i (bound.trans_eq (M_comm ..)) g)
lemma plain_finite (hs : 0 ≤ s) :
  Plain T (.finite u) k s:=
 plain_bars (period_pos u) ((Fence.eventually_fine (period_pos u) (half_pos (period_pos u))).mono
  fun _ f => finite_bars T (Fence.repeats_dyadic (period_pos u) _) f hs)
end Finite
end Sash
end Wild
end CurveBSD.BSD.P2
end
section
open Filter
open MeasureTheory
namespace CurveBSD.BSD.P2
namespace Wild
namespace Sash
open H Tape Rx Guard Displacement
open Filter Topology MeasureTheory MeasureTheory Real Set
open scoped ENNReal Pointwise Classical
variable {F:Level} {w:IPlace F} {k:F.G} {f:ℝ → ℝ} {q η:ℝ}
variable {a b I J:Strip F}
def val (a:Strip F) (g:F.G) (t:ℝ):=coord g (some ⟨t,a.g⟩)
private def density (a b:Strip F):ℝ → ℝ:=
 if a.g=b.g then idDensity else conjDensity
private lemma density_nonneg (a b:Strip F) (t):0≤density a b t:=by
 unfold density
 split
 · exact idDensity_nonneg t
 · exact (conjDensity_pos t).le
private def sliceD (a b:Strip F) (g:F.G):Set ℝ:=
 {t | (⟨t,g⟩:F.Time)∈a.set⁻¹*b.set}
variable {g:F.G} {r:ℝ}
private lemma mem_sliceD {u} (h:u∈sliceD a b g):
  b.g=a.g*g ∧ ∃ t∈Icc a.a a.b, ∃ s∈Icc b.a b.b,u=s-t:=by
 obtain ⟨z,hz,y,hy,e⟩:=h
 let x:=z⁻¹
 have hx:x∈a.set:=hz
 rw [show z=x⁻¹ from (inv_inv _).symm] at e
 constructor
 · rw [← hx.2, ← hy.2]
   exact (inv_mul_eq_iff_eq_mul.mp (congrArg TimeType.g e))
 · exact ⟨_,hx.1,_,hy.1,by simpa [sub_eq_add_neg,add_comm] using congrArg TimeType.t e.symm⟩
private lemma sliceD_empty (h:b.g≠a.g*g):sliceD a b g = ∅ :=
 eq_empty_iff_forall_notMem.mpr (fun _ hu => h (mem_sliceD hu).1)
private lemma gamma_sliceD (w:IPlace F) (a b:Strip F):
  ∃ g,gamma F (.infinite w) (a.set⁻¹*b.set) =
   ∫⁻ u in sliceD a b g,ENNReal.ofReal (density a b u):=by
 rw [gamma_infinite_apply]
 change ∃ g,(∫⁻ u in sliceD a b 1,_)+(∫⁻ u in sliceD a b (w.conjOver ℚ),_)=_
 by_cases e:a.g=b.g
 · use 1
   rw [sliceD_empty (e.symm.trans_ne (mul_conj_ne w _).symm)]
   simp [density,e]
 · use w.conjOver ℚ
   rw [sliceD_empty (by simpa using Ne.symm e:b.g≠a.g*1)]
   simp [density,e]
private lemma gamma_upper (w:IPlace F) (hr:0≤r)
  (h : ∀ t∈Icc a.a a.b, ∀ s∈Icc b.a b.b,density a b (s-t)≤r):
  (gamma F (.infinite w)).real (a.set⁻¹*b.set)≤r*(a.len+b.len):=by
 obtain ⟨g,e⟩:=gamma_sliceD w a b
 rw [Measure.real,e]
 apply ENNReal.toReal_le_of_le_ofReal
 · exact mul_nonneg hr (add_nonneg a.len_nonneg b.len_nonneg)
 refine le_trans (setLIntegral_mono (g:=fun _ => ENNReal.ofReal r) measurable_const ?_) ?_
 · rintro u hu
   obtain ⟨-,t,ht,s,hs,rfl⟩:=mem_sliceD hu
   exact ENNReal.ofReal_le_ofReal (h t ht s hs)
 · rw [setLIntegral_const,ENNReal.ofReal_mul hr]
   gcongr
   rw [show a.len+b.len=b.b-a.a-(b.a-a.b) by unfold Strip.len; ring,
    ← Real.volume_Icc]
   refine measure_mono (fun u hu => ?_)
   obtain ⟨-,t,ht,s,hs,rfl⟩:=mem_sliceD hu
   exact ⟨sub_le_sub hs.1 ht.2,sub_le_sub hs.2 ht.1⟩
lemma abs_val (a:Strip F) (g) (t) : |val a g t| = exp (-t):=
 abs_coord_some _ _
private lemma density_gain (a b:Strip F) (g) (t s):
  density a b (s-t) * |val a g t-val b g s| ≤ exp (-t)/2:=by
 have e:exp (-s)=exp (-t)*exp (-(s-t)):=by rw [← exp_add]; congr 1; ring
 unfold density
 split
 · rename_i h
   have : |val a g t-val b g s| = |exp (-t)-exp (-s)| := by
    simp only [val,coord,h]
    split
    · rfl
    · rw [← abs_neg (-_-_)]; congr 1; ring
   rw [this,e,← mul_one_sub,abs_mul,abs_of_pos (exp_pos _),idDensity]
   by_cases hz:1-exp (-(s-t))=0
   · rw [hz,abs_zero,mul_zero,mul_zero,mul_zero]
     positivity
   · apply le_of_eq
     field_simp
 · refine (mul_le_mul_of_nonneg_left (abs_sub ..) (conjDensity_pos (s-t)).le).trans ?_
   rw [abs_val,abs_val,e,← mul_one_add,conjDensity]
   apply le_of_eq
   field_simp
structure Fine (a:Strip F) (g:F.G) (f:ℝ → ℝ) (q η:ℝ):Prop where
 pos:0<a.len
 exp_le:exp a.len≤q
 gap_le (t):t∈Icc a.a a.b → a.len≤η*f (val a g t)
lemma Fine.bound (w:IPlace F) (hη:0<η) (hf:LipschitzWith 1 f)
  (ha:Fine a g f q η) (hb:Fine b g (-f) q η):
  ratio (.infinite w) a b≤q*η/2:=by
 have hW:=add_pos ha.pos hb.pos
 let r:=(η*(exp (-a.a)/2))/(a.len+b.len)
 have hr:0≤r:=by unfold r; positivity
 have hr' (t) (ht:t∈Icc a.a a.b) (s) (hs:s∈Icc b.a b.b):
   density a b (s-t)≤r:=by
  unfold r
  rw [le_div_iff₀ hW]
  have h':=add_le_add (ha.gap_le t ht) (hb.gap_le s hs)
  rw [← mul_add,Pi.neg_apply,← sub_eq_add_neg] at h'
  have k:=hf.dist_le_mul (val a g t) (val b g s)
  rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq] at k
  replace h':=h'.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans k) hη.le)
  refine (mul_le_mul_of_nonneg_left h' (density_nonneg ..)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hη.le
  exact (density_gain ..).trans (by gcongr; exact ht.1)
 refine (mul_le_mul_of_nonneg_left (gamma_upper w hr hr') (exp_pos _).le).trans ?_
 unfold r
 rw [div_mul_cancel₀ _ hW.ne',show exp a.b*(η*(exp (-a.a)/2)) =
  exp a.len*η/2 by unfold Strip.len; rw [sub_eq_add_neg,exp_add]; ring]
 gcongr
 exact ha.exp_le
private lemma part (I:Strip F) {h} (hh:0≤h) {φ:ℝ → ℝ} (d:ContDiff ℝ (↑(⊤:ℕ∞)) φ)
  (s : ∀ t,φ t∈Icc 0 1):
  ∃ p:Profile,Cap F p h ∧ ∀ x,p.down F x=if x∈I.core then h*φ x.t else 0:=by
 let c:=Seam.plateau (I.a-1) I.a I.b (I.b+1)
 obtain ⟨L,hL⟩:=show c.Compact from Seam.plateau_compact ..
 let r (z:TimeAxis):=c z*φ z.t
 have lev:Function.FactorsThrough r F.resTime:=
  fun _ _ e => congrArg₂ (·*·) (Seam.plateau_atLevel _ _ _ _ F e)
   (congrArg φ (congrArg (TimeType.t (G:=F.G)) e))
 let p:=Seam.ofCompact r ⟨F,lev⟩ (fun g => (c.smooth.contDiff g).mul d)
  ⟨L,fun z h => hL z (left_ne_zero_of_mul h)⟩
 have nn:0≤p:=fun z => mul_nonneg (Seam.plateau_nonneg _ _ _ _ z) (s _).1
 have hp:p.toProfile.Regular F:=
  ⟨⟨⟨nn,Seam.compact_ofCompact ..⟩,p.smooth.continuous.lowerSemicontinuous⟩,p.smooth.bv,lev⟩
 have eq x:(h•(I.slat⊓p.toProfile)).down F x =
   if x∈I.core then h*φ x.t else 0:=by
  rw [Profile.down_smul,Profile.down_inf,I.slat_down]
  split_ifs with hx
  · have t:p.toProfile.down F x=φ x.t:=by
     change c (F.liftTime x)*φ x.t=_
     rw [show c (F.liftTime x)=1 from
      Seam.plateau_one (by linarith) (by linarith) (I.core_sub hx).1,one_mul]
    rw [t,min_eq_right (s _).2]
  · rw [min_eq_left (show 0≤p.toProfile.down F x from nn _),mul_zero]
 refine ⟨_,⟨(I.regular.inf hp).smul hh,fun x => ?_⟩,eq⟩
 rw [eq]
 split
 · exact mul_le_of_le_one_right hh (s _).2
 exact hh
namespace Bars
variable {G:Fence} (L R:Bars (.infinite w) k G)
def fee (f:ℝ → ℝ) (I):=archCharge w k f (L.bar I)
lemma seen (i:I∈L.S) (t:ℝ):(⟨t,I.g⟩:F.Time)∈Guard.chart w k:=
 chart_mem.mpr (L.loc i)
lemma cval (I:Strip F) (k):Continuous (val I k):=by
 unfold val
 simp only [coord]
 split <;> fun_prop
lemma value (i:I∈L.S) (cf:Continuous f)
  (pos : ∀ t∈Icc I.a I.b,0<f (val I k t)) (fin:L.fee f I≠⊤):
  L.h I*(∫ t in I.a..I.b,(f (val I k t))⁻¹)/2≤(L.fee f I).toReal:=by
 have c:Continuous (val I k):=cval ..
 have h:=(L.pos i).le
 rw [← ENNReal.ofReal_le_iff_le_toReal fin,ENNReal.ofReal_div_of_pos (by norm_num:(0:ℝ)<2),
  ENNReal.ofReal_ofNat]
 refine le_trans (ENNReal.div_le_div_right
  (show _ ≤ ∫⁻ t,meter k f (L.bar I) I.g t from ?_) _) (le_trans ?_ le_add_self)
 · rw [intervalIntegral.integral_of_le I.le,integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul,ofReal_integral_eq_lintegral_ofReal]
   · refine le_trans (setLIntegral_mono (measurable_meter k cf _) fun t ht => ?_)
      (setLIntegral_le_lintegral _ _)
     rw [meter,bar,Strip.panel_down,ite_eq_left (show (⟨t,I.g⟩:F.Time)∈I.core from ⟨ht,rfl⟩)]
     have p:=pos t (Ioo_subset_Icc_self ht)
     unfold val at *
     rw [abs_of_pos p, ← div_eq_mul_inv,ENNReal.ofReal_div_of_pos p]
   · exact (((cf.comp c).continuousOn.inv₀ (fun t ht => (pos t ht).ne')).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).const_mul _
   · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
     exact mul_nonneg h (inv_nonneg.mpr (pos t (Ioo_subset_Icc_self ht)).le)
 · apply ENNReal.div_le_div_right
   rcases show I.g=k∨I.g=k*w.conjOver ℚ from L.seen i 0 with e|e <;> rw [e]
   · exact le_self_add
   exact le_add_self
def wage (I:Strip F) (q η:ℝ):=L.h I*(q*η/2)
lemma chop (i:I∈L.S) (cf:Continuous f)
  (pos : ∀ t∈Icc I.a I.b,0<f (val I k t))
  (fin:L.fee f I≠⊤) (hq:1<q):
  ∀ᶠ η in 𝓝[>] 0, ∃ (n:ℕ) (p:Fin n → Profile),
   (∑ j,ofSeam (p j))=L.bar I ∧
   (∑ _j:Fin n,L.wage I q η)≤q^2*(L.fee f I).toReal ∧
   (∀ j,Cap F (p j) (L.h I)) ∧
   (∀ j, ∃ X:Strip F,On (p j) X.set∧X.set⊆I.set∧Fine X k f q η):=by
 refine (smooth_chop (L.slit i).lt ((cf.comp (cval I k)).continuousOn) pos hq (log_pos hq)).mono ?_
 rintro η ⟨n,l,r,φ,num,mesh,d,s,supp,one⟩
 have h:=(L.pos i).le
 have q':=one_pos.trans hq
 choose p cap eq using fun j => part I h (d j) (s j)
 refine ⟨n,p,rx_ext (reg_sum fun j _ => .ofSeam (cap j).reg) (L.ok i) ?_ ?_, ?_,cap, ?_⟩
 · intro x
   simp only [Rx.seam_sum,Profile.down_sum,seam_ofSeam,eq,bar,Strip.panel_down]
   split_ifs with hx
   · rw [← Finset.mul_sum,one x.t (I.core_sub hx).1,mul_one]
   · simp
 · simp [bar,Strip.panel]
 · refine le_trans ?_ (mul_le_mul_of_nonneg_left (L.value i cf pos fin) (sq_nonneg _))
   rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,wage]
   simp only [Function.comp_apply] at num
   linarith only [mul_le_mul_of_nonneg_left num (mul_nonneg h q'.le)]
 · intro j
   obtain ⟨a,b,c,e,u⟩:=mesh j
   refine ⟨⟨l j,r j,I.g,b.le⟩,?_,(Strip.set_subset_iff ..).mpr ⟨a,c,rfl⟩,
    sub_pos.mpr b,(exp_le_exp.mpr e.le).trans_eq (exp_log q'),u⟩
   intro x hx
   rw [eq] at hx
   split_ifs at hx with h
   · exact ⟨supp _ _ (I.core_sub h).1 (right_ne_zero_of_mul hx),h.2⟩
   exact (hx rfl).elim
lemma warm (i:I∈L.S) (h:Splits w k L.top R.top f) (t) (ht:t∈Icc I.a I.b):
  0<f (val I k t):=
 h.left ⟨some_mem_points.mpr (L.seen i t),L.lit i ⟨ht,rfl⟩⟩
lemma wages (i:I∈L.S) {p} (c:Cap F p (L.h I)) (hq:1<q) (hη:0<η):
  Side F (ofSeam p) (L.wage I q η):=
 ⟨.ofSeam c.reg,rfl,mul_nonneg (L.pos i).le (half_pos (mul_pos (one_pos.trans hq) hη)).le⟩
lemma fees (cf:Continuous f):
  ∑ I∈L.S,L.fee f I≤archCharge w k f L.top:=by
 refine le_trans ?_ (archCharge_mono w k (show ∑ I∈L.S,L.bar I≤L.top from L.le))
 suffices ∀ s⊆L.S, ∑ I∈s,L.fee f I≤archCharge w k f (∑ I∈s,L.bar I) from
  this _ le_rfl
 intro s
 induction s using Finset.induction with
 | empty => simp
 | insert i s n ih =>
   intro hs
   obtain ⟨hi,hs⟩:=Finset.insert_subset_iff.mp hs
   rw [Finset.sum_insert n,Finset.sum_insert n,
    archCharge_add w k cf (L.ok hi).nonneg
     (Finset.sum_nonneg fun _ j => (L.ok (hs j)).nonneg)]
   exact add_le_add le_rfl (ih hs)
end Bars
universe u
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
variable {G:Fence}
lemma panel_pair (L R:Bars (.infinite w) k G)
  (i:I∈L.S) (j:J∈R.S) (disj:Disjoint I.set J.set)
  (h:Splits w k L.top R.top f)
  (fin:L.fee f I≠⊤) (fin':R.fee (-f) J≠⊤):
  Pays T (.infinite w) (L.bar I) (L.fee f I).toReal (R.bar J) (R.fee (-f) J).toReal:=by
 intro a b ha hb W D sq no
 apply Paid.closed T (by positivity)
 intro t ht
 let cost (q:ℝ):=a*(q^2*(L.fee f I).toReal)+b*(q^2*(R.fee (-f) J).toReal)
 obtain ⟨q,hq,low⟩:=((show ∀ᶠ q:ℝ in 𝓝[>] 1,1<q from self_mem_nhdsWithin).and
  (((show Continuous cost by unfold cost; fun_prop).continuousWithinAt).eventually
   (ge_mem_nhds (show cost 1<t by simpa [cost] using ht)))).exists
 obtain ⟨η,hη,⟨n,p,sum,le,c,thin⟩,m,p',sum',le',c',thin'⟩:=(eventually_pos.and
  ((L.chop i h.lip.continuous (L.warm R i h) fin hq).and
   (R.chop j h.symm.lip.continuous (R.warm L j h.symm) fin' hq))).exists
 rw [← sum, ← sum'] at sq ⊢
 refine ((grid (fun j _ => L.wages i (c j) hq hη)
  (fun k _ => R.wages j (c' k) hq hη) ?_) ha hb sq no).more
  ((add_le_add (mul_le_mul_of_nonneg_left le ha) (mul_le_mul_of_nonneg_left le' hb)).trans low)
 intro x _ y _
 obtain ⟨X,hX,u,Fx⟩:=thin x
 obtain ⟨Y,hY,v,Fy⟩:=thin' y
 have bound:=Fx.bound w hη h.lip Fy
 exact box_pays T (c x) (c' y) hX hY (disj.mono u v)
  (mul_le_mul_of_nonneg_left bound (L.pos i).le)
  (mul_le_mul_of_nonneg_left bound (R.pos j).le)
variable {s:ℝ}
lemma arch_bars (hs : 0 ≤ s) : OnBars T (.infinite w) k G s := by
 rintro L R sep ⟨f,h,le⟩ W D sq no
 rw [← archCharge_neg (P:=R.top)] at le
 exact L.fee_grid R (fun _ i => i) (fun _ i => i) sq no hs
  ((add_le_add (L.fees h.lip.continuous) (R.fees h.symm.lip.continuous)).trans le)
  fun I i J j => panel_pair T L R i j (L.disjoint R sep i j) h
variable {v:Place F}
lemma one (hs : 0 ≤ s) : One T v s := by
 refine one_plain (fun k => ?_)
 cases v with
 | finite u => exact plain_finite T hs
 | infinite w => exact plain_bars one_pos (.of_forall fun _ => arch_bars T hs)
lemma budget {W:ℝ} {D P Q:Rx} (sq:Square F W D P Q)
  (b:Budget v P Q (ENNReal.ofReal s)):
  (A.shiftAt F v).localGap ((A.shiftAt F v s).onSub (T.lat W D))
   (T.sumKernel W D P Q)=0:=by
 rcases le_total 0 s with hs|hs
 · exact (paid_iff sq).mp ((one T hs).paid sq b)
 rw [(A.shiftAt F v).of_nonpos hs, ← (A.shiftAt F v).map_zero]
 rw [ENNReal.ofReal_of_nonpos hs,← ENNReal.ofReal_zero] at b
 exact (paid_iff sq).mp ((one T le_rfl).paid sq b)
end Sash
end Wild
end CurveBSD.BSD.P2
end
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory
open scoped Pointwise
namespace BSD.P2.Tape
open H
universe u
variable {A:Arith.{u}} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
variable {F:Level} {w:ℝ}
lemma Square.budget {D P Q:Rx} (sq:Square F w D P Q) {v:Place F} {s:ℝ}
  (b:Guard.Budget v P Q (ENNReal.ofReal s)):
  (A.shiftAt F v).localGap ((A.shiftAt F v s).onSub (T.lat w D))
   (T.sumKernel w D P Q)=0:=by
 exact Wild.Sash.budget T sq b
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
section
open Filter
open MeasureTheory
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set MeasureTheory MeasureTheory Filter
open scoped Pointwise ENNReal
open Displacement
variable {F:Level} {I J Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Sides F I Y} {T:Sides F J Z}
variable {bad:Finset Nat.Primes} {R L X C W H δ:ℝ}
namespace Probe
variable (d:Probe S T C)
variable (s:Scene S T bad R L X C W H δ)
include s
lemma seam_expand (w:Place F):
  seamContact F w d.P d.Q =
   ∑ y, ∑ z,d.u y*d.v z*seamContact F w (S.P (d.i,y)) (T.Q (d.j,z)):=by
 let K (y:Y) (z:Z):=kernel F (S.P (d.i,y)) (T.Q (d.j,z))
 have he:kernel F d.P d.Q=fun x => ∑ y, ∑ z,d.u y*d.v z*K y z x:=by
  funext x
  rw [kernel,P,Q,Profile.down_sum,Profile.down_sum,Finset.mul_sum _ _ x.1.R,
   Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [p,q,Profile.down_smul,Profile.down_smul]
  unfold K kernel
  ring
 have hK (y z):Integrable (K y z) (volume.prod (gamma F w)):=
  (S.regP _).phase.integrable_kernel (T.regQ _).phase (s.apart _ _).ae w
 rw [d.P_reg.phase.seamContact_eq d.Q_reg.phase (d.apart s).ae,he]
 rw [integral_finsetSum _ (fun y _ =>
  integrable_finsetSum _ (fun z _ => (hK y z).const_mul _)),Finset.mul_sum]
 refine Finset.sum_congr rfl fun y _ => ?_
 rw [integral_finsetSum _ (fun z _ => (hK y z).const_mul _),Finset.mul_sum]
 refine Finset.sum_congr rfl fun z _ => ?_
 rw [integral_const_mul,(S.regP _).phase.seamContact_eq (T.regQ _).phase (s.apart _ _).ae]
 exact mul_left_comm ..
lemma seam_error {t:Finset (Place F)} (ht : ∀ w∉t,Good bad (C*L) w):
  |d.P.contact d.Q -
   ∑ y,d.u y*S.mass (d.i,y) * ∑ z,s.g.step bad (d.i,y) (d.j,z)*d.v z| ≤
    ∑ w∈t,seamContact F w d.P d.Q:=by
 simp_rw [d.seam_expand s]
 rw [Finset.sum_comm,P,Profile.BV.contact_sum_left (fun y _ => (d.p_reg y).bv) d.Q_reg.bv,
  ← Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun y _ => ?_)
 rw [Finset.sum_comm,Q,(d.p_reg y).bv.contact_sum_right (fun z _ => (d.q_reg z).bv),
  Finset.mul_sum, ← Finset.sum_sub_distrib]
 refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun z _ => ?_)
 have h:=mul_nonneg (d.u_nn y) (d.v_nn z)
 rw [p,(S.regP _).bv.contact_smul_left (d.q_reg z).bv,q,
  (S.regP _).bv.contact_smul_right (T.regQ _).bv, ← Finset.mul_sum]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.cell_error t ht _ _) h)
 rw [← abs_of_nonneg h, ← abs_mul]
 exact le_of_eq (congrArg _ (by ring))
private lemma support {x r:F.Time} (h:kernel F d.P d.Q (x,r)≠0):
  L/C≤r.R∧r.R≤C*L:=by
 obtain ⟨_,hy,_⟩:=d.P_val (right_ne_zero_of_mul (left_ne_zero_of_mul h))
 obtain ⟨_,hz,_⟩:=d.Q_val (right_ne_zero_of_mul h)
 exact s.radius (Cell.mem_disp hy hz)
omit s in
private lemma agm (hc:1≤C) (hr:0<R) {ρ:ℝ} (hp:0≤ρ) (hp':ρ≤C*R)
  (u v:ℝ):
  u*ρ*v≤C*√R*(u^2*ρ+v^2):=by
 apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hr)
 have h : √R*u*v≤R*u^2+v^2:=by
  have he:(√R*u)^2=R*u^2:=by rw [mul_pow,sq_sqrt hr.le]
  linarith only [sq_nonneg (√R*u-v),he,sq_nonneg v,mul_nonneg hr.le (sq_nonneg u)]
 calc
  _ = √R*u*v*ρ:=by ring
  _≤(R*u^2+v^2)*ρ:=mul_le_mul_of_nonneg_right h hp
  _≤C*R*(u^2*ρ)+v^2*(C*R):=by
   rw [add_mul,mul_assoc R]
   gcongr
   exact le_mul_of_one_le_left hr.le hc
  _=_:=by rw [← mul_assoc (√R),mul_left_comm (√R) C,mul_self_sqrt hr.le]; ring
private lemma pointwise (x r:F.Time):
  kernel F d.P d.Q (x,r)≤(C/L*(C*√R)) *
   (d.P2.down F x+(x*r).R*d.Q2.down F (x*r)):=by
 have hc:=s.b.c0
 have hl:=s.b.l0
 by_cases he:kernel F d.P d.Q (x,r)=0
 · rw [he]
   have:0≤d.P2.down F x:=d.P2_reg.nonneg _
   have:0≤d.Q2.down F (x*r):=d.Q2_reg.nonneg _
   have:=(x*r).R_pos
   positivity
 obtain ⟨y,_,hy,hy'⟩:=d.P_val (right_ne_zero_of_mul (left_ne_zero_of_mul he))
 obtain ⟨z,_,hz,hz'⟩:=d.Q_val (right_ne_zero_of_mul he)
 unfold kernel
 dsimp only
 rw [hy,hy',hz,hz',mul_left_comm ((x*r).R),mul_inv_cancel₀ (x*r).R_pos.ne',mul_one,
  mul_assoc (C/L)]
 have:=x.R_pos
 have:=r.R_pos
 calc
  _=r.R⁻¹*(d.u y*S.ρ (d.i,y)*d.v z):=by rw [TimeType.mul_R]; field_simp
  _≤_:=mul_le_mul
   (by rw [← inv_div]; exact inv_anti₀ (div_pos hl hc) (d.support s he).1)
   (agm s.b.c1 s.b.r0 (S.pos _).le (s.g.rho_src _) _ _)
   (mul_nonneg (mul_nonneg (d.u_nn _) (S.pos _).le) (d.v_nn _)) (div_pos hc hl).le
private lemma shift (r:F.Time):
  ∫ x,kernel F d.P d.Q (x,r)≤(C/L*(C*√R))*(2*C):=by
 let v (x:F.Time):=x.R*d.Q2.down F x
 have hv:Integrable (fun x => v (x*r)):=
  (measurePreserving_mul_right volume r).integrable_comp_of_integrable
   (d.Q2.integrable_R_down F)
 have hu:=d.P2.integrable_down F
 calc
  _ ≤ ∫ x,(C/L*(C*√R))*(d.P2.down F x+v (x*r)):=
   integral_mono_of_nonneg
    (Eventually.of_forall fun x => kernel_nonneg d.P_reg.nonneg d.Q_reg.nonneg _)
    ((hu.add hv).const_mul _) (Eventually.of_forall fun x => d.pointwise s x r)
  _≤_:=by
   rw [integral_const_mul,integral_add hu hv,integral_mul_right_eq_self,
    ← d.P2_reg.atLevel.mu_eq]
   unfold v
   rw [← d.Q2_reg.atLevel.nu_eq]
   have:=s.b.c0
   have:=s.b.l0
   exact mul_le_mul_of_nonneg_left
    (by linarith only [d.P2_mu,d.Q2_nu,s.b.c1]) (by positivity)
lemma seam_bound (w:Place F):
  seamContact F w d.P d.Q≤F.mass w*(4*W*C^3 * √R/L):=by
 let D:={x:F.Time | 2≤x.R∧x.R≤C*L}
 have hD:MeasurableSet D:=measurableSet_Icc.preimage TimeType.continuous_R.measurable
 have hm:gamma F w D≤ENNReal.ofReal (2*W):=
  (gamma_radius_le w _).trans (ENNReal.ofReal_le_ofReal
   (mul_le_mul_of_nonneg_left s.b.log_le (by norm_num)))
 have hk:=d.P_reg.phase.integrable_kernel d.Q_reg.phase (d.apart s).ae w
 rw [d.P_reg.phase.seamContact_eq d.Q_reg.phase (d.apart s).ae,integral_prod_symm _ hk]
 refine mul_le_mul_of_nonneg_left ?_ (F.mass_pos w).le
 have hc:=s.b.c0
 have hl:=s.b.l0
 have hw:=s.b.w0
 let v:=(C/L*(C*√R))*(2*C)
 calc
  _ ≤ ∫ r,D.indicator (fun _ => v) r ∂gamma F w:=by
   refine integral_mono hk.integral_prod_right ?_ ?_
   · exact (integrable_indicator_iff hD).mpr
      (integrableOn_const (hm.trans_lt ENNReal.ofReal_lt_top).ne)
   · intro r
     dsimp only
     by_cases hr:r∈D
     · rw [indicator_of_mem hr]; exact d.shift s r
     · rw [indicator_of_notMem hr,integral_eq_zero_of_ae]
       refine Eventually.of_forall fun x => ?_
       by_contra hx
       exact hr ⟨s.b.lower_div.le.trans (d.support s hx).1,(d.support s hx).2⟩
  _≤2*W*v:=by
   rw [integral_indicator hD,setIntegral_const,smul_eq_mul]
   exact mul_le_mul_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hm)
    (by unfold v; positivity)
  _=_:=by unfold v; ring
lemma displacement:
  |d.P.contact d.Q -
   ∑ y,d.u y*S.mass (d.i,y) * ∑ z,s.g.step bad (d.i,y) (d.j,z)*d.v z| ≤
    12*s.b.gap:=by
 obtain ⟨t,hb,ht⟩:=bad_cover F bad (C*L)
 refine (d.seam_error s ht).trans ((Finset.sum_le_sum
  (fun w _ => d.seam_bound s w)).trans ?_)
 rw [← Finset.sum_mul,s.b.gap_eq]
 have hc:=s.b.c0
 have hl:=s.b.l0
 have hw:=s.b.w0
 have hm : ∑ w∈t,F.mass w≤3*(C * √L):=by
  refine hb.trans ?_
  have h : √L≤C * √L:=le_mul_of_one_le_left (by positivity) s.b.c1
  have hr : √(C*L)≤C*√L:=by
   rw [sqrt_mul hc.le]
   exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr
    ⟨hc.le,le_self_pow₀ s.b.c1 (by decide)⟩) (sqrt_nonneg L)
  linarith only [h,s.card,hr,one_le_sqrt.mpr s.b.l1]
 refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
 exact le_of_eq (by field_simp; rw [sq_sqrt hl.le]; ring)
end Probe
end CurveBSD.BSD.P7.Graph
end
section
open Filter
namespace CurveBSD.BSD.P7.Graph
open P2 Real
open Set MeasureTheory Filter
open scoped Pointwise ENNReal
section
variable {ι:Type} [Fintype ι]
private lemma signed_test {A B:ℝ} {m:ι → ℝ}
  (hm : ∀ i, 0 ≤ m i)
  {f:(ι → ℝ) → ℝ} (hf : ∀ u v,f (u-v)=f u-f v)
  (h : ∀ u,(∀ i,0≤u i) → (∑ i,u i^2*m i)≤A → |f u| ≤ B)
  {u} (hu:(∑ i,u i^2*m i)≤A):
  |f u| ≤ 2*B:=by
 let p (i):=max (u i) 0
 let q (i):=max (-u i) 0
 have hp:=h p (fun _ => le_max_right ..) (le_trans (Finset.sum_le_sum
  (fun i _ => mul_le_mul_of_nonneg_right (by
   unfold p; cases max_choice (u i) 0 <;> simp [*,sq_nonneg]) (hm i))) hu)
 have hq:=h q (fun _ => le_max_right ..) (le_trans (Finset.sum_le_sum
  (fun i _ => mul_le_mul_of_nonneg_right (by
   unfold q; cases max_choice (-u i) 0 <;> simp [*,sq_nonneg]) (hm i))) hu)
 have:u=p-q:=by
  funext i
  change u i=(u i)⁺ - (u i)⁻
  rw [posPart_sub_negPart]
 rw [this,hf,abs_le]
 rw [abs_le] at hp hq
 constructor <;> linarith only [hp,hq]
private lemma rms_test {m e:ι → ℝ} {B:ℝ} (hb:0≤B)
  (h : ∀ u:ι → ℝ,(∑ i,u i^2*m i)≤1 → |∑ i,u i*m i*e i| ≤ B):
  √(∑ i,e i^2*m i)≤B:=by
 let r := √(∑ i,e i^2*m i)
 rcases le_or_gt r 0 with hr|hr
 · exact hr.trans hb
 have he : ∑ i,e i^2*m i=r^2:=(sq_sqrt (sqrt_pos.mp hr).le).symm
 have hu : ∑ i,(e i/r)^2*m i≤1:=by
  simp_rw [div_pow,div_mul_eq_mul_div, ← Finset.sum_div]
  rw [he,div_self (by positivity)]
 have hh : ∑ i,e i/r*m i*e i=r:=by
  calc
   _ = ∑ i,e i^2*m i/r:=Finset.sum_congr rfl fun _ _ => by ring
   _=_:=by rw [← Finset.sum_div,he,sq,mul_div_cancel_right₀ _ hr.ne']
 exact hh.symm.trans_le (le_abs_self _ |>.trans (h _ hu))
end
variable {F:Level} {I J Y Z:Type} [Fintype Y] [Fintype Z]
variable {S:Sides F I Y} {T:Sides F J Z}
variable {bad:Finset Nat.Primes} {R L X C W H δ:ℝ}
namespace Scene
variable (s:Scene S T bad R L X C W H δ)
include s
private def pairing (i:I) (j:J) (u:Y → ℝ) (v:Z → ℝ):=
 ∑ y,u y*S.mass (i,y) *
  ((∑ z,s.g.step bad (i,y) (j,z)*v z) - ∑ z,v z*(T.cell (j,z)).vol)
private lemma test_probe (d:Probe S T C):
  |s.pairing d.i d.j d.u d.v| ≤ 17*s.b.gap:=by
 rw [pairing]
 simp_rw [mul_sub,Finset.sum_sub_distrib]
 rw [← Finset.sum_mul, ← d.Q_nu, ← d.P_mu]
 refine (abs_sub_le _ (d.P.contact d.Q) _).trans ?_
 rw [abs_sub_comm _ (d.P.contact d.Q)]
 linarith only [d.displacement s,d.contact s]
private lemma test (i j) {u:Y → ℝ} {v:Z → ℝ}
  (hu:(∑ y,u y^2*S.mass (i,y))≤1)
  (hv:(∑ z,v z^2*(T.cell (j,z)).vol)≤C):
  |s.pairing i j u v| ≤ 68*s.b.gap:=by
 rw [show (68:ℝ)=2*(2*17) by norm_num,mul_assoc,mul_assoc]
 refine signed_test (fun _ => (S.mass_pos _).le) (f:=fun u => s.pairing i j u v) ?_
  (fun u hu₀ hu' => ?_) hu
 · simp only [pairing,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,implies_true]
 refine signed_test (fun _ => (Cell.vol_pos _).le) ?_ (fun v hv₀ hv' => ?_) hv
 · intro v v'
   rw [pairing,pairing,pairing,← Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun _ _ => ?_
   rw [← mul_sub]
   congr 1
   simp only [Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
   ring
 · exact s.test_probe ⟨i,j,u,v,hu₀,hv₀,hu',hv'⟩
lemma mix (i j) {v:Z → ℝ} (hv:(∑ z,v z^2*(T.cell (j,z)).vol)≤C):
  √(∑ y,(((∑ z,s.g.step bad (i,y) (j,z)*v z) -
   ∑ z,v z*(T.cell (j,z)).vol)^2*S.mass (i,y)))≤68*s.b.gap:=
 rms_test (by have:=s.b.gap_pos; positivity)
  (fun _ hu => s.test i j hu hv)
private lemma flow_step (i j y):
  (∑ z,s.g.step bad (i,y) (j,z)*T.ρ (j,z)) =
   ∑ z,s.g.flow bad (i,y) (j,z):=
 Finset.sum_congr rfl fun _ _ => mul_comm ..
lemma outgoing_sq (i j):
  √(∑ y,((∑ z,s.g.flow bad (i,y) (j,z))-1)^2*S.mass (i,y))≤68*s.b.gap:=by
 simpa only [s.flow_step,T.total] using
  s.mix i j (v:=fun z => T.ρ (j,z)) (s.g.rho_sq j)
omit s in
private lemma le_rms (i:I) (e:Y → ℝ):
  ∑ y,S.mass (i,y) * |e y| ≤ √(∑ y,e y^2*S.mass (i,y)):=by
 refine le_sqrt_of_sq_le ?_
 have h:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
  (fun y => √(S.mass (i,y))) (fun y => |e y| * √(S.mass (i,y)))
 simp only [mul_pow,sq_abs,sq_sqrt (S.mass_pos _).le,S.mass_sum,one_mul] at h
 simpa only [mul_comm (|e _|) (√_), ← mul_assoc,mul_self_sqrt (S.mass_pos _).le] using h
lemma outgoing (i j):
  ∑ y,S.mass (i,y) * |(∑ z,s.g.flow bad (i,y) (j,z))-1| ≤ δ:=
 (le_rms ..).trans ((s.outgoing_sq i j).trans (by linarith only [s.b.gap_le,s.b.dpos]))
end Scene
end CurveBSD.BSD.P7.Graph
end
end
namespace CurveBSD.BSD.H.Model
open H2 P2 Count Slot
lemma universal:
  ∃ t:Tariff, ∀ F:Level,
  ∃ o:Ornament (places F),
   Approx.Warm o.theory ∧
   (∀ {G:Rig} (S:HSystem (places F) G),
    o.On S → Sync.Markable Set.univ S.toSystem S.h) ∧
   ∀ σ:Scale, ∃ (G:Rig) (U:Anchored (places F) G σ),
    o.On U.toHSystem ∧
    ∃ Q:Bouquet U,(∀ A,HasDyadic (Q.set none A)) ∧
     ∃ (R:Realm Q (CC σ)) (L:Slot.Lens R.atlas),Ready L t (prism σ):=by
 exact assemble Sync.input
end Model
namespace Restrict
open P2 P2.H H2 SharedCat
variable {F:Level}
private lemma split_sum {A:Arith.{0}} {d:Pole → Depth A}
  (hd:Mat.Data d F)
  {ι:Type} (p:ι → Pole) (hp : ∀ i,Mat.Effective F (p i))
  (s:Finset ι):
  Mat.Effective F (∑ i∈s,p i) ∧
   d (∑ i∈s,p i) = ∑ i∈s,d (p i):=by
 classical
 induction s using Finset.induction_on with
 | empty =>
   rw [Finset.sum_empty,Finset.sum_empty]
   exact ⟨.zero,hd.zero⟩
 | insert i s hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   exact ⟨(hp i).add ih.1,by rw [hd.add (hp i) ih.1,ih.2]⟩
variable {G:Rig}
section
open Bundles Opposite
variable {S:HSystem (places F) G}
  {A:Arith.{0}}
  (r:Realization S.toSystem S.h A)
  {X:G} (hw:wt X=1)
include hw in
private lemma rank:
  RoomLink (fun x:(Inds (S.gen.pt X))ᵒᵈ => r.Matches x.ofDual.val) where
 bot:=r.matches_one X
 inf hx hy:=hx.sup hy
 sup hx hy:=hx.inf hy
 size_eq hx:=by rw [hx.size_cut,size_dual]; simp [hw]
include r hw
private lemma silver (qa:Qualities A)
  (cl : ∃ desk:Clone.Desk (Gauss.TensorCat.of A.G),
   desk.Covers (A.η.obj (r.F.obj (op X))) (fun U => ∃ y,r.Matches y U))
  {d:Pole → Depth A} (hd:Mat.Data d F)
  (place : ∀ (v:FPlace F) ⦃t:ℝ⦄,0≤t →
   d (t•(P2.Cell.place F (.finite v)).pole)=r.place v t):
  Body.Acceptable (F:=F) (S.ambient X):=by
 refine Body.Glass.acceptable {
  A:=A
  depth:=d
  qualities:=qa
  field:=hd
  T:=r.F.obj (op X)
  cast:=fun x => r.Matches x.val
  rank:=rank r hw
  clone:=by
   obtain ⟨desk,h⟩:=cl
   refine ⟨desk,h.sub ?_⟩
   rintro _ ⟨y,hy⟩
   exact ⟨_,hy⟩
  empty:=r.matches_zero X
  rational:=fun h => h.rational
  sells := ?_
  gap := ?_
 }
 · intro y c h
   rw [mul_one] at h
   change S.h y.val ≤ ↑c at h
   obtain ⟨U,hu⟩:=r.exists_matches y.isInd (h.trans_lt (WithTop.coe_lt_top _)).ne
   exact ⟨U,hu,by simpa [hw] using hu.price h⟩
 · intro k a b K U V hk ha hb s hs t ht
   have expand:
     d (t•s.pole) = ∑ v∈s.district F,r.place v t:=by
    rw [hs.expand,Finset.smul_sum,(split_sum hd _ (fun _ => (Mat.Effective.place ..).smul ht) _).2]
    exact Finset.sum_congr rfl fun _ _ => place _ ht
   rw [expand,Depth.miss_sum (fun _ _ _ _ h => r.coprm h t t)]
   simp only [Body.miss,mul_one,div_one]
   refine Finset.sum_congr rfl fun v _ => ?_
   refine (r.dirDist_spec_sup ha hb hk v ht).trans ?_
   rw [hw,one_mul]
   rfl
end
lemma acceptable_ambient
  {σ:Count.Scale} {U:Anchored (places F) G σ}
  (Q:Bouquet U)
  {o:Ornament (places F)}
  (warm:Approx.Warm o.theory)
  (onSys:o.On U.toHSystem)
  (mark:Sync.Markable Set.univ U.toSystem U.h)
  (dyadic : ∀ X,HasDyadic (Q.set none X))
  (X:H2.Label σ):
  Body.Acceptable (F:=F) (U.ambient (U.F.obj X)):=by
 obtain ⟨A,r,frame,desk,cl⟩:=Bundles.exists_realization U.toHSystem warm onSys.2
 obtain ⟨D⟩:=Q.nonempty_bitDeck dyadic r.toHorizontal
 obtain ⟨d,field,place⟩:=Mat.from_marks r mark
 have qa:Qualities A:=⟨frame,⟨D⟩,D.exists_neutral⟩
 exact silver r (by simp [wt]) qa ⟨desk,cl _⟩ field place
end CurveBSD.BSD.H.Restrict
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Restrict
open P2 Count Primary SharedCat CategoryTheory CategoryTheory
open Slot Model
variable {F:Level} {σ:Scale}
private lemma part {s:Sector} (hs:s.Here F) {v} (hv:v∈s.district F):
  InPart v s:=by
 rw [Sector.mem_district] at hv
 cases s with
 | whole p =>
   rw [Sector.pole,Pole.down_atBase] at hv
   split at hv
   · rename_i e
     exact v.below_rat.symm.trans (Place.finite.inj e)
   · contradiction
 | single E w =>
   have h:(Sector.single E w).Here E:=le_rfl
   rw [h.atLevel.down_of_le hs,Sector.pole,Pole.down_place] at hv
   split at hv
   · exact ⟨hs,by assumption⟩
   · contradiction
section
open H2
variable {G:Rig} {U:Anchored (places F) G σ}
 {Q:Bouquet U} (R:Realm Q (CC σ))
 (X:CountCat σ)
private lemma reduce (x:R.atlas.Emit X) (v:FPlace F) {d} (hd:0≤d):
  (R.body X).red v d x =
   R.patch v hd (R.atlas.red v d x.ofDual):=
 (R.link.loc_reduce v hd x).symm
private lemma checked:
  Body.Checked (F:=F) (R.body X) (tests (F:=F) R.atlas X) where
 cost h:=by
  erw [← Cost.enn_le_ofReal h.1, ← R.link.ht]
  exact h.2
 span hs _ _ _ h v hv d hd:=by
  erw [reduce R X _ v hd,reduce R X _ v hd,reduce R X _ v hd,
   ← Realm.patch_sup,Realm.patch_le]
  exact h v (part hs hv) d hd
 le hs _ hd _ _ h v hv:=by
  erw [reduce R X _ v hd.le,reduce R X _ v hd.le,Realm.patch_le]
  exact h v (part hs hv) _ hd.le le_rfl
end
private noncomputable abbrev jump (F:Level) (v:FPlace F):=logPeriod v.p
private structure Setup (c:Coords σ) (F:Level)
  (r:Option Level → ℝ) (k:ℕ) (W:ℝ) where
 w:World σ F
 p:Body (Subobject (w.tape c W))ᵒᵈ (shares F)
 checked:p.Checked (w.loc c W)
 good:w.Good
 displays:w.Displays r k (p.effects (jump F))
 tests:w.Local r c
 Y:Type
 [lattice:CompleteLattice Y]
 [metric:MetricSpace Y]
 [length:LengthLattice Y]
 [complete:CompleteSpace Y]
 b:Body Y (shares F)
 twin:Twin p b
 acceptable:b.Acceptable
noncomputable instance projection2713L92p1:BsdAux.TypeOf (@Setup.lattice) := @Setup.lattice
noncomputable instance projection2713L92p2:BsdAux.TypeOf (@Setup.metric) := @Setup.metric
noncomputable instance projection2713L92p3:BsdAux.TypeOf (@Setup.length) := @Setup.length
noncomputable instance projection2713L92p4:BsdAux.TypeOf (@Setup.complete) := @Setup.complete
private lemma setups:
  ∃ r:Option Level → ℝ,0≤r ∧ ∃ k:ℕ,
  ∀ (F:Level) {σ:Scale} (c:Coords σ),cap F c=1 →
  ∀ W:ℝ,0<W → Nonempty (Setup c F r k W):=by
 obtain ⟨t,hu⟩:=universal
 obtain ⟨k,hk⟩:=displays t
 refine ⟨t.r,fun i => (t.r_pos i).le,k,?_⟩
 intro F σ c hc W hW
 obtain ⟨o,warm,mark,model⟩:=hu F
 obtain ⟨G,U,onSys,Q,d,R,L,hL⟩:=model σ
 obtain ⟨S⟩:=hL.fleet
 let X:=wire F c W
 let A:=((CC σ).obj X).label
 exact ⟨{
  w:=S.world
  p:=R.body X
  checked:=checked R X
  good:=S.good
  displays:=hk S hc hW _ (R.link.panel (X:=X) (jump F))
  tests:=S.local c hc
  Y:=H2.Inds (U.gen.pt (U.F.obj A))
  b:=U.ambient (U.F.obj A)
  twin:=R.twin X (d A)
  acceptable:=acceptable_ambient Q warm onSys (mark _ onSys) d A
 }⟩
lemma package:specialist.Package:=by
 obtain ⟨r,hr,k,hk⟩:=setups
 refine ⟨r,hr,fun W hW => ⟨k,?_⟩⟩
 intro σ F c _ hf hc
 let s (n):=Classical.choice (hk (F n) (c n) (hc n) W (Nat.cast_pos.mpr hW))
 exact ⟨fun n => (s n).w,fun n => (s n).p.effects (jump (F n)),
  fun n => ⟨(s n).good,(s n).displays,(s n).tests⟩,
  criterion_primal (fun n => (s n).twin) (fun n => (s n).checked)
   (fun n => (s n).acceptable) hf (fun n => jump (F n)) W⟩
end CurveBSD.BSD.H.Restrict
end
namespace CurveBSD.BSD.P2.Primary
lemma specialist_package:specialist.Package:=by
 exact BSD.H.Restrict.package
end Primary
section
open CurveBSD.BSD.P2.H
lemma available_reference {ι:Type}
  (u:Factorial) (P:ι → Pencil) [∀ i,(P i).IsArith] (fit : ∀ i,(P i).Fit)
  (a:ι → ℚ) (ha : ∀ i,0<a i)
  (j:ι) (hj:P j=Pencil.line):
  ∃ (A:Arith.{0}) (_:Shifts A) (_:Provider A) (_:ChainComplete A)
   (T:Tape A) (_:T.Good) (J:T.Jets P),J.Valid u a∧J.Clones:=by
 exact Assembly.Stitch.available Primary.specialist_package u P fit a ha j hj
end
section
open CurveBSD.BSD.P2.H
private lemma provider_good (A:Arith) [Shifts A] (h:Provider A) [walk:ChainComplete A]:Good A:=
 letI:=h.frame
 ⟨(goodBase_iff A).mpr ⟨FrameCompat.tensorSlope A,h.deck,h.frame,walk⟩⟩
lemma tape_reference_aux {ι:Type}
  (u:Factorial) (P:ι → Pencil) [∀ i,(P i).IsArith] (fit : ∀ i,(P i).Fit)
  (a:ι → ℚ) (ha : ∀ i,0<a i):
  ∃ (A:Arith.{0}) (_:Shifts A) (_:Provider A) (_:Good A)
   (T:Tape A) (_:T.Good) (_:T.Detection) (J:T.Jets P),
   J.Valid u a∧J.Clones:=by
 let F:={q:ℚ // 0<q}
 let R:ι⊕F → Pencil:=Sum.elim P (fun _ => Pencil.line)
 let b:ι⊕F → ℚ:=Sum.elim a (·.1)
 have hr : ∀ i,(R i).IsArith
  | .inl i => inferInstanceAs (P i).IsArith
  | .inr _ => inferInstanceAs Pencil.line.IsArith
 have fit' : ∀ i,(R i).Fit
  | .inl i => fit i
  | .inr _ => Pencil.line_isGeom.fit
 have hb : ∀ i,0<b i
  | .inl i => ha i
  | .inr q => q.2
 obtain ⟨A,sh,h,walk,T,g,J,p,d,cl⟩:=available_reference u R fit' b hb (.inr ⟨1,one_pos⟩) rfl
 let L (η) (hη:0<η):Detection.Lens T η:=
  let f:Unit ↪ ι⊕F:=⟨fun _ => .inr ⟨η,hη⟩,fun _ _ _ => rfl⟩
  ⟨hη,u,_,p f⟩
 let f:ι ↪ ι⊕F:=⟨Sum.inl,Sum.inl_injective⟩
 have:=provider_good A h
 refine ⟨A,sh,h,this,T,g,Detection.detect T L h.world,J.restrict f,
  fun k => p (k.trans f),d,fun w => (cl w).sub ?_⟩
 intro _ m
 cases m with
 | cut hp => exact .cut hp
 | jet i x t => exact .jet (P:=R) (f i) x t
end
section
open CurveBSD.BSD.P2.H
lemma tape_reference {ι:Type}
  (u:Factorial) (P:ι → Pencil) [∀ i,(P i).IsArith] (fit : ∀ i,(P i).Fit)
  (a:ι → ℚ) (ha : ∀ i,0<a i):
  ∃ (A:Arith.{0}) (_:Shifts A) (_:Provider A) (_:Good A)
   (T:Tape A) (_:T.Good) (_:T.Detection) (J:T.Jets P),
   J.Valid u a∧J.Clones:=by
 exact tape_reference_aux u P fit a ha
end
end CurveBSD.BSD.P2
noncomputable section
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
namespace BSD.P7.Rank
open SharedCat P2 H
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good] [T.Detection]
  {F:Level}
variable {I J Y Z:Type} [Fintype Y] [Fintype Z] {δ C:ℝ} {g:Bip I J Y Z δ}
  (d:ProfileData C g) (y:I×Y) (z:J×Z)
def horizontal:Subobject (T.obj 1):=
 if 0<g.f y z then K T 1 (d.P y)⊔K T 1 (d.Q z) else ⊤
open Filter Topology
def Stable (W:Cut (T.obj d.H ⊗ T.obj 1)):Prop:=
 0<g.f y z → ∀ p:Nat.Primes,
  (∀ v:Place d.F,v.below ℚ = .finite p → seamContact d.F v (d.P y) (d.Q z)=0) →
  Tendsto (fun u ↦ pullCut (T.radix p d.H u ▷ T.obj 1)
   (T.diag u 1 (d.P y)⊔T.diag u 1 (d.Q z))) atTop (𝓝 W)
private abbrev V (r:ℝ):=K T 1 (r•d.P y)
omit [H.Good A] [T.Detection] in
private lemma vzero:V T d y 0=⊤:=by simp [V,K]
omit [T.Detection] [Shifts A] [T.Good] [H.Good A] in
private lemma base_le:V T d y 1≤horizontal T d y z:=by
 rw [horizontal,V,one_smul]; split; exact le_sup_left; exact le_top
open Tape Rx
private lemma square (pos:0<g.f y z):
  Square d.F 1 0 (ofSeam (d.P y)) (ofSeam (d.Q z)):=by
 refine ⟨.zero, .ofSeam (d.regular_P y), .ofSeam (d.regular_Q z), ?_, ?_⟩
 · rw [← ofSeam_inf,d.apart_edge y z pos]; rfl
 · rw [zero_add, ← ofSeam_add,mu_ofSeam,Profile.mu_add]; exact d.mu_edge y z pos
private lemma linear (v:Place F) (p q:Profile) (r:ℝ):
  seamContact F v (r•p) q=r*seamContact F v p q:=by
 simp only [seamContact,Profile.down_smul,mul_assoc,MeasureTheory.integral_const_mul]
 ring
private lemma recover (pos:0<g.f y z) {W:Finset (Place d.F)} {τ e}
  (p:Prices d.H (g.f y z) (d.P y) (d.Q z) W τ e):
  T.jointKernel W id 1 0 (ofSeam (d.P y)) (fun _ ↦ ofSeam (d.Q z)) =
   horizontal T d y z:=by
 rw [(square d y z pos).joint_all T W (fun v h ↦ by rw [localContact_seam,p.off v h])]
 rw [sumKernel,horizontal,ite_eq_left pos,zero_add,zero_add,lat_ofSeam,lat_ofSeam]
 rfl
private abbrev Tags:=Σ _:J×Z,Place d.F
private abbrev label (x:Tags d):=ofSeam (d.Q x.1)
private abbrev b (s:Finset (J×Z)):=d.H*s.sum (g.f y)
private lemma layer (S:Finset (Tags d))
  (sel:Selection S Sigma.snd 1 0 (ofSeam (d.P y)) (label d))
  {r t:ℝ} (hr:0≤r) (rt:r≤t) (ht:t≤1):
  Selection S Sigma.snd 1 (ofSeam (r•d.P y)) (ofSeam ((t-r)•d.P y)) (label d) ∧
  V T d y t⊔(V T d y r⊓T.jointKernel S Sigma.snd 1 0 (ofSeam (d.P y)) (label d)) =
   T.jointKernel S Sigma.snd 1 (ofSeam (r•d.P y))
    (ofSeam ((t-r)•d.P y)) (label d):=by
 let P (x:ℝ):=ofSeam (x•d.P y)
 have reg {x} (h:0≤x):(P x).Reg d.F := .ofSeam ((d.regular_P y).smul h)
 have add x x':P x+P x'=P (x+x'):=by simp [P,add_smul,ofSeam_add]
 have e:ofSeam (d.P y)=P r+(P (t-r)+P (1-t)):=by
  rw [← add_assoc,add,add_sub_cancel,add,add_sub_cancel]; simp [P]
 have layer:=reg (sub_nonneg.mpr rt)
 have tail:=reg (sub_nonneg.mpr ht)
 rw [e] at sel ⊢
 have stage:=sel.second (reg hr) (layer.add tail)
 have below:=sel.below T (reg hr) (layer.add tail)
 rw [zero_add] at stage below
 refine ⟨stage.first layer tail, ?_⟩
 have above:=stage.above T layer tail
 have lat x:V T d y x=T.lat 1 (P x):=(lat_ofSeam ..).symm
 rw [add r,add_sub_cancel] at above
 rw [lat,lat,below,above]
omit [H.Good A] in
private lemma supports {W:Finset (Place d.F)} {τ e:ℝ} (pos:0<g.f y z)
  (pr:Prices d.H (g.f y z) (d.P y) (d.Q z) W τ e)
  {v:Place d.F} (hv:v∈W) (s:ℝ) (p:Nat.Primes)
  (away : ∀ v:Place d.F,v.below ℚ = .finite p → seamContact d.F v (d.P y) (d.Q z)=0) (r:ℝ):
  (A.shiftP p r).Coprm (A.shiftAt d.F v s):=by
 refine (A.shiftBase_coprm ?_ r s).of_le_right (A.shiftAt_le_shiftBase ..)
 intro h
 have w:τ≠0:=fun eq ↦ (mul_pos d.H_pos pos).ne
  ((by rw [eq,zero_mul]:0=τ * ∑ w∈W,d.F.mass w).trans pr.weight)
 have a:=pr.active v hv
 rw [away _ h.symm,d.mu_P] at a
 exact mul_ne_zero (g.μ_pos y).ne' (mul_ne_zero (d.F.mass_pos v).ne' w) a.symm
private abbrev part (s:Finset (J×Z)) (r t:ℝ):=
 V T d y t⊔(V T d y r⊓s.inf (horizontal T d y))
private lemma payment (s:Finset (J×Z)) (pos : ∀ z∈s,0<g.f y z):
  ∃ D, 0 ≤ D ∧ b d y s + D ≤ s.card * d.H ∧
  ∀ r t,0≤r → r<t → t≤1 →
   dgap (V T d y r) (part T d y s r t)=b d y s*((t-r)*g.μ y) ∧
   ∃ a:Depth A,Sparse a∧a.cost=b d y s+(t-r)*D ∧
    a.onSub (V T d y r)≤part T d y s r t ∧
    ∀ p:Nat.Primes,
     (∀ z∈s, ∀ v:Place d.F,v.below ℚ = .finite p →
       seamContact d.F v (d.P y) (d.Q z)=0) →
     ∀ x,a.Coprm (A.shiftP p x):=by
 obtain ⟨W,disj,prices⟩:=d.guarded y
 choose! τ e pr using fun z hz ↦ prices z (pos z hz)
 let S:=s.sigma W
 let m z := ∑ v∈W z,d.F.mass v
 have weight:b d y s = ∑ z∈s,τ z*m z:=by
  rw [b,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z hz ↦ (pr z hz).weight.symm
 have sel:Selection S Sigma.snd 1 0 (ofSeam (d.P y)) (label d):=by
  refine ⟨?_, .zero, .ofSeam (d.regular_P y),fun i hi ↦
   square d y _ (pos _ (Finset.mem_sigma.mp hi).1)⟩
  rintro ⟨z,v⟩ hz ⟨z',v'⟩ hz' (e:v=v')
  subst v'
  have:z=z':=by
   by_contra ne
   exact Finset.disjoint_left.mp (disj ne) (Finset.mem_sigma.mp hz).2 (Finset.mem_sigma.mp hz').2
  subst z'
  rfl
 have full:T.jointKernel S Sigma.snd 1 0 (ofSeam (d.P y)) (label d) =
   s.inf (horizontal T d y):=by
  rw [jointKernel,lat_zero,Splitting.joint,top_inf_eq,Finset.inf_sigma]
  refine Finset.inf_congr rfl fun z hz ↦ ?_
  rw [← recover T d y z (pos z hz) (pr z hz),jointKernel,lat_zero,Splitting.joint,top_inf_eq]
  rfl
 rw [weight]
 refine ⟨∑ z∈s,e z*m z, ?_, ?_, ?_⟩
 · exact Finset.sum_nonneg fun z hz ↦ mul_nonneg (pr z hz).extra
    (Finset.sum_nonneg fun v _ ↦ (d.F.mass_pos v).le)
 · rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const]
   refine Finset.sum_le_sum fun z hz ↦ ?_
   rw [← add_mul]
   exact (pr z hz).small
 intro r t hr rt ht
 obtain ⟨step,cut⟩:=layer T d y S sel hr rt.le ht
 let a (i:Tags d):=A.shiftAt d.F i.2 (τ i.1+(t-r)*e i.1)
 have h:t-r∈Set.Ioc (0:ℝ) 1:=⟨sub_pos.mpr rt,by linarith⟩
 rw [part, ← full,cut,show V T d y r=_ from (lat_ofSeam ..).symm,step.gap T]
 refine ⟨?_,S.sum a, .sum (fun i _ ↦ .shiftAt ..), ?_,step.pay T a ?_, ?_⟩
 · rw [Finset.sum_mul,Finset.sum_sigma]
   refine Finset.sum_congr rfl fun z hz ↦ ?_
   dsimp only [m,label]
   rw [Finset.mul_sum,Finset.sum_mul]
   refine Finset.sum_congr rfl fun v hv ↦ ?_
   rw [localContact_seam,linear,(pr z hz).active v hv,d.mu_P]; ring
 · rw [Depth.cost_sum,Finset.sum_sigma,Finset.mul_sum, ← Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun z hz ↦ ?_
   have nn:=add_nonneg (pr z hz).nonneg (mul_nonneg h.1.le (pr z hz).extra)
   simp only [Shift.cost_apply _ nn,Arith.weight_shiftAt, ← Finset.sum_mul,m]
   ring
 · intro i hi
   obtain ⟨hz,hv⟩:=Finset.mem_sigma.mp hi
   exact (step.square i hi).budget T ((pr _ hz).pays _ hv _ h)
 · intro p away x
   refine (Depth.coprm_sum_right fun i hi ↦ ?_).symm
   obtain ⟨hz,hv⟩:=Finset.mem_sigma.mp hi
   exact supports d y _ (pos _ hz) (pr _ hz) hv _ _ (away _ hz) _
private lemma edges:
  ∃ E:Cut (T.obj d.H ⊗ T.obj 1),
   T.diag d.H 1 (d.P y)⊔T.diag d.H 1 (d.Q z)≤E ∧
   d.H-size E=d.H*g.μ y*g.f y z ∧
   Stable T d y z E∧Ferry T E (horizontal T d y z):=by
 rcases (g.f_nonneg y z).eq_or_lt with eq | pos
 · rw [horizontal,ite_eq_right (not_lt.mpr eq.ge)]
   refine ⟨⊤,le_top, ?_,fun h ↦ (h.ne eq).elim, .top⟩
   rw [size_cut_top,mass_tensor,T.mass_obj,T.mass_obj,posPart_eq_self.mpr d.H_pos.le, ← eq]
   simp
 obtain ⟨D, -, bd,pay⟩:=payment T d y {z} (by simpa)
 have h:=base_le T d y z
 specialize pay 0 1 le_rfl zero_lt_one le_rfl
 rw [part,Finset.inf_singleton,vzero,top_inf_eq,sup_eq_right.mpr h,
  dgap_of_le le_top,subdeg_top,deg_eq_zero,horizontal,ite_eq_left pos] at pay
 obtain ⟨price,a,sp,c,ann,off⟩:=pay
 rw [Depth.onSub_top] at ann
 have rp:=d.regular_P y
 have rq:=d.regular_Q z
 obtain ⟨E,hE,hf,lim⟩:=mk_edge
  (T.core_kernel 1 rp.nonneg rp.atLevel) (T.core_kernel 1 rq.nonneg rq.atLevel)
  (ratK T rp _) (ratK T rq _) d.H sp ann
 rw [horizontal,ite_eq_left pos]
 refine ⟨E,hE, ?_, ?_,hf⟩
 · rw [hf.single a ann (by rw [c]; simpa using bd),T.mass_obj,posPart_eq_self.mpr zero_le_one]
   simp only [K,b,Finset.sum_singleton] at price
   linarith only [price]
 · intro _ p away
   have g:=lim.comp (run_radix p (off p (by simpa)))
   simpa only [diag,radix,back,Function.comp_def] using g
private lemma erasure (cheap:Cheap T C) (s:Finset (J×Z)):
  H0 ((s.inf (horizontal T d y):Subobject _):A.C) d.H -
   size (T.diag d.H 1 (d.P y)) ≤
  d.H*g.μ y*(max (1 - ∑ z∈s,g.f y z) 0+δ):=by
 let t:=s.filter (fun z ↦ 0<g.f y z)
 have sum:t.sum (g.f y)=s.sum (g.f y):=
  Finset.sum_filter_of_ne fun z _ nz ↦ lt_of_le_of_ne (g.f_nonneg y z) (Ne.symm nz)
 have joint:s.inf (horizontal T d y)=t.inf (horizontal T d y):=by
  refine le_antisymm (Finset.le_inf fun z hz ↦ Finset.inf_le (Finset.mem_filter.mp hz).1)
   (Finset.le_inf fun z hz ↦ ?_)
  by_cases h:0<g.f y z
  · exact Finset.inf_le (Finset.mem_filter.mpr ⟨hz,h⟩)
  · rw [horizontal]
    rw [ite_eq_right h]
    exact le_top
 obtain ⟨D,nn, -, pay⟩:=payment T d y t (fun _ h ↦ (Finset.mem_filter.mp h).2)
 obtain ⟨a,ha,flat,cost⟩:=d.cost_P y
 have rp:=d.regular_P y
 have m:=(d.mu_P_lt y).le
 obtain ⟨φ,bd,step⟩:=potential T cheap ha rp m flat
 have sz:H0 (V T d y 1:A.C) d.H=size (T.diag d.H 1 (d.P y)):=by simp [V,diagK T rp]
 rw [joint, ← sum, ← sz]
 refine (slicing _ (V T d y) φ d.H (g.μ y) (b d y t) D nn (vzero T d y)
  (Finset.le_inf fun z _ ↦ base_le T d y z)
  (fun _ _ hr h ↦ Kmono T (rp.smul hr) (rp.smul (hr.trans h))
   (smul_le_smul_of_nonneg_right h rp.nonneg) _) ?_).trans ?_
 · intro r r' hr h k
   obtain ⟨gap,shift, -, c,paid, -⟩:=pay r r' hr h k
   exact ⟨saturated_sat _,(mass_layer T rp m hr h.le k).trans (by rw [d.mu_P]),
    step r r' hr h k,gap,shift,c,paid⟩
 · rw [d.mu_P] at bd
   have eq:(d.H-b d y t)⁺ = d.H*max (1-t.sum (g.f y)) 0:=by
    rw [mul_max_of_nonneg _ _ d.H_pos.le,mul_zero,mul_sub,mul_one]
    rfl
   rw [eq]
   linarith only [bd.trans cost]
lemma incidence (cheap:Cheap T C):
  ∃ E:I×Y → J×Z → Cut (T.obj d.H ⊗ T.obj 1),
   (∀ y z,T.diag d.H 1 (d.P y)⊔T.diag d.H 1 (d.Q z)≤E y z) ∧
   (∀ y z,d.H-size (E y z)=d.H*g.μ y*g.f y z) ∧
   (∀ y z,Stable T d y z (E y z)) ∧
   (∀ {ι:Type} (s:Finset ι) (y:ι → I×Y) (z:ι → J×Z),
    size (s.inf fun i ↦ E (y i) (z i)) =
     H0 ((s.inf fun i ↦ horizontal T d (y i) (z i):Subobject _):A.C) d.H) ∧
   ∀ y (s:Finset (J×Z)),size (s.inf (E y))-size (T.diag d.H 1 (d.P y)) ≤
    d.H*g.μ y*(max (1 - ∑ z∈s,g.f y z) 0+δ):=by
 classical
 choose E hE len stable f using edges T d
 have many {ι:Type} (s:Finset ι) (y:ι → I×Y) (z:ι → J×Z):
   Ferry T (s.inf fun i ↦ E (y i) (z i)) (s.inf fun i ↦ horizontal T d (y i) (z i)):=by
  induction s using Finset.induction_on with
  | empty => simpa using Ferry.top
  | insert i s _ ih =>
    rw [Finset.inf_insert,Finset.inf_insert]
    exact (f _ _).inf ih
 refine ⟨E,hE,len,stable,fun s y z ↦ (many s y z).rank,fun y s ↦ ?_⟩
 rw [(many s (fun _ ↦ y) (fun z ↦ z)).rank]
 exact erasure T d y cheap s
end BSD.P7.Rank
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
namespace BSD.P7.Rank
open SharedCat P2 H
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
private abbrev Rect (u:ℝ):=T.obj u ⊗ T.obj 1
section Repetition
variable {a b c:ℝ}
private def rad (p:Nat.Primes) (a c:ℝ) (x:Cut (Rect T a)):Cut (Rect T c):=
 pushCut (T.radix p a c ▷ T.obj 1) x
omit [H.Good A] in
private lemma rad_size_join {p q:Nat.Primes} (ne:p≠q)
  (x:Cut (Rect T a)) (y:Cut (Rect T b))
  (ha:0≤a) (hb:0≤b) (hc:c=a+b):
  size (rad T p a c x⊔rad T q b c y)=size x+size y:=by
 have ac:a≤c:=by linarith
 have bc:b≤c:=by linarith
 have e:rad T p a c ⊤⊓rad T q b c ⊤=⊥:=by
  let P:=(c-a)•Pole.atBase (.finite p)
  let Q:=(c-b)•Pole.atBase (.finite q)
  have pd:P.Drop a c:=Pole.radix_drop p ac
  have qd:Q.Drop b c:=Pole.radix_drop q bc
  have apart:P⊓Q=0:=Pole.disjoint_smul_atBase (by linarith) (by linarith)
   (fun h ↦ ne (Place.finite.inj h))
  have w:c≤(P⊔Q).width:=by
   have z:=congrArg Pole.width (inf_add_sup P Q)
   rw [apart,zero_add,Pole.width_add,pd.width_eq,qd.width_eq] at z
   linarith
  rw [rad,rad, ← tensorCut_top_top,pushCut_whiskerRight]
  rw [← tensorCut_top_top (T.obj b) (T.obj 1),pushCut_whiskerRight]
  rw [← inf_tensorCut,T.push_radix_top p ac,T.push_radix_top q bc]
  rw [← T.cut_sup c pd.nonneg qd.nonneg,T.cut_eq_bot (pd.nonneg.trans le_sup_left) w]
  simp
 have bot:rad T p a c x⊓rad T q b c y=⊥:=
  bot_unique ((inf_le_inf (pushCut_mono _ le_top) (pushCut_mono _ le_top)).trans e.le)
 have:=T.mono_radix p ac
 have:=T.mono_radix q bc
 have h:=size_inf_add_size_sup (rad T p a c x) (rad T q b c y)
 rw [bot,size_bot,zero_add,rad,rad,size_pushCut_mono,size_pushCut_mono] at h
 exact h
private lemma repeatWidth (ha:0≤a) (n:ℕ) (hc:c=n*a):
  ∃ f:Cut (Rect T a) → Cut (Rect T c),
   (∀ x y,f (x⊔y)=f x⊔f y)∧(∀ x,size (f x)=n*size x) ∧
   (∀ p:Profile,0≤p → f (T.diag a 1 p)≤T.diag c 1 p):=by
 induction n generalizing c with
 | zero => exact ⟨fun _ ↦ ⊥,by simp⟩
 | succ n ih =>
   obtain ⟨f,sum,len,diag⟩:=ih rfl
   let p:Nat.Primes:=⟨2,Nat.prime_two⟩
   let q:Nat.Primes:=⟨3,Nat.prime_three⟩
   have ne:p≠q:=fun h => (by decide:(2:ℕ)≠3) (congrArg Subtype.val h)
   rw [Nat.cast_succ,add_mul,one_mul] at hc
   refine ⟨fun x ↦ rad T p _ c (f x)⊔rad T q a c x, ?_, ?_, ?_⟩
   · intro x y
     simp only [sum,rad,pushCut_sup]
     rw [sup_sup_sup_comm]
   · intro x; dsimp only
     rw [rad_size_join T ne _ _ (by positivity) ha hc,len]; push_cast; ring
   · intro r hr
     have:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ha
     rw [sup_le_iff,rad,rad,pushCut_le_iff,pushCut_le_iff]
     rw [T.pull_radix_left_diag p (by linarith) _ hr,
      T.pull_radix_left_diag q (by linarith) _ hr]
     exact ⟨diag r hr,le_rfl⟩
end Repetition
omit [H.Good A] in
private lemma rect_top (u:ℝ) (hu:0<u):size (⊤:Cut (Rect T u))=u:=by
 rw [size_cut_top,mass_tensor,T.mass_obj,T.mass_obj,posPart_eq_self.mpr hu.le]
 simp
private abbrev Total (b:ℝ):=Rect T b ⊗ T.obj b⁻¹
private def normalize (b:ℝ) (x:Cut (Rect T b)):Cut (Total T b):=(BSD.P2.H.tensorCut x ⊤)
private structure Chart (u b:ℝ) where
 present:Cut (Rect T u) → Cut (Total T b)
 sup (x y):present (x⊔y)=present x⊔present y
 size (x):SharedCat.size (present x)=SharedCat.size x/u
section
variable {u b:ℝ}
omit [H.Good A]
private def base (hb:0<b):Chart T b b where
 present:=normalize T b
 sup x y:=sup_tensorCut ..
 size x:=by
  rw [normalize,size_tensorCut,size_cut_top,T.mass_obj,
   posPart_eq_self.mpr (inv_nonneg.mpr hb.le),div_eq_mul_inv]
private lemma total_top (hb:0<b):size (⊤:Cut (Total T b))=1:=by
 rw [← tensorCut_top_top,size_tensorCut,rect_top T b hb,
  size_cut_top,T.mass_obj,posPart_eq_self.mpr (inv_nonneg.mpr hb.le),mul_inv_cancel₀ hb.ne']
variable {T} (c:Chart T u b)
private lemma Chart.top (hu:0<u) (hb:0<b):c.present ⊤=⊤:=
 eq_of_le_of_size_le le_top (by rw [c.size,total_top T hb,rect_top T _ hu,div_self hu.ne'])
omit [Shifts A] [T.Good] in
private lemma Chart.bot:c.present ⊥=⊥:=
 size_eq_zero.mp (by rw [c.size,size_bot,zero_div])
omit [Shifts A] [T.Good] in
private lemma Chart.mono:Monotone c.present:=fun _ _ h ↦ by
 rw [← sup_eq_right, ← c.sup,sup_eq_right.mpr h]
omit [Shifts A] [T.Good] in
private lemma Chart.inf (x y):c.present (x⊓y)=c.present x⊓c.present y:=by
 apply eq_of_le_of_size_le (le_inf (c.mono inf_le_left) (c.mono inf_le_right))
 have s:=size_inf_add_size_sup (c.present x) (c.present y)
 rw [← c.sup,c.size,c.size,c.size, ← add_div, ← size_inf_add_size_sup,add_div] at s
 rw [c.size,add_right_cancel s]
private lemma Chart.inf_many {α:Type*} (hu:0<u) (hb:0<b) (s:Finset α) (f):
  c.present (s.inf f)=s.inf fun x ↦ c.present (f x):=by
 classical
 induction s using Finset.induction_on <;> simp_all [c.top hu hb,c.inf]
private lemma Chart.codim (hb:0<b) x:BSD.P7.codim (c.present x)=1-SharedCat.size x/u:=by
 rw [BSD.P7.codim,total_top T hb,c.size]
end
private lemma smaller {u b:ℝ} (hu:0<u) (hb:0<b) (n:ℕ) (e:b=n*u):
  ∃ c:Chart T u b, ∀ p:Profile,0≤p →
   c.present (T.diag u 1 p)≤(base T hb).present (T.diag b 1 p):=by
 obtain ⟨f,sum,len,diag⟩:=repeatWidth T hu.le n e
 let B:=base T hb
 let c:Chart T u b:=
  { present:=fun x ↦ B.present (f x)
    sup:=fun _ _ ↦ by rw [sum,B.sup]
    size:=fun x ↦ by rw [B.size,len,div_eq_div_iff hb.ne' hu.ne',e]; ring }
 exact ⟨c,fun p h ↦ B.mono (diag p h)⟩
private lemma costDiag {F:Level} {p:Profile} (hp:p.Regular F)
  (h:p.mu<1) (u:ℝ):
  u-size (T.diag u 1 p)≤u*p.mu+p.nu+p.energy:=by
 have e:=(χK T hp h u).symm.trans_le (chi_le_H0 _ _)
 rw [diagK T hp] at e
 linarith only [e,mul_nonneg (Profile.mu_nonneg hp.nonneg) (Profile.nu_nonneg hp.nonneg)]
private lemma side {F:Level} {u:ℝ} (hu:0<u) {ι:Type} [Fintype ι]
  (p:ι → Profile) (hr : ∀ i,(p i).Regular F)
  (disj:Pairwise fun i j ↦ p i⊓p j=0)
  (load:1 ≤ ∑ i,(p i).mu∨u ≤ ∑ i,(p i).nu):
  (Finset.univ.inf fun i ↦ T.diag u 1 (p i))=⊥:=by
 classical
 have reg (s:Finset ι):(s.sum p).Regular F := .sum (fun i _ ↦ hr i)
 have e (s:Finset ι):T.diag u 1 (s.sum p)=s.inf fun i ↦ T.diag u 1 (p i):=by
  induction s using Finset.induction_on with
  | empty =>
    apply eq_of_le_of_size_le le_top
    simpa [rect_top T _ hu] using costDiag T (Profile.Regular.zero (F:=F)) (by simp) u
  | insert i s hi ih =>
    have sep:p i⊓s.sum p=0:=by
     refine le_antisymm ?_ (le_inf (hr i).nonneg (reg s).nonneg)
     intro x
     rw [Profile.inf_apply,Profile.zero_apply,Profile.sum_apply]
     rcases le_or_gt (p i x) 0 with h | h
     · exact inf_le_of_left_le h
     refine inf_le_of_right_le (Finset.sum_nonpos fun j hj ↦ ?_)
     have ne:i≠j:=by rintro rfl; contradiction
     have b:=congrArg (fun q:Profile ↦ q x) (disj ne)
     exact (inf_le_iff.mp b.le).resolve_left h.not_ge
    rw [Finset.sum_insert hi, ← inf_add_sup,sep,zero_add,
     T.diag_sup _ _ (hr i).nonneg (reg s).nonneg,Finset.inf_insert,ih]
 rw [← e, ← size_eq_zero]
 have r:=reg Finset.univ
 refine le_antisymm ((T.size_diag_upper r.nonneg r.compact r.bv).trans ?_) (size_nonneg _)
 rw [Profile.mu_sum,Profile.nu_sum]
 rcases load with m | n
 · rw [posPart_eq_zero.mpr (sub_nonpos.mpr m),mul_zero]
 · rw [posPart_eq_zero.mpr (sub_nonpos.mpr n),zero_mul]
variable [T.Detection]
  {I J Y Z:Type} [Fintype Y] [Fintype Z]
  {δ C:ℝ} {g:Bip I J Y Z δ}
private lemma make (cheap:Cheap T C)
  (d:ProfileData C g) {b:ℝ} (hb:0<b) (c:Chart T d.H b):
  ∃ D:Diagram g (Cut (Total T b)),D.S=fun y ↦ c.present (T.diag d.H 1 (d.P y)):=by
 obtain ⟨E,h,len, -, -, er⟩:=incidence T d cheap
 have H:=d.H_pos
 have write (x):codim (c.present x)=(d.H-SharedCat.size x)/d.H:=by
  rw [c.codim hb,sub_div,div_self H.ne']
 refine ⟨{
  S:=fun y ↦ c.present (T.diag d.H 1 (d.P y))
  T:=fun z ↦ c.present (T.diag d.H 1 (d.Q z))
  E:=fun y z ↦ c.present (E y z)
  size_top:=total_top T hb
  S_le_E:=fun y z ↦ c.mono (le_sup_left.trans (h y z))
  T_le_E:=fun y z ↦ c.mono (le_sup_right.trans (h y z))
  inf_S := ?_
  inf_T := ?_
  le_S := ?_
  S_le := ?_
  sum_T_le := ?_
  codim_E := ?_
  erasure := ?_ },rfl⟩
 · intro i
   have e:=side T H (fun y ↦ d.P (i,y)) (fun _ ↦ d.regular_P _) (d.apart_P i)
    (Or.inl (by simp [d.mu_P,g.μ_sum]))
   rw [← c.inf_many H hb,e,c.bot]
 · intro j
   have e:=side T H (fun z ↦ d.Q (j,z)) (fun _ ↦ d.regular_Q _) (d.apart_Q j)
    (Or.inr (d.sum_nu_Q j))
   rw [← c.inf_many H hb,e,c.bot]
 · intro y
   have r:=d.regular_P y
   rw [write,le_div_iff₀ H, ← d.mu_P]
   have m:=sub_nonneg.mpr (d.mu_P_lt y).le
   have le:(d.H-(d.P y).nu)⁺ ≤ d.H:=
    max_le (sub_le_self _ (Profile.nu_nonneg r.nonneg)) H.le
   have k:=T.size_diag_upper (a:=d.H) (w:=1) r.nonneg r.compact r.bv
   rw [posPart_eq_self.mpr m] at k
   linarith only [k.trans (mul_le_mul_of_nonneg_right le m)]
 · intro y
   rw [write,div_le_iff₀ H]
   have r:=d.regular_P y
   apply (costDiag T r (d.mu_P_lt y) _).trans
   rw [d.mu_P]
   obtain ⟨a,ha, -, cost⟩:=d.cost_P y
   have b0:=mul_nonneg (zero_le_one.trans cheap.1) ha
   have μ:=(g.μ_pos y).le
   have ν:=Profile.nu_nonneg r.nonneg
   linarith only [cost,mul_nonneg b0 ν,mul_nonneg b0 μ,μ,ν]
 · intro j
   simp_rw [write]
   rw [← Finset.sum_div,div_le_iff₀ H,mul_comm (1+δ)]
   exact (Finset.sum_le_sum fun z _ ↦ costDiag T (d.regular_Q _) (d.mu_Q_lt _) _).trans
    (d.cost_Q j)
 · intro y z
   rw [write,len,div_eq_iff H.ne'];ring
 · intro y s
   rw [← c.inf_many H hb,write,write, ← sub_div,div_le_iff₀ H]
   linarith only [er y s]
variable {J' Z':Type} [Fintype Z'] {δ':ℝ} {g':Bip I J' Y Z' δ'}
include T in
lemma both (cheap:Cheap T C)
  (d:ProfileData C g) (d':ProfileData C g')
  (n:ℕ) (width:d'.H=n*d.H) (src:d.P=d'.P):
  ∃ (V:A.G) (D:Diagram g (Subobject V)) (D':Diagram g' (Subobject V)),
   D.S≤D'.S:=by
 obtain ⟨c,hc⟩:=smaller T d.H_pos d'.H_pos n width
 obtain ⟨D,h⟩:=make T cheap d d'.H_pos c
 obtain ⟨D',h'⟩:=make T cheap d' d'.H_pos (base T d'.H_pos)
 refine ⟨_,D,D', ?_⟩
 rw [h,h',src]
 exact fun y ↦ hc _ (d'.regular_P y).nonneg
end BSD.P7.Rank
namespace BSD.P7.Rank
open SharedCat P2 H Filter Plan
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
private lemma cheap_exists : ∃ C,Cheap T C:=by
 obtain ⟨p,hp,nu, -, one, -⟩:=Seam.exists_null_plateau (1/2)
 refine ⟨max 1 (max p.mu p.nu),le_max_left .., p.toProfile,hp,one,
  le_max_of_le_right (le_max_left ..),le_max_of_le_right (le_max_right ..), ?_⟩
 intro r w hr hw
 have nn:0≤r•p:=smul_nonneg hr hp
 have e:=Seam.energy_eq_zero.mpr (Seam.smul_mem_nulls r nu)
 exact ⟨T.rational_kernel_seam nn w,T.null_H1 nn e hw le_rfl⟩
lemma conclusion:NoGraph:=by
 obtain ⟨A,_,_,_,T,_,_,_⟩:=tape_reference default (fun _:Unit ↦ Pencil.line)
  (fun _ ↦ Pencil.line_isGeom.fit) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
 obtain ⟨C,cheap⟩:=cheap_exists T
 refine ⟨C,cheap.1,fun p ↦ ?_⟩
 filter_upwards [incompatibility.{0} p] with n inc
 intro Y Z Z' _ _ _ s g g' near far d d' copies width src
 obtain ⟨_,D,D',hle⟩:=both T cheap d d' copies width src
 exact inc near far (H.Good.deck A) D D' hle
end BSD.P7.Rank
end CurveBSD
end
end
namespace CurveBSD.BSD.P7
lemma noGraph:NoGraph:=by
 exact Rank.conclusion
end CurveBSD.BSD.P7
