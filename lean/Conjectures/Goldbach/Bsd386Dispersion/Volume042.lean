import Conjectures.Goldbach.Bsd386Dispersion.Volume037
import Conjectures.Goldbach.Bsd386Dispersion.Volume038
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.ModuleTopology
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.Flat.Capacity
open BSD.H
variable {P Q K L M:Type}
open Set Filter Filter Topology
open scoped RealInnerProductSpace Classical
variable {n:ℕ}
variable [Field K]
section Model
variable {ι X:Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
 [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [DecidableEq X]
lemma width_bound (F:TF P K) (s:Finset Q) (x y:Q → P):
  dist (F.width (s.image x)) (F.width (s.image y)) ≤
   ∑ q∈s,F.dist (x q) (y q):=by
 have h:=F.width_image_le s y x
 simp_rw [F.dist_comm (y _)] at h
 rw [Real.dist_eq,abs_sub_le_iff]
 constructor <;> linarith only [h,F.width_image_le s x y]
variable [AddCommGroup P] [Module ℝ P] [Infinite K]
lemma width_model {F:TF P K} (ht:F.Triv) (v:P →ₗ[ℝ] X)
  (hd : ∀ a b,F.dist a b=dist (v a) (v b)) (s:Finset P):
  F.width s=gwidth (s.image v):=by
 let S:=LinearMap.range v
 let u:P → S:=v.rangeRestrict
 have hu:Function.Surjective u:=v.surjective_rangeRestrict
 choose j hj using hu
 have he : ∀ a b,F.dist a b=dist (u a) (u b):=hd
 have hreal:(F.pull j).Realizes:=by
  intro a b
  rw [F.pull_dist,he,hj,hj]
 have hh:=(F.pull j).width_eq hreal (TF.large_of_triv ((F.pull_triv j).mpr ht)) (s.image u)
 rw [F.pull_width, ← Frequency.gwidth_image_impl _ S.subtypeₗᵢ,
  Finset.image_image,Finset.image_image] at hh
 refine Eq.trans ?_ hh
 have hb:=width_bound F s id (j∘u)
 simpa [he,hj] using hb
lemma width_model_limit (l:Filter ι) (F:ι → TF P K) (ht : ∀ i,(F i).Triv)
  (v:P →ₗ[ℝ] X) (hd : ∀ a b,
   Tendsto (fun i => (F i).dist a b) l (𝓝 (dist (v a) (v b)))) (s:Finset P):
  Tendsto (fun i => (F i).width s) l (𝓝 (gwidth (s.image v))):=by
 rw [tendsto_iff_ultrafilter]
 intro u hu
 obtain ⟨G,hG⟩:=TF.ultralimit u F (fun x => ⟨LogVal.trivial K x,
   Eventually.of_forall fun i => by rw [ht]⟩)
  (fun a b => ⟨dist (v a) (v b)+1,((hd a b).mono_left hu).eventually_le_const
   (by simp)⟩)
 have ht':G.Triv:=TF.isClosed_triv.mem_of_tendsto hG (Eventually.of_forall ht)
 have hd' a b:G.dist a b=dist (v a) (v b):=
  tendsto_nhds_unique (((TF.continuous_dist a b).tendsto G).comp hG)
   ((hd a b).mono_left hu)
 rw [← width_model ht' v hd']
 exact ((TF.continuous_width s).tendsto G).comp hG
end Model
abbrev Scale:=ℝ×ℝ
def zoom:Filter Scale:=atTop.curry (𝓝[>] 0)
instance:zoom.NeBot:=by
 refine ⟨fun h => ?_⟩
 have : ∀ᶠ _ in zoom,False:=by rw [h]; simp
 exact (eventually_curry_iff.mp this).exists.choose_spec.exists.choose_spec
lemma zoom_tendsto {α:Type} {f:Scale → α} {l:Filter α}
  (h : ∀ᶠ t in atTop,Tendsto (fun r => f (t,r)) (𝓝[>] 0) l):
  Tendsto f zoom l:=Tendsto.curry (f:=fun t r => f (t,r)) h
lemma zoom_pos : ∀ᶠ k in zoom,0<k.2:=
 eventually_curry_iff.mpr (Eventually.of_forall fun _ => Motion.small_pos)
def zoomTF (F:TF P K) (k:Scale):TF P K:=
 if h:0<k.2 then F.scale _ (inv_pos.mpr h) else F
lemma zoom_triv {F:TF P K} (ht:F.Triv) (k):(zoomTF F k).Triv:=by
 rw [zoomTF]; split
 · exact ht.scale ..
 · exact ht
lemma zoom_width (F:TF P K) {k:Scale} (hk:0<k.2) (s):
  (zoomTF F k).width s=F.width s/k.2:=by
 simp [zoomTF,hk,div_eq_inv_mul]
open CAT
variable [MetricSpace P] {F:TF P K}
lemma zoom_dist (hr:F.Realizes) {k:Scale} (hk:0<k.2) (x y):
  (zoomTF F k).dist x y=dist x y/k.2:=by
 simp [zoomTF,hk,div_eq_inv_mul,hr x y]
namespace Motion
variable (m:Motion P n)
def plane:E n×ℝ →ₗ[ℝ] D n where
 toFun p:=m.pose p.1 p.2
 map_add' p q:=by simp [pose,add_smul]; abel
 map_smul' t p:=by simp [pose,smul_add,smul_smul]
variable [CAT0 P]
def chart (k:Scale) (p:E n×ℝ):P:=
 m.send k.2 p.1 (k.1+p.2)
lemma chart_dist (hr:F.Realizes) (p q):
  Tendsto (fun k => (zoomTF F k).dist (m.chart k p) (m.chart k q))
   zoom (𝓝 (dist (m.plane p) (m.plane q))):=by
 refine Tendsto.congr' (f₁:=fun k => dist (m.chart k p) (m.chart k q)/k.2)
  (zoom_pos.mono fun k hk => (zoom_dist hr hk ..).symm) ?_
 apply zoom_tendsto
 filter_upwards [eventually_ge_atTop (-p.2),eventually_ge_atTop (-q.2)] with t hp hq
 have e (x:E n×ℝ):m.pose x.1 (t+x.2)=m.plane x+t•m.v:=by
  simp [pose,plane,add_smul]; abel
 have h:=m.send_dist p.1 q.1 (s:=t+p.2) (t:=t+q.2) (by linarith) (by linarith)
 rw [e,e,dist_add_right] at h
 exact h
def Near (p:E n×ℝ) (x:Scale → P):Prop:=
 Tendsto (fun k => dist (m.chart k p) (x k)/k.2) zoom (𝓝 0)
lemma near_before:
  m.Near (0,-1) (fun k => mix ((k.1-1)*k.2) (m.f 0) m.y):=by
 simp [Near,chart,send,base,sub_eq_add_neg]
lemma near_chord (w:E n) (Y:P) {R:ℝ} (hR:0≤R):
  m.Near (R•w,0) (fun k => mix (R*k.2)
   (mix (k.1*k.2) (m.f 0) m.y) (mix (k.1*k.2) (m.f w) Y)):=by
 refine zoom_tendsto ?_
 filter_upwards [eventually_ge_atTop 0] with t ht
 simpa [chart,chord,send,base] using m.chord_close w Y hR ht
variable [Infinite K] (ht:F.Triv) (hr:F.Realizes)
include ht hr
lemma chart_width (s:Finset (E n×ℝ)):
  Tendsto (fun k => (zoomTF F k).width (s.image (m.chart k)))
   zoom (𝓝 (gwidth (s.image m.plane))):=by
 simp_rw [← TF.pull_width]
 refine width_model_limit zoom (fun k => (zoomTF F k).pull (m.chart k))
  (fun k => (TF.pull_triv ..).mpr (zoom_triv ht k)) m.plane ?_ s
 simp_rw [TF.pull_dist]
 exact m.chart_dist hr
lemma near_width (s:Finset Q) (p:Q → E n×ℝ) (x:Scale → Q → P)
  (h : ∀ j,m.Near (p j) (fun k => x k j)):
  Tendsto (fun k => F.width (s.image (x k))/k.2) zoom
   (𝓝 (gwidth (s.image (m.plane∘p)))):=by
 have hw:=m.chart_width ht hr (s.image p)
 simp_rw [Finset.image_image] at hw
 refine hw.congr_dist ?_
 have hsum:Tendsto (fun k => ∑ j∈s,dist (m.chart k (p j)) (x k j)/k.2)
   zoom (𝓝 0):=by simpa using tendsto_finsetSum s (fun j _ => h j)
 refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hsum
 filter_upwards [zoom_pos] with k hk
 rw [← zoom_width _ hk]
 exact (width_bound ..).trans (Finset.sum_le_sum fun j _ => (zoom_dist hr hk ..).le)
lemma near_increment (i:Corner n) (R:ℝ)
  (x:Scale → Corner n → P) (y:Scale → P)
  (hx : ∀ j,m.Near (R•(vertex j-vertex i),0) (fun k => x k j))
  (hy:m.Near (0,-1) y):
  Tendsto (fun k => (F.width (insert (y k) (Finset.univ.image (x k))) -
   F.width (Finset.univ.image (x k)))/k.2) zoom
   (𝓝 (gain i (-m.v) R)):=by
 let p (j:Corner n):E n×ℝ:=(R•(vertex j-vertex i),0)
 have he:Finset.univ.image (m.plane∘p)=patch i R:=by
  simp [plane,pose,Function.comp_def,p,patch]
 have h0:=m.near_width ht hr Finset.univ p x hx
 rw [he] at h0
 have h1:=m.near_width ht hr (insert none (Finset.univ.image some))
  (fun j => j.elim (0,-1) p) (fun k j => j.elim (y k) (x k))
  (by rintro (_|j); exact hy; exact hx _)
 simp_rw [Finset.image_insert,Finset.image_image] at h1
 change Tendsto (fun k => F.width (insert (y k) (Finset.univ.image (x k)))/k.2) zoom
  (𝓝 (gwidth (insert (m.plane (0,-1)) (Finset.univ.image (m.plane∘p))))) at h1
 rw [he,show m.plane (0,-1) = -m.v from by simp [plane,pose]] at h1
 simp_rw [sub_div]
 exact h1.sub h0
end CurveBSD.BSD.Flat.Capacity.Motion
end
section
open CurveBSD Filter
namespace CurveBSD.BSD.Flat.Capacity
open CurveBSD
open BSD.H
variable {P Q K L M:Type}
open Set Filter Filter Topology
open scoped RealInnerProductSpace Classical
variable {n:ℕ}
open CAT MeasureTheory
variable [Field K] [Infinite K] [MetricSpace P] [CAT0 P] {F:TF P K}
 [Fintype Q]
def w (G:TF P K) (x:Q → P):=G.width (Finset.univ.image x)
def contracted (y:Q → P) (r:ℝ) (i:Q):=
 Finset.univ.image (fun j => mix r (y i) (y j))
variable (ht:F.Triv) (hr:F.Realizes)
include hr
omit [Infinite K] in
lemma no_gain {y:Q → P} {s:Finset P} (hs : ∀ j,y j∈s) (i)
  {r:ℝ} (h:r∈Icc 0 1):
  F.width (s∪contracted y r i)≤F.width s:=by
 let t:Finset (P⊕Q):=(s.image Sum.inl)∪(Finset.univ.image Sum.inr)
 let ad (f:Q → P):P⊕Q → P:=Sum.elim id f
 have he (f):t.image (ad f)=s∪Finset.univ.image f:=by
  simp [t,ad,Finset.image_union,Finset.image_image,Function.comp_def]
 have h0:=F.width_convex t (x:=ad (fun _ => y i)) (y:=ad y)
  (z:=ad (fun j => mix r (y i) (y j))) h (by
   rintro (x | j)
   · exact F.between_self ..
   · exact (hr.between_iff ..).mpr (isMix_mix h ..))
 have hu (f:Q → P) (hf : ∀ j,f j∈s):s∪Finset.univ.image f=s:=
  Finset.union_eq_left.mpr (Finset.image_subset_iff.mpr (fun j _ => hf j))
 rw [he,he,he,hu _ hs,hu (fun _ => y i) (fun _ => hs i)] at h0
 exact h0.trans_eq (by ring)
include ht
lemma marginal (y:Q → P) (s:Finset P) (hs : ∀ j,y j∈s) (i) (x)
  {r:ℝ} (h:r∈Icc 0 1):
  F.width (insert x s)-F.width s ≤
   F.width (insert x (contracted y r i))-F.width (contracted y r i):=by
 let c:=contracted y r i
 have hsub:c⊆insert x c∩(s∪c):=
  Finset.subset_inter (Finset.subset_insert ..) Finset.subset_union_right
 have hne:c.Nonempty:=Finset.image_nonempty.mpr ⟨i,Finset.mem_univ _⟩
 have hmono:insert x s⊆insert x c∪(s∪c):=by
  simp only [Finset.insert_subset_iff,Finset.mem_union,Finset.mem_insert]
  exact ⟨.inl (.inl trivial),Finset.subset_union_left.trans Finset.subset_union_right⟩
 change _≤F.width (insert x c)-_
 have he:F.width (s∪c)≤F.width s:=no_gain hr hs i h
 linarith only [F.width_submod (TF.large_of_triv ht) _ _ (hne.mono hsub),
  F.width_mono hsub,F.width_mono hmono,he]
def step (G:TF P K) (x y:Q → P) (r:ℝ) (i):=
 G.width (insert (x i) (contracted y r i))-G.width (contracted y r i)
lemma steps (x y:Q → P) {r:ℝ} (h:r∈Icc 0 1):
  w F x-w F y ≤ ∑ i,step F x y r i:=by
 let add (s:Finset Q):=s.image x∪Finset.univ.image y
 have hsum (s:Finset Q):
   F.width (add s)-w F y ≤ ∑ i∈s,step F x y r i:=by
  induction s using Finset.induction with
  | empty => simp [add,w]
  | @insert i s hi ih =>
    have hm : F.width (insert (x i) (add s)) - F.width (add s) ≤ step F x y r i :=
     marginal ht hr y (add s) (fun j => Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i _ h
    rw [Finset.sum_insert hi,show add (insert i s)=insert (x i) (add s) by simp [add]]
    linarith only [ih,hm]
 exact (sub_le_sub_right (F.width_mono Finset.subset_union_left) _).trans (hsum _)
def before (x y:Q → P) (k:Scale) (i:Q):=mix ((k.1-1)*k.2) (x i) (y i)
def after (x y:Q → P) (k:Scale) (i:Q):=mix (k.1*k.2) (x i) (y i)
def cost (G:TF P K) (x y:Q → P) (R:ℝ) (i) (k:Scale):=
 step G (before x y k) (after x y k) (R*k.2) i/k.2
lemma loss_rate (x y:Q → P) {R:ℝ} (hR:0≤R) (c:Q → ℝ)
  (hc : ∀ i,Tendsto (cost F x y R i) zoom (𝓝 (c i))):
  w F x-w F y ≤ ∑ i,c i:=by
 have ht0:Tendsto (fun k:Scale => (k.1-1)*k.2) zoom (𝓝 0):=by
  refine zoom_tendsto (Eventually.of_forall fun t => ?_)
  simpa using (Motion.tend_zero.const_mul (t-1))
 have hw:Tendsto (fun k => w F (before x y k)) zoom (𝓝 (w F x)):=by
  simp_rw [w, ← TF.pull_width]
  refine ((TF.continuous_width _).tendsto _).comp
   ((hr.continuous_pull.tendsto x).comp (tendsto_pi_nhds.mpr fun i => ?_))
  simpa [before] using ht0.catMix (tendsto_const_nhds (x:=x i)) (tendsto_const_nhds (x:=y i))
 have hlow:=(hw.sub_const (w F y)).div (ht0.const_sub 1) (by simp)
 rw [sub_zero,div_one] at hlow
 refine le_of_tendsto_of_tendsto hlow (tendsto_finsetSum _ (fun i _ => hc i)) ?_
 apply eventually_curry_iff.mpr
 filter_upwards [eventually_ge_atTop 1] with t ht'
 filter_upwards [Motion.small_pos,Motion.small_time hR,
  Motion.small_time (zero_le_one.trans ht')] with h hh hRh ht1
 have hd:h≤1-(t-1)*h:=by linarith only [ht1.2]
 have hd':=hh.trans_le hd
 have hb:(t-1)*h∈Icc (0:ℝ) 1:=
  ⟨mul_nonneg (sub_nonneg.mpr ht') hh.le,by linarith only [hd']⟩
 let r:=h/(1-(t-1)*h)
 have hrr:r∈Icc (0:ℝ) 1:=⟨div_nonneg hh.le hd'.le,(div_le_one hd').mpr hd⟩
 let p:=before x y (t,h)
 let q:=after x y (t,h)
 have hm (i):mix r (p i) (y i)=q i:=by
  have he:=mix_mix hb (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
   hrr (x i) (y i)
  rw [mix_one,show (1-r)*((t-1)*h)+r*1=t*h by
   have hdiv:r*(1-(t-1)*h)=h:=div_mul_cancel₀ _ hd'.ne'
   linear_combination hdiv] at he
  exact he
 have hw':w F q≤(1-r)*w F p+r*w F y:=F.width_convex Finset.univ hrr
  (fun i => (hr.between_iff ..).mpr (hm i ▸ isMix_mix hrr ..))
 change (w F p-w F y)/(1-(t-1)*h) ≤ ∑ i,step F p q (R*h) i/h
 rw [← Finset.sum_div,le_div_iff₀ hh]
 refine le_trans ?_ (steps ht hr p q hRh)
 unfold r at hw'
 linear_combination hw'
lemma loss_regular (hn:0<n) (x y:Corner n → P) (m:Corner n → Motion P n)
  (hx : ∀ i j,(m i).f (vertex j-vertex i)=x j)
  (hy : ∀ i,(m i).y=y i):
  Fintype.card (Corner n)*(w F x-w F y) ≤
   2*Real.sqrt (n+1) * ∑ i,dist (x i) (y i):=by
 have hx0 (i):(m i).f 0=x i:=by simpa using hx i i
 have hg (R:ℝ) (hR:0≤R):w F x-w F y ≤ ∑ i,gain i (-(m i).v) R:=by
  apply loss_rate ht hr x y hR
  intro i
  refine (m i).near_increment ht hr i R
   (fun k j => mix (R*k.2) (after x y k i) (after x y k j))
   (fun k => before x y k i) (fun j => ?_) ?_
  · simpa [hx0,hx,hy,after] using (m i).near_chord (vertex j-vertex i) (y j) hR
  · simpa [hx0,hy,before] using (m i).near_before
 choose f hf hb using fun i => gain_limit hn i (-(m i).v)
 choose b hb hb' using hb
 rw [Finset.mul_sum]
 refine le_trans (ge_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => hb i)) ?_)
  (Finset.sum_le_sum (fun i _ => ?_))
 · filter_upwards [eventually_ge_atTop 0] with R hR
   refine (mul_le_mul_of_nonneg_left (hg R hR) (by positivity)).trans ?_
   rw [Finset.mul_sum]
   exact Finset.sum_le_sum fun i _ => hf i R
 · simpa [Motion.vnorm,hx0,hy] using hb' i
lemma loss (hn:0<n) {u:E n → P} (hu:Isometry u) (y:Corner n → P):
  Fintype.card (Corner n)*(2*Real.sqrt n-w F y) ≤
   2*Real.sqrt (n+1) * ∑ i,dist (u (vertex i)) (y i):=by
 have hw (z:E n):w F (fun i => u (z+vertex i))=2*Real.sqrt n:=by
  have hu':(F.pull u).Realizes:=by
   intro a b; rw [F.pull_dist,hr _ _,hu.dist_eq]
  rw [← width_cube hn z, ← (F.pull u).width_eq hu'
   (TF.large_of_triv ((F.pull_triv _).mpr ht)),TF.pull_width,Finset.image_image]
  rfl
 let prop (z:E n):=Fintype.card (Corner n)*(2*Real.sqrt n-w F y) ≤
  2*Real.sqrt (n+1) * ∑ i,dist (u (z+vertex i)) (y i)
 have hp:IsClosed {z | prop z}:=by
  have:=hu.continuous
  exact isClosed_le continuous_const (by fun_prop)
 have hm : ∀ᵐ z:E n,prop z:=by
  filter_upwards [ae_all_iff.mpr fun i => Motion.ae_motion
   (hu.comp (isometry_add_right (vertex i))) (y i)] with z hz
  choose m hx hy using hz
  unfold prop
  rw [← hw z]
  apply loss_regular ht hr hn _ _ m _ hy
  intro i j
  simp [hx,add_assoc]
 have h0:=Measure.dense_of_ae hm 0
 rw [hp.closure_eq] at h0
 simpa [prop] using (show prop 0 from h0)
end CurveBSD.BSD.Flat.Capacity
end
section
open Filter
namespace CurveBSD.BSD.Flat.Capacity
open BSD.H
variable {P Q K L M:Type}
open Set Filter Filter Topology
open scoped RealInnerProductSpace Classical
variable {n:ℕ}
variable [Field K]
section
variable {C J U:Type} [Finite C] [Finite J] [Nonempty C] [Nonempty J] [Fintype U]
lemma resource_extension [MetricSpace Q] {F:TF Q K} (ht:F.Triv) (hr:F.Realizes)
  (o:Q) (u:U → Q) (r:ℝ) (hC:0<Real.log (Nat.card C))
  (bound : ∀ k:ℕ,0<k → ∀ v:U → (Fin k → C) → (Fin k → J) → K,
   F (tensor o u v) ≤ ↑((k:ℝ)*r)):
  ∃ G:TF (Q⊕U) K,G (resource K o u C J) ≤ ↑r∧G.Triv ∧
   ∀ p q,G.dist (.inl p) (.inl q)=dist p q:=by
 let R:=resource K o u C J
 have fin (s:Finset Q) : ∃ G:TF (Q⊕U) K,G R ≤ ↑r∧G.Triv ∧
   ∀ p∈s, ∀ q∈s,G.dist (.inl p) (.inl q)=dist p q:=by
  obtain ⟨G,hG,hb⟩:=Envelope.resource_le (F.pull (fun p:s => p.1))
   (fun p => .inl p.1) R r (fun X Y k h => safe ht o u r bound _ _ k
    (by simpa only [Ten.push_push] using h))
  refine ⟨G,hb,?_, ?_⟩
  · exact (G.pull_triv (fun p:s => Sum.inl p.1)).mp
     (by rw [hG]; exact (F.pull_triv _).mpr ht)
  · intro p hp q hq
    simpa [hr p q] using congrArg (fun H:TF s K => H.dist ⟨p,hp⟩ ⟨q,hq⟩) hG
 choose g hb hv he using fin
 let z:=Ultrafilter.of (atTop:Filter (Finset Q))
 have hd (p q) : ∀ᶠ s in (z:Filter _),(g s).dist (.inl p) (.inl q)=dist p q:=
  ((eventually_ge_atTop ({p,q}:Finset Q)).mono
   (fun s h => he s p (h (by simp)) q (h (by simp)))).filter_mono (Ultrafilter.of_le _)
 have hbd (x) : ∃ a, ∀ᶠ s in (z:Filter _),(g s).dist (.inl o) x≤a:=by
  cases x with
  | inl p => exact ⟨_,(hd o p).mono (fun _ h => h.le)⟩
  | inr i =>
    refine ⟨r/Real.log (Nat.card C),Eventually.of_forall fun s => ?_⟩
    have h:=hb s
    unfold R at h
    rw [resource_price,WithBot.coe_le_coe] at h
    refine le_trans ((g s).dist_le_width (s:=hubSet U o) (by simp [hubSet]) (by simp [hubSet]))
     ((le_div_iff₀ hC).mpr (le_trans (le_add_of_nonneg_right ?_) h))
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => (g s).dist_nonneg ..))
     (log_card_nonneg _)
 obtain ⟨G,hG⟩:=TF.ultralimit z g
  (fun x => ⟨LogVal.trivial K x,Eventually.of_forall (fun s => by rw [hv])⟩)
  (fun x y => by
   obtain ⟨a,ha⟩:=hbd x
   obtain ⟨b,hb⟩:=hbd y
   refine ⟨a+b, ?_⟩
   filter_upwards [ha,hb] with s hs ht
   rw [(g s).dist_comm] at hs
   exact ((g s).dist_triangle ..).trans (add_le_add hs ht))
 exact ⟨G,le_of_tendsto' (TF.tendsto_iff.mp hG R) hb,
  TF.isClosed_triv.mem_of_tendsto hG (Eventually.of_forall hv),
  fun p q => tendsto_nhds_unique (((TF.continuous_dist ..).tendsto _).comp hG)
   (tendsto_const_nhds.congr' (EventuallyEq.symm (hd p q)))⟩
lemma lower_bound [Infinite K] (hn:0<n) {F:TF (E n) K}
  (ht:F.Triv) (hr:F.Realizes) (r:ℝ) (hC:0<Real.log (Nat.card C))
  (hratio:2*Real.sqrt (n+1)*Real.log (Nat.card C) ≤
   Fintype.card (Corner n)*Real.log (Nat.card J))
  (bound : ∀ k:ℕ,0<k → ∀ v:Corner n → (Fin k → C) → (Fin k → J) → K,
   F (tensor 0 vertex v) ≤ ↑((k:ℝ)*r)):
  2*Real.sqrt n*Real.log (Nat.card C)≤r:=by
 obtain ⟨G,hG,hgt,e⟩:=resource_extension ht hr 0 vertex r hC bound
 obtain ⟨X,_,_,_,H,j,-,hhr,rfl⟩:=ClassTF.Midpoint.extend (ClassTF.all_midpoint K) (F:=G) trivial
 let u:=j∘Sum.inl
 let y:=j∘Sum.inr
 unfold TF.Realizes at hhr
 have hu:Isometry u:=
  Isometry.of_dist_eq fun p q => by simpa [u,hhr] using e p q
 have hl:=loss ((H.pull_triv j).mp hgt) hhr hn hu y
 rw [resource_price,WithBot.coe_le_coe,H.pull_width] at hG
 simp_rw [TF.pull_dist,hhr] at hG
 have hw:w H y≤H.width ((hubSet _ 0).image j):=by
  apply H.width_mono
  intro x hx
  obtain ⟨i,-,rfl⟩:=Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨.inr i,by simp [hubSet],rfl⟩
 refine le_trans ?_ hG
 have hN:(0:ℝ)<Fintype.card (Corner n):=by positivity
 apply (mul_le_mul_iff_right₀ hN).mp
 dsimp [u,y] at hl hw
 linarith only [mul_le_mul_of_nonneg_right hl hC.le,
  mul_le_mul_of_nonneg_right hw (mul_nonneg hN.le hC.le),
  mul_le_mul_of_nonneg_right hratio
   (show 0 ≤ ∑ i,dist (j (.inl (vertex i))) (j (.inr i)) from by positivity)]
end
lemma slow (N:ℝ) {ε:ℝ} (he:0<ε):
  ∃ d:ℕ,0<d ∧ ∀ L:ℕ,d≤L → N*Real.log (1+L)≤ε*L:=by
 have ha:Tendsto (fun L:ℕ => (1:ℝ)+L) atTop atTop:=
  tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
 have h:=((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ha).const_mul N)
  |>.eventually_le_const (by simpa using half_pos he:N*0<ε/2)
 obtain ⟨d,hd⟩:=eventually_atTop.mp h
 refine ⟨d+1,by omega,fun L hL => ?_⟩
 have h1:(1:ℝ)≤L:=by exact_mod_cast (show 1≤L by omega)
 have hv:N*(Real.log (1+L)/(1+L))≤ε/2:=hd L (by omega)
 rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hv
 nlinarith
lemma log_fin (m:ℕ):
  Real.log (Nat.card (Fin (2^m)))=m*Real.log 2:=by simp [Real.log_pow]
lemma capacity (ε:ℝ) (hε:0<ε):
  ∃ n:ℕ,0<n ∧ ∀ (K:Type) [Field K] [Infinite K]
   (F:TF (EuclideanSpace ℝ (Fin n)) K),F.Triv → F.Realizes → Nonempty (Capacity F ε):=by
 obtain ⟨m,hm⟩:=exists_nat_gt (3/ε)
 have mp : 0 < m := by exact_mod_cast (lt_trans (by positivity) hm : (0:ℝ) < m)
 rw [div_lt_iff₀ hε] at hm
 let n:=m^2
 have hn:0<n:=pow_pos mp _
 refine ⟨n,hn,?_⟩
 intro K _ _ F ht hr
 let N:=Fintype.card (Corner n)
 have hp:0<N:=Fintype.card_pos
 obtain ⟨d,hd,hd'⟩:=slow N hε
 let c:=N*d
 let j:=(2*m+2)*d
 let b:=(2*m+3)*d
 let C:=Fin (2^c)
 let J:=Fin (2^j)
 let r:=(1-ε)*N*b*Real.log 2
 have hc:Real.log (Nat.card C)=N*d*Real.log 2:=(log_fin c).trans (by simp [c])
 have hC:0<Real.log (Nat.card C):=hc.symm ▸ (by positivity)
 have hratio:2*Real.sqrt (n+1)*Real.log (Nat.card C) ≤
   N*Real.log (Nat.card J):=by
  have he:Real.sqrt (n+1)≤(m:ℝ)+1:=by
   rw [Real.sqrt_le_iff]
   dsimp [n]
   push_cast
   constructor
   · positivity
   · nlinarith
  refine (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left he (by norm_num)) hC.le).trans_eq ?_
  rw [hc,show Real.log (Nat.card J)=_ from log_fin j]
  unfold j
  push_cast
  ring
 have hsmall:r<2*Real.sqrt n*Real.log (Nat.card C):=by
  have hh:(1-ε)*(2*(m:ℝ)+3)<2*m:=by linarith
  rw [hc]
  dsimp [n,r,b]
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hh (show (0:ℝ)<N*d*Real.log 2 by positivity)]
 have : ¬(∀ k:ℕ,0<k → ∀ v:Corner n → (Fin k → C) → (Fin k → J) → K,
   F (tensor 0 vertex v) ≤ ↑((k:ℝ)*r)):=
  fun h => hsmall.not_ge (lower_bound hn ht hr r hC hratio h)
 push Not at this
 obtain ⟨k,hk,v,hv⟩:=this
 have hL:d≤b*k:=
  (Nat.le_mul_of_pos_left d (show 0<2*m+3 by omega)).trans (Nat.le_mul_of_pos_right b hk)
 refine ⟨{
  U:=Corner n,C:=Fin k → C,J:=Fin k → J,L:=b*k,
  u:=vertex,v:=v,norm:=vertex_norm hn,L_pos:=hd.trans_le hL,
  logL:=by rw [Nat.card_eq_fintype_card]; exact hd' _ hL
  logC := ?_,cardJ := ?_,high := ?_
 }⟩
 · rw [Nat.card_fun,Nat.card_fin k,Nat.cast_pow,Real.log_pow,hc,
    show Nat.card (Corner n)=N from Nat.card_eq_fintype_card]
   have hh:Real.log 2≤ε*(2*(m:ℝ)+3):=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
   unfold b
   push_cast
   linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤k*N*d by positivity)]
 · unfold J
   rw [Nat.card_fun,Nat.card_fin,Nat.card_fin, ← pow_mul, ← pow_succ']
   apply Nat.pow_le_pow_right (by decide)
   change j*k<b*k
   exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) hd) hk
 · refine le_trans (WithBot.coe_le_coe.mpr (le_of_eq ?_)) hv.le
   rw [Nat.card_eq_fintype_card]
   unfold r N
   push_cast
   ring
end CurveBSD.BSD.Flat.Capacity
end
namespace CurveBSD.BSD.Flat
open BSD.H
variable {P Q K L M:Type}
lemma capacity (ε:ℝ) (hε:0<ε):
  ∃ n:ℕ,0<n ∧ ∀ (K:Type) [Field K] [Infinite K]
   (F:TF (EuclideanSpace ℝ (Fin n)) K),F.Triv → F.Realizes → Nonempty (Capacity F ε):=by
 exact Capacity.capacity ε hε
end CurveBSD.BSD.Flat
section
open Filter
namespace CurveBSD.BSD.H
open Flat
open scoped Classical
variable {E P K I Λ D:Type} [Finite Λ]
private lemma factorFace [Field K] (p:TF P K) (C:Factor P K Λ)
  {L:Layout P I} {a b:Λ → I → K}
  (d:I → ℤ) (hd:L.fmt.ASep d)
  (ha : ∀ l i,a l i≠0 → d i≤0)
  (hb : ∀ l i,b l i=if d i=0 then a l i else 0):
  (C*Factor.of L b).price p≤(C*Factor.of L a).price p:=by
 induction C using Factor.induction with
 | of J M c =>
   rw [Factor.of_mul,Factor.of_mul,Factor.price_of,Factor.price_of]
   let e:J×I → ℤ:=fun x => d x.2
   let A:J×I → K:=fun x => ∑ᶠ l,c l x.1*a l x.2
   have face:(fun x:J×I => ∑ᶠ l,c l x.1*b l x.2) =
     {x | e x=0}.indicator A:=by
    funext x
    by_cases h:d x.2=0 <;> simp [hb,h,e,A]
   rw [face]
   apply p.price_face _ A e 0 hd.snd
   intro x hx
   by_contra h
   have z (l:Λ):a l x.2=0:=not_ne_iff.mp (mt (ha l _) h)
   exact hx (by simp [A,z])
private lemma finsum_into {J:Type} [AddCommMonoid K] {a:I → K} {b:J → K}
  (f:I → J) (hi:Function.Injective f) (h : ∀ i,b (f i)=a i)
  (hz : ∀ j∉Set.range f,b j=0):
  ∑ᶠ i,a i = ∑ᶠ j,b j:=by
 rw [← finsum_emb_domain' hi a]
 apply finsum_congr
 intro j
 split_ifs with hj
 · rw [← h,Classical.choose_spec hj]
 · exact (hz j hj).symm
namespace Keypad
variable [NormedField K] [Fintype D]
variable (k:Keypad D K) (z:Λ → D)
private def board (x y:P) (t h c:ℝ):Layout P (ℕ×ℕ):=
 (Layout.leg x (fun n:ℕ => -h/t*n)).prod (Layout.leg y (fun n:ℕ => -c/t*n))
private def sheet (D:Type) (x y:P) (t h c:ℝ):Layout P (D×ℕ×ℕ):=
 (Layout.leg x 0).prod (board x y t h c)
private def buttons (x:Λ → K) (l:Λ) (i:ℕ×ℕ):K:=
 moment (x l) i.1 i.2
private def tiles (l:Λ) (j:D×ℕ×ℕ):K:=
 k.read j.1 j.2.1 (z l) j.2.2
private def kernel (i:ℕ×ℕ) (j:D×ℕ×ℕ):K:=
 (k.stair j.1 j.2.1).coeff i.1*(if i.2=j.2.2 then 1 else 0)
private lemma sep_kernel (x y:P) (t h h' c:ℝ):
  ((board x y t h c).fmt.prod (sheet D x y t h' c).fmt).Sep
   (fun r => k.kernel r.1 r.2):=by
 unfold kernel
 apply Format.Sep.mul
 · apply Format.Local.sep (p:=x)
   intro r s e
   simp only [e.1.1 rfl,e.2.1 rfl,e.2.2.1 rfl]
 · apply Format.Local.sep (p:=y)
   intro r s e
   simp only [e.1.2 rfl,e.2.2.2 rfl]
private lemma finite_kernel (j:D×ℕ×ℕ):
  (Function.support (fun i => k.kernel i j)).Finite:=by
 apply ((k.stair j.1 j.2.1).support.finite_toSet.prod
  (Set.finite_singleton j.2.2)).subset
 rintro i hi
 change k.kernel i j≠0 at hi
 simp only [kernel,ne_eq,mul_eq_zero,ite_eq_right_iff,one_ne_zero,
  not_or] at hi
 exact ⟨Polynomial.mem_support_iff.mpr hi.1,by simpa using hi.2⟩
omit [Finite Λ] in
private lemma kernel_apply (l:Λ) (j:D×ℕ×ℕ):
  k.tiles z l j = ∑ᶠ i,buttons (k.key∘z) l i*k.kernel i j:=by
 rw [tiles,read_sum]
 apply finsum_into (fun n => (n,j.2.2))
 · exact fun _ _ h => congrArg Prod.fst h
 · simp [kernel,buttons]
 · intro i h
   have dne:i.2≠j.2.2:=fun e => h ⟨i.1,Prod.ext rfl e.symm⟩
   simp [kernel,dne]
private lemma kernel_score [IsUltrametricDist K]
  (x y:P) {p:TF P K} {t h:ℝ} (hp:p.AtTemp t) (ht:0<t)
  (hh:0≤h) (c:ℝ) (i:ℕ×ℕ) (j:D×ℕ×ℕ):
  p.logVal (k.kernel i j) ≤ ↑(Fintype.card D*h/t +
   (board x y t h c).score i -
   (sheet D x y t (Fintype.card D*h) c).score j):=by
 by_cases e:i.2=j.2.2
 · rw [kernel,ite_eq_left e,mul_one]
   by_cases z:(k.stair j.1 j.2.1).coeff i.1=0
   · simp [z]
   apply ((hp.nonpos_iff ht).mpr (k.norm_coeff ..)).trans
   have b:(i.1:ℝ)≤Fintype.card D*((j.2.1:ℝ)+1):=by
    exact_mod_cast (k.coeff_bound _ _ _ z).le
   apply WithBot.coe_le_coe.mpr
   simp only [board,sheet,Layout.prod_score,Layout.leg_score,Pi.zero_apply,e]
   linear_combination (h/t)*b
 · simp [kernel,e]
private lemma face_price (x y:P) (p:TF P K) (C:Factor P K Λ) (t w c:ℝ):
  (C*Factor.record x z *
   Factor.of (board x y t w c) (buttons 0)).price p ≤
   (C*Factor.of (sheet D x y t w c) (k.tiles z)).price p:=by
 rw [mul_assoc,Factor.record_def,Factor.of_mul]
 apply factorFace p C (L:=sheet D x y t w c)
  (fun j => (j.2.1:ℤ) + -(j.2.2:ℤ))
 · apply Format.ASep.add
   · apply Format.Local.asep (p:=x)
     intro i j h
     simp only [h.2.1 rfl]
   · apply Format.Local.asep (p:=y)
     intro i j h
     simp only [h.2.2 rfl]
 · rintro l ⟨a,i,j⟩ hne
   change k.read a i (z l) j≠0 at hne
   change (i:ℤ) + -(j:ℤ)≤0
   by_contra! h
   rw [k.read_le _ _ (by omega),ite_eq_right (by omega)] at hne
   exact hne rfl
 · rintro l ⟨a,i,j⟩
   simp only [buttons,tiles,Pi.zero_apply,moment_zero]
   by_cases e:i=j
   · subst j
     simp [k.read_le _ _ le_rfl,eq_comm]
   · simp [e,show (i:ℤ) + -(j:ℤ)≠0 by omega]
omit [Finite Λ] in
private lemma raw (t:ℝ) (f:E → P) (u:Λ → K) (x y:E) (h c:ℝ):
  (Mask.tent (x,-h) (y,c)).raw t f u =
   Factor.of (board (f x) (f y) t h c) (buttons u):=by
 rw [Mask.raw_tent]
 apply Factor.of_congr rfl
 intro l i
 rw [buttons,moment,add_comm]
variable [IsUltrametricDist K] {t h:ℝ} {p:TF P K}
private lemma raw_price (hp:p.AtTemp t) (ht:0<t)
  (C:Factor P K Λ) (f:E → P) (x y:E) (hh:0≤h) (c:ℝ):
  (C*Factor.record (f x) z *
   (Mask.tent (x,-(Fintype.card D*h)) (y,c)).raw t f 0).price p ≤
   (C*(Mask.tent (x,-h) (y,c)).raw t f (k.key∘z)).price p +
    ↑(Fintype.card D*h/t):=by
 rw [raw,raw]
 apply (k.face_price ..).trans
 refine Factor.price_kernel p C k.kernel (k.sep_kernel _ _ _ _ _ _)
  (k.kernel_score _ _ hp ht hh _) ?_ (k.kernel_apply z)
 intro l j
 exact (k.finite_kernel j).subset (fun _ h => right_ne_zero_of_mul h)
variable [MetricSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
private lemma adjust (a b:EReal) (δ u v:ℝ) (h:a≤b+δ):
  a + ↑(-v)≤b + ↑(-u) + ↑(δ+(u-v)):=by
 apply (add_le_add_left h _).trans_eq
 rw [add_assoc,add_assoc,← EReal.coe_add,← EReal.coe_add]
 congr 2
 ring
lemma recover (hr:p.Realizes) (hp:p.AtTemp t) (ht:0<t)
  (C:Factor P K Λ) {f:E → P} (hf:Isometry f)
  (x y:E) (hh:0≤h) {c:ℝ} (hc:0<c):
  let T:=fun w => Mask.tent (x,-w) (y,c)
  let H:=Fintype.card D*h
  (C*Factor.record (f x) z).price p ≤
   (C*(T h).fac t f (k.key∘z)).price p +
    ↑(H/t+((T h).base t-(T H).base t)):=by
 intro T H
 have good:(T H).Proper:=
  (Mask.tent_proper ..).mpr (Or.inl (by
   change -H<c
   have:0≤H:=by unfold H; positivity
   linarith))
 apply (Mask.le_price_fac hr ht hf good _ 0).trans
 unfold Mask.fac
 rw [← mul_assoc,Factor.price_mul_cash, ← mul_assoc,Factor.price_mul_cash]
 exact adjust _ _ _ _ _ (k.raw_price z hp ht C f x y hh c)
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
private lemma proper (x y:E) (hh:0≤h) {c:ℝ} (hc:0<c):
  (Mask.tent (x,-h) (y,c)).Proper:=
 (Mask.tent_proper ..).mpr (Or.inl (by change -h<c; linarith))
omit [Nontrivial E] in
private lemma baseBound (x y:E) {c:ℝ} (hc:0<c):
  ∃ C:ℝ, ∀ᶠ t in atTop, ∀ h w:ℝ,0≤h → 0≤w →
   (Mask.tent (x,-h) (y,c)).base t-(Mask.tent (x,-w) (y,c)).base t≤w*C:=by
 let s:={q | c≤⟪x,q⟫-⟪y,q⟫}
 let u:E → ℝ:=s.indicator (fun _ => 1)
 have hs:IsClosed s:=isClosed_le continuous_const (by fun_prop)
 have hu:Integrable u Lam:=by
  unfold u
  rw [integrable_indicator_iff hs.measurableSet]
  refine integrableOn_const ?_
  exact Lam_finite (hs.isOpen_compl.mem_nhds (by simpa [s] using hc)) |>.ne
 refine ⟨(∫ q,u q ∂Lam)+1, ?_⟩
 filter_upwards [eventually_gt_atTop (0:ℝ),
  (tendsto_nu hu).eventually (gt_mem_nhds (lt_add_one _))] with t ht bound
 intro h w hh hw
 have ih:=(proper x y hh hc).integrable_beta ht
 have iw:=(proper x y hw hc).integrable_beta ht
 apply le_trans _ (mul_le_mul_of_nonneg_left bound.le hw)
 rw [Mask.base,Mask.base, ← integral_sub ih iw, ← integral_const_mul]
 apply integral_mono (ih.sub iw) ((integrable_nu t hu).const_mul w)
 intro q
 simp only [Pi.sub_apply,Mask.tent_beta,posPart_def,Pair.eval,u,s,
  Set.indicator_apply,Set.mem_ofPred_eq]
 clear * - hh hw hc
 split_ifs <;> simp only [mul_one,mul_zero] <;> grind
lemma recovery (x y:E) {c:ℝ} (hc:0<c):
  ∃ B:ℝ, ∀ᶠ t in atTop, ∀ h:ℝ,0≤h →
   ∀ p:TF P K,p.Realizes → p.AtTemp t →
   ∀ f:E → P,Isometry f →
   ∀ C:Factor P K Λ,(C*Factor.record (f x) z).price p ≤
    (C*(Mask.tent (x,-h) (y,c)).fac t f (k.key∘z)).price p + ↑(B*h):=by
 obtain ⟨B,hb⟩:=baseBound x y hc
 refine ⟨Fintype.card D*(1+B), ?_⟩
 filter_upwards [eventually_ge_atTop (1:ℝ),hb] with t ht bound
 intro h hh p hr hp f hf C
 apply (k.recover z hr hp (zero_lt_one.trans_le ht) C hf x y hh hc).trans
 apply add_le_add_right
 apply EReal.coe_le_coe_iff.mpr
 have hw:0≤Fintype.card D*h:=by positivity
 exact (add_le_add (div_le_self hw ht) (bound _ _ hh hw)).trans_eq (by ring)
end Keypad
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.H.Gates.Token
open Finset Polynomial
variable {R S:Type} [AddCommGroup R] [AddCommGroup S]
def weight (D s j n:ℕ):ℤ:=n.choose j*(D:ℤ)^(s-n)
def jet (D s j:ℕ) (c:ℕ → R):R:=
 ∑ n∈Iic s,weight D s j n•c n
lemma map_jet {F} [FunLike F R S] [AddMonoidHomClass F R S]
  (f:F) (D s j:ℕ) (c:ℕ → R):
  f (jet D s j c)=jet D s j (fun n => f (c n)):=by
 simp only [jet,map_sum,map_zsmul]
lemma jet_congr {c d : ℕ → R} {D s j} (e : ∀ n ≤ s, c n = d n) :
  jet D s j c=jet D s j d:=by
 apply sum_congr rfl
 intro n hn
 rw [e n (mem_Iic.mp hn)]
lemma jet_sum {ι:Type*} (D s j) (A:Finset ι) (c:ι → ℕ → R):
  jet D s j (fun n => ∑ i∈A,c i n) = ∑ i∈A,jet D s j (c i):=by
 simp only [jet,smul_sum]
 rw [sum_comm]
private lemma binom {s n} (hn : n ≤ s) :
  (X+1:ℤ[X])^n = ∑ k∈Iic s,C (n.choose k:ℤ)*X^k:=by
 ext k
 simp only [coeff_X_add_one_pow,finsetSum_coeff,coeff_C_mul_X_pow]
 by_cases e : k ≤ s
 · simp [e]
 · simp [e,Nat.choose_eq_zero_of_lt (show n<k by omega)]
private lemma binom_alt {s n} (hn : n ≤ s) :
  ∑ k∈Iic s,(-1:ℤ)^k*n.choose k=(0:ℤ)^n:=by
 have e:=congrArg (eval (-1)) (binom hn)
 simp only [eval_pow,eval_add,eval_X,eval_one,neg_add_cancel,eval_finsetSum,
  eval_mul,eval_C] at e
 rw [e]
 exact sum_congr rfl fun _ _ => mul_comm _ _
lemma sum_jet (D s:ℕ) (c:ℕ → R):
  ∑ j∈Iic s,((-1:ℤ)^j)•jet D s j c=((D:ℤ)^s)•c 0:=by
 simp only [jet,smul_sum]
 rw [sum_comm]
 simp only [weight,smul_smul, ← sum_smul, ← mul_assoc, ← sum_mul]
 rw [sum_eq_single 0]
 · rw [binom_alt (Nat.zero_le _),pow_zero,one_mul,tsub_zero]
 · intro n hn en
   rw [binom_alt (mem_Iic.mp hn),zero_pow en,zero_mul,zero_smul]
 · simp
def trunc (D s m:ℕ) (c:ℕ → R):=
 ∑ j∈range m,((-1:ℤ)^j)•jet D s j c
lemma trunc_sub (D : ℕ) {s m} (hm : m ≤ s) (c : ℕ → R) :
  trunc D s m c-((D:ℤ)^s)•c 0 =
   - ∑ j∈Icc m s,((-1:ℤ)^j)•jet D s j c:=by
 rw [trunc,← sum_jet]
 have e:Iic s=range m∪Icc m s:=by ext; simp; omega
 rw [e,sum_union]
 · abel
 · rw [disjoint_left]; simp; omega
def box (u:Triple ℕ):=Fintype.piFinset fun i => Iic (u i)
def group (u:Triple ℕ) (n:ℕ):={m∈box u | ∑ i,m i=n}
lemma mem_box {u m:Triple ℕ}:m∈box u ↔ ∀ i,m i≤u i:=by
 simp [box]
lemma mem_group {u m:Triple ℕ} {n}:
  m∈group u n ↔ (∀ i,m i≤u i) ∧ ∑ i,m i=n:=by
 simp [group,mem_box]
@[simp] lemma group_zero (u):group u 0={0}:=by
 ext m
 simp [mem_group,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),funext_iff]
 exact fun h i => by simp [h]
lemma card_group (u) (n):(group u n).card ≤ ∏ i,(u i+1):=by
 refine (card_filter_le ..).trans ?_
 simp [box]
private lemma vandermonde {u n:Triple ℕ} (h : ∀ i,n i≤u i) (j:ℕ):
  ((∑ i,n i).choose j:ℤ) = ∑ k∈group u j, ∏ i,((n i).choose (k i):ℤ):=by
 rw [← coeff_X_add_one_pow, ← prod_pow_eq_pow_sum]
 simp only [fun i => binom (h i)]
 rw [prod_univ_sum,finsetSum_coeff]
 simp only [prod_mul_distrib, ← map_prod,prod_pow_eq_pow_sum,
  coeff_C_mul_X_pow]
 simp only [group,sum_filter,eq_comm (a:=j)]
 rfl
private lemma weight_conv {s u} (hu : ∑ i, u i ≤ s)
  {n:Triple ℕ} (hn:n∈box u) (D j):
  weight D s j (∑ i,n i) = ∑ k∈group u j,
   (D:ℤ)^(s-∑ i,u i) * ∏ i,weight D (u i) (k i) (n i):=by
 have h:=mem_box.mp hn
 have he:s-(∑ i,n i)=(s-∑ i,u i)+∑ i,(u i-n i):=by
  have a : ∑ i,n i ≤ ∑ i,u i:=sum_le_sum (fun i _ => h i)
  rw [sum_tsub_distrib _ (fun i _ => h i)]
  omega
 rw [weight,vandermonde h,sum_mul,he,pow_add]
 refine sum_congr rfl fun k _ => ?_
 simp only [weight,prod_mul_distrib,prod_pow_eq_pow_sum]
 exact mul_left_comm ..
private lemma jet_group {s u} (hu : ∑ i, u i ≤ s)
  (v:Triple ℕ → R) (D j):
  jet D s j (fun t => ∑ n∈group u t,v n) =
   ∑ n∈box u,weight D s j (∑ i,n i)•v n:=by
 simp only [jet,group,smul_sum,sum_filter]
 rw [sum_comm]
 refine sum_congr rfl fun n hn => ?_
 have h : ∑ i, n i ≤ s :=
  le_trans (sum_le_sum (fun i _ => mem_box.mp hn i)) hu
 simp [h]
private lemma jet_form (u:Triple ℕ) (F:Tri R) (v:Slot → ℕ → R) (D) (k:Triple ℕ):
  F (fun i => jet D (u i) (k i) (v i)) =
   ∑ n∈box u,(∏ i,weight D (u i) (k i) (n i))•F (fun i => v i (n i)):=by
 simp only [jet]
 rw [F.map_sum_finset (fun i j => weight D (u i) (k i) j•v i j)]
 exact sum_congr rfl fun _ _ => F.map_smul_univ _ _
lemma jet_conv {s u} (hu : ∑ i, u i ≤ s)
  (F:Tri R) (v:Slot → ℕ → R) (D j):
  jet D s j (fun t => ∑ n∈group u t,F (fun i => v i (n i))) =
   ((D:ℤ)^(s-∑ i,u i)) •
    ∑ k∈group u j,F (fun i => jet D (u i) (k i) (v i)):=by
 rw [jet_group hu (fun n => F (fun i => v i (n i)))]
 simp only [jet_form,smul_sum,smul_smul]
 rw [sum_comm]
 refine sum_congr rfl fun n hn => ?_
 rw [weight_conv hu hn,sum_smul]
variable {W:Type} [CommRing W] [Shop W]
private lemma small_sign {x:W} {B} (hx:Small x B) (j:ℕ):
  Small (((-1:ℤ)^j)•x) B:=by
 induction j with
 | zero => simpa
 | succ j ih => rw [pow_succ,mul_neg_one,neg_smul]; exact ih.neg
private lemma small_weight {x:W} {B} (hb:0≤B) (hx:Small x B)
  {D s m j n : ℕ} (hd : 1 ≤ (D:ℝ)) (hj : m ≤ j) (hn : n ≤ s) :
  Small (weight D s j n•x) (2^s*(D:ℝ)^(s-m)*B):=by
 by_cases e:n<j
 · rw [weight,Nat.choose_eq_zero_of_lt e,Nat.cast_zero,zero_mul,zero_smul]
   exact Shop.zero.mono (by positivity)
 rw [weight, ← Nat.cast_pow, ← Nat.cast_mul,zsmul_eq_mul,Int.cast_natCast]
 refine (hx.natCast_mul _).mono (mul_le_mul_of_nonneg_right ?_ hb)
 rw [Nat.cast_mul,Nat.cast_pow]
 have h:(n.choose j:ℝ)≤2^n:=by exact_mod_cast Nat.choose_le_two_pow n j
 exact mul_le_mul (h.trans (pow_le_pow_right₀ one_le_two hn))
  (pow_le_pow_right₀ hd (by omega)) (by positivity) (by positivity)
lemma small_sum {ι:Type*} {f:ι → W} {A:Finset ι} {B N:ℝ}
  (hb:0≤B) (hc:A.card≤N) (h : ∀ i∈A,Small (f i) B):
  Small (∑ i∈A,f i) (N*B):=by
 refine (Shop.Small.sum h).mono ?_
 rw [sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right hc hb
lemma small_trunc {D s m : ℕ} (hd : 1 ≤ (D:ℝ)) (hm : m ≤ s)
  {c:ℕ → W} {B} (hb:0≤B) (hc : ∀ n,Small (c n) B):
  Small (trunc D s m c-(D:W)^s*c 0) (8^s*(D:ℝ)^(s-m)*B):=by
 have h:(#(Iic s):ℝ)≤2^s:=by
  rw [Nat.card_Iic]; exact_mod_cast (show s+1≤2^s from Nat.lt_two_pow_self)
 have k:(#(Icc m s):ℝ)≤2^s:=
  le_trans (Nat.cast_le.mpr (card_le_card fun _ e => mem_Iic.mpr (mem_Icc.mp e).2)) h
 rw [show (D:W)^s*c 0=((D:ℤ)^s)•c 0 by simp,trunc_sub D hm,
  show (8:ℝ)^s*(D:ℝ)^(s-m)*B=2^s*(2^s*(2^s*(D:ℝ)^(s-m)*B)) by
   simp only [show (8:ℝ)=2*2*2 by norm_num,mul_pow,mul_assoc]]
 exact (small_sum (by positivity) k fun j hj =>
  small_sign (small_sum (by positivity) h fun n hn =>
   small_weight hb (hc n) hd (mem_Icc.mp hj).1 (mem_Iic.mp hn)) j).neg
end Gates.Token
section
open NumberField
namespace Twist
variable {K L M:Type} [Field K] [Field L] [Field M]
variable {R S:Type} [CommRing R] [CommRing S]
variable (f:K →+* L)
def raise (R:Type) [CommRing R] (f:K →+* L):Twist R K →ₐ[R] Twist R L where
 __:=lift (algebraMap _ _) ((inc R).comp (RingOfIntegers.mapRingHom f))
 commutes' _:=lift_left ..
lemma raise_inc (x:𝓞 K):
  raise R f (inc R x)=inc _ (RingOfIntegers.mapRingHom f x):=
 lift_inc (algebraMap R _) ((inc R).comp (RingOfIntegers.mapRingHom f)) x
lemma raise_id (x:Twist R K):raise R (.id K) x=x:=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => rw [map_smul,raise_inc]; rfl
lemma raise_map (g:R →+* S) (x:Twist R K):
  raise S f (map g x)=map g (raise R f x):=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => simp [map_smul',map_inc,raise_inc]
variable {p:Nat.Primes} {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
variable (j:ℤ) (τ:L →+* CPlus p)
lemma raise_phi (x:Twist (Font p A) K):
  raise _ f (phi j x)=phi j (raise _ f x):=raise_map f (Font.phi j).toRingHom x
lemma eval_raise (x:Twist (Font p A) K):
  eval j τ (raise _ f x)=eval j (τ.comp f) x:=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => rw [map_smul,raise_inc,eval_smul,eval_inc,eval_smul,eval_inc]; rfl
open Ink
variable [NumberField K] [NumberField L]
lemma beta_dvd_raise:
  beta j τ∣raise _ f (beta j (τ.comp f)):=by
 rw [beta_dvd,eval_raise,eval_beta]
variable [FontFrame p A] {j τ} {x:Twist (Font p A) K} {m:ℕ} {b:ℝ}
end Twist
end
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H.Packet.Surface
open Real
variable (S:Surface)
lemma pos:0<S.d:=zero_lt_one.trans_le S.one_le_d
def floor (r:Request) (a:ℝ):=a*(r.stamp.mass/S.d)
def cost (r:Request) (a s:ℝ) (q:Quote):=
 a*r.X S.d q+s*(r.D S.d q)⁺
def bill (r:Request) (a s:ℝ):=
 ⨅ q:{q // S.feasible r q},S.cost r a s q
variable {r:Request} {a s:ℝ} {q:Quote}
lemma floor_nonneg (ha:0≤a):0≤S.floor r a:=
 mul_nonneg ha (div_nonneg r.stamp.mass_nonneg S.pos.le)
lemma cost_nonneg (ha : 0 ≤ a) (hs : 0 ≤ s) (h : S.feasible r q) :
  0≤S.cost r a s q:= add_nonneg (mul_nonneg ha (S.X_nonneg h)) (mul_nonneg hs (posPart_nonneg _))

lemma cost_regular (h:S.feasible r q) (hr:r.Regular) (a s:ℝ):
  S.cost r a s q=Φ a (S.floor r a+s) q+s*r.U S.d:=by
 rw [cost,posPart_eq_self.mpr (S.D_nonneg h hr),Request.D,Request.X,Φ,floor]
 ring
lemma bill_le (ha : 0 ≤ a) (hs : 0 ≤ s) (h : S.feasible r q) :
  S.bill r a s≤S.cost r a s q:=
 ciInf_le (f:=fun q:{q // S.feasible r q} => S.cost r a s q)
  (by use 0; rintro _ ⟨q,rfl⟩; exact S.cost_nonneg ha hs q.prop) ⟨q,h⟩
lemma le_bill {x:ℝ} (hr:0<r.side)
  (h : ∀ q,S.feasible r q → x≤S.cost r a s q):
  x≤S.bill r a s:=by
 have:Nonempty {q // S.feasible r q}:=⟨⟨_,S.zero _ hr⟩⟩
 exact le_ciInf fun q => h q q.prop
lemma near_bill (a s:ℝ) (hr:0<r.side) {ε:ℝ} (he:0<ε):
  ∃ q,S.feasible r q∧S.cost r a s q≤S.bill r a s+ε:=by
 by_contra! h
 exact (lt_add_of_pos_right (S.bill r a s) he).not_ge (S.le_bill hr fun q g => (h q g).le)
lemma bill_nonneg (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side) :
  0≤S.bill r a s:=
 S.le_bill hr fun _ => S.cost_nonneg ha hs
lemma bill_mono (ha : 0 ≤ a) (hs : 0 ≤ s) {t} (ht : s ≤ t) (hr : 0 < r.side) :
  S.bill r a s≤S.bill r a t:=
 S.le_bill hr fun _ h => (S.bill_le ha hs h).trans
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (posPart_nonneg _)))
lemma bill_upper (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side) :
  S.bill r a s ≤ s * (r.sector.share * (S.d*r.width)) := by
 apply (S.bill_le ha hs (S.zero _ hr)).trans
 simp only [cost,Request.D,Request.U,Request.X,mul_zero,sub_zero,zero_add]
 refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hs
 · exact mul_le_mul_of_nonneg_left (sub_le_self _ r.stamp.len_nonneg) r.sector.share_nonneg
 exact mul_nonneg r.sector.share_nonneg (mul_nonneg S.pos.le (log_nonneg (by exact_mod_cast hr)))
lemma price_le (ha:0≤a) (h:S.feasible r q) (hr:0<r.side)
  {P} (hp : a * P ≤ s) :
  a*r.price S.d P q ≤
   S.cost r a s q+a*(r.sector.share*r.stamp.mass*r.width):=by
 have m:=mul_le_mul_of_nonneg_left (S.E_le h hr) (S.floor_nonneg (r:=r) ha)
 have eq:S.floor r a*(r.sector.share*(S.d*r.width)) =
   a*(r.sector.share*r.stamp.mass*r.width):=by
  unfold floor
  field_simp [S.pos.ne']
 rw [eq,floor] at m
 rw [Request.price,cost,Request.X]
 linear_combination m+mul_le_mul_of_nonneg_right hp (posPart_nonneg (r.D S.d q))
open Filter Topology
lemma close (C:ℝ) {x y:ℝ} (h : ∀ ε>(0:ℝ),x≤y+C*ε):x≤y:=by
 have t:Tendsto (fun z => z) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id'.mpr nhdsWithin_le_nhds
 simpa using ge_of_tendsto ((t.const_mul C).const_add y)
  (eventually_mem_nhdsWithin.mono fun ε he => h ε he)
lemma bill_descend (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side)
  {b n:ℕ} (hb:2≤b) (spare:r.side≤(b-1)*n):
  S.bill (r.resize n) a s≤S.bill r a s +
   s*(r.sector.share*(S.d*(log n+log b-r.width))):=by
 rw [← sub_le_iff_le_add]
 refine S.le_bill hr ?_
 intro q h
 let err:=r.sector.share*(S.d*(log n+log b-r.width))
 have nb:r.side≤n*b:=spare.trans (by rw [mul_comm]; gcongr; omega)
 have np:0<n:=Nat.pos_of_mul_pos_right (hr.trans_le nb)
 have bp:0<b:=by omega
 have err_nonneg:0≤err:=by
  refine mul_nonneg r.sector.share_nonneg (mul_nonneg S.pos.le (sub_nonneg.mpr ?_))
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast nb)
 refine close (a+s) fun ε he => ?_
 obtain ⟨p,g,x,e⟩:=S.descend h hb hr spare he
 have d:(r.resize n).D S.d p≤r.D S.d q+err+ε:=by
  unfold err
  simp only [Request.D,Request.U,Request.resize,Request.width]
  linarith only [e]
 have dp:((r.resize n).D S.d p)⁺ ≤ (r.D S.d q)⁺ + err+ε:=
  max_le (d.trans (by gcongr; exact le_max_left ..)) (by positivity)
 change _-s*err≤_
 have k:=S.bill_le ha hs g
 unfold cost at k ⊢
 linear_combination k +
  mul_le_mul_of_nonneg_left x ha+mul_le_mul_of_nonneg_left dp hs
lemma bill_narrow (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side)
  {n:ℕ} (hn:0<n):
  S.bill (r.resize n) a s≤S.bill r a s +
   s*(r.sector.share*(S.d*(2*n/r.side))):=by
 have p:(0:ℝ)<r.side:=by positivity
 have np:(0:ℝ)<n:=by positivity
 let b := ⌈(r.side:ℝ)/n⌉₊
 have bp:0<b:=by unfold b; positivity
 refine (S.bill_descend ha hs hr (by omega:2≤b+1) (n:=n) ?_).trans
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left ?_ S.pos.le) r.sector.share_nonneg) hs))
 · rw [Nat.add_sub_cancel]
   exact_mod_cast (div_le_iff₀ np).mp (Nat.le_ceil (r.side/(n:ℝ)))
 · rw [Request.width,Nat.cast_add,Nat.cast_one,← log_mul np.ne' (by positivity),
    ← log_div (by positivity) p.ne']
   apply (log_le_sub_one_of_pos (by positivity)).trans
   have k:(b:ℝ)-1<r.side/n:=
    sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
   apply (le_div_iff₀ p).mpr
   rw [sub_mul,div_mul_cancel₀ _ p.ne']
   linarith only [(lt_div_iff₀ np).mp k]
lemma trimmed (ha : 0 ≤ a) (hs : 0 ≤ s) (h : S.feasible r q) (hr : r.Regular)
  {b n:ℕ} (hb:2≤b) (spare:r.side≤(b-1)*n):
  S.bill (r.resize n) a s≤Φ a (S.floor r a+s) q +
   s*(r.resize n).U S.d+s*r.sector.share*S.d*log b:=by
 apply (S.bill_descend ha hs hr.1 hb spare).trans
 apply (add_le_add ((S.bill_le ha hs h).trans_eq (S.cost_regular h hr a s)) le_rfl).trans
 simp only [Request.U,Request.resize,Request.width]
 exact le_of_eq (by ring)
def base (r:Request) (a s:ℝ):=
 r.sector.share*(a*r.stamp.mass*r.width+s*r.stamp.len)
lemma baseline {t : Stamp} (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side)
  (sub:t.Sub r.stamp)
  (mass:t.mass≤r.stamp.mass) (len:t.len≤r.stamp.len):
  let r':={r with stamp:=t}
  S.bill r' a s+base r' a s≤S.bill r a s+base r a s:=by
 intro p
 rw [← sub_le_iff_le_add]
 refine S.le_bill hr fun q h => ?_
 have x:=mul_le_mul_of_nonneg_left (S.E_le h hr)
  (div_nonneg (sub_nonneg.mpr mass) S.pos.le)
 rw [mul_left_comm _ r.sector.share, ← mul_assoc _ S.d,div_mul_cancel₀ _ S.pos.ne'] at x
 have d:(p.D S.d q)⁺ ≤ (r.D S.d q)⁺ + r.sector.share*(r.stamp.len-t.len):=by
  refine max_le (le_trans ?_ (add_le_add (le_max_left ..) le_rfl)) ?_
  · simp only [Request.D,Request.U,p,Request.width]
    exact le_of_eq (by ring)
  · exact add_nonneg (posPart_nonneg _) (mul_nonneg r.sector.share_nonneg (sub_nonneg.mpr len))
 have b:S.bill p a s≤S.cost p a s q:=S.bill_le ha hs (S.restamp h sub)
 simp only [base,cost,Request.X,p,Request.width] at x d b ⊢
 linear_combination b+a*x+s*d
def pair (r:Request) (a s:ℝ):=
 S.bill r a s+S.bill r a (s/2)
lemma pair_mono (ha : 0 ≤ a) (hs : 0 ≤ s) {t} (ht : s ≤ t) (hr : 0 < r.side) :
  S.pair r a s≤S.pair r a t:= add_le_add (S.bill_mono ha hs ht hr)

  (S.bill_mono ha (by positivity) (by linarith) hr)
lemma pair_diff (ha : 0 ≤ a) (hs : 0 ≤ s) {t} (ht : 2*s ≤ t)
  {σ τ} (l:s/2≤σ) (h:τ≤t) (hτ:0≤τ)
  (hr:0<r.side):
  S.bill r a τ-S.bill r a σ≤S.pair r a t-S.pair r a s:=by
 unfold pair
 linarith only [S.bill_mono ha hs (show s≤t/2 by linarith) hr,
  S.bill_mono ha hτ h hr,S.bill_mono ha (by positivity) l hr]
end Surface
namespace Rig
open Real Surface
variable {S:Surface} {C:ℕ} {R:ℝ}
lemma trade (rig:Rig S C R) (w:Spin C R)
  (slot:w.slot.Regular)
  {n b:ℕ} (narrow:n≤w.side)
  (hb:2≤b) (spare:w.enlarged.side≤(b-1)*n)
  (reg:(w.target.resize n).Regular)
  (full:w.enlarged.Regular)
  {s t : ℝ} (hs : 0 ≤ s) (ht : 2*s ≤ t)
  (p:S.floor w.target w.a+s=w.P)
  (p':S.floor w.target w.a+t=w.P')
  (low:S.floor w.target w.a≤S.floor w.slot w.a)
  (gap:S.floor w.slot w.a≤S.floor w.target w.a+s/2):
  let r:=w.target.resize n
  S.bill r w.a t-S.bill r w.a s ≤
   w.m*(S.pair w.slot w.a t-S.pair w.slot w.a s) +
   (w.loss S.d+t*S.d*log b +
    (t-s)*(r.U S.d-w.m*w.slot.U S.d-S.d*w.n*log 2)):=by
 intro r
 let σ:=w.P-S.floor w.slot w.a
 let τ:=w.P'-S.floor w.slot w.a
 have hσ:s/2≤σ:=by unfold σ; linarith
 have hτ:0≤τ:=by unfold τ; linarith
 have pair:=mul_le_mul_of_nonneg_left
  (S.pair_diff w.pos.le hs ht hσ (by unfold τ; linarith) hτ slot.1)
  (Nat.cast_nonneg w.m)
 refine close (1+w.m) fun ε he => ?_
 obtain ⟨q,hq,cheap⟩:=S.near_bill w.a τ slot.1 he
 obtain ⟨x,hx,prior⟩:=S.near_bill w.a s reg.1 he
 obtain ⟨y,z,hy,hz,trade⟩:=rig.round w hq (S.enlarge hx narrow)
 have back:=S.bill_le w.pos.le (by linarith:0≤σ) hz
 rw [S.cost_regular hq slot,show _+τ=w.P' from add_sub_cancel _ _] at cheap
 rw [S.cost_regular hz slot,show _+σ=w.P from add_sub_cancel _ _] at back
 rw [S.cost_regular hx reg,show S.floor r _+s=w.P from p] at prior
 have sub:w.P'-w.P=t-s:=by linarith
 rw [Spin.saving,sub] at trade
 have endgame:=S.trimmed w.pos.le (by linarith:0≤t) hy full hb spare
 rw [show w.enlarged.sector.share=1 from Sector.share_full _,
   show S.floor w.enlarged _+t=w.P' from p',show w.enlarged.resize n=r from rfl] at endgame
 have diff:t-s=τ-σ:=by unfold τ σ; linarith
 have hm:=Nat.cast_nonneg (α:=ℝ) w.m
 linear_combination pair+endgame+trade+prior+(w.m:ℝ)*cheap +
  (w.m:ℝ)*back+(w.m:ℝ)*w.slot.U S.d*diff
end CurveBSD.BSD.H.Packet.Rig
end
namespace CurveBSD.BSD.H.Packet
open Real MeasureTheory
structure Room (I J:Band) (L δ:ℝ):Prop where
 left:δ≤(I.a-J.a)*exp L
 right:δ≤(J.b-I.b)*exp L
 left_le:I.a≤J.a+δ
 right_le:J.b≤I.b+δ
lemma Room.sub {I J L δ} (h:Room I J L δ) (hd:0≤δ):I.sub J:=
 ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (hd.trans h.left) (exp_pos _)),
  sub_nonneg.mp (nonneg_of_mul_nonneg_left (hd.trans h.right) (exp_pos _))⟩
structure Wave where
 e:Axis
 a:ℝ
 pos:0<a
 L:ℝ
 one:1≤L
 I:ℝ → Band
 mild (x):Mild (I x)
 next {x δ}:0≤x → 0≤δ → x+δ≤3 → Room (I x) (I (x+δ)) L δ
lemma mass_mono {I J:Band} (h:I.sub J):I.mass≤J.mass:=
 sub_le_sub (one_div_le_one_div_of_le J.pos h.1) (one_div_le_one_div_of_le I.pos_b h.2)
lemma len_mono {I J:Band} (h:I.sub J):I.len≤J.len:=
 log_le_log (div_pos I.pos_b I.pos) (div_le_div₀ J.pos_b.le h.2 J.pos h.1)
namespace Wave
variable (w:Wave)
def size (m:ℕ):=m*w.a
def band (m) (x):=stretch (w.size m) (w.I x)
def req (m n:ℕ) (x:ℝ):Request:=
 ⟨.full w.e,⟨w.band m x,m⟩,n⟩
variable {m n:ℕ}
lemma size_pos (hm : 0 < m) : 0 < w.size m :=
 mul_pos (Nat.cast_pos.mpr hm) w.pos
lemma band_a (hm : 0 < m) (x) : (w.band m x).a = m*w.a*(w.I x).a :=
 stretch_a (w.size_pos hm) _
lemma band_b (hm : 0 < m) (x) : (w.band m x).b = m*w.a*(w.I x).b :=
 stretch_b (w.size_pos hm) _
lemma two (hm : 0 < m) (x) : (w.band m x).b ≤ 2 * (w.band m x).a :=
 (w.mild x).stretch_two (w.size_pos hm)
lemma share (m n x):(w.req m n x).sector.share=1:=
 Sector.share_full _
lemma len (hm : 0 < m) (n x) :
  (w.req m n x).stamp.len=m*(w.I x).len:=by
 simp [req,Stamp.len,band,stretch_len (w.size_pos hm)]
lemma mass (hm : 0 < m) (n x) :
  w.a*(w.req m n x).stamp.mass=(w.I x).mass:=by
 change _*(_*(w.band _ _).mass)=_
 rw [mul_left_comm, ← mul_assoc,band,stretch_mass (w.size_pos hm)]
 exact mul_div_cancel₀ _ (w.size_pos hm).ne'
lemma regular (hm : 0 < m) (hn : 0 < n) {p : ℕ}
  (hp:p.Prime) (hd:p^m∣n) (x):
  (w.req m n x).Regular:=
 ⟨hn,p,hp,hd,(w.two hm x).trans (mul_le_mul_of_nonneg_right
  (by exact_mod_cast hp.two_le) (w.band m x).pos.le)⟩
lemma band_mono (hm : 0 < m) {x y} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 3) :
  (w.band m x).sub (w.band m y):=by
 have d:=sub_nonneg.mpr h
 have z:=(w.next hx d (by linarith)).sub d
 rwa [band,band,stretch_sub (w.size_pos hm),← add_sub_cancel x y]
variable (S:Surface)
def floor (x):=(w.I x).mass/S.d
lemma floor_pos (x):0<w.floor S x:=div_pos (w.I x).mass_pos S.pos
lemma floor_le (x):w.floor S x≤4:=
 (div_le_self (w.I x).mass_pos.le S.one_le_d).trans (w.mild x).mass_le
lemma floor_req (hm : 0 < m) (n x) : S.floor (w.req m n x) w.a = w.floor S x := by
 rw [Surface.floor,← mul_div_assoc,w.mass hm,floor]
lemma ideal (hm : 0 < m) (n x) :
  (w.req m n x).U S.d=S.d*log n-m*(w.I x).len:=by
 rw [Request.U,share,one_mul,w.len hm]; rfl
lemma diff {x y δ} (h:Room (w.I x) (w.I y) w.L δ) (hd:0≤δ):
  w.floor S x≤w.floor S y∧w.floor S y≤w.floor S x+24*δ ∧
  (w.I y).len≤(w.I x).len+8*δ:=by
 obtain ⟨m,l⟩:=(w.mild x).widen (w.mild y) hd h.left_le h.right_le
 refine ⟨div_le_div_of_nonneg_right (mass_mono (h.sub hd)) S.pos.le, ?_,l⟩
 apply (div_le_div_of_nonneg_right m S.pos.le).trans
 rw [add_div]
 exact add_le_add le_rfl (div_le_self (by positivity) S.one_le_d)
lemma spool {x y δ r N:ℝ} (h:Room (w.I x) (w.I y) w.L δ)
  {s : ℕ} (hs : 0 < s) (hm : 0 < m)
  {ε:ℝ} (he:0≤ε) (hn:0<N)
  (room:(ε+1/N)*3<δ/exp w.L)
  (low:m≤r*s) (high:r*s≤(1+ε)*m):
  r*(w.band s y).a<(1-1/N)*(w.band m x).a ∧
  (1+1/N)*(w.band m x).b<r*(w.band s y).b:=by
 have l:=room.trans_le ((div_le_iff₀ (exp_pos _)).mpr h.left)
 have b:=room.trans_le ((div_le_iff₀ (exp_pos _)).mpr h.right)
 have la (z):=(w.I z).lt.le.trans (w.mild z).upper
 have q:=(one_div_pos.mpr hn).le
 have left:(1+ε)*(w.I y).a<(1-1/N)*(w.I x).a:=by
  linarith only [l,mul_le_mul_of_nonneg_left (la y) he,
   mul_le_mul_of_nonneg_left (la x) q]
 have right:(1+1/N)*(w.I x).b<(w.I y).b:=by
  linarith only [b,mul_le_mul_of_nonneg_left (w.mild x).upper q,he]
 rw [band_a w hs,band_a w hm,band_b w hs,band_b w hm]
 have a:=w.pos
 have p:=(w.I y).pos
 have q:=(w.I y).pos_b
 constructor
 · linear_combination (m*w.a)*left+(w.a*(w.I y).a)*high
 · linear_combination (m*w.a)*right+(w.a*(w.I y).b)*low
def B (m n:ℕ) (s x:ℝ):=S.bill (w.req m n x) w.a s
lemma nonneg {s} (hs : 0 ≤ s) (m) (hn : 0 < n) (x) : 0 ≤ w.B S m n s x :=
 S.bill_nonneg w.pos.le hs hn
lemma upper {s} (hs : 0 ≤ s) (m) (hn : 0 < n) (x) :
  w.B S m n s x ≤ s * (S.d * log n) := by
 apply (S.bill_upper w.pos.le hs hn).trans_eq
 rw [share,one_mul]; rfl
open Surface
lemma integral {s} (hs : 0 ≤ s) (hm : 0 < m) (hn : 0 < n) :
  IntervalIntegrable (w.B S m n s) volume 0 3:=by
 let r:=w.req m n
 have h {x y} (hx:0≤x) (h:x≤y) (hy:y≤3):
   (r x).stamp.Sub (r y).stamp ∧
   (r x).stamp.mass≤(r y).stamp.mass ∧
   (r x).stamp.len≤(r y).stamp.len:=
  let sub:=w.band_mono hm hx h hy
  ⟨⟨sub,le_rfl⟩,mul_le_mul_of_nonneg_left (mass_mono sub) (Nat.cast_nonneg _),
   mul_le_mul_of_nonneg_left (len_mono sub) (Nat.cast_nonneg _)⟩
 have i:MonotoneOn (fun x => w.B S m n s x+base (r x) w.a s) (Set.uIcc 0 3):=by
  rw [Set.uIcc_of_le (by norm_num)]
  intro x hx y hy k
  obtain ⟨a,b,c⟩:=h hx.1 k hy.2
  exact S.baseline w.pos.le hs (r:=r y) hn a b c
 have j:MonotoneOn (fun x => base (r x) w.a s) (Set.uIcc 0 3):=by
  rw [Set.uIcc_of_le (by norm_num)]
  intro x hx y hy k
  obtain ⟨-,b,c⟩:=h hx.1 k hy.2
  exact mul_le_mul_of_nonneg_left (add_le_add
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b w.pos.le)
    (log_nonneg (by exact_mod_cast hn)))
   (mul_le_mul_of_nonneg_left c hs)) (r x).sector.share_nonneg
 simpa only [add_sub_cancel_right] using
  (i.intervalIntegrable (μ:=volume)).sub j.intervalIntegrable
end Wave
open intervalIntegral
lemma integral_shift_le {f g:ℝ → ℝ} {l u:ℝ} (hl:0≤l)
  (hf:IntervalIntegrable f volume 0 l)
  (hg:IntervalIntegrable g volume 0 u) (nn : ∀ x,0≤g x)
  {δ a E:ℝ} (hd:0≤δ) (sub:l+δ≤u) (ha:0≤a)
  (h : ∀ x,0≤x → x≤l → f x≤a*g (x+δ)+E):
  (∫ x in (0:ℝ)..l,f x)≤a*(∫ x in (0:ℝ)..u,g x)+l*E:=by
 have hi:IntervalIntegrable (fun x => g (x+δ)) volume 0 l:=
  (hg.comp_add_right δ).mono_set (by
   rw [Set.uIcc_of_le hl,Set.uIcc_of_le (by linarith)]
   exact Set.Icc_subset_Icc (by linarith) (by linarith))
 apply (integral_mono_on hl hf ((hi.const_mul a).add intervalIntegrable_const)
  (fun x hx => h x hx.1 hx.2)).trans
 rw [integral_add (hi.const_mul a) intervalIntegrable_const,
  intervalIntegral.integral_const_mul,integral_comp_add_right,intervalIntegral.integral_const,sub_zero,smul_eq_mul,zero_add]
 exact add_le_add (mul_le_mul_of_nonneg_left (integral_mono_interval hd
  (by linarith) sub (Filter.Eventually.of_forall nn) hg) ha) le_rfl
lemma Wave.affine (e:Axis) {a L:ℝ} (ha:0<a) (hL:1≤L)
  (l r s : ℝ) (slow : s ≤ 1) (fast : 1 ≤ s * exp L) (gap : l < r)
  (lower:0.3≤l-3*s) (upper:r+3*s≤3)
  (ratio:r+3*s≤1.95*(l-3*s)):
  ∃ w:Wave,w.e=e∧w.a=a∧w.L=L ∧
   ∀ x∈Set.Icc 0 3,(w.I x).a=l-x*s∧(w.I x).b=r+x*s:=by
 have pos : 0 ≤ s := nonneg_of_mul_nonneg_left ((by norm_num : (0:ℝ) ≤ 1).trans fast) (exp_pos _)
 let t (x:ℝ):=min 3 (max 0 x)*s
 have lo x:0≤t x:=by unfold t; positivity
 have hi x:t x≤3*s:=mul_le_mul_of_nonneg_right (min_le_left ..) pos
 have eq x (hx:x∈Set.Icc 0 3):t x=x*s:=by simp [t,hx.1,hx.2]
 let I x:Band:=⟨l-t x,r+t x,by linarith [hi x],by linarith [lo x]⟩
 refine ⟨⟨e,a,ha,L,hL,I,?_,?_⟩,rfl,rfl,rfl,?_⟩
 · intro x
   constructor <;> dsimp only [I] <;> linarith [hi x]
 · intro x δ hx hd hy
   have tx:=eq x ⟨hx,(le_add_of_nonneg_right hd).trans hy⟩
   have ty:=eq _ ⟨add_nonneg hx hd,hy⟩
   constructor <;> simp only [I,tx,ty] <;>
    linarith only [mul_le_mul_of_nonneg_left fast hd,mul_le_mul_of_nonneg_left slow hd]
 · intro x hx
   simp [I,eq x hx]
end CurveBSD.BSD.H.Packet
section
namespace CurveBSD.BSD.H.Packet
open Real
structure Dial where
 z:ℕ
 big:10000≤z
namespace Dial
variable (τ:Dial)
def T:ℝ:=τ.z
def η:=1/τ.T^2
lemma large:10000≤τ.T:=by unfold T; exact_mod_cast τ.big
lemma one:1≤τ.T:=by linarith [τ.large]
lemma pos:0<τ.T:=by linarith [τ.large]
lemma η_pos:0<τ.η:=one_div_pos.mpr (pow_pos τ.pos _)
lemma tiny:τ.η≤1/100000000:=
 one_div_le_one_div_of_le (by norm_num)
  (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) τ.large 2))
lemma eq:τ.η*τ.T^2=1:=
 one_div_mul_cancel (pow_ne_zero _ τ.pos.ne')
end Dial
structure Port (τ:Dial) where
 m:ℕ
 n:ℕ
 large : τ.T ≤ m
 safe:0<n
 dvd:3^m∣n
 lower:τ.T/2≤log n/m
 upper:log n/m≤8*τ.T
namespace Port
variable {τ:Dial} (p:Port τ) (S:Surface)
lemma pos:(0:ℝ)<p.m:=τ.pos.trans_le p.large
lemma mp:0<p.m:=Nat.cast_pos.mp p.pos
def width:=log p.n/p.m
lemma span:log p.n=p.m*p.width:=(mul_div_cancel₀ _ p.pos.ne').symm
def band (a:ℝ):=stretch (p.m*a)
def req (a:ℝ) (I:Band) (c:Sector):Request:=
 ⟨c,⟨p.band a I,p.m⟩,p.n⟩
def vol (c:Sector):=p.m*c.share
lemma vol_nonneg (c):0≤p.vol c:=mul_nonneg p.pos.le c.share_nonneg
lemma vol_full (e):p.vol (.full e)=p.m:=by rw [vol,Sector.share_full,mul_one]
def bill (a s:ℝ) (I:Band) (c:Sector):=
 S.bill (p.req a I c) a s
variable {a s:ℝ} {I:Band}
lemma len (ha:0<a) (I c):
  (p.req a I c).stamp.len=p.m*I.len:=by
 simp [req,Stamp.len,band,stretch_len (mul_pos p.pos ha)]
lemma mass (ha:0<a) (I c):
  a*(p.req a I c).stamp.mass=I.mass:=by
 simp only [req,Stamp.mass,band,stretch_mass (mul_pos p.pos ha)]
 field_simp [p.pos.ne']
lemma floor (ha:0<a) (I c):
  S.floor (p.req a I c) a=I.mass/S.d:=by
 rw [Surface.floor,← mul_div_assoc,p.mass ha]
lemma ideal (ha:0<a) (I c):
  (p.req a I c).U S.d=p.vol c*(S.d*p.width-I.len):=by
 rw [Request.U,p.len ha]
 change c.share*(S.d*log p.n-_)=_
 rw [p.span,vol]
 ring
lemma regular (ha:0<a) (hi:Mild I) (c):(p.req a I c).Regular:=
 ⟨p.safe,3,Nat.prime_three,p.dvd,(hi.stretch_two (mul_pos p.pos ha)).trans
  (mul_le_mul_of_nonneg_right (by norm_num) (Band.pos _).le)⟩
lemma ideal_unit (hi:Mild I):0≤S.d*p.width-I.len:=
 sub_nonneg.mpr (hi.len_le.trans (one_le_mul_of_one_le_of_one_le S.one_le_d
  (le_trans (by linarith [τ.large]) p.lower)))
lemma E_le {c q} (h:S.feasible (p.req a I c) q):
  q.E≤p.vol c*(S.d*(8*τ.T)):=by
 apply (S.E_le h p.safe).trans
 change c.share*(S.d*log p.n)≤_
 rw [p.span,mul_left_comm S.d, ← mul_assoc,mul_comm c.share]
 exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p.upper S.pos.le)
  (p.vol_nonneg c)
lemma nonneg (ha : 0 ≤ a) (hs : 0 ≤ s) (I c) : 0 ≤ p.bill S a s I c :=
 S.bill_nonneg ha hs p.safe
structure Relay (t:Port τ) (i j:Band) (c d:Sector) (g r:ℝ):Prop where
 source:Mild i
 target:Mild j
 pos:0<g
 nonneg:0≤r
 mass:i.mass≤r*j.mass+10000*τ.η
 len:i.len≤j.len+10000*τ.η
 width:t.width≤p.width+10000*τ.η*τ.T
 low:(1-10000*τ.η)*t.vol d≤g*r*p.vol c
 high:g*p.vol c≤2*t.vol d
namespace Relay
variable {p} {t:Port τ} {i j:Band} {c d:Sector} {g r:ℝ}
 (h:p.Relay t i j c d g r)
include h
lemma ideal_le (ha:0<a):
  (t.req a j d).U S.d≤g*r*(p.req a i c).U S.d +
   100000*(τ.η*τ.T*S.d*t.vol d):=by
 have vi:=t.vol_nonneg d
 have sd:=S.pos
 have η:=τ.η_pos
 have one:=one_le_mul_of_one_le_of_one_le τ.one S.one_le_d
 have unit:S.d*p.width-i.len≤S.d*(8*τ.T):=
  le_trans (sub_le_self _ i.len_pos.le) (mul_le_mul_of_nonneg_left p.upper sd.le)
 rw [t.ideal S ha,p.ideal S ha]
 linear_combination
  mul_le_mul_of_nonneg_right h.low (p.ideal_unit S h.source) +
  (S.d*t.vol d)*h.width+(t.vol d)*h.len +
  (10000*τ.η*t.vol d)*unit +
  (10000*τ.η*t.vol d)*one
lemma excess_le (ha:0<a) {q q'} (hq:S.feasible (p.req a i c) q)
  (height:q'.h≤g*q.h)
  (entropy:g*r*q.E≤q'.E+τ.η*τ.T*S.d*t.vol d):
  a*(t.req a j d).X S.d q'≤g*(a*(p.req a i c).X S.d q) +
   160004*(τ.η*τ.T*S.d*t.vol d):=by
 have sd:=S.pos
 have v:=t.vol_nonneg d
 have η:=τ.η_pos
 have T:=τ.pos
 have f:i.mass/S.d≤r*(j.mass/S.d)+10000*τ.η:=by
  apply (div_le_div_of_nonneg_right h.mass sd.le).trans
  rw [add_div,mul_div_assoc]
  exact add_le_add le_rfl (div_le_self (by positivity) S.one_le_d)
 have small:=(div_le_self j.mass_pos.le S.one_le_d).trans h.target.mass_le
 have g0:=h.pos
 have jm:=j.mass_pos
 have e:=S.E_nonneg hq
 simp only [Request.X,mul_sub, ← mul_assoc, ← mul_div_assoc,p.mass ha,t.mass ha]
 linear_combination
  a*height+(j.mass/S.d)*entropy+(τ.η*τ.T*S.d*t.vol d)*small +
  (g*q.E)*f+(g*10000*τ.η)*p.E_le S hq +
  (10000*τ.η*S.d*(8*τ.T))*h.high
lemma transfer (ha:0<a)
  {s' : ℝ} (hs : 0 ≤ s') (hs' : s' ≤ τ.T) (charge : s' * r ≤ s)
  (map : ∀ q,S.feasible (p.req a i c) q →
   ∃ q',S.feasible (t.req a j d) q'∧q'.h≤g*q.h ∧
    g*r*q.E≤q'.E+τ.η*τ.T*S.d*t.vol d):
  t.bill S a s' j d≤g*p.bill S a s i c+300000*S.d*t.vol d:=by
 rw [← sub_le_iff_le_add, ← div_le_iff₀' h.pos]
 refine S.le_bill p.safe fun q hq => (div_le_iff₀' h.pos).mpr ?_
 rw [sub_le_iff_le_add]
 obtain ⟨u,hu,height,entropy⟩:=map q hq
 apply (S.bill_le ha.le hs hu).trans
 have dx:=h.excess_le S ha hq height entropy
 let err:=τ.η*τ.T*S.d*t.vol d
 have dd:(t.req a j d).D S.d u≤g*r*(p.req a i c).D S.d q+100001*err:=by
  unfold Request.D err
  linear_combination h.ideal_le S ha+entropy
 have nn:=S.D_nonneg hq (p.regular ha h.source _)
 have err0:0≤err:=mul_nonneg
  (mul_nonneg (mul_nonneg τ.η_pos.le τ.pos.le) S.pos.le) (t.vol_nonneg d)
 rw [Surface.cost,Surface.cost,
  posPart_eq_self.mpr (S.D_nonneg hu (t.regular ha h.target _)),
  posPart_eq_self.mpr nn]
 have large:160004+100001*s'≤300000*τ.T:=by linarith [τ.one]
 have bulk:=mul_le_mul_of_nonneg_right large err0
 unfold err at *
 have g0:=h.pos
 linear_combination dx+s'*dd+(g*(p.req a i c).D S.d q)*charge +
  bulk+(300000*S.d*t.vol d)*τ.eq
end Relay
lemma log3_low:(1:ℝ)/2≤log 3:=by
 linarith [one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<3)]
lemma log3_high:log 3≤2:=by
 linarith [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<3)]
lemma ternary {m n : ℕ} (hm : τ.T ≤ m)
  {u:ℝ} (hu:u≤τ.T)
  (low:m*τ.T≤n)
  (high : (n:ℝ) ≤ m * (τ.T + u)) :
  ∃ p:Port τ,p.m=m∧p.n=3^n ∧
   τ.T*log 3≤p.width∧p.width≤(τ.T+u)*log 3:=by
 have d:m≤n:=by exact_mod_cast le_trans (le_mul_of_one_le_right (by positivity) τ.one) low
 have mp:=τ.pos.trans_le hm
 have eq:log ((3^n:ℕ):ℝ)/m=(n/m)*log 3:=by
  push_cast
  rw [log_pow]
  ring
 have left:τ.T*log 3≤log ((3^n:ℕ):ℝ)/m:=
  eq.symm ▸ mul_le_mul_of_nonneg_right ((le_div_iff₀' mp).mpr low) (by positivity)
 have right:log ((3^n:ℕ):ℝ)/m≤(τ.T+u)*log 3:=
  eq.symm ▸ mul_le_mul_of_nonneg_right ((div_le_iff₀' mp).mpr high) (by positivity)
 refine ⟨⟨m,3^n,hm,by positivity,pow_dvd_pow _ d,le_trans ?_ left,right.trans ?_⟩,rfl,rfl,left,right⟩
 · linarith only [mul_le_mul_of_nonneg_left log3_low τ.pos.le]
 · calc
    _≤(τ.T+τ.T)*2:=mul_le_mul (by gcongr) log3_high (by positivity) (add_nonneg τ.pos.le τ.pos.le)
    _≤8*τ.T:=by linarith [τ.pos]
lemma pair {m k r b : ℕ} (hm : τ.T ≤ m) (hk : τ.T ≤ k)
  (low:(m:ℝ)≤(r:ℝ)*k) (high:(r:ℝ)*k≤(1+τ.η)*m)
  (hb:b≤τ.η*k):
  ∃ p t:Port τ,
   p.m=k∧p.n=3^(k*τ.z)∧t.m=m∧t.n=3^(r*(k*τ.z+b)) ∧
   t.width≤p.width+10000*τ.η*τ.T:=by
 have eq:k*τ.T=(k*τ.z:ℕ):=by rw [Nat.cast_mul]; rfl
 obtain ⟨p,a,c,w,_⟩:=ternary hk τ.pos.le eq.le (by rw [← eq,add_zero])
 have T:=τ.pos
 have η:=τ.η_pos
 have low':m*τ.T≤(r*(k*τ.z+b):ℕ):=by
  rw [Nat.cast_mul,Nat.cast_add,← eq]
  linear_combination τ.T*low+(r:ℝ)*Nat.cast_nonneg (α:=ℝ) b
 have tiny:3*τ.η*τ.T≤τ.T:=mul_le_of_le_one_left T.le (by linarith [τ.tiny])
 have high' : ((r*(k*τ.z+b):ℕ):ℝ) ≤ m * (τ.T + 3*τ.η * τ.T) := by
  rw [Nat.cast_mul,Nat.cast_add,← eq]
  have u:1+τ.η≤2*τ.T:=by linarith [τ.tiny,τ.one]
  linear_combination (r:ℝ)*hb+(τ.T+τ.η)*high+(m*τ.η)*u
 obtain ⟨t,d,e,_,f⟩:=ternary hm tiny low' high'
 refine ⟨p,t,a,c,d,e,?_⟩
 have h:3*log 3≤10000:=by linarith [log3_high]
 linear_combination f+w+(τ.η*τ.T)*h
end CurveBSD.BSD.H.Packet.Port
end
section
open CategoryTheory
namespace CurveBSD
open Module
open scoped TensorProduct
namespace BSD.Common.GS
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {ι:Type} [Fintype ι]
structure DualTable (G:GS R) (b:Basis ι R G.Func)
  {A:Type} [CommRing A] [Algebra R A] (d:Basis ι R A):Prop where
 zero : ∀ k,G.eval (0:G.pt (.id R)) (b k)=d.repr 1 k
 add : ∀ {T} [CommRing T] {a:R →+* T} (x y:G.pt a) (k),
  G.eval (x+y) (b k) =
   ∑ i, ∑ j,G.eval x (b i)*G.eval y (b j)*a (d.repr (d i*d j) k)
namespace AffCoalgebra
open Algebra.TensorProduct
variable (G:GS R) [G.Aff]
section
def asPt [Algebra R T]:(G.Func →ₐ[R] T) ≃ G.pts T:=(G.ptsEquiv T).symm
lemma asPt_eval [Algebra R T] (x:G.pts T):
  asPt G (G.evalPts x)=x:=
 (G.ptsEquiv T).symm_apply_apply _
lemma asPt_comp [Algebra R S] [Algebra R T] (q:S →ₐ[R] T) (i:G.Func →ₐ[R] S):
  asPt G (q.comp i)=G.mapPts q (asPt G i):=
 (G.map_map _ i.comp_algebraMap _ q.comp_algebraMap G.gpt).symm
def eps:G.Func →ₐ[R] R:=G.evalPts 0
def delta:G.Func →ₐ[R] (G.Func ⊗[R] G.Func):=
 G.evalPts (asPt G includeLeft+asPt G includeRight)
lemma pt_eps [Algebra R T] (q:R →ₐ[R] T):
  asPt G (q.comp (eps G))=0:=by
 rw [asPt_comp,eps,asPt_eval,map_zero]
lemma pt_delta [Algebra R T] (q:(G.Func ⊗[R] G.Func) →ₐ[R] T):
  asPt G (q.comp (delta G)) =
   asPt G (q.comp includeLeft)+asPt G (q.comp includeRight):=by
 rw [asPt_comp,delta,asPt_eval,map_add, ← asPt_comp, ← asPt_comp]
lemma eps_left:
  (Algebra.TensorProduct.map (eps G) (.id R G.Func)).comp (delta G) =
   includeRight:=by
 apply (asPt G).injective
 rw [pt_delta,map_comp_includeLeft,map_comp_includeRight,AlgHom.comp_id,
   pt_eps,zero_add]
lemma eps_right:
  (Algebra.TensorProduct.map (.id R G.Func) (eps G)).comp (delta G) =
   includeLeft:=by
 apply (asPt G).injective
 rw [pt_delta,map_comp_includeLeft,map_comp_includeRight,AlgHom.comp_id,
   pt_eps,add_zero]
lemma delta_comm:
  (Algebra.TensorProduct.comm R _ _).toAlgHom.comp (delta G)=delta G:=by
 apply (asPt G).injective
 rw [pt_delta,delta,asPt_eval,add_comm]
 apply congrArg₂ (· + ·) <;> apply congrArg (asPt G) <;> ext <;> simp
lemma delta_assoc:
  (((Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom).comp
    (Algebra.TensorProduct.map (delta G) (.id R G.Func))).comp (delta G) =
   (Algebra.TensorProduct.map (.id R G.Func) (delta G)).comp (delta G):=by
 apply (asPt G).injective
 rw [pt_delta,pt_delta,AlgHom.comp_assoc,
   AlgHom.comp_assoc]
 simp only [map_comp_includeLeft,map_comp_includeRight,AlgHom.comp_id]
 rw [← AlgHom.comp_assoc _ _ (delta G),pt_delta,pt_delta,add_assoc]
 apply congrArg₂ (· + ·)
 swap; apply congrArg₂ (· + ·)
 all_goals apply congrArg (asPt G); ext; simp <;> rfl
abbrev coord:Coalgebra R G.Func where
 comul:=(delta G).toLinearMap
 counit:=(eps G).toLinearMap
 coassoc:=congrArg AlgHom.toLinearMap (delta_assoc G)
 rTensor_counit_comp_comul:=congrArg AlgHom.toLinearMap (eps_left G)
 lTensor_counit_comp_comul:=congrArg AlgHom.toLinearMap (eps_right G)
lemma coord_comm:letI:=coord G; Coalgebra.IsCocomm R G.Func:=
 letI:=coord G
 ⟨congrArg AlgHom.toLinearMap (delta_comm G)⟩
lemma delta_add [Algebra R S] (x y:G.pts S):
  (productMap (G.evalPts x) (G.evalPts y)).comp (delta G) =
   G.evalPts (x+y):=by
 apply (asPt G).injective
 rw [pt_delta]
 simp [asPt_eval]
end
variable {M:Type} [AddCommMonoid M] [Module R M] [DecidableEq ι]
private lemma repr_tensor (b:Basis ι R M) (i j:ι) (z:M ⊗[R] M):
  (b.tensorProduct b).repr z (i,j) =
   LinearMap.mul' R R (TensorProduct.map (b.dualBasis i) (b.dualBasis j) z):=by
 induction z with
 | add _ _ hz hz' => simp [hz,hz']
 | tmul x y => simp [mul_comm]
private def db (b:Basis ι R M):Basis ι R (WithConv (M →ₗ[R] R)):=
 b.dualBasis.map (WithConv.linearEquiv _ _).symm
private lemma repr_db (b:Basis ι R M) (x) (k:ι):
  (db b).repr x k=x.ofConv (b k):=by
 simp [db,Basis.dualBasis_repr]
private lemma repr_db_mul [Coalgebra R M] (b:Basis ι R M) (i j k:ι):
  (db b).repr (db b i*db b j) k =
   (b.tensorProduct b).repr (Coalgebra.comul (b k)) (i,j):=by
 rw [repr_db,repr_tensor,db,Basis.map_apply,Basis.map_apply]
 rfl
end AffCoalgebra
open AffCoalgebra in
lemma exists_dualTable (G:GS R) [G.Aff] (b:Basis ι R G.Func):
  ∃ (A:Type) (_:CommRing A) (_:Algebra R A) (d:Basis ι R A),DualTable G b d:=by
 classical
 let:=coord G
 have:=coord_comm G
 refine ⟨WithConv (G.Func →ₗ[R] R),inferInstance,inferInstance,db b, ?_, ?_⟩
 · intro k
   rw [repr_db]
   rfl
 intro T _ a x y k
 let:=a.toAlgebra
 change G.evalPts (S:=T) (x+y) (b k)=_
 rw [← delta_add,AlgHom.comp_apply,
   ← (b.tensorProduct b).sum_repr (delta G (b k)),
   Fintype.sum_prod_type,map_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [map_sum]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [map_smul,Algebra.smul_def,Basis.tensorProduct_apply,
   repr_db_mul,mul_comm]
 rfl
section
open CategoryTheory
variable {G:GS R}
omit [Fintype ι] in
lemma exists_bcBasis (G:GS R) [G.Aff] (b:Basis ι R G.Func) (a:R →+* S):
  ∃ b':Basis ι S (G.bc a).Func, ∀ i,b' i=G.funcBc a (b i):=by
 let:=a.toAlgebra
 refine ⟨(b.baseChange S).map (G.space.tensorFuncBc S).toLinearEquiv,fun i => ?_⟩
 erw [Basis.map_apply,AlgEquiv.toLinearEquiv_apply,Basis.baseChange_apply,
   Sch.tensorFuncBc_tmul,one_smul]
 rfl
lemma sum_eval_unique [G.Aff] (b:Basis ι R G.Func) (a:R →+* S)
  {u v:ι → S}
  (h : ∀ {T} [CommRing T] (g:S →+* T) (x:G.pt (g.comp a)),
   ∑ i,G.eval x (b i)*g (u i) = ∑ i,G.eval x (b i)*g (v i))
  (i:ι):u i=v i:=by
 obtain ⟨b',hb⟩:=exists_bcBasis G b a
 have hs : ∑ j,u j•b' j = ∑ j,v j•b' j:=by
  refine func_ext (G:=G.bc a) ?_
  intro T _ g x
  simp only [hb,map_sum,Algebra.smul_def,map_mul,eval_algebraMap,eval_funcBc]
  simpa only [mul_comm (g _)] using h g x
 exact (Fintype.linearIndependent_iffₛ.mp b'.linearIndependent) u v hs i
lemma sum_eval_unique₂ [G.Aff] (b:Basis ι R G.Func) (a:R →+* S)
  {u v:ι → ι → S}
  (h : ∀ {T} [CommRing T] (g:S →+* T) (x y:G.pt (g.comp a)),
   ∑ i, ∑ j,G.eval x (b i)*(G.eval y (b j)*g (u i j)) =
   ∑ i, ∑ j,G.eval x (b i)*(G.eval y (b j)*g (v i j)))
  (i j:ι):u i j=v i j:=by
 refine sum_eval_unique b a (u:=u i) (v:=v i) ?_ j
 intro T _ g y
 set c:=fun (z:ι → ι → S) i => ∑ j,G.eval y (b j)*g (z i j)
 refine sum_eval_unique b (g.comp a) (u:=c u) (v:=c v) ?_ i
 intro U _ k x
 have eval_y (j):G.eval (f:=(k.comp g).comp a) (G.map k rfl y) (b j) =
   k (G.eval y (b j)):=G.eval_map_apply k _ y (b j)
 simpa [c,Finset.mul_sum,eval_y] using h (k.comp g) x (G.map k rfl y)
namespace DualTable
variable {b:Basis ι R G.Func}
variable {A:Type} [CommRing A] [Algebra R A] {d:Basis ι R A}
variable (tb:DualTable G b d)
section
variable [Algebra R S]
def val (b:Basis ι R G.Func) (d:Basis ι R A)
  (u:A →ₗ[R] S) (g:S →+* T) (x:G.pt (g.comp (algebraMap R S))):T:=
 ∑ k,G.eval x (b k)*g (u (d k))
private lemma val_eval (d:Basis ι R A) (u:A →ₗ[R] S) (g:S →+* T) (z:A):
  g (u z) = ∑ k,(g.comp (algebraMap R S)) (d.repr z k)*g (u (d k)):=by
 conv_lhs => rw [← d.sum_repr z]
 simp only [map_sum,map_smul]
 simp [Algebra.smul_def]
include tb
lemma val_zero (u:A →ₗ[R] S) (g:S →+* T):
  val b d u g 0=g (u 1):=by
 rw [val_eval d u g 1,val]
 let a:=g.comp (algebraMap R S)
 have h:a.comp (.id R)=a:=rfl
 rw [← map_zero (G.map a h)]
 refine Finset.sum_congr rfl fun j _ => ?_
 exact congrArg (· * g (u (d j))) ((G.eval_map_apply a h 0 (b j)).trans (congrArg a (tb.zero j)))
lemma val_add (u:A →ₗ[R] S) (g:S →+* T) (x y):
  val b d u g (x+y) = ∑ i, ∑ j,
   G.eval x (b i)*(G.eval y (b j)*g (u (d i*d j))):=by
 simp only [val,tb.add,Finset.sum_mul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [val_eval d u g (d i*d j)]
 simp only [Finset.mul_sum,mul_assoc]
omit tb in
lemma val_mul (u:A →ₗ[R] S) (g:S →+* T) (x y):
  val b d u g x*val b d u g y = ∑ i, ∑ j,
   G.eval x (b i)*(G.eval y (b j)*g (u (d i)*u (d j))):=by
 simp only [val,Finset.sum_mul]
 simp only [Finset.mul_sum,map_mul,mul_assoc]
 refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
 rw [mul_left_comm (g _)]
lemma exists_char (u:A →ₐ[R] S):
    ∃ χ:G.bc (algebraMap R S) ⟶ Gm S, ∀ {T} [CommRing T] (g:S →+* T) (x),
      (χ.app g x).toMul.val=val b d u.toLinearMap g x:=by
  let t:=u.toLinearMap
  have one {T} [CommRing T] (g:S →+* T):val b d t g 0=1:=by
    simp [tb.val_zero,t]
  have mul {T} [CommRing T] (g:S →+* T) (x y):
      val b d t g (x+y)=val b d t g x*val b d t g y:=by
    simp [tb.val_add,val_mul,t]
  refine ⟨{ app:=fun g => ?_,naturality := ?_ }, ?_⟩
  · refine { toFun:=fun x => .ofMul ⟨val b d t g x,val b d t g (-x),
                by rw [← mul,add_neg_cancel,one],
                by rw [← mul,neg_add_cancel,one]⟩,
             map_zero':=Units.ext (one g),
             map_add':=fun x y => Units.ext (mul g x y) }
  · intro T U _ _ g k i h x
    subst k
    apply Additive.toMul.injective
    apply Units.ext
    change val b d t (i.comp g) (G.map i rfl x)=i (val b d t g x)
    simp [val]
  · intro; intros; rfl
variable [G.Aff]
omit tb in
lemma exists_val (b:Basis ι R G.Func) (d:Basis ι R A)
  (χ:G.bc (algebraMap R S) ⟶ Gm S):
  ∃ t:A →ₗ[R] S, ∀ {T} [CommRing T] (g:S →+* T) (x),
   (χ.app g x).toMul.val=val b d t g x:=by
 let H:=G.bc (algebraMap R S)
 let z:H.Func:=(χ.onPts _ H.gpt).toMul.val
 obtain ⟨b',hb⟩:=exists_bcBasis G b (algebraMap R S)
 refine ⟨d.constr R (fun i => b'.repr z i), ?_⟩
 intro T _ g x
 have hz:(χ.app g x).toMul.val=H.eval x z:=by
  have:=χ.naturality (H.eval x) (eval_over x) H.gpt
  rw [map_eval_gpt] at this
  exact congrArg (fun e => e.toMul.val) this
 rw [hz]
 conv_lhs => rw [← b'.sum_repr z]
 simp only [val,Basis.constr_basis]
 simp only [H,hb,map_sum,Algebra.smul_def,map_mul,eval_algebraMap,eval_funcBc]
 exact Finset.sum_congr rfl fun i _ => mul_comm _ _
lemma existsUnique_algHom (χ:G.bc (algebraMap R S) ⟶ Gm S):
  ∃! u:A →ₐ[R] S, ∀ {T} [CommRing T] (g:S →+* T) (x),
   (χ.app g x).toMul.val=val b d u.toLinearMap g x:=by
 obtain ⟨t,ht⟩:=exists_val b d χ
 have one:t 1=1:=by
  have e:=ht (.id S) 0
  rw [tb.val_zero,map_zero] at e
  exact e.symm
 have mul:(LinearMap.mul R A).compr₂ t=(LinearMap.mul R S).compl₁₂ t t:=by
  refine d.ext fun i => d.ext fun j => ?_
  refine sum_eval_unique₂ b (algebraMap R S)
   (u:=fun i j => t (d i*d j)) (v:=fun i j => t (d i)*t (d j)) ?_ i j
  intro T _ g x y
  erw [← tb.val_add, ← val_mul, ← ht, ← ht, ← ht,
    map_add (χ.app g) x y]
  rfl
 refine ⟨.ofLinearMap t one (fun x y =>
  DFunLike.congr_fun (DFunLike.congr_fun mul x) y),ht, ?_⟩
 intro u hu
 apply AlgHom.toLinearMap_injective
 exact d.ext fun i => sum_eval_unique b (algebraMap R S)
  (u:=fun i => u (d i)) (v:=fun i => t (d i))
  (fun g x => (hu g x).symm.trans (ht g x)) i
end
variable [G.Aff]
include tb in
lemma exists_equiv (a:R →+* S):
  ∃ e:(G.bc a ⟶ Gm S) ≃ (Sch.spec (algebraMap R A)).pt a,
   ∀ χ {T} [CommRing T] (g:S →+* T) (x),
   (χ.app g x).toMul.val = ∑ i,
    G.eval (f:=g.comp a) x (b i)*g ((e χ).val (d i)):=by
 let:=a.toAlgebra
 choose f h using fun (χ:G.bc a ⟶ Gm S) => tb.existsUnique_algHom χ
 have bij:Function.Bijective f:=by
  constructor
  · intro χ ψ eq
    apply GS.hom_ext; intro T _ g x
    apply Additive.toMul.injective
    exact Units.ext (by erw [(h χ).1,(h ψ).1,eq])
  · intro u
    obtain ⟨χ,hχ⟩:=tb.exists_char u
    exact ⟨χ,((h χ).2 u hχ).symm⟩
 let e:(A →ₐ[R] S) ≃ (Sch.spec (algebraMap R A)).pt a:=
  { toFun u:=⟨u.toRingHom,u.comp_algebraMap⟩
    invFun v:={ v.val with commutes':=DFunLike.congr_fun v.property }
    left_inv _:=rfl
    right_inv _:=rfl }
 exact ⟨(Equiv.ofBijective f bij).trans e,fun χ => (h χ).1⟩
def equiv (tb:DualTable G b d) (a:R →+* S):
  (G.bc a ⟶ Gm S) ≃ (Sch.spec (algebraMap R A)).pt a:=
 (tb.exists_equiv a).choose
lemma char_val {a:R →+* S} (χ:G.bc a ⟶ Gm S) (g:S →+* T) (x):
  (χ.app g x).toMul.val = ∑ i,
   G.eval (f:=g.comp a) x (b i)*g ((tb.equiv a χ).val (d i)):=
 (tb.exists_equiv a).choose_spec χ g x
omit [Fintype ι] [G.Aff] in
private lemma pt_ext (d:Basis ι R A) {a:R →+* S}
  {u v:(Sch.spec (algebraMap R A)).pt a}
  (h : ∀ i,u.val (d i)=v.val (d i)):u=v:=by
 let:=a.toAlgebra
 let u':A →ₐ[R] S:={ u.val with commutes':=DFunLike.congr_fun u.property }
 let v':A →ₐ[R] S:={ v.val with commutes':=DFunLike.congr_fun v.property }
 have e:u'=v':=AlgHom.toLinearMap_injective (d.ext h)
 exact Subtype.ext (congrArg AlgHom.toRingHom e)
lemma naturality {a:R →+* S} (χ:G.bc a ⟶ Gm S) (g:S →+* T):
  tb.equiv (g.comp a) (χ.bc g) =
   (Sch.spec (algebraMap R A)).map g rfl (tb.equiv a χ):=by
 refine pt_ext d (fun i => sum_eval_unique b (g.comp a)
  (u:=fun i => (tb.equiv (g.comp a) (χ.bc g)).val (d i))
  (v:=fun i => g ((tb.equiv _ χ).val (d i))) ?_ i)
 intro U _ k x
 exact (tb.char_val (a:=g.comp a) (χ.bc g) k x).symm.trans (tb.char_val χ (k.comp g) x)
end DualTable
end
end BSD.Common.GS
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {K:Type} [Field K]
lemma sd_minimal {X Y Z:Scheme.{0}} (f:X ⟶ Y) (i:Y ⟶ Z) [IsClosedImmersion i]
  (h:i.ker=(f ≫ i).ker):
  IsSchemeTheoreticallyDominant f:=by
 have:IsIso f.imageι:=by
  refine IsClosedImmersion.isIso_of_ker_eq (f.imageι ≫ i) i _ rfl ?_
  refine le_antisymm ?_ (Scheme.Hom.le_ker_comp _ _)
  calc
   _≤(f.toImage ≫ f.imageι ≫ i).ker:=Scheme.Hom.le_ker_comp _ _
   _=_:=by rw [← Category.assoc,f.toImage_imageι, ← h]
 exact ⟨f.ker.ker_subschemeι.symm.trans f.imageι.ker_eq_bot_of_isIso⟩
lemma sd_toImage {X Y:Scheme.{0}} (f:X ⟶ Y):
  IsSchemeTheoreticallyDominant f.toImage:=by
 apply sd_minimal _ f.imageι
 rw [f.toImage_imageι,f.ker.ker_subschemeι]
namespace Sch
variable {X Y Z W:Sch R}
instance:MorphismProperty.RespectsIso (@IsSchemeTheoreticallyDominant):=
 .mk _ (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance)
lemma exists_image (u:X ⟶ Y):
  ∃ (Z:Sch R) (q:X ⟶ Z) (i:Z ⟶ Y),
   IsSchemeTheoreticallyDominant q.scheme.left ∧
   IsClosedImmersion i.scheme.left∧q ≫ i=u:=
 u.factor_of_scheme _ _ (sd_toImage _) inferInstance u.scheme.left.toImage_imageι
lemma sd_of_comp (u:X ⟶ Y) (v:Y ⟶ Z)
  (h:IsSchemeTheoreticallyDominant (u ≫ v).scheme.left):
  IsSchemeTheoreticallyDominant v.scheme.left:=by
 constructor
 apply bot_unique
 rw [← h.ker_eq_bot,scheme_comp,Over.comp_left]
 exact Scheme.Hom.le_ker_comp _ _
lemma isIso_of_sd (i:Y ⟶ Z) [IsClosedImmersion i.scheme.left]
  [IsSchemeTheoreticallyDominant i.scheme.left]:IsIso i:=
 (isIso_scheme_iff _).mp (IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (Scheme.Hom.ker_eq_bot _))
lemma lift_sd (q:W ⟶ X) [IsSchemeTheoreticallyDominant q.scheme.left]
  (i:Y ⟶ Z) [IsClosedImmersion i.scheme.left]
  (u:W ⟶ Y) (v:X ⟶ Z) (e:u ≫ i=q ≫ v):
  ∃ w:X ⟶ Y,w ≫ i=v:=by
 have H:=fiberSquare i v
 obtain ⟨t,-,ht⟩:=H.pb.exists_lift u q e
 have:=sd_of_comp t _ (by rw [ht]; infer_instance)
 have:IsClosedImmersion (fiberSnd i v).scheme.left:=
  MorphismProperty.of_isPullback H.scheme inferInstance
 have:=isIso_of_sd (fiberSnd i v)
 exact ⟨_ ≫ fiberFst i v,by rw [Category.assoc,H.w]; exact IsIso.inv_hom_id_assoc _ _⟩
def cross (u:W ⟶ Y) (v:X ⟶ Z):W.prod X ⟶ Y.prod Z:=
 prodLift (prodFst W X ≫ u) (prodSnd W X ≫ v)
lemma cross_left (u:W ⟶ Y) (X:Sch R):
  PtPullback (prodFst W X) (cross u (𝟙 X)) u (prodFst Y X) where
 w:=rfl
 ext h k:=Prod.ext h (by have:=congrArg Prod.snd k; exact this)
 lift w y h:=⟨(w,y.2),rfl,Prod.ext h rfl⟩
lemma cross_right (W:Sch R) (v:X ⟶ Z):
  PtPullback (prodSnd W X) (cross (𝟙 W) v) v (prodSnd W Z) where
 w:=rfl
 ext h k:=Prod.ext (by have:=congrArg Prod.fst k; exact this) h
 lift x z h:=⟨(z.1,x),rfl,Prod.ext rfl h⟩
lemma cross_sd {X Y Z W:Sch K} (u:W ⟶ Y) (v:X ⟶ Z)
  [IsSchemeTheoreticallyDominant u.scheme.left] [QuasiCompact u.scheme.left]
  [IsSchemeTheoreticallyDominant v.scheme.left] [QuasiCompact v.scheme.left]:
  IsSchemeTheoreticallyDominant (cross u v).scheme.left:=by
 rw [show cross u v=cross u (𝟙 X) ≫ cross (𝟙 Y) v from rfl,scheme_comp,Over.comp_left]
 have:Flat (prodFst Y X).scheme.left:=prodFst_prop _ inferInstance
 have:Flat (prodSnd Y Z).scheme.left:=prodSnd_prop _ inferInstance
 have:=IsSchemeTheoreticallyDominant.of_isPullback (cross_left u X).scheme
 have:=IsSchemeTheoreticallyDominant.of_isPullback (cross_right Y v).scheme
 infer_instance
end Sch
namespace GS
variable {G H A:GS R} {X:Sch R}
private lemma induced_group {α β:Type} [AddCommGroup β] (i:α → β)
  (hi:Function.Injective i) (hn:Nonempty α)
  (hs : ∀ x y,i x-i y∈Set.range i):
  ∃ _:AddCommGroup α, ∀ x y,i (x+y)=i x+i y:=by
 let L:=AddSubgroup.ofSub (Set.range i) (Set.range_nonempty _) (by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw [← sub_eq_add_neg]; exact hs x y)
 let e:α ≃ L:=Equiv.ofInjective i hi
 let:=e.addCommGroup
 exact ⟨e.addCommGroup,fun x y ↦ congrArg Subtype.val (e.addEquiv.map_add x y)⟩
lemma of_subgroup (i:X ⟶ G.space) [Mono i]
  (hn:Nonempty (X.pt (RingHom.id R)))
  (hs : ∀ {S} [CommRing S] (f:R →+* S) (x y:X.pt f),
   @Sub.sub (G.pt f) _ (i.app f x) (i.app f y)∈Set.range (i.app f)):
  ∃ (A:GS R) (j:A ⟶ G),
   (⟨X,i⟩:Σ X:Sch R,X ⟶ G.space)=⟨A.space,j.space⟩:=by
 choose g hg using fun {S} [CommRing S] (f:R →+* S) ↦
  induced_group (β:=G.pt f) (i.app f)
   ((Sch.mono_iff_app _).mp inferInstance f) (hn.map (X.map f rfl)) (hs f)
 let A:GS R:=
  { pt:=X.pt
    group:=g
    map:=fun {S T} _ _ {a b} j h ↦ AddMonoidHom.mk' (X.map j h) (fun x y ↦ by
     apply (Sch.mono_iff_app i).mp inferInstance b
     rw [hg,i.naturality,i.naturality,i.naturality,hg]
     exact map_add (G.map j h) _ _)
    representable:=X.representable }
 exact ⟨A,homOfAdd i hg,rfl⟩
def diffHom (G:GS R):G.space.prod G.space ⟶ G.space:=
 (prodFst G G-prodSnd G G).space
lemma of_subgroup_diff (i:X ⟶ G.space) [Mono i]
  (hn:Nonempty (X.pt (RingHom.id R))) (d:X.prod X ⟶ X)
  (h:d ≫ i=Sch.cross i i ≫ G.diffHom):
  ∃ (A:GS R) (j:A ⟶ G),
   (⟨X,i⟩:Σ X:Sch R,X ⟶ G.space)=⟨A.space,j.space⟩:=
 of_subgroup i hn fun f x y ↦ ⟨_,congr(($h).app f (x,y))⟩
lemma lift_space_mono (u:G ⟶ H) (i:A ⟶ H) [Mono i] (v:G.space ⟶ A.space)
  (e:v ≫ i.space=u.space):
  ∃ q:G ⟶ A,q.space=v∧q ≫ i=u:=by
 have h {S} [CommRing S] (f:R →+* S) (x:G.pt f):
   i.app f (spaceApp v f x)=u.app f x:=congr(($e).app f x)
 refine ⟨homOfAdd v ?_,rfl,hom_ext h⟩
 intro S _ f x y
 apply (mono_iff_app i).mp inferInstance f
 rw [h,map_add,map_add,h,h]
lemma exists_schematic_image {G H:GS K} (u:G ⟶ H) [QuasiCompact u.scheme.left]:
  ∃ (A:GS K) (q:G ⟶ A) (i:A ⟶ H),
   IsSchemeTheoreticallyDominant q.scheme.left∧IsClosedImmersion i.scheme.left ∧
   q ≫ i=u:=by
 obtain ⟨X,v,i,hv,hi,e⟩:=Sch.exists_image u.space
 have:QuasiCompact (v.scheme.left ≫ i.scheme.left):=by
  rw [← Over.comp_left, ← Sch.scheme_comp,e]
  infer_instance
 have:=QuasiCompact.of_comp v.scheme.left i.scheme.left
 have:=Sch.cross_sd v v
 obtain ⟨d,hd⟩:=Sch.lift_sd (Sch.cross v v) i (G.diffHom ≫ v)
  (Sch.cross i i ≫ H.diffHom) (by
   change (G.diffHom ≫ (v ≫ i))=Sch.cross (v ≫ i) (v ≫ i) ≫ H.diffHom
   rw [e]
   exact Sch.hom_ext fun a x ↦ by
    change G.pt a×G.pt a at x
    exact map_sub (u.app a) x.1 x.2)
 have:Mono i:=(Sch.mono_scheme_iff _).mp inferInstance
 obtain ⟨A,j,e'⟩:=of_subgroup_diff i ⟨v.app _ (0:G.pts K)⟩ d hd
 cases e'
 have:Mono j:=(mono_scheme_iff _).mp inferInstance
 obtain ⟨q,rfl,h⟩:=lift_space_mono u j v e
 exact ⟨A,q,j,hv,hi,h⟩
end GS
lemma Sch.separated_iff (X:Sch R):
  IsSeparated X.scheme.hom ↔ IsClosedImmersion X.diagonal.scheme.left:=by
 refine ⟨fun _ ↦ X.diagonal_isClosedImmersion,fun _ ↦ ⟨?_⟩⟩
 let e:=(isPullback_prod X X).isoPullback
 have:X.diagonal.scheme.left ≫ e.hom=pullback.diagonal X.scheme.hom:=by
  apply pullback.hom_ext
  · rw [Category.assoc,(isPullback_prod X X).isoPullback_hom_fst,diagonal_fst,
     pullback.diagonal_fst]
  · rw [Category.assoc,(isPullback_prod X X).isoPullback_hom_snd,
     ← Over.comp_left, ← scheme_comp,pullback.diagonal_snd]
    change (𝟙 X:X ⟶ X).scheme.left=_
    rw [scheme_id]
    rfl
 rw [← this]; infer_instance
lemma Sch.closedImmersion_section {X Y:Sch K} (u:X ⟶ Y) [IsIso X.scheme.hom]:
  IsClosedImmersion u.scheme.left:=by
 rw [← MorphismProperty.cancel_left_of_respectsIso (@IsClosedImmersion)
  (inv X.scheme.hom)]
 exact isClosedImmersion_of_comp_eq_id Y.scheme.hom _ (by simp)
namespace GS
lemma separated_of_unit (G:GS R)
  (h:IsClosedImmersion (0:trivial R ⟶ G).scheme.left):G.Separated:=by
 have pb:Sch.PtPullback G.space.diagonal (Sch.toTrivial G.space) G.diffHom
   (0:trivial R ⟶ G).space:={
  w:=Sch.hom_ext fun a x ↦ by
   change G.pt a at x
   exact sub_self x
  ext:=fun h _ ↦ (Prod.mk.inj h).1
  lift:=by
   intro S _ f x t h
   change G.pt f×G.pt f at x
   change x.1-x.2=0 at h
   have e:=sub_eq_zero.mp h
   exact ⟨x.1,Prod.ext rfl e,rfl⟩ }
 exact ⟨G.model,G.space.separated_iff.mpr
  (MorphismProperty.of_isPullback pb.scheme.flip h)⟩
lemma separated_field (G:GS K):G.Separated:=by
 apply separated_of_unit
 have:IsIso (trivial K).space.scheme.hom:=Sch.trivial_isIso
 exact Sch.closedImmersion_section _
end GS
end BSD.Common
end CurveBSD
end
namespace CurveBSD.BSD.Common.LineBundle
open Module TensorProduct
section
variable {R S A B C:Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R S] {X:Sch R} {L:LineBundle X}
namespace Coeff
variable {ι:Type*} (b:Basis ι R S)
variable {f:R →+* A} {g:R →+* B}
def IsAt (s:(L.bc (algebraMap R S)).Section) (x:X.pt f) (c:ι →₀ L.fiber x):Prop:=
 ∀ ⦃C:Type⦄ [CommRing C] (r:S →+* C) (i:A →+* C)
  (h:i.comp f=r.comp (algebraMap R S))
  (y:(X.bc (algebraMap R S)).pt r) (e:X.map i h x=y),
  s.app y=c.sum fun j z => r (b j)•L.map i h e z
lemma IsAt.map {s:(L.bc (algebraMap R S)).Section} {x:X.pt f} {c:ι →₀ L.fiber x}
  (hc:IsAt b s x c)
  (k:A →+* B) (hk:k.comp f=g) {z:X.pt g} (ez:X.map k hk x=z):
  IsAt b s z (c.mapRange (L.map k hk ez) (map_zero _)):=by
 intro C _ r i h y e
 rw [Finsupp.sum_mapRange_index (by simp)]
 simpa only [L.map_map] using hc r (i.comp k) (ringHom_triangle hk h) y (point_triangle ez e)
open Algebra.TensorProduct in
lemma existsUnique (s:(L.bc (algebraMap R S)).Section) (x:X.pt f):
  ∃! c,IsAt b s x c:=by
 classical
 let:=f.toAlgebra
 let r:=(includeRight:S →ₐ[R] A ⊗[R] S).toRingHom
 let i:=algebraMap A (A ⊗[R] S)
 have h:i.comp f=r.comp (algebraMap R S):=by
  ext t
  exact ((includeLeft:A →ₐ[R] A ⊗[R] S).commutes t).trans
   ((includeRight:S →ₐ[R] A ⊗[R] S).commutes t).symm
 let y:(X.bc (algebraMap R S)).pt r:=X.map i h x
 let E:=(L.map i h (x:=x) rfl).baseEquiv
 let F:=(equivFinsuppOfBasisLeft (N:=L.fiber x) (b.baseChange A)).symm
 have EF (c:ι →₀ L.fiber x):
   E (F c)=c.sum fun j z => r (b j)•L.map i h rfl z:=by
  simp [E,F,Finsupp.sum]
  rfl
 obtain ⟨u,hu⟩:=E.surjective (s.app y)
 obtain ⟨c,rfl⟩:=F.surjective u
 refine ⟨c, ?_,fun c' hc' => F.injective (E.injective ?_)⟩
 · intro C _ r' i' h' y' e'
   have : ∃ k:A ⊗[R] S →+* C,k.comp r=r'∧k.comp i=i':=by
    let:=(i'.comp f).toAlgebra
    let a:A →ₐ[R] C:=⟨i',fun _ => rfl⟩
    let d:S →ₐ[R] C:=⟨r',fun t => congr($h'.symm t)⟩
    refine ⟨(Algebra.TensorProduct.lift a d (fun _ _ => Commute.all ..)).toRingHom, ?_, ?_⟩
    · ext; simp [r,d]
    · ext t
      change Algebra.TensorProduct.lift a d (fun _ _ => Commute.all ..) (t ⊗ₜ[R] 1)=_
      simp [a]
   obtain ⟨k,rfl,rfl⟩:=this
   have ey:X.map k rfl y=y':=(X.map_map ..).trans e'
   have en:L.map k rfl ey (s.app y)=s.app y':=s.naturality k rfl ey
   rw [← en, ← hu,EF]
   simp [Finsupp.sum]
   apply Finset.sum_congr rfl
   intro j _
   exact congrArg (k (r (b j)) • ·) (L.map_map i h rfl k rfl ey (c j))
 · rw [hu,EF]
   exact (hc' r i h y rfl).symm
variable (s:(L.bc (algebraMap R S)).Section)
def atPoint (x:X.pt f):ι →₀ L.fiber x:=(existsUnique b s x).exists.choose
lemma isAt (x:X.pt f):IsAt b s x (atPoint b s x):=(existsUnique b s x).exists.choose_spec
def coeff (j:ι):L.Section where
 app x:=atPoint b s x j
 naturality i h e:=
  DFunLike.congr_fun ((existsUnique b s _).unique ((isAt b s _).map b i h e) (isAt b s _)) j
lemma reconstruct (t:Finset ι) (hs:Function.support (coeff b s)⊆t):
  s = ∑ j∈t,b j•(coeff b s j).bc _:=by
 apply Section.ext; intro A _ r x
 change _=((L.bc _).evalSection x) _
 rw [isAt b s x r (.id A) rfl x (X.map_id x)]
 have hx:(atPoint b s x).support⊆t:=by
  intro j hj; apply hs
  intro hz
  exact (Finsupp.mem_support_iff.mp hj) (congr((Section.app $hz) x))
 rw [Finsupp.sum_of_support_subset _ hx _ (by simp),map_sum]
 simp
 rfl
lemma finite [IsArtinian R L.Section]:(Function.support (coeff b s)).Finite:=by
 suffices ∀ N:Submodule R L.Section,
  {j | coeff b s j≠0∧coeff b s j∈N}.Finite by
   exact (this ⊤).subset (fun j hj => ⟨hj,True.intro⟩)
 apply IsArtinian.induction
 intro N ih
 by_cases hz : ∀ j,coeff b s j∈N → coeff b s j=0
 · exact Set.finite_empty.subset (fun j hj => hj.1 (hz j hj.2))
 push Not at hz
 obtain ⟨j,hj,hj'⟩:=hz
 have hj'':=mt Section.ext hj'
 push Not at hj''
 obtain ⟨A,_,f,x,hx⟩:=hj''
 let M:=LinearMap.ker (L.evalSection x)
 have lt:N⊓M<N:=lt_of_le_not_ge inf_le_left (fun le => hx (le hj).2)
 refine ((ih _ lt).union (atPoint b s x).support.finite_toSet).subset ?_
 rintro k ⟨hk,hk'⟩
 by_cases h:coeff b s k∈M
 · exact Or.inl ⟨hk,hk',h⟩
 · exact Or.inr (Finsupp.mem_support_iff.mpr h)
lemma unique (c:ι →₀ L.Section)
  (h:(c.sum fun j z => b j•z.bc (algebraMap R S))=0):c=0:=by
 apply Finsupp.ext; intro j; apply Section.ext; intro A _ f x
 have H:c.mapRange (L.evalSection x) (map_zero _)=0:=by
  refine (existsUnique b (0:(L.bc _).Section) x).unique ?_ ?_
  · intro C _ r i hi y e
    rw [Finsupp.sum_mapRange_index (by simp), ← h]
    change (L.bc _).evalSection y _=_
    rw [Finsupp.sum,Finsupp.sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change _=_•L.map i hi e ((c k).app x)
    rw [Section.naturality]
    rfl
  · intro C _ r i hi y e; simp
 exact DFunLike.congr_fun H j
end Coeff
variable (L S)
lemma exists_linear:
  ∃ F:S ⊗[R] L.Section →ₗ[S] (L.bc (algebraMap R S)).Section,
   ∀ s z,F (s ⊗ₜ[R] z)=s•z.bc _:=by
 let:=Module.compHom (L.bc (algebraMap R S)).Section (algebraMap R S)
 let:IsScalarTower R S (L.bc (algebraMap R S)).Section:=⟨fun r s z =>
  (congrArg (· • z) (Algebra.smul_def r s)).trans (mul_smul _ _ _)⟩
 let f:L.Section →ₗ[R] (L.bc (algebraMap R S)).Section:=
  { L.bcSection (algebraMap R S) with map_smul':=fun _ _ => rfl }
 exact ⟨f.liftBaseChange S,f.liftBaseChange_tmul S⟩
def bcLinear:S ⊗[R] L.Section →ₗ[S] (L.bc (algebraMap R S)).Section:=
 (L.exists_linear S).choose
@[simp] theorem bcLinear_tmul (s:S) (z:L.Section):
  L.bcLinear S (s ⊗ₜ[R] z)=s•z.bc _:=
 (L.exists_linear S).choose_spec _ _
variable [Module.Free R S]
lemma bcLinear_injective:Function.Injective (L.bcLinear S):=by
 rw [injective_iff_map_eq_zero]
 let b:=Module.Free.chooseBasis R S
 intro x hx
 obtain ⟨c,rfl⟩:=TensorProduct.eq_repr_basis_left b x
 rw [Coeff.unique b c (by simpa [Finsupp.sum] using hx)]
 simp
lemma bcLinear_surjective [IsArtinian R L.Section]:Function.Surjective (L.bcLinear S):=by
 intro s
 let b:=Module.Free.chooseBasis R S
 let t:=(Coeff.finite b s).toFinset
 exact ⟨∑ j∈t,b j ⊗ₜ[R] Coeff.coeff b s j,by
  simpa only [map_sum,bcLinear_tmul] using
   (Coeff.reconstruct b s t (by simp [t])).symm⟩
def bcEquiv [IsArtinian R L.Section]:
  S ⊗[R] L.Section ≃ₗ[S] (L.bc (algebraMap R S)).Section:=
 LinearEquiv.ofBijective _ ⟨L.bcLinear_injective S,L.bcLinear_surjective S⟩
@[simp] theorem bcEquiv_tmul [IsArtinian R L.Section] (s:S) (z:L.Section):
  L.bcEquiv S (s ⊗ₜ[R] z)=s•z.bc _:=
 L.bcLinear_tmul S _ _
end
variable {K S:Type} [Field K] [CommRing S] {X:Sch K} (L:LineBundle X)
variable (f:K →+* S) {ι:Type*}
lemma linearIndependent_bc_basis (b:Basis ι K L.Section):
  LinearIndependent S (fun i => (b i).bc f):=by
 let:=f.toAlgebra
 have e:(fun i => (b i).bc f)=L.bcLinear S∘b.baseChange S:=by
  funext i; simp
 rw [e,(L.bcLinear S).linearIndependent_iff
  (LinearMap.ker_eq_bot.mpr (L.bcLinear_injective S))]
 exact (b.baseChange S).linearIndependent
lemma linearIndependent_bc {v:ι → L.Section} (h:LinearIndependent K v):
  LinearIndependent S (fun i => (v i).bc f):=by
 have hs:LinearIndepOn K id (Set.range v):=h.linearIndepOn_id
 simpa only [Function.comp_def,Basis.extend_apply_self] using
  (L.linearIndependent_bc_basis f (Basis.extend hs)).comp
   (fun i => ⟨v i,hs.subset_extend _ ⟨i,rfl⟩⟩)
   (fun i j e => h.injective (congrArg Subtype.val e))
lemma bcSection_injective' [Nontrivial S]:
  Function.Injective (L.bcSection f):=by
 rw [injective_iff_map_eq_zero]
 intro s hs
 by_contra h
 exact (L.linearIndependent_bc f (v:=fun _:Unit => s)
  (linearIndependent_unique_iff.mpr h)).ne_zero () hs
lemma finite_of_bc [Nontrivial S] [Module.Finite S (L.bc f).Section]:
  Module.Finite K L.Section:=by
 have:=(L.linearIndependent_bc_basis f (Module.Free.chooseBasis K L.Section)).finite
 exact Module.Finite.of_basis (Module.Free.chooseBasis K L.Section)
variable [Module.Finite K L.Section]
def bcBasis (b:Basis ι K L.Section):Basis ι S (L.bc f).Section:=
 letI:=f.toAlgebra
 (b.baseChange S).map (L.bcEquiv S)
@[simp] theorem bcBasis_apply (b:Basis ι K L.Section) (i:ι):
  L.bcBasis f b i=(b i).bc f:=by
 let:=f.toAlgebra
 change ((b.baseChange S).map (L.bcEquiv S)) i=_
 simp
@[simp] theorem bcBasis_repr (b:Basis ι K L.Section) (s:L.Section) (i:ι):
  (L.bcBasis f b).repr (s.bc f) i=f (b.repr s i):=by
 let:=f.toAlgebra
 have hs:(L.bcEquiv S).symm (s.bc f)=1 ⊗ₜ[K] s:=by
  apply (L.bcEquiv S).injective
  rw [LinearEquiv.apply_symm_apply,bcEquiv_tmul,one_smul]
 change (b.baseChange S).repr ((L.bcEquiv S).symm (s.bc f)) i=_
 rw [hs,Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one]
 rfl
lemma finrank_bc' [Nontrivial S]:
  finrank S (L.bc f).Section=finrank K L.Section:=by
 rw [finrank_eq_card_basis (L.bcBasis f (Module.finBasis K L.Section)),Fintype.card_fin]
lemma span_bc':
  Submodule.span S (Set.range (L.bcSection f))=⊤:=by
 rw [eq_top_iff, ← (L.bcBasis f (Module.finBasis K L.Section)).span_eq]
 apply Submodule.span_mono
 rintro _ ⟨i,rfl⟩
 rw [bcBasis_apply]
 exact ⟨_,rfl⟩
end CurveBSD.BSD.Common.LineBundle
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2
structure Raw (G:Rig) extends Device.{0,0,0} G where
 [zero (A):Zero (pt A)]
 [lattice (A):Lattice (pt A)]
 [shifted (A):Shifted (pt A)]
 [loose (A):Loose (pt A)]
 [based (A):Based (pt A)]
 mass_eq (A):mass (pt A)=1
 act_zero {A B} (e:A ≅ B):act e 0=0
 act_sup {A B} (e:A ≅ B) (x y):act e (x⊔y)=act e x⊔act e y
 act_shift {A B} (e:A ≅ B) (t) (x):act e (shift t x)=shift t (act e x)
 ten_zero_zero (A B):ten (0:pt A) (0:pt B)=0
 sup_ten {A B} (x x':pt A) (y:pt B):ten (x⊔x') y=ten x y⊔ten x' y
 inf_ten {A B} (x x':pt A) (y:pt B):ten (x⊓x') y=ten x y⊓ten x' y
 shift_ten {A B} (t) (x:pt A) (y:pt B):ten (shift t x) y=shift t (ten x y)
 blk {A B C} (s:SumFrame A B C):pt A → pt B → pt C
 proj {A B C} (s:SumFrame A B C):pt C → pt A
 restr {A B C} (s:SumFrame A B C):pt C → pt B
 blk_zero {A B C} (s:SumFrame A B C):blk s 0 0=0
 blk_sup {A B C} (s:SumFrame A B C) (x x' y y'):
  blk s (x⊔x') (y⊔y')=blk s x y⊔blk s x' y'
 blk_inf {A B C} (s:SumFrame A B C) (x x' y y'):
  blk s (x⊓x') (y⊓y')=blk s x y⊓blk s x' y'
 blk_shift {A B C} (s:SumFrame A B C) (t x y):
  blk s (shift t x) (shift t y)=shift t (blk s x y)
 dist_blk_sq {A B C} (s:SumFrame A B C) (x y x' y'):
  dist (blk s x y) (blk s x' y')^2 =
   share A B*dist x x'^2+share B A*dist y y'^2
 blk_swap {A B C} (s:SumFrame A B C) (y x):
  blk s.swap y x=blk s x y
 blk_assoc {A B C D E F} (s:SumFrame D C F) (l:SumFrame A B D)
   (r:SumFrame B C E) (x y z):
  blk (s.assoc l r) x (blk r y z)=blk s (blk l x y) z
 act_mapIso_blk {A B C A' B' C'} (s:SumFrame A B C) (t:SumFrame A' B' C')
   (e:A ≅ A') (f:B ≅ B') (x y):
  act (s.mapIso t e f) (blk s x y)=blk t (act e x) (act f y)
 blk_ten {A B C D} (s:SumFrame A B C) (x y) (z:pt D):
  ten (blk s x y) z=blk (s.right D) (ten x z) (ten y z)
 shear_id {A C} (s:SumFrame A A C) {x y}:
  x≤y → act (s.shearIso (𝟙 A)) (blk s x y)=blk s x y
 le_upper {A B C} (s:SumFrame A B C) (z):
  z≤blk s (proj s z) (proj s.swap z)
 upper_le {A B C} (s:SumFrame A B C) (z x):
  blk s (proj s z) (proj s.swap z)≤z⊔blk s x (proj s.swap z)
 lower_le {A B C} (s:SumFrame A B C) (z):
  blk s (restr s.swap z) (restr s z)≤z
 le_lower {A B C} (s:SumFrame A B C) (z y):
  z⊓blk s (restr s.swap z) y≤blk s (restr s.swap z) (restr s z)
noncomputable instance projection2162L69p1:BsdAux.TypeOf (@Raw.zero) := @Raw.zero
noncomputable instance projection2162L69p2:BsdAux.TypeOf (@Raw.lattice) := @Raw.lattice
noncomputable instance projection2162L69p3:BsdAux.TypeOf (@Raw.shifted) := @Raw.shifted
noncomputable instance projection2162L69p4:BsdAux.TypeOf (@Raw.loose) := @Raw.loose
noncomputable instance projection2162L69p5:BsdAux.TypeOf (@Raw.based) := @Raw.based
namespace Raw
@[simp] theorem rewrite2162L77p1:BsdAux.TypeOf (@mass_eq) := @mass_eq
@[simp] theorem rewrite2162L77p2:BsdAux.TypeOf (@act_zero) := @act_zero
@[simp] theorem rewrite2162L77p3:BsdAux.TypeOf (@ten_zero_zero) := @ten_zero_zero
@[simp] theorem rewrite2162L77p4:BsdAux.TypeOf (@blk_zero) := @blk_zero
@[simp] theorem rewrite2162L77p5:BsdAux.TypeOf (@blk_swap) := @blk_swap
@[simp] theorem rewrite2162L77p6:BsdAux.TypeOf (@act_mapIso_blk) := @act_mapIso_blk
variable {G:Rig} {A B C D A' B' C':G} {X:Raw G}
@[simp] theorem act_le_iff (e:A ≅ B) (x y:X.pt A):
  (Device.act _ e x)≤(Device.act _ e y) ↔ x≤y:=by
 rw [← sup_eq_right, ← act_sup,Device.act_inj,sup_eq_right]
lemma act_mono (X:Raw G) (e:A ≅ B):Monotone (X.act e):=
 fun _ _ => (act_le_iff e _ _).mpr
def orderIso (X:Raw G) (e:A ≅ B):X.pt A ≃o X.pt B where
 toEquiv:=(X.iso e).toEquiv
 map_rel_iff':=act_le_iff e _ _
lemma act_inf (e:A ≅ B) (x y:X.pt A):
  (Device.act _ e (x⊓y))=(Device.act _ e x)⊓(Device.act _ e y):=
 (X.orderIso e).map_inf _ _
lemma ten_sup (x:X.pt A) (y y':X.pt B):
  (Device.ten _ x (y⊔y'))=(Device.ten _ x y)⊔(Device.ten _ x y'):=by
 apply X.act_injective (β_ _ _)
 simp [sup_ten,act_sup]
lemma ten_inf (x:X.pt A) (y y':X.pt B):
  (Device.ten _ x (y⊓y'))=(Device.ten _ x y)⊓(Device.ten _ x y'):=by
 apply X.act_injective (β_ _ _)
 simp [inf_ten,act_inf]
lemma ten_shift (x:X.pt A) (t) (y:X.pt B):
  (Device.ten _ x (shift t y))=shift t ((Device.ten _ x y)):=by
 apply X.act_injective (β_ _ _)
 simp [shift_ten,act_shift]
@[simp] theorem ten_le_left (x:X.pt A) (y y':X.pt B):
  (Device.ten _ x y)≤(Device.ten _ x y') ↔ y≤y':=by
 rw [← sup_eq_right, ← ten_sup,Device.ten_left_inj,sup_eq_right]
@[simp] theorem ten_le_right (x x':X.pt A) (y:X.pt B):
  (Device.ten _ x y)≤(Device.ten _ x' y) ↔ x≤x':=by
 rw [← sup_eq_right, ← sup_ten,Device.ten_right_inj,sup_eq_right]
lemma ten_mono {x x':X.pt A} {y y':X.pt B} (hx:x≤x') (hy:y≤y'):
  (Device.ten _ x y)≤(Device.ten _ x' y'):=
 ((ten_le_right ..).2 hx).trans ((ten_le_left ..).2 hy)
lemma ten_blk (s:SumFrame A B C) (x:X.pt D) (y z):
  (Device.ten _ x (Raw.blk _ s y z))=(Raw.blk _ (s.left D) (Device.ten _ x y) (Device.ten _ x z)):=by
 apply X.act_injective (β_ _ _)
 rw [Device.act_braid,blk_ten, ← s.braid,act_mapIso_blk,Device.act_braid,Device.act_braid]
private lemma act_triangle (x:X.pt A) (y:X.pt B):
  (Device.ten _ x ((Device.act _ (λ_ B) (((Device.ten _ 0 y))))))=(Device.ten _ ((Device.act _ (ρ_ A) (((Device.ten _ x 0))))) y):=by
 rw [← Device.act_whiskerLeft, ← Device.act_whiskerRight, ← Device.act_assoc, ← Device.act_trans]
 exact Device.act_congr (triangle ..) _
@[simp] theorem act_leftUnitor (x:X.pt A):(Device.act _ (λ_ A) (((Device.ten _ 0 x))))=x:=by
 simpa using act_triangle (0:X.pt A) x
@[simp] theorem act_rightUnitor (x:X.pt A):(Device.act _ (ρ_ A) (((Device.ten _ x 0))))=x:=by
 simpa using (act_triangle x (0:X.pt A)).symm
lemma vol_sub (x y:X.pt A):
  vol x-vol y=(dist (shift 1 x) y^2-dist x y^2-1)/2:=by
 rw [dist_sq_shift,mass_eq]
 ring
@[simp] theorem vol_act (e:A ≅ B) (x:X.pt A):vol ((Device.act _ e x))=vol x:=by
 have h:vol ((Device.act _ e x))-vol (X.act e 0)=vol x-vol (0:X.pt A):=by
  rw [vol_sub,vol_sub, ← act_shift,Device.dist_act,Device.dist_act]
 simpa using h
@[simp] theorem vol_ten (x:X.pt A) (y:X.pt B):
  vol ((Device.ten _ x y))=vol x+vol y:=by
 have h:vol ((Device.ten _ x y))-vol ((Device.ten _ (0:X.pt A) y))=vol x-vol (0:X.pt A):=by
  rw [vol_sub,vol_sub, ← shift_ten,Device.dist_ten_right,Device.dist_ten_right]
 have h':vol ((Device.ten _ (0:X.pt A) y))-vol ((Device.ten _ (0:X.pt A) (0:X.pt B))) =
   vol y-vol (0:X.pt B):=by
  rw [vol_sub,vol_sub, ← ten_shift,Device.dist_ten_left,Device.dist_ten_left]
 rw [ten_zero_zero,vol_zero,vol_zero,sub_zero,sub_zero] at h'
 rw [← h', ← sub_eq_iff_eq_add,h,vol_zero,sub_zero]
variable (s:SumFrame A B C)
@[simp] theorem vol_blk (x:X.pt A) (y:X.pt B):
  vol (Raw.blk _ s x y)=share A B*vol x+share B A*vol y:=by
 have h:vol (Raw.blk _ s x y)-vol (X.blk s 0 0) =
   share A B*(vol x-vol (0:X.pt A))+share B A*(vol y-vol (0:X.pt B)):=by
  rw [vol_sub,vol_sub,vol_sub, ← blk_shift,dist_blk_sq,dist_blk_sq]
  linarith only [add_share A B]
 simpa using h
@[simp] theorem blk_inj (x:X.pt A) (y:X.pt B) (x' y'):
  (Raw.blk _ s x y)=(Raw.blk _ s x' y') ↔ x=x'∧y=y':=by
 rw [← dist_eq_zero, ← sq_eq_zero_iff,dist_blk_sq,add_eq_zero_iff_of_nonneg,
  mul_eq_zero,or_iff_right (share_pos _ _).ne',mul_eq_zero,
  or_iff_right (share_pos _ _).ne',sq_eq_zero_iff,sq_eq_zero_iff,
  dist_eq_zero,dist_eq_zero]
 all_goals exact mul_nonneg (share_pos _ _).le (sq_nonneg _)
@[simp] theorem blk_le_iff (x:X.pt A) (y:X.pt B) (x' y'):
  (Raw.blk _ s x y)≤(Raw.blk _ s x' y') ↔ x≤x'∧y≤y':=by
 rw [← sup_eq_right, ← blk_sup,blk_inj,sup_eq_right,sup_eq_right]
lemma blk_mono {x x':X.pt A} {y y':X.pt B} (hx:x≤x') (hy:y≤y'):
  (Raw.blk _ s x y)≤(Raw.blk _ s x' y'):=
 (blk_le_iff s ..).2 ⟨hx,hy⟩
lemma proj_le_of {z:X.pt C} {x y} (h:z≤(Raw.blk _ s x y)):(Raw.proj _) s z≤x:=
 ((blk_le_iff s ..).mp <| (X.upper_le s z x).trans <|
  sup_le (h.trans (blk_mono s le_rfl le_sup_left)) (blk_mono s le_rfl le_sup_right)).1
lemma le_blk (z:X.pt C) (x y):
  z≤(Raw.blk _ s x y) ↔ (Raw.proj _) s z≤x∧(Raw.proj _) s.swap z≤y:=
 ⟨fun h => ⟨proj_le_of s h,proj_le_of s.swap ((X.blk_swap s y x).symm ▸ h)⟩,
  fun h => (X.le_upper s z).trans (blk_mono s h.1 h.2)⟩
lemma proj_mono (X:Raw G):Monotone (X.proj s):=
 fun _ _ h => proj_le_of s (h.trans (X.le_upper ..))
@[simp] theorem proj_blk (x:X.pt A) (y:X.pt B):(Raw.proj _) s (Raw.blk _ s x y)=x:=
 (proj_le_of s le_rfl).antisymm ((blk_le_iff s ..).mp (X.le_upper s _)).1
@[simp] theorem proj_swap_blk (x:X.pt A) (y:X.pt B):(Raw.proj _) s.swap (Raw.blk _ s x y)=y:=by
 rw [← blk_swap,proj_blk]
@[simp] theorem proj_zero (X:Raw G):X.proj s 0=0:=by
 rw [← X.blk_zero s,proj_blk]
lemma le_restr_of {z:X.pt C} {x y} (h:(Raw.blk _ s x y)≤z):y≤(Raw.restr _) s z:=
 ((blk_le_iff s ..).mp <| (le_inf ((blk_mono s inf_le_left le_rfl).trans h)
  (blk_mono s inf_le_right le_rfl)).trans (X.le_lower s z y)).2
lemma blk_le (z:X.pt C) (x y):
  (Raw.blk _ s x y)≤z ↔ x≤(Raw.restr _) s.swap z∧y≤(Raw.restr _) s z:=
 ⟨fun h => ⟨le_restr_of s.swap ((X.blk_swap s y x).symm ▸ h),le_restr_of s h⟩,
  fun h => (blk_mono s h.1 h.2).trans (X.lower_le s z)⟩
lemma restr_mono (X:Raw G):Monotone (X.restr s):=
 fun _ _ h => le_restr_of s ((X.lower_le ..).trans h)
@[simp] theorem restr_blk (x:X.pt A) (y:X.pt B):(Raw.restr _) s (Raw.blk _ s x y)=y:=
 ((blk_le_iff s ..).mp (X.lower_le s _)).2.antisymm (le_restr_of s le_rfl)
@[simp] theorem restr_swap_blk (x:X.pt A) (y:X.pt B):(Raw.restr _) s.swap (Raw.blk _ s x y)=x:=by
 rw [← blk_swap,restr_blk]
@[simp] theorem restr_zero (X:Raw G):X.restr s 0=0:=by
 rw [← X.blk_zero s,restr_blk]
lemma restr_le_proj (z:X.pt C):(Raw.restr _) s z≤(Raw.proj _) s.swap z:=
 ((blk_le_iff s ..).mp ((X.lower_le s z).trans (X.le_upper s z))).2
lemma restr_inf (z w:X.pt C):(Raw.restr _) s (z⊓w)=(Raw.restr _) s z⊓(Raw.restr _) s w:=
 (le_inf (X.restr_mono s inf_le_left) (X.restr_mono s inf_le_right)).antisymm
  (le_restr_of s (le_inf ((blk_mono s inf_le_left inf_le_left).trans (X.lower_le s z))
   ((blk_mono s inf_le_right inf_le_right).trans (X.lower_le s w))))
lemma sup_blk {z:X.pt C} {x y}
  (hx:x≤(Raw.proj _) s z) (hy:(Raw.proj _) s.swap z≤y):
  z⊔(Raw.blk _ s x y)=(Raw.blk _ s ((Raw.proj _) s z) y):=by
 apply (sup_le ((X.le_upper s z).trans (blk_mono s le_rfl hy)) (blk_mono s hx le_rfl)).antisymm
 have h:=sup_le_sup_right (X.upper_le s z x) (Raw.blk _ s x y)
 rw [← blk_sup,sup_eq_left.mpr hx,sup_eq_right.mpr hy,sup_assoc] at h
 rwa [sup_eq_right.mpr (blk_mono s le_rfl hy)] at h
lemma inf_blk {z:X.pt C} {x y}
  (hx:x≤(Raw.restr _) s.swap z) (hy:(Raw.restr _) s z≤y):
  z⊓(Raw.blk _ s x y)=(Raw.blk _ s x ((Raw.restr _) s z)):=by
 refine le_antisymm ?_ (le_inf ((blk_mono s hx le_rfl).trans (X.lower_le s z))
  (blk_mono s le_rfl hy))
 have h:=inf_le_inf_right (Raw.blk _ s x y) (X.le_lower s z y)
 rw [← blk_inf,inf_eq_right.mpr hx,inf_eq_left.mpr hy,inf_assoc] at h
 rwa [inf_eq_right.mpr (blk_mono s hx le_rfl)] at h
lemma window {z:X.pt C} {x x' y y'}
  (hl:(Raw.blk _ s x y)≤z) (hu:z≤(Raw.blk _ s x' y')):
  z⊔(Raw.blk _ s x y')=(Raw.blk _ s ((Raw.proj _) s z) y')∧z⊓(Raw.blk _ s x y')=(Raw.blk _ s x ((Raw.restr _) s z)):=
 ⟨sup_blk s (by simpa using X.proj_mono s hl) ((le_blk s ..).mp hu).2,
  inf_blk s ((blk_le s ..).mp hl).1 (by simpa using X.restr_mono s hu)⟩
lemma vol_grade (z:X.pt C):
  share A B*vol ((Raw.proj _) s z)+share B A*vol ((Raw.restr _) s z)=vol z:=by
 obtain ⟨h,k⟩:=window s (X.lower_le s z) (X.le_upper s z)
 have hv:=vol_modular z (Raw.blk _ s ((Raw.restr _) s.swap z) ((Raw.proj _) s.swap z))
 rw [h,k,vol_blk,vol_blk,vol_blk] at hv
 linarith only [hv]
lemma dist_grade_sq (z w:X.pt C):
  share A B*dist ((Raw.proj _) s z) ((Raw.proj _) s w)^2+share B A*dist ((Raw.restr _) s z) ((Raw.restr _) s w)^2 ≤
   dist z w^2:=by
 obtain ⟨h,k⟩:=window s ((X.lower_le s (z⊓w)).trans inf_le_left)
  ((show z≤z⊔w from le_sup_left).trans (X.le_upper s _))
 obtain ⟨h',k'⟩:=window s ((X.lower_le s (z⊓w)).trans inf_le_right)
  ((show w≤z⊔w from le_sup_right).trans (X.le_upper s _))
 let d:=(Raw.blk _ s ((Raw.restr _) s.swap (z⊓w)) ((Raw.proj _) s.swap (z⊔w)))
 have hd:=dist_sq_sort z d w d
 unfold d at hd
 rw [k,k',h,h',dist_blk_sq,dist_blk_sq,dist_self,dist_self,dist_self] at hd
 linarith only [hd]
lemma dist_proj (z w:X.pt C):
  share A B*dist ((Raw.proj _) s z) ((Raw.proj _) s w)≤dist z w:=by
 apply le_of_sq_le_sq _ dist_nonneg
 rw [mul_pow,sq (share _ _)]
 exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (share_pos _ _).le (share_lt_one _ _).le)
  (sq_nonneg _)).trans ((le_add_of_nonneg_right
   (mul_nonneg (share_pos _ _).le (sq_nonneg _))).trans (dist_grade_sq s z w))
lemma dist_restr (z w:X.pt C):
  share B A*dist ((Raw.restr _) s z) ((Raw.restr _) s w)≤dist z w:=by
 apply le_of_sq_le_sq _ dist_nonneg
 rw [mul_pow,sq (share _ _)]
 exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (share_pos _ _).le (share_lt_one _ _).le)
  (sq_nonneg _)).trans ((le_add_of_nonneg_left
   (mul_nonneg (share_pos _ _).le (sq_nonneg _))).trans (dist_grade_sq s z w))
lemma lipschitz_proj (X:Raw G):LipschitzWith
  ⟨(share A B)⁻¹,inv_nonneg.mpr (share_pos _ _).le⟩ (X.proj s):=
 LipschitzWith.of_dist_le_mul fun _ _ => (le_inv_mul_iff₀ (share_pos ..)).mpr (dist_proj s ..)
lemma lipschitz_restr (X:Raw G):LipschitzWith
  ⟨(share B A)⁻¹,inv_nonneg.mpr (share_pos _ _).le⟩ (X.restr s):=
 LipschitzWith.of_dist_le_mul fun _ _ => (le_inv_mul_iff₀ (share_pos ..)).mpr (dist_restr s ..)
lemma dist_blk_le (x:X.pt A) (y:X.pt B) (x' y'):
  dist (Raw.blk _ s x y) (Raw.blk _ s x' y') ≤ max (dist x x') (dist y y') := by
 apply le_of_sq_le_sq _ (le_max_of_le_left dist_nonneg)
 rw [dist_blk_sq, ← one_mul ((max ..)^2), ← add_share A B,add_mul]
 exact add_le_add
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (le_max_left ..) _)
   (share_pos _ _).le)
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (le_max_right ..) _)
   (share_pos _ _).le)
lemma lipschitz_blk (X:Raw G):
  LipschitzWith 1 (fun p:X.pt A×X.pt B => (Raw.blk _ s p.1 p.2)):=
 LipschitzWith.of_dist_le_mul fun p q => by rw [NNReal.coe_one,one_mul]; exact dist_blk_le ..
lemma continuous_blk (X:Raw G):
  Continuous (fun p:X.pt A×X.pt B => (Raw.blk _ s p.1 p.2)):=
 (X.lipschitz_blk s).continuous
lemma continuous_proj (X:Raw G):Continuous (X.proj s):=
 (X.lipschitz_proj s).continuous
lemma continuous_restr (X:Raw G):Continuous (X.restr s):=
 (X.lipschitz_restr s).continuous
lemma grade_map {G':Rig} {Y:Raw G'} {A' B' C':G'} (t:SumFrame A' B' C')
  (f:X.pt C → Y.pt C') (l:X.pt A → Y.pt A') (r:X.pt B → Y.pt B')
  (hs : ∀ z w,f (z⊔w)=f z⊔f w)
  (hi : ∀ z w,f (z⊓w)=f z⊓f w)
  (hb : ∀ x y,f (Raw.blk _ s x y)=(Raw.blk _ t (l x) (r y)))
  (z:X.pt C):
  (Raw.proj _) t (f z)=l ((Raw.proj _) s z)∧(Raw.restr _) t (f z)=r ((Raw.restr _) s z):=by
 have hm:Monotone f:=fun x y h => by
  rw [← sup_eq_right, ← hs,sup_eq_right.mpr h]
 have hl:=X.lower_le s z
 have hu:=X.le_upper s z
 obtain ⟨h1,h2⟩:=window s hl hu
 have hl':=hm hl
 have hu':=hm hu
 rw [hb] at hl' hu'
 obtain ⟨h3,h4⟩:=window t hl' hu'
 rw [← hb, ← hs,h1,hb,blk_inj] at h3
 rw [← hb, ← hi,h2,hb,blk_inj] at h4
 exact ⟨h3.1.symm,h4.2.symm⟩
private def shIso (X:Raw G) (A:G) (t:ℝ):X.pt A ≃o X.pt A where
 toFun:=shift t
 invFun:=shift (-t)
 left_inv _:=by simp
 right_inv _:=by simp
 map_rel_iff':=⟨fun h => by
  change shift t _ ≤ shift t _ at h
  simpa using shift_mono (le_refl (-t)) h,shift_mono le_rfl⟩
@[simp] theorem proj_shift (t:ℝ) (z:X.pt C):
  (Raw.proj _) s (shift t z)=shift t ((Raw.proj _) s z):=
 (grade_map s s (shift t) (shift t) (shift t) ((X.shIso C t).map_sup)
  ((X.shIso C t).map_inf) (fun _ _ => (X.blk_shift ..).symm) z).1
@[simp] theorem restr_shift (t:ℝ) (z:X.pt C):
  (Raw.restr _) s (shift t z)=shift t ((Raw.restr _) s z):=
 (grade_map s s (shift t) (shift t) (shift t) ((X.shIso C t).map_sup)
  ((X.shIso C t).map_inf) (fun _ _ => (X.blk_shift ..).symm) z).2
@[simp] theorem proj_mapIso (t:SumFrame A' B' C') (e:A ≅ A') (f:B ≅ B') (z:X.pt C):
  (Raw.proj _) t ((Device.act _ (s.mapIso t e f) z))=(Device.act _ e ((Raw.proj _) s z)):=
 (grade_map s t (X.act _) (X.act e) (X.act f) (X.act_sup _) (act_inf _)
  (X.act_mapIso_blk s t e f) z).1
@[simp] theorem proj_right (z:X.pt C) (w:X.pt D):
  (Raw.proj _) (s.right D) ((Device.ten _ z w))=(Device.ten _ ((Raw.proj _) s z) w):=
 (grade_map s (s.right D) ((Device.ten _ · w)) ((Device.ten _ · w)) ((Device.ten _ · w))
  (fun _ _ => X.sup_ten ..) (fun _ _ => X.inf_ten ..)
  (fun _ _ => X.blk_ten ..) z).1
@[simp] theorem proj_left (w:X.pt D) (z:X.pt C):
  (Raw.proj _) (s.left D) ((Device.ten _ w z))=(Device.ten _ w ((Raw.proj _) s z)):=
 (grade_map s (s.left D) ((Device.ten _ w ·)) ((Device.ten _ w ·)) ((Device.ten _ w ·))
  (ten_sup w) (ten_inf w) (ten_blk s w) z).1
@[simp] theorem restr_mapIso (t:SumFrame A' B' C') (e:A ≅ A') (f:B ≅ B') (z:X.pt C):
  (Raw.restr _) t ((Device.act _ (s.mapIso t e f) z))=(Device.act _ f ((Raw.restr _) s z)):=
 (grade_map s t (X.act _) (X.act e) (X.act f) (X.act_sup _) (act_inf _)
  (X.act_mapIso_blk s t e f) z).2
@[simp] theorem restr_right (z:X.pt C) (w:X.pt D):
  (Raw.restr _) (s.right D) ((Device.ten _ z w))=(Device.ten _ ((Raw.restr _) s z) w):=
 (grade_map s (s.right D) ((Device.ten _ · w)) ((Device.ten _ · w)) ((Device.ten _ · w))
  (fun _ _ => X.sup_ten ..) (fun _ _ => X.inf_ten ..)
  (fun _ _ => X.blk_ten ..) z).2
@[simp] theorem restr_left (w:X.pt D) (z:X.pt C):
  (Raw.restr _) (s.left D) ((Device.ten _ w z))=(Device.ten _ w ((Raw.restr _) s z)):=
 (grade_map s (s.left D) ((Device.ten _ w ·)) ((Device.ten _ w ·)) ((Device.ten _ w ·))
  (ten_sup w) (ten_inf w) (ten_blk s w) z).2
end Raw
end BSD.H2
end CurveBSD
end
section
open Filter
open scoped ContDiff
namespace CurveBSD
open Set MeasureTheory Filter
open scoped Topology
namespace BSD.P2.Guard
lemma smooth_partition {S:Set ℝ} (hS:IsClosed S) {ι:Type*} [Fintype ι]
  (U:ι → Set ℝ) (ho : ∀ i,IsOpen (U i))
  (hc : ∀ t∈S, ∃ i,t∈U i):
  ∃ f:ι → ℝ → ℝ,
   (∀ i,ContDiff ℝ ∞ (f i)) ∧
   (∀ i t,f i t∈Icc 0 1) ∧
   (∀ i t,f i t≠0 → t∈U i) ∧
   ∀ t∈S, ∑ i,f i t=1:=by
 choose g gs gd gr using fun i => (ho i).exists_contDiff_support_eq (n:=⊤)
 obtain ⟨h,hs,hd,hr⟩:=hS.isOpen_compl.exists_contDiff_support_eq (n:=⊤)
 have gn i t:0≤g i t:=(gr i (mem_range_self t)).1
 have hn t:0≤h t:=(hr (mem_range_self t)).1
 let D t:=(∑ i,g i t)+h t
 have ge i t:g i t≤D t:=
  (Finset.single_le_sum (f:=fun i => g i t) (fun i _ => gn i t)
   (Finset.mem_univ i)).trans (le_add_of_nonneg_right (hn t))
 have pos t:0<D t:=by
  by_cases ht:t∈S
  · obtain ⟨i,hi⟩:=hc t ht
    rw [← gs] at hi
    exact lt_of_lt_of_le ((gn i t).lt_of_ne' hi) (ge i t)
  · have ht':t∈Function.support h:=hs.symm ▸ (show t∈Sᶜ from ht)
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => gn i t)
     ((hn t).lt_of_ne' ht')
 have dd:ContDiff ℝ ∞ D:=
  (ContDiff.sum (fun i _ => gd i)).add hd
 refine ⟨fun i t => g i t/D t,
  fun i => (gd i).div dd (fun t => (pos t).ne'),
  fun i t => ⟨div_nonneg (gn i t) (pos t).le,(div_le_one (pos t)).mpr (ge i t)⟩, ?_, ?_⟩
 · intro i t hne
   rw [← gs]
   exact fun he => hne (by simp [he])
 · intro t ht
   have hz:h t=0:=by
    by_contra hn
    have:t∈Function.support h:=hn
    rw [hs] at this
    exact this ht
   rw [← Finset.sum_div,div_eq_one_iff_eq (pos t).ne']
   simp [D,hz]
variable {a b:ℝ}
private lemma mesh {g:ℝ → ℝ} (gc:Continuous g) (gm:StrictMono g)
  (hab:a<b) (ga:g a=0) {s L:ℝ} (hs:0<s) (hL:s<L):
  ∃ (n:ℕ) (l r:Fin n → ℝ) (φ:Fin n → ℝ → ℝ),
   n*s≤g b+s ∧
   (∀ i,a≤l i∧l i<r i∧r i≤b∧g (r i)-g (l i)≤L) ∧
   (∀ i,ContDiff ℝ ∞ (φ i)) ∧
   (∀ i t,φ i t∈Icc 0 1) ∧
   (∀ i t,t∈Icc a b → φ i t≠0 → t∈Icc (l i) (r i)) ∧
   ∀ t∈Icc a b, ∑ i,φ i t=1:=by
 let n := ⌊g b/s⌋₊ + 1
 have gb:0<g b:=ga ▸ gm hab
 have hn : ⌊g b/s⌋₊ * s≤g b:=(le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
 let u (i:Fin n):=i.val*s-(L-s)/2
 let U i:=g ⁻¹' Ioo (u i) (u i+L)
 have hc : ∀ t∈Icc a b, ∃ i,t∈U i:=by
  rintro t ⟨hat,htb⟩
  let k := ⌊g t/s⌋₊
  have ht:0≤g t:=ga ▸ gm.monotone hat
  have hk1:k*s≤g t:=(le_div_iff₀ hs).mp (Nat.floor_le (by positivity))
  have hk2:g t<(k+1:ℝ)*s:=(div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  have hkn:k<n:=Nat.succ_le_succ (Nat.floor_mono
   (div_le_div_of_nonneg_right (gm.monotone htb) hs.le))
  exact ⟨⟨k,hkn⟩,by constructor <;> dsimp only [u] <;> linarith⟩
 have hi (i:Fin n):
   ∃ x y,(a≤x∧x<y∧y≤b∧g y-g x≤L) ∧
    ∀ t∈Icc a b,t∈U i → t∈Icc x y:=by
  have h₁:max (g a) (u i)<min (g b) (u i+L):=by
   have:i.val*s≤g b:=le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hs.le) hn
   have hi:0 ≤ i.val*s:=by positivity
   rw [max_lt_iff,lt_min_iff,lt_min_iff]
   dsimp only [u]; constructor <;> constructor <;> linarith
  obtain ⟨x,hx,gx⟩:=intermediate_value_Icc hab.le gc.continuousOn
   ⟨le_max_left _ _,h₁.le.trans (min_le_left ..)⟩
  obtain ⟨y,hy,gy⟩:=intermediate_value_Icc hab.le gc.continuousOn
   ⟨(le_max_left _ _).trans h₁.le,min_le_left ..⟩
  refine ⟨x,y,⟨hx.1,gm.lt_iff_lt.mp (by rwa [gx,gy]),hy.2, ?_⟩, ?_⟩
  · rw [gx,gy]
    exact (sub_le_sub (min_le_right ..) (le_max_right ..)).trans (by linarith)
  · rintro t ⟨hat,htb⟩ ⟨hlt,hgt⟩
    constructor
    · rw [← gm.le_iff_le,gx]
      exact max_le (gm.monotone hat) hlt.le
    · rw [← gm.le_iff_le,gy]
      exact le_min (gm.monotone htb) hgt.le
 choose l r hI hU using hi
 obtain ⟨φ,hd,hr,hsupp,h1⟩:=smooth_partition isClosed_Icc U
  (fun _ => isOpen_Ioo.preimage gc) hc
 exact ⟨n,l,r,φ,by simpa [n,add_mul] using hn,hI,hd,hr,
  fun i t ht h => hU i t ht (hsupp i t h),h1⟩
private lemma coord_bound {d:ℝ → ℝ} (hc:Continuous d) (hp : ∀ t,0<d t)
  {q δ:ℝ} (hab:a≤b) (hq:1<q) (hδ:0<δ):
  ∀ᶠ η:ℝ in 𝓝[>] 0, ∀ l r:ℝ,a≤l → l≤r → r≤b →
   (∫ t in l..r,(d t)⁻¹)≤η/q →
   r-l<δ ∧ ∀ t∈Icc l r,r-l≤η*d t:=by
 have hq0:0<q:=zero_lt_one.trans hq
 obtain ⟨x,_,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.continuousOn
 obtain ⟨y,_,hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
 obtain ⟨ε,hε,hsmall⟩:=Metric.uniformContinuousOn_iff.mp
  ((isCompact_Icc (a:=a) (b:=b)).uniformContinuousOn_of_continuous hc.continuousOn)
  _ (mul_pos (sub_pos.mpr hq) (hp y))
 have he : ∀ᶠ η:ℝ in 𝓝[>] 0,η/q*d x<min δ ε:=
  ((tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.div_const q).mul_const (d x))):
   Tendsto (fun η => η/q*d x) _ (𝓝 (0/q*d x))).eventually
    (gt_mem_nhds (by simpa using lt_min hδ hε))
 filter_upwards [self_mem_nhdsWithin,he] with η (hη:0<η) hx
 intro l r hal hlr hrb hi
 obtain ⟨z,hz,hzm⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) hc.continuousOn
 have hsub:=Icc_subset_Icc hal hrb
 have len:r-l≤η/q*d z:=by
  rw [← div_le_iff₀ (hp z),div_eq_mul_inv, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact le_trans (intervalIntegral.integral_mono_on hlr intervalIntegrable_const
   ((hc.inv₀ (fun t => (hp t).ne')).intervalIntegrable l r)
   (fun t ht => (inv_le_inv₀ (hp z) (hp t)).mpr (hzm ht))) hi
 have hlt:=lt_min_iff.mp (lt_of_le_of_lt
  (len.trans (mul_le_mul_of_nonneg_left (hmax (hsub hz)) (by positivity))) hx)
 refine ⟨hlt.1,fun t ht => ?_⟩
 have hdist:dist z t<ε:=by
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hz.1,hz.2,ht.1,ht.2,hlt.2]
 have hlow:=hsmall z (hsub hz) t (hsub ht) hdist
 rw [Real.dist_eq,abs_lt] at hlow
 have:d z≤q*d t:=by
  linarith [mul_le_mul_of_nonneg_left (hmin (hsub ht)) (sub_nonneg.mpr hq.le)]
 exact len.trans <| by
  simpa [← mul_assoc,div_mul_cancel₀ η hq0.ne'] using
   mul_le_mul_of_nonneg_left this (show 0≤η/q by positivity)
lemma smooth_chop {d:ℝ → ℝ} (hab:a<b) (hc:ContinuousOn d (Icc a b))
  (hp : ∀ t∈Icc a b,0<d t) {q δ:ℝ} (hq:1<q) (hδ:0<δ):
  ∀ᶠ η:ℝ in 𝓝[>] 0,
   ∃ (n:ℕ) (l r:Fin n → ℝ) (φ:Fin n → ℝ → ℝ),
    n*η≤q*(∫ t in a..b,(d t)⁻¹) ∧
    (∀ i,a≤l i∧l i<r i∧r i≤b∧r i-l i<δ ∧
     ∀ t∈Icc (l i) (r i),r i-l i≤η*d t) ∧
    (∀ i,ContDiff ℝ ∞ (φ i)) ∧
    (∀ i t,φ i t∈Icc 0 1) ∧
    (∀ i t,t∈Icc a b → φ i t≠0 → t∈Icc (l i) (r i)) ∧
    ∀ t∈Icc a b, ∑ i,φ i t=1:=by
 let f t:=d (projIcc a b hab.le t)
 have fc:Continuous f:=hc.domRestrict.comp continuous_projIcc
 have fp t:0<f t:=hp _ (projIcc _ _ _ _).prop
 have fe:EqOn f d (Icc a b):=fun t h => by simp [f,projIcc_of_mem _ h]
 let g x := ∫ t in a..x,(f t)⁻¹
 have ci:Continuous (fun t => (f t)⁻¹):=fc.inv₀ fun t => (fp t).ne'
 have gc:Continuous g:=intervalIntegral.continuous_primitive ci.intervalIntegrable _
 have ga:g a=0:=by simp [g]
 have gs l r:g r-g l = ∫ t in l..r,(f t)⁻¹:=by
  rw [sub_eq_iff_eq_add,add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
   (ci.intervalIntegrable _ _) (ci.intervalIntegrable _ _)).symm
 have gm:StrictMono g:=by
  intro l r hlr
  rw [← sub_pos,gs]
  exact intervalIntegral.integral_pos hlr ci.continuousOn
   (fun t _ => (inv_pos.mpr (fp t)).le)
   ⟨l,left_mem_Icc.mpr hlr.le,inv_pos.mpr (fp _)⟩
 have gb:0<g b:=ga ▸ gm hab
 obtain ⟨v,hv,hvq⟩:=exists_between hq
 obtain ⟨u,hu,huv⟩:=exists_between hv
 have hu0:=zero_lt_one.trans hu
 have hv0:=zero_lt_one.trans hv
 have hs : ∀ᶠ η:ℝ in 𝓝[>] 0,η<(q-v)*g b:=
  mem_nhdsWithin_of_mem_nhds <| gt_mem_nhds (mul_pos (sub_pos.mpr hvq) gb)
 filter_upwards [self_mem_nhdsWithin,hs,coord_bound fc fp hab.le hu hδ]
  with η (hη:0<η) hs' len
 obtain ⟨n,l,r,φ,hn,hl,rest⟩:=
  mesh gc gm hab ga (div_pos hη hv0) (div_lt_div_of_pos_left hη hu0 huv)
 refine ⟨n,l,r,φ,?_,?_,rest⟩
 · have ge:g b = ∫ t in a..b,(d t)⁻¹:=
    intervalIntegral.integral_congr (fun t ht => by
     rw [fe (show t∈Icc a b by simpa [uIcc_of_le hab.le] using ht)])
   rw [← ge]
   have hh:=mul_le_mul_of_nonneg_right hn hv0.le
   rw [add_mul,mul_assoc,div_mul_cancel₀ η hv0.ne'] at hh
   linarith only [hh,hs']
 · intro i
   obtain ⟨hal,hlr,hrb,h⟩:=hl i
   rw [gs] at h
   obtain ⟨h₁,h₂⟩:=len _ _ hal hlr.le hrb h
   refine ⟨hal,hlr,hrb,h₁,fun t ht => ?_⟩
   rw [← fe (Icc_subset_Icc hal hrb ht)]
   exact h₂ t ht
end BSD.P2.Guard
end CurveBSD
end
end
section
section
noncomputable section
open CurveBSD IsModuleTopology
namespace CurveBSD
open CurveBSD
open Module Topology
namespace IsModuleTopology
open IsModuleTopology
variable {R M:Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
 [AddCommGroup M] [Module R M] [τ:TopologicalSpace M]
variable (R M)
lemma of_compact [CompactSpace R] [Module.Finite R M]
  [ContinuousAdd M] [ContinuousSMul R M] [T2Space M]:IsModuleTopology R M:=by
 obtain ⟨n,f,hf⟩:=Module.Finite.exists_fin' R M
 have h:=continuous_of_linearMap f
 constructor
 rw [ModuleTopology.eq_coinduced_of_surjective hf]
 exact (h.isClosedMap.isQuotientMap h hf).eq_coinduced
include R in
lemma t2Space_of_free [T2Space R] [Free R M] [Module.Finite R M]
  [IsModuleTopology R M]:T2Space M:=by
 let b:=Free.chooseBasis R M
 have h:=continuous_of_linearMap b.equivFun.toLinearMap
 have:=IsModuleTopology.isTopologicalAddGroup R M
 rw [IsTopologicalAddGroup.t2Space_iff_zero_closed]
 rw [show ({0}:Set M)=b.equivFun ⁻¹' {0} by ext; simp]
 exact isClosed_singleton.preimage h
lemma le_of_pointwise [Module.Finite R M] [ContinuousAdd M]
  (h : ∀ m:M,Continuous (fun r:R => r•m)):moduleTopology R M≤τ:=by
 obtain ⟨n,f,hf⟩:=Module.Finite.exists_fin' R M
 rw [ModuleTopology.eq_coinduced_of_surjective hf, ← continuous_iff_coinduced_le]
 convert continuous_finsetSum Finset.univ
  (fun i _ => (h (f (Pi.basisFun R (Fin n) i))).comp (continuous_apply i)) using 1
 ext x
 simpa only [map_sum,map_smul,Pi.basisFun_repr,Function.comp_apply] using
  (congrArg f ((Pi.basisFun R (Fin n)).sum_repr x)).symm
variable {R M} {X N:Type*} [TopologicalSpace X]
 [AddCommGroup N] [Module R N] [TopologicalSpace N]
lemma continuous_family [Module.Finite R M] [IsModuleTopology R M]
  [ContinuousAdd N] [ContinuousSMul R N]
  (f:X → M →ₗ[R] N) (h : ∀ m,Continuous (fun x => f x m)):
  Continuous (fun a:X×M => f a.1 a.2):=by
 obtain ⟨n,g,hg⟩:=Module.Finite.exists_fin' R M
 have hg':=isOpenQuotientMap_of_surjective hg
 rw [← (IsOpenQuotientMap.id.prodMap hg').continuous_comp_iff]
 change Continuous (fun a:X×(Fin n → R) => f a.1 (g a.2))
 have hs:Continuous (fun a:X×(Fin n → R) =>
   ∑ i,a.2 i•f a.1 (g (Pi.basisFun R (Fin n) i))):=
  continuous_finsetSum _ fun i _ =>
   ((continuous_apply i).comp continuous_snd).smul ((h _).comp continuous_fst)
 refine hs.congr (fun ⟨x,m⟩ => ?_)
 simpa only [map_sum,map_smul,Pi.basisFun_repr] using
  congrArg (fun t => f x (g t)) ((Pi.basisFun R (Fin n)).sum_repr m)
end IsModuleTopology
lemma ContinuousSMul.of_tower (R S M:Type*)
  [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace M]
  [Monoid S] [SMul R S] [SMul R M] [MulAction S M]
  [IsScalarTower R S M] [ContinuousSMul R S] [ContinuousSMul S M]:
  ContinuousSMul R M:=by
 constructor
 simpa only [smul_assoc,one_smul] using
  (show Continuous (fun x:R×M => (x.1•(1:S))•x.2) from
   (continuous_fst.smul continuous_const).smul continuous_snd)
namespace BSD.ModuleTop
open TensorProduct IsModuleTopology IsModuleTopology
variable {R M N:Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module R N]
section Hom
variable [TopologicalSpace R]
scoped instance instLinearMap:TopologicalSpace (M →ₗ[R] N):=
 moduleTopology R _
instance:IsModuleTopology R (M →ₗ[R] N):=⟨rfl⟩
instance:IsTopologicalAddGroup (M →ₗ[R] N):=IsModuleTopology.isTopologicalAddGroup R _
end Hom
section Tensor
variable [TopologicalSpace M] [TopologicalSpace N]
scoped instance instTensor:TopologicalSpace (M ⊗[R] N):=
 sInf {t | @IsTopologicalAddGroup _ t _ ∧
  @Continuous (M×N) _ _ t (fun x => x.1 ⊗ₜ x.2)}
instance:IsTopologicalAddGroup (M ⊗[R] N):=
 isTopologicalAddGroup_sInf fun _ h => h.1
variable (R)
lemma continuous_tmul:Continuous (fun x:M×N => x.1 ⊗ₜ[R] x.2):=
 continuous_iff_coinduced_le.mpr <|
  le_sInf fun _ h => continuous_iff_coinduced_le.mp h.2
end Tensor
end ModuleTop
end BSD
section
open CurveBSD.BSD
open CurveBSD.BSD.ModuleTop
open TensorProduct IsModuleTopology IsModuleTopology
variable {R M N:Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module R N]
variable [TopologicalSpace M] [TopologicalSpace N]
variable (R)
lemma Continuous.tmul {X:Type*} [TopologicalSpace X] {f:X → M} {g:X → N}
  (hf:Continuous f) (hg:Continuous g):
  Continuous (fun x => f x ⊗ₜ[R] g x):=
 (continuous_tmul R).comp (hf.prodMk hg)
end
namespace BSD
namespace ModuleTop
open TensorProduct IsModuleTopology IsModuleTopology
variable {R M N:Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
variable [Module R M] [Module R N]
section Tensor
variable [TopologicalSpace M] [TopologicalSpace N]
variable (R)
variable {R}
variable [TopologicalSpace R] [IsTopologicalRing R]
 {S:Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
 [Algebra R S] [ContinuousSMul R S] [Module S M] [IsScalarTower R S M]
 [IsModuleTopology S M] [IsModuleTopology R N] [Module.Finite R N]
omit [IsTopologicalRing S] in
private lemma tensor_le:instTensor≤moduleTopology S (M ⊗[R] N):=by
 let:=moduleTopology S (M ⊗[R] N)
 have:=IsModuleTopology.isTopologicalAddGroup S (M ⊗[R] N)
 have:=ContinuousSMul.of_tower R S (M ⊗[R] N)
 exact sInf_le ⟨inferInstance,continuous_family (AlgebraTensorModule.mk R S M N)
  (fun n => continuous_of_linearMap ((AlgebraTensorModule.mk R S M N).flip n))⟩
instance [Module.Finite S (M ⊗[R] N)]:IsModuleTopology S (M ⊗[R] N):=by
 constructor
 refine le_antisymm tensor_le (le_of_pointwise _ _ (fun t => ?_))
 induction t with
 | tmul m n =>
   simp_rw [smul_tmul']
   exact (continuous_id'.smul continuous_const).tmul _ continuous_const
 | add a b ha hb => simp_rw [smul_add]; exact ha.add hb
end Tensor
end BSD.ModuleTop
end CurveBSD
end
end
end
