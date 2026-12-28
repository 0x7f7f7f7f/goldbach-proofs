import Conjectures.Goldbach.Bsd386Dispersion.Volume057
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Unramified.LocalStructure
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H.Model
open Ink Set MeasureTheory
structure Profile (p:Nat.Primes) (D:Type) [AddCommGroup D] where
 ι:Type
 [finite:Finite ι]
 row:ι → DRow p D
 l:ι → ℝ
 u:ι → ℝ
 d:ι → ℝ
noncomputable instance projection1188L21p1:BsdAux.TypeOf (@Profile.finite) := @Profile.finite
namespace Profile
variable {p:Nat.Primes} {D E:Type} [AddCommGroup D] [AddCommGroup E]
 (f g:Profile p D) (k:ℝ)
def tests:Tests p D ℝ where
 ι:=f.ι
 row:=f.row
 threshold i:=(Ioc (f.l i) (f.u i)).indicator fun r => k*r*f.d i
lemma threshold_measurable (i:f.ι):Measurable ((f.tests k).threshold i):=
 ((measurable_const.mul measurable_id).mul_const _).indicator measurableSet_Ioc
lemma threshold_integrable (i:f.ι):Integrable ((f.tests k).threshold i) (ringMeasure p):=
 (((ring_integrable p).const_mul _).mul_const _).indicator measurableSet_Ioc
def ker:ℝ → Submodule (Ink p) (Bits p D):=(f.tests k).kernel
lemma mem_ker {r:ℝ} {x:Bits p D}:
  x∈f.ker k r ↔
   ∀ i,r∈Ioc (f.l i) (f.u i) → x∈(f.row i).ker (k*r*f.d i):=by
 simp only [ker,Tests.mem_kernel,tests]
 refine forall_congr' fun i => ?_
 by_cases h:r∈Ioc (f.l i) (f.u i) <;> simp [h]
def Cap (t:ℝ):Prop := ∀ i,f.d i≤t
variable {f g k} {r s t:ℝ}
lemma Cap.mono (h:f.Cap s) (hst:s≤t):f.Cap t:=fun i => (h i).trans hst
lemma exists_cap (f:Profile p D) : ∃ t:ℝ,0≤t∧f.Cap t:=by
 obtain ⟨t,h⟩:=(finite_range f.d).bddAbove
 exact ⟨_,posPart_nonneg t,fun i => (h (mem_range_self i)).trans (le_posPart t)⟩
lemma Cap.slide (h:f.Cap t) (hk:0≤k) (hr:r∈belt p):
  Ink.slide (k*r*t) ⊤≤f.ker k r:=by
 intro x hx
 rw [mem_ker]
 intro i _
 have hkr:0≤k*r:=mul_nonneg hk (belt_pos _ hr).le
 exact DRow.ker_anti _ (mul_le_mul_of_nonneg_left (h i) hkr) (DRow.slide_le_ker _ hx)
def empty:Profile p D:=⟨Empty,Empty.elim,Empty.elim,Empty.elim,Empty.elim⟩
instance:Inhabited (Profile p D):=⟨empty⟩
@[simp] lemma ker_empty (k r:ℝ):(empty:Profile p D).ker k r=⊤:=by
 ext; simp [mem_ker,empty]
@[simp] lemma cap_empty (t:ℝ):(empty:Profile p D).Cap t:=fun i => Empty.elim i
def single (row:DRow p D) (l u d:ℝ):Profile p D:=
 ⟨Unit,fun _ => row,fun _ => l,fun _ => u,fun _ => d⟩
variable (f g)
def concat:Profile p D where
 ι := f.ι ⊕ g.ι
 row:=Sum.elim f.row g.row
 l:=Sum.elim f.l g.l
 u:=Sum.elim f.u g.u
 d:=Sum.elim f.d g.d
@[simp] lemma ker_concat (k r:ℝ):
  (f.concat g).ker k r=f.ker k r⊓g.ker k r:=by
 ext; simp [mem_ker,concat]
@[simp] lemma cap_concat:(f.concat g).Cap t ↔ f.Cap t∧g.Cap t:=by simp [Cap,concat]
def many {ι:Type} [Finite ι] (v:ι → Profile p D):Profile p D where
 ι:=(i:ι)×(v i).ι
 row i:=(v i.1).row i.2
 l i:=(v i.1).l i.2
 u i:=(v i.1).u i.2
 d i:=(v i.1).d i.2
@[simp] lemma ker_many {ι:Type} [Finite ι] (v:ι → Profile p D) (k r:ℝ):
  (many v).ker k r = ⨅ i,(v i).ker k r:=by
 ext; simp [mem_ker,Sigma.forall,many,Submodule.mem_iInf]
@[simp] lemma cap_many {ι:Type} [Finite ι] (v:ι → Profile p D):
  (many v).Cap t ↔ ∀ i,(v i).Cap t:=by simp [Cap,Sigma.forall,many]
def comp (e:E →+ D):Profile p E:={f with row:=fun i => (f.row i).comp e}
@[simp] lemma ker_comp (e:E →+ D) (k r:ℝ):
  (f.comp e).ker k r=(f.ker k r).comap (Bits.map p e):=
 Tests.kernel_comp (f.tests k) e r
@[simp] lemma cap_comp (e:E →+ D):(f.comp e).Cap t ↔ f.Cap t:=Iff.rfl
def prod (g:Profile p E):Profile p (D×E):=
 (f.comp (.fst ..)).concat (g.comp (.snd ..))
@[simp] lemma cap_prod (g:Profile p E):(f.prod g).Cap t ↔ f.Cap t∧g.Cap t:=by simp [prod]
def basis (F:Bits.Format p D) (t:ℝ):Profile p D where
 ι:=F.ι
 row:=F.row
 l _:=1
 u _:=p
 d _:=t
variable [Finite D]
variable (p D) in
def full (t:ℝ):Profile p D:=by
 classical
 exact if h:Dies p D then basis (Bits.format h) t else empty
lemma full_of_dies (h:Dies p D) (t:ℝ):
  full p D t=basis (Bits.format h) t:=by rw [full,dite_eq_left h]
@[simp] lemma cap_full (t:ℝ):(full p D t).Cap t:=by
 unfold full
 split
 · exact fun _ => le_rfl
 · exact cap_empty t
lemma ker_full (h:Dies p D) (hr:r∈belt p) (t k:ℝ):
  (full p D t).ker k r=slide (k*r*t) ⊤:=by
 rw [full_of_dies h, ← (Bits.format h).iInf_ker]
 ext
 unfold belt at hr
 simp [mem_ker,basis,hr,Submodule.mem_iInf]
def shift (t:ℝ):Profile p D:=
 concat {f with d:=fun i => f.d i+t⁺} (full p D t⁺)
variable {f} in
lemma Cap.shift (h : f.Cap s) (hs : 0 ≤ s) (t : ℝ) : (f.shift t).Cap (s+t⁺) := by
 rw [Profile.shift,cap_concat]
 exact ⟨fun i => add_le_add_left (h i) _,(cap_full _).mono (le_add_of_nonneg_left hs)⟩
lemma ker_shift (h:Dies p D) (hk:0≤k) (hr:r∈belt p) (t:ℝ):
  (f.shift t).ker k r=slide (k*r*t) (f.ker k r):=by
 have hkr:0≤k*r:=mul_nonneg hk (belt_pos _ hr).le
 have hm:k*r*t⁺ = (k*r*t)⁺ := by simp [posPart,mul_max_of_nonneg _ _ hkr]
 rw [shift,ker_concat,ker_full h hr,hm,slide_posPart]
 ext
 rw [Submodule.mem_inf,mem_slide_top,mem_slide]
 simp only [mem_ker,mul_add,hm]
 constructor
 · rintro ⟨hx,y,rfl⟩
   refine ⟨_, ?_,rfl⟩
   intro i hi
   rw [← (f.row i).shift (posPart_nonneg (k*r*t)),shade_posPart,add_comm]
   exact hx i hi
 · rintro ⟨y,hy,rfl⟩
   refine ⟨fun i hi => ?_,_,rfl⟩
   rw [add_comm, ← shade_posPart,(f.row i).shift (posPart_nonneg (k*r*t))]
   exact hy i hi
end Profile
end CurveBSD.BSD.H.Model
section
open Filter
namespace CurveBSD
namespace BSD.H
open Ink MeasureTheory Filter Model
namespace Tests
variable {p:Nat.Primes} {D E:Type} [AddCommGroup D] [AddCommGroup E]
section
variable {T:Type*}
def prod (F:Tests p D T) (G:Tests p E T):Tests p (D×E) T:=
 (F.comp (.fst ..)).concat (G.comp (.snd ..))
lemma threshold_full [Finite D] (t:T → ℝ) : ∀ i,(full p D t).threshold i=t:=by
 unfold full
 by_cases h:Dies p D
 · rw [dite_eq_left h]; intro; rfl
 · rw [dite_eq_right h]; exact fun i => Empty.elim i
variable [MeasurableSpace T] {F G:Tests p D T} {μ:Measure T} {t:T → ℝ}
structure Tame (F:Tests p D T) (μ:Measure T):Prop where
 meas (i):AEMeasurable (F.threshold i) μ
 upper : ∃ b,Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ i,F.threshold i x≤b x
lemma Tame.concat (h:F.Tame μ) (g:G.Tame μ):Tame (F.concat G) μ where
 meas
  | .inl i => h.meas i
  | .inr i => g.meas i
 upper:=by
  obtain ⟨_,hi,hb⟩:=h.upper
  obtain ⟨_,gi,gb⟩:=g.upper
  refine ⟨_,hi.sup gi,?_⟩
  filter_upwards [hb,gb] with x hx gx
  rintro (i|i)
  exact le_sup_of_le_left (hx i)
  exact le_sup_of_le_right (gx i)
lemma Tame.boost (h:F.Tame μ) (ht:Integrable t μ):Tame (F.boost t) μ where
 meas i:=(h.meas i).add ht.aestronglyMeasurable.aemeasurable
 upper:=by
  obtain ⟨_,hi,hb⟩:=h.upper
  exact ⟨_,hi.add ht,hb.mono fun _ hh i => add_le_add_left (hh i) _⟩
lemma tame_of_integrable (h : ∀ i,Integrable (F.threshold i) μ):F.Tame μ where
 meas i:=(h i).aestronglyMeasurable.aemeasurable
 upper:=by
  let:=Fintype.ofFinite F.ι
  refine ⟨fun x => ∑ i, |F.threshold i x|, integrable_finsetSum _ (fun i _ => (h i).abs), ?_⟩
  filter_upwards with x i
  refine (le_abs_self _).trans ?_
  exact Finset.single_le_sum (f:=fun i => |F.threshold i x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
variable [Finite D]
lemma tame_full (ht:Integrable t μ):Tame (full p D t) μ:=
 tame_of_integrable fun i => by rwa [threshold_full]
lemma Tame.shift (h:F.Tame μ) (ht:Integrable t μ):Tame (F.shift t) μ:=
 (h.boost ht).concat (tame_full ht)
end
structure Ribbon (F:Tests p D ℝ) (m:ℝ):Prop where
 nn : 0 ≤ m
 meas (i):Measurable (F.threshold i)
 bound (i) : ∀ r ∈ belt p, F.threshold i r ≤ m*r
def Dim (F:Tests p D ℝ):Prop := ∀ i, ∀ r:ℝ,r≤0 → F.threshold i r≤0
variable {F G:Tests p D ℝ} {m:ℝ}
lemma Ribbon.mono (h:F.Ribbon m) {n} (hn:m≤n):F.Ribbon n where
 nn:=h.nn.trans hn
 meas:=h.meas
 bound i r hr:=(h.bound i r hr).trans (mul_le_mul_of_nonneg_right hn (belt_pos _ hr).le)
lemma Ribbon.concat (h:F.Ribbon m) (g:G.Ribbon m):Ribbon (F.concat G) m where
 nn:=h.nn
 meas
  | .inl i => h.meas i
  | .inr i => g.meas i
 bound
  | .inl i => h.bound i
  | .inr i => g.bound i
lemma Dim.concat (h:F.Dim) (g:G.Dim):Dim (F.concat G)
 | .inl i => h i
 | .inr i => g i
lemma Ribbon.comp (h:F.Ribbon m) (e:E →+ D):Ribbon (F.comp e) m:=
 ⟨h.nn,h.meas,h.bound⟩
lemma Dim.comp (h:F.Dim) (e:E →+ D):Dim (F.comp e):=h
lemma Ribbon.prod {G:Tests p E ℝ} (h:F.Ribbon m) (g:G.Ribbon m):
  Ribbon (F.prod G) m:=(h.comp _).concat (g.comp _)
lemma Dim.prod {G:Tests p E ℝ} (h:F.Dim) (g:G.Dim):
  Dim (F.prod G):=(h.comp _).concat (g.comp _)
lemma Dim.kernel (h:F.Dim) {r} (hr:r≤0):F.kernel r=⊤:=
 F.kernel_eq_top fun i => h i r hr
lemma Ribbon.slide_le (h:F.Ribbon m) {r} (hr:r∈belt p):
  slide (m*r) ⊤≤F.kernel r:=F.slide_le_kernel fun i => h.bound i r hr
lemma Ribbon.tame (h:F.Ribbon m):F.Tame (ringMeasure p) where
 meas i:=(h.meas i).aemeasurable
 upper:=⟨_,(ring_integrable p).const_mul m,(belt_ae p).mono fun _ hr i => h.bound i _ hr⟩
lemma Ribbon.tame_signed (h:F.Ribbon m) (d:F.Dim)
  {T:Type*} [MeasurableSpace T] {μ:Measure T} {g:T → ℝ}
  (hg:Integrable g μ) (hr : ∀ᵐ x ∂μ, |g x| ∈ belt p):
  Tame (F.reindex g) μ where
 meas i:=(h.meas i).comp_aemeasurable hg.1.aemeasurable
 upper:=by
  refine ⟨_,hg.abs.const_mul m,?_⟩
  filter_upwards [hr] with x hx i
  change F.threshold i (g x) ≤ m * |g x|
  rcases le_total (g x) 0 with ha|ha
  · exact (d i _ ha).trans (mul_nonneg h.nn (abs_nonneg _))
  · rw [abs_of_nonneg ha] at hx ⊢
    exact h.bound i _ hx
end Tests
lemma Model.Profile.Cap.ribbon {p:Nat.Primes} {D:Type} [AddCommGroup D]
  {f:Profile p D} {k t:ℝ} (h:f.Cap t) (hk:0≤k) (ht:0≤t):
  (f.tests k).Ribbon (k*t) where
 nn:=mul_nonneg hk ht
 meas:=f.threshold_measurable k
 bound i r hr:=by
  have hr':=(belt_pos _ hr).le
  simp only [tests,Set.indicator]
  split
  · rw [mul_right_comm k t]
    exact mul_le_mul_of_nonneg_left (h i) (mul_nonneg hk hr')
  · exact mul_nonneg (mul_nonneg hk ht) hr'
end BSD.H
namespace BSD.H
open Ink MeasureTheory Filter Model
namespace Tests
variable {p:Nat.Primes} {D E:Type} [AddCommGroup D] [AddCommGroup E]
 {T:Type*} (F G:Tests p D T)
def weight (x:T):ℝ:=len ⊤ (F.kernel x)
lemma weight_nonneg (x:T):0≤F.weight x:=len_nonneg ..
@[simp] lemma thin (x:T):Thin (F.kernel x):=
 Thin.iInf fun _ => DRow.ker_thin _ _
lemma weight_concat (x:T):(F.concat G).weight x =
  F.weight x+len (F.kernel x) (G.kernel x):=by
 rw [weight,kernel_concat,len_top_inf (F.thin x) (G.thin x),weight]
@[simp] lemma weight_empty (x:T):(empty:Tests p D T).weight x=0:=by simp [weight]
section
variable [Fintype F.ι]
lemma weight_le (x:T):F.weight x ≤ ∑ i,(F.row i).k*(F.threshold i x)⁺ :=
 le_trans (len_iInf_le _ (fun _ => DRow.ker_thin _ _))
  (Finset.sum_le_sum fun _ _ => DRow.len_ker_le _ _)
lemma len_le (x y:T):len (F.kernel y) (F.kernel x) ≤
  ∑ i,(F.row i).k*(F.threshold i x-F.threshold i y)⁺ :=
 le_trans (len_iInf_iInf_le _ (fun _ => DRow.ker_thin _ _))
  (Finset.sum_le_sum fun _ _ => DRow.len_ker_ker_le' _ _ _)
lemma weight_sub (x y:T):F.weight x-F.weight y ≤
  ∑ i,(F.row i).k*(F.threshold i x-F.threshold i y)⁺ :=
 le_trans (sub_le_iff_le_add'.mpr (len_triangle ⊤ (F.thin y) (F.thin x))) (F.len_le x y)
end
open Topology
lemma continuous_weight [TopologicalSpace T] (h : ∀ i,Continuous (F.threshold i)):
  Continuous F.weight:=by
 let:=Fintype.ofFinite F.ι
 rw [continuous_iff_continuousAt]
 intro x
 let d (x y:T) := ∑ i,(F.row i).k*(F.threshold i x-F.threshold i y)⁺
 have h₁:Continuous (fun y => F.weight x-d x y):=by unfold d; fun_prop
 have h₂:Continuous (fun y => F.weight x+d y x):=by unfold d; fun_prop
 have h0:d x x=0:=by simp [d]
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le
  (show Tendsto (fun y => F.weight x-d x y) (𝓝 x) (𝓝 (F.weight x)) by
   simpa only [h0,sub_zero] using h₁.tendsto x)
  (show Tendsto (fun y => F.weight x+d y x) (𝓝 x) (𝓝 (F.weight x)) by
   simpa only [h0,add_zero] using h₂.tendsto x)
  (fun y => sub_le_comm.mp (F.weight_sub x y))
  (fun y => sub_le_iff_le_add'.mp (F.weight_sub y x))
private lemma measurable_aux:
  Measurable (F.retune fun i (x:F.ι → ℝ) => x i).weight:=
 (continuous_weight _ (fun i => continuous_apply i)).measurable
section
variable [MeasurableSpace T] {μ:Measure T}
lemma aemeasurable_weight (h : ∀ i,AEMeasurable (F.threshold i) μ):AEMeasurable F.weight μ:=
 F.measurable_aux.comp_aemeasurable
  (AEMeasurable.of_eval (f:=fun x i => F.threshold i x) h)
variable {F G} in
lemma Tame.integrable (h:F.Tame μ):Integrable F.weight μ:=by
 let:=Fintype.ofFinite F.ι
 obtain ⟨b,hi,hb⟩:=h.upper
 have hh:Integrable (fun x => ∑ i,(F.row i).k*(b x)⁺) μ:=
  integrable_finsetSum _ fun _ _ => hi.pos_part.const_mul _
 refine hh.mono' (F.aemeasurable_weight h.meas).aestronglyMeasurable ?_
 filter_upwards [hb] with x hx
 rw [Real.norm_of_nonneg (F.weight_nonneg x)]
 exact (F.weight_le x).trans (Finset.sum_le_sum fun i _ =>
  mul_le_mul_of_nonneg_left (posPart_mono (hx i)) (Nat.cast_nonneg _))
lemma integrable_weight (h : ∀ i,Integrable (F.threshold i) μ):Integrable F.weight μ:=
 (tame_of_integrable h).integrable
variable {F G} in
lemma Tame.integrable_len (h:F.Tame μ) (g:G.Tame μ):
  Integrable (fun x => len (F.kernel x) (G.kernel x)) μ:=
 ((h.concat g).integrable.sub h.integrable).congr (Eventually.of_forall fun x =>
  sub_eq_of_eq_add' (F.weight_concat G x))
end
lemma weight_comp_of_surj {e:E →+ D} (he:Function.Surjective e) (x:T):
  (F.comp e).weight x=F.weight x:=by
 rw [weight,kernel_comp]
 exact len_top_comap_surj (Bits.map_surjective p he) _
lemma kernel_prod (G:Tests p E T) (x:T):
  (F.prod G).kernel x =
   ((F.kernel x).prod (G.kernel x)).comap
    (Bits.prod p D E:_ →ₗ[Ink p] _):=by
 rw [prod,kernel_concat,kernel_comp,kernel_comp]
 ext; simp [Submodule.mem_prod,Bits.prod_fst,Bits.prod_snd]
lemma weight_prod (G:Tests p E T) (x:T):
  (F.prod G).weight x=F.weight x+G.weight x:=by
 rw [weight,kernel_prod,len_top_comap_equiv]
 exact len_top_prod (F.thin _) (G.thin _)
def loss (x:T) (t:ℝ):ℝ:=len (slide t (G.kernel x)) (F.kernel x)
lemma loss_nonneg (x:T) (t:ℝ):0≤F.loss G x t:=len_nonneg ..
lemma loss_le_weight (x:T) (t:ℝ):F.loss G x t≤F.weight x:=
 len_le_top _ (F.thin x)
lemma loss_anti (x:T):Antitone (F.loss G x):=
 fun _ _ h => len_mono (F.thin x) (slide_anti h _) le_rfl
lemma loss_of_le {x:T} (h:G.kernel x≤F.kernel x) (t:ℝ):F.loss G x t=0:=
 len_zero ((slide_le ..).trans h)
lemma loss_vanish {x:T} {t} (h:slide t ⊤≤F.kernel x):F.loss G x t=0:=
 len_zero ((slide_mono _ le_top).trans h)
variable [Finite D] (hd:Dies p D)
include hd
lemma loss_sub (x:T) (s t:ℝ):
  F.loss G x s-F.loss G x t≤Real.log (Nat.card D)/Real.log p*(t⁺ - s⁺)⁺ := by
 rw [sub_le_iff_le_add, ← Bits.len_slide_slide hd (G.thin x)]
 exact len_triangle _ ((Bits.thin_slide_iff hd).mpr (G.thin x)) (F.thin x)
lemma weight_bound {x:T} {t} (h:slide t ⊤≤F.kernel x):
  F.weight x≤Real.log (Nat.card D)/Real.log p*t⁺ := by
 rw [← Bits.len_slide_top hd]
 exact len_mono (Bits.thin_slide hd t) le_rfl h
lemma weight_shift {t:T → ℝ} {x} (h:0≤t x):
  (F.shift t).weight x=Real.log (Nat.card D)/Real.log p*t x+F.weight x:=by
 rw [weight,kernel_shift _ hd h,Bits.len_top_slide hd (F.thin _),posPart_of_nonneg h,weight]
lemma forward {t:T → ℝ} {x} (h:0≤t x):
  (F.concat (G.shift t)).weight x =
   Real.log (Nat.card D)/Real.log p*t x+G.weight x+F.loss G x (t x):=by
 rw [← weight_shift G hd h,weight,kernel_concat,inf_comm,
  len_top_inf ((G.shift t).thin x) (F.thin x),weight,loss,kernel_shift _ hd h]
lemma backward {t:T → ℝ} {x} (h:t x≤0):
  (F.concat (G.shift t)).weight x=F.weight x+G.loss F x (-t x):=by
 have hs:=Bits.len_top_slide hd ((F.thin x).inf ((G.shift t).thin x)) (-t x)
 rw [F.slide_joint G hd h,len_top_inf ((Bits.thin_slide_iff hd).mpr (F.thin x)) (G.thin x),
  Bits.len_top_slide hd (F.thin x),add_assoc] at hs
 rw [weight,kernel_concat]
 exact add_left_cancel hs.symm
lemma integrable_loss [MeasurableSpace T] {μ:Measure T}
  (hf:F.Tame μ) (hg:G.Tame μ) {t:T → ℝ} (ht:Integrable t μ):
  Integrable (fun x => F.loss G x (t x)) μ:=by
 refine ((hg.shift ht.pos_part).integrable_len hf).congr (Eventually.of_forall fun x => ?_)
 change len ((G.shift fun x => (t x)⁺).kernel x) _=F.loss G x (t x)
 rw [kernel_shift G hd (t:=fun x => (t x)⁺) (posPart_nonneg _),slide_posPart,loss]
end Tests
namespace Tests
variable {p:Nat.Primes} {D E:Type} [AddCommGroup D] [AddCommGroup E]
 (F G:Tests p D ℝ)
def bill:ℝ := ∫ r,F.weight r ∂ringMeasure p
lemma bill_nonneg:0≤F.bill:=integral_nonneg F.weight_nonneg
lemma bill_comp_of_surj {e:E →+ D} (he:Function.Surjective e):
  (F.comp e).bill=F.bill:=
 integral_congr_ae (Eventually.of_forall (F.weight_comp_of_surj he))
variable {F G} {m n:ℝ}
lemma bill_prod {G:Tests p E ℝ} (hf:F.Ribbon m) (hg:G.Ribbon n):
  (F.prod G).bill=F.bill+G.bill:=by
 unfold bill
 simp_rw [weight_prod]
 exact integral_add hf.tame.integrable hg.tame.integrable
lemma linear_integral (p:Nat.Primes) (b m:ℝ):
  ∫ r,b/Real.log p*(m*r) ∂ringMeasure p=b*m:=by
 have hp:=Real.log_pos (p_one p)
 rw [integral_const_mul,integral_const_mul,ring_integral]
 field_simp
variable [Finite D] (hd:Dies p D)
include hd
lemma Ribbon.weight_le (hf:F.Ribbon m) {r} (hr:r∈belt p):
  F.weight r≤Real.log (Nat.card D)/Real.log p*(m*r):=by
 simpa only [posPart_of_nonneg (mul_nonneg hf.nn (belt_pos p hr).le)] using
  F.weight_bound hd (hf.slide_le hr)
lemma Ribbon.bill_le (hf:F.Ribbon m):
  F.bill≤Real.log (Nat.card D)*m:=by
 rw [← linear_integral p]
 exact integral_mono_ae hf.tame.integrable (((ring_integrable p).const_mul _).const_mul _)
  ((belt_ae p).mono fun _ hr => hf.weight_le hd hr)
lemma bill_of_slide (hm : 0 ≤ m)
  (h : ∀ r∈belt p,F.kernel r=slide (m*r) ⊤):
  F.bill=Real.log (Nat.card D)*m:=by
 rw [← linear_integral p]
 refine integral_congr_ae ((belt_ae p).mono fun r hr => ?_)
 rw [weight,h r hr,Bits.len_slide_top hd,posPart_of_nonneg (mul_nonneg hm (belt_pos p hr).le)]
lemma bill_full (hm : 0 ≤ m) {t : ℝ → ℝ} (ht : ∀ r ∈ belt p, t r = m*r) :
  (full p D t).bill=Real.log (Nat.card D)*m:=
 bill_of_slide hd hm fun r hr => by rw [kernel_full hd,ht r hr]
lemma bill_of_shift (hf : F.Ribbon n) (hm : 0 ≤ m)
  (h : ∀ r∈belt p,G.kernel r=slide (m*r) (F.kernel r)):
  G.bill=Real.log (Nat.card D)*m+F.bill:=by
 rw [← linear_integral p,bill,bill, ← integral_add
  (((ring_integrable p).const_mul _).const_mul _) hf.tame.integrable]
 refine integral_congr_ae ((belt_ae p).mono fun r hr => ?_)
 rw [weight,h r hr,Bits.len_top_slide hd (F.thin _),
  posPart_of_nonneg (mul_nonneg hm (belt_pos p hr).le)]
 rfl
end BSD.H.Tests
end CurveBSD
end
section
universe w v u v' u'
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Transport
open CurveBSD
open CategoryTheory CategoryTheory Category Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable {I:Type w} {C:I → Type u} {D:Type u'}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable [∀ i,MonoidalCategory (C i)] [MonoidalCategory D]
variable {R:Transport C D}
def unit (R:Transport C D) [R.P.IsMonoidal] [R.F.Monoidal]:
  R.Rep (fun _ => 𝟙_ _) (𝟙_ _):=
 ⟨(𝟙_ R.P.FullSubcategory).property,asIso (η R.F)⟩
namespace Rep
variable [R.P.IsMonoidal]
variable {X Y Z T : ∀ i,C i} {A B E G:D}
section
variable [R.F.Monoidal]
variable (x:R.Rep X A) (y:R.Rep Y B) (z:R.Rep Z E)
noncomputable def tensorPacket:
  { r:R.Rep (fun i => X i ⊗ Y i) (A ⊗ B) //
    r.iso.hom=(δ R.F x.family y.family ≫ (x.iso.hom ⊗ₘ y.iso.hom)) }:=
 ⟨⟨(x.family ⊗ y.family).property,asIso (δ R.F x.family y.family ≫
  (x.iso.hom ⊗ₘ y.iso.hom))⟩,rfl⟩
protected def tensor:R.Rep (fun i => X i ⊗ Y i) (A ⊗ B):=
 (x.tensorPacket y).1
lemma tensor_iso_hom:(x.tensor y).iso.hom =
  (δ R.F x.family y.family ≫ (x.iso.hom ⊗ₘ y.iso.hom)):=
 (x.tensorPacket y).2
variable {x y z}
variable {w:R.Rep T G}
variable {f : ∀ i,X i ⟶ Y i} {a:A ⟶ B} {g : ∀ i,Z i ⟶ T i} {b:E ⟶ G}
protected lemma Hom.tensor (h:x.Hom y f a) (k:z.Hom w g b):
  (x.tensor z).Hom (y.tensor w) (fun i => f i ⊗ₘ g i) (a ⊗ₘ b):=by
 apply Hom.of_comm
 rw [tensor_iso_hom,tensor_iso_hom]
 change R.F.map (x.liftHom y f ⊗ₘ z.liftHom w g) ≫ _=_
 rw [← δ_natural_assoc,assoc,tensorHom_comp_tensorHom,h.comm,k.comm,
  tensorHom_comp_tensorHom]
protected lemma Sub.tensor {S : ∀ i,Subobject (X i)} {L : ∀ i,Subobject (Y i)}
  {P:Subobject A} {Q:Subobject B} (h:x.Sub S P) (k:y.Sub L Q):
  (x.tensor y).Sub (fun i => (S i).tensor (L i)) (P.tensor Q):=
 (h.arrow.tensor k.arrow).image
end
end Rep
namespace Rep
variable [R.P.IsMonoidal] [R.F.Monoidal]
variable {J:Type*} {X Y:J → ∀ i,C i} {A B:J → D}
variable {x : ∀ j,R.Rep (X j) (A j)} {y : ∀ j,R.Rep (Y j) (B j)}
variable {f : ∀ j i,X j i ⟶ Y j i} {a : ∀ j,A j ⟶ B j}
variable [Finite J]
end Rep
section Post
variable {E:Type*} [Category* E] [Abelian E] [MonoidalCategory E]
variable (G:D ⥤ E) [PreservesFiniteLimits G] [PreservesFiniteColimits G]
omit [MonoidalCategory D] [MonoidalCategory E] in
instance [R.P.IsMonoidal]:(R.post G).P.IsMonoidal:=
 inferInstanceAs R.P.IsMonoidal
variable [R.P.IsMonoidal]
instance [R.F.Monoidal] [G.Monoidal]:(R.post G).F.Monoidal:=
 (inferInstance:(R.F ⋙ G).Monoidal)
instance [∀ i,BraidedCategory (C i)] [BraidedCategory D] [BraidedCategory E]
  [R.F.Braided] [G.Braided]:(R.post G).F.Braided:=
 (inferInstance:(R.F ⋙ G).Braided)
namespace Rep
variable [R.F.Monoidal] [G.Monoidal]
variable {X Y : ∀ i,C i} {A B:D}
end Rep
end Post
section Total
local instance:(⊤:ObjectProperty (∀ i,C i)).IsMonoidal where
 prop_unit:=trivial
 prop_tensor:=by intros; trivial
variable (F:(∀ i,C i) ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
omit [MonoidalCategory D] in
instance:(total F).P.IsMonoidal:=
 inferInstanceAs (⊤:ObjectProperty (∀ i,C i)).IsMonoidal
instance [F.Monoidal]:(total F).F.Monoidal:=
 (inferInstance:((⊤:ObjectProperty (∀ i,C i)).ι ⋙ F).Monoidal)
instance [∀ i,BraidedCategory (C i)] [BraidedCategory D]
  [F.Braided]:(total F).F.Braided:=
 (inferInstance:((⊤:ObjectProperty (∀ i,C i)).ι ⋙ F).Braided)
end Total
section Eval
variable {i:I} {F:C i ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
noncomputable local instance projection1645L261p1:BsdAux.TypeOf (@comp_preservesFiniteLimits) := @comp_preservesFiniteLimits
noncomputable local instance projection1645L261p2:BsdAux.TypeOf (@comp_preservesFiniteColimits) := @comp_preservesFiniteColimits
omit [MonoidalCategory D] in
instance:(eval i F).P.IsMonoidal:=
 inferInstanceAs (total (Pi.eval C i ⋙ F)).P.IsMonoidal
instance [F.Monoidal]:(eval i F).F.Monoidal:=
 (inferInstance:(total (Pi.eval C i ⋙ F)).F.Monoidal)
instance [∀ i,BraidedCategory (C i)] [BraidedCategory D]
  [F.Braided]:(eval i F).F.Braided:=
 (inferInstance:(total (Pi.eval C i ⋙ F)).F.Braided)
namespace Rep
variable [F.Monoidal]
variable {X Y : ∀ i,C i} {A B:D}
end Rep
end Eval
section Single
variable {E:Type*} [Category* E] [Abelian E] [MonoidalCategory E]
variable (F:E ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Monoidal]
end Single
end CurveBSD.BSD.SharedCat.Transport
end
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Prepare
open Filter Real Finset
open scoped Classical Topology
variable {F:Level} {U:Set Nat.Primes} {ε:ℝ}
def Wind (F:Level) (U:Set Nat.Primes) (ε m R Z:ℝ)
  (B:Finset Nat.Primes):=
 ∀ (x l r:ℝ), |x| ≤ R → -1≤l → r≤1 → m≤r-l →
  ∀ C:Finset F.G,
   let target:=(C.card/(Fintype.card F.G:ℝ))*(exp r-exp l)*exp (Z-x)
   ∃ T:Finset (FPlace F),
    (∀ v∈T,v.p∈B∧v.p∈U∧F.Unram v.p∧v.frobOver ℚ∈C ∧
     x+logPeriod v.p-Z∈Set.Ioc l r) ∧
    |(∑ v∈T,F.mass (.finite v)*logPeriod v.p)-target| ≤ ε*target
private def piece (F:Level) (t:ℝ):=(exp t-1)/F.degree
private lemma one_width (hU:U∈cofinite) (g:F.G) {t:ℝ} (ht:0<t):
  ∃ T:ℝ → Finset (FPlace F),
   (∀ z, ∀ v∈T z,v.p∈U∧F.Unram v.p∧v.frobOver ℚ=g ∧
    logPeriod v.p∈Set.Ioo z (t+z)) ∧
   Tendsto (fun z ↦ (∑ v∈T z,F.mass (.finite v)*logPeriod v.p)/exp z)
    atTop (𝓝 (piece F t)):=by
 let S:=U∩{p | F.Unram p}
 let V z:={v:FPlace F | v.p∈S∧v.frobOver ℚ=g ∧
  (v.p:ℝ)∈Set.Ioo (1*exp z) (exp t*exp z)}
 have ok z v (hv:v∈V z):v.p∈U∧F.Unram v.p∧v.frobOver ℚ=g ∧
   logPeriod v.p∈Set.Ioo z (t+z):=by
  obtain ⟨⟨hU,hF⟩,e,a,b⟩:=hv
  have hp:(0:ℝ)<v.p:=by exact_mod_cast v.p.prop.pos
  refine ⟨hU,hF,e,?_,?_⟩
  · rw [← exp_lt_exp,logPeriod,exp_log hp]
    simpa using a
  · rw [← exp_lt_exp,logPeriod,exp_log hp,exp_add]
    exact b
 have fin z:(V z).Finite:=(P1.finite_place_log_le F (t+z)).subset
  (fun v hv ↦ (ok z v hv).2.2.2.2.le)
 refine ⟨fun z ↦ (fin z).toFinset,fun z v hv ↦ ok z v ((fin z).mem_toFinset.mp hv),?_⟩
 have a:=P1.chebotarev_mul (show S∈cofinite from inter_mem hU F.eventually_unram) g
  zero_lt_one (one_le_exp_iff.mpr ht.le)
 refine (a.comp tendsto_exp_atTop).congr fun z ↦ ?_
 simp only [Function.comp_apply]
 rw [tsum_eq_sum (s:=(fin z).toFinset)]
 · exact congrArg (·/exp z) (sum_congr rfl fun v hv ↦
    Set.indicator_of_mem ((fin z).mem_toFinset.mp hv) _)
 · exact fun v hv ↦ Set.indicator_of_notMem (mt (fin z).mem_toFinset.mpr hv) _
private def Window (U:Set Nat.Primes) (ε:ℝ) (g:F.G) (z t:ℝ):=
 ∃ T:Finset (FPlace F),
  (∀ v∈T,v.p∈U∧F.Unram v.p∧v.frobOver ℚ=g ∧
   logPeriod v.p∈Set.Ioo z (t+z)) ∧
  |(∑ v∈T,F.mass (.finite v)*logPeriod v.p)-piece F t*exp z| ≤
   ε*(piece F t*exp z)
private lemma widths (hU : U ∈ cofinite) (he : 0 < ε) {m : ℝ} (hm : 0 < m) :
  ∀ᶠ z in atTop, ∀ g:F.G, ∀ t∈Set.Icc m 2,Window U ε g z t:=by
 refine eventually_all.mpr fun g ↦ isCompact_Icc.induction_on
  (p:=fun K ↦ ∀ᶠ z in atTop, ∀ t∈K,Window U ε g z t) (by simp) ?_ ?_ ?_
 · exact fun _ _ sub h ↦ h.mono fun _ hz t ht ↦ hz t (sub ht)
 · exact fun _ _ h k ↦ (h.and k).mono fun _ hz t ht ↦ Or.elim ht (hz.1 t) (hz.2 t)
 intro x hx
 suffices a : ∀ᶠ p in (atTop:Filter ℝ) ×ˢ 𝓝 x,Window U ε g p.1 p.2 by
  obtain ⟨_,hz,pt,ht,h⟩:=eventually_prod_iff.mp a
  exact ⟨{t | pt t},mem_nhdsWithin_of_mem_nhds ht,hz.mono fun _ h₁ _ h₂ ↦ h h₁ h₂⟩
 have pos:=hm.trans_le hx.1
 have px:0<piece F x:=div_pos (sub_pos.mpr (one_lt_exp_iff.mpr pos))
  (Nat.cast_pos.mpr F.degree_pos)
 have ct:Tendsto (piece F) (𝓝 x) (𝓝 (piece F x)):=by unfold piece; exact
  (((continuous_exp.sub continuous_const).div_const _).tendsto x)
 have choose : ∀ᶠ w in 𝓝[<] x,0<w∧w<x ∧ |piece F w-piece F x| < ε*piece F x:=
  ((eventually_gt_nhds pos).filter_mono nhdsWithin_le_nhds).and
   (eventually_mem_nhdsWithin.and (((ct.sub_const _).abs.eventually (eventually_lt_nhds
    (by simpa using mul_pos he px))).filter_mono nhdsWithin_le_nhds))
 obtain ⟨w,wp,wx,small⟩:=choose.exists
 obtain ⟨T,ok,lim⟩:=one_width hU g wp
 filter_upwards [tendsto_snd.eventually (eventually_ge_nhds wx),
  ((lim.comp tendsto_fst).sub (ct.comp tendsto_snd)).abs.eventually_lt
   ((ct.comp tendsto_snd).const_mul ε) small] with p hp sum
 refine ⟨T p.1,fun v hv ↦ ?_,?_⟩
 · obtain ⟨a,b,c,d,e⟩:=ok p.1 v hv
   exact ⟨a,b,c,d,e.trans_le (by gcongr)⟩
 · rw [← mul_assoc,← div_le_iff₀ (exp_pos p.1),← abs_of_pos (exp_pos p.1),
    ← abs_div,abs_of_pos (exp_pos p.1),sub_div,mul_div_cancel_right₀ _ (exp_pos _).ne']
   exact sum.le
theorem windy (F : Level) (hU : U ∈ cofinite) (he : 0 < ε) {m : ℝ} (hm : 0 < m) (R : ℝ) :
  ∀ᶠ Z in atTop, ∃ B,Wind F U ε m R Z B:=by
 obtain ⟨a,ha⟩:=eventually_atTop.mp (widths (F:=F) hU he hm)
 filter_upwards [eventually_ge_atTop (a+R+1)] with Z hZ
 have bd:=P1.finite_place_log_le F (Z+R+1)
 refine ⟨bd.toFinset.image FPlace.p,fun x l r hx hl hr len C ↦ ?_⟩
 let z:=Z-x+l
 have hz:a≤z:=by unfold z; linarith only [hl,(abs_le.mp hx).2,hZ]
 choose T ok sum using fun g ↦ ha z hz g (r-l) ⟨len,by linarith only [hl,hr]⟩
 intro target
 refine ⟨C.biUnion T,fun v hv ↦ ?_,?_⟩
 · obtain ⟨g,hg,hv⟩:=mem_biUnion.mp hv
   obtain ⟨u,n,e,lo,hi⟩:=ok g v hv
   unfold z at lo hi
   have mem:logPeriod v.p≤Z+R+1:=by linarith only [hr,(abs_le.mp hx).1,hi]
   exact ⟨mem_image_of_mem _ (bd.mem_toFinset.mpr mem),u,n,e.symm ▸ hg,
    by linarith only [lo],by linarith only [hi]⟩
 · have disj:(C:Set F.G).PairwiseDisjoint T:=fun g _ h _ ne ↦ disjoint_left.mpr
    fun v hg hh ↦ ne ((ok g v hg).2.2.1.symm.trans (ok h v hh).2.2.1)
   have eq:target = ∑ _∈C,piece F (r-l)*exp z:=by
    unfold z target piece
    rw [← Nat.card_eq_fintype_card,F.card_G,sum_const,nsmul_eq_mul,exp_sub r,exp_add]
    field_simp
   rw [sum_biUnion disj,eq,mul_sum, ← sum_sub_distrib]
   exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ ↦ sum _)
end CurveBSD.BSD.P2.Primary.Prepare
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter Topology CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
variable {A:Arith} {X:A.C}
structure Fees (X:A.C) where
 depth:Depth A
 due:Cut X → ℝ
 nonneg x:0≤due x
 bound [Shifts A] [H.Good A] [Bundle X] {x y}:Rational x → Rational y →
  due x-due y≤dirDist x y*depth.cost
 exchange [Shifts A] [H.Good A] [Bundle X] {x y}:Rational x → Rational y →
  due (x⊓y)+due (x⊔y)≤due x+due y+depth.excess x y
namespace Fees
instance:Zero (Fees X) where
 zero:={
  depth:=0
  due:=fun _ => 0
  nonneg:=fun _ => le_rfl
  bound:=by simp
  exchange:=by
   intro _ _ _ _ _ hx hy
   simpa only [add_zero,zero_add] using Depth.excess_nonneg 0 hx.visible hy.visible }
@[simp] lemma due_zero (x:Cut X):(0:Fees X).due x=0:=rfl
private lemma submod {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z]
  [LengthLattice Z] (u v t:Z):
  dirDist (u⊓v) t+dirDist (u⊔v) t≤dirDist u t+dirDist v t:=by
 simp only [dirDist_eq_size_sup_sub]
 rw [sub_add_sub_comm,sub_add_sub_comm (size (u⊔t)),
  ← size_inf_add_size_sup (u⊔t) (v⊔t)]
 refine sub_le_sub (add_le_add (size_mono ?_) (size_mono ?_)) le_rfl
 · exact le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)
 · exact sup_le (sup_le (le_trans le_sup_left le_sup_left)
    (le_trans le_sup_left le_sup_right)) (le_trans le_sup_right le_sup_left)
def single (d:Depth A) (t:Cut X):Fees X where
 depth:=d
 due x:=dirDist (d.sp x) (d.sp t)
 nonneg _:=dirDist_nonneg ..
 bound:=by
  intro _ _ _ x y hx hy
  rw [sub_le_iff_le_add]
  exact (dirDist_triangle _ (d.sp y) _).trans (add_le_add (d.fee_le hx.visible hy.visible) le_rfl)
 exchange:=by
  intro _ _ _ x y hx hy
  rw [d.excess_sup hx.visible hy.visible]
  have vv:=(hx.inf hy).visible
  have hl:=dirDist_mono (le_inf (d.sp_mono vv hx.visible inf_le_left)
   (d.sp_mono vv hy.visible inf_le_right)) (le_refl (d.sp t))
  have hr:=dirDist_triangle (d.sp (x⊔y)) (d.sp x⊔d.sp y) (d.sp t)
  linarith only [hl,hr,submod (d.sp x) (d.sp y) (d.sp t)]
def plus (g f:Fees X) (h:g.depth.Coprm f.depth):Fees X where
 depth:=g.depth+f.depth
 due x:=g.due x+f.due x
 nonneg x:=add_nonneg (g.nonneg x) (f.nonneg x)
 bound:=by
  intro _ _ _ x y hx hy
  rw [Depth.cost_add,mul_add,add_sub_add_comm]
  exact add_le_add (g.bound hx hy) (f.bound hx hy)
 exchange:=by
  intro _ _ _ x y hx hy
  have eq:dirDist ((g.depth+f.depth).spec x) ((g.depth+f.depth).spec y) =
    dirDist (g.depth.spec x) (g.depth.spec y) +
     dirDist (f.depth.spec x) (f.depth.spec y):=
   h.gap_add _ _
  have e:=add_le_add (g.exchange hx hy) (f.exchange hx hy)
  unfold Depth.excess at *
  simp only [Depth.fee,Depth.sp_eq _ hx,Depth.sp_eq _ hy] at *
  rw [eq,Depth.cost_add]
  linarith only [e]
variable [Shifts A] [H.Good A] [Bundle X] {x y:Cut X}
lemma mono (g:Fees X) (hx:Rational x) (hy:Rational y) (le:x≤y):
  g.due x≤g.due y:=by
 simpa [dirDist_eq_zero.mpr le] using g.bound hx hy
lemma super (g:Fees X) (hx:Rational x) (hy:Rational y):
  cutDeg x-g.due x+(cutDeg y-g.due y) ≤
   cutDeg (x⊓y)-g.due (x⊓y)+(cutDeg (x⊔y)-g.due (x⊔y)):=by
 linarith only [g.exchange hx hy,g.depth.excess_le hx hy]
end Fees
def toll (b:Tilt (Cut X)) (x:Cut X):=b.weight*size x-b.score x
@[simp] lemma toll_nil (x:Cut X):toll [] x=0:=by simp [toll]
@[simp] lemma toll_cons (b:Tilt (Cut X)) (t:Cut X×ℝ≥0) (x:Cut X):
  toll (t::b) x=t.2*dirDist x t.1+toll b x:=by
 simp [toll,dirDist]; ring
@[simp] lemma toll_append (b b':Tilt (Cut X)) (x:Cut X):
  toll (b ++ b') x=toll b x+toll b' x:=by
 simp [toll]; ring
lemma toll_nonneg (b:Tilt (Cut X)) (x:Cut X):0≤toll b x:=by
 induction b with
 | nil => simp
 | cons t _ ih =>
   rw [toll_cons]
   exact add_nonneg (mul_nonneg t.2.coe_nonneg (dirDist_nonneg ..)) ih
@[simp] lemma toll_bot (b:Tilt (Cut X)):toll b ⊥=0:=by simp [toll]
lemma toll_continuous (b:Tilt (Cut X)):Continuous (toll b):=
 (continuous_const.mul continuous_size).sub (Tilt.score_continuous b)
lemma toll_submod (b:Tilt (Cut X)) (x y:Cut X):
  toll b (x⊓y)+toll b (x⊔y)≤toll b x+toll b y:=by
 unfold toll
 linarith only [Tilt.supermodular b x y,
  congrArg (b.weight * ·) (size_inf_add_size_sup x y)]
structure Game (X:A.C) where
 z:TimeAxis
 tilt:Tilt (Cut X)
 fees:Fees X
structure Arena (X:A.C) where
 lo:Cut X
 hi:Cut X
 le:lo≤hi
 rational:Rational lo
namespace Arena
def cap (t:Cut X):Arena X:=⟨⊥,t,bot_le,rational_bot _⟩
instance:Top (Arena X) where top:=cap ⊤
structure Allows (d:Arena X) (x:Cut X):Prop where
 rat:Rational x
 left:d.lo≤x
 right:x≤d.hi
variable {x y:Cut X} {d:Arena X}
lemma Allows.inf (hx:d.Allows x) (hy:d.Allows y):d.Allows (x⊓y):=
 ⟨hx.rat.inf hy.rat,le_inf hx.left hy.left,inf_le_left.trans hx.right⟩
lemma Allows.sup (hx:d.Allows x) (hy:d.Allows y):d.Allows (x⊔y):=
 ⟨hx.rat.sup hy.rat,hx.left.trans le_sup_left,sup_le hx.right hy.right⟩
lemma allows_top (hx:Rational x):(⊤:Arena X).Allows x:=⟨hx,bot_le,le_top⟩
lemma allows_cap (hx:Rational x) (le:x≤y):(cap y).Allows x:=⟨hx,bot_le,le⟩
end Arena
namespace Game
open Arena
variable (g:Game X) {x y:Cut X}
def score (w:ℝ) (x:Cut X):=
 (cutDeg x-g.fees.due x)/g.z.R+w*size x-toll g.tilt x
lemma score_add (w s:ℝ) (x:Cut X):
  g.score (w+s) x=g.score w x+s*size x:=by unfold score; ring
lemma score_sub (w s:ℝ) (x:Cut X):
  g.score (w-s) x=g.score w x-s*size x:=by unfold score; ring
variable [Shifts A] [H.Good A] [Bundle X]
lemma score_super (w:ℝ) (hx:Rational x) (hy:Rational y):
  g.score w x+g.score w y≤g.score w (x⊓y)+g.score w (x⊔y):=by
 unfold score
 have h:=div_le_div_of_nonneg_right (g.fees.super hx hy) g.z.R_pos.le
 simp only [add_div] at h
 linarith only [h,toll_submod g.tilt x y,congrArg (w * ·) (size_inf_add_size_sup x y)]
omit [Shifts A] [H.Good A] [Bundle X] in
private lemma condition (x:Cut X) (t:ℝ):
  t≤g.score 0 x ↔ (t+toll g.tilt x)*g.z.R+g.fees.due x≤cutDeg x:=by
 rw [score,zero_mul,add_zero,le_sub_iff_add_le,le_div_iff₀ g.z.R_pos,le_sub_iff_add_le]
omit [Shifts A] [H.Good A] [Bundle X] in
private lemma lower (x:Cut X) (t:ℝ) (h:t≤g.score 0 x):t*g.z.R≤cutDeg x:=
 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (toll_nonneg g.tilt x))
  g.z.R_pos.le).trans ((le_add_of_nonneg_right (g.fees.nonneg x)).trans
   ((g.condition x t).mp h))
private lemma closed (d:Arena X) (t:ℝ):
  IsClosed {x | d.Allows x∧t≤g.score 0 x}:=by
 refine isClosed_iff_frequently.mpr fun x hx => ?_
 obtain ⟨rx,_⟩:=le_cutDeg_of_tendsto_of_frequently
  tendsto_id tendsto_const_nhds (hx.mono fun y hy => ⟨hy.1.rat,g.lower y t hy.2⟩)
 have hx':x∈Set.Icc d.lo d.hi:=
  isClosed_Icc.mem_of_frequently_of_tendsto
   (hx.mono fun y hy => ⟨hy.1.left,hy.1.right⟩) tendsto_id
 have h:=le_cutDeg_of_tendsto_of_frequently tendsto_id
  ((((toll_continuous g.tilt).tendsto x).const_add t).mul_const g.z.R |>.add
   (((continuous_dirDist.comp (continuous_const.prodMk continuous_id):
       Continuous (dirDist x)).tendsto x).mul_const g.fees.depth.cost
     |>.const_sub (g.fees.due x)))
  (hx.mono fun y hy => ⟨hy.1.rat,(add_le_add le_rfl
    (sub_le_comm.mp (g.fees.bound rx hy.1.rat))).trans ((g.condition y t).mp hy.2)⟩)
 exact ⟨⟨rx,hx'.1,hx'.2⟩,(g.condition x t).mpr (by simpa [dirDist_self] using h.2)⟩
private def start (d:Arena X):MaxProblem (Cut X) where
 dom:={x | d.Allows x}
 deg:=g.score 0
 nonempty:=⟨d.lo,d.rational,le_rfl,d.le⟩
 bounded:=⟨Hcut (⊤:Cut X) 0/g.z.R,fun x hx =>
  (le_div_iff₀ g.z.R_pos).mpr ((g.lower x _ le_rfl).trans
   (by simpa [cutChi] using hx.rat.le_Hcut le_top 0))⟩
 closed:=g.closed d
 inf_mem:=fun _ _ hx hy => Allows.inf hx hy
 sup_mem:=fun _ _ hx hy => Allows.sup hx hy
 supermodular:=fun _ _ hx hy => g.score_super 0 hx.rat hy.rat
def value (d:Arena X) (w:ℝ):=(g.start d).transform (-w)
def great (d:Arena X) (w:ℝ):=(g.start d).level (-w)
def least (d:Arena X) (w:ℝ):=(g.start d).strict (-w)
structure Wins (d:Arena X) (w:ℝ) (x:Cut X):Prop extends d.Allows x where
 eq:g.score w x=g.value d w
variable {w:ℝ} {d:Arena X}
lemma score_le (hx:d.Allows x) (w:ℝ):g.score w x≤g.value d w:=by
 change x∈(g.start d).dom at hx
 simpa [value,start, ← score_add] using (g.start d).le_transform hx (-w)
private lemma wins_iff:g.Wins d w x ↔ (g.start d).Wins (-w) x:=by
 simp [MaxProblem.Wins,start, ← score_add]
 exact ⟨fun h => ⟨h.toAllows,h.eq⟩,fun ⟨h,e⟩ => ⟨h,e⟩⟩
lemma wins_great (d:Arena X) (w:ℝ):g.Wins d w (g.great d w):=
 g.wins_iff.mpr ((g.start d).wins_level _)
lemma wins_least (d:Arena X) (w:ℝ):g.Wins d w (g.least d w):=
 g.wins_iff.mpr ((g.start d).wins_strict _)
lemma wins (hx:d.Allows x) (h:g.value d w≤g.score w x):g.Wins d w x:=
 ⟨hx,(g.score_le hx w).antisymm h⟩
lemma value_le {b:ℝ} (h : ∀ x,d.Allows x → g.score w x≤b):g.value d w≤b:=
 (g.wins_great d w).eq ▸ h _ (g.wins_great d w).toAllows
variable {g} in
lemma Wins.le (h:g.Wins d w x):x≤g.great d w:=(g.wins_iff.mp h).le_level
variable {g} in
lemma Wins.ge (h:g.Wins d w x):g.least d w≤x:=(g.wins_iff.mp h).strict_le
lemma great_mono (d:Arena X):Monotone (g.great d):=
 fun _ _ h => (g.start d).antitone_level (neg_le_neg h)
lemma score_lim {ι:Type*} {l:Filter ι} {f:ι → Cut X} {t:ℝ}
  (lim:Tendsto f l (𝓝 x))
  (h : ∃ᶠ i in l,d.Allows (f i)∧t≤g.score w (f i)):
  d.Allows x∧t≤g.score w x:=by
 have hc:IsClosed {y | d.Allows y∧t≤g.score w y}:=by
  simpa [MaxProblem.price,start, ← score_add] using ((g.start d).price (-w)).closed t
 exact hc.mem_of_frequently_of_tendsto h lim
lemma tendsto_great {f:ℝ → Cut X} (hf : ∀ u,g.Wins d u (f u)) (w:ℝ):
  Tendsto f (𝓝[>] w) (𝓝 (g.great d w)):=by
 have h (s:ℝ):(g.start d).Wins s (f (-s)):=by simpa using g.wins_iff.mp (hf (-s))
 simpa [Function.comp_def] using!
  ((g.start d).tendsto_level h (-w)).comp tendsto_neg_nhdsGT
lemma tendsto_least {f:ℝ → Cut X} (hf : ∀ u,g.Wins d u (f u)) (w:ℝ):
  Tendsto f (𝓝[<] w) (𝓝 (g.least d w)):=by
 have h (s:ℝ):(g.start d).Wins s (f (-s)):=by simpa using g.wins_iff.mp (hf (-s))
 simpa [Function.comp_def] using!
  ((g.start d).tendsto_strict h (-w)).comp tendsto_neg_nhdsLT
lemma value_bounds (d:Arena X) (w:ℝ) {h:ℝ} (hh:0≤h):
  0≤g.value d (w+h)-g.value d w ∧
  g.value d (w+h)-g.value d w≤h*P2.H.mass X:=by
 constructor
 · rw [sub_nonneg]
   refine g.value_le fun x hx => le_trans ?_ (g.score_le hx (w+h))
   rw [score_add]
   exact le_add_of_nonneg_right (mul_nonneg hh (size_nonneg x))
 · rw [sub_le_iff_le_add']
   refine g.value_le fun x hx => ?_
   rw [score_add]
   exact add_le_add (g.score_le hx w) (mul_le_mul_of_nonneg_left (size_cut_le _) hh)
lemma dist_le (hx:d.Allows x) (hy:d.Allows y) (w h:ℝ):
  h*dist x y≤g.value d (w+h)+g.value d (w-h)-g.score w x-g.score w y:=by
 have h₁:=g.score_le (hx.sup hy) (w+h)
 have h₂:=g.score_le (hx.inf hy) (w-h)
 rw [score_add] at h₁
 rw [score_sub] at h₂
 rw [LengthLattice.dist_eq]
 linarith only [h₁,h₂,g.score_super w hx.rat hy.rat]
end Game
def offer (z:TimeAxis) (b:Tilt (Cut X)):Game X:=⟨z,b,0⟩
lemma offer_score (z:TimeAxis) (b:Tilt (Cut X)) (w:ℝ) (x:Cut X):
  (offer z b).score w x=cutDeg x/z.R+w*size x-toll b x:=by
 simp [Game.score,offer]
lemma charge_score (z:TimeAxis) (b:Tilt (Cut X)) (t:Cut X×ℝ≥0) (w:ℝ) (x:Cut X):
  (offer z (t::b)).score w x=(offer z b).score w x-t.2*dirDist x t.1:=by
 rw [offer_score,offer_score,toll_cons]
 ring
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter Topology CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
variable {A:Arith} [Shifts A] [H.Good A] {X:A.C} [Bundle X]
open Arena
private lemma exchange {d:Arena X} {g₁ g₂:Game X} {w₁ w₂:ℝ}
  {x y} (hx:g₁.Wins d w₁ x) (hy:g₂.Wins d w₂ y)
  (h:Monotone fun x => g₂.score w₂ x-g₁.score w₁ x):
  g₁.Wins d w₁ (x⊓y)∧g₂.Wins d w₂ (x⊔y):=by
 have i:=h (le_sup_right (a:=x) (b:=y))
 have u:=hx.toAllows.inf hy.toAllows
 have v:=hx.toAllows.sup hy.toAllows
 refine ⟨g₁.wins u ?_,g₂.wins v ?_⟩ <;>
  linarith only [i,hx.eq,hy.eq,g₁.score_super w₁ hx.rat hy.rat,
   g₁.score_le u w₁,g₂.score_le v w₂]
private lemma force (g:Game X) (w:ℝ) (d e:Arena X)
  (p:Cut X → ℝ) (cp:Continuous p) (hp : ∀ x,0≤p x)
  (he : ∀ x,e.Allows x ↔ d.Allows x∧p x=0)
  (q:ℝ≥0 → Game X) (v c:ℝ≥0 → ℝ)
  {x} (f:ℝ≥0 → Cut X)
  (hx:Tendsto f atTop (𝓝 x)) (hf : ∀ u,(q u).Wins d (v u) (f u))
  (hs : ∀ u x,(q u).score (v u) x-c u=g.score w x-u*p x):
  Tendsto (fun u => (q u).value d (v u)-c u) atTop (𝓝 (g.value e w)) ∧
   g.Wins e w x:=by
 have lo u:g.value e w≤(q u).value d (v u)-c u:=by
  refine g.value_le fun y hy => ?_
  obtain ⟨hyd,eq⟩:=(he y).mp hy
  simpa only [hs,eq,mul_zero,sub_zero] using
   sub_le_sub ((q u).score_le hyd (v u)) (le_refl (c u))
 have px:p x=0:=by
  by_contra ne
  have top:Tendsto (fun u:ℝ≥0 => (u:ℝ)*p (f u)) atTop atTop:=
   (NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_mul_pos
    ((hp x).lt_of_ne (Ne.symm ne)) ((cp.tendsto _).comp hx)
  obtain ⟨u,h⟩:=(top.eventually (eventually_gt_atTop (g.value d w-g.value e w))).exists
  change _<(u:ℝ)*p (f u) at h
  linarith only [lo u,h,(hf u).eq,hs u (f u),g.score_le (hf u).toAllows w]
 have lim (t:ℝ) (ht : ∃ᶠ u in atTop,t≤(q u).value d (v u)-c u):
   e.Allows x∧t≤g.score w x:=by
  obtain ⟨ok,hi⟩:=g.score_lim (d:=d) (w:=w) hx (ht.mono fun u hu =>
   ⟨(hf u).toAllows,hu.trans (by
    rw [← (hf u).eq,hs]; exact sub_le_self _ (mul_nonneg u.2 (hp _)))⟩)
  exact ⟨(he x).mpr ⟨ok,px⟩,hi⟩
 obtain ⟨ok,hi⟩:=lim _ (Eventually.of_forall lo).frequently
 refine ⟨tendsto_order.mpr ⟨fun _ lt => .of_forall fun u => lt.trans_le (lo u),
  fun t lt => ?_⟩,g.wins ok hi⟩
 by_contra! h
 exact lt.not_ge ((lim t h).2.trans (g.score_le ok w))
lemma force_cap (z:TimeAxis) (b:Tilt (Cut X)) (w:ℝ) (t:Cut X):
  Tendsto (fun u => (offer z ((t,u)::b)).value ⊤ w) atTop
    (𝓝 ((offer z b).value (cap t) w)) ∧
  Tendsto (fun u => (offer z ((t,u)::b)).great ⊤ w) atTop
    (𝓝 ((offer z b).great (cap t) w)):=by
 let q u:=offer z ((t,u)::b)
 let f u:=(q u).great ⊤ w
 have hf u:(q u).Wins ⊤ w (f u):=(q u).wins_great ..
 have mono:Antitone f:=by
  intro s r h
  refine le_sup_left.trans (exchange (hf r) (hf s) (fun x y xy => ?_)).2.le
  simp only [q,charge_score]
  linarith only [mul_le_mul_of_nonneg_left
   (dirDist_mono xy (le_refl t)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
 have lim:=tendsto_atTop_iInf mono
 have fe x:(cap t).Allows x ↔ (⊤:Arena X).Allows x∧dirDist x t=0:=by
  rw [dirDist_eq_zero]
  exact ⟨fun h => ⟨allows_top h.rat,h.right⟩,fun h => allows_cap h.1.rat h.2⟩
 obtain ⟨h,wins⟩:=force (offer z b) w ⊤ (cap t) (dirDist · t)
  (continuous_dirDist.comp (continuous_id.prodMk continuous_const))
  (fun _ => dirDist_nonneg ..) fe q (fun _ => w) (fun _ => 0)
  f lim hf (by intros; rw [charge_score,sub_zero])
 simp only [sub_zero] at h
 refine ⟨h, ?_⟩
 let x:=(offer z b).great (cap t) w
 have hx:(offer z b).Wins (cap t) w x:=(offer z b).wins_great ..
 suffices h:x ≤ ⨅ u,f u by rwa [← wins.le.antisymm h]
 refine le_iInf fun u => le_sup_left.trans
  ((q u).wins (allows_top (hx.rat.sup (hf u).rat)) ?_).le
 have eq y (hy:(cap t).Allows y):(q u).score w y=(offer z b).score w y:=by
  rw [charge_score,((fe y).mp hy).2,mul_zero,sub_zero]
 have l:(cap t).Allows (x⊓f u):=
  allows_cap (hx.rat.inf (hf u).rat) (inf_le_left.trans hx.right)
 linarith only [hx.eq,(hf u).eq,(q u).score_super w hx.rat (hf u).rat,
  eq x hx.toAllows,eq _ l,(offer z b).score_le l w]
lemma force_lo (z:TimeAxis) (b:Tilt (Cut X)) (w:ℝ) (d:Arena X):
  Tendsto (fun u => (offer z ((d.lo,u)::b)).value (cap d.hi) (w+u)-u*size d.lo)
    atTop (𝓝 ((offer z b).value d w)) ∧
  Tendsto (fun u => (offer z ((d.lo,u)::b)).least (cap d.hi) (w+u))
    atTop (𝓝 ((offer z b).least d w)):=by
 let q u:=offer z ((d.lo,u)::b)
 let f u:=(q u).least (cap d.hi) (w+u)
 have hf u:(q u).Wins (cap d.hi) (w+u) (f u):=(q u).wins_least ..
 have hs u x:(q u).score (w+u) x-u*size d.lo =
   (offer z b).score w x-u*dirDist d.lo x:=by
  rw [charge_score,Game.score_add,dirDist,dirDist,inf_comm x]
  ring
 have mono:Monotone f:=by
  intro s r h
  refine (exchange (hf s) (hf r) (fun x y xy => ?_)).1.ge.trans inf_le_right
  linarith only [hs s x,hs s y,hs r x,hs r y,mul_le_mul_of_nonneg_left
   (dirDist_mono (le_refl d.lo) xy) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))]
 have lim:=tendsto_atTop_iSup mono
 have fe x:d.Allows x ↔ (cap d.hi).Allows x∧dirDist d.lo x=0:=by
  rw [dirDist_eq_zero]
  exact ⟨fun h => ⟨allows_cap h.rat h.right,h.left⟩,fun h => ⟨h.1.rat,h.2,h.1.right⟩⟩
 obtain ⟨h,wins⟩:=force (offer z b) w (cap d.hi) d (dirDist d.lo)
  (continuous_dirDist.comp (continuous_const.prodMk continuous_id))
  (fun _ => dirDist_nonneg ..) fe q (fun u => w+u) (fun u => u*size d.lo)
  f lim hf hs
 refine ⟨h, ?_⟩
 let x:=(offer z b).least d w
 have hx:(offer z b).Wins d w x:=(offer z b).wins_least ..
 suffices h : ⨆ u,f u≤x by rwa [wins.ge.antisymm h]
 refine iSup_le fun u =>
  ((q u).wins (((fe x).mp hx.toAllows).1.inf (hf u).toAllows) ?_).ge.trans inf_le_left
 have eq y (hy:d.Allows y):
   (q u).score (w+u) y-u*size d.lo=(offer z b).score w y:=by
  rw [hs,((fe y).mp hy).2,mul_zero,sub_zero]
 have r:d.Allows (x⊔f u):=⟨hx.rat.sup (hf u).rat,hx.left.trans le_sup_left,
  sup_le hx.right (hf u).right⟩
 linarith only [hx.eq,(hf u).eq,(q u).score_super (w+u) hx.rat (hf u).rat,
  eq x hx.toAllows,eq _ r,(offer z b).score_le r w]
omit [Shifts A] [H.Good A] [Bundle X] in
lemma plain_score (z:TimeAxis) (x:Cut X) (w:ℝ):
  (offer z []).score w x*z.R=cutChi x (z.R*w):=by
 rw [offer_score,toll_nil,sub_zero,add_mul,div_mul_cancel₀ _ z.R_pos.ne',cutChi]
 ring
lemma plain_value (z:TimeAxis) (d:Arena X) (w:ℝ):
  (offer z []).value d w*z.R=betweenH d.lo d.hi (z.R*w):=by
 apply le_antisymm
 · rw [← ((offer z []).wins_great d w).eq,plain_score]
   have h:=(offer z []).wins_great d w
   exact h.rat.le_betweenH h.left h.right _
 · refine csSup_le ⟨_,d.lo,d.rational,le_rfl,d.le,rfl⟩ ?_
   rintro _ ⟨x,hx,l,u,rfl⟩
   rw [← plain_score]
   exact mul_le_mul_of_nonneg_right ((offer z []).score_le ⟨hx,l,u⟩ _) z.R_pos.le
lemma plain_cap (t:Cut X) (w:ℝ):
  (offer 1 []).value (cap t) w=Hcut t w:=by
 simpa [TimeType.R,Hcut,Arena.cap] using plain_value 1 (cap t) w
private lemma plain_wins (z:TimeAxis) (d:Arena X) (s:ℝ) (x:Cut X):
  (offer z []).Wins d (-s) x ↔ Rational x∧d.lo≤x∧x≤d.hi ∧
   cutChi x (-(z.R*s))=betweenH d.lo d.hi (-(z.R*s)):=by
 rw [← mul_neg, ← plain_score, ← plain_value,mul_left_inj' z.R_pos.ne']
 grind [Game.Wins,Allows]
lemma plain_great (z:TimeAxis) (d:Arena X) (s:ℝ):
  (offer z []).great d (-s)=betweenGE d.lo d.hi (z.R*s):=
 le_antisymm
  (le_sSup ((plain_wins ..).mp ((offer z []).wins_great ..)))
  (sSup_le fun _ h => ((plain_wins ..).mpr h).le)
lemma plain_least (z:TimeAxis) (d:Arena X) (s:ℝ):
  (offer z []).least d (-s)=betweenGT d.lo d.hi (z.R*s):=
 le_antisymm
  (le_sInf fun _ h => ((plain_wins ..).mpr h).ge)
  (sInf_le ((plain_wins ..).mp ((offer z []).wins_least ..)))
variable (z:TimeAxis) (b:Tilt (Cut X))
private def scaled:Tilt (Cut X):=
 b.map fun (t,r) => (t,z.R.toNNReal*r)
omit [Shifts A] [H.Good A] [Bundle X] in
private lemma scaled_score (x:Cut X):
  Tilt.score (scaled z b) x=z.R*b.score x:=by
 induction b with
 | nil => simp [scaled]
 | cons t _ ih =>
   rw [Tilt.score_cons,scaled,List.map_cons,Tilt.score_cons]
   rw [scaled] at ih
   rw [ih]
   simp [mul_add,mul_assoc,Real.coe_toNNReal _ z.R_pos.le]
omit [Shifts A] [H.Good A] in
private lemma tilted_score {x:Cut X} (hx:Rational x) (w:ℝ):
  (offer z b).score w x*z.R =
   ((cutD X).tilt (scaled z b)).val x-z.R*(b.weight-w)*size x:=by
 rw [offer_score,toll,Degree.tilt_val _ _ ((cutD_rat _).mpr hx),scaled_score,
  cutD_val hx,sub_mul,add_mul,div_mul_cancel₀ _ z.R_pos.ne']
 ring
private lemma tilted (w:ℝ):
  (offer z b).value ⊤ w*z.R =
   ((cutD X).tilt (scaled z b)).call (z.R*(b.weight-w)):=by
 apply le_antisymm
 · have h:=(offer z b).wins_great ⊤ w
   rw [← h.eq,tilted_score z b h.rat]
   exact Degree.le_call (((cutD_rat _).mpr h.rat).tilt _) _
 · refine Degree.call_le fun x hx => ?_
   rw [Degree.tilt_rat,cutD_rat] at hx
   rw [← tilted_score z b hx]
   exact mul_le_mul_of_nonneg_right ((offer z b).score_le (allows_top hx) _) z.R_pos.le
section
open MeasureTheory
variable (Y:A.C) [Bundle Y]
lemma value_lift (s:ℝ):
  (offer z (b.via (cylR Y))).value ⊤ s =
   ∫ t,(offer z b).value ⊤ (t/z.R+s) ∂(sigma Y):=by
 apply mul_right_cancel₀ z.R_pos.ne'
 have e:scaled z (b.via (cylR Y))=(scaled z b).via (cylR Y):=by
  simp [scaled,Tilt.via,Function.comp_def]
 rw [tilted,Tilt.weight_via,e, ← integral_mul_const]
 have:=Good.frameCompat (A:=A)
 have frame:=(FrameCompat.frame Y X).tilt [] (scaled z b)
 rw [Tilt.via_nil,List.nil_append,Degree.tilt_nil] at frame
 rw [frame.call_eq,Degree.conv_comm,Degree.conv,law_cutD]
 apply integral_congr_ae (Eventually.of_forall fun t => ?_)
 rw [tilted]
 congr 1
 have:=z.R_pos
 field_simp
 ring
lemma Game.lip (g:Game X) (d:Arena X):
  LipschitzWith ⟨P2.H.mass X,mass_nonneg X⟩ (g.value d):=by
 apply LipschitzWith.of_dist_le_mul
 intro x y
 wlog h:y≤x generalizing x y
 · rw [dist_comm,dist_comm x]; exact this _ _ (le_of_not_ge h)
 have p:=g.value_bounds d y (sub_nonneg.mpr h)
 rw [add_sub_cancel] at p
 rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg p.1,abs_of_nonneg (sub_nonneg.mpr h),mul_comm]
 exact p.2
private lemma lip_bound (g:Game X) (d:Arena X) (s t w:ℝ):
  |g.value d (t/z.R+s)-g.value d (w+s)| ≤
   |t-z.R*w| / z.R*P2.H.mass X:=by
 rw [← Real.dist_eq,mul_comm]
 convert (g.lip d).dist_le_mul _ _ using 2
 · rfl
 rw [dist_add_right,Real.dist_eq,div_sub' z.R_pos.ne',abs_div,abs_of_pos z.R_pos]
omit [Bundle Y] in
private lemma integrable_value (g:Game X) (d:Arena X) (s:ℝ):
  Integrable (fun t => g.value d (t/z.R+s)) (sigma Y):=by
 suffices h:Integrable (fun t => g.value d (t/z.R+s)-g.value d (0+s)) (sigma Y) by
  exact (h.add (integrable_const (g.value d (0+s)))).congr
   (.of_forall fun t => sub_add_cancel _ _)
 have ct:Continuous (fun t:ℝ => t/z.R+s):=by fun_prop
 refine (((integrable_sigma Y).abs.div_const z.R).mul_const (P2.H.mass X)).mono'
  ((((g.lip d).continuous.comp ct).sub continuous_const).aestronglyMeasurable)
  (Eventually.of_forall fun t => ?_)
 simpa using lip_bound z g d s t 0
private lemma integral_bound (g:Game X) (d:Arena X) (w s:ℝ):
  |(∫ t,g.value d (t/z.R+s) ∂(sigma Y))-P2.H.mass Y*g.value d (w+s)| ≤
   deviation Y (z.R*w)/z.R*P2.H.mass X:=by
 rw [← sigma_univ, ← smul_eq_mul, ← integral_const,
  ← integral_sub (integrable_value ..) (integrable_const _),
  deviation_eq_integral, ← integral_div, ← integral_mul_const, ← Real.norm_eq_abs]
 exact norm_integral_le_of_norm_le
  ((((integrable_sigma Y).sub (integrable_const _)).abs.div_const _).mul_const _)
  (.of_forall fun t => lip_bound ..)
lemma value_lift_bound (w s:ℝ):
  |(offer z (b.via (cylR Y))).value ⊤ s -
   P2.H.mass Y*(offer z b).value ⊤ (w+s)| ≤
   deviation Y (z.R*w)/z.R*P2.H.mass X:=by
 rw [value_lift]
 exact integral_bound ..
lemma lift_cap (x:Cut X) (s:ℝ):
  (offer z (b.via (cylR Y))).value (cap (cylR Y x)) s =
   ∫ t,(offer z b).value (cap x) (t/z.R+s) ∂(sigma Y):=by
 apply tendsto_nhds_unique (force_cap ..).1
 let f (u:ℝ≥0) (t:ℝ):=(offer z ((x,u)::b)).value ⊤ (t/z.R+s)
 have eq u:(∫ t,f u t ∂(sigma Y)) =
   (offer z ((cylR Y x,u)::b.via (cylR Y))).value ⊤ s:=
  (value_lift z ((x,u)::b) Y s).symm
 refine Tendsto.congr eq (tendsto_integral_filter_of_dominated_convergence _
  (.of_forall fun _ => (integrable_value ..).aestronglyMeasurable)
  (.of_forall fun u => .of_forall fun t => ?_)
  (integrable_value z Y (offer z b) ⊤ s)
  (.of_forall fun t => (force_cap ..).1))
 have nn:0≤f u t:=
  le_trans (by simp [offer_score])
   (Game.score_le _ (allows_top (rational_bot _)) _)
 rw [Real.norm_of_nonneg nn]
 refine Game.value_le _ fun y hy => ?_
 rw [charge_score]
 exact (sub_le_self _ (mul_nonneg u.2 (dirDist_nonneg ..))).trans
  (Game.score_le _ hy _)
lemma cap_lift_bound (x:Cut X) (w s:ℝ):
  |Hcut (cylR Y x) s-P2.H.mass Y*Hcut x (w+s)| ≤ deviation Y w*P2.H.mass X:=by
 rw [← plain_cap, ← plain_cap]
 change |(offer 1 (Tilt.via [] (cylR Y))).value _ _-_| ≤ _
 rw [lift_cap]
 exact (integral_bound ..).trans (by simp [TimeType.R])
omit [Shifts A] [H.Good A] [Bundle Y] [Bundle X] in
lemma toll_cyl (x:Cut X):
  toll (b.via (cylR Y)) (cylR Y x)=P2.H.mass Y*toll b x:=by
 induction b with
 | nil => simp
 | cons t b ih =>
   rw [Tilt.via_cons,toll_cons,ih,toll_cons,cylR,cylR,dirDist_tensorCut_left,size_cut_top]
   ring
omit [Shifts A] [H.Good A] [Bundle X] in
lemma score_lift {x:Cut X} (hx:Rational x) (w s:ℝ):
  |(offer z (b.via (cylR Y))).score s (cylR Y x) -
   P2.H.mass Y*(offer z b).score (w+s) x| ≤ deviation Y (z.R*w)/z.R*P2.H.mass X:=by
 rw [offer_score,offer_score,toll_cyl,cylR,hx.cutDeg_top_tensor,
  size_tensorCut,size_cut_top]
 have hz:=z.R_pos
 refine le_trans (b := |(deg Y-z.R*w*P2.H.mass Y)/z.R*size x|) ?_ ?_
 · exact le_of_eq (congrArg _ (by field_simp; ring))
 rw [abs_mul,abs_div,abs_of_pos hz,abs_of_nonneg (size_nonneg x)]
 exact mul_le_mul
  (div_le_div_of_nonneg_right (abs_deg_sub_le_deviation ..) hz.le)
  (size_cut_le _) (size_nonneg _) (div_nonneg (deviation_nonneg ..) hz.le)
end
variable (Y:A.C) [Neutral Y]
omit [Shifts A] [H.Good A] [Bundle X] in
lemma score_cyl {x:Cut X} (hx:Rational x) (w:ℝ):
  (offer z (b.via (cylR Y))).score w (cylR Y x)=P2.H.mass Y*(offer z b).score w x:=by
 rw [offer_score,offer_score,toll_cyl,cylR,hx.cutDeg_top_tensor,
  size_tensorCut,size_cut_top,deg_eq_zero]
 ring
lemma value_cyl (w:ℝ):
  (offer z (b.via (cylR Y))).value ⊤ w=P2.H.mass Y*(offer z b).value ⊤ w:=by
 have hn:deviation Y 0=0:=(deviation_eq_zero_iff ..).mpr (semistable_zero Y)
 simpa [hn,sub_eq_zero] using value_lift_bound z b Y 0 w
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter Topology CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
variable {A:Arith} {X:A.C} [Shifts A] [H.Good A]
namespace Game
variable [Bundle X] (d:Arena X)
open intervalIntegral
def Area (g f:Game X) (e S:ℝ):Prop:=
 ∀ l u:ℝ,l≤u →
  (∫ x in l..u, max (f.value d x - g.value d x - e) 0) ≤ P2.H.mass X * S
lemma value_cont (g:Game X):Continuous (g.value d):=(g.lip d).continuous
lemma area_refl (g:Game X) {e:ℝ} (he:0≤e):Area d g g e 0:=by
 intro l u le
 simp [he]
variable {d} {g f:Game X} {e S:ℝ}
lemma Area.trans {k:Game X} {e' S':ℝ} (h:Area d g f e S) (h':Area d f k e' S'):
  Area d g k (e+e') (S+S'):=by
 have baseVal := @value_cont; intro l u le
 rw [mul_add]
 refine le_trans ?_ (add_le_add (h l u le) (h' l u le))
 rw [← integral_add]
 · refine integral_mono_on le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
   intro x _
   exact max_le ((le_of_eq (by ring)).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (add_nonneg (le_max_right ..) (le_max_right ..))
 all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
lemma Area.peak (h:Area d g f e S) (hs:0≤S) (w:ℝ):
  f.value d w≤g.value d w+e+P2.H.mass X * √S:=by
 have baseVal := @value_cont; let V x := f.value d x - g.value d x - e
 have vc:Continuous V:=by unfold V; fun_prop
 suffices V w ≤ P2.H.mass X * √S by unfold V at this; linarith only [this]
 refine ge_of_tendsto
  ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (√S)) tendsto_id).const_mul _) ?_
 filter_upwards [self_mem_nhdsWithin] with r (hr : √S<r)
 have pos:=(Real.sqrt_nonneg S).trans_lt hr
 have p : (2 * V w - r * P2.H.mass X) * r ≤ P2.H.mass X * S := by
  refine le_trans ?_ (h (w-r) (w+r) (by linarith only [pos]))
  calc
   _ = ∫ _x in w-r..w,2*V w-r*P2.H.mass X:=by
    rw [integral_const,smul_eq_mul]; ring
   _ ≤ ∫ x in w-r..w,V x+V (x+r):=by
    refine integral_mono_on (sub_le_self _ pos.le) intervalIntegrable_const
     (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    rintro x ⟨lo,hi⟩
    have a (k:Game X):=k.value_bounds d x (sub_nonneg.mpr hi)
    have b (k:Game X):=k.value_bounds d w (sub_nonneg.mpr (sub_le_iff_le_add.mp lo))
    simp only [add_sub_cancel] at a b
    unfold V
    linarith only [(a g).1,(a f).2,(b g).2,(b f).1]
   _ = ∫ x in w-r..w+r,V x:=by
    rw [integral_add,integral_comp_add_right,sub_add_cancel,integral_add_adjacent_intervals]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
   _≤_:=integral_mono_on (by linarith only [pos])
    (vc.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun x _ => le_max_left ..)
 change V w ≤ P2.H.mass X * r
 refine le_of_mul_le_mul_right ?_ pos
 linarith only [p,mul_le_mul_of_nonneg_left
  (show S≤r^2 by rw [← Real.sq_sqrt hs]; gcongr) (mass_nonneg X)]
private lemma area_of_diff {b:ℝ} (hb:0≤b)
  (h : ∀ w,f.value d w-g.value d w-e ≤
   g.value d (w+b)+g.value d (w-b)-2*g.value d w):
  Area d g f e (b^2):=by
 have baseVal := @value_cont; let D x:=g.value d x-g.value d (x-b)
 have dc:Continuous D:=by unfold D; fun_prop
 have bd x:0≤D x∧D x≤b*P2.H.mass X:=by
  simpa [D] using g.value_bounds d (x-b) hb
 intro l u le
 calc
  _ ≤ ∫ x in l..u,D (x+b)-D x:=by
   refine integral_mono_on le (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => ?_
   have k:=g.wins_great d x
   have cv:=g.dist_le k.toAllows k.toAllows x b
   rw [dist_self,mul_zero,k.eq] at cv
   simp only [D,add_sub_cancel_right]
   exact max_le (by linarith only [h x]) (by linarith only [cv])
  _=(∫ x in u..u+b,D x) - ∫ x in l..l+b,D x:=by
   rw [integral_sub,integral_comp_add_right,sub_eq_sub_iff_add_eq_add, add_comm,add_comm (∫ x in u..u+b,D x),

    integral_add_adjacent_intervals,integral_add_adjacent_intervals]
   all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  _≤(∫ _x in u..u+b,b*P2.H.mass X)-0:=by
   exact sub_le_sub
    (integral_mono_on (le_add_of_nonneg_right hb) (dc.intervalIntegrable _ _)
     intervalIntegrable_const fun x _ => (bd x).2)
    (integral_nonneg (le_add_of_nonneg_right hb) fun x _ => (bd x).1)
  _=_:=by rw [integral_const,smul_eq_mul]; ring
private lemma finite_net (g:Game X) (d:Arena X) {δ:ℝ} (hδ:0<δ):
  ∃ N:Set (Cut X),N.Finite∧(∀ x∈N,Rational x) ∧
   ∀ w, ∃ x∈N,dist (g.great d w) x<δ:=by
 let r w:=size (g.great d w)
 have hc:IsCompact (closure (Set.range r)):=by
  refine isCompact_Icc.of_isClosed_subset isClosed_closure
   (closure_minimal (t:=Set.Icc 0 (P2.H.mass X)) ?_ isClosed_Icc)
  rintro _ ⟨w,rfl⟩
  exact ⟨size_nonneg _,size_cut_le _⟩
 obtain ⟨T,h⟩:=hc.elim_finite_subcover (fun w => Metric.ball (r w) δ)
  (fun _ => Metric.isOpen_ball) fun a ha => by
   obtain ⟨_,⟨w,rfl⟩,lt⟩:=Metric.mem_closure_iff.mp ha δ hδ
   exact Set.mem_iUnion.mpr ⟨w,lt⟩
 refine ⟨_,T.finite_toSet.image (g.great d), ?_,fun w => ?_⟩
 · rintro _ ⟨w,_,rfl⟩; exact (g.wins_great d w).rat
 · obtain ⟨u,mem,lt⟩:=Set.mem_iUnion₂.mp (h (subset_closure (Set.mem_range_self w)))
   refine ⟨_,⟨u,mem,rfl⟩,?_⟩
   rw [Metric.mem_ball,Real.dist_eq,abs_sub_lt_iff] at lt
   rw [LengthLattice.dist_eq]
   rcases le_total w u with h|h
   · rw [sup_eq_right.mpr (g.great_mono d h),inf_eq_left.mpr (g.great_mono d h)]
     exact lt.2
   · rw [sup_eq_left.mpr (g.great_mono d h),inf_eq_right.mpr (g.great_mono d h)]
     exact lt.1
lemma net (g:Game X) (d:Arena X) {δ:ℝ} (hδ:0<δ):
  ∃ N:Set (Cut X),N.Finite∧(∀ x∈N,Rational x) ∧
   ∀ (f:Game X) (b e ε:ℝ),0≤b → e+b*δ≤ε →
    (∀ w x,Rational x → ∀ y∈N,
     f.score w x-g.score w x≤e+b*dist x y) →
    Area d g f ε (b^2):=by
 obtain ⟨N,fin,rat,approx⟩:=g.finite_net d hδ
 refine ⟨N,fin,rat,fun f b e ε hb le bd => area_of_diff hb fun w => ?_⟩
 obtain ⟨y,my,dy⟩:=approx w
 have a:=f.wins_great d w
 have c:=g.wins_great d w
 linarith only [a.eq,c.eq,g.dist_le a.toAllows c.toAllows w b,le,bd w _ a.rat y my,
  mul_le_mul_of_nonneg_left ((dist_triangle (f.great d w) _ y).trans
   (add_le_add le_rfl dy.le)) hb]
end Game
end BSD.P2.Tape.K10.Far
end CurveBSD
end
namespace CurveBSD.BSD.H.Restrict
open Real SharedCat P2
variable {ι:Type} [Fintype ι] {r:Round ι}
variable {X:Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
variable {Y:Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
namespace Stage
variable (s:Stage r)
def intensity:=s.σ/s.Λ*s.T
def threshold (z:ℝ):=s.σ/s.Λ*s.cut z
def raised (z:ℝ):=s.σ/s.Λ*(s.cut z+r.δ^2/s.T)
def τ:=s.q/s.T^100
structure Standard (F:Score X):Prop where
 lo:0≤F
 hi:F≤Score.const 1
 trace:F.trace=r.W*s.m
 inner:F.inner F=r.W*s.σ^2
def pred (F f:Score X):ℝ:=F.inner f/(r.W*s.m)
end Stage
def Stage.zoom (s:Stage r) (G:Score X → Score Y) (f:Score X):Score Y:=
 (G f).scale s.Δ⁻¹
def Round.tol (r:Round ι):ℝ:=1/(r.N:ℝ)^2
namespace Stage
variable (s:Stage r)
def hi (s:Stage r) (G:Score X → Score Y) (F:Score X) (z:ℝ):Y:=
 (s.zoom G F).level (s.threshold z)
structure Tails (s:Stage r) (G:Score X → Score Y):Prop where
 mass {F} (hF:s.Standard F) {z:ℝ} (hz : |z| ≤ log r.L):
  size (s.hi G F z) ≤ s.q*r.L
 degree {F} (hF:s.Standard F) {z:ℝ} (hz : |z| ≤ log r.L):
  (G F).deg (s.hi G F z)/(√r.W*s.σ*s.T) ≤
   (1+1/r.N)*size (s.hi G F z)+s.τ
 prediction {F} (hF:s.Standard F) {f:Score X}
   (lo:Score.const (-(r.N:ℝ))≤f) (hi:f≤Score.const r.N) {z:ℝ} (hz : |z| ≤ log r.L):
  dirDist (s.hi G F z) ((s.zoom G f).level (s.pred F f - r.tol)) ≤ s.τ ∧
  size (s.hi G F z ⊓ (s.zoom G f).level (s.pred F f + r.tol)) ≤ s.τ ∧
  (∫ x,(max (s.pred F f-x) 0)^2 ∂((s.zoom G f).restrict (s.hi G F z)).law) ≤
   s.τ+r.tol*size (s.hi G F z)
 cover {F F'} (hF:s.Standard F) (hF':s.Standard F')
   (hc:r.W*s.σ^2*(1-r.spacing)≤F.inner F') {z:ℝ} (hz : |z| ≤ log r.L):
  dirDist ((s.zoom G F).level (s.raised z)) (s.hi G F' z) ≤ s.τ
end Stage
end CurveBSD.BSD.H.Restrict
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology
namespace BSD.P2
open H SharedCat
variable {A:Arith}
open Film
variable {F:Level}
lemma Film.Stripe.pulse_ae (I:Stripe F) {a} (ha:0<a):
  (I.box ha).pulse F I.g =ᵐ[volume] I.packet a:=
 ((I.box ha).pulse_ae_eq F I.g).trans (.of_forall (I.pole_inr a))
namespace Tape
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable (I:Stripe F) {a b:ℝ}
omit [H.Good A] in
lemma spoken_zero:T.Spoken 0 where
 nonneg:=le_rfl
 rational w:=by rw [T.kernel_zero]; exact rational_top _
 limit:=⟨0,by simp [deg_eq_zero]⟩
 small:=⟨0,by simp⟩
omit [H.Good A] in
lemma Spoken.congr {T:Tape A} [T.Good] {p q:Profile}
  (hp:T.Spoken p) (hq:0≤q) (eq:p =ᵐ[volume] q):T.Spoken q where
 nonneg:=hq
 rational w:=(T.kernel_congr w hp.nonneg hq eq).symm ▸ hp.rational w
 limit:=by
  have nu:p.nu=q.nu:=
   integral_congr_ae (by filter_upwards [eq] with z hz; rw [hz])
  simpa only [T.kernel_congr _ hp.nonneg hq eq,nu] using hp.limit
 small:=by
  obtain ⟨x,h⟩:=hp.small
  refine ⟨x, ?_⟩
  filter_upwards [eq,h] with z hz hz'
  rwa [← hz]
lemma spoken_packet (ha:0≤a):T.Spoken (I.packet a):=by
 rcases ha.eq_or_lt with ha|ha
 · simpa [← ha] using T.spoken_zero
 · exact (T.spoken_pulse ..).congr (I.packet_nonneg ha.le) (I.pulse_ae ha)
lemma degree_packet_le (ha:0≤a) (w):
  deg (T.slot w (I.packet a)) ≤
   (I.packet a).nu*(w+T.rates (some F)*a*I.len⁻¹):=by
 have hp:=T.spoken_packet I ha
 rw [hp.slot_degree,add_comm, ← le_sub_iff_add_le]
 apply le_of_tendsto hp.tendsto
 filter_upwards [eventually_ge_atTop (a*I.len)] with v hv
 rw [T.kernel_packet _ _ ha,I.nu_packet]
 exact (sub_le_sub_right (T.K_cost I ha hv) _).trans_eq (by ring)
variable {w:ℝ}
lemma muted_pulse (B:FreqBox) (g:F.G) (d w):
  T.muted d w (B.pulse F g)=T.muted d w ((Stripe.ofBox B g).packet B.h):=
 (T.spoken_pulse B F g).muted_congr
  (T.spoken_packet _ B.pos.le).toEcho ((Stripe.ofBox B g).pulse_ae B.pos)
lemma muted_packet (ha:0≤a) {r} (hw:a*logPeriod r≤w)
  {d:Depth A} {D} (hd:d≤A.shiftP r D):
  T.muted d w (I.packet a)=d.spec (T.K w I a):=by
 rcases ha.eq_or_lt with ha|ha
 · rw [← ha,I.packet_zero,T.K_zero,d.spec_top]
   exact top_unique (by simpa only [T.kernel_zero,d.spec_top] using T.spec_le_muted d w 0)
 · rw [show I=Stripe.ofBox (I.box ha) I.g from rfl]
   change T.muted _ _ ((Stripe.ofBox ..).packet (I.box ha).h)=_
   rw [← T.muted_pulse,
    muted_eq_spec (T.iso_red_toSlot_pulse (I.box ha) F I.g hw hd),T.kernel_pulse]
   rfl
lemma muted_cross {v:FPlace F} (hu:F.Unram v.p) (i:ℤ)
  (ha:0≤a) (hab:a≤b) {d:Depth A}
  (hd:d≤A.shiftAt F (.finite v)
   (min (Real.exp I.x) (Real.exp (I.shift (F.jump v i)).x) *
    logPeriod v.p*(b-a))) (w):
  T.muted d w ((I.shift (F.jump v i)).packet b)≤T.muted d w (I.packet a):=by
 obtain ⟨r,h⟩:=exists_ne v.p
 have bp:=hd.trans (A.shiftAt_le_shiftP ..)
 have off (D):=Depth.Coprm.of_le_left (A.shiftP_coprm h.symm _ D) bp
 let u:=max w (max (a*logPeriod v.p) (b*logPeriod v.p))
 have hi:w≤u:=le_max_left ..
 have hb:=ha.trans hab
 rw [← (T.spoken_packet _ hb).pull_radix_muted r hi off,
   ← (T.spoken_packet I ha).pull_radix_muted r hi off]
 have ha':a*logPeriod v.p≤u:=le_max_of_le_right (le_max_left ..)
 have hb':b*logPeriod v.p≤u:=le_max_of_le_right (le_max_right ..)
 rw [T.muted_packet _ hb hb' bp,T.muted_packet I ha ha' bp]
 exact Subobject.pull_mono _ (T.K_cross I hu i ha hab hb' hd)
end Tape
end BSD.P2
end CurveBSD
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2
open CurveBSD
open Filter Topology Set Film SharedCat H
open CategoryTheory CategoryTheory MonoidalCategory Limits
open Tape.K10.Far
namespace Tape
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
variable {F:Level}
lemma Echo.kernel_cost {T:Tape A} [T.Good] {p:Profile} (hp:T.Echo p)
  {w:ℝ} (hw:p.mu≤w):
  -cutDeg (T.kernel w p)≤deg (T.slot w p):=by
 have:=hp.mono_toSlot w
 rw [← deg_face]
 exact deg_le_of_mono (T.toSlot ..) ((hp.mass_face hw).trans (hp.mass_slot w).symm)
variable (I:Stripe F) {a w:ℝ}
lemma low_degree (ha:0≤a) (hw:a*I.κ≤w):
  Tendsto (fun n => deg (T.slot w ((I.shift (F.resTime (low n))).packet a)))
   atTop (𝓝 0):=by
 have h:=(((tendsto_low.mul_const I.ικ).const_mul a).mul_const
  (w+T.rates (some F)*a*I.len⁻¹))
 rw [zero_mul,mul_zero,zero_mul] at h
 refine squeeze_zero (fun n => ?_) (fun n => ?_) h
 · refine (neg_nonneg.mpr (cutDeg_nonpos _)).trans
    ((T.spoken_packet _ ha).kernel_cost ?_)
   rwa [Stripe.mu_packet,Stripe.shift_κ]
 · simpa only [Stripe.nu_packet,Stripe.shift_len,Stripe.shift_ικ,Level.resTime_R] using
    T.degree_packet_le (I.shift (F.resTime (low n))) ha w
lemma low_K (ha:0≤a) (w):
  Free (fun n => T.K w (I.shift (F.resTime (low n))) a):=by
 rcases le_total w (a*I.κ) with h|h
 · convert Free.const (clear_bot (T.obj w)) using 1
   funext n
   rw [← T.kernel_packet _ _ ha]
   apply (T.kernel_eq_bot_iff w (Stripe.packet_nonneg _ ha)).mpr
   rwa [Stripe.mu_packet,Stripe.shift_κ]
 · have l:=(T.low_degree I ha h).neg
   rw [neg_zero] at l
   apply Free.of_lb (fun _ => T.K_rat _ _ ha) l
   intro n
   rw [← T.kernel_packet _ _ ha]
   exact neg_le.mp ((T.spoken_packet _ ha).kernel_cost (by rwa [Stripe.mu_packet,Stripe.shift_κ]))
lemma low_step {m:Mesh} (s:Step F m) (w):
  Free (fun n => T.kernel w (s.prof.right (low n))):=by
 classical
 simp only [T.kernel_step_right s w _ (Finset.Subset.refl s.supp)]
 induction s.supp using Finset.induction_on with
 | empty =>
   simp only [Finset.inf_empty]
   exact Free.const (clear_top _)
 | insert i _ _ ih =>
   simp only [Finset.inf_insert]
   exact (T.low_K _ (s.nn i) w).inf ih
variable {p:Profile}
lemma cheap_kernel (w) (hp:0≤p):
  Cheap (fun n => T.kernel w (p.right (low n))):=by
 apply Cheap.close
 intro ε he
 obtain ⟨F,hF⟩:=p.level
 obtain ⟨n,s,hs,-⟩:=(Profile.approx_step hp hF Mesh.tendsto_test he).exists
 refine ⟨_,(T.low_step s w).toCheap,fun i => ?_⟩
 rw [dist_comm]
 refine (T.dist_kernel_le w (by simpa using s.prof_nonneg) (by simpa using hp)).trans ?_
 rw [← Profile.dist_mass,Profile.dist_right]
 exact hs.le
lemma visible_kernel (w) (hp:0≤p):Visible (T.kernel w p):=by
 have:low 0=1:=by apply TimeType.ext <;> simp
 simpa only [this,Profile.right_one] using (T.cheap_kernel w hp).visible 0
omit [Shifts A] [H.Good A] [T.Good] in
lemma eval_down_iff (d:Depth A) (p w) (U:Cut (T.obj w)):
  (sat U).push (T.eval w p)≤d.down _ ↔ d.spec U≤T.muted d w p:=by
 change _ ↔ Subobject.push (d.π _) (sat U)≤_
 rw [Subobject.push_le_iff_le_pull,Subobject.push_le_iff_le_pull,muted,
  ← Subobject.pull_comp,Depth.π_redMap,Subobject.pull_comp,Subobject.pull_bot,Depth.kernel_π]
lemma slice_threshold (A:Arith) [Shifts A] (v:FPlace F) {b D:ℝ}
  (hb:b≤Real.exp I.x*D):
  F.slice A v b≤A.shiftAt F (.finite v)
   (min (Real.exp I.x) (Real.exp (I.shift (F.jump v (-1))).x)*logPeriod v.p*D):=by
 apply (F.slice_mono A v hb).trans
 apply Shift.monotone
 simp only [Stripe.shift_x,Level.jump_t,Int.cast_neg,Int.cast_one,neg_mul,one_mul]
 rw [min_eq_right (Real.exp_le_exp.mpr (by linarith only [logPeriod_pos v.p])),
   Real.exp_add,Real.exp_neg,
   show Real.exp (logPeriod v.p)=(v.p:ℝ) from
    Real.exp_log (by exact_mod_cast v.p.prop.pos)]
 unfold tick
 exact le_of_eq (by ring)
lemma eval_down_eventually (J W:Stripe F) (ha:0<a)
  (send:W.Sends J I) {t b} (ht:a≤t)
  (hb:b≤Real.exp I.x*(t-a)) (w):
  ∀ᶠ n in atTop,(sat (T.K w (J.shift (F.resTime (low n))) t)).push
   (T.eval w ((I.box ha).pulse F I.g))≤(W.depth A b n).down _:=by
 filter_upwards [W.cell.sectors_eventually (Chair.eventually_lower F A)] with n h
 rw [Stripe.depth,TimeCell.depth,Depth.down_finset_sum (W.cell.slice_pairwise ..)]
 apply Finset.le_inf
 intro s hs
 obtain ⟨v,-,hu,he,hd⟩:=h s hs
 have hw:F.θ n v∈W.atSet:=by
  rw [← he,W.resTime_mem]
  exact (W.mem_sectors _ _).mp hs
 have incl:I.shift (F.jump v (-1))≤J.shift (F.resTime (low n)):=by
  have h':=send _ hw
  rw [← Stripe.shift_le_shift_iff _ _ (F.resTime (low n)),Stripe.shift_shift] at h'
  simpa only [Level.jump_neg,Level.θ,mul_inv_rev,inv_mul_cancel_right] using h'
 have h0:=ha.le.trans ht
 rw [eval_down_iff,muted_pulse, ← T.kernel_packet _ _ h0]
 exact (T.spec_le_muted ..).trans
  (((T.spoken_packet _ h0).muted_anti (T.spoken_packet _ h0).toEcho
   (.of_forall (Stripe.packet_mono incl le_rfl h0))).trans
   (T.muted_cross I hu (-1) ha.le ht ((hd _).trans (slice_threshold I A v hb)) w))
end Tape
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Set Film SharedCat H
open scoped Profile.MassTopology
open Tape.K10.Far
open MeasureTheory
lemma Profile.track_continuous (p:Profile):Continuous p.right:=by
 have iso:Isometry (fun q:Profile => q.integrable.toL1 q):=by
  intro p q
  rw [Integrable.edist_toL1_toL1,edist_dist,dist_mass,mu,
   ofReal_integral_eq_lintegral_ofReal (Profile.integrable _) (.of_forall fun _ => abs_nonneg _)]
  simp [edist_dist,Real.dist_eq]
 let f:C(TimeAxis×TimeAxis,TimeAxis):=⟨fun x => x.2*x.1⁻¹,by fun_prop⟩
 have hc:=f.curry.continuous
 have hm z:MeasurePreserving (f.curry z) volume volume:=measurePreserving_mul_right volume z⁻¹
 rw [iso.isUniformInducing.isInducing.continuous_iff]
 haveI:Measure.Regular (volume:Measure TimeAxis):=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
 haveI:Measure.InnerRegularCompactLTTop (volume:Measure TimeAxis):=inferInstance
 apply ((continuous_const (y:=p.integrable.toL1 p)).compMeasurePreservingLp
  hc hm (by simp)).congr
 intro z
 apply Lp.ext
 exact (Lp.coeFn_compMeasurePreserving _ (hm z)).trans
  ((p.integrable.coeFn_toL1.comp_tendsto (hm z).quasiMeasurePreserving.tendsto_ae).trans
   (p.right z).integrable.coeFn_toL1.symm)
variable {F:Level}
namespace Film.Stripe
lemma inf_packets (I J:Stripe F) {a b} (ha:0≤a) (hb:0≤b):
  ∃ (K:Stripe F) (c:ℝ),0≤c∧I.packet a⊓J.packet b=K.packet c:=by
 have miss z (h:z∉I.set∩J.set):
   (I.packet a⊓J.packet b) z=0:=by
  rw [Profile.inf_apply]
  by_cases hz:z∈I.set
  · rw [J.packet_of_notMem (fun hj => h ⟨hz,hj⟩)]
    exact min_eq_right (I.packet_nonneg ha z)
  · rw [I.packet_of_notMem hz]
    exact min_eq_left (J.packet_nonneg hb z)
 by_cases h:(I.set∩J.set).Nonempty
 · obtain ⟨z,⟨⟨xi,yi⟩,gi⟩,⟨xj,yj⟩,gj⟩:=h
   let K:Stripe F:=⟨max I.x J.x,min I.y J.y,I.g,(max_le xi xj).trans_lt (lt_min yi yj),
    (sub_le_sub (min_le_left ..) (le_max_left ..)).trans I.len_le⟩
   have hK:K.set=I.set∩J.set:=by
    ext x
    simp only [mem_set,K,mem_inter_iff,band,mem_Ico,max_le_iff,lt_min_iff,
     show I.g=J.g from gi.symm.trans gj]
    tauto
   refine ⟨K,min a b,le_min ha hb,?_⟩
   apply Profile.ext; intro x
   by_cases hx:x∈K.set
   · rw [K.packet_of_mem hx]
     rw [hK] at hx
     rw [Profile.inf_apply,I.packet_of_mem hx.1,J.packet_of_mem hx.2]
   · rw [K.packet_of_notMem hx,miss x (hK ▸ hx)]
 · exact ⟨I,0,le_rfl,by rw [packet_zero]; exact Profile.ext (fun x => miss x (fun hx => h ⟨x,hx⟩))⟩
end Film.Stripe
namespace Tape
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
lemma dist_muted_packets (I J:Stripe F) {a b} (ha:0≤a) (hb:0≤b) (w) (d:Depth A):
  dist (T.muted d w (I.packet a)) (T.muted d w (J.packet b)) ≤
   dist (I.packet a) (J.packet b)*d.cost:=by
 have hi:T.Echo (I.packet a⊓J.packet b):=by
  obtain ⟨K,c,hc,h⟩:=I.inf_packets J ha hb
  rw [h]
  exact (T.spoken_packet _ hc).toEcho
 have h (p q:Profile):
   |p-q| = (p-(p⊓q))+(q-(p⊓q)):=by
  apply Profile.ext; intro z
  change |p z-q z| = (p z-min (p z) (q z))+(q z-min (p z) (q z))
  rcases le_total (p z) (q z) with h|h
  · rw [min_eq_left h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),sub_self,zero_add]
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h),sub_self,add_zero]
 rw [Profile.dist_mass,h,Profile.mu_add,Profile.mu_sub,Profile.mu_sub,add_mul]
 exact (dist_triangle_right ..).trans (add_le_add
  ((T.spoken_packet _ ha).dist_muted_le hi (.of_forall (fun _ => min_le_left ..)) ..)
  ((T.spoken_packet _ hb).dist_muted_le hi (.of_forall (fun _ => min_le_right ..)) ..))
namespace K10.Far
def err (b w:ℝ) (s:Chair) (p:Profile):ℝ:=
 dist (T.muted (s.slice A b) w p) ((s.slice A b).sp (T.kernel w p))/s.σ
variable {b:ℝ} (w:ℝ)
lemma sp_change {p q:Profile} (hp:0≤p) (hq:0≤q) (hb:0≤b) (s:Chair):
  dist ((s.slice A b).sp (T.kernel w p)) ((s.slice A b).sp (T.kernel w q))/s.σ ≤
   b*dist p q:=by
 rw [div_le_iff₀ s.σ_pos,mul_comm b,mul_assoc, ← s.slice_cost A hb]
 exact (Depth.dist_sp_le _ (T.visible_kernel w hp) (T.visible_kernel w hq)).trans
  (mul_le_mul_of_nonneg_right (T.dist_kernel_le w hp hq) (Depth.cost_nonneg _))
lemma err_change (I J:Stripe F) {a} (ha:0≤a) (hb:0≤b) (s:Chair):
  err T b w s (I.packet a) ≤
   err T b w s (J.packet a)+(2*b)*dist (I.packet a) (J.packet a):=by
 have h:=
  dist_triangle4_right (T.muted (s.slice A b) w (I.packet a))
   ((s.slice A b).sp (T.kernel w (I.packet a))) (T.muted (s.slice A b) w (J.packet a))
   ((s.slice A b).sp (T.kernel w (J.packet a)))
 have h1:=sp_change T w (I.packet_nonneg ha) (J.packet_nonneg ha) hb s
 have h2:=
  div_le_div_of_nonneg_right (T.dist_muted_packets I J ha ha w (s.slice A b)) s.σ_pos.le
 rw [s.slice_cost A hb, ← mul_assoc,mul_div_cancel_right₀ _ s.σ_pos.ne'] at h2
 unfold err
 refine (div_le_div_of_nonneg_right h s.σ_pos.le).trans ?_
 rw [add_div,add_div]
 linarith only [h1,h2]
variable {w} (G:Germ)
private def rawError (b w) (s:Chair) (p:Profile):=
 dist (T.muted (s.slice A b) w p) ((s.slice A b).sp (T.kernel w p))
private lemma raw_sum (b) {p} (hp:T.Echo p) (hw:p.mu≤w) (S:Finset Chair):
  ∑ s∈S,rawError T b w s p≤deg (T.slot w p):=by
 simp only [rawError,Depth.sp_eq _ (hp.rational _)]
 exact hp.sum_dist_muted hw (fun _ _ _ _ h => Chair.slice_coprm A h _ _)
private lemma vanish_fixed (g:Chair → ℝ) (h0 : ∀ s,0≤g s) (hs:Summable g):
  Tendsto (fun i:ℝ×Chair => g i.2/i.2.σ) G.ultra.toFilter (𝓝 0):=by
 refine G.vanish (fun i => h0 _) (fun C => ?_)
 dsimp only
 exact C.sectors_sum_vanish hs
lemma replacement_high (b) {p} (hp:T.Echo p) (hw:p.mu≤w):
  G.bar b (fun _ => T.kernel w p) =
   G.lift (fun i => T.muted (i.2.slice A b) w p):=by
 have hs:Summable (fun s => rawError T b w s p):=
  summable_of_sum_le (fun _ => dist_nonneg) (raw_sum T b hp hw)
 unfold Germ.bar
 apply Eq.symm
 apply G.lift_eq
 exact vanish_fixed G (fun s => rawError T b w s p) (fun _ => dist_nonneg) hs
def after (p:Profile) (θ:TimeAxis) (n:ℝ):=(p.right θ⁻¹).right (low n)
lemma after_nonneg {p:Profile} (hp:0≤p) (θ n):0≤after p θ n:=by
 simp [after,hp]
lemma dist_after (p:Profile) (θ φ n):
  dist (after p θ n) (after p φ n)=dist (p.right θ⁻¹) (p.right φ⁻¹):=
 Profile.dist_right ..
variable (I:Stripe F) {a:ℝ}
private lemma raw_low (ha:0≤a) (hw:(I.packet a).mu≤w)
  (b) (C:TimeCell) (φ:TimeAxis):
  Tendsto (fun n => ∑ s∈C.sectors n,rawError T b w s (after (I.packet a) φ n))
   atTop (𝓝 0):=by
 simp only [after,I.right_packet,Stripe.right_packet]
 refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun _ =>
  raw_sum T _ (T.spoken_packet _ ha).toEcho ?_ _) (T.low_degree _ ha ?_)
 all_goals simpa [Stripe.mu_packet] using hw
private lemma vanish_net {ι:Type*} (N:Finset ι) (f:ℝ → Chair → ι → ℝ)
  (hf : ∀ n s x,0≤f n s x)
  (ht : ∀ x, ∀ C:TimeCell,
   Tendsto (fun n => ∑ s∈C.sectors n,f n s x) atTop (𝓝 0))
  {δ:ℝ} (hδ:0<δ):
  ∀ᶠ i in G.ultra.toFilter, ∀ x∈N,f i.1 i.2 x/i.2.σ<δ:=by
 have v:=G.vanish (f:=fun i => ∑ x∈N,f i.1 i.2 x)
  (fun _ => Finset.sum_nonneg fun _ _ => hf ..) (fun C => by
   have t:=tendsto_finsetSum N (fun x _ => ht x C)
   rw [Finset.sum_const_zero] at t
   exact t.congr' (Eventually.of_forall fun n => Finset.sum_comm))
 filter_upwards [v.eventually (gt_mem_nhds hδ)] with i hi x hx
 exact lt_of_le_of_lt (div_le_div_of_nonneg_right
  (Finset.single_le_sum (fun y _ => hf i.1 i.2 y) hx) i.2.σ_pos.le) hi
lemma err_low (ha:0≤a) (hw:(I.packet a).mu≤w) (hb:0≤b):
  Tendsto (fun i:ℝ×Chair => err T b w i.2 (after (I.packet a) (i.2.θ i.1) i.1))
   G.ultra.toFilter (𝓝 0):=by
 apply tendsto_order.2
 refine ⟨fun _ hl => Eventually.of_forall (fun i => hl.trans_le
  (div_nonneg dist_nonneg i.2.σ_pos.le)), ?_⟩
 intro ε he
 obtain ⟨C,hC⟩:=G.in_window
 let f (θ:TimeAxis):=(I.packet a).right θ⁻¹
 have hc:Continuous f:=Profile.track_continuous _ |>.comp continuous_inv
 obtain ⟨N,-,hN⟩:=C.isCompact_closure_set.elim_nhds_subcover
  (fun φ => {θ | (2*b)*dist (f θ) (f φ)<ε/2}) (fun φ _ =>
   (isOpen_lt (continuous_const.mul (hc.dist continuous_const)) continuous_const).mem_nhds
    (by simpa using half_pos he))
 filter_upwards [hC,vanish_net G N (fun n s φ => rawError T b w s (after (I.packet a) φ n))
  (fun _ _ _ => dist_nonneg) (fun φ C => raw_low T I ha hw b C φ) (half_pos he)]
  with i hi hv
 obtain ⟨φ,hφ,e⟩:=mem_iUnion₂.mp (hN (subset_closure ((C.mem_sectors _ _).mp hi)))
 refine lt_of_le_of_lt ?_ ((add_lt_add (hv φ hφ) e).trans_eq (add_halves ε))
 change _≤_+_*dist ((I.packet a).right (i.2.θ i.1)⁻¹) ((I.packet a).right φ⁻¹)
 rw [← dist_after _ _ _ i.1]
 simp only [after,Stripe.right_packet]
 exact err_change T w _ _ ha hb _
lemma replacement_low (ha:0≤a) (hw:(I.packet a).mu≤w) (hb:0≤b):
  G.bar b (fun n => T.kernel w (after (I.packet a) G.θ n)) =
   G.lift (fun i => T.muted (i.2.slice A b) w (after (I.packet a) (i.2.θ i.1) i.1)):=by
 symm
 calc
  _=G.lift (fun i => (i.2.slice A b).sp
    (T.kernel w (after (I.packet a) (i.2.θ i.1) i.1))):=by
   apply G.lift_eq
   exact err_low T G I ha hw hb
  _=_:=by
   unfold Germ.bar
   apply G.lift_eq
   have t:=(((I.packet a).track_continuous.tendsto _).comp G.tendsto.inv).dist
    (tendsto_const_nhds (x:=(I.packet a).right G.θ⁻¹)) |>.const_mul b
   rw [dist_self,mul_zero] at t
   refine squeeze_zero (fun i => div_nonneg dist_nonneg i.2.σ_pos.le)
    (fun i => ?_) t
   dsimp only [Function.comp_apply]
   rw [← dist_after _ _ _ i.1]
   exact sp_change T w (after_nonneg (I.packet_nonneg ha) _ _)
    (after_nonneg (I.packet_nonneg ha) _ _) hb _
end K10.Far
end Tape
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H
namespace Tape.K10.Far
open MeasureTheory
variable {A:Arith} {X:A.C}
abbrev Book (X:A.C):=List (ℝ → Cut X)
namespace Book
def finish:Book X → ℝ → Cut X
 | [] => ⊤
 | u :: l => u⊓finish l
lemma finish_append (l l':Book X):
  finish (l ++ l')=finish l⊓finish l':=by
 induction l with
 | nil => simp [finish]
 | cons u l ih => simp [finish,ih,inf_assoc]
def Valid (l:Book X) := ∀ u∈l,Free u
variable {l l':Book X} {u:ℝ → Cut X}
lemma valid_cons:Valid (u :: l) ↔ Free u∧Valid l:=by simp [Valid]
lemma Valid.rat (h:Valid l) (n):Rational (finish l n):=by
 induction l with
 | nil => exact rational_top X
 | cons u l ih =>
   obtain ⟨hu,hl⟩:=valid_cons.mp h
   exact (hu.rat n).inf (ih hl)
def tally (e:(ℝ → Cut X) → (ℝ → Cut X) → ℝ):Book X → (ℝ → Cut X) → ℝ
 | [],_ => 0
 | u :: l,y => e y u+tally e l (y⊓u)
lemma tally_append (e) (l l':Book X) (y):
  tally e (l ++ l') y=tally e l y+tally e l' (y⊓finish l):=by
 induction l generalizing y with
 | nil => simp [tally,finish]
 | cons u l ih => simp [tally,finish,ih,inf_assoc,add_assoc]
def rankLoss (ω:Ultrafilter ℝ) (l:Book X) (y:ℝ → Cut X):=
 meanRank ω y-meanRank ω (y⊓finish l)
lemma rankLoss_nonneg (ω) (l:Book X) (y):0≤rankLoss ω l y:=
 sub_nonneg.mpr (le_of_tendsto_of_tendsto' (lim_rank ..) (lim_rank ..)
  fun _ => size_mono inf_le_left)
variable [Shifts A] [Bundle X]
def Earn (cap:Cut X) (r a:ℝ) (l:Book X):=
 ∀ y:ℝ → Cut X,(∀ n,Rational (y n)) → (∀ n,y n≤cap) →
  ∀ ω:Ultrafilter ℝ,ω.toFilter≤atTop →
   ∃ z:TimeAxis → ℝ,Integrable z∧HasCompactSupport z ∧
    r*rankLoss ω l y-a≤(∫ x,z x) ∧
    ∀ᶠ B in atTop, ∀ G:Germ,G.ω=ω → z G.θ≤tally (G.excess B) l y
structure Ticket (cap:Cut X) (r a:ℝ) (l:Book X):Prop where
 valid:Valid l
 earn:Earn cap r a l
variable {cap:Cut X} {r a a':ℝ}
lemma Ticket.nil (ha:0≤a):Ticket cap r a []:=by
 refine ⟨by simp [Valid],fun y _ _ _ _ =>
  ⟨0,integrable_zero ..,HasCompactSupport.zero, ?_, ?_⟩⟩
 · simpa [rankLoss,finish] using ha
 · simp [tally]
lemma Ticket.append (h:Ticket cap r a l) (k:Ticket cap r a' l'):
  Ticket cap r (a+a') (l ++ l'):=by
 constructor
 · exact fun _ m => (List.mem_append.mp m).elim (h.valid _) (k.valid _)
 · intro y ry le ω hω
   obtain ⟨z,iz,cz,hz,bz⟩:=h.earn y ry le ω hω
   obtain ⟨z',iz',cz',hz',bz'⟩:=k.earn (y⊓finish l)
    (fun n => (ry n).inf (h.valid.rat n)) (fun n => inf_le_left.trans (le n)) ω hω
   refine ⟨z+z',iz.add iz',cz.add cz',?_,?_⟩
   · rw [integral_add' iz iz']
     refine le_trans ?_ (add_le_add hz hz')
     unfold rankLoss
     rw [finish_append,inf_assoc]
     linarith
   · filter_upwards [bz,bz'] with B b b' G e
     rw [tally_append]
     exact add_le_add (b G e) (b' G e)
lemma Ticket.weaken {r':ℝ} {c:Cut X} (h:Ticket cap r a l) (hc:c≤cap)
  (hr:r'≤r) (ha:a≤a'):Ticket c r' a' l:=by
 refine ⟨h.valid,fun y ry le ω hω => ?_⟩
 obtain ⟨z,i,k,hz,b⟩:=h.earn y ry (fun n => (le n).trans hc) ω hω
 exact ⟨z,i,k,(sub_le_sub (mul_le_mul_of_nonneg_right hr (rankLoss_nonneg ..)) ha).trans hz,b⟩
end Book
open Book
section
variable [Shifts A] [Bundle X]
def Pay (cap:Cut X) (r:ℝ) (p:ℝ → Cut X) (a:ℝ):Prop:=
 ∀ r'<r, ∀ b>a, ∀ ε>(0:ℝ),
  ∃ l:Book X,Ticket cap r' b l ∧ ∀ᶠ n in atTop,dist (finish l n) (p n)≤ε
namespace Pay
variable {cap cap':Cut X} {r a b:ℝ} {p q:ℝ → Cut X}
lemma top:Pay cap r (fun _ => ⊤) 0:=
 fun _ _ _ h _ he => ⟨[],Ticket.nil h.le,Eventually.of_forall fun _ => by simpa [finish] using he.le⟩
lemma raise (h:Pay cap r p a) (ha:a≤b):Pay cap r p b:=
 fun _ hr _ hb => h _ hr _ (ha.trans_lt hb)
lemma lower {s} (h:Pay cap r p a) (hr:s≤r):Pay cap s p a:=
 fun _ hs => h _ (hs.trans_le hr)
lemma inf (h:Pay cap r p a) (k:Pay cap r q b):Pay cap r (fun n => p n⊓q n) (a+b):=by
 intro _ hr c hc ε hε
 obtain ⟨x,hx,xl⟩:=exists_between (show a<c-b by linarith)
 obtain ⟨l,t,d⟩:=h _ hr _ hx _ (half_pos hε)
 obtain ⟨l',t',d'⟩:=k _ hr (c-x) (by linarith) _ (half_pos hε)
 have ht:=t.append t'
 rw [add_sub_cancel] at ht
 refine ⟨_,ht,?_⟩
 filter_upwards [d,d'] with n e e'
 rw [finish_append]
 exact (dist_inf_le_add ..).trans ((add_le_add e e').trans_eq (add_halves _))
lemma fin {ι:Type*} {s:Finset ι} {p:ι → ℝ → Cut X} {a:ι → ℝ}
  (h : ∀ i∈s,Pay cap r (p i) (a i)):
  Pay cap r (fun n => s.inf (fun i => p i n)) (∑ i∈s,a i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simpa using top
 | insert i s hi ih =>
   simp only [Finset.inf_insert,Finset.sum_insert hi]
   exact (h i (by simp)).inf (ih (fun j hj => h j (by simp [hj])))
lemma close (h : ∀ δ>(0:ℝ), ∃ q,Pay cap (r-δ) q (a+δ) ∧
  ∀ᶠ n in atTop,dist (q n) (p n)≤δ):Pay cap r p a:=by
 intro r' hr b hb ε hε
 obtain ⟨δ,hδ,hlt⟩:=exists_between (lt_min (lt_min (sub_pos.mpr hr) (sub_pos.mpr hb)) (half_pos hε))
 rw [lt_min_iff,lt_min_iff] at hlt
 obtain ⟨q,hq,d⟩:=h δ hδ
 obtain ⟨l,t,d'⟩:=hq r' (by linarith) b (by linarith) δ hδ
 refine ⟨l,t,?_⟩
 filter_upwards [d,d'] with n e e'
 exact (dist_triangle ..).trans ((add_le_add e' e).trans (by linarith))
lemma of_ticket {l:Book X} (t:Ticket cap r a l)
  (h:Tendsto (fun n => dist (finish l n) (p n)) atTop (𝓝 0)):
  Pay cap r p a:=
 fun _ hr _ ha _ he => ⟨l,t.weaken le_rfl hr.le ha.le,h.eventually_le_const he⟩
end Pay
private lemma common_window (ω:Ultrafilter ℝ) (hω:ω.toFilter≤atTop)
  (f:ℝ×Chair → ℝ) (hf : ∃ K, ∀ i, |f i| ≤ K * i.2.σ)
  (z:TimeAxis → ℝ) (hz:Integrable z) (hc:HasCompactSupport z)
  (h : ∀ G:Germ,G.ω=ω →
   ∃ x,Tendsto (fun i => f i/i.2.σ) G.ultra.toFilter (𝓝 x)∧z G.θ≤x)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in ω.toFilter, ∃ S:Finset Chair,(∫ x,z x)≤(∑ s∈S,f (n,s))+ε:=by
 classical
 obtain ⟨a,ha⟩:=hc.isCompact.bddBelow_image TimeType.continuous_t.continuousOn
 obtain ⟨b,hb⟩:=hc.isCompact.bddAbove_image TimeType.continuous_t.continuousOn
 let F:=Classical.ofNonempty (α:=Level)
 let C (g:F.G):TimeCell:=⟨F,g,a,max a b+1,by linarith [le_max_left a b]⟩
 have cov:(∫ x,z x) = ∑ g, ∫ x in (C g).set,z x:=by
  rw [← integral_biUnion_finset _ (fun _ _ => TimeCell.measurableSet_set _) _
   (fun _ _ => hz.integrableOn)]
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
    by_contra hn
    have hx':x∈tsupport z:=subset_tsupport _ hn
    apply hx
    refine mem_iUnion₂.mpr ⟨F.res x.g,Finset.mem_univ _,⟨ha ⟨x,hx',rfl⟩,?_⟩,rfl⟩
    exact (hb ⟨x,hx',rfl⟩).trans_lt
     ((le_max_right a b).trans_lt (lt_add_one _))
  · exact fun _ _ _ _ hne => Set.disjoint_left.mpr
     (fun _ hx hy => hne (hx.2.symm.trans hy.2))
 let N:=(Fintype.card F.G:ℝ)
 have hN:0<N:=by unfold N; positivity
 have E:=eventually_all.mpr fun g => mean_net (C g) ω hω f hf z hz.integrableOn
  (fun G hG _ => h G hG) (div_pos hε hN)
 filter_upwards [E] with n e
 refine ⟨Finset.univ.biUnion (fun g => (C g).sectors n), ?_⟩
 rw [Finset.sum_biUnion,cov]
 · refine (Finset.sum_le_sum (fun g _ => e g)).trans_eq ?_
   rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    mul_div_cancel₀ ε hN.ne']
 · intro g _ g' _ hne
   exact Finset.disjoint_left.mpr fun _ hx hy =>
    hne ((((C g).mem_sectors _ _).mp hx).2.symm.trans (((C g').mem_sectors _ _).mp hy).2)
end
variable [Shifts A] [H.Good A] [Neutral X]
namespace Book
variable {y:ℝ → Cut X} {l:Book X}
def excessAt (b:ℝ) (l:Book X) (y:ℝ → Cut X) (i:ℝ×Chair):=
 tally (fun v u => (i.2.slice A b).excess (v i.1) (u i.1)) l y
omit [H.Good A] in
lemma excessAt_lim (G:Germ) {b} (hb:0≤b) (l:Book X) (y:ℝ → Cut X):
  Tendsto (fun i => excessAt b l y i/i.2.σ) G.ultra.toFilter
   (𝓝 (tally (G.excess b) l y)):=by
 induction l generalizing y with
 | nil => simp [excessAt,tally]
 | cons u l ih =>
   exact ((G.lim_excess hb y u).add (ih (y⊓u))).congr'
    (Eventually.of_forall fun _ => (add_div ..).symm)
lemma excessAt_bound (hl:Valid l) (hy : ∀ n,Rational (y n)) (b) (i):
  0≤excessAt b l y i ∧
  excessAt b l y i ≤ size (y i.1) * (i.2.slice A b).cost := by
 let d:=i.2.slice A b
 induction l generalizing y with
 | nil => exact ⟨le_rfl,mul_nonneg (size_nonneg _) d.cost_nonneg⟩
 | cons u l ih =>
   obtain ⟨hu,hl⟩:=valid_cons.mp hl
   obtain ⟨p,e⟩:=ih hl (y:=y⊓u) (fun n => (hy n).inf (hu.rat n))
   refine ⟨add_nonneg (d.excess_nonneg (hy _).visible (hu.rat _).visible) p, ?_⟩
   have t:d.excess (y i.1) (u i.1)≤dirDist (y i.1) (u i.1)*d.cost:=
    sub_le_self _ (dirDist_nonneg ..)
   refine (add_le_add t e).trans_eq ?_
   rw [dirDist,Pi.inf_apply, ← add_mul,sub_add_cancel]
lemma sum_excessAt (hl:Valid l) (hy : ∀ n,Rational (y n)) (b) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in atTop, ∀ S:Finset Chair,(∑ s∈S,excessAt b l y (n,s)) ≤
   cutDeg (y n⊓finish l n)-cutDeg (y n)+ε:=by
 induction l generalizing y ε with
 | nil => simp [excessAt,tally,finish,hε.le]
 | cons u l ih =>
   obtain ⟨hu,hl⟩:=valid_cons.mp hl
   filter_upwards [ih hl (y:=y⊓u) (fun n => (hy n).inf (hu.rat n)) (half_pos hε),
    hu.cheap.eventually_const_le (neg_lt_zero.mpr (half_pos hε))] with n e h S
   change ∑ s∈S,((s.slice A b).excess (y n) (u n)+excessAt b l (y⊓u) (n,s))≤_
   rw [Finset.sum_add_distrib, ← Depth.excess_sum (hy _).visible (hu.rat _).visible
    (fun _ _ _ _ ne => Chair.slice_coprm A ne b b),finish,Pi.inf_apply, ← inf_assoc]
   refine (add_le_add (Depth.excess_le _ (hy n) (hu.rat n)) (e S)).trans ?_
   rw [Pi.inf_apply]
   linarith only [cutDeg_nonpos (y n⊔u n),h]
variable {cap:Cut X} {r a:ℝ}
lemma Ticket.bound (t:Ticket cap r a l) (hy : ∀ n,Rational (y n)) (hc : ∀ n,y n≤cap)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in atTop,cutChi (y n) r≤cutChi (y n⊓finish l n) r+a+ε:=by
 apply mem_iff_ultrafilter.mpr
 intro ω hω
 obtain ⟨z,hiz,hcz,hz,ez⟩:=t.earn y hy hc ω hω
 obtain ⟨b,hb,h⟩:=((eventually_ge_atTop 0).and ez).exists
 have bound (i) : |excessAt b l y i| ≤ size (⊤:Cut X)*b*i.2.σ:=by
  obtain ⟨p,e⟩:=excessAt_bound t.valid hy b i
  rw [abs_of_nonneg p,mul_assoc, ← Chair.slice_cost _ A hb]
  exact e.trans (mul_le_mul_of_nonneg_right (size_mono le_top) (Depth.cost_nonneg _))
 let δ:=ε/3
 have hd:0<δ:=by unfold δ; positivity
 have win:=common_window ω hω _ ⟨_,bound⟩ z hiz hcz (fun G hg =>
  ⟨_,excessAt_lim G hb l y,h G hg⟩) hd
 have c:=(((lim_rank ω y).sub (lim_rank ω (y⊓finish l))).const_mul r).eventually_le_const
  (lt_add_of_pos_right _ hd)
 refine ((win.and ((sum_excessAt t.valid hy b hd).filter_mono hω)).and c).mono ?_
 rintro n ⟨⟨⟨S,hs⟩,e⟩,cn⟩
 specialize e S
 simp only [Pi.inf_apply] at cn
 unfold rankLoss at hz
 unfold δ at hs e cn
 unfold cutChi
 linarith only [hs,e,cn,hz]
lemma Ticket.uniform (t:Ticket cap r a l) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in atTop, ∀ Y,Rational Y → Y≤cap →
   cutChi Y r≤cutChi (Y⊓finish l n) r+a+ε:=by
 let P (n:ℝ) (Y:Cut X):=cutChi Y r≤cutChi (Y⊓finish l n) r+a+ε
 have H n : ∃ S,Rational S∧S≤cap ∧
   (P n S → ∀ Y,Rational Y → Y≤cap → P n Y):=by
  by_cases h : ∀ Y,Rational Y → Y≤cap → P n Y
  · exact ⟨⊥,rational_bot X,bot_le,fun _ => h⟩
  · push Not at h
    obtain ⟨Y,r,c,h⟩:=h
    exact ⟨Y,r,c,fun p => False.elim (h p)⟩
 choose y hy hc hp using H
 exact (t.bound hy hc hε).mono hp
end Book
lemma Pay.use {cap:Cut X} {r a:ℝ} {p:ℝ → Cut X}
  (h:Pay cap r p a) (ε:ℝ) (hε:0<ε):
  ∀ᶠ n in atTop, ∃ S,Rational S∧dist S (p n)≤ε ∧
   ∀ Y,Rational Y → Y≤cap →
    cutChi Y r≤cutChi (Y⊓S) r+a+ε:=by
 let m:=size (⊤:Cut X)
 have hm : 0 ≤ m := size_nonneg _
 let d:=(ε/3)/(m+1)
 have hd:0<d:=by unfold d; positivity
 obtain ⟨l,t,dl⟩:=h _ (sub_lt_self r hd) (a+ε/3) (by linarith) ε hε
 filter_upwards [dl,t.uniform (show 0<ε/3 by positivity)] with n dn e
 refine ⟨_,t.valid.rat n,dn,fun Y hY hc => ?_⟩
 have y:d*size Y≤ε/3:=by
  refine (mul_le_mul_of_nonneg_left
   ((show size Y ≤ m from size_mono le_top).trans (le_add_of_nonneg_right zero_le_one)) hd.le).trans_eq ?_
  exact div_mul_cancel₀ _ (by linarith)
 specialize e Y hY hc
 unfold cutChi at *
 linarith only [y,e,mul_nonneg hd.le (size_nonneg (Y⊓finish l n))]
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Set Film SharedCat H
namespace Tape.K10.Far
open Book MeasureTheory
variable {A:Arith} [Shifts A] [H.Good A] {X:A.C} [Neutral X]
variable {b d:ℝ}
namespace Germ
variable (G:Germ)
omit [H.Good A] in
lemma π_sup (h:d≤b) (S T:G.Stage b X):
  G.π h (S⊔T)=G.π h S⊔G.π h T:=by
 obtain ⟨s,rfl⟩:=G.onto S
 obtain ⟨t,rfl⟩:=G.onto T
 rw [← lift_sup,π_lift,π_lift,π_lift, ← lift_sup]
 exact congrArg G.lift (funext fun _ => CategoryTheory.Subobject.push_sup ..)
omit [H.Good A] in
lemma telescope (h:d≤b) {Z Z' W:G.Stage b X} {S:G.Stage d X}
  (h0:Z'≤Z) (h1:G.π h (Z⊓W)≤S) (h2:G.π h Z'≤S):
  dirDist (G.π h Z) S≤dirDist Z W-dirDist Z' W:=by
 let L:=(Z⊓W)⊔Z'
 have sub:L≤Z:=sup_le inf_le_left h0
 have e:G.π h L≤S:=by unfold L; rw [π_sup]; exact sup_le h1 h2
 refine (dirDist_mono le_rfl e).trans ((G.dir_π h ..).trans_eq ?_)
 unfold dirDist
 rw [inf_eq_right.mpr sub]
 have id:=size_inf_add_size_sup (Z⊓W) Z'
 rw [inf_comm Z W,inf_assoc,inf_eq_right.mpr h0,inf_comm W Z',inf_comm W Z] at id
 linarith only [id]
lemma leap (h:d≤b) {z s:ℝ → Cut X} {W:G.Stage b X}
  (hz : ∀ n,Visible (z n)) (hs : ∀ n,Visible (s n))
  (go:G.π h (G.bar b z⊓W)≤G.bar d s):
  d*(meanRank G.ω z-meanRank G.ω (z⊓s))≤G.excess d z s +
   dirDist (G.bar b z) W-dirDist (G.bar b (z⊓s)) W:=by
 have hi : ∀ n,Visible ((z⊓s) n):=fun _ => (hz _).inf (hs _)
 have bounds:=G.telescope h
  (G.bar_mono b hi hz (fun _ => inf_le_left)) go
  (by rw [G.π_bar h hi]; exact G.bar_mono d hi hs (fun _ => inf_le_right))
 rw [G.π_bar h hz] at bounds
 rw [excess, ← tendsto_nhds_unique (lim_dir ..)
  ((lim_rank G.ω z).sub (lim_rank G.ω (z⊓s)))]
 linarith only [bounds]
lemma tally_mono (h:d≤b) (hd:0≤d) {l:Book X} (hl:Valid l)
  {y:ℝ → Cut X} (hy : ∀ n,Visible (y n)):
  tally (G.excess d) l y≤tally (G.excess b) l y:=by
 induction l generalizing y with
 | nil => simp [tally]
 | cons s l ih =>
   obtain ⟨hs,hl⟩:=valid_cons.mp hl
   rw [tally,tally]
   exact add_le_add (G.excess_mono hd h hy hs.toCheap.visible)
    (ih hl (y:=y⊓s) (fun _ => (hy _).inf (hs.toCheap.visible _)))
lemma tally_nonneg (hb:0≤b) {l:Book X} (hl:Valid l)
  {y:ℝ → Cut X} (hy : ∀ n,Visible (y n)):
  0≤tally (G.excess b) l y:=by
 induction l generalizing y with
 | nil => simp [tally]
 | cons s l ih =>
   obtain ⟨hs,hl⟩:=valid_cons.mp hl
   rw [tally]
   exact add_nonneg (G.excess_nonneg hb hy hs.toCheap.visible)
    (ih hl (y:=y⊓s) (fun _ => (hy _).inf (hs.toCheap.visible _)))
end Germ
namespace Ledger
variable {t δ x:ℝ} {P:ℝ → ℝ → Cut X}
structure Stair (P:ℝ → ℝ → Cut X):Prop where
 cheap x:0≤x → Cheap (P x)
 anti x x':0≤x → x≤x' → P x'≤P x
 zero:P 0=⊤
def Bridges (P:ℝ → ℝ → Cut X) (t δ:ℝ) (G:Germ) (h:d≤b) (W:G.Stage b X):Prop:=
 ∀ x x',0≤x → x≤x' → x'≤x+δ → x'≤t →
  G.π h (G.bar b (P x)⊓W)≤G.bar d (P x')
structure Page (P:ℝ → ℝ → Cut X) (t δ x:ℝ) (l:Book X):Prop where
 valid:Valid l
 finish_ok:Tendsto (fun n => dist (finish l n) (P x n)) atTop (𝓝 0)
 earned (y):(∀ n,Visible (y n)) →
  ∀ (G:Germ) {d b:ℝ} (_hd:0≤d) (h:d≤b) (W:G.Stage b X),
  Bridges P t δ G h W →
  d*rankLoss G.ω l y≤tally (G.excess d) l y +
   dirDist (G.bar b y) W-dirDist (G.bar b (y⊓finish l)) W
lemma add_page (hp:Stair P) {l:Book X} (hl:Page P t δ x l)
  {x':ℝ} (hx:0≤x) (hle:x≤x') (hop:x'≤x+δ) (hx':x'≤t):
  ∃ l',Page P t δ x' l':=by
 have c:=hp.cheap x' (hx.trans hle)
 obtain ⟨s,hs,e⟩:=c.approx
 have f:finish (l ++ [s])=finish l⊓s:=by simp [finish_append,finish]
 refine ⟨l ++ [s],?_,?_,?_⟩
 · intro z hz
   rcases List.mem_append.mp hz with h|h
   · exact hl.valid _ h
   · rwa [List.mem_singleton.mp h]
 · rw [f]
   have a:=hl.finish_ok.add e
   rw [add_zero] at a
   refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) a
   simpa only [Pi.inf_apply,inf_eq_right.mpr (hp.anti _ _ hx hle n),
    dist_comm (s n) (P x' n)] using dist_inf_le_add (finish l n) (P x n) (s n) (P x' n)
 · intro y hy G d b hd h W go
   have vf:=fun n => (hl.valid.rat n).visible
   have vz : ∀ n,Visible ((y⊓finish l) n):=fun _ => (hy _).inf (vf _)
   have eq:=G.bar_eq_of_tendsto b vf (hp.cheap _ hx).visible
    (hl.finish_ok.mono_left G.ω_top) (hd.trans h)
   have leap:=G.leap h vz hs.toCheap.visible (W:=W) (by
    rw [← G.bar_eq_of_tendsto d c.visible hs.toCheap.visible (e.mono_left G.ω_top) hd]
    refine (G.π_mono h (inf_le_inf ?_ le_rfl)).trans (go _ _ hx hle hop hx')
    rw [← eq]
    exact G.bar_mono b vz vf (fun _ => inf_le_right))
   have old:=hl.earned _ hy G hd h W go
   unfold rankLoss at *
   rw [tally_append,tally,tally,f,← inf_assoc]
   linarith only [leap,old]
lemma Stair.page (hp:Stair P) (ht:0≤t) (hδ:0<δ):
  ∃ l,Page P t δ t l:=by
 suffices aux : ∀ (n:ℕ) x,0≤x → x≤t → x≤n*δ → ∃ l,Page P t δ x l by
  obtain ⟨n,hn⟩:=exists_nat_gt (t/δ)
  exact aux n t ht le_rfl ((div_lt_iff₀ hδ).mp hn).le
 intro n
 induction n with
 | zero =>
   intro x hx _ h
   have:x=0:=le_antisymm (by simpa using h) hx
   rw [this]
   refine ⟨[],by simp [Valid],by simp [finish,hp.zero],?_⟩
   intro y _ G d b hd h W _
   simp [rankLoss,tally,finish]
 | succ n ih =>
   intro x hx le h
   let y:=min x (n*δ)
   have hy:0≤y:=le_min hx (by positivity)
   obtain ⟨l,hl⟩:=ih y hy ((min_le_left ..).trans le) (min_le_right ..)
   refine add_page hp hl hy (min_le_left ..) ?_ le
   dsimp [y]
   rw [← min_add_add_right]
   exact le_min (le_add_of_nonneg_right hδ.le) (by simpa [add_mul] using h)
lemma Stair.pay (hp:Stair P) (ht:0≤t) (hδ:0<δ)
  {cap:Cut X} (hc:Visible cap)
  (d loss:TimeAxis → ℝ)
  (di:Integrable d) (dc:HasCompactSupport d)
  (db : ∃ K, ∀ z,d z≤K)
  (li:Integrable loss) (lc:HasCompactSupport loss)
  (l0 : ∀ z,0≤loss z)
  (step : ∀ G:Germ,0<d G.θ →
   ∃ (b:ℝ) (h:d G.θ≤b) (W:G.Stage b X),
    Bridges P t δ G h W∧dirDist (G.bar b (fun _ => cap)) W≤loss G.θ):
  Pay cap (∫ z,d z) (P t) (∫ z,loss z):=by
 obtain ⟨K,hK⟩:=db
 obtain ⟨l,hl⟩:=hp.page ht hδ
 refine Pay.of_ticket ⟨hl.valid,?_⟩ hl.finish_ok
 intro y ry le ω _
 refine ⟨fun z => d z*rankLoss ω l y-loss z,(di.mul_const _).sub li,
  (dc.mul_right).sub lc, ?_, ?_⟩
 · rw [integral_sub (di.mul_const _) li,integral_mul_const]
 filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop K] with B hB h G eω
 have hy:=fun n => (ry n).visible
 rw [← eω]
 rcases le_or_gt (d G.θ) 0 with dn|dp
 · exact (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg dn (rankLoss_nonneg ..)).trans
    (l0 _))).trans (G.tally_nonneg hB hl.valid hy)
 obtain ⟨b,m,W,bg,bd⟩:=step G dp
 rw [sub_le_iff_le_add]
 refine (hl.earned _ hy G dp.le m W bg).trans ((sub_le_self _ (dirDist_nonneg ..)).trans
  (add_le_add (G.tally_mono ((hK _).trans h) dp.le hl.valid hy)
   ((dirDist_mono (G.bar_mono b hy (fun _ => hc) le) le_rfl).trans bd)))
end Ledger
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter BSD.Common
open PowerSeries
variable {K:Type} [Field K] {X Y:Sch K}
namespace BSD.Common.Sch.NatHom
lemma center_app (f:X ⟶ Y) (x:X.Arc):
  Y.center (f.onPts _ x)=f.onPts K (X.center x):=
 (f.naturality ..).symm
lemma app_constArc (f:X ⟶ Y) (x:X.pts K):
  f.onPts _ (X.constArc x)=Y.constArc (f.onPts _ x):=
 f.naturality ..
end BSD.Common.Sch.NatHom
namespace BSD.P4.Slicing.Center
variable (K)
private def ctl:Control (pure ()) (algebraMap K K⟦X⟧) where
 Good a x:=constantCoeff (x ())=constantCoeff a
 congr' h e:=(congrArg constantCoeff (eventually_pure.mp e).symm).trans h
 const _:=rfl
 add':=by intros; simp_all
 mul':=by intros; simp_all
 inv' {a x} h ha:=by
  change constantCoeff (x ())=_ at h
  have hu:IsUnit (x ()):=isUnit_iff_constantCoeff.mpr (by rw [h]; exact ha.map _)
  refine ⟨eventually_pure.mpr hu, ?_⟩
  apply (ha.map constantCoeff).mul_right_inj.mp
  dsimp only
  rw [← map_mul (f:=constantCoeff) a (Ring.inverse a),Ring.mul_inverse_cancel _ ha, ← h,
   ← map_mul,Ring.mul_inverse_cancel _ hu]
private lemma cc:
  constantCoeff.comp ((ctl K).read ())=constantCoeff.comp (ctl K).anchor:=
 RingHom.ext fun z => z.2
private lemma hasLift:(ctl K).HasLift:=by
 intro p _ u h₁ h₂
 let b:=Ring.inverse ((Polynomial.derivative p).eval₂ (ctl K).anchor u)
 let q:=p.map ((ctl K).read ())
 have ok:Picard.Ok q u b:=by
  unfold Picard.Ok q
  rw [Polynomial.derivative_map,Polynomial.eval_map,Polynomial.eval_map,
   Polynomial.hom_eval₂,Polynomial.hom_eval₂,cc,
   ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂,h₁,map_zero, ← map_mul]
  exact ⟨rfl,by unfold b; rw [Ring.inverse_mul_cancel _ h₂,map_one]⟩
 refine ⟨fun _ => Picard.solve (Picard.adjust q u b)+u, ?_,eventually_pure.mpr ?_⟩
 · change constantCoeff (_+u)=_
   rw [map_add,Picard.solve_zero,zero_add]
 · dsimp only
   rw [← Polynomial.eval_map]
   exact ok.root
variable {K}
private lemma tracks (X:Sch K) (y:X.Arc):
  (ctl K).Tracks X (X.constArc (X.center y)) (fun _ => y):=by
 let f:=(ctl K).lift (C.comp constantCoeff) (fun _ => RingHom.id K⟦X⟧)
  (fun b => (constantCoeff_C _).symm)
 have hf:f.comp (algebraMap K K⟦X⟧)=(ctl K).base:=by
  apply RingHom.ext; intro x
  exact (ctl K).ext (congrArg C (constantCoeff_C x)) (fun _ => rfl)
 refine ⟨X.map f hf y, ?_,eventually_pure.mpr ?_⟩
 · change _=X.map (algebraMap K K⟦X⟧) _ (X.map _ _ _)
   erw [X.map_map,X.map_map] <;> rfl
 · dsimp only
   rw [X.map_map]; exact X.map_id _
private lemma center {a:X.Arc} {b:Unit → X.Arc} (h:(ctl K).Tracks X a b):
  X.center (b ())=X.center a:=by
 obtain ⟨z,rfl,e⟩:=h
 rw [← eventually_pure.mp e]
 unfold Sch.center
 dsimp only
 rw [X.map_map,X.map_map]
 exact X.map_congr (cc K) _
private lemma track_lift (f:X ⟶ Y) [Etale f.scheme.left] (x:X.pts K)
  (y:Y.Arc) (e:f.onPts _ x=Y.center y):
  ∃ a:X.Arc,X.center a=x∧f.onPts _ a=y:=by
 have h:(ctl K).Tracks Y (f.onPts _ (X.constArc x)) (fun _ => y):=by
  rw [f.app_constArc,e]; exact tracks ..
 obtain ⟨t,ht,he⟩:=(hasLift K).etale f h
 refine ⟨t (),(center ht).trans ?_,eventually_pure.mp he⟩
 unfold Sch.center
 change X.map constantCoeff _ (X.map (algebraMap K K⟦X⟧) _ x)=x
 erw [X.map_map]
 refine .trans ?_ (X.map_id x)
 exact X.map_congr (RingHom.ext constantCoeff_C) _
end BSD.P4.Slicing.Center
section
namespace BSD.Common.Sch.NatHom
lemma arc_map_eq_iff (f:X ⟶ Y) [Etale f.scheme.left] {c d:X.Arc}
  (h:X.center c=X.center d) {S:Type} [CommRing S]
  (i:K⟦X⟧ →+* S) {g:K →+* S} (e:i.comp (algebraMap K K⟦X⟧)=g):
  Y.map i e (f.onPts _ c)=Y.map i e (f.onPts _ d) ↔
   X.map i e c=X.map i e d:=by
 unfold onPts
 rw [← f.naturality, ← f.naturality]
 refine ⟨fun he => ?_,fun he => by rw [he]⟩
 obtain ⟨U,hu⟩:=P4.Slicing.Control.exists_eq_open f (Sch.prodFst X X) (Sch.prodSnd X X)
 let z:(X.prod X).Arc:=(c,d)
 have hz:U.contains ((X.prod X).center z):=
  (hu _ (congrArg (f.onPts K) h)).mpr h
 have:IsLocalHom (constantCoeff (R:=K)):=⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
 have hz':U.contains z:=
  (U.contains_map_local_iff z constantCoeff _).mp hz
 exact (hu _ he).mp (U.contains_map hz' i e)
lemma arc_ext (f:X ⟶ Y) [Etale f.scheme.left] {c d:X.Arc}
  (h:X.center c=X.center d) (e:f.onPts _ c=f.onPts _ d):
  c=d:=by
 have:=(f.arc_map_eq_iff h (.id _) (g:=algebraMap K K⟦X⟧) rfl).mp (by rw [e])
 rwa [X.map_id,X.map_id] at this
lemma arcEq_iff (f:X ⟶ Y) [Etale f.scheme.left] {c d:X.Arc}
  (h:X.center c=X.center d) (n:ℕ):
  Y.ArcEq (f.onPts _ c) (f.onPts _ d) n ↔ X.ArcEq c d n:=
 f.arc_map_eq_iff h _ rfl
lemma existsUnique_arc (f:X ⟶ Y) [Etale f.scheme.left] (x:X.pts K)
  (y:Y.Arc) (e:f.onPts _ x=Y.center y):
  ∃! a:X.Arc,X.center a=x∧f.onPts _ a=y:=by
 obtain ⟨a,ha,he⟩:=P4.Slicing.Center.track_lift f x y e
 exact ⟨a,⟨ha,he⟩,fun _ h => f.arc_ext (h.1.trans ha.symm) (h.2.trans he.symm)⟩
end BSD.Common.Sch.NatHom
end
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter BSD.Common
namespace BSD.Common.Sch
open PowerSeries
variable {K:Type} [Field K] {X Y:Sch K}
def affineSpaceOneIso (K:Type) [Field K]:
  affineSpace K (Fin 1) ≅ (GS.Ga K).space where
 hom:={ app:=fun _ x => x 0,naturality:=by intros; rfl }
 inv:={ app:=fun _ x _ => x,naturality:=by intros; rfl }
 hom_inv_id:=by
  apply Sch.hom_ext; intro _ _ _ x
  funext i
  obtain rfl:i=0:=Subsingleton.elim _ _
  rfl
 inv_hom_id:=by apply Sch.hom_ext; intro _ _ _ x; rfl
lemma exists_ga_chart (X:Sch K) [SmoothOfRelativeDimension 1 X.scheme.hom]
  {S:Type} [CommRing S] [IsLocalRing S] {f:K →+* S} (x:X.pt f):
  ∃ (c:X.AffChart) (q:spec c.a ⟶ (GS.space (GS.Ga K))),
   c.contains x∧Etale q.scheme.left:=by
 obtain ⟨c,v,hc,he⟩:=X.exists_etale_chart_dim 1 x
 refine ⟨c,c.toAffine v ≫ (affineSpaceOneIso K).hom,hc, ?_⟩
 rw [scheme_comp,Over.comp_left]
 have:IsIso (affineSpaceOneIso K).hom.scheme:=
  inferInstanceAs (IsIso ((toOver K).mapIso (affineSpaceOneIso K)).hom)
 have:IsIso (affineSpaceOneIso K).hom.scheme.left:=inferInstanceAs
  (IsIso ((Over.forget _).map (affineSpaceOneIso K).hom.scheme))
 infer_instance
namespace NatHom
variable (f:X ⟶ Y) [Etale f.scheme.left]
def liftArc (x:X.pts K) (y:Y.Arc) (e:f.onPts _ x=Y.center y):X.Arc:=
 (f.existsUnique_arc x y e).exists.choose
lemma center_liftArc (x:X.pts K) (y:Y.Arc) (e):
  X.center (f.liftArc x y e)=x:=
 (f.existsUnique_arc x y e).exists.choose_spec.1
lemma app_liftArc (x:X.pts K) (y:Y.Arc) (e):
  f.onPts _ (f.liftArc x y e)=y:=
 (f.existsUnique_arc x y e).exists.choose_spec.2
end NatHom
def RegularArc (X:Sch K) (c:X.Arc):Prop:=
 ¬ X.ArcEq c (X.constArc (X.center c)) 2
lemma Param.regular {x:X.pts K} (p:X.Param x):X.RegularArc p.arc:=by
 rw [RegularArc,p.center]; exact p.nondeg
def RegularArc.param {c:X.Arc} (h:X.RegularArc c) {x:X.pts K}
  (e:X.center c=x):X.Param x:=
 ⟨c,e,by rw [← e]; exact h⟩
namespace NatHom
variable (f:X ⟶ Y) [Etale f.scheme.left]
lemma arcEq_const_iff (c:X.Arc) (n:ℕ):
  Y.ArcEq (f.onPts _ c) (Y.constArc (Y.center (f.onPts _ c))) n ↔
   X.ArcEq c (X.constArc (X.center c)) n:=by
 rw [center_app, ← app_constArc]
 exact f.arcEq_iff (by rw [center_constArc]) n
lemma regularArc_iff (c:X.Arc):
  Y.RegularArc (f.onPts _ c) ↔ X.RegularArc c:=
 not_congr (f.arcEq_const_iff c 2)
lemma arcOrder_app (c:X.Arc):Y.arcOrder (f.onPts _ c)=X.arcOrder c:=by
 simp only [arcOrder,f.arcEq_const_iff]
def mapParam {x:X.pts K} (p:X.Param x):Y.Param (f.onPts _ x):=
 ((f.regularArc_iff p.arc).mpr p.regular).param (by rw [center_app,p.center])
end NatHom
lemma arcEq_ga (c d:K⟦X⟧) (n:ℕ):
  (GS.space (GS.Ga K)).ArcEq c d n ↔ n≤(c-d).order:=
 Ideal.Quotient.eq.trans <| Ideal.mem_span_singleton.trans <| X_pow_dvd_iff.trans
  ⟨nat_le_order _ _,fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h)⟩
lemma arcOrder_ga (c:K⟦X⟧):
  (GS.space (GS.Ga K)).arcOrder c=(c-C c.constantCoeff).order:=by
 unfold arcOrder
 change (⨆ n:ℕ, ⨆ _:(GS.space (GS.Ga K)).ArcEq c (C c.constantCoeff) n,(n:ℕ∞))=_
 simp_rw [arcEq_ga]
 apply le_antisymm
 · exact iSup_le fun _ => iSup_le fun h => h
 · exact ENat.forall_natCast_le_iff_le.mp (fun n h => le_iSup₂_of_le n h le_rfl)
lemma regularArc_ga (c:K⟦X⟧):
  (GS.space (GS.Ga K)).RegularArc c ↔ c.coeff 1≠0:=by
 apply not_congr
 change (GS.space (GS.Ga K)).ArcEq c (C c.constantCoeff) 2 ↔ _
 rw [arcEq_ga]
 constructor
 · intro h
   simpa [coeff_C] using coeff_of_lt_order 1 ((Nat.cast_lt.mpr (by decide)).trans_le h)
 · intro h
   apply nat_le_order
   intro i hi
   rcases (show i=0∨i=1 by omega) with rfl | rfl
   · simp
   · simp [h]
namespace NatHom
variable (q:X ⟶ (GS.space (GS.Ga K))) [Etale q.scheme.left]
omit [Etale q.scheme.left] in
lemma center_linear (x:X.pts K):
  q.onPts K x=(GS.space (GS.Ga K)).center (C (q.onPts K x)+PowerSeries.X):=by
 change (q.onPts K x:K)=constantCoeff _
 rw [map_add,constantCoeff_C,constantCoeff_X,add_zero]
def linearParam (x:X.pts K):X.Param x:=
 let y:=q.liftArc x _ (q.center_linear x)
 RegularArc.param (c:=y) (by
  apply (q.regularArc_iff _).mp
  rw [app_liftArc]
  have linear (r:K):(GS.space (GS.Ga K)).RegularArc (C r+PowerSeries.X):=
   (regularArc_ga _).mpr (by simp)
  exact linear (q.onPts K x))
  (q.center_liftArc x ..)
end NatHom
lemma nonempty_param (X:Sch K) [SmoothOfRelativeDimension 1 X.scheme.hom]
  (x:X.pts K):Nonempty (X.Param x):=by
 obtain ⟨c,q,hc,hq⟩:=X.exists_ga_chart x
 obtain ⟨y,rfl⟩:=(c.contains_iff_range _).mp hc
 exact ⟨c.hom.mapParam (q.linearParam y)⟩
def changeVar {a:K⟦X⟧} (ha:HasSubst a):K⟦X⟧ →ₐ[K] K⟦X⟧:=substAlgHom ha
lemma order_pos_substVar {a:K⟦X⟧} (ha:HasSubst a):1≤a.order:=
 one_le_order_iff_constCoeff_eq_zero.mpr (IsNilpotent.eq_zero ha)
lemma order_changeVar {a:K⟦X⟧} (ha:HasSubst a) (f:K⟦X⟧):
  (changeVar ha f).order=f.order*a.order:=by
 by_cases hf:f=0
 · rw [hf,map_zero,order_zero,ENat.top_mul
    (Order.one_le_iff_ne_zero.mp (order_pos_substVar ha))]
 have hu:IsUnit f.divXPowOrder:=by
  rwa [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,Ne,
   constantCoeff_divXPowOrder_eq_zero_iff]
 have hX:changeVar ha PowerSeries.X=a:=substAlgHom_X ha
 conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f:=f)]
 rw [map_mul,map_pow,hX,order_mul,
  PowerSeries.order_zero_of_isUnit (hu.map _),add_zero,order_pow,nsmul_eq_mul,
  ENat.natCast_toNat (order_eq_top.not.mpr hf)]
lemma changeVar_C {a:K⟦X⟧} (ha:HasSubst a) (b:K):
  changeVar ha (C b)=C b:=AlgHom.commutes _ _
lemma constantCoeff_changeVar {a:K⟦X⟧} (ha:HasSubst a) (f:K⟦X⟧):
  constantCoeff (changeVar ha f)=constantCoeff f:=by
 have:1≤(changeVar ha (f-C f.constantCoeff)).order:=by
  rw [order_changeVar]
  exact one_le_mul_of_one_le_of_one_le
   (one_le_order_iff_constCoeff_eq_zero.mpr (by simp)) (order_pos_substVar ha)
 rwa [one_le_order_iff_constCoeff_eq_zero,map_sub,changeVar_C,map_sub,
  constantCoeff_C,sub_eq_zero] at this
private lemma solve_zero {f g:K⟦X⟧} (hf:constantCoeff f=0)
  (hu:IsUnit (f.coeff 1)) (hg:constantCoeff g=0):
  ∃! a:K⟦X⟧, ∃ ha:HasSubst a,changeVar ha f=g:=by
 let:Invertible (f.coeff 1):=hu.invertible
 have hv:HasSubst f := .of_constantCoeff_zero hf
 have hw:HasSubst g := .of_constantCoeff_zero hg
 refine ⟨changeVar hw f.substInv,⟨(HasSubst.substInv f).comp hw, ?_⟩, ?_⟩
 · unfold changeVar
   convert (substAlgHom_comp_substAlgHom_apply (HasSubst.substInv f) hw f).symm using 1
   rw [coe_substAlgHom,coe_substAlgHom,subst_substInv_right f hf,subst_X hw]
 · rintro b ⟨hb,h⟩
   unfold changeVar at *
   rw [coe_substAlgHom] at h ⊢
   rw [← h, ← subst_comp_subst_apply hv hb,subst_substInv_left f hf,subst_X hb]
lemma solve_regular {f g:K⟦X⟧} (hf:(GS.space (GS.Ga K)).RegularArc f)
  (h:constantCoeff f=constantCoeff g):
  ∃! a:K⟦X⟧, ∃ ha:HasSubst a,changeVar ha f=g:=by
 let c:=f.constantCoeff
 have h₁:constantCoeff (f-C c)=0:=by simp [c]
 have h₂:IsUnit ((f-C c).coeff 1):=by
  simpa using isUnit_iff_ne_zero.mpr ((regularArc_ga f).mp hf)
 have h₃:constantCoeff (g-C c)=0:=by simp [c,h]
 simpa only [map_sub,changeVar_C,sub_left_inj] using solve_zero h₁ h₂ h₃
def substArc (X:Sch K) {a:K⟦X⟧} (ha:HasSubst a):X.Arc → X.Arc:=
 X.mapPts (changeVar ha)
lemma center_substArc {a:K⟦X⟧} (ha:HasSubst a) (c:X.Arc):
  X.center (X.substArc ha c)=X.center c:=by
 unfold center substArc mapPts
 rw [X.map_map]
 exact X.map_congr (RingHom.ext (constantCoeff_changeVar ha)) _
lemma NatHom.app_substArc (q:X ⟶ Y) {a:K⟦X⟧} (ha:HasSubst a) (c:X.Arc):
  q.onPts _ (X.substArc ha c)=Y.substArc ha (q.onPts _ c):=
 q.naturality ..
lemma arcOrder_ga_pos (f:K⟦X⟧):1≤(GS.space (GS.Ga K)).arcOrder f:=by
 rw [arcOrder_ga,one_le_order_iff_constCoeff_eq_zero]
 simp
lemma arcOrder_ga_eq_one (f:K⟦X⟧):
  (GS.space (GS.Ga K)).arcOrder f=1 ↔ (GS.space (GS.Ga K)).RegularArc f:=by
 change _ ↔ ¬ (GS.space (GS.Ga K)).ArcEq f (C f.constantCoeff) 2
 rw [arcEq_ga, ← arcOrder_ga,show ((2:ℕ):ℕ∞)=1+1 from rfl,
  ENat.add_one_le_iff (by decide),not_lt]
 exact ⟨le_of_eq,fun h => le_antisymm h (arcOrder_ga_pos f)⟩
lemma arcOrder_ga_subst {a:K⟦X⟧} (ha:HasSubst a) (c:K⟦X⟧):
  (GS.space (GS.Ga K)).arcOrder ((GS.space (GS.Ga K)).substArc ha c)=(GS.space (GS.Ga K)).arcOrder c*a.order:=by
 change (GS.space (GS.Ga K)).arcOrder (changeVar ha c)=_
 rw [arcOrder_ga,constantCoeff_changeVar,arcOrder_ga,
  ← order_changeVar ha,map_sub,changeVar_C]
variable [SmoothOfRelativeDimension 1 X.scheme.hom]
lemma arcOrder_eq_one (a:X.Arc):X.arcOrder a=1 ↔ X.RegularArc a:=by
 obtain ⟨c,q,hc,hq⟩:=X.exists_ga_chart a
 obtain ⟨α,rfl⟩:=(c.contains_iff_range _).mp hc
 rw [c.hom.arcOrder_app,c.hom.regularArc_iff, ← q.arcOrder_app,
  ← q.regularArc_iff]
 exact arcOrder_ga_eq_one _
lemma Param.arcOrder {x:X.pts K} (p:X.Param x):
  X.arcOrder p.arc=1:=(arcOrder_eq_one _).mpr p.regular
lemma arcOrder_substArc {a:K⟦X⟧} (ha:HasSubst a) (x:X.Arc):
  X.arcOrder (X.substArc ha x)=X.arcOrder x*a.order:=by
 obtain ⟨c,q,hc,hq⟩:=X.exists_ga_chart x
 obtain ⟨α,rfl⟩:=(c.contains_iff_range _).mp hc
 rw [← c.hom.app_substArc,c.hom.arcOrder_app,c.hom.arcOrder_app,
  ← q.arcOrder_app,q.app_substArc,arcOrder_ga_subst,q.arcOrder_app]
lemma RegularArc.solve {α:X.Arc} (hr:X.RegularArc α) (β:X.Arc)
  (he:X.center α=X.center β):
  ∃! a:K⟦X⟧, ∃ ha:HasSubst a,X.substArc ha α=β:=by
 obtain ⟨c,q,hc,hq⟩:=X.exists_ga_chart α
 obtain ⟨x,rfl⟩:=(c.contains_iff_range _).mp hc
 rw [c.hom.center_app] at he
 obtain ⟨y,⟨hy,rfl⟩,_⟩:=c.hom.existsUnique_arc _ β he
 rw [c.hom.regularArc_iff, ← q.regularArc_iff] at hr
 have e:(GS.space (GS.Ga K)).center (q.onPts _ x)=(GS.space (GS.Ga K)).center (q.onPts _ y):=by
  rw [q.center_app,q.center_app,hy]
 obtain ⟨a,⟨ha,h⟩,uniq⟩:=solve_regular hr e
 refine ⟨a,⟨ha,?_⟩,fun b ⟨hb,hb'⟩ => uniq b ⟨hb,?_⟩⟩
 · rw [← c.hom.app_substArc]
   apply congrArg
   apply q.arc_ext (by rw [center_substArc,hy])
   rw [q.app_substArc]
   exact h
 · rw [← c.hom.app_substArc] at hb'
   change (GS.space (GS.Ga K)).substArc hb _=_
   rw [← q.app_substArc]
   exact congrArg _ (c.hom.arc_ext (by rw [center_substArc,hy]) hb')
lemma Param.solve {x:X.pts K} (p:X.Param x) (c:X.Arc) (h:X.center c=x):
  ∃! a:K⟦X⟧, ∃ ha:HasSubst a,X.substArc ha p.arc=c:=
 p.regular.solve c (p.center.trans h.symm)
end BSD.Common.Sch
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter BSD.Common
namespace BSD.Common
open PowerSeries
variable {K F:Type} [Field K] [Field F]
variable {X Y Z:Sch K}
namespace Sch
lemma NatHom.app_bcArc (f:X ⟶ Y) (i:K →+* F) (x:X.Arc):
  (f.bc i).onPts _ (X.bcArc i x)=Y.bcArc i (f.onPts _ x):=
 f.naturality _ (power_triangle i) x
lemma powerSeries_order_map (i:K →+* F) (x:K⟦X⟧):
  (PowerSeries.map i x).order=x.order:=by
 refine le_antisymm ?_ (le_order_map ..)
 apply ENat.forall_natCast_le_iff_le.mp
 intro n hn
 apply nat_le_order
 intro k hk
 simpa [coeff_map] using coeff_of_lt_order k ((Nat.cast_lt.mpr hk).trans_le hn)
variable [SmoothOfRelativeDimension 1 X.scheme.hom]
noncomputable local instance projection1899L48p1:BsdAux.TypeOf (@smoothOfRelativeDimension_isStableUnderBaseChange) := @smoothOfRelativeDimension_isStableUnderBaseChange
lemma smoothCurve_bc (X:Sch K) [SmoothOfRelativeDimension 1 X.scheme.hom]
  (i:K →+* F):
  SmoothOfRelativeDimension 1 (X.bc i).scheme.hom:=
 MorphismProperty.of_isPullback (X.isPullback_bc i) inferInstance
noncomputable local instance projection1899L55p1:BsdAux.TypeOf (@smoothCurve_bc) := @smoothCurve_bc
lemma arcOrder_bcArc (i:K →+* F) (x:X.Arc):
  (X.bc i).arcOrder (X.bcArc i x)=X.arcOrder x:=by
 obtain ⟨c,q,hc,hq⟩:=X.exists_ga_chart x
 obtain ⟨a,rfl⟩:=(c.contains_iff_range _).mp hc
 have:=prop_bc (@Etale) c.hom inferInstance i
 have:=prop_bc (@Etale) q hq i
 rw [← c.hom.app_bcArc,(c.hom.bc i).arcOrder_app,c.hom.arcOrder_app,
  ← (q.bc i).arcOrder_app, ← q.arcOrder_app,q.app_bcArc]
 change (GS.space (GS.Ga F)).arcOrder (PowerSeries.map i _)=_
 rw [arcOrder_ga,arcOrder_ga, ← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff, ← map_C, ← map_sub,
  powerSeries_order_map]
def Param.baseChange {x:X.pts K} (p:X.Param x) (i:K →+* F):
  (X.bc i).Param (X.bcPoint i x):=
 RegularArc.param (c:=X.bcArc i p.arc)
  ((arcOrder_eq_one _).mp (by rw [arcOrder_bcArc,p.arcOrder]))
  (by rw [center_bcArc,p.center])
variable [SmoothOfRelativeDimension 1 Y.scheme.hom] [SmoothOfRelativeDimension 1 Z.scheme.hom]
namespace NatHom
end NatHom
end Sch
namespace LineBundle
open Sch
variable {L:LineBundle X} {x:X.pts K}
lemma change_triangle {a:K⟦X⟧} (ha:HasSubst a):
  (changeVar ha).toRingHom.comp (algebraMap K K⟦X⟧)=algebraMap K K⟦X⟧:=
 RingHom.ext (changeVar ha).commutes
def substFrame {a:K⟦X⟧} (ha:HasSubst a) {c:X.Arc} (e:(L.fiber c).Frame):
  (L.fiber (X.substArc ha c)).Frame:=
 (L.map _ (change_triangle ha) rfl).frame e
lemma taylor_subst {a:K⟦X⟧} (ha:HasSubst a) (c:X.Arc) (e:(L.fiber c).Frame)
  (s:L.Section):
  L.taylor (X.substArc ha c) (substFrame ha e) s=changeVar ha (L.taylor c e s):=
 L.mapTotal_coord ⟨c,e⟩ _ (change_triangle ha) _
variable [SmoothOfRelativeDimension 1 X.scheme.hom]
 [SmoothOfRelativeDimension 1 Y.scheme.hom]
lemma Section.order_param_smooth (s:L.Section) (p:X.Param x)
  (e:(L.fiber p.arc).Frame):
  s.order x=(L.taylor p.arc e s).order:=by
 refine le_antisymm (s.order_le p.arc p.center e) ?_
 apply le_order
 intro c hc d
 obtain ⟨a,ha,rfl⟩:=(p.solve c hc).exists
 rw [order_taylor_eq _ d (substFrame ha e),taylor_subst,order_changeVar]
 exact le_mul_of_one_le_right bot_le (order_pos_substVar ha)
noncomputable local instance projection1899L174p1:BsdAux.TypeOf (@Sch.smoothCurve_bc) := @Sch.smoothCurve_bc
lemma Section.order_bc_smooth (s:L.Section) (i:K →+* F) (x:X.pts K):
  (s.bc i).order (X.bcPoint i x)=s.order x:=by
 obtain ⟨p⟩:=X.nonempty_param x
 let e:(L.fiber p.arc).Frame:=Classical.ofNonempty
 rw [Section.order_param_smooth _ (p.baseChange i) (bcFrame i e),s.order_param_smooth p e]
 change ((L.bc i).taylor (X.bcArc i p.arc) _ _).order=_
 rw [taylor_bc,powerSeries_order_map]
end LineBundle
namespace Sch
variable {A:Type} [CommRing A] [IsLocalRing A] {f:K →+* A}
private lemma etale_generator (q:X ⟶ (GS.space (GS.Ga K))) [Etale q.scheme.left]
  (z:X.pt f) [Mono (X.probe z)] (r:A →+* K) [IsLocalHom r]
  (e:r.comp f=RingHom.id K):
  Ideal.span {(q.app f z:A)-f (r (q.app f z))}=IsLocalRing.maximalIdeal A:=by
 let ρ:=f.comp r
 have ef:ρ.comp f=f:=by rw [RingHom.comp_assoc,e,RingHom.comp_id]
 let t:A:=q.app f z-ρ (q.app f z)
 have et:r t=0:=by
  rw [map_sub,show r (ρ _)=_ from DFunLike.congr_fun e _,RingHom.id_apply,sub_self]
 have rk (x:A):x∈IsLocalRing.maximalIdeal A ↔ r x=0:=by
  change (¬ IsUnit x) ↔ _
  rw [← isUnit_map_iff r,isUnit_iff_ne_zero,not_ne_iff]
 apply le_antisymm
 · rw [Ideal.span_le,Set.singleton_subset_iff]
   exact (rk _).mpr et
 let I:=Ideal.span {t}
 let π:=Ideal.Quotient.mk I
 let z':=X.map ρ ef z
 obtain ⟨U,hU⟩:=P4.Slicing.Control.exists_eq_open q (prodFst X X) (prodSnd X X)
 have huz:U.contains (a:=f) (z,z'):=by
  apply (U.contains_map_local_iff _ r e).mp
  have er:r.comp ρ=r:=by
   rw [← RingHom.comp_assoc,e,RingHom.id_comp]
  have he:X.map r e z=X.map r e z':=by
   unfold z'
   rw [X.map_map]
   exact X.map_congr er.symm _
  exact (hU _ (congrArg _ he)).mpr he
 have hp:q.app _ (X.map π rfl z)=q.app _ (X.map π rfl z'):=by
  unfold z'
  rw [q.naturality,q.naturality,q.naturality]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
 have hz:X.map π rfl z=X.map π rfl z':=
  (hU _ hp).mp (U.contains_map huz π rfl)
 unfold z' at hz
 rw [X.map_map] at hz
 have hz':=congrArg (X.probe ·) hz
 rw [probe_map,probe_map,cancel_mono] at hz'
 have hπ:=spMap_injective hz'
 intro x hx
 change x∈I
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 change π x=_
 rw [hπ,RingHom.comp_apply,RingHom.comp_apply,(rk x).mp hx,map_zero,map_zero]
lemma exists_arc_generator [SmoothOfRelativeDimension 1 X.scheme.hom]
  (z:X.pt f) [hz:Mono (X.probe z)] (α:A →+* K⟦X⟧) [IsLocalHom α]
  (e:α.comp f=algebraMap K K⟦X⟧) (hr:X.RegularArc (X.map α e z)):
  ∃ t:A,Ideal.span {t}=IsLocalRing.maximalIdeal A∧(α t).order=1:=by
 obtain ⟨c,q,hc,hq⟩:=X.exists_ga_chart z
 obtain ⟨x,rfl⟩:=(c.contains_iff_range _).mp hc
 rw [probe_app] at hz
 have:Mono ((spec c.a).probe x):=mono_of_mono _ c.hom.scheme.left
 let r:=constantCoeff.comp α
 have er:r.comp f=RingHom.id K:=by
  rw [RingHom.comp_assoc,e]
  exact RingHom.ext constantCoeff_C
 have:IsLocalHom (constantCoeff (R:=K)):=
  ⟨fun _ => isUnit_iff_constantCoeff.mpr⟩
 refine ⟨_,etale_generator q x r er, ?_⟩
 rw [map_sub]
 have eq : ∀ y,α (f y)=C y:=fun y => DFunLike.congr_fun e y
 rw [eq]
 change (α (q.app f x)-C (constantCoeff (α (q.app f x)))).order=_
 rw [← arcOrder_ga,arcOrder_ga_eq_one]
 change (GS.space (GS.Ga K)).RegularArc ((GS.space (GS.Ga K)).map α e (q.app f x))
 rw [← q.naturality,q.regularArc_iff, ← c.hom.regularArc_iff]
 rw [← c.hom.naturality] at hr
 exact hr
end Sch
end BSD.Common
namespace BSD.Common
namespace Sch
variable {K:Type} [Field K]
variable {X Y:Sch K}
lemma smooth_dim_curve (X:Sch K) [h:X.IsCurve]:
  SmoothOfRelativeDimension 1 X.scheme.hom:=by
 obtain ⟨m,hm,_⟩:=h.exists_model
 haveI:MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} 1):=
  @MorphismProperty.IsStableUnderBaseChange.respectsIso Scheme.{0} _ _
   (smoothOfRelativeDimension_isStableUnderBaseChange.{0} 1)
 exact (prop_model_iff (@SmoothOfRelativeDimension 1) m X.model).mp hm
end Sch
end BSD.Common
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Filter BSD.Common
namespace BSD.Common
namespace Sch
open Order Topology
lemma strictMono_of_locallyQuasiFinite {X Y:Scheme} (f:X ⟶ Y)
  [LocallyQuasiFinite f]:StrictMono f:=by
 intro x y h
 have hs:y ⤳ x:=h.le
 rw [lt_iff_le_not_ge]
 refine ⟨hs.map f.continuous,fun he => ?_⟩
 have e:=((hs.map f.continuous).antisymm he).symm.eq
 let D:=f ⁻¹' {f y}
 have:DiscreteTopology D:=(f.isDiscrete_preimage_singleton _).to_subtype
 have h':(⟨y,rfl⟩:D) ⤳ ⟨x,e⟩:=IsInducing.subtypeVal.specializes_iff.mp hs
 exact h.ne (congrArg Subtype.val h'.eq.symm)
variable {K:Type} [Field K]
lemma coheight_affineSpace_le (n:ℕ) (x:(affineSpace K (Fin n)).scheme.left):
  coheight x≤n:=by
 let α:=(affineSpace K (Fin n)).probe (AffineSpace.generic K (Fin n))
 obtain ⟨y,rfl⟩:=α.surjective x
 rw [coheight_eq_of_isOpenImmersion, ← idealHeight_eq_coheight]
 have h:=Ideal.height_le_ringKrullDim_of_ne_top y.isPrime.ne_top
 change _≤ringKrullDim (MvPolynomial (Fin n) K) at h
 rw [MvPolynomial.ringKrullDim_of_isNoetherianRing] at h
 apply WithBot.coe_le_coe.mp
 simpa [ringKrullDim_eq_zero_of_field] using h
lemma locallyQuasiFinite_of_etale {X Y:Scheme} (f:X ⟶ Y) [Etale f]:
  LocallyQuasiFinite f where
 quasiFinite_appLE:=by
  intro U hU V hV e
  suffices ∀ {A B:Type _} [CommRing A] [CommRing B] (g:A →+* B),
    g.Etale → g.QuasiFinite from
   this _ (HasRingHomProperty.appLE (@Etale) f inferInstance ⟨U,hU⟩ ⟨V,hV⟩ e)
  intro A B _ _ g hg
  let:=g.toAlgebra
  have:Algebra.Etale A B:=RingHom.etale_algebraMap.mp hg
  exact (RingHom.quasiFinite_algebraMap (R:=A) (S:=B)).mpr inferInstance
noncomputable local instance projection1900L66p1:BsdAux.TypeOf (@locallyQuasiFinite_of_etale) := @locallyQuasiFinite_of_etale
lemma coheight_le_smooth (X:Sch K) (n:ℕ)
  [SmoothOfRelativeDimension n X.scheme.hom] (p:X.scheme.left):
  coheight p≤n:=by
 obtain ⟨F,_,i,x,rfl⟩:=exists_support_field p
 obtain ⟨c,v,hc,hv⟩:=X.exists_etale_chart_dim n x
 obtain ⟨y,rfl⟩:=(c.contains_iff_range _).mp hc
 rw [support_app,coheight_eq_of_isOpenImmersion]
 exact (coheight_le_coheight_apply_of_strictMono _ (strictMono_of_locallyQuasiFinite
  (c.toAffine v).scheme.left) _).trans (coheight_affineSpace_le ..)
variable {X:Sch K} [SmoothOfRelativeDimension 1 X.scheme.hom]
  [IrreducibleSpace X.scheme.left]
lemma coheight_eq_one {p:X.scheme.left} (hp:p≠genericPoint X.scheme.left):
  coheight p=1:=by
 have hlt:p<genericPoint X.scheme.left:=by
  have s:=genericPoint_specializes p
  exact lt_iff_le_not_ge.mpr ⟨s,fun t => hp (s.antisymm t).eq.symm⟩
 have:0<coheight p:=
  lt_of_le_of_lt bot_le (coheight_strictAnti hlt
   ((X.coheight_le_smooth 1 _).trans_lt (by decide)))
 exact le_antisymm (X.coheight_le_smooth 1 p) (Order.one_le_iff_ne_zero.mpr this.ne')
lemma closed_of_ne_generic {p:X.scheme.left} (hp:p≠genericPoint X.scheme.left):
  IsClosed ({p}:Set X.scheme.left):=by
 rw [← closure_subset_iff_isClosed]
 intro q hq
 have s:p ⤳ q:=specializes_iff_mem_closure.mpr hq
 by_contra hne
 have hlt:q<p:=lt_iff_le_not_ge.mpr ⟨s,fun t => hne (s.antisymm t).eq.symm⟩
 exact (coheight_strictAnti hlt (by rw [coheight_eq_one hp]; decide)).not_ge
  ((X.coheight_le_smooth 1 q).trans (le_of_eq (coheight_eq_one hp).symm))
open TopologicalSpace in
lemma finite_of_closed [QuasiCompact X.scheme.hom]
  {S:Set X.scheme.left} (h:IsClosed S) (hne:S≠Set.univ):
  S.Finite:=by
 have:Smooth X.scheme.hom:=SmoothOfRelativeDimension.smooth 1 _
 have:=LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
 have:CompactSpace X.scheme.left:=QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
 have:AlgebraicGeometry.IsNoetherian X.scheme.left:=⟨⟩
 obtain ⟨T,ht,hc,hi,rfl⟩:=NoetherianSpace.exists_finite_set_isClosed_irreducible h
 apply ht.sUnion
 intro s hs
 let p:=(hi s hs).genericPoint
 have e:closure {p}=s:=(hi s hs).isGenericPoint_genericPoint (hc s hs)
 have hp:p≠genericPoint X.scheme.left:=by
  intro he
  apply hne
  refine Set.eq_univ_iff_forall.mpr fun x => ⟨s,hs,?_⟩
  rw [← e,he]
  exact specializes_iff_mem_closure.mp (genericPoint_specializes x)
 rw [← e,(closed_of_ne_generic hp).closure_eq]
 exact Set.finite_singleton _
lemma proper_curve (X:Sch K) [h:X.IsCurve]:IsProper X.scheme.hom:=by
 obtain ⟨m,_,hm,_⟩:=h.exists_model
 exact (prop_model_iff (@IsProper) m X.model).mp hm
lemma geomIntegral_curve (X:Sch K) [h:X.IsCurve]:
  GeometricallyIntegral X.scheme.hom:=by
 obtain ⟨m,_,_,hm⟩:=h.exists_model
 haveI:MorphismProperty.RespectsIso (@GeometricallyIntegral.{0}):=
  @MorphismProperty.IsStableUnderBaseChange.respectsIso Scheme.{0} _
   (@GeometricallyIntegral) inferInstance
 exact (prop_model_iff (@GeometricallyIntegral) m X.model).mp hm
lemma integral_curve (X:Sch K) [X.IsCurve]:
  AlgebraicGeometry.IsIntegral X.scheme.left:=by
 have:=X.geomIntegral_curve
 exact GeometricallyIntegral.isIntegral_of_subsingleton X.scheme.hom
end Sch
end BSD.Common
end CurveBSD
end
end
