import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D084
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
namespace Production
variable (P:Production) {R S:P.Shape} (x:P.Ore R) (y:P.Ore S)
set_option synthInstance.maxSize 2048 in
lemma prod_ent {A:Type} (f:R.Label→ S.Label→ A):
  (P.floor (x.prod y)).ent (fun a=>
   f (fun i=> (P.call (x.prod y) a i).1) (fun i=> (P.call (x.prod y) a i).2))=
   ((P.floor x).prod (P.floor y)).ent (fun a=> f (P.call x a.1) (P.call y a.2)):=by
 let e:(P.floor (x.prod y)).Ω≃ (P.floor x).Ω× (P.floor y).Ω:=
  Equiv.sumPiEquivProdPi
   (fun i=> ((P.floor (x.prod y)).desk i).1)
 have:Flow.Laws P.script.P.flow:=DeskTheory.Proof.Kit.flow_laws P.script.kit
 exact Flow.Laws.reindex (P.floor (x.prod y)) ((P.floor x).prod (P.floor y))
  (.refl _) e (by intro i;cases i<;> rfl) (by intro i;cases i<;> intro<;> rfl)
  none 0 (.exact 1 (fun a=> f (P.call x a.1) (P.call y a.2)))
end Production
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
namespace Truss
structure Script (T:Truss K α) (n:ℕ) where
 M:Mesh
 o:T.I→ Pick n
 t:ℝ
variable {T:Truss K α}
abbrev Leaf (r:T.R) (n:ℕ):=Fin n→ Quotient (T.rel r)
abbrev Leaves (T:Truss K α) (n:ℕ):= ∀ r:T.R,Leaf r n
def tag (T:Truss K α) (a:Fin n→ α):T.Leaves n:=
 fun r=> T.label r∘ a
lemma Separates.inject (h:T.Separates):Function.Injective (T.tag (n:=n)):=
 fun _ _ e=> funext fun i=> h _ _ (fun r=> congrFun (congrFun e r) i)
namespace Script
variable (s:Script T n)
def gap (i):=s.M.span (T.band i) (T.read i)
def plus (i):=cutP (s.gap i) (s.o i)
def minus (i):=cutM (s.gap i) (s.o i)
abbrev P (i):=Batch n (s.plus i* s.t)
abbrev B (i):=Batch n (s.minus i* s.t)
abbrev Pages:= ∀ i,s.P i× s.B i
abbrev X:=T.Leaves n× s.Pages
def layout:Layout T.Leg s.X:=
 (Layout.pi (fun r=> Layout.atom (.inl r) _)).prod
  (Layout.pi fun i=> pair (.inr (.inl i)) (.inr (.inr i)))
def rent (p:T.Pos S):ℝ:= ∑ i,debit s.M s.t (unit p i) (s.o i)
lemma rent_eq (p:T.Pos S):
  s.rent p= ∑ i,(p.plus i- p.minus i)*
   drift s.t (T.band i) (s.gap i) (s.o i):=by
 simp [rent,debit]
 rfl
lemma rent_magnify (p:T.Pos S) (r:ℝ):
 s.rent (magnify p r)= r* s.rent p:=by simp [rent_eq,magnify,← mul_sub,mul_assoc,Finset.mul_sum]
def response (a:Fin n→ α) (x:s.Pages):𝓞 K:=
 ∏ i,brick (T.read i∘ a) (x i).1 (x i).2
def signal (x:s.X) (a:Fin n→ α):𝓞 K:=
 if T.tag a= x.1 then s.response a x.2 else 0
def entry (x:s.X):𝓞 K:= ∑ᶠ a,s.signal x a
def tensor (x:s.X):K:=s.entry x
variable [Finite α]
lemma at_tag (h:T.Separates) (a:Fin n→ α) (x:s.Pages):
  s.entry (T.tag a,x)= s.response a x:=by
 let:=Fintype.ofFinite α
 simp [entry,finsum_eq_sum_of_fintype,signal,h.inject.eq_iff]
lemma entry_cases (h:T.Separates) (x:s.X):
   s.entry x= 0∨ ∃ a,s.entry x= s.response a x.2:=by
 obtain ⟨y,x⟩:=x
 by_cases he: ∃ a,T.tag a= y
 · obtain ⟨a,rfl⟩:=he
   exact .inr ⟨a,s.at_tag h a _⟩
 push Not at he
 left;simp [entry,signal,he]
variable [Nonempty α]
lemma tensor_ne (h:T.Separates):s.tensor≠ 0:=by
 obtain ⟨a⟩:Nonempty (Fin n→ α):=inferInstance
 have e:s.entry (T.tag a,0)= 1:=by simp [s.at_tag h,response]
 intro g
 simpa [tensor,e] using congrFun g (T.tag a,0)
def round (h:T.Separates):PF.Round T.Leg K where
 X:=s.X
 lay:=s.layout
 tensor:=s.tensor
 nonzero:=s.tensor_ne h
 integral x:=(s.entry x).property
def act (m:Market S.Site L) (σ:K →+* L) (p:T.Pos S):Ledger m (Fin n→ α):=
 (∑ r,repeatBy (Fin n) (stamp m (p.point r) (T.label r)))+
 ∑ i,packet m σ s.M s.t (unit p i) (s.o i)
abbrev extend (σ:K →+* L):𝓞 K →+* L:=σ.comp (algebraMap _ _)
lemma act_post (m:Market S.Site L) (σ:K →+* L) (p:T.Pos S):
  s.act m σ p= post m (s.layout.map (seat p)) (fun x a=> extend σ (s.signal x a))+
   coin (-s.rent p):=by
 simp only [act,repeatBy_stamp]
 simp only [stamp_eq,labels_sum]
 simp only [labels,packet,unit_plus,unit_minus,
  Finset.sum_add_distrib,← map_sum,Finset.sum_neg_distrib,wave]
 rw [post_sum,← add_assoc,post_add]
 simp only [layout,pair,Layout.map_prod,Layout.map_pi,Layout.map_atom,seat,Sum.elim_inl,
  Sum.elim_inr,Function.comp_apply]
 congr 2
 ext x a
 simp only [Pi.mul_apply,Finset.prod_apply,ite_mul,one_mul,zero_mul,signal,response,
  apply_ite (extend σ),map_zero,map_prod,map_brick]
 congr! 3
lemma cost_act (h:T.Separates) (m:Market S.Site L) (σ:K →+* L) (p:T.Pos S):
  cost (s.act m σ p)= ↑(m.q.real (s.layout.map (seat p)) (σ∘ s.tensor)- s.rent p):=by
 have ht:σ∘ s.tensor≠ 0:=fun e=>
  s.tensor_ne h (funext (fun x=> σ.injective (by simpa using congrFun e x)))
 let:=Fintype.ofFinite α
 have eq:(fun x=> ∑ a,extend σ (s.signal x a))= σ∘ s.tensor:=by
  funext x
  rw [← map_sum]
  simp only [tensor,Function.comp_apply,entry,finsum_eq_sum_of_fintype]
  rfl
 rw [act_post,cost_coin,cost_post,eq,m.q.val_eq_real _ ht,embedBot_coe,← EReal.coe_add,sub_eq_add_neg]
end Script
end Truss
lemma sum_range {I X Y:Type*} [Fintype I] [AddCommMonoid Y]
   (f:I→ X→ Y):
   (∑ i,Set.range (f i))= Set.range (fun x:I→ X=> ∑ i,f i (x i)):=by
 ext
 rw [Set.mem_finsetSum]
 constructor
 · rintro ⟨g,h,rfl⟩
   choose x hx using fun i=> h (Finset.mem_univ i)
   exact ⟨x,Finset.sum_congr rfl (fun _ _=> hx _)⟩
 · rintro ⟨x,rfl⟩
   exact ⟨_,fun _=> Set.mem_range_self _,rfl⟩
lemma singleton_range {X Y:Type*} [Add Y] (y:Y) (f:X→ Y):
  {y}+ Set.range f= Set.range (fun x=> y+ f x):=by
 rw [Set.singleton_add,← Set.range_comp]
 rfl
namespace Truss
variable [Finite α] [Nonempty α] {T:Truss K α}
lemma acts (m:Market S.Site L) (σ:K →+* L) (p:T.Pos S) (M:Mesh) (n:ℕ) (t:ℝ):
  boxes m σ M n t (showAt p)=
   Set.range (fun o:T.I→ Pick n=> (Script.mk M o t).act m σ p):=by
 rw [showAt,map_add,map_sum,map_sum]
 simp only [boxes_record,boxes_sensor,Set.finsetSum_singleton,sum_range,singleton_range]
 rfl
lemma Script.act_mem (s:Script T n) (m:Market S.Site L) (σ:K →+* L) (p:T.Pos S):
  s.act m σ p∈ boxes m σ s.M n s.t (showAt p):=by
 rw [acts];exact ⟨s.o,rfl⟩
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip Momentum MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private def ridge (o:E) (s:Finset E) (k:E):=
 ⨆ x:s,⟪(x:E)-o,k⟫
variable {o:E} {s:Finset E}
private lemma ridge_le (ho:o∈ s) (k:E) (r:ℝ):
  ridge o s k≤ r↔ ∀ x∈ s,⟪x-o,k⟫ ≤ r:=by
 let:Nonempty s:=⟨⟨_,ho⟩⟩
 simp [ridge,ciSup_le_iff (Set.finite_range _).bddAbove]
private lemma ridge_nn (ho:o∈ s) (k:E):0≤ ridge o s k:=by
 simpa using (ridge_le ho k _).mp le_rfl o ho
private lemma ridge_smul (ho:o∈ s) (k:E) {a:ℝ} (ha:0< a):
  ridge o s (a• k)= a* ridge o s k:=by
 apply eq_of_forall_ge_iff
 intro r
 rw [ridge_le ho,← le_div_iff₀' ha,ridge_le ho]
 simp_rw [real_inner_smul_right,le_div_iff₀' ha]
private def cap (x:ℝ):ℝ:=max (x-1) 0- max (x-2) 0
private lemma cap_small (x:ℝ): |cap x| ≤ 1:=by
 rw [cap,abs_le]
 constructor<;> grind
private lemma cap_nonneg (x:ℝ):0≤ cap x:=
 sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
private def row0 (o:E):Pair E:=⟨o,0⟩
private def probes (s:Finset E) (a:ℝ):Finset (Pair E):=
 s.image (fun x=> ⟨x,-a⟩)
private lemma probes_gain (ho:o∈ s) (a:ℝ) (k:E):
  gain (row0 o) (probes s a) k= max (ridge o s k-a) 0:=by
 apply eq_of_forall_ge_iff
 intro r
 rw [gain_le_iff,max_le_iff,and_comm,sub_le_iff_le_add,ridge_le ho]
 simp [row0,probes,← sub_eq_add_neg]
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma probes_good (o:E) (s:Finset E) {a:ℝ} (ha:0< a):
 Good (row0 o) (probes s a):=by simp [Good,row0,probes,ha]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] in
private lemma ridge_meas (o:E) (s:Finset E):Measurable (ridge o s):=by
 unfold ridge
 fun_prop
private lemma ridge_integrable (ho:o∈ s):
  Integrable (ridge o s) (stdGaussian E):=by
 obtain ⟨C,hC⟩:=(Set.finite_range (fun x:s=> ‖(x:E)-o‖)).bddAbove
 refine (IsGaussian.integrable_id.norm.const_mul C).mono'
  (ridge_meas o s).aestronglyMeasurable (.of_forall fun k=> ?_)
 rw [Real.norm_of_nonneg (ridge_nn ho k),ridge_le ho]
 intro x hx
 exact (real_inner_le_norm _ _).trans
  (mul_le_mul_of_nonneg_right (hC ⟨⟨x,hx⟩,rfl⟩) (norm_nonneg _))
private lemma ridge_gwidth (ho:o∈ s):
  Real.sqrt (2* Real.pi)* (∫ k,ridge o s k ∂stdGaussian E)= gwidth s:=by
 have e k:(⨆ x:s,⟪(x:E),k⟫)= ridge o s k+ ⟪o,k⟫ :=by
  let:Nonempty s:=⟨⟨_,ho⟩⟩
  apply eq_of_forall_ge_iff
  intro r
  rw [ciSup_le_iff (Set.finite_range _).bddAbove,← le_sub_iff_add_le,ridge_le ho]
  simp [inner_sub_left]
 have hi:Integrable (fun x=> x) (stdGaussian E):=IsGaussian.integrable_id
 unfold gwidth
 simp_rw [e]
 rw [integral_add (ridge_integrable ho) (hi.const_inner o),integral_inner hi o,
  integral_id_stdGaussian,inner_zero_right,add_zero]
open Set
private lemma ridge_tail (ho:o∈ s) {a:ℝ} (ha:0< a):
  Λ E {k | a< ridge o s k}= ENNReal.ofReal (gwidth s/ a):=by
 have hm:=measurableSet_lt (measurable_const (a:=a)) (ridge_meas o s)
 have hn:{k | a< ridge o s k}⊆ {(0:E)}ᶜ:=by
  rintro k hk (e:k= 0)
  subst k
  exact ha.not_ge ((show a< ridge o s 0 from hk).le.trans
   ((ridge_le ho _ _).mpr (by simp)))
 rw [Λ,Measure.restrict_apply hm,Set.inter_eq_self_of_subset_left hn,
  Measure.map_apply (by unfold scaleInv;fun_prop) hm,
  Measure.prod_apply (hm.preimage (by unfold scaleInv;fun_prop))]
 have eq:gwidth s/ a= ∫ k,scaleInv a* ridge o s k ∂stdGaussian E:=by
  rw [← ridge_gwidth ho,integral_const_mul]
  unfold scaleInv
  ring
 rw [eq,ofReal_integral_eq_lintegral_ofReal
  ((ridge_integrable ho).const_mul _)
  (.of_forall fun k=> mul_nonneg (scaleInv_pos ha).le (ridge_nn ho _))]
 apply lintegral_congr_ae
 refine .of_forall (fun k=> ?_)
 beta_reduce
 rw [Measure.restrict_apply ((hm.preimage (by unfold scaleInv;fun_prop)).preimage (by fun_prop))]
 have interval:volume (Ioo (0:ℝ) (scaleInv a* ridge o s k))= _:=
  (Real.volume_Ioo).trans (congrArg ENNReal.ofReal (sub_zero _))
 rw [← interval]
 congr 1
 ext r
 change (a< ridge o s (scaleInv r• k)∧ 0< r)↔ 0< r∧ r< scaleInv a* ridge o s k
 rw [and_comm]
 refine and_congr_right fun hr=> ?_
 rw [ridge_smul ho k (scaleInv_pos hr)]
 unfold scaleInv
 field_simp
private lemma integral_cap (ho:o∈ s)
   (hi:Integrable (fun k=> cap (ridge o s k)) (Λ E)):
   (∫ k,cap (ridge o s k) ∂Λ E)= gwidth s* Real.log 2:=by
 have hg:0≤ gwidth s:=by
   rw [← ridge_gwidth ho]
   exact mul_nonneg (by positivity) (integral_nonneg (ridge_nn ho))
 rw [hi.integral_eq_integral_meas_lt (.of_forall fun _=> cap_nonneg _),
   setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
     (show Ioo (0:ℝ) 1⊆ Ioi 0 from Ioo_subset_Ioi_self) ?_]
 · trans ∫ x in Ioo (0:ℝ) 1,gwidth s* (1/(1+x))
   · apply setIntegral_congr_fun measurableSet_Ioo
     intro x hx
     have e:{k | x< cap (ridge o s k)}= {k | 1+x< ridge o s k}:=by
       obtain ⟨a,b⟩:=hx
       ext k
       simp only [mem_ofPred_eq,cap]
       grind
     have hp:0< 1+x:=add_pos zero_lt_one hx.1
     simp only [measureReal_def,e,ridge_tail ho hp,ENNReal.toReal_ofReal (div_nonneg hg hp.le)]
     ring
   · rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,
       ← intervalIntegral.integral_of_le zero_le_one,
       intervalIntegral.integral_comp_add_left (fun x:ℝ=> 1/x) 1,
       integral_one_div]
     · norm_num
     · norm_num [uIcc]
 · intro x hx
   have hx' :1≤ x:=le_of_not_gt (fun h=> hx.2 ⟨hx.1,h⟩)
   have e:{k | x< cap (ridge o s k)}= ∅ :=
     eq_empty_iff_forall_notMem.mpr fun _=> not_lt.mpr (((le_abs_self _).trans (cap_small _)).trans hx')
   rw [e];simp
variable {ι:Type*} {K S:Type} [Field K]
lemma Air.width_of_doubling (hd:Doubling S K) (A:Air ι E K S)
  (s:Finset E) (hs:s.Nonempty):
  Tendsto (fun i=> A.width i (s.image (A.site i))) A.u (𝓝 (gwidth s)):=by
 obtain ⟨o,ho⟩:=hs
 let w i:=A.width i (s.image (A.site i))
 let f a i T:=thermal (A.price i) (A.site i) T (row0 o) (probes s a)
 have hf a (ha:0< a):A.Echo (f a) w (fun k=> max (ridge o s k- a) 0):=by
  have he:sites (row0 o) (probes s a)= s:=by
   simp [sites,row0,probes,Finset.image_image,Function.comp_def,ho]
  simpa only [w,he,show gain (row0 o) (probes s a)= _ from funext (probes_gain ho a)]
   using A.echo hd (probes_good o s ha)
 have hh:A.Echo (f 1- f 2) (w-w) (fun k=> cap (ridge o s k)):=
  (hf _ zero_lt_one).sub (hf _ zero_lt_two)
 have hb:=fun k=> cap_small (ridge o s k)
 have hi:=(hh.defect_bound hb 1 zero_lt_one).1
 have hl:Real.log 2≠ 0:=(Real.log_pos one_lt_two).ne'
 suffices h:Tendsto (fun i=> w i* Real.log 2) A.u (𝓝 (gwidth s* Real.log 2)) by
  simpa only [mul_div_cancel_right₀ _ hl] using h.div_const (Real.log 2)
 obtain ⟨c,hc⟩:=(hf _ zero_lt_two).doubles
 rw [← integral_cap ho hi]
 apply hh.pin ⟨_,hb⟩ c
 intro T hT
 refine .of_forall fun i=> ?_
 have e:f 1 i T= f 2 i (2*T):=by
  have e:(-1:ℝ)/T= (-2)/(2*T):=by field_simp
  simp [f,thermal,probes,row0,Finset.image_image,Function.comp_def,billPair,e]
 change |f 1 i T- _- _| ≤ _
 rw [e]
 exact hc i T hT
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
lemma drift_affine (t:ℝ) (b:Band) (m:ℝ) (o:Pick n):
  drift t b m o= units o* Real.log t+ drift 1 b m o:=by
 simp [drift]
 ring
lemma batch_drift (b:Band) {m d} (hd:0≤ d) (o:Pick n)
   (he:o= none→ d= 0):
   ∃ C,∀ t,1≤ t→ mass (Batch n (d*t))≤ C+ drift t b m o:=by
 cases o
 · rw [he rfl]
   exact ⟨0,fun t _=> by simp [mass,drift,tick,cutP,cutM,units]⟩
 rename_i j
 refine ⟨n* Real.log (d+1)- drift 1 b m (some j),fun t ht=> (mass_batch hd ht).trans ?_⟩
 rw [drift_affine t]
 simp only [units,Option.elim]
 linarith
lemma mass_layout {J X:Type} [Fintype J] [Finite X] [Nonempty X] (L:Layout J X):
  mass X≤ ∑ j,mass (L.Leg j):=by
 rw [← mass_pi]
 exact mass_inj ⟨fun x j=> L.coord j x,fun _ _ e=> L.separate (fun j=>
  (L.coord_eq_iff ..).mp (congrFun e j))⟩
namespace Truss
instance [Nonempty α] {T:Truss K α} (s:Script T n):Nonempty s.X:=
 ⟨T.tag (Classical.arbitrary _),0⟩
structure Election (T:Truss K α) (n:ℕ) where
 M:Mesh
 o:T.I→ Pick n
namespace Election
variable {T:Truss K α} (e:Election T n)
def script (t:ℝ):Script T n:=⟨e.M,e.o,t⟩
def gap (i):=e.M.span (T.band i) (T.read i)
def grade (t:ℝ):T.Leg→ ℝ:=
 Sum.elim (fun _=> 0) (fun i=>
  let j:=Sum.elim id id i
  drift t (T.band j) (e.gap j) (e.o j))
lemma grade_affine (d:T.Leg): ∃ k,∀ t,e.grade t d= k* Real.log t+ e.grade 1 d:=by
 cases d
 · exact ⟨0,by simp [grade]⟩
 · exact ⟨_,fun t=> drift_affine ..⟩
variable [Finite α] [Nonempty α]
lemma leg_record (t:ℝ) (r:T.R):
  mass ((e.script t).layout.Leg (.inl r))≤ mass (Leaf r n):=
 Geo.leg_vol_le _ _ (fun x=> x.1 r) (by simp [Script.layout,pair])
lemma leg_grade (d:T.Leg):
   ∃ C,∀ t,1≤ t→ mass ((e.script t).layout.Leg d)≤ C+ e.grade t d:=by
 rcases d with r | i | i
 · exact ⟨_,fun _ _=> by rw [show e.grade _ _= 0 from rfl,add_zero];exact e.leg_record ..⟩
 · obtain ⟨C,hC⟩:=batch_drift (m:=e.gap i) (T.band i)
    (cutP_nn (e.M.span_pos (T.band i) (T.read i)).le (e.o i)) (e.o i)
    (by intro h;rw [h];rfl)
   exact ⟨C,fun t ht=> le_trans (Geo.leg_vol_le _ _ (fun x=> (x.2 i).1)
    (by simp [Script.layout,pair])) (hC t ht)⟩
 · obtain ⟨C,hC⟩:=batch_drift (m:=e.gap i) (T.band i)
    (cutM_nn (e.M.span_pos (T.band i) (T.read i)).le (e.o i)) (e.o i)
    (by intro h;rw [h];rfl)
   exact ⟨C,fun t ht=> le_trans (Geo.leg_vol_le _ _ (fun x=> (x.2 i).2)
    (by simp [Script.layout,pair])) (hC t ht)⟩
lemma format: ∃ C,∀ᶠ t:ℕ in atTop,
  mass (e.script t).X≤ C* Real.log t:=by
 choose k hk using e.grade_affine
 choose C hC using e.leg_grade
 refine ⟨∑ d,(k d+ |C d+ e.grade 1 d|),?_⟩
 filter_upwards [eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
  (eventually_ge_atTop 1)] with t ht hh
 change 1≤ Real.log (t:ℝ) at hh
 refine (mass_layout (e.script t).layout).trans ?_
 rw [Finset.sum_mul]
 refine Finset.sum_le_sum (fun d _=> (hC d _ (by exact_mod_cast ht)).trans ?_)
 rw [hk d,add_mul,add_left_comm]
 exact add_le_add le_rfl ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hh))
end Election
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis Jet
open scoped Classical
variable {S K X:Type} {W:Finset S→ ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v) (σ:X→ S)
private lemma shifted {t:ℝ} (ht:0< t) {r:Pair X} {F} (h:Good r F) (c:ℝ):
   thin P (σ r.site) (fun p:F=> σ p.val.site)
    ((r.score-c)/t) (fun p=> (p.val.score-c)/t)
    = (thermal P σ t r F:EReal):=by
 rw [coe_thermal _ h _ ht]
 rw [← model_adjust _ _ _ (-(c/t)),Finset.image_image,
   model_index _ _ _ (fun p:F=> adjust (-(c/t)) (billPair σ t p)) (by intro;simp)]
 unfold thin Device.bill Device.price
 apply P.sector_equiv (.prodComm ..)
 · exact (fun _ _ _ h=> ⟨h.2,h.1⟩)
 · rintro ⟨e,d⟩
   change (∏ i,Polynomial.X^ d i).coeff e= if ∑ i,d i= e then 1 else 0
   rw [Finset.prod_pow_eq_pow_sum,Polynomial.coeff_X_pow]
   exact if_congr eq_comm rfl rfl
 · rintro ⟨e,d⟩
   change-((r.score-c)/t)*e+ ∑ i:F,((i.val.score-c)/t)* d i=
    ∑ i:F,(i.val.score/t+ -(c/t))*d i- (r.score/t+ -(c/t))*e
   simp_rw [sub_div,sub_eq_add_neg]
   ring
theorem doubling (S K:Type) [Field K]:Doubling S K:=by
 intro X r F h
 obtain ⟨b,hb⟩:=((insert r F).finite_toSet.image Pair.score).bddBelow
 refine ⟨(max (∑ p:F,(p.val.score- b)) (∑ p:F,-(p.val.score-r.score)))/ 2,?_⟩
 intro W v P σ t ht
 let site:=fun p:F=> σ p.val.site
 let row:=σ r.site
 let d c:=(r.score- c)/ (2*t)
 let a c (p:F):=(p.val.score- c)/ (2*t)
 let fee:=W ((sites r F).image σ)* Real.log 2
 let f u:=thermal P σ u r F
 have ht' :=mul_pos zero_lt_two ht
 have e c:thin P row site (d c) (a c)= (f (2*t):EReal):=
   shifted P σ ht' h c
 have e' c:thick P row site (d c) (a c)= (↑(f t+ fee):EReal):=by
   have ht2 x:2* (x/ (2*t))= x/ t:=by ring
   have es:insert row (Finset.univ.image site)= (sites r F).image σ:=by
    ext
    simp [sites,row,site]
   rw [thick_eq,es,EReal.coe_add]
   unfold d a
   simp_rw [ht2]
   exact congrArg (· + (fee:EReal)) (shifted P σ ht h c)
 change |f (2*t)- f t- fee| ≤ _
 rw [show ∀ x:ℝ,x/2/t=x/(2*t) from fun _=> by ring,abs_le]
 constructor
 · have hh:=thick_le P row site (a r.score) (fun p=>
    div_nonpos_of_nonpos_of_nonneg
     (sub_nonpos.mpr ((h p.val p.property).elim (·.le) (fun h=> le_of_eq (congrArg _ h))))
     ht'.le)
   rw [← show d r.score= 0 by simp [d],e',e,← EReal.coe_add,EReal.coe_le_coe_iff] at hh
   unfold a at hh
   simp_rw [← neg_div,← Finset.sum_div] at hh
   exact (neg_le_neg (div_le_div_of_nonneg_right (le_max_right ..) ht'.le)).trans
    (show-((∑ p:F,-(p.val.score-r.score))/ (2*t))≤ _ by linarith)
 · have hn (p) (hp:p∈ insert r F):=div_nonneg (sub_nonneg.mpr (hb ⟨p,hp,rfl⟩)) ht'.le
   have hh:=thin_le P row site (d b) (a b) (hn _ (by simp))
    (fun p=> hn _ (Finset.mem_insert_of_mem p.property))
   rw [e',e,← EReal.coe_add,EReal.coe_le_coe_iff] at hh
   unfold a at hh
   rw [← Finset.sum_div] at hh
   exact le_trans (by linarith)
    (div_le_div_of_nonneg_right (le_max_left ..) ht'.le)
open MeasureTheory Filter Topology
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem Air.width_limit {ι:Type*} (A:Air ι E K S)
  (s:Finset E) (hs:s.Nonempty):
  Tendsto (fun i=> A.width i (s.image (A.site i))) A.u (𝓝 (gwidth s)):=
 A.width_of_doubling (doubling S K) s hs
theorem width_formula (σ:E→ S) (h: ∀ x y,P.d (σ x) (σ y)= dist x y)
  (s:Finset E) (hs:s.Nonempty):W (s.image σ)= gwidth s:=
 tendsto_nhds_unique tendsto_const_nhds ((Air.const P σ h).width_limit s hs)
end OAI.NumberTheory.RankCircuits.Bose
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
variable {S K A α:Type} [Field K] {v:AbsoluteValue K ℝ} {W:Finset S→ ℝ}
 (p:Price W v)
open Chip
private def rowAt (s:S):Pair S:=⟨s,0⟩
private def tagAt (s:S):Pair S:=⟨s,-1⟩
private def tags (F:Finset S):=F.image tagAt
private lemma tags_good (s:S) (F):Good (rowAt s) (tags F):=by
 intro u hu
 obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
 exact Or.inl (show (-1:ℝ)<0 by norm_num)
private lemma tags_est {s:S} {F} (hs:s∈ F):
  ∃ c:ℝ,∀ n:ℕ,|thermal p id (2^n) (rowAt s) (tags F)
   - W F* (n* Real.log 2)| ≤ c:=by
 obtain ⟨c,h⟩:=doubling S K _ _ (tags_good s F)
 have eq:sites (rowAt s) (tags F)= F:=by
  ext
  simp [sites,rowAt,tags,tagAt]
  rintro (rfl|g);exact hs
 refine ⟨2*c+ |thermal p id 1 (rowAt s) (tags F)|,fun n=> ?_⟩
 have hi:=(h p id).iter n 1 zero_lt_one
 simp only [mul_one,eq,Finset.image_id,div_one] at hi
 convert! (abs_add_le _ _).trans (add_le_add hi (le_refl |thermal p id 1 (rowAt s) (tags F)|)) using 2
 ring
private abbrev strip (P:Market S K) (F:Finset S) (α:Type):=
 ∑ i∈ F,stamp P i (@id α)
private lemma strip_read [IsAlgClosed K] [Finite α] [Nonempty α]
   {F G:Finset S} {s} (hs:s∈ F) (sub:F⊆ G)
   (T:ℝ) (hT:Nat.card α≤ T):
   strip (sectorMarket p) G α≤ strip (sectorMarket p) F α+
     coin (thermal p id T (rowAt s) (tags G)- thermal p id T (rowAt s) (tags F)
       + G.card):=by
 let:=Fintype.ofFinite α
 let P:=sectorMarket p
 let A:=strip P F α
 have hA:Stock A:=stock_sum fun _ _=> stock_stamp ..
 have t:0< T:=lt_of_lt_of_le (by exact_mod_cast Nat.card_pos) hT
 obtain ⟨x,hx⟩:=UnitCode.exists_code p.ultra α
 let b:=billPair (id:S→ S) T
 have hb:bank p (insert (b (rowAt s)) ((tags F).image b)) x≤ A:=by
   refine hA.bank_le ?_
   intro u hu
   have h:u.site∈ F∧ u.score≤ 0:=by
     simp only [Finset.mem_insert,tags,Finset.image_image,Finset.mem_image] at hu
     rcases hu with rfl|⟨i,hi,rfl⟩
     · exact ⟨hs,(zero_div _).le⟩
     · exact ⟨hi,div_nonpos_of_nonpos_of_nonneg (by norm_num [tagAt]) t.le⟩
   refine (stamp_port fun i _=>
     (add_nonpos) h.2 (Real.log_nonpos (v.nonneg _) (hx.small i))).trans ?_
   exact (stamp_mono _ (g:=id) fun _ _=> congrArg x).trans
     (Finset.single_le_sum (f:=fun i=> stamp P i (@id α)) (fun _ _=> (stock_stamp ..).pos) h.1)
 rw [map_add,← add_assoc]
 refine le_trans (b:=bank p ((tags G).image b) x+ coin (G.card:ℝ)) ?_ ?_
 · have raw: ∑ i∈ G,(stamp P i (@id α)+ coin (-1))≤ bank p ((tags G).image b) x:=by
     refine (stock_bank ..).gather (fun i hi=> ?_)
     have e:(b (tagAt i)).score= -1/T:=rfl
     rw [coin_move,neg_neg]
     refine (stamp_decode p hx (b (tagAt i)) (e.le.trans
       (div_nonpos_of_nonpos_of_nonneg (by norm_num) t.le))).trans ?_
     exact add_le_add
       (port_le_bank (Finset.mem_image_of_mem b (Finset.mem_image_of_mem tagAt hi)))
       (coin_mono (by rw [e];field_simp;linarith))
   simpa [strip,Finset.sum_add_distrib,← map_nsmul,nsmul_eq_mul,coin_move] using raw
 · refine add_le_add (le_trans ?_ (add_le_add hb le_rfl)) le_rfl
   apply bank_increment (coe_thermal p (tags_good s F) id t).symm
   rw [Finset.union_eq_right.mpr (Finset.image_subset_image (show tags F⊆ tags G from Finset.image_subset_image sub))]
   exact (coe_thermal p (tags_good s G) id t).symm
private lemma strip_bound [IsAlgClosed K]
  {F G:Finset S} (hs:F.Nonempty) (sub:F⊆ G):
  ∃ c:ℝ,∀ (α:Type) [Finite α] [Nonempty α],
    strip (sectorMarket p) G α≤ strip (sectorMarket p) F α+
     coin ((W G- W F)* Real.log (Nat.card α)+ c):=by
 obtain ⟨s,hs⟩:=hs
 obtain ⟨c,hc⟩:=tags_est p hs
 obtain ⟨d,hd⟩:=tags_est p (sub hs)
 refine ⟨c+d+W G* Real.log 2+ G.card,fun α _ _=> ?_⟩
 have h:=Nat.card_pos (α:=α)
 have k:=Real.log_pos (show (1:ℝ)<2 by norm_num)
 let v:=Real.log (Nat.card α)
 let n:= ⌈v/ Real.log 2⌉₊
 have lo:v≤ n* Real.log 2:=(div_le_iff₀ k).mp (Nat.le_ceil _)
 have hi: ↑n- 1< v/ Real.log 2:=
  sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one
    (div_nonneg (Real.log_nonneg (by exact_mod_cast h)) k.le))
 have ht:(Nat.card α:ℝ)≤ 2^n:=by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rwa [Real.log_pow]
 refine (strip_read p hs sub _ ht).trans (add_le_add le_rfl (coin_mono ?_))
 linarith only [mul_le_mul_of_nonneg_left lo (p.width_nonneg _ ⟨s,hs⟩),
  mul_le_mul_of_nonneg_left ((lt_div_iff₀ k).mp hi).le (p.width_nonneg _ ⟨s,sub hs⟩),
  abs_le.mp (hc n),abs_le.mp (hd n)]
private lemma amortize {x y:EReal} {c:ℝ}
  (h: ∀ n:ℕ,n• x≤ n• y+ c):x≤ y:=by
 by_contra! lt
 obtain ⟨a,ha1,ha2⟩:=EReal.exists_between_coe_real lt
 obtain ⟨b,hb1,hb2⟩:=EReal.exists_between_coe_real ha2
 obtain ⟨n,hn⟩:=exists_nat_gt (c/(b-a))
 rw [div_lt_iff₀ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb1))] at hn
 have h' :=(nsmul_le_nsmul_right hb2.le n).trans ((h n).trans
  (add_le_add_left (nsmul_le_nsmul_right ha1.le n) _))
 rw [← EReal.coe_nsmul,← EReal.coe_nsmul,← EReal.coe_add,
  EReal.coe_le_coe_iff,nsmul_eq_mul,nsmul_eq_mul] at h'
 linarith
variable [IsAlgClosed K] [Finite α] [Nonempty α]
private lemma strip_copy {F G:Finset S} (hs:F.Nonempty) (sub:F⊆ G):
  strip (sectorMarket p) G α≤ strip (sectorMarket p) F α+
   coin ((W G- W F)* Real.log (Nat.card α)):=by
 obtain ⟨c,h⟩:=strip_bound p hs sub
 have pow (I:Type) [Fintype I] (F:Finset S):
   repeatBy I (strip (sectorMarket p) F α)= strip (sectorMarket p) F (I→ α):=by
  simp only [strip,map_sum,repeatBy_stamp];rfl
 refine cost_ext fun x=> amortize (c:=c) fun n=> ?_
 rw [← add_assoc x,cost_coin,nsmul_add,add_assoc,← EReal.coe_nsmul,← EReal.coe_add]
 have q:=cost_mono (add_le_add_right (h (Fin n→ α)) (repeatBy (Fin n) x))
 rw [← add_assoc,cost_coin,← pow,← pow,← map_add,← map_add,
  cost_repeatBy,cost_repeatBy,Fintype.card_fin,Nat.card_fun,Nat.card_fin,
  Nat.cast_pow,Real.log_pow,mul_left_comm _ (n:ℝ),← nsmul_eq_mul] at q
 exact q
lemma stamps_copy {F G:Finset S} (hs:F.Nonempty) (sub:F⊆ G)
  {X:Type} (f:α→ X):
  ∑ i∈ G,stamp (sectorMarket p) i f≤
    ∑ i∈ F,stamp (sectorMarket p) i f+
    coin ((W G- W F)* Real.log (Nat.card (Set.range f))):=by
 have e (i:S):
    stamp (sectorMarket p) i ((@id _)∘ Set.rangeFactorization f)=
     stamp (sectorMarket p) i f:=
  stamp_congr i (by simp)
 simpa only [strip,map_add,map_sum,pre_coin,pre_stamp,e] using
  pre_le_pre (Set.rangeFactorization f) (strip_copy p hs sub)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB108
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mapH (s:Hy A) (f:A→B):Hy B:=
 (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mapH_rep {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample→A}
  (h:Rep j s a) (f:A→B):Rep j (mapH s f) (fun i=>f (a i)):=by
 apply rep_hy.mpr
 rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
private theorem mapH_comp (s:Hy A) (f:A→B) (g:B→C):
  mapH (mapH s f) g= mapH s (fun i=>g (f i)):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i=>g (f i))).symm)
private theorem mapH_id (s:Hy A):mapH s id= s:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep hs id).trans hs.symm)
private theorem mapH_const (s:Hy A) (b:B):mapH s (fun _=>b)= std b:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _=>b)).trans (rep_std j b).symm)
private theorem pairH_exists (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F): ∃ z:Hy (Sigma F),mapH z Sigma.fst= s∧
   ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→Sigma F),
    Rep j z a∧ Rep j x (fun i=>(a i).2):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have h₀:Rep j s a:=rep_hy.mpr h.symm
 have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mapH_rep h₀ F
 obtain ⟨r,y,hy⟩:=h₁.exists_rep x
 let p:ShelfModel.Sample→Sigma F:=fun i=>⟨a (r i),y i⟩
 exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
private def pairH (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F):Hy (Sigma F):=
 (pairH_exists s F x e).choose
private theorem mapH_pair (s:Hy A) (F:A→Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F) (g:A→C):
  mapH (pairH s F x e) (fun p=>g p.1)= mapH s g:=by
 rw [← mapH_comp _ Sigma.fst g]
 exact congrArg (fun q=>mapH q g) (pairH_exists s F x e).choose_spec.1
private def readH (s:Hy A) (F:A→Type v) (f:∀ a,F a)
  {I:Obj.{v}} (e:I= mapH s F):I:=by
 have h: ∃ x:I, ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→A),
    Rep j s a∧ Rep j x (fun i=>f (a i)):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=>F (a i)):=e.symm ▸ mapH_rep h₀ F
  obtain ⟨x,hx⟩:=h₁.exists_represented (fun i=>f (a i))
  exact ⟨x,j,a,h₀,hx⟩
 exact h.choose
private def zipH (x:Hy A) (y:Hy B):Hy (A× B):=
 (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x:Hy A) (y:Hy B) (f:A→C):
  mapH (zipH x y) (fun p=>f p.1)= mapH x f:=by
 obtain ⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold mapH zipH
 rw [Equiv.apply_symm_apply,← h,← k]
 rfl
private theorem cutH_exists (s:Hy A) (P:A→Prop)
  (h:mapH s P= std True): ∃ z:Hy (Subtype P),mapH z Subtype.val= s:=by
 obtain ⟨j,a,ha⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr ha.symm
 have ht:Rep j (std True) (fun i=>P (a i)):=h ▸ mapH_rep hs P
 have he:=GermKit.geq.mp ((rep_hy.mp ht).symm.trans (rep_hy.mp (rep_std j True)))
 obtain ⟨r,_,hr⟩:=reindex_of_eventually (p:=fun i=>P (a i)) (he.mono fun _ e=>of_eq_true e)
 let b:ShelfModel.Sample→Subtype P:=fun i=>⟨a (r i),hr i⟩
 exact ⟨germ r.stage b,payload_inj ((mapH_rep (rep_germ r.stage b) Subtype.val).trans (hs.reidx r).symm)⟩
private def cutH (s:Hy A) (P:A→Prop) (h:mapH s P= std True):Hy (Subtype P):=
 (cutH_exists s P h).choose
private theorem mapH_cut (s:Hy A) (P:A→Prop) (h:mapH s P= std True) (f:A→C):
  mapH (cutH s P h) (fun a=>f a.val)= mapH s f:=by
 rw [← mapH_comp _ Subtype.val f]
 exact congrArg (fun q=>mapH q f) (cutH_exists s P h).choose_spec
private def valH (s:Hy A) (f:A→GermKit.D.{v}) {I:Obj.{v}}
  (e:I= mapH s (fun i=>(f i).type)):I:=
 readH s (fun i=>(f i).type) (fun i=>(f i).val) e
private def tyH (s:Hy A) (F:A→Type v):Obj.{v}:=mapH s F
private theorem read108 {s:Hy A} (F:A→Type v) (f:∀ a,F a)
  {I:Obj.{v}} (e:I= mapH s F)
  {j:ShelfModel.Stage} {a:ShelfModel.Sample→A} (h:Rep j s a):
  Rep j (readH s F f e) (fun i=>f (a i)):=by
 have d: ∃ k, ∃ b:ShelfModel.Sample→A,Rep k s b∧
    Rep k (readH s F f e) (fun i=>f (b i)):=by
  have hex: ∃ x:I, ∃ k, ∃ b:ShelfModel.Sample→A,Rep k s b∧
     Rep k x (fun i=>f (b i)):=by
    have hi:Rep j I (fun i=>F (a i)):=e.symm ▸ mapH_rep h F
    obtain ⟨x,hx⟩:=hi.exists_represented (fun i=>f (a i))
    exact ⟨x,j,a,h,hx⟩
  exact hex.choose_spec
 obtain ⟨k,b,hb,hf⟩:=d
 refine Eq.trans hf ?_
 change GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g k b)=
  GermKit.G.map (fun z=>GermKit.D.mk (F z) (f z)) (GermKit.g j a)
 rw [← rep_hy.mp hb, ← rep_hy.mp h]
private theorem legalVal108 (s:Hy A) (F:A→Type) {I:Obj.{0}} {J:Obj.{v}} (e:I=mapH s F)
  (f:Sigma F→GermKit.D.{v}) {d:∀ x:I,J=mapH (pairH s F x e) (fun q=>(f q).type)}:
  Legal (fun x:I=>valH (pairH s F x e) f (d x)):=by
 classical
 let g:=fun a (t:GermKit.D.{0})=>if h:t.type=F a then f ⟨a,cast h t.val⟩ else ⟨PUnit.{v+1},PUnit.unit⟩
 refine legal_fun fun K x u=>?_
 change IsInternal (fun i=>ibox (valH (pairH s F (x i) e) f (d (x i))))
 convert (Lift.plot_map₂ g (legal_auto s K) (plot_ibox u)).internal using 1
 funext i
 obtain ⟨r,j,b,hb,hx⟩:=(pairH_exists s F (x i) e).choose_spec
 have m:Rep j s (fun i=>(b i).1):=r ▸ mapH_rep hb Sigma.fst
 have y:=read108 (fun q=>(f q).type) (fun q=>(f q).val) (d (x i)) hb
 apply ((rep_ibox y.type y).eq_iff (Lift.rep_map₂ g m (rep_ibox hx.type hx))).mpr
 exact Filter.Eventually.of_forall fun i=>by simp [g]
private theorem lc108 {I J:Obj.{0}} (h:I=J):Legal (fun x:I=>(h ▸ x:J)):=by
 subst J
 exact legal_fun fun _ _ t=>t
end
end WdB108
open WdB108
noncomputable section
namespace OAI.NumberTheory
namespace EllipticRank.Casting
open RankCircuits Square
open NSA Growth HX ScaleSeq FQ
section
universe u v
variable {A:Type u}
open ShelfModel
private theorem some_inj {q r:GermKit.G A}
 (h:GermKit.G.map some q=GermKit.G.map some r):q=r:=by
 obtain ⟨j,x,y,ex,ey⟩:=GermKit.pair_surj q r
 rw [← ex, ← ey] at h ⊢
 have ht:GermKit.g j (fun i=>some (x i))=GermKit.g j (fun i=>some (y i)):=h
 exact GermKit.geq.mpr ((GermKit.geq.mp ht).mono fun _ e=>Option.some.inj e)
private theorem pairH_rep {s:Hy A} (F:A→Type v) {I:Obj.{v}} {x:I}
 (e:I=mapH s F) {j:Stage} {a:Sample→A}
 {b:∀ i,F (a i)} (hs:Rep j s a) (hx:Rep j x b):
 Rep j (pairH s F x e) (fun i=>(⟨a i,b i⟩:Sigma F)):=by
 obtain ⟨he,k,c,hc,hx'⟩:=(pairH_exists s F x e).choose_spec
 have hs':Rep k s (fun i=>(c i).1):=he ▸ mapH_rep hc Sigma.fst
 have hk:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mapH_rep hs' some)) hx'
 have hj:=Transfer.Prog.models_push A F I (mapH s some) x _ _
  (rep_hy.mp (mapH_rep hs some)) hx
 unfold Transfer.Prog.Models at hk hj
 refine rep_hy.mpr ((rep_hy.mp hc).trans ?_)
 exact some_inj (hk.symm.trans hj)
end
section Block
variable {z:Input} (I:NSA.Obj.{0}) [z.G.Small I] (A:z.knobs.Wire)
open NSA.ShelfModel NSA.Transfer.Prog Gems
section
universe u v
variable {j:Stage} {G:Type u} {U:G→Type v} {I:NSA.Obj.{v}} {e:Transfer.Prog.Env G}
 {s:Sample→G} {y:∀ i,U (s i)} {x:I} {f:∀ t,U t}
private abbrev zv {D:Unit→Type v} {w:Sample→D ()}:= @models_push j Unit D I Transfer.Prog.empty x (fun _=>()) w models_empty
private abbrev zp:= @models_push j G U I e x s y
private abbrev zr {h:Fits G U f e I}:= @rep_read j G U f e I h s
end
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
private theorem bl (f g:z.knobs.Arr A A):
 Knobs.block (fun _:I=>Knobs.id A)=Knobs.id _∧
 Knobs.block (fun _:I=>f+g)=Knobs.block (fun _:I=>f)+Knobs.block (fun _:I=>g)∧
 Knobs.block (fun _:I=>f.comp g)=(Knobs.block (fun _:I=>f)).comp (Knobs.block (fun _:I=>g)):=by
 classical
 obtain ⟨j,k,p,h,u⟩:=pair_rep_hy I z.f
 obtain ⟨o,_,d⟩:=reindex_of_eventually ((rep_finite h).mp (z.G.small_hFinite I).out)
 obtain ⟨r,b,q⟩:=(rep_readType _ _ _ _ (zv (u.reidx o)):Rep o.stage z.shapes (fun i=>Shape (p (o i)).toPalette.g)).exists_rep A.1
 have e:Rep r.stage (z.Map A A) (fun i=>(b i).Hom (b i)):=rep_readType _ _ _ _ (zp (zp (zv ((u.reidx o).reidx r)) q) q)
 obtain ⟨l,F,m⟩:=e.exists_rep f
 obtain ⟨a,G,n⟩:=(e.reidx l).exists_rep g
 let J:=fun i=>k (o (r (l (a i))))
 let B:=fun i=>b (l (a i))
 letI:∀ i,Finite (J i):=fun i=>d (r (l (a i)))
 let W:=fun _:I=>A
 let D:=fun i=>Shape.pi (fun _:J i=>B i)
 have t:=(((h.reidx o).reidx r).reidx l).reidx a
 have v:=(((u.reidx o).reidx r).reidx l).reidx a
 have w:Rep a.stage A.1 B:=(q.reidx l).reidx a
 have c:=opack_rep I z.shapes (fun _=>A.1) _ _ (fun i _=>B i) t w.type (fun _ r _ _=>w.reidx r)
 have b:Rep a.stage (z.many W).val D:=by
  rw [z.many_base W (legal_fun fun j _ _=>legal_auto (A:z.Reg) j)]
  exact Eq.trans (zr (zp (zp (zv v) t) c)) (GermKit.pay_eq.mpr (Filter.Eventually.of_forall fun i=>dif_pos (show Finite (J i) from inferInstance)))
 have T {x:z.knobs.Arr A A} {y:∀ i,(B i).Hom (B i)} (hy:Rep a.stage x y):
     Rep a.stage (Knobs.block (fun _:I=>x)) (fun i=>(LinearMap.pi fun j:J i=>(y i).comp (LinearMap.proj j):(D i).Hom (D i))):=by
  have g:=opack_rep I (fixed GermKit.D) (fun j=>ibox (x.comp (Knobs.eval W j))) J _
   (fun i j=>⟨(D i).Hom (B i),(y i).comp (LinearMap.proj j)⟩) t (rep_std _ GermKit.D) (fun j r k h=>by
    have p:=v.reidx r
    have f:=b.reidx r
    have l:=w.reidx r
    have e:Rep r.stage (Knobs.eval W j) (fun i=>(LinearMap.proj (k i):(D (r i)).Hom (B (r i)))):=
     Eq.trans (zr (zp (zp (zp (zp (zp (zv p) f) l) (t.reidx r)) (c.reidx r)) h)) (GermKit.pay_eq.mpr (Filter.Eventually.of_forall fun _=>Input.want_self _ _))
    exact rep_ibox (rep_readType _ _ _ _ (zp (zp (zv p) f) l)) (zr (zp (zp (zp (zp (zp (zv p) f) l) l) (hy.reidx r)) e)))
  refine Eq.trans (zr (zp (zp (zp (zp (zp (zv v) b) b) t) c) g)) (GermKit.pay_eq.mpr (Filter.Eventually.of_forall ?_))
  intro i
  refine (Input.want_self _ _).trans ?_
  apply LinearMap.ext
  intro x
  funext j
  exact congrArg (fun f:(D i).Hom (B i)=>f x) (Input.want_self _ ((y i).comp (LinearMap.proj j)))
 have s:=m.reidx a
 have U:=T s
 have V:=T n
 have i:Rep a.stage (Knobs.id A) (fun i=>(LinearMap.id:(B i).Hom (B i))):=zr (zp (zv v) w)
 have l:Rep a.stage (f+g) (fun i=>F (a i)+G i):=zr (zp (zp (zp (zp (zv v) w) w) s) n)
 have p:Rep a.stage (f.comp g) (fun i=>(F (a i)).comp (G i)):=zr (zp (zp (zp (zp (zp (zv v) w) w) w) s) n)
 have R {x y:z.knobs.Arr (z.many W) (z.many W)} {X Y:∀ i,(D i).Hom (D i)} (h:Rep a.stage x X) (g:Rep a.stage y Y):
  Rep a.stage (Knobs.id (K:=z.knobs) (z.many W)) (fun i=>(LinearMap.id:(D i).Hom (D i)))∧
  Rep a.stage (x+y) (fun i=>X i+Y i)∧ Rep a.stage (x.comp y) (fun i=>(X i).comp (Y i)):=
  ⟨zr (zp (zv v) b),zr (zp (zp (zp (zp (zv v) b) b) h) g),zr (zp (zp (zp (zp (zp (zv v) b) b) b) h) g)⟩
 obtain ⟨a,b,c⟩:=R U V
 exact ⟨(T i).unique a,(T l).unique b,(T p).unique c⟩
theorem block_id:
 Knobs.block (fun _:I=>Knobs.id A)= Knobs.id _:=(bl I A 0 0).1
theorem block_add (f g:z.knobs.Arr A A):
 Knobs.block (fun _:I=>f+ g)=
  Knobs.block (fun _:I=>f)+ Knobs.block (fun _:I=>g):=(bl I A f g).2.1
theorem block_comp (f g:z.knobs.Arr A A):
 Knobs.block (fun _:I=>f.comp g)=
  (Knobs.block (fun _:I=>f)).comp (Knobs.block (fun _:I=>g)):=(bl I A f g).2.2
end Block
inductive Rack where
 | solo
 | big
abbrev Chorus:=HFin (EjN 12)
private theorem chorusBound9 {g:Scale} (h:EjS 17≤ g):g.Mod (EjN 12):=by
 have u:EjS 12≤ EjS 17:=by
  apply le_of_lt
  intro e
  exact Ej_gap (show 12< 17 by decide) (Grow.change (Grow.change (EjS_cmp 17).2 e) (EjS_cmp 12).1)
 exact Scale.Mod.mono (EjS_cmp 12).2 (u.trans h)
instance (v:View):v.level.Small Chorus:=
 Scale.small_hFin (chorusBound9 v.range.1)
instance:View.high.level.Small Chorus:=
 Scale.small_hFin (chorusBound9 (View.range .high).1)
instance:View.mid.level.Small Chorus:=
 Scale.small_hFin (chorusBound9 (View.range .mid).1)
namespace Playhouse
variable (z:Playhouse) (v:View)
abbrev rawWire:=(z.showing v).rawWire
open NSA.ShelfModel NSA.Transfer.Prog Gems
private theorem rows {j:Stage} {a:Sample→Production} (h:Rep j z.p a):
 Rep j (z.raw v).coords (fun i=>(a i).Rows):=by
 have m:Rep j (sceneOf z.p) (fun i=>(a i).toScenery):=mapH_rep h _
 have l:Rep j (z.raw v).L (fun i=>(a i).L):=rep_readType _ _ _ _ (zv m)
 have k:Rep j (z.raw v).k (fun i=>(a i).toScenery.toStationField):=zr (zv m)
 exact rep_prod l (NF.rep_arch k)
private theorem beam_eq:(z.raw v).intGrid=(z.showing v).Beam:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy z.p
 exact (Params.rep_gridAt (α:=ℤ) (rows z v h)).unique (mapH_rep h (fun p=>p.Beam))
private theorem beam_onto_cast {A B:NSA.Obj.{0}} (e:A=B):Function.Surjective (fun x:A=>e ▸ x:A→B):=by
 subst B;exact Function.surjective_id
private theorem castRep {A B:NSA.Obj.{0}} (e:A=B) {x:A} {j:Stage} {D:Sample→Type} {y:∀ i,D i}
 (h:Rep j x y):Rep j (e ▸ x:B) y:=by subst B;exact h
def beam (M:(z.raw v).intGrid):(z.showing v).Beam:=
 beam_eq z v ▸ M
theorem beam_onto:Function.Surjective (z.beam v):=
 beam_onto_cast (beam_eq z v)
abbrev strut (M:(z.raw v).intGrid):
  (z.input v).knobs.Arr (z.rawWire v) (z.rawWire v):=
 (z.showing v).strut (z.beam v M)
private lemma ri (I:Input) (X:I.Reg) {j:Stage} {d:Sample→Frame} {a:∀ i,Shape (d i).toPalette.g}
 (h:Rep j I.f d) (w:Rep j X.val a) {f g:I.Map X X} {u v:∀ i,(a i).Hom (a i)}
 (l:Rep j f u) (k:Rep j g v):
 Rep j (I.knobs.idCore X) (fun i=>(LinearMap.id:(a i).Hom (a i)))∧
 Rep j (f+g) (fun i=>u i+v i)∧
 Rep j (I.knobs.compCore f g) (fun i=>(u i).comp (v i)):=
 ⟨zr (zp (zv h) w),zr (zp (zp (zp (zp (zv h) w) w) l) k),zr (zp (zp (zp (zp (zp (zv h) w) w) w) l) k)⟩
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
private theorem st (M N:(z.raw v).intGrid):
 z.strut v 1=Knobs.id _∧ z.strut v (M+N)=z.strut v M+z.strut v N∧
 z.strut v (M*N)=(z.strut v M).comp (z.strut v N):=by
 classical
 obtain ⟨j,t,u⟩:=exists_rep_hy z.p
 obtain ⟨r,X,x⟩:=(Params.rep_gridAt (α:=ℤ) (rows z v u)).exists_rep M
 obtain ⟨b,Y,y⟩:=(x.type).exists_rep N
 let a:=fun i=>t (r (b i))
 have h:Rep b.stage z.p a:=(u.reidx r).reidx b
 have e:=rows z v h
 have d:=x.reidx b
 let C:=fun i=>(a i).Raw (a i).shard
 have f:Rep b.stage (z.input v).f (fun i=>(a i).frame):=mapH_rep h Production.frame
 have w:Rep b.stage (z.rawWire v).val C:=by
  exact zr (zv (D:=fun _=>Production) (I:=fixed Production) h)
 have S {A:(z.raw v).intGrid} {B:∀ i,(a i).Beam} (p:Rep b.stage A B):
   Rep b.stage (z.strut v A) (fun i=>(a i).strut (a i).shard (B i)):=by
  exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) h) (castRep (beam_eq z v) p))
 have l:=S d
 have k:=S y
 let F:=fun i=>show Finite (a i).Rows from inferInstance
 have o:Rep b.stage (1:(z.raw v).intGrid) (fun i=>letI:=Classical.typeDecidableEq (a i).Rows;(1:(a i).Beam)):=zr (zv e)
 have p:Rep b.stage (M+N) (fun i=>X (b i)+Y i):=zr (zp (zp (zv e) d) y)
 have q:Rep b.stage (M*N) (fun i=>letI:=@Fintype.ofFinite _ (F i);X (b i)*Y i):=
  zr (models_assumeProof _ _ _ _ _ _ (by exact F) (zp (zp (zv e) d) y))
 obtain ⟨O,P,Q⟩:=ri (z.input v) (z.rawWire v) (d:=fun i=>(a i).frame) (a:=C) f w l k
 exact ⟨((S o).eq_iff O).mpr (Filter.Eventually.of_forall fun i=>@Scenery.strut_one (a i).toScenery _ (Classical.typeDecidableEq _)),
  ((S p).eq_iff P).mpr (Filter.Eventually.of_forall fun i=>(a i).strut_add ..),
  ((S q).eq_iff Q).mpr (Filter.Eventually.of_forall fun i=>@Scenery.strut_mul (a i).toScenery _ (@Fintype.ofFinite _ (F i)) _ _)⟩
theorem strut_one:
 z.strut v 1=Knobs.id _:=(st z v 1 1).1
theorem strut_add (M N):
 z.strut v (M+N)=z.strut v M+z.strut v N:=(st z v M N).2.1
theorem strut_mul (M N):
 z.strut v (M*N)=(z.strut v M).comp (z.strut v N):=(st z v M N).2.2
theorem legal_strut:Legal (z.strut v):=by
 have h:Legal (z.showing v).strut:=by
  unfold Performance.strut
  refine legal_fun fun J _ ht=>?_
  apply NSA.Transfer.Prog.plot_read
  exact NSA.Transfer.Prog.plot_push _ _ (legal_auto _ J) ht
 exact legal_fun fun _ _ t=>h.map ((lc108 (beam_eq z v)).map t)
variable (r:Rack)
abbrev wire:(z.input v).knobs.Wire:=
 match r with
 | .solo=>z.rawWire v
 | .big=>Knobs.pi (fun _:Chorus=>z.rawWire v)
abbrev bank (M:(z.raw v).intGrid):
  (z.input v).knobs.Arr (z.wire v r) (z.wire v r):=
 match r with
 | .solo=>z.strut v M
 | .big=>Knobs.block fun _=>z.strut v M
theorem bank_one:
   z.bank v r 1= Knobs.id _:=by
 cases r
 · exact z.strut_one _
 · show Knobs.block (fun _:Chorus=>z.strut v 1)= _
   rw [strut_one]
   exact block_id ..
theorem bank_add (M N):
   z.bank v r (M+N)= z.bank v r M+ z.bank v r N:=by
 cases r
 · exact z.strut_add ..
 · show Knobs.block (fun _:Chorus=>z.strut v (M+N))= _
   rw [strut_add]
   exact block_add ..
theorem bank_mul (M N):
   z.bank v r (M*N)= (z.bank v r M).comp (z.bank v r N):=by
 cases r
 · exact z.strut_mul ..
 · show Knobs.block (fun _:Chorus=>z.strut v (M*N))= _
   rw [strut_mul]
   exact block_comp ..
private theorem legalBlock108 {K:Knobs} [K.Coherent] (A:K.Wire) {I:NSA.Obj.{0}} [h:K.Ar I]:
  Legal (fun f:K.Arr A A=>Knobs.block (fun _:I=>f)):=by
 refine legal_fun fun J _ x=>?_
 have w:Legal (fun _:I=>A):=legal_fun fun L _ _=>legal_auto A L
 have b:=Plot.app (Plot.app (Knobs.legal_block (K:=K) J) (legal_auto I J)) (plot_proof fun _=>h)
 exact Plot.app (Plot.app (Plot.app b (w J)) (w J)) (plot_fun fun _ r _ _=>x.reindex r)
theorem legal_bank:Legal (z.bank v r):=by
 cases r
 · exact z.legal_strut _
 · letI:(z.input v).knobs.Coherent:=(z.input v).sig.coherent
   letI:(z.input v).knobs.Ar Chorus:=⟨inferInstanceAs (v.level.Small Chorus)⟩
   exact legal_fun fun _ _ t=>(legalBlock108 (K:=(z.input v).knobs)
    (I:=Chorus) (z.rawWire v)).map ((z.legal_strut v).map t)
abbrev chassis:Chassis where
 toParams:=z.raw v
 motor:={
  sigX:=(z.input v).sig
  Q:=z.gauge v
  w:=z.wire v r
  track:=fun A=>z.bank v r ((z.raw v).table A)
  legal_track:=by
   refine legal_fun fun I _ h=>(z.legal_bank v r).map ?_
   unfold Params.table
   exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_assumeProof _ _ (x:=fun _=>(z.raw v).finite.out)
    (Transfer.Prog.plot_push _ _ (legal_auto _ I) h))
  track_one:=by rw [Params.table_one,bank_one]
  track_add ha hb:=by rw [Params.table_add _ ha hb,bank_add]
  track_mul ha hb:=by rw [Params.table_mul _ ha hb,bank_mul]
  unit:=match r with
   | .solo=>1
   | .big=>v.level.res (Ej 12) }
abbrev gridMotor:GridMotor (z.chassis v r) where
 strut:=z.bank v r
 legal_strut:=z.legal_bank v r
 strut_one:=z.bank_one ..
 strut_add:=z.bank_add v r
 strut_mul:=z.bank_mul v r
 strut_track h:=by
  obtain ⟨-,rfl⟩:=Params.represents_iff _ |>.mp h
  rfl
example:Legal (z.chassis v r).track:=(z.chassis v r).legal_track
example:Legal (z.gridMotor v r).strut:=z.legal_bank v r
example:Legal (z.gridMotor .mid .solo).strut:=z.legal_bank .mid .solo
example:Legal (z.gridMotor .high .big).strut:=z.legal_bank .high .big
end Playhouse
end EllipticRank.Casting
namespace EllipticRank.Casting
open RankCircuits Square
open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
structure Run extends Playhouse where
 v:View
 r:Rack
namespace Run
variable (z:Run)
abbrev view:=z.showing z.v
abbrev G:=z.v.level
abbrev cfg:=z.raw z.v
abbrev feed:=z.input z.v
abbrev press:=z.fuel z.v
abbrev base:=z.chassis z.v z.r
abbrev motor:=z.gridMotor z.v z.r
abbrev C:=z.base.C
abbrev H:=z.base.H
abbrev String:=z.wire z.v z.r
abbrev Pool:=z.feed.Ore
abbrev Reg:=z.feed.Reg
abbrev Via:=z.feed.sig.Arr
private lemma shapes8 (z:Playhouse) (v:View):
 (z.input v).shapes=mapH z.p (fun P=>P.Shape):=by
 obtain ⟨j,t,h⟩:=exists_rep_hy z.p
 have f:Rep j (z.input v).f (fun i=>(t i).frame):=mapH_rep h Production.frame
 exact (Transfer.Prog.rep_readType _ _ _ _ (zv f)).unique (mapH_rep h (fun P=>P.Shape))
open ShelfModel Transfer.Prog
private lemma rim8 (z:Playhouse) (v:View) {j:ShelfModel.Stage} {P:Sample→Production}
 (h:Rep j z.p P):Rep j (z.rawWire v).val (fun i=>(P i).Rim):=by
 exact zr (zv (D:=fun _=>Production) (I:=fixed Production) h)
set_option maxHeartbeats 1600000 in
private lemma big8 (z:FQ.Input) (I:NSA.Obj.{0}) [z.G.Small I] (A:z.Reg)
 {j:ShelfModel.Stage} {J:Sample→Type} [∀ i,Finite (J i)] {V:Sample→FQ.Frame}
 {B:∀ i,Shape (V i).g} (v:Rep j z.f V) (t:Rep j I J) (w:Rep j A.1 B):
 Rep j (z.many (fun _:I=>A)).val (fun i=>Shape.pi fun _:J i=>B i)∧
 (∀ {x:z.knobs.Arr A A} {y:∀ i,(B i).Hom (B i)},Rep j x y→
  Rep j (Knobs.block (fun _:I=>x)) (fun i=>(LinearMap.pi fun u:J i=>(y i).comp (LinearMap.proj u):
   (Shape.pi (fun _:J i=>B i)).Hom (Shape.pi (fun _:J i=>B i))))):=by
 classical
 let W:I→z.knobs.Wire:=fun _=>A
 let D:=fun i=>Shape.pi (fun _:J i=>B i)
 have c:=opack_rep I z.shapes (fun _=>A.1) _ _ (fun i _=>B i) t w.type (fun _ r _ _=>w.reidx r)
 have b:Rep j (z.many W).val D:=by
  rw [z.many_base W (legal_fun fun j _ _=>legal_auto (A:z.Reg) j)]
  exact Eq.trans (zr (zp (zp (zv v) t) c)) (GermKit.pay_eq.mpr (Filter.Eventually.of_forall fun i=>dif_pos (show Finite (J i) from inferInstance)))
 refine ⟨b,?_⟩
 intro x y hy
 have g:=opack_rep I (fixed GermKit.D) (fun j=>ibox (x.comp (Knobs.eval (K:=z.knobs) W j))) J _
  (fun i j=>⟨(D i).Hom (B i),(y i).comp (LinearMap.proj j)⟩) t (rep_std _ GermKit.D) (fun j r k h=>by
   have p:=v.reidx r
   have f:=b.reidx r
   have l:=w.reidx r
   have e:Rep r.stage (Knobs.eval (K:=z.knobs) W j) (fun i=>(LinearMap.proj (k i):(D (r i)).Hom (B (r i)))):=
    Eq.trans (zr (zp (zp (zp (zp (zp (zv p) f) l) (t.reidx r)) (c.reidx r)) h)) (GermKit.pay_eq.mpr (Filter.Eventually.of_forall fun _=>Input.want_self _ _))
   exact rep_ibox (rep_readType _ _ _ _ (zp (zp (zv p) f) l)) (zr (zp (zp (zp (zp (zp (zv p) f) l) l) (hy.reidx r)) e)))
 refine Eq.trans (zr (zp (zp (zp (zp (zp (zv v) b) b) t) c) g)) (GermKit.pay_eq.mpr (Filter.Eventually.of_forall ?_))
 intro i
 refine (Input.want_self _ _).trans ?_
 apply LinearMap.ext
 intro x
 funext j
 exact congrArg (fun f:(D i).Hom (B i)=>f x) (Input.want_self _ ((y i).comp (LinearMap.proj j)))
private abbrev seed (x:Playhouse) (v:View) (r:Rack):=
 pairH x.p (fun P=>P.Shape) (x.wire v r).val (shapes8 x v)
private lemma seedR (x:Playhouse) (v:View) (r:Rack) {j:ShelfModel.Stage} {P:Sample→Production}
 {a:∀ i,(P i).Shape} (h:Rep j x.p P) (b:Rep j (x.wire v r).val a):
 Rep j (seed x v r) (fun i=>(⟨P i,a i⟩:Σ p:Production,p.Shape)):=
 pairH_rep (s:=x.p) (fun P=>P.Shape) (shapes8 x v) h b
private abbrev present (q:(Σ P:Production,P.Shape)×Type):Prop:=
 ∃ _:Finite q.2,q.1.2=Shape.pi (fun _:q.2=>q.1.1.Rim)
private lemma SE (x:Playhouse) (v:View) {j:ShelfModel.Stage} {P:Sample→Production} {N:Sample→ℕ}
 (h:Rep j x.p P) (k:Rep j (EjN 12) N):
 Rep j (zipH (seed x v .big) Chorus) (fun i=>((⟨P i,Shape.pi fun _:Fin (N i)=>(P i).Rim⟩:Σ p:Production,p.Shape),Fin (N i))):=by
 have f:Rep j (x.input v).f (fun i=>(P i).frame):=mapH_rep h Production.frame
 have u:=big8 (x.input v) Chorus (x.rawWire v) (V:=fun i=>(P i).frame) (B:=fun i=>(P i).Rim) f (rep_hfin k) (rim8 x v h)
 exact Lift.rep_map₂ Prod.mk (seedR x v .big h u.1) (rep_hfin k)
theorem piPresent (z:Playhouse) (v:View):
  (Truth (mapH (zipH (pairH (z.p) (fun P=>P.Shape) ((z.wire v .big).val) (shapes8 z v)) (Chorus)) (fun ρ=>∃ _:Finite ρ.2,ρ.1.2=Shape.pi (fun _:ρ.2=>ρ.1.1.Rim)))):=by
 obtain ⟨j,P,N,h,k⟩:=pair_rep_hy z.p (EjN 12)
 exact (rep_truth (mapH_rep (SE z v h k) present)).mpr (Filter.Eventually.of_forall fun _=>⟨inferInstance,rfl⟩)
private abbrev panels (q:Σ P:Production,P.Shape):=q.1.Panel q.2
private lemma solo8 (x:Playhouse) (v:View):mapH (seed x v .solo) panels=mapH x.p (fun P=>P.Panel P.Rim):=by
 obtain ⟨j,P,h⟩:=exists_rep_hy x.p
 exact (mapH_rep (seedR x v .solo h (rim8 x v h)) panels).unique (mapH_rep h (fun P=>P.Panel P.Rim))
private abbrev pp8 (x:Playhouse) (v:View):mapH (zipH (seed x v .big) Chorus) present=std True:=
 (std_truth _).symm.trans (congrArg std (eq_true (piPresent x v)))
private abbrev bigS (x:Playhouse) (v:View):=cutH (zipH (seed x v .big) Chorus) present (pp8 x v)
private lemma bigE (x:Playhouse) (v:View):
 mapH (seed x v .big) panels=mapH (bigS x v) (fun q=>panels q.1.1):=
 ((mapH_cut _ _ (pp8 x v) (fun q=>panels q.1)).trans (mapH_fst _ _ panels)).symm
private def project (q:Subtype present):panels q.1.1:=
 letI:=q.2.choose
 Eq.mp (congrArg (fun S=>q.1.1.1.Panel S) q.2.choose_spec.symm) (q.1.1.1.piPanel q.1.2)
abbrev thePanel (z:Playhouse) (v:View):(r:Rack)→
  (tyH (pairH (z.p) (fun P=>P.Shape) ((z.wire v r).val) (shapes8 z v)) (fun ρ=>ρ.1.Panel ρ.2))
 | .solo=>readH z.p (fun P=>P.Panel P.Rim) (fun P=>P.soloPanel) (solo8 z v)
 | .big=>readH (bigS z v) (fun q=>panels q.1.1) project (bigE z v)
abbrev panel:(tyH (pairH (z.p) (fun P=>P.Shape) (z.String.val) (shapes8 z.toPlayhouse z.v)) (fun ρ=>ρ.1.Panel ρ.2)):=
 thePanel z.toPlayhouse z.v z.r
def Voices:NSA.Obj.{0}:=(tyH (pairH (pairH (z.p) (fun P=>P.Shape) (z.String.val) (shapes8 z.toPlayhouse z.v)) (fun ρ=>ρ.1.Panel ρ.2) z.panel rfl) (fun ρ=>ρ.2.T))
private lemma Sub8.{u} {A:Type u} {s:Hy A} (P:A→Prop) (h:mapH s P=std True)
 {j:ShelfModel.Stage} {t:Sample→A} (g:Rep j s t) (b:∀ i,P (t i)):
 Rep j (cutH s P h) (fun i=>(⟨t i,b i⟩:Subtype P)):=by
 let y:=fun i=>(⟨t i,b i⟩:Subtype P)
 let x:=cutH s P h
 have e:mapH x Subtype.val=s:=(cutH_exists s P h).choose_spec
 have d:GermKit.G.map Subtype.val (germEquiv _ x)=GermKit.G.map Subtype.val (GermKit.g j y):=by
  change GermKit.G.map Subtype.val (germEquiv _ x)=GermKit.g j t
  rw [←rep_hy.mp g]
  exact (Equiv.apply_symm_apply (germEquiv _) _).symm.trans (congrArg (germEquiv _) e)
 apply rep_hy.mpr
 change germEquiv _ x=GermKit.g j y
 obtain ⟨k,a,c,u,v⟩:=GermKit.pair_surj (germEquiv _ x) (GermKit.g j y)
 rw [←u,←v] at d ⊢
 have l:GermKit.g k (fun i=>(a i).val)=GermKit.g k (fun i=>(c i).val):=d
 exact GermKit.geq.mpr ((GermKit.geq.mp l).mono fun _ f=>Subtype.ext f)
private abbrev tree (z:Run):=pairH (seed z.toPlayhouse z.v z.r) panels z.panel rfl
private lemma vox {j:ShelfModel.Stage} {T:Sample→Σ q:Σ P:Production,P.Shape,panels q}
 (h:Rep j z.tree T):Rep j z.Voices (fun i=>(T i).2.T):=mapH_rep h (fun q=>q.2.T)
instance:HFinite z.Voices:=by
 obtain ⟨j,T,h⟩:=exists_rep_hy z.tree
 exact ⟨(rep_finite (z.vox h)).mpr (Filter.Eventually.of_forall fun _=>inferInstance)⟩
private lemma so (x:Playhouse) (v:View) {j:ShelfModel.Stage} {P:Sample→Production} (h:Rep j x.p P):
 Rep j (Run.mk x v .solo).tree
  (fun i=>(⟨⟨P i,(P i).Rim⟩,(P i).soloPanel⟩:Σ q:Σ p:Production,p.Shape,panels q)):=
 pairH_rep (s:=seed x v .solo) panels rfl (seedR x v .solo h (rim8 x v h))
  (read108 (fun p=>p.Panel p.Rim) (fun p=>p.soloPanel) (solo8 x v) h)
set_option maxHeartbeats 1600000 in
private lemma bi (x:Playhouse) (v:View) {j:ShelfModel.Stage} {P:Sample→Production} {N:Sample→ℕ}
 (h:Rep j x.p P) (k:Rep j (EjN 12) N):Rep j (Run.mk x v .big).tree
  (fun i=>(⟨⟨P i,Shape.pi fun _:Fin (N i)=>(P i).Rim⟩,(P i).piPanel (Fin (N i))⟩:Σ q:Σ p:Production,p.Shape,panels q)):=by
 have t:=SE x v h k
 have a:Rep j (seed x v .big)
   (fun i=>(⟨P i,Shape.pi fun _:Fin (N i)=>(P i).Rim⟩:Σ P:Production,P.Shape)):=by
  have e:=mapH_fst (seed x v .big) Chorus id
  exact (e.trans (mapH_id _)) ▸ mapH_rep t Prod.fst
 have g:=Sub8 present (pp8 x v) t (fun _=>⟨inferInstance,rfl⟩)
 exact pairH_rep (s:=seed x v .big) panels rfl a
  (read108 (s:=bigS x v) (fun q=>panels q.1.1) project (bigE x v) g)
def strings:(fixed Real):=hcard z.Voices
lemma strings_solo (x:Playhouse) (v):
 (Run.mk x v .solo).strings=1:=by
 obtain ⟨j,P,h⟩:=exists_rep_hy x.p
 exact ((phnat (α:=ℝ) (rep_hcard ((Run.mk x v .solo).vox (so x v h)))).eq_iff (po j)).mpr
  (Filter.Eventually.of_forall fun _=>by change (Nat.card Unit:ℝ)=_;simp)
lemma strings_big (x:Playhouse) (v):
 (Run.mk x v .big).strings=Ej 12:=by
 rw [←EjN_cast]
 obtain ⟨j,P,N,h,k⟩:=pair_rep_hy x.p (EjN 12)
 exact ((phnat (α:=ℝ) (rep_hcard ((Run.mk x v .big).vox (bi x v h k)))).eq_iff (phnat k)).mpr
  (Filter.Eventually.of_forall fun i=>by change (Nat.card (Fin (N i)):ℝ)=_;simp)
lemma strings_spec:
  1≤z.strings∧z.strings≤Ej 12∧z.G.Mod z.strings:=by
 obtain ⟨x,v,_|_⟩:=z
 ·rw [strings_solo];exact ⟨le_rfl,one_le_two.trans (Ej_two_le _),Scale.mod_one _⟩
 ·rw [strings_big];exact ⟨one_le_two.trans (Ej_two_le _),le_rfl,chorusBound9 v.range.1⟩
instance:z.G.Small z.Voices:=⟨inferInstance,z.strings_spec.2.2⟩
lemma unit:z.base.unit=z.G.res z.strings:=by
 obtain ⟨x,v,_|_⟩:=z
 ·rw [strings_solo,Scale.res_one]
 ·rw [strings_big]
lemma unit_pos:0< z.base.unit:=by
 rw [z.unit]
 rw [←z.G.res_zero]
 exact lt_of_lt_of_le (by rw [Scale.res_zero];exact zero_lt_one)
  ((z.G.res_one).symm.trans_le ((Scale.res_le_iff z.G.mod_one z.strings_spec.2.2).mpr
   (AlmostLE.of_le z.strings_spec.1)))
set_option maxHeartbeats 1400000 in
lemma gaugeVol:z.feed.sz z.String=z.strings*z.view.width:=by
 obtain ⟨j,T,h⟩:=exists_rep_hy z.tree
 have k:Rep j (seed z.toPlayhouse z.v z.r) (fun i=>(T i).1):=
  (pairH_exists (seed z.toPlayhouse z.v z.r) panels z.panel rfl).choose_spec.1 ▸ mapH_rep h Sigma.fst
 have u:Rep j z.p (fun i=>(T i).1.1):=
  (pairH_exists z.p (fun P=>P.Shape) z.String.val (shapes8 z.toPlayhouse z.v)).choose_spec.1 ▸ mapH_rep k Sigma.fst
 have w:Rep j z.String.val (fun i=>(T i).1.2):=by
  obtain ⟨_,j',B,g,v⟩:=(pairH_exists z.p (fun P=>P.Shape) z.String.val (shapes8 z.toPlayhouse z.v)).choose_spec
  exact Eq.trans v (congrArg (GermKit.G.map (fun q:Σ P:Production,P.Shape=>GermKit.D.mk _ q.2)) ((rep_hy.mp g).symm.trans (rep_hy.mp k)))
 have f:Rep j z.feed.f (fun i=>(T i).1.1.frame):=mapH_rep u Production.frame
 have d:Rep j (z.feed.sz z.String) (fun i=>(T i).1.2.vol):=zr (zp (zv f) w)
 apply (d.eq_iff (pm (phnat (rep_hcard (z.vox h))) (mapH_rep u (fun P=>P.dial.width)))).mpr
 exact Filter.Eventually.of_forall fun i=>by
  have l:(T i).1.2.vol=(Shape.pi fun _:(T i).2.T=>(T i).1.1.Rim).vol:=Shape.vol_eq_of_iso (T i).2.read
  letI:=Fintype.ofFinite (T i).2.T
  rw [l,Shape.vol_pi]
  simp [Production.Rim,finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
private lemma tree8.{u} (g:Production→Type u):
 mapH z.tree (fun q=>g q.1.1)=mapH z.p g:=
 (mapH_pair (seed z.toPlayhouse z.v z.r) panels z.panel rfl (fun q=>g q.1)).trans
  (mapH_pair z.p (fun P=>P.Shape) z.String.val (shapes8 z.toPlayhouse z.v) g)
private lemma mb8:z.cfg.intGrid=mapH z.tree (fun q=>q.1.1.Beam):=
 (Playhouse.beam_eq z.toPlayhouse z.v).trans (z.tree8 (fun P=>P.Beam)).symm
private abbrev mm (M:z.cfg.intGrid):=pairH z.tree (fun q=>q.1.1.Beam) M z.mb8
private lemma obj8 (M:z.cfg.intGrid):
 z.feed.Map z.String z.String=mapH (z.mm M) (fun q=>q.1.1.2.Hom q.1.1.2):=by
 have d:z.feed.Map z.String z.String=mapH (seed z.toPlayhouse z.v z.r) (fun q=>q.2.Hom q.2):=by
  obtain ⟨j,P,h⟩:=exists_rep_hy z.p
  have t:Rep j z.feed.shapes (fun i=>(P i).Shape):=shapes8 z.toPlayhouse z.v ▸ mapH_rep h (fun p=>p.Shape)
  obtain ⟨r,A,b⟩:=t.exists_rep z.String.val
  have f:Rep r.stage z.feed.f (fun i=>(P (r i)).frame):=mapH_rep (h.reidx r) Production.frame
  have u:Rep r.stage (z.feed.Map z.String z.String) (fun i=>(A i).Hom (A i)):=
   rep_readType _ _ _ _ (zp (zp (zv f) b) b)
  exact u.unique (mapH_rep (seedR z.toPlayhouse z.v z.r (h.reidx r) b) (fun q=>q.2.Hom q.2))
 exact d.trans ((mapH_pair z.tree (fun q=>q.1.1.Beam) M z.mb8 (fun q=>q.1.2.Hom q.1.2)).trans
  (mapH_pair (seed z.toPlayhouse z.v z.r) panels z.panel rfl (fun q=>q.2.Hom q.2))).symm
private lemma baseM (x:Playhouse) (v:View) {j:ShelfModel.Stage} {P:Sample→Production} {M:(x.raw v).intGrid}
 {B:∀ i,(P i).Beam} (h:Rep j x.p P) (p:Rep j M B):
 Rep j (x.strut v M) (fun i=>(P i).strut (P i).shard (B i)):=by
 exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) h) (Playhouse.castRep (Playhouse.beam_eq x v) p))
private abbrev panelM (M:z.cfg.intGrid):z.Via z.String z.String:=
 readH (z.mm M) (fun q=>q.1.1.2.Hom q.1.1.2) (fun q=>q.1.2.strut q.2) (z.obj8 M)
set_option maxHeartbeats 1200000 in
private lemma pm8 {M:z.cfg.intGrid} {j:ShelfModel.Stage} {T:Sample→Σ q:Σ p:Production,p.Shape,panels q}
 {B:∀ i,(T i).1.1.Beam} (h:Rep j z.tree T) (p:Rep j M B):
 Rep j (z.panelM M) (fun i=>(T i).2.strut (B i)):=
 read108 (s:=z.mm M) (fun q=>q.1.1.2.Hom q.1.1.2) (fun q=>q.1.2.strut q.2) (z.obj8 M)
  (pairH_rep (s:=z.tree) (fun q=>q.1.1.Beam) z.mb8 h p)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
lemma panel_strut (M:z.cfg.intGrid):
  z.motor.strut M=((readH (pairH (pairH (pairH (z.p) (fun P=>P.Shape) (z.String.val) (shapes8 z.toPlayhouse z.v)) (fun ρ=>ρ.1.Panel ρ.2) (z.panel) rfl) (fun ρ=>ρ.1.1.Beam) (M) (z.mb8)) (fun ρ=>ρ.1.1.2.Hom ρ.1.1.2) (fun ρ=>ρ.1.2.strut ρ.2) (z.obj8 M)):z.Via z.String z.String):=by
 obtain ⟨x,v,_|_⟩:=z
 ·obtain ⟨j,P,h⟩:=exists_rep_hy x.p
  obtain ⟨r,B,q⟩:=(Params.rep_gridAt (α:=ℤ) (Playhouse.rows x v h)).exists_rep M
  apply ((baseM x v (h.reidx r) q).eq_iff ((Run.mk x v .solo).pm8 (so x v (h.reidx r)) q)).mpr
  exact Filter.Eventually.of_forall fun i=>by rfl
 ·obtain ⟨j,P,N,h,k⟩:=pair_rep_hy x.p (EjN 12)
  obtain ⟨r,B,q⟩:=(Params.rep_gridAt (α:=ℤ) (Playhouse.rows x v h)).exists_rep M
  have u:=h.reidx r
  have t:=k.reidx r
  have f:Rep r.stage (x.input v).f (fun i=>(P (r i)).frame):=mapH_rep u Production.frame
  have l:=big8 (x.input v) Chorus (x.rawWire v) (V:=fun i=>(P (r i)).frame)
   (B:=fun i=>(P (r i)).Rim) f (rep_hfin t) (rim8 x v u)
  apply ((l.2 (baseM x v u q)).eq_iff ((Run.mk x v .big).pm8 (bi x v u t) q)).mpr
  exact Filter.Eventually.of_forall fun i=>by rfl
end Run
end EllipticRank.Casting
namespace EllipticRank.Casting
open scoped OAI.NumberTheory.EllipticRank.FQ
open RankCircuits Square
open NSA HX Growth ScaleSeq
instance smallQ108 (v:View):v.level.Small Quota:=by
 have h:EjS 14< EjS 17:=by
  intro e
  exact Ej_gap (show 14<17 by decide) (Grow.change (Grow.change (EjS_cmp 17).2 e) (EjS_cmp 14).1)
 exact Scale.small_hFin (Scale.Mod.mono (EjS_cmp 14).2 (h.le.trans v.range.1))
instance:View.high.level.Small Quota:=smallQ108 .high
instance:View.mid.level.Small Quota:=smallQ108 .mid
structure ScopeLaw {t:Sheets true} (g:GridMotor t.toChassis):Prop where
 image_strut {M x y u}:
  t.Scoped u (t.gloss M)→t.Width x→t.Width y→(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE t.sharp.v (x+u/t.n) y)→
  (t.v x).image (g.strut M)≤t.v y
abbrev ScopeLaw.action {t:Sheets true} {g:GridMotor t.toChassis} (a:ScopeLaw (t:=t) g):
  GridAction t where
 toGridMotor:=g
 den_img _:=by
  change (⊥:t.C.Zone t.w).image _≤⊥
  simp
 image_strut:=a.image_strut
structure Showpiece (z:Playhouse) where
 liner v r:Liner true (z.chassis v r)
 printing v r:Printing ⟨z.chassis v r,liner v r⟩
 scope v r:ScopeLaw (t:=⟨z.chassis v r,liner v r⟩) (z.gridMotor v r)
 pages' v r:Pages ⟨⟨z.chassis v r,liner v r⟩,printing v r⟩
 plus' v r:PlusPage ⟨⟨z.chassis v r,liner v r⟩,printing v r⟩
namespace Showpiece
variable {z:Playhouse} (b:Showpiece z) (v:View) (r:Rack)
abbrev plates:Plates true:=
 ⟨⟨z.chassis v r,b.liner v r⟩,b.printing v r⟩
instance pages:Pages ⟨no_index ((b.plates v r).toSheets),b.printing v r⟩:=b.pages' v r
instance plus:PlusPage ⟨no_index ((b.plates v r).toSheets),b.printing v r⟩:=b.plus' v r
abbrev grid:GridAction (b.plates v r).toSheets:=
 (b.scope v r).action
structure Ready:Prop where
 canopy v r:Canopy (b.grid v r) StageSize.rolls
 sale v r:(b.plates v r).Sale
 watered:Watered (b.plates .mid .big)
example:Legal (b.plates v r).v:=(b.plates v r).legal_v
example:Legal (b.plates .mid .big).v:=(b.plates .mid .big).legal_v
example:Pages (b.plates v r):=inferInstance
example:Pages (b.plates .high .solo):=inferInstance
example:Legal (@Plates.bill _ (b.plates .high .big) Quota inferInstance):=((b.plates .high .big).legal_bill.app (legal_auto Quota)).app (fun _=>plot_proof fun _=>smallQ108 .high)
end Showpiece
end EllipticRank.Casting
namespace EllipticRank.Casting
open RankCircuits Square
open NSA HX Growth ScaleSeq
open scoped OAI.NumberTheory.EllipticRank.FQ
structure Souvenirs (z:Playhouse) where
 cube:(NSA.Arr ((fixed ℝ)) ((z.showing .high).U))
 cart:(NSA.Arr (Quotes) ((NSA.Arr ((z.raw .high).Cart) ((z.showing .high).U))))
 out:(z.input .high).knobs.Arr (z.showing .high).pairWire
  (Knobs.prod (Knobs.pi fun _:Quota=>z.wire .high .solo) (z.wire .high .solo))
 card:(NSA.Arr ((fixed Stamp)) ((NSA.Arr ((fixed ℝ)) ((NSA.Arr ((z.raw .high).branch) ((z.showing .high).U))))))
namespace Playhouse
variable (z:Playhouse) (v:View)
abbrev traceMask (k:(z.showing v).U):=
 (z.showing v).inscription (z.fuel v).toMill ((z.showing v).mask k)
abbrev pins (k:(z.showing v).U):
  (z.gauge v).C.Zone (Knobs.prod (z.rawWire v) (z.rawWire v)):=
 (z.traceMask v k).image (((z.showing v).pick 0).prod ((z.showing v).pick 0))
abbrev pin (k:(z.showing v).U):(z.gauge v).C.Zone (z.rawWire v):=
 (z.pins v k).image (Knobs.fst ..)
abbrev ear (j:Chorus):
  (z.input v).knobs.Arr (z.wire v .big) (z.rawWire v):=
 @Knobs.eval (z.input v).knobs Chorus (fun _=>z.rawWire v) j
theorem legal_traceMask:Legal (z.traceMask v):=by
 have h:Legal (z.showing v).mask:=by
  unfold Performance.mask
  refine legal_fun fun J _ ht=>?_
  apply NSA.Transfer.Prog.plot_read
  exact NSA.Transfer.Prog.plot_push _ _ (legal_auto _ J) ht
 exact legal_fun fun _ _ t=>((z.showing v).legal_inscription _).map (h.map t)
private lemma li108 {G:Scale} {K:Sig G} {C:HX G K} {A B:K.Wire} {T:NSA.Obj.{0}}
 {u:T→C.Zone A} (h:Legal u) (f:K.Arr A B):Legal (fun i=>C.imageZone (u i) f):=
 legal_fun fun J _ t=>((((C.legal_imageZone J).app (legal_auto A J)).app (legal_auto B J)).app (h.map t)).app (legal_auto f J)
theorem legal_pins:Legal (z.pins v):=li108 (z.legal_traceMask v) _
theorem legal_pin:Legal (z.pin v):=li108 (z.legal_pins v) _
theorem legal_ear:Legal (z.ear v):=by
 intro J
 exact (((((z.input v).legal_eval J).app (legal_auto Chorus J)).app (plot_proof fun _=>inferInstanceAs (v.level.Small Chorus)))).app
  ((legal_fun fun L _ _=>legal_auto (z.rawWire v) L) J)
end Playhouse
namespace Showpiece
variable {z:Playhouse} (b:Showpiece z)
structure Imprint (z:Playhouse) (v:View) (k:(z.showing v).U)
  (graph:∀ r,(z.gauge v).C.Zone (Knobs.prod (z.wire v r) (z.wire v r))):Prop where
 sharp:(z.showing v).Sharp k
 solo:graph .solo=z.pins v k
 ear (j):(graph .big).image ((z.ear v j).prod (z.ear v j))≤graph .solo
structure Signed (t:Souvenirs z):Prop where
 sharp v {x}:(z.raw v).Width x→(z.showing v).Sharp (t.cube x)
 solo v {x}:(z.raw v).Width x→
  (b.plates v .solo).v x=z.pin v (t.cube x)
 chorus v {x}:(z.raw v).Width x→
  (b.plates v .big).v x=Zone.pi (fun _:Chorus=>(b.plates v .solo).v x)
 ev v {s x}:((z.raw v).Live s∨ (z.raw v).Extra s)→(z.raw v).Width x→
  Imprint z v (t.card s x 1) (fun r=>((b.plates v r).ev s x).graph.zone)
 br v {s A}:(z.raw v).Live s→(z.raw v).CheapB A→
  Imprint z v (t.card s s.mu A) (fun r=>((b.plates v r).br s A).graph.zone)
 mask {c f}:(z.raw .high).Client c→(z.raw .high).Filled c f→
  ((b.plates .high .solo).maskCols c.s c.x c.y f ⊥).zone=
   (z.traceMask .high (t.cart c f)).image t.out
end Showpiece
end EllipticRank.Casting
namespace EllipticRank.Casting
open RankCircuits Square
open NSA HX Growth ScaleSeq
private lemma gc {x y:Hy ℝ} (h:Much x 1 y):Grow y x 1:=
 Grow.base_of_le ((Grow.base_of_le le_rfl).trans_much h).abs_lt.le
private lemma qs108:QS 509999999≤SlackS 600000000:=
 (QS_cmp _).1.change ((gc (Q_Slack_gap _)).change (SlackS_cmp _).2)
theorem Playhouse.mesh (z:Playhouse) (v:View):MeshParameters (z.raw v):=
 ⟨le_trans (by norm_num) z.size.bound_K0.1,by
  change (SlackS 600000000).Mod z.sound.bar
  rw [z.sound.facts.1]
  exact (QS_strictMono.monotone (by decide:300000000≤509999999)).trans qs108⟩
theorem Playhouse.mesh_finish (z:Playhouse):MeshParameters z.finish:=
 ⟨le_trans (by norm_num) z.size.bound_K0.1,by
  change (SlackS 600000000).Mod z.sound.bar
  rw [z.sound.facts.1]
  exact (QS_strictMono.monotone (by decide:300000000≤509999999)).trans qs108⟩
theorem Playhouse.rebate (z:Playhouse) (v:View):
  letI:(z.raw v).G.Light (z.raw v).primes:=(z.raw v).g_small
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (Ej 12) ((z.gauge v).δ.val) 1):=by
 have:=(z.raw v).g_small
 rw [δ]
 have e:Grow v.level.v (Ej 12) 1:=chorusBound9 v.range.1
 have h:Much (Ej 12) (Ej 15)⁻¹ 1:=by
  intro k
  apply Ej_gap (by decide:12<15)
  simpa only [one_mul,inv_mul_cancel₀ (zero_lt_two.trans_le (Ej_two_le 15)).ne'] using k.mul (Grow.refl (Ej 15))
 have b:=Much.add (x:=(v.level.res (Ej 15)⁻¹).val-(Ej 15)⁻¹) (fun k=>AlmostEq.symm (Scale.res_approx (h.grow.change e)) (k.change e)) h
 rwa [sub_add_cancel] at b
theorem Playhouse.width_mod (z:Playhouse):
 z.finish.G.Mod (StageSize.rolls:(fixed Real)):=((gc (Q_gap (by decide:500000000<509999999))).change (QS_cmp _).2).change qs108
end EllipticRank.Casting
namespace EllipticRank.Casting
open RankCircuits Square
open NSA HX ScaleSeq Growth
open FQ Flux Performance
namespace Playhouse
variable (z:Playhouse)
open Transfer.Prog ShelfModel
private lemma om8 (u:FQ.Input) {j:Stage} {t:Sample→FQ.Frame} (h:Rep j u.f t):
 Rep j u.Ω (fun i=>(t i).toPalette.roll.Ω):=
 rep_readType _ _ _ _ (zv h)
private lemma rollEq8 (p:Production):p.frame.toPalette.roll=p.roll:=by
 change p.script.roll=p.roll
 rfl
private lemma cardinal8 (p:Production):Nat.card p.frame.toPalette.roll.Ω=2^(p.bits+1):=by
 rw [rollEq8,Nat.card_eq_fintype_card]
 exact Inv.Roll.card_dyadic _
instance regime:Regime (z.input .high) where
 high:=le_rfl
 discount:=(z.coin .high).1.ge
 lip_bound:=by rw [(z.coin .high).2];exact (EjS_cmp 16).2
 roll:=by
  rw [EjN,← z.bits]
  obtain ⟨j,t,h⟩:=exists_rep_hy z.p
  apply ((rep_hcard (om8 (z.input .high) (t:=fun i=>(t i).frame) (mapH_rep h Production.frame))).eq_iff (ppow (rep_std j (2:ℕ)) (pa (mapH_rep h (fun p=>p.bits)) (po j)))).mpr
  exact Filter.Eventually.of_forall fun i=>cardinal8 (t i)
 age:=by
  exact Grow.of_abs_le ((Grow.base_of_le le_rfl).trans_much (Slack_horizon_gap (i:=680000000) (by decide))).abs_lt.le
instance rollSmall:(z.input .high).G.Small (z.input .high).Ω where
 finite:=by
  obtain ⟨j,t,h⟩:=exists_rep_hy z.p
  exact ⟨(rep_finite (om8 (z.input .high) (t:=fun i=>(t i).frame) (mapH_rep h Production.frame))).mpr (Filter.Eventually.of_forall fun _=>inferInstance)⟩
 mod:=by rw [Regime.roll];exact (gc (Ej_gap (by decide:30<50))).change (EjS_cmp 50).2
private theorem book8:Book (z.input .high)=mapH z.p (fun P=>P.frame.C.Key→Prop):=by
 obtain ⟨j,t,h⟩:=exists_rep_hy z.p
 have b:Rep j (Book (z.input .high)) (fun i=>(t i).frame.C.Key→Prop):=
  rep_readType _ _ _ _ (zv (mapH_rep h Production.frame))
 exact b.unique (mapH_rep h _)
abbrev pool:Pool (z.input .high) where
 book:=valH z.p (fun P=>⟨_,P.eligible⟩) z.book8
 rich:=by
  obtain ⟨j,t,h⟩:=exists_rep_hy z.p
  have b:=read108 (fun P=>P.frame.C.Key→Prop) (fun P=>P.eligible) z.book8 h
  exact (tr_readProp _ _ _ _ (zp (zv (mapH_rep h Production.frame)) b)).mpr
   (Filter.Eventually.of_forall fun i=>(t i).rich)
 small:=z.rollSmall
set_option maxHeartbeats 1000000 in
private lemma pair8 (u:FQ.Input) (a:u.Reg) {j:Stage} {v:Sample→FQ.Frame}
 {b:∀ i,Gems.Shape (v i).g} (p:Rep j u.f v) (q:Rep j a.val b):
 Rep j (u.pair a a).val (fun i=>Gems.Shape.prod (b i) (b i)):=by
 change Rep j (u.pairShape a.val a.val) _
 unfold Input.pairShape
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (zv (D:=fun _=>FQ.Frame) (I:=fixed FQ.Frame) p) q) q)
set_option maxHeartbeats 1800000 in
def paint (k:(z.showing .high).U):
  z.pool.Paint (@Knobs.prod (z.input .high).knobs (z.rawWire .high) (z.rawWire .high)) where
 src:=(z.showing .high).pairWire
 batch:=(z.showing .high).note ((z.showing .high).mask k)
 trap:=(z.showing .high).pairWire
 out:=((z.showing .high).pick 0).prod ((z.showing .high).pick 0)
 lock:=0
 fine:=(z.showing .high).fine_note _
 allowed:=by
  obtain ⟨_,j,t,g,u⟩:=(pairH_exists z.p (fun P=>P.U) k rfl).choose_spec
  have h:Rep j z.p (fun i=>(t i).1):=(pairH_exists z.p (fun P=>P.U) k rfl).choose_spec.1 ▸ mapH_rep g Sigma.fst
  have f:Rep j (z.input .high).f (fun i=>(t i).1.frame):=mapH_rep h Production.frame
  have r:Rep j (z.showing .high).padWire.val (fun i=>(t i).1.Stereo (t i).1.shard):=by
   exact zr (zv (D:=fun _=>Production) (I:=fixed Production) h)
  have a:Rep j (z.showing .high).pairWire.val (fun i=>Gems.Shape.prod ((t i).1.Stereo (t i).1.shard) ((t i).1.Stereo (t i).1.shard)):=
   pair8 (z.input .high) (z.showing .high).padWire (v:=fun i=>(t i).1.frame)
    (b:=fun i=>(t i).1.Stereo (t i).1.shard) f r
  have m:Rep j ((z.showing .high).mask k) (fun i=>(.mask (some (t i).2):(t i).1.script.Mark)):=by
   exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) h) u)
  have n:Rep j ((z.showing .high).note ((z.showing .high).mask k))
    (fun i=>(t i).1.script.note (t i).1.shard (.mask (some (t i).2))):=by
   exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) h) m)
  have b:=read108 (fun P=>P.frame.C.Key→Prop) (fun P=>P.eligible) z.book8 h
  apply (tr_readProp _ _ _ _ (zp (zp (zp (zv f) a) n) b)).mpr
  exact Filter.Eventually.of_forall fun _ _=>⟨_,rfl⟩
set_option maxHeartbeats 700000 in
theorem legal_paint:Legal z.paint:=by
 have h:Legal (z.showing .high).mask:=by
  unfold Performance.mask
  refine legal_fun fun J _ ht=>?_
  apply NSA.Transfer.Prog.plot_read
  exact NSA.Transfer.Prog.plot_push _ _ (legal_auto _ J) ht
 have n:Legal (z.showing .high).note:=by
  unfold Performance.note
  refine legal_fun fun J _ ht=>?_
  apply NSA.Transfer.Prog.plot_read
  exact NSA.Transfer.Prog.plot_push _ _ (legal_auto _ J) ht
 exact legal_fun fun I _ t=>⟨legal_auto (z.showing .high).pairWire I,n.map (h.map t),
  legal_auto (z.showing .high).pairWire I,
  legal_auto (((z.showing .high).pick 0).prod ((z.showing .high).pick 0)) I,
  legal_auto (0:(z.input .high).Map (z.showing .high).pairWire (z.showing .high).pairWire) I⟩
theorem read_paint (k):
  (z.paint k).read (z.fuel .high).toMill=z.pins .high k:=by
 let t:=z.traceMask .high k
 have e:t.ker (0:(z.input .high).knobs.Arr _ (z.showing .high).pairWire)=t:=by
  apply Zone.ext; intro; simp
 exact congrArg (fun m=>m.image (((z.showing .high).pick 0).prod ((z.showing .high).pick 0))) e
end Playhouse
end EllipticRank.Casting
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
open scoped Classical
def button (s:z.Scalar):(HX.Hom (z.hall m) (z.hall m)):=
 if z.Admits s then (z.hall m).byMap (z.hall m) (z.slot s) else 0
set_option maxHeartbeats 670000 in
theorem legal_button:Legal (z.button m):=by
 have l:Legal z.slot:=by
  unfold slot
  refine legal_fun fun J _ ht=>?_
  apply NSA.Transfer.Prog.plot_read
  exact NSA.Transfer.Prog.plot_push _ _ (legal_auto _ J) ht
 refine legal_fun fun I _ h=>?_
 unfold button
 apply plot_ite
 · unfold Admits Housing.Stencil.Admits
   exact Transfer.Prog.plot_readProp _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ _) h)
 · exact (((((HX.Obj.legal_byMap I).app (legal_auto (z.hall m) I)).app (legal_auto (z.hall m) I)).app
    (plot_proof fun _=>z.instWholeHall m)).app (plot_proof fun _=>z.instWholeHall m)).app (l.map h)
 · exact legal_auto _ I
theorem button_eq {s} (hs:z.Admits s):
 z.button m s=(z.hall m).byMap (z.hall m) (z.slot s):=ite_eq_left hs
theorem button_invalid {s} (hs: ¬ z.Admits s):z.button m s=0:=ite_eq_right hs
end EllipticRank.Casting.Performance
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
def identity:z.Scalar:=Housing.Stencil.Identity z.env z.stock
def mul (u v:z.Scalar):z.Scalar:=Housing.Stencil.Mul z.env z.stock u v
def plus (u v:z.Scalar):z.Scalar:=Housing.Stencil.Plus z.env z.stock u v
open Transfer.Prog ShelfModel
private lemma shape8 {j:ShelfModel.Stage} {a:Sample→Production} (h:Rep j z.p a):
 Rep j z.padWire.val (fun i=>(a i).Stereo (a i).shard):=by
 exact zr (zv (D:=fun _=>Production) (I:=fixed Production) h)
omit [z.Airy] in
private lemma stk8 {j:ShelfModel.Stage} {a:Sample→Production} (h:Rep j z.p a):
 Rep j z.stock (fun i=>(a i).stock):=by
 exact zr (zv (D:=fun _=>Production) (I:=fixed Production) h)
private lemma sc8:z.Scalar=mapH z.p (fun P=>P.stock.Scalar):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy z.p
 have e:Rep j z.Scalar (fun i=>(a i).stock.Scalar):=
  rep_readType _ _ _ _ (zp (zv (D:=fun _=>Housing.Env) (I:=fixed Housing.Env) (mapH_rep h (fun p=>p.dial.toEnv))) (z.stk8 h))
 exact e.unique (mapH_rep h _)
private lemma slot8 {j:ShelfModel.Stage} {a:Sample→Production} {u:z.Scalar} {b:∀ i,(a i).stock.Scalar}
 (h:Rep j z.p a) (k:Rep j u b):Rep j (z.slot u) (fun i=>(a i).stage.slotMul (a i).shard (b i)):=by
 exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) h) k)
set_option maxHeartbeats 2100000 in
private lemma buttons8 (u v:z.Scalar):
 z.Admits z.identity∧ z.slot z.identity=Knobs.id _∧
 z.slot (z.plus u v)=z.slot u+z.slot v∧
 (z.Admits u→z.Admits v→z.Admits (z.mul u v)∧z.slot (z.mul u v)=(z.slot u).comp (z.slot v)):=by
 obtain ⟨j,t,r⟩:=exists_rep_hy z.p
 have d:Rep j z.Scalar (fun i=>(t i).stock.Scalar):=z.sc8 ▸ mapH_rep r (fun P=>P.stock.Scalar)
 obtain ⟨q,U,x⟩:=d.exists_rep u
 obtain ⟨l,V,y⟩:=(d.reidx q).exists_rep v
 let a:=fun i=>t (q (l i))
 have h:Rep l.stage z.p a:=(r.reidx q).reidx l
 have w:=x.reidx l
 have e:Rep l.stage z.env (fun i=>(a i).dial.toEnv):=mapH_rep h _
 have s:=models_push _ (fun r=>Housing.Stock (Housing.Env.d r.2)) (Housing.Stencil.Stocks z.env) _ z.stock _ _
  (zv (D:=fun _=>Housing.Env) (I:=fixed Housing.Env) e) (z.stk8 h)
 have T {u:z.Scalar} {b:∀ i,(a i).stock.Scalar} (p:Rep l.stage u b):
   Transfer.Tr l.stage (z.Admits u) (fun i=>Housing.Scalar (a i).stock (b i)):=
  tr_readProp _ _ _ _ (zp s p)
 have f:Rep l.stage z.identity (fun i=>(a i).stock.identity):=zr s
 have g:Rep l.stage (z.plus u v) (fun i=>U (l i)+V i):=zr (zp (zp s w) y)
 have k:Rep l.stage (z.mul u v) (fun i=>(a i).stock.mul (U (l i)) (V i)):=zr (zp (zp s w) y)
 obtain ⟨i,b,c⟩:=Playhouse.ri z.input z.padWire (d:=fun i=>(a i).frame)
  (a:=fun i=>(a i).Stereo (a i).shard) (mapH_rep h Production.frame) (z.shape8 h) (z.slot8 h w) (z.slot8 h y)
 refine ⟨(T f).mpr (Filter.Eventually.of_forall fun _=>Housing.Scalar.identity),
  ((z.slot8 h f).eq_iff i).mpr (Filter.Eventually.of_forall fun j=>(a j).stage.slotMul_identity _),
  ((z.slot8 h g).eq_iff b).mpr (Filter.Eventually.of_forall fun j=>(a j).stage.slotMul_add ..),?_⟩
 intro hu hv
 have m:=((T w).mp hu).and ((T y).mp hv)
 exact ⟨(T k).mpr (m.mono fun _ e=>e.1.mul e.2),((z.slot8 h k).eq_iff c).mpr
  (m.mono fun j e=>(a j).stage.slotMul_mul _ e.1 e.2 (e.1.mul e.2))⟩
theorem button_id:
  z.button m z.identity=.id _:=by
 obtain ⟨this,e,_⟩:=z.buttons8 z.identity z.identity
 rw [z.button_eq m this,e]
 exact byMap_id _
theorem button_mul {u v} (hu:z.Admits u) (hv:z.Admits v):
  z.button m (z.mul u v)=(z.button m u).comp (z.button m v):=by
 obtain ⟨h,e⟩:=(z.buttons8 u v).2.2.2 hu hv
 rw [z.button_eq m h,z.button_eq m hu,z.button_eq m hv,e]
 exact byMap_comp (z.hall m) (z.hall m) (z.hall m) (z.slot v) (z.slot u)
theorem button_add {u v} (hu:z.Admits u) (hv:z.Admits v)
  (h:z.Admits (z.plus u v)):
  z.button m (z.plus u v)=z.button m u+z.button m v:=by
 have e:=(z.buttons8 u v).2.2.1
 rw [z.button_eq m h,z.button_eq m hu,z.button_eq m hv,e]
 exact byMap_add (z.hall m) (z.hall m) (z.slot u) (z.slot v)
abbrev channel (a:z.Lane):(HX.Hom (z.hall m) (z.hall m)):=
 (z.hall m).byMap _ (z.lane a)
set_option maxHeartbeats 1350000 in
theorem button_lane (u a):
  (z.channel m a).comp (z.button m u)=(z.button m u).comp (z.channel m a):=by
 by_cases hu:z.Admits u
 · have e:(z.slot u).comp (z.lane a)=(z.lane a).comp (z.slot u):=by
    obtain ⟨j,t,h⟩:=exists_rep_hy z.p
    have d:Rep j z.Scalar (fun i=>(t i).stock.Scalar):=z.sc8 ▸ mapH_rep h (fun P=>P.stock.Scalar)
    obtain ⟨q,U,k⟩:=d.exists_rep u
    have l:Rep q.stage z.Lane (fun i=>(t (q i)).stage.D→(t (q i)).stage.D→ℤ):=
     mapH_rep (h.reidx q) (fun p=>p.stage.D→p.stage.D→ℤ)
    obtain ⟨r,A,w⟩:=l.exists_rep a
    let b:=fun i=>t (q (r i))
    have p:Rep r.stage z.p b:=(h.reidx q).reidx r
    have m:=z.slot8 p (k.reidx r)
    have n:Rep r.stage (z.lane a) (fun i=>(b i).stage.laneMul (b i).shard (A i)):=by
     exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) p) w)
    exact ((Playhouse.ri z.input z.padWire (d:=fun i=>(b i).frame) (a:=fun i=>(b i).Stereo (b i).shard)
     (mapH_rep p Production.frame) (z.shape8 p) m n).2.2.eq_iff (Playhouse.ri z.input z.padWire (d:=fun i=>(b i).frame) (a:=fun i=>(b i).Stereo (b i).shard)
     (mapH_rep p Production.frame) (z.shape8 p) n m).2.2).mpr (Filter.Eventually.of_forall fun i=>(b i).stage.slot_lane_comm ..)
   rw [z.button_eq m hu,channel,←byMap_comp (z.hall m) (z.hall m) (z.hall m) (z.slot u) (z.lane a),
    ←byMap_comp (z.hall m) (z.hall m) (z.hall m) (z.lane a) (z.slot u)]
   exact congrArg (fun h=>byMap (z.hall m) (z.hall m) h) e.symm
 ·apply Hom.ext;intro; simp [z.button_invalid m hu]
end EllipticRank.Casting.Performance
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
private lemma eps8 {x e:Hy ℝ} {g:Scale} (h:g.Tiny e):AlmostLE g.v (x+e) x:=by
 have b:AlmostEq g.v (x+e) x:=by rwa [AlmostEq,add_sub_cancel_left]
 exact b.le
open Transfer.Prog ShelfModel
omit [z.Airy] in
private lemma tb8:z.Table=mapH z.p (fun P=>P.stock.Table):=by
 obtain ⟨j,a,h⟩:=exists_rep_hy z.p
 have e:Rep j z.Table (fun i=>(a i).stock.Table):=
  rep_readType _ _ _ _ (zp (zv (D:=fun _=>Housing.Env) (I:=fixed Housing.Env) (mapH_rep h (fun p=>p.dial.toEnv))) (z.stk8 h))
 exact e.unique (mapH_rep h _)
omit [z.Airy] in
private lemma gate8 {j:ShelfModel.Stage} {t:Sample→Production} {x:z.Table} {u:∀ i,(t i).stock.Table}
 (h:Rep j z.p t) (b:Rep j x u):
 Rep j (z.gate x) (fun i=>(.gate (u i):(t i).script.Mark)):=by
 exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) h) b)
private lemma note8 {j:ShelfModel.Stage} {t:Sample→Production} {x:z.Mark} {u:∀ i,(t i).script.Mark}
 (h:Rep j z.p t) (b:Rep j x u):
 Rep j (z.note x) (fun i=>(t i).script.note (t i).shard (u i)):=by
 exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) h) b)
private lemma proj8 (u:FQ.Input) (a:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {b:∀ i,Shape (v i).g} (p:Rep j u.f v) (q:Rep j a.val b):
 Rep j (@Knobs.fst u.knobs a a) (fun i=>Lyric.fst (S:=b i))∧
 Rep j (@Knobs.snd u.knobs a a) (fun i=>Lyric.snd (S:=b i)):=
 ⟨zr (zp (zp (zv p) q) q),zr (zp (zp (zv p) q) q)⟩
private lemma fee8 (u:FQ.Input) (a b:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {A B:∀ i,Shape (v i).g} {x:u.Ore a} {f:u.Map a b} {w:Oracle.Worlds}
 {X:∀ i,Bundle (v i).C (A i)} {F:∀ i,(A i).Hom (B i)} {W:Sample→Oracle.World}
 (p:Rep j u.f v) (q:Rep j a.val A) (r:Rep j b.val B)
 (h:Rep j x X) (k:Rep j f F) (l:Rep j w W):
 Rep j (u.feeMap x f w) (fun i=>(v i).feeMap (X i) (F i) (W i)):=
 rep_ieval (rep_std _ Oracle.World) (rep_std _ ℝ)
  (zr (zp (zp (zp (zp (zv p) q) r) h) k)) l
set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4096 in
private lemma voice8 {a:z.Table} (ha:z.Valid a) {w:Oracle.Worlds} (hw:z.input.Good w) (tol:Hy ℝ):
 (z.volume≤z.input.feeMap (z.note (z.gate a)) (@Knobs.fst z.input.knobs z.padWire z.padWire) w+z.s)∧
 (0≤tol→z.Ready tol a→z.volume≤z.input.feeMap (z.note (z.gate a)) (@Knobs.snd z.input.knobs z.padWire z.padWire) w+(tol*z.volume+z.s)):=by
 obtain ⟨j,Y,W,h0,h1⟩:=pair_rep_hy z.p w
 have t:Rep j z.Table (fun i=>(Y i).stock.Table):=z.tb8 ▸ mapH_rep h0 (fun P=>P.stock.Table)
 obtain ⟨r,U,hu⟩:=t.exists_rep a
 obtain ⟨q,E,he⟩:=(rep_std r.stage ℝ).exists_rep tol
 let P:=fun i=>Y (r (q i))
 have h:Rep q.stage z.p P:=(h0.reidx r).reidx q
 have f:Rep q.stage z.input.f (fun i=>(P i).frame):=mapH_rep h Production.frame
 have g:=z.shape8 h
 have g2:=Playhouse.pair8 z.input z.padWire (v:=fun i=>(P i).frame)
  (b:=fun i=>(P i).Stereo (P i).shard) f g
 have m:=z.note8 h (z.gate8 h (hu.reidx q))
 have v:=mapH_rep h (fun P=>(P.Stereo P.shard).vol)
 have s:=mapH_rep h (fun P=>P.dial.s)
 have w':=(h1.reidx r).reidx q
 have l:=proj8 z.input z.padWire (v:=fun i=>(P i).frame) (b:=fun i=>(P i).Stereo (P i).shard) f g
 have b:=models_push _ (fun r=>Housing.Stock (Housing.Env.d r.2)) (Housing.Stencil.Stocks z.env) _ z.stock _ _
  (zv (D:=fun _=>Housing.Env) (I:=fixed Housing.Env) (mapH_rep h (fun p=>p.dial.toEnv))) (z.stk8 h)
 have k:=(tr_readProp _ _ _ _ (zp (zv f) w')).mp hw
 constructor
 ·apply (ple v (pa (fee8 z.input z.pairWire z.padWire f g2 g m l.1 w') s)).mpr
  filter_upwards [k,(tr_readProp _ _ _ _ (zp b (hu.reidx q))).mp ha] with i y x
  exact (((P i).voice y).graph _ x).2
 ·intro nn ht
  apply (ple v (pa (fee8 z.input z.pairWire z.padWire f g2 g m l.2 w') (pa (pm he v) s))).mpr
  filter_upwards [k,(ple (pz _) he).mp nn,(tr_readProp _ _ _ _ (zp (zp b he) (hu.reidx q))).mp ht] with i y l x
  exact ((P i).voice y).active _ _ l x
theorem gate_isGraph {a} (ha:z.Valid a):
  (z.line m (z.gate a)).IsGraph ⊤:=by
 apply Chime.isGraph
 ·rw [← Sub.dim_zone,dim_hall]
  have:=z.dim_line m (z.gate a)
  rw [rate_gate] at this
  exact (Scale.res_eq this).symm.le
 ·rw [dim_hall,zone_line]
  apply m.le_dim_image (z.fine_note _)
  intro w hw
  have:z.volume≤z.input.feeMap (z.note (z.gate a)) (Chime.fst (V:=z.hall m)) w+z.s:=by
   change z.volume≤z.input.feeMap (z.note (z.gate a)) (@Knobs.fst z.input.knobs z.padWire z.padWire) w+z.s
   exact (z.voice8 ha hw 0).1
  exact (AlmostEq.symm (Scale.res_approx z.dimensions.2.2.2)).le.trans
   ((AlmostLE.of_le this).trans (eps8 (g:=z.G) z.s_size.2))
open scoped Classical
def play (a:z.Table):(HX.Hom (z.hall m) (z.hall m)):=
 if h:z.Valid a then (z.line m (z.gate a)).toHom (z.gate_isGraph m h) else 0
set_option maxHeartbeats 750000 in
theorem legal_play:Legal (z.play m):=by
 have g:Legal z.gate:=by
  unfold gate
  refine legal_fun fun J _ ht=>?_
  apply NSA.Transfer.Prog.plot_read
  exact NSA.Transfer.Prog.plot_push _ _ (legal_auto _ J) ht
 refine legal_fun fun I _ h=>?_
 unfold play
 apply plot_dite
 · unfold Valid Housing.Stencil.Valid
   exact Transfer.Prog.plot_readProp _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ _) h)
 · exact plot_fun fun _ r _ _=>(z.legal_line m).map (g.map (h.reindex r))
 · exact plot_fun fun J _ _ _=>legal_auto _ J
theorem graph_play {a} (ha:z.Valid a):
 (z.play m a).graph=z.line m (z.gate a):=by simp [play,ha]
theorem play_invalid {a} (ha: ¬ z.Valid a):z.play m a=0:=dite_eq_right ha
theorem play_active {a tol} (h:z.Ready tol a) (nn:0≤tol) (mod:z.G.Mod tol):
  (z.play m a).ker.dim≤z.G.res tol*(z.hall m).dim:=by
 apply Chime.active
 rw [z.graph_play m (z.ready_valid h),zone_line,dim_hall]
 rw [← sub_le_iff_le_add]
 apply m.le_dim_image (z.fine_note _)
 intro w hw
 have:z.volume≤z.input.feeMap (z.note (z.gate a)) (Chime.snd (V:=z.hall m)) w+
   (tol*z.volume+z.s):=by
  change z.volume≤z.input.feeMap (z.note (z.gate a)) (@Knobs.snd z.input.knobs z.padWire z.padWire) w+_
  exact (z.voice8 (z.ready_valid h) hw tol).2 nn h
 have l:=z.dimensions.2.2.2
 rw [←Scale.res_mul mod l,←Scale.res_sub l (mod.mul l)]
 rw [add_left_comm] at this
 exact (AlmostEq.symm (Scale.res_approx (l.sub (mod.mul l)))).le.trans
  ((AlmostLE.of_le (sub_le_iff_le_add'.mpr this)).trans (eps8 (g:=z.G) z.s_size.2))
end EllipticRank.Casting.Performance
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
abbrev Tune:=z.input.Genre z.padWire
open ShelfModel
omit [z.Airy] in
private lemma gg8 {j:ShelfModel.Stage} {u:Sample→Production} (h:Rep j z.p u):
 Rep j z.input.g (fun i=>(u i).stage.g (u i).shard):=
 Lift.rep_map (fun f:FQ.Frame=>f.g) (mapH_rep h Production.frame)
omit [z.Airy] in
private lemma gg9:z.input.shapes=mapH z.input.g (fun g=>Shape g):=by
 obtain ⟨j,t,h⟩:=exists_rep_hy z.p
 have f:Rep j z.input.f (fun i=>(t i).frame):=mapH_rep h Production.frame
 have a:Rep j z.input.shapes (fun i=>Shape (t i).frame.g):=Transfer.Prog.rep_readType _ _ _ _ (zv f)
 exact a.unique (mapH_rep (z.gg8 h) (fun g=>Shape g))
private lemma genreR8 (u:FQ.Input) (a:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {B:∀ i,Shape (v i).g} (h:Rep j u.f v) (r:Rep j a.val B):
 Rep j (u.Genre a) (fun i=>Lyric (B i)):=
 Transfer.Prog.rep_readType _ _ _ _ (zp (zv h) r)
private lemma chordR8 (u:FQ.Input) (a:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {B:∀ i,Shape (v i).g} {l:u.Genre a} {L:∀ i,Lyric (B i)}
 (h:Rep j u.f v) (r:Rep j a.val B) (w:Rep j l L):
 Rep j (u.chord l) (fun i=>(L i).chord):=
 zr (zp (zp (zv h) r) w)
private lemma tu8:z.Tune=mapH z.p (fun P=>Lyric (P.Stereo P.shard)):=by
 obtain ⟨j,u,h⟩:=exists_rep_hy z.p
 have f:Rep j z.input.f (fun i=>(u i).frame):=mapH_rep h Production.frame
 have r:Rep j z.Tune (fun i=>Lyric ((u i).Stereo (u i).shard)):=
  genreR8 z.input z.padWire (v:=fun i=>(u i).frame) (B:=fun i=>(u i).Stereo (u i).shard) f (z.shape8 h)
 exact r.unique (mapH_rep h (fun P=>Lyric (P.Stereo P.shard)))
set_option maxHeartbeats 1550000 in
set_option maxRecDepth 4096 in
private abbrev seed8 (w:Oracle.Worlds) (l:z.Tune) (x y:z.Mark)
  (a b c d:z.Table) (e:(fixed Real)):=
 let R0:=zipH z.p w
 have t0 (g:Production→Type):mapH R0 (fun t=>g t.1)=mapH z.p g:=mapH_fst z.p w g
 let R1:=pairH R0 (fun t=>Lyric (t.1.Stereo t.1.shard)) l (z.tu8.trans (t0 (fun P=>Lyric (P.Stereo P.shard))).symm)
 have t1 (g:Production→Type):mapH R1 (fun t=>g t.1.1)=mapH z.p g:=
  (mapH_pair R0 (fun t=>Lyric (t.1.Stereo t.1.shard)) l (z.tu8.trans (t0 (fun P=>Lyric (P.Stereo P.shard))).symm) (fun t=>g t.1)).trans (t0 g)
 let R2:=pairH R1 (fun t=>t.1.1.script.Mark) x (t1 (fun P=>P.script.Mark)).symm
 have t2 (g:Production→Type):mapH R2 (fun t=>g t.1.1.1)=mapH z.p g:=
  (mapH_pair R1 (fun t=>t.1.1.script.Mark) x (t1 (fun P=>P.script.Mark)).symm (fun t=>g t.1.1)).trans (t1 g)
 let R3:=pairH R2 (fun t=>t.1.1.1.script.Mark) y (t2 (fun P=>P.script.Mark)).symm
 have t3 (g:Production→Type):mapH R3 (fun t=>g t.1.1.1.1)=mapH z.p g:=
  (mapH_pair R2 (fun t=>t.1.1.1.script.Mark) y (t2 (fun P=>P.script.Mark)).symm (fun t=>g t.1.1.1)).trans (t2 g)
 let R4:=zipH R3 e
 have t4 (g:Production→Type):mapH R4 (fun t=>g t.1.1.1.1.1)=mapH z.p g:=
  (mapH_fst R3 e (fun t=>g t.1.1.1.1)).trans (t3 g)
 let R5:=pairH R4 (fun t=>t.1.1.1.1.1.stock.Table) a (z.tb8.trans (t4 (fun P=>P.stock.Table)).symm)
 have t5 (g:Production→Type):mapH R5 (fun t=>g t.1.1.1.1.1.1)=mapH z.p g:=
  (mapH_pair R4 (fun t=>t.1.1.1.1.1.stock.Table) a (z.tb8.trans (t4 (fun P=>P.stock.Table)).symm) (fun t=>g t.1.1.1.1.1)).trans (t4 g)
 let R6:=pairH R5 (fun t=>t.1.1.1.1.1.1.stock.Table) b (z.tb8.trans (t5 (fun P=>P.stock.Table)).symm)
 have t6 (g:Production→Type):mapH R6 (fun t=>g t.1.1.1.1.1.1.1)=mapH z.p g:=
  (mapH_pair R5 (fun t=>t.1.1.1.1.1.1.stock.Table) b (z.tb8.trans (t5 (fun P=>P.stock.Table)).symm) (fun t=>g t.1.1.1.1.1.1)).trans (t5 g)
 let R7:=pairH R6 (fun t=>t.1.1.1.1.1.1.1.stock.Table) c (z.tb8.trans (t6 (fun P=>P.stock.Table)).symm)
 have t7 (g:Production→Type):mapH R7 (fun t=>g t.1.1.1.1.1.1.1.1)=mapH z.p g:=
  (mapH_pair R6 (fun t=>t.1.1.1.1.1.1.1.stock.Table) c (z.tb8.trans (t6 (fun P=>P.stock.Table)).symm) (fun t=>g t.1.1.1.1.1.1.1)).trans (t6 g)
 let R8:=pairH R7 (fun t=>t.1.1.1.1.1.1.1.1.stock.Table) d (z.tb8.trans (t7 (fun P=>P.stock.Table)).symm)
 R8
def Echo (w:Oracle.Worlds) (l:z.Tune) (x y:z.Mark)
  (a b c d:z.Table) (e:(fixed Real)):=
 (Truth (mapH (z.seed8 w l x y a b c d e) (fun ρ=>ρ.1.1.1.1.1.1.1.2.Echo (ρ.1.1.1.1.1.1.1.1.1.db ρ.1.1.1.1.1.1.1.1.2) ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 (.gate ρ.1.1.1.2) (.gate ρ.1.1.2) (.gate ρ.1.2) (.gate ρ.2))))
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
abbrev tune (L:Chime (z.hall m)):z.Tune:=z.input.tune (C:=m.C) (V:=z.hall m) L
abbrev choir:=z.input.choir z.padWire
abbrev chord (l:z.Tune):=z.input.chord l
theorem tune_chord (L:Chime (z.hall m)):
 L.matrix=z.chord (z.tune m L):=z.input.tune_chord L
end EllipticRank.Casting.Performance
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
variable {x y:z.Mark} {a b c d:z.Table}
open ShelfModel Transfer.Prog
section
universe u v
variable {A:Type u}
private theorem ds8 {s:Hy A} {F:A→Type v} {I:Obj.{v}} {x:I} {e:I=mapH s F}
 {j:ShelfModel.Stage} {a:Sample→Sigma F} (h:Rep j (pairH s F x e) a):
 Rep j s (fun i=>(a i).1)∧ Rep j x (fun i=>(a i).2):=by
 obtain ⟨u,k,b,r,w⟩:=(pairH_exists s F x e).choose_spec
 refine ⟨u ▸ mapH_rep h Sigma.fst,Eq.trans w ?_⟩
 exact congrArg (GermKit.G.map (fun q:Sigma F=>GermKit.D.mk _ q.2)) ((rep_hy.mp r).symm.trans (rep_hy.mp h))
private theorem zs8 {B:Type v} {x:Hy A} {y:Hy B} {j:ShelfModel.Stage} {a:Sample→A×B}
 (h:Rep j (zipH x y) a):Rep j x (fun i=>(a i).1)∧ Rep j y (fun i=>(a i).2):=by
 obtain ⟨k,t,u,r,w⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 have d:=rep_hy.mp h
 rw [zipH,Equiv.apply_symm_apply,←r,←w] at d
 exact ⟨rep_hy.mpr (r.symm.trans (congrArg (GermKit.G.map Prod.fst) d)),
  rep_hy.mpr (w.symm.trans (congrArg (GermKit.G.map Prod.snd) d))⟩
end
private lemma pair9 (u:FQ.Input) (a b:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {A B:∀ i,Shape (v i).g} (p:Rep j u.f v) (q:Rep j a.val A) (r:Rep j b.val B):
 Rep j (u.pair a b).val (fun i=>Shape.prod (A i) (B i)):=
 zr (zp (zp (zv p) q) r)
private lemma prod8 (u:FQ.Input) (a b:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {A B:∀ i,Shape (v i).g} {x:u.Ore a} {y:u.Ore b}
 {X:∀ i,Bundle (v i).C (A i)} {Y:∀ i,Bundle (v i).C (B i)}
 (p:Rep j u.f v) (q:Rep j a.val A) (r:Rep j b.val B) (h:Rep j x X) (k:Rep j y Y):
 Rep j (u.prodOre x y) (fun i=>(X i).prod (Y i)):=
 zr (zp (zp (zp (zp (zv p) q) r) h) k)
set_option maxHeartbeats 1000000 in
private lemma ch8 {j:ShelfModel.Stage} {u:Sample→Production} {l:z.Tune}
 {L:∀ i,Lyric ((u i).Stereo (u i).shard)} (h:Rep j z.p u) (w:Rep j l L):
 Rep j (z.chord l) (fun i=>(L i).chord):=by
 have f:Rep j z.input.f (fun i=>(u i).frame):=mapH_rep h Production.frame
 exact chordR8 z.input z.padWire (v:=fun i=>(u i).frame) (B:=fun i=>(u i).Stereo (u i).shard) f (z.shape8 h) w
private def chorus (x y:z.Mark) (a b c d:z.Table):z.input.Ore z.choir:=
 let j u v:=z.input.prodOre (z.note u) (z.note v)
 z.input.prodOre (j x y)
  (z.input.prodOre (j (z.gate a) (z.gate b)) (j (z.gate c) (z.gate d)))
private theorem fine_chorus:z.input.Fine (z.chorus x y a b c d):=by
 unfold chorus; dsimp only
 with_reducible_and_instances repeat' first|apply z.input.fine_prodOre|apply fine_note
private theorem lines_chorus (ha:z.Valid a) (hb:z.Valid b)
  (hc:z.Valid c) (hd:z.Valid d):
  (Chime.lines (z.line m x) (z.line m y) (z.play m a) (z.play m b)
   (z.play m c) (z.play m d)).zone=
   m.ingot (z.chorus x y a b c d):=by
 unfold Chime.lines chorus
 rw [z.graph_play m ha,z.graph_play m hb,z.graph_play m hc,z.graph_play m hd]
 dsimp only
 rw [m.prod_ingot,m.prod_ingot,m.prod_ingot,m.prod_ingot,m.prod_ingot]
 ·rfl
 all_goals with_reducible_and_instances repeat' first|apply z.input.fine_prodOre|apply fine_note
def pulse (w:Oracle.Worlds) (x:z.Mark):(fixed Real):=(mapH (pairH (zipH (z.p) (w)) (fun ρ=>ρ.1.script.Mark) (x) (by first | rfl|exact (mapH_fst z.p w (fun P=>P.script.Mark)).symm)) (fun ρ=>(ρ.1.1.db ρ.1.2).rate ρ.2))
set_option maxHeartbeats 1800000 in
omit [z.Airy] in
private lemma rateR8 {j:ShelfModel.Stage} {P:Sample→Production} {x:z.Mark}
 {X:∀ i,(P i).script.Mark} (p:Rep j z.p P) (l:Rep j x X):
 Rep j (z.rate x) (fun i=>(P i).frame.rate (.key (.mark (X i)))):=by
 dsimp only [rate,Pin21.Image.pick,Pin21.im,Pin21.ad,Pin21.extend]
 exact Transfer.Prog.rep_read (Σ r:(Σ _:Unit,Production),r.2.script.Mark) (fun _=>ℝ)
  (fun t=>t.1.2.frame.rate (.key (.mark t.2))) _ (fixed ℝ) _ (fun i=>⟨⟨(),P i⟩,X i⟩)
  (Transfer.Prog.models_push (Σ _:Unit,Production) (fun t=>t.2.script.Mark) z.Mark _ x
   (fun i=>⟨(),P i⟩) X (zv (D:=fun _=>Production) (I:=fixed Production) p) l)
set_option maxHeartbeats 1700000 in
omit [z.Airy] in
theorem pulse_ok (w x):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.pulse w x) (z.rate x)):=by
 have:z.pulse w x≤z.rate x+z.input.M⁻¹:=by
  obtain ⟨_,j,t,u,l⟩:=(pairH_exists (zipH z.p w) (fun q=>q.1.script.Mark) x
   (mapH_fst z.p w (fun P=>P.script.Mark)).symm).choose_spec
  have e':mapH (pairH (zipH z.p w) (fun q=>q.1.script.Mark) x
    (mapH_fst z.p w (fun P=>P.script.Mark)).symm) (fun q=>q.1.1)=z.p:=by
   exact (mapH_pair (zipH z.p w) (fun q=>q.1.script.Mark) x
    (mapH_fst z.p w (fun P=>P.script.Mark)).symm Prod.fst).trans ((mapH_fst z.p w id).trans (mapH_id _))
  have p:Rep j z.p (fun i=>(t i).1.1):=e' ▸ mapH_rep u (fun q=>q.1.1)
  have m:Rep j z.input.f (fun i=>(t i).1.1.frame):=mapH_rep p Production.frame
  have k:Rep j z.input.M (fun i=>((t i).1.1.dial.I.M:ℝ)):=mapH_rep m (fun f=>(f.s.M:ℝ))
  have i:Rep j z.input.M⁻¹ (fun i=>((t i).1.1.dial.I.M:ℝ)⁻¹):=by
   rw [←one_div];simpa only [one_div] using pd (po j) k
  have rx:Rep j (z.rate x) (fun i=>(t i).1.1.frame.rate (.key (.mark (t i).2))):=
   z.rateR8 p l
  exact (ple (mapH_rep u (fun q=>(q.1.1.db q.1.2).rate q.2)) (pa rx i)).mpr
    (Filter.Eventually.of_forall fun i=>(t i).1.1.on_rate ..)
 refine (AlmostLE.of_le this).trans (eps8 (g:=z.G) ?_)
 obtain ⟨u,v,t⟩:=z.input.g_size
 have e:Much z.G.v 1 z.input.M:=Much.trans_grow v (Grow.of_abs_le ((abs_of_nonneg u).le.trans (t.trans (le_abs_self _))))
 have d:z.input.M≠0:=by intro r;rw [r] at e;exact e (Grow.of_abs_le (by simp))
 intro k
 apply e
 simpa only [one_mul,inv_mul_cancel₀ d] using k.mul (Grow.refl z.input.M)
set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
private theorem fee_echo {l:z.Tune} {w e}
  (h:z.Echo w l x y a b c d e):
  z.input.feeMap (z.chorus x y a b c d) (z.chord l) w≤
   4*z.volume+z.pulse w y+e:=by
 obtain ⟨j,V,g⟩:=exists_rep_hy (z.seed8 w l x y a b c d e)
 have m:=(rep_truth (mapH_rep g (fun ρ=>ρ.1.1.1.1.1.1.1.2.Echo (ρ.1.1.1.1.1.1.1.1.1.db ρ.1.1.1.1.1.1.1.1.2) ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 (.gate ρ.1.1.1.2) (.gate ρ.1.1.2) (.gate ρ.1.2) (.gate ρ.2)))).mp h
 unfold seed8 at g
 try dsimp only at g
 obtain ⟨g7,rd⟩:=ds8 g
 obtain ⟨g6,rc⟩:=ds8 g7
 obtain ⟨g5,rb⟩:=ds8 g6
 obtain ⟨g4,ra⟩:=ds8 g5
 obtain ⟨g3,re⟩:=zs8 g4
 obtain ⟨g2,ry⟩:=ds8 g3
 obtain ⟨g1,rx⟩:=ds8 g2
 obtain ⟨g0,rl⟩:=ds8 g1
 obtain ⟨p,rw⟩:=zs8 g0
 let P:=fun i=>(V i).1.1.1.1.1.1.1.1.1
 have f:Rep j z.input.f (fun i=>(P i).frame):=mapH_rep p Production.frame
 have s:=z.shape8 p
 have d0:=pair9 z.input z.padWire z.padWire f s s
 have d1:=pair9 z.input z.pairWire z.pairWire f d0 d0
 let D:=z.input.pair z.pairWire z.pairWire
 have d2:=pair9 z.input D D f d1 d1
 have h6:=pair9 z.input D (z.input.pair D D) f d1 d2
 have h3:=pair9 z.input D z.pairWire f d1 d0
 have xy:=prod8 z.input z.pairWire z.pairWire f d0 d0 (z.note8 p rx) (z.note8 p ry)
 have ab:=prod8 z.input z.pairWire z.pairWire f d0 d0 (z.note8 p (z.gate8 p ra)) (z.note8 p (z.gate8 p rb))
 have cd:=prod8 z.input z.pairWire z.pairWire f d0 d0 (z.note8 p (z.gate8 p rc)) (z.note8 p (z.gate8 p rd))
 have u:=prod8 z.input D (z.input.pair D D) f d1 d2 xy (prod8 z.input D D f d1 d1 ab cd)
 have k:=fee8 z.input z.choir (z.input.bell z.padWire) f h6 h3 u (z.ch8 p rl) rw
 have y8:=pairH_rep (s:=zipH z.p w) (fun q=>q.1.script.Mark) (I:=z.Mark) (x:=y)
   (mapH_fst z.p w (fun P=>P.script.Mark)).symm g0 ry
 have u8:=mapH_rep y8 (fun q=>(q.1.1.db q.1.2).rate q.2)
 apply (ple k (pa (pa (pm (rep_std j (4:ℝ)) (mapH_rep p (fun P=>(P.Stereo P.shard).vol))) u8) re)).mpr
 exact m.mono fun i t=>le_of_eq_of_le ((P i).on_chorus _ _ _ _ _ _ _ _) t
theorem ensemble {L:Chime (z.hall m)} (ha:z.Valid a) (hb:z.Valid b)
  (hc:z.Valid c) (hd:z.Valid d)
  (h:∀ w,z.input.Good w→
   ∃ e,(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.pulse w y+e) (z.rate y))∧z.Echo w (z.tune m L) x y a b c d e):
  L.Echo (z.line m x) (z.line m y) (z.play m a) (z.play m b) (z.play m c) (z.play m d):=by
 unfold Chime.Echo
 rw [z.lines_chorus m ha hb hc hd,tune_chord,dim_hall]
 apply m.dim_image_le (z.fine_chorus)
 intro w hw
 obtain ⟨e,hp,he⟩:=h w hw
 have t:=z.fee_echo he
 rw [add_assoc] at t
 exact (AlmostLE.of_le t).trans (AlmostLE.add
  (AlmostEq.mul_left (Scale.res_approx z.dimensions.2.2.2)
   (show Grow z.G.v 4 1 from Grow.weaken ⟨2,by norm_num⟩)).le
  (AlmostLE.trans hp (AlmostEq.le (z.dim_line m y))))
theorem quartet {L:Chime (z.hall m)} (ha:z.Valid a) (hb:z.Valid b)
  (hc:z.Valid c) (hd:z.Valid d)
  (h:∀ w,z.input.Good w→
   z.Echo w (z.tune m L) (z.gate a) (z.gate a) a b c d z.s):
  L.Echo (z.play m a).graph (z.play m a).graph
   (z.play m a) (z.play m b) (z.play m c) (z.play m d):=by
 rw [z.graph_play m ha]
 apply z.ensemble m ha hb hc hd
 exact fun w hw=>⟨z.s,(eps8 (g:=z.G) z.s_size.2).trans (z.pulse_ok w (z.gate a)),h w hw⟩
end EllipticRank.Casting.Performance
namespace EllipticRank.Casting
open RankCircuits Square
open NSA HX Growth ScaleSeq
structure Showpiece.Premiere {z:Playhouse} (b:Showpiece z):Prop
  extends b.Ready where
 souvenirs: ∃ t,b.Signed t
 veto:Geo.Veto (Ej 20) (z.showing .high).env (z.showing .high).stock
end EllipticRank.Casting
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
open ShelfModel Transfer.Prog Filter
private lemma add8.{u,v} {A:Type u} {s:Hy A} {j:ShelfModel.Stage} {a:Sample→A}
 (h:Rep j s a) (F:A→Type v) {I:NSA.Obj.{v}} {x:I} {y:∀ i,F (a i)} (l:Rep j x y):
 Rep j (pairH s F x (l.type.unique (mapH_rep h F))) (fun i=>(⟨a i,y i⟩:Sigma F)):=
 pairH_rep F _ h l
private lemma get8.{u,v} {A:Type u} {s:Hy A} {j:ShelfModel.Stage} {a:Sample→A}
 (h:Rep j s a) (F:A→Type v) (f:∀ x,F x) {I:NSA.Obj.{v}} (l:Rep j I (fun i=>F (a i))):
 Rep j (readH s F f (l.unique (mapH_rep h F))) (fun i=>f (a i)):=
 read108 _ _ _ h
private lemma zero8 (u:FQ.Input) (a b:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {A B:∀ i,Shape (v i).g} (p:Rep j u.f v) (q:Rep j a.val A) (r:Rep j b.val B):
 Rep j (0:u.Map a b) (fun i=>(0:(A i).Hom (B i))):=
 zr (zp (zp (zv p) q) r)
private lemma neg8 (u:FQ.Input) (a b:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {A B:∀ i,Shape (v i).g} {x:u.Map a b} {X:∀ i,(A i).Hom (B i)}
 (p:Rep j u.f v) (q:Rep j a.val A) (r:Rep j b.val B) (h:Rep j x X):
 Rep j (-x) (fun i=> -X i):=
 zr (zp (zp (zp (zv p) q) r) h)
private lemma incl8 (u:FQ.Input) (a:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {b:∀ i,Shape (v i).g} (p:Rep j u.f v) (q:Rep j a.val b):
 Rep j (@Knobs.inl u.knobs a a) (fun i=>Lyric.inl (S:=b i))∧
 Rep j (@Knobs.inr u.knobs a a) (fun i=>Lyric.inr (S:=b i))∧
 Rep j (@Knobs.id u.knobs a) (fun i=>(LinearMap.id:(b i).Hom (b i))):=
 ⟨zr (zp (zp (zv p) q) q),zr (zp (zp (zv p) q) q),zr (zp (zv p) q)⟩
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
private lemma tuneCore11 (u:FQ.Input) {C:HX u.G u.sig} {V:C.Obj} {j:ShelfModel.Stage}
 {G:Sample→Gems.Grid} {B:∀ i,Shape (G i)}
 (e:u.shapes=mapH u.g (fun g=>Shape g)) (h:Rep j u.g G) (v:Rep j V.wire.val B)
 {L:Chime V} {U:∀ i,Lyric (B i)}
 (rua:Rep j L.ua (fun i=>(U i).ua))
 (rub:Rep j L.ub (fun i=>(U i).ub))
 (ruc:Rep j L.uc (fun i=>(U i).uc))
 (rac:Rep j L.ac (fun i=>(U i).ac))
 (rx:Rep j L.x (fun i=>(U i).x))
 (ra:Rep j L.a (fun i=>(U i).a))
 (rb:Rep j L.b (fun i=>(U i).b))
 (rc:Rep j L.c (fun i=>(U i).c))
 (rd:Rep j L.d (fun i=>(U i).d))
 {F:Sample→FQ.Frame} (p:Rep j u.f F) (hf:G=fun i=>(F i).g)
 :Rep j (u.tune (C:=C) (V:=V) L) U:=by
 subst G
 exact zr (zp (zp (zp (zp (zp (zp (zp (zp (zp (zp (zv p) v) rua) rub) ruc) rac) rx) ra) rb) rc) rd)
set_option maxHeartbeats 500000 in
private lemma tune8 {j:ShelfModel.Stage} {P:Sample→Production} (h:Rep j z.p P)
 {L:Chime (z.hall m)} {U:∀ i,Lyric ((P i).Stereo (P i).shard)}
 (rua:Rep j L.ua (fun i=>(U i).ua))
 (rub:Rep j L.ub (fun i=>(U i).ub))
 (ruc:Rep j L.uc (fun i=>(U i).uc))
 (rac:Rep j L.ac (fun i=>(U i).ac))
 (rx:Rep j L.x (fun i=>(U i).x))
 (ra:Rep j L.a (fun i=>(U i).a))
 (rb:Rep j L.b (fun i=>(U i).b))
 (rc:Rep j L.c (fun i=>(U i).c))
 (rd:Rep j L.d (fun i=>(U i).d))
 :Rep j (z.tune m L) U:=by
 exact tuneCore11 z.input (C:=m.C) (V:=z.hall m) (L:=L) (U:=U)
  z.gg9 (z.gg8 h) (z.shape8 h) rua rub ruc rac rx ra rb rc rd
  (F:=fun i=>(P i).frame) (mapH_rep h Production.frame) rfl
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private lemma echo8 {j:ShelfModel.Stage} {P:Sample→Production} {w:Oracle.Worlds} {l:z.Tune} {x y:z.Mark}
 {a b c d:z.Table} {e:Hy ℝ} {W:Sample→Oracle.World}
 {L:∀ i,Lyric ((P i).Stereo (P i).shard)} {X Y:∀ i,(P i).script.Mark}
 {A B C D:∀ i,(P i).stock.Table} {E:Sample→ℝ}
 (h:Rep j z.p P) (u:Rep j w W) (r:Rep j l L) (p:Rep j x X) (q:Rep j y Y)
 (ra:Rep j a A) (rb:Rep j b B) (rc:Rep j c C) (rd:Rep j d D) (re:Rep j e E)
 (H:∀ᶠ i in NSA.base j,(L i).Echo ((P i).db (W i)) (E i) (X i) (Y i)
   (.gate (A i)) (.gate (B i)) (.gate (C i)) (.gate (D i))):z.Echo w l x y a b c d e:=by
 have r0:=Lift.rep_map₂ Prod.mk h u
 have r1:=add8 r0 (fun t=>Lyric (t.1.Stereo t.1.shard)) r
 have r2:=add8 r1 (fun t=>t.1.1.script.Mark) p
 have r3:=add8 r2 (fun t=>t.1.1.1.script.Mark) q
 have r4:=Lift.rep_map₂ Prod.mk r3 re
 have r5:=add8 r4 (fun t=>t.1.1.1.1.1.stock.Table) ra
 have r6:=add8 r5 (fun t=>t.1.1.1.1.1.1.stock.Table) rb
 have r7:=add8 r6 (fun t=>t.1.1.1.1.1.1.1.stock.Table) rc
 have r8:=add8 r7 (fun t=>t.1.1.1.1.1.1.1.1.stock.Table) rd
 exact (rep_truth (mapH_rep r8 (fun ρ=>ρ.1.1.1.1.1.1.1.2.Echo (ρ.1.1.1.1.1.1.1.1.1.db ρ.1.1.1.1.1.1.1.1.2) ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 (.gate ρ.1.1.1.2) (.gate ρ.1.1.2) (.gate ρ.1.2) (.gate ρ.2)))).mpr H
private lemma settings8 {j:ShelfModel.Stage} {P:Sample→Production} (h:Rep j z.p P):
 Models j (push _ (fun q=>Housing.Stock (Housing.Env.d q.2)) (Housing.Stencil.Stocks z.env)
  (push Unit (fun _=>Housing.Env) (fixed Housing.Env) Transfer.Prog.empty z.env) z.stock)
  (fun i=>⟨⟨(),(P i).dial.toEnv⟩,(P i).stock⟩):=
 models_push _ _ _ _ _ _ _ (zv (D:=fun _=>Housing.Env) (I:=fixed Housing.Env)
  (mapH_rep h (fun p=>p.dial.toEnv))) (z.stk8 h)
private lemma gateT8 {j:ShelfModel.Stage} {P:Sample→Production} {a:z.Table} {A:∀ i,(P i).stock.Table}
 (h:Rep j z.p P) (p:Rep j a A):Transfer.Tr j (z.Valid a) (fun i=>Housing.Gate (P i).stock (A i)):=
 tr_readProp _ _ _ _ (zp (z.settings8 h) p)
private lemma goodT8 {j:ShelfModel.Stage} {P:Sample→Production} {w:Oracle.Worlds} {W:Sample→Oracle.World}
 (h:Rep j z.p P) (p:Rep j w W):Transfer.Tr j (z.input.Good w) (fun i=>(P i).frame.Good (W i)):=
 tr_readProp _ _ _ _ (zp (zv (D:=fun _=>FQ.Frame) (I:=fixed FQ.Frame) (mapH_rep h Production.frame)) p)
private lemma tableR8 {j:ShelfModel.Stage} {P:Sample→Production} (h:Rep j z.p P):
 Rep j z.Table (fun i=>(P i).stock.Table):=z.tb8 ▸ mapH_rep h (fun p=>p.stock.Table)
set_option maxHeartbeats 1350000 in
private lemma addT8 {j:ShelfModel.Stage} {P:Sample→Production} (h:Rep j z.p P):
 Rep j (z.tune m (Chime.add (z.hall m))) (fun i=>Lyric.add ((P i).Stereo (P i).shard)):=by
 have f:Rep j z.input.f (fun i=>(P i).frame):=mapH_rep h Production.frame
 have g:=z.shape8 h
 have b:=pair9 z.input z.padWire z.padWire f g g
 obtain ⟨p,l⟩:=proj8 z.input z.padWire f g
 obtain ⟨t,u,i⟩:=incl8 z.input z.padWire f g
 have z0:=zero8 z.input z.padWire z.padWire f g g
 have z2:=zero8 z.input z.pairWire z.pairWire f b b
 have z1:=zero8 z.input z.padWire z.pairWire f g b
 have v:=neg8 z.input z.padWire z.pairWire f g b u
 exact z.tune8 m h (L:=Chime.add (z.hall m)) (U:=fun i=>Lyric.add ((P i).Stereo (P i).shard))
  p p p z0 z2 u u v z1
set_option maxHeartbeats 1350000 in
private lemma squareT8 {j:ShelfModel.Stage} {P:Sample→Production} (h:Rep j z.p P):
 Rep j (z.tune m (Chime.square (z.hall m))) (fun i=>Lyric.square ((P i).Stereo (P i).shard)):=by
 have f:Rep j z.input.f (fun i=>(P i).frame):=mapH_rep h Production.frame
 have g:=z.shape8 h
 have b:=pair9 z.input z.padWire z.padWire f g g
 obtain ⟨p,l⟩:=proj8 z.input z.padWire f g
 obtain ⟨t,u,i⟩:=incl8 z.input z.padWire f g
 have z2:=zero8 z.input z.pairWire z.pairWire f b b
 have z3:=zero8 z.input z.pairWire z.padWire f b g
 have z1:=zero8 z.input z.padWire z.pairWire f g b
 have v:=neg8 z.input z.padWire z.pairWire f g b u
 exact z.tune8 m h (L:=Chime.square (z.hall m)) (U:=fun i=>Lyric.square ((P i).Stereo (P i).shard))
  p p z3 i z2 z1 z1 u v
set_option maxHeartbeats 1350000 in
private lemma maskT8 {j:ShelfModel.Stage} {P:Sample→Production} (h:Rep j z.p P):
 Rep j (z.tune m (Chime.mask (z.hall m))) (fun i=>Lyric.mask ((P i).Stereo (P i).shard)):=by
 have f:Rep j z.input.f (fun i=>(P i).frame):=mapH_rep h Production.frame
 have g:=z.shape8 h
 have b:=pair9 z.input z.padWire z.padWire f g g
 obtain ⟨p,l⟩:=proj8 z.input z.padWire f g
 obtain ⟨t,u,i⟩:=incl8 z.input z.padWire f g
 have z0:=zero8 z.input z.padWire z.padWire f g g
 have z2:=zero8 z.input z.pairWire z.pairWire f b b
 have z3:=zero8 z.input z.pairWire z.padWire f b g
 have z1:=zero8 z.input z.padWire z.pairWire f g b
 exact z.tune8 m h (L:=Chime.mask (z.hall m)) (U:=fun i=>Lyric.mask ((P i).Stereo (P i).shard))
  p l z3 z0 z2 t u z1 z1
def sum (a b:z.Table):z.Table:=Housing.Stencil.Sum z.env z.stock a b
set_option maxHeartbeats 1600000 in
theorem play_sum {a b} (ha:z.Valid a) (hb:z.Valid b) (h:z.Valid (z.sum a b)):
  z.play m (z.sum a b)=z.play m a+z.play m b:=by
 have:=z.instWholeHall m
 apply Chime.adds (d:=z.play m a)
 apply z.quartet m ha hb h ha
 intro w hw
 obtain ⟨j,P,W,g,t⟩:=pair_rep_hy z.p w
 obtain ⟨q,A,ra⟩:=(z.tableR8 g).exists_rep a
 obtain ⟨r,B,rb⟩:=((z.tableR8 g).reidx q).exists_rep b
 have p:=(g.reidx q).reidx r
 have d:=(t.reidx q).reidx r
 have e:=ra.reidx r
 have c:Rep r.stage (z.sum a b) (fun i=>A (r i)+B i):=zr (zp (zp (z.settings8 p) e) rb)
 have x:=z.gate8 p e
 apply z.echo8 p d (z.addT8 m p) x x e rb c e (mapH_rep p (fun P=>P.dial.s))
 filter_upwards [(z.goodT8 p d).mp hw,(z.gateT8 p e).mp ha,(z.gateT8 p rb).mp hb,
   (z.gateT8 p c).mp h] with i g a b c
 exact ((P (q (r i))).voice g).playAdd _ _ a b c
set_option maxHeartbeats 1800000 in
theorem play_square {a b c d} (ha:z.Valid a) (hb:z.Valid b)
  (hc:z.Valid c) (hd:z.Valid d)
  (h:Housing.Stencil.Comm z.env z.stock a b c d):
  (z.play m a).comp (z.play m b)=(z.play m c).comp (z.play m d):=by
 have:=z.instWholeHall m
 apply Chime.squares
 apply z.quartet m hb hd ha hc
 intro w hw
 obtain ⟨j,P,W,g,t⟩:=pair_rep_hy z.p w
 obtain ⟨q,A,ra⟩:=(z.tableR8 g).exists_rep a
 obtain ⟨r,B,rb⟩:=((z.tableR8 g).reidx q).exists_rep b
 obtain ⟨u,C,rc⟩:=(((z.tableR8 g).reidx q).reidx r).exists_rep c
 obtain ⟨v,D,rd⟩:=((((z.tableR8 g).reidx q).reidx r).reidx u).exists_rep d
 let J:=fun i=>P (q (r (u (v i))))
 have p:Rep v.stage z.p J:=(((g.reidx q).reidx r).reidx u).reidx v
 have l:=(((t.reidx q).reidx r).reidx u).reidx v
 have e:=((ra.reidx r).reidx u).reidx v
 have f:=(rb.reidx u).reidx v
 have k:=rc.reidx v
 have x:=z.gate8 p f
 have cv:Transfer.Tr v.stage (Housing.Stencil.Comm z.env z.stock a b c d)
   (fun i=>Housing.Square (J i).dial.toEnv (J i).stock (A (r (u (v i)))) (B (u (v i))) (C (v i)) (D i)):=
  tr_readProp _ _ _ _ (zp (zp (zp (zp (z.settings8 p) e) f) k) rd)
 apply z.echo8 p l (z.squareT8 m p) x x f rd e k (mapH_rep p (fun P=>P.dial.s))
 filter_upwards [(z.goodT8 p l).mp hw,(z.gateT8 p f).mp hb,(z.gateT8 p rd).mp hd,
   (z.gateT8 p e).mp ha,(z.gateT8 p k).mp hc,cv.mp h] with i g b d a c e
 exact ((J i).voice g).square _ _ _ _ b d a c e
end EllipticRank.Casting.Performance
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
open ShelfModel Transfer.Prog Filter
private lemma comp8 (u:FQ.Input) (a b d:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {A B D:∀ i,Shape (v i).g} {x:u.Map b d} {y:u.Map a b}
 {X:∀ i,(B i).Hom (D i)} {Y:∀ i,(A i).Hom (B i)}
 (p:Rep j u.f v) (q:Rep j a.val A) (r:Rep j b.val B) (w:Rep j d.val D)
 (h:Rep j x X) (k:Rep j y Y):
 Rep j (u.knobs.compCore x y) (fun i=>(X i).comp (Y i)):=
 zr (zp (zp (zp (zp (zp (zv p) q) r) w) h) k)
private lemma du8 (u:FQ.Input) (a b:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {A B:∀ i,Shape (v i).g} {x y:u.Map a b}
 {X Y:∀ i,(A i).Hom (B i)}
 (p:Rep j u.f v) (q:Rep j a.val A) (r:Rep j b.val B) (h:Rep j x X) (k:Rep j y Y):
 Rep j (u.knobs.pairCore x y) (fun i=>(X i).prod (Y i)):=
 zr (zp (zp (zp (zp (zp (zv p) q) r) r) h) k)
private lemma plus8 (u:FQ.Input) (a b:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {A B:∀ i,Shape (v i).g} {x y:u.Map a b}
 {X Y:∀ i,(A i).Hom (B i)}
 (p:Rep j u.f v) (q:Rep j a.val A) (r:Rep j b.val B) (h:Rep j x X) (k:Rep j y Y):
 Rep j (x+y) (fun i=>X i+Y i):=
 zr (zp (zp (zp (zp (zv p) q) r) h) k)
private lemma scalarT8 {j:ShelfModel.Stage} {P:Sample→Production} {a:z.Scalar} {A:∀ i,(P i).stock.Scalar}
 (h:Rep j z.p P) (p:Rep j a A):Transfer.Tr j (z.Admits a) (fun i=>Housing.Scalar (P i).stock (A i)):=
 tr_readProp _ _ _ _ (zp (z.settings8 h) p)
private lemma scR8 {j:ShelfModel.Stage} {P:Sample→Production} (h:Rep j z.p P):
 Rep j z.Scalar (fun i=>(P i).stock.Scalar):=z.sc8 ▸ mapH_rep h (fun p=>p.stock.Scalar)
set_option maxHeartbeats 1800000 in
private lemma limT8 {j:ShelfModel.Stage} {P:Sample→Production} {u:z.U} {b:Hy ℝ}
 {U:∀ i,(P i).U} {B:Sample→ℝ}
 (p:Rep j z.p P) (a:Rep j u U) (d:Rep j b B) (h:z.Limit u b):
 ∀ᶠ i in NSA.base j,(P i).script.Limit (P i).shard ((P i).script.item (U i)) (B i):=by
 have t:Transfer.Tr j (z.Limit u b)
   (fun i=>(P i).script.Limit (P i).shard ((P i).script.item (U i)) (B i)):=
  tr_readProp (Σ _:(Σ r:(Σ _:Unit,Production),r.2.U),ℝ)
   (fun t=>t.1.1.2.script.Limit t.1.1.2.shard (t.1.1.2.script.item t.1.2) t.2) _
   (fun i=>⟨⟨⟨(),P i⟩,U i⟩,B i⟩)
   (models_push (Σ r:(Σ _:Unit,Production),r.2.U) (fun _=>ℝ) (fixed ℝ) _ b _ _
    (models_push (Σ _:Unit,Production) (fun r=>r.2.U) z.U _ u _ _
     (zv (D:=fun _=>Production) (I:=fixed Production) p) a) d)
 exact t.mp h
private lemma maskR8 {j:ShelfModel.Stage} {P:Sample→Production} {u:z.U} {U:∀ i,(P i).U}
 (p:Rep j z.p P) (a:Rep j u U):Rep j (z.mask u) (fun i=>(.mask (some (U i)):(P i).script.Mark)):=by
 exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) p) a)
set_option maxHeartbeats 1600000 in
private lemma gong8 {j:ShelfModel.Stage} {P:Sample→Production} {a:z.Scalar} {A:∀ i,(P i).stock.Scalar}
 (p:Rep j z.p P) (r:Rep j a A):
 Rep j (Chime.twice (z.hall m) (z.slot a)) (fun i=>(P i).script.gong (P i).shard (A i)):=by
 have f:Rep j z.input.f (fun i=>(P i).frame):=mapH_rep p Production.frame
 have g:=z.shape8 p
 have b:=pair9 z.input z.padWire z.padWire f g g
 have c:=pair9 z.input z.pairWire z.pairWire f b b
 have u:=z.slot8 p r
 obtain ⟨l,t⟩:=proj8 z.input z.padWire f g
 obtain ⟨s,w⟩:=proj8 z.input z.pairWire f b
 have x:=comp8 z.input z.pairWire z.padWire z.padWire f b g g u l
 have y:=comp8 z.input z.pairWire z.padWire z.padWire f b g g u t
 have k:=du8 z.input z.pairWire z.padWire f b g x y
 have d:=comp8 z.input (z.input.pair z.pairWire z.pairWire) z.pairWire z.pairWire f c b b k s
 exact plus8 z.input (z.input.pair z.pairWire z.pairWire) z.pairWire f c b w d
set_option maxHeartbeats 2400000 in
theorem play_keeps (a) {u} (sharp:z.Sharp u):
  let X:=z.line m (z.mask u)
  ((z.play m a).prod (z.play m a)).image X≤X:=by
 dsimp only
 by_cases ha:z.Valid a
 swap
 ·rw [Hom.image_le_iff,z.play_invalid m ha]
  intro x _
  have h:
   (0:(HX.Hom (z.hall m) (z.hall m))).prod (0:(HX.Hom (z.hall m) (z.hall m)))=0:=by apply Hom.ext;intro; simp
  simp [h]
 have:=z.instWholeHall m
 obtain ⟨b,hb,le⟩:=sharp
 apply Chime.keeps (c:=z.play m a) (d:=z.play m a)
 apply z.ensemble m ha ha ha ha
 intro w hw
 refine ⟨b- z.pulse w (z.mask u)+z.s,by
  rw [←add_assoc,add_comm _ (b-_),sub_add_cancel]
  exact (eps8 (g:=z.G) z.s_size.2).trans le,?_⟩
 obtain ⟨j,P,W,f,t⟩:=pair_rep_hy z.p w
 have h:Rep j z.U (fun i=>(P i).U):=mapH_rep f (fun q=>q.U)
 obtain ⟨q,U,ru⟩:=h.exists_rep u
 obtain ⟨v,B,rb⟩:=(rep_std q.stage ℝ).exists_rep b
 have d:=(f.reidx q).reidx v
 obtain ⟨r,A,ra⟩:=(z.tableR8 d).exists_rep a
 let J:=fun i=>P (q (v (r i)))
 have p:Rep r.stage z.p J:=d.reidx r
 have rv:=((t.reidx q).reidx v).reidx r
 have x:=(ru.reidx v).reidx r
 have y:=rb.reidx r
 have k:=z.maskR8 p x
 have s:=mapH_rep p (fun P=>P.dial.s)
 have t:=add8 (Lift.rep_map₂ Prod.mk p rv) (fun q=>q.1.script.Mark) k
 have b:=mapH_rep t (fun q=>(q.1.1.db q.1.2).rate q.2)
 apply z.echo8 p rv (z.maskT8 m p) k k ra ra ra ra (pa (ps y b) s)
 filter_upwards [(z.goodT8 p rv).mp hw,(z.gateT8 p ra).mp ha,z.limT8 p x y hb] with i g a l
 exact ((J i).voice g).keeps _ a _ _ l
set_option maxHeartbeats 2000000 in
private theorem plain_fee {u b a} (hb:z.Limit u b) (ha:z.Admits a)
  {w} (hw:z.input.Good w):
  let n:=z.note (z.mask u)
  z.input.feeMap (z.input.prodOre n n) (Chime.twice (z.hall m) (z.slot a)) w≤
   b+z.s:=by
 dsimp only
 obtain ⟨j,P,W,f,t⟩:=pair_rep_hy z.p w
 have h:Rep j z.U (fun i=>(P i).U):=mapH_rep f (fun q=>q.U)
 obtain ⟨q,U,ru⟩:=h.exists_rep u
 obtain ⟨v,B,rb⟩:=(rep_std q.stage ℝ).exists_rep b
 have d:=(f.reidx q).reidx v
 obtain ⟨r,A,ra⟩:=(z.scR8 d).exists_rep a
 let J:=fun i=>P (q (v (r i)))
 have p:Rep r.stage z.p J:=d.reidx r
 have rv:=((t.reidx q).reidx v).reidx r
 have x:=(ru.reidx v).reidx r
 have y:=rb.reidx r
 have k:=z.maskR8 p x
 have s:=mapH_rep p (fun P=>P.dial.s)
 have e:Rep r.stage z.input.f (fun i=>(J i).frame):=mapH_rep p Production.frame
 have g:=z.shape8 p
 have e2:=pair9 z.input z.padWire z.padWire e g g
 have e4:=pair9 z.input z.pairWire z.pairWire e e2 e2
 have n:=z.note8 p k
 have m0:=prod8 z.input z.pairWire z.pairWire e e2 e2 n n
 apply (ple (fee8 z.input (z.input.pair z.pairWire z.pairWire) z.pairWire e e4 e2 m0 (z.gong8 m p ra) rv) (pa y s)).mpr
 filter_upwards [(z.goodT8 p rv).mp hw,(z.scalarT8 p ra).mp ha,z.limT8 p x y hb] with i g a l
 exact le_of_eq_of_le ((J i).on_plain _ _ _) (((J i).voice g).keepsSlot _ a _ _ l)
theorem button_keeps (a) {u} (sharp:z.Sharp u):
  let X:=z.line m (z.mask u)
  ((z.button m a).prod (z.button m a)).image X≤X:=by
 dsimp only
 by_cases ha:z.Admits a
 swap
 ·rw [Hom.image_le_iff,z.button_invalid m ha]
  intro x _
  have h:
   (0:(HX.Hom (z.hall m) (z.hall m))).prod (0:(HX.Hom (z.hall m) (z.hall m)))=0:=by apply Hom.ext;intro; simp
  simp [h]
 have:=z.instWholeHall m
 obtain ⟨b,hb,le⟩:=sharp
 rw [z.button_eq m ha]
 apply Chime.keeps_plain
 have h:=z.fine_note (z.mask u)
 rw [zone_line]
 erw [← m.prod_ingot h h]
 apply m.dim_image_le (z.input.fine_prodOre h h)
 intro w hw
 have:=z.plain_fee m hb ha hw
 dsimp only at this
 exact (AlmostLE.of_le this).trans ((eps8 (g:=z.G) z.s_size.2).trans
  (AlmostLE.trans le (AlmostEq.le (z.dim_line m (z.mask u)))))
end EllipticRank.Casting.Performance
namespace EllipticRank.Casting.Performance
open RankCircuits NSA Growth
open Gate Gems Arrow
open HX Obj
variable (z:Performance) [z.Airy] (m:FQ.Mill z.input)
open ShelfModel Transfer.Prog Filter
private lemma map11 (u:FQ.Input) (a:u.Reg) {j:ShelfModel.Stage} {v:Sample→FQ.Frame}
 {A:∀ i,Shape (v i).g} (p:Rep j u.f v) (q:Rep j a.val A):
 Rep j (u.Map a a) (fun i=>(A i).Hom (A i)):=
 rep_readType _ _ _ _ (zp (zp (zv p) q) q)
private lemma hom8:z.input.Map z.padWire z.padWire=
 mapH z.p (fun P=>(P.Stereo P.shard).Hom (P.Stereo P.shard)):=by
 obtain ⟨j,P,p⟩:=exists_rep_hy z.p
 have f:Rep j z.input.f (fun i=>(P i).frame):=mapH_rep p Production.frame
 have g:=z.shape8 p
 have t:=map11 z.input z.padWire (v:=fun i=>(P i).frame)
  (A:=fun i=>(P i).Stereo (P i).shard) f g
 exact t.unique (mapH_rep p (fun x=>(x.Stereo x.shard).Hom (x.Stereo x.shard)))
private abbrev slideData8 (w:Oracle.Worlds) (s t:z.input.sig.Arr z.padWire z.padWire) (a b:z.Table):=
 let R0:=zipH z.p w
 have t0 (g:Production→Type):mapH R0 (fun t=>g t.1)=mapH z.p g:=mapH_fst z.p w g
 let R1:=pairH R0 (fun q=>(q.1.Stereo q.1.shard).Hom (q.1.Stereo q.1.shard)) s (z.hom8.trans (t0 (fun P=>(P.Stereo P.shard).Hom (P.Stereo P.shard))).symm)
 have t1 (g:Production→Type):mapH R1 (fun q=>g q.1.1)=mapH z.p g:=
  (mapH_pair R0 (fun q=>(q.1.Stereo q.1.shard).Hom (q.1.Stereo q.1.shard)) s (z.hom8.trans (t0 (fun P=>(P.Stereo P.shard).Hom (P.Stereo P.shard))).symm) (fun q=>g q.1)).trans (t0 g)
 let R2:=pairH R1 (fun q=>(q.1.1.Stereo q.1.1.shard).Hom (q.1.1.Stereo q.1.1.shard)) t (z.hom8.trans (t1 (fun P=>(P.Stereo P.shard).Hom (P.Stereo P.shard))).symm)
 have t2 (g:Production→Type):mapH R2 (fun q=>g q.1.1.1)=mapH z.p g:=
  (mapH_pair R1 (fun q=>(q.1.1.Stereo q.1.1.shard).Hom (q.1.1.Stereo q.1.1.shard)) t (z.hom8.trans (t1 (fun P=>(P.Stereo P.shard).Hom (P.Stereo P.shard))).symm) (fun q=>g q.1.1)).trans (t1 g)
 let R3:=pairH R2 (fun q=>q.1.1.1.stock.Table) a (z.tb8.trans (t2 (fun P=>P.stock.Table)).symm)
 have t3 (g:Production→Type):mapH R3 (fun q=>g q.1.1.1.1)=mapH z.p g:=
  (mapH_pair R2 (fun q=>q.1.1.1.stock.Table) a (z.tb8.trans (t2 (fun P=>P.stock.Table)).symm) (fun q=>g q.1.1.1)).trans (t2 g)
 let R4:=pairH R3 (fun q=>q.1.1.1.1.stock.Table) b (z.tb8.trans (t3 (fun P=>P.stock.Table)).symm)
 R4
set_option maxHeartbeats 1550000 in
private lemma slideT8 {j:ShelfModel.Stage} {P:Sample→Production} (h:Rep j z.p P)
 {s t:z.input.sig.Arr z.padWire z.padWire}
 {S T:∀ i,((P i).Stereo (P i).shard).Hom ((P i).Stereo (P i).shard)}
 (rs:Rep j s S) (rt:Rep j t T):
 Rep j (z.tune m (Chime.slide (z.hall m) s t)) (fun i=>Lyric.slide (S i) (T i)):=by
 have f:Rep j z.input.f (fun i=>(P i).frame):=mapH_rep h Production.frame
 have g:=z.shape8 h
 have b:=pair9 z.input z.padWire z.padWire f g g
 have p:=(proj8 z.input z.padWire f g).1
 have u:=(incl8 z.input z.padWire f g).2.1
 have z0:=zero8 z.input z.padWire z.padWire f g g
 have z2:=zero8 z.input z.pairWire z.pairWire f b b
 have z3:=zero8 z.input z.pairWire z.padWire f b g
 have z1:=zero8 z.input z.padWire z.pairWire f g b
 have v:=neg8 z.input z.padWire z.pairWire f g b u
 have l:=comp8 z.input z.pairWire z.padWire z.padWire f b g g rt p
 have r:=comp8 z.input z.padWire z.padWire z.pairWire f g g b u rs
 exact z.tune8 m h (L:=Chime.slide (z.hall m) s t) (U:=fun i=>Lyric.slide (S i) (T i))
  p l z3 z0 z2 r v z1 z1
set_option maxHeartbeats 1600000 in
private lemma slides8 {j:ShelfModel.Stage} {P:Sample→Production} {W:Sample→Oracle.World} {w:Oracle.Worlds}
 {s t:z.input.sig.Arr z.padWire z.padWire} {a b:z.Table} {A B:∀ i,(P i).stock.Table}
 {S T:∀ i,((P i).Stereo (P i).shard).Hom ((P i).Stereo (P i).shard)}
 (p:Rep j z.p P) (v:Rep j w W) (x:Rep j s S) (y:Rep j t T) (u:Rep j a A) (r:Rep j b B)
 (H:∀ᶠ i in NSA.base j,Slides ((P i).db (W i)) (P i).dial.s (S i) (T i) (.gate (A i)) (.gate (B i))):
 Truth (mapH (z.slideData8 w s t a b) (fun ρ=>Slides (ρ.1.1.1.1.1.db ρ.1.1.1.1.2) ρ.1.1.1.1.1.dial.s ρ.1.1.1.2 ρ.1.1.2 (.gate ρ.1.2) (.gate ρ.2))):=by
 have g1:=add8 (Lift.rep_map₂ Prod.mk p v) (fun q=>(q.1.Stereo q.1.shard).Hom (q.1.Stereo q.1.shard)) x
 have g2:=add8 g1 (fun q=>(q.1.1.Stereo q.1.1.shard).Hom (q.1.1.Stereo q.1.1.shard)) y
 have g3:=add8 g2 (fun q=>q.1.1.1.stock.Table) u
 have g4:=add8 g3 (fun q=>q.1.1.1.1.stock.Table) r
 exact (rep_truth (mapH_rep g4 (fun ρ=>Slides (ρ.1.1.1.1.1.db ρ.1.1.1.1.2) ρ.1.1.1.1.1.dial.s ρ.1.1.1.2 ρ.1.1.2 (.gate ρ.1.2) (.gate ρ.2)))).mpr H
set_option maxHeartbeats 2000000 in
private theorem slide {a b} (ha:z.Valid a) (hb:z.Valid b)
  (s t:z.input.sig.Arr z.padWire z.padWire)
  (h:∀ w,z.input.Good w→
   (Truth (mapH (z.slideData8 w s t a b) (fun ρ=>Slides (ρ.1.1.1.1.1.db ρ.1.1.1.1.2) ρ.1.1.1.1.1.dial.s ρ.1.1.1.2 ρ.1.1.2 (.gate ρ.1.2) (.gate ρ.2))))):
  letI:=z.instWholeHall m
  ((z.hall m).byMap (z.hall m) s).comp (z.play m a)=
   (z.play m b).comp ((z.hall m).byMap (z.hall m) t):=by
 have:=z.instWholeHall m
 apply Chime.slides
 apply z.quartet m ha hb ha ha
 intro w hw
 obtain ⟨j,P,g⟩:=exists_rep_hy (z.slideData8 w s t a b)
 have d:=(rep_truth (mapH_rep g (fun ρ=>Slides (ρ.1.1.1.1.1.db ρ.1.1.1.1.2) ρ.1.1.1.1.1.dial.s ρ.1.1.1.2 ρ.1.1.2 (.gate ρ.1.2) (.gate ρ.2)))).mp (h w hw)
 unfold slideData8 at g
 try dsimp only at g
 obtain ⟨g3,rb⟩:=ds8 g
 obtain ⟨g2,ra⟩:=ds8 g3
 obtain ⟨g1,rt⟩:=ds8 g2
 obtain ⟨g0,rs⟩:=ds8 g1
 obtain ⟨p,v⟩:=zs8 g0
 have x:=z.gate8 p ra
 exact z.echo8 p v (z.slideT8 m p rs rt) x x ra rb ra ra (mapH_rep p (fun P=>P.dial.s)) d
def post (u:z.Scalar) (a:z.Table):z.Table:=Housing.Stencil.Post z.env z.stock u a
def pre (a:z.Table) (u:z.Scalar):z.Table:=Housing.Stencil.Pre z.env z.stock a u
set_option maxHeartbeats 2400000 in
theorem play_post {a u} (hu:z.Admits u) (ha:z.Valid a):
  z.play m (z.post u a)=(z.button m u).comp (z.play m a):=by
 have hp:z.Valid (z.post u a):=by
  obtain ⟨j,P,h⟩:=exists_rep_hy z.p
  obtain ⟨q,U,ru⟩:=(z.scR8 h).exists_rep u
  obtain ⟨r,A,ra⟩:=(z.tableR8 (h.reidx q)).exists_rep a
  let J:=fun i=>P (q (r i))
  have p:Rep r.stage z.p J:=(h.reidx q).reidx r
  have x:=ru.reidx r
  have y:Rep r.stage (z.post u a) (fun i=>(J i).stock.post (U (r i)) (A i)):=zr (zp (zp (z.settings8 p) x) ra)
  apply (z.gateT8 p y).mpr
  filter_upwards [(z.gateT8 p ra).mp ha,(z.scalarT8 p x).mp hu] with i g b
  exact g.post b
 rw [z.button_eq m hu,z.slide m ha hp (z.slot u) (Knobs.id _) ?_]
 ·exact (Hom.comp_id _).symm
 intro w hw
 obtain ⟨j,P,W,h,t⟩:=pair_rep_hy z.p w
 obtain ⟨q,U,ru⟩:=(z.scR8 h).exists_rep u
 obtain ⟨r,A,ra⟩:=(z.tableR8 (h.reidx q)).exists_rep a
 let J:=fun i=>P (q (r i))
 have p:Rep r.stage z.p J:=(h.reidx q).reidx r
 have x:=ru.reidx r
 have y:Rep r.stage (z.post u a) (fun i=>(J i).stock.post (U (r i)) (A i)):=zr (zp (zp (z.settings8 p) x) ra)
 have v:=(t.reidx q).reidx r
 have f:Rep r.stage z.input.f (fun i=>(J i).frame):=mapH_rep p Production.frame
 have k:=(incl8 z.input z.padWire f (z.shape8 p)).2.2
 apply z.slides8 p v (z.slot8 p x) k ra y
 filter_upwards [(z.goodT8 p v).mp hw,(z.gateT8 p ra).mp ha,(z.scalarT8 p x).mp hu,(z.gateT8 p y).mp hp] with i g a b l
 exact ((J i).voice g).post _ _ b a l
set_option maxHeartbeats 2400000 in
theorem play_pre {a u} (ha:z.Valid a) (hu:z.Admits u):
  z.play m (z.pre a u)=(z.play m a).comp (z.button m u):=by
 have hp:z.Valid (z.pre a u):=by
  obtain ⟨j,P,h⟩:=exists_rep_hy z.p
  obtain ⟨q,U,ru⟩:=(z.scR8 h).exists_rep u
  obtain ⟨r,A,ra⟩:=(z.tableR8 (h.reidx q)).exists_rep a
  let J:=fun i=>P (q (r i))
  have p:Rep r.stage z.p J:=(h.reidx q).reidx r
  have x:=ru.reidx r
  have y:Rep r.stage (z.pre a u) (fun i=>(J i).stock.pre (A i) (U (r i))):=zr (zp (zp (z.settings8 p) ra) x)
  apply (z.gateT8 p y).mpr
  filter_upwards [(z.gateT8 p ra).mp ha,(z.scalarT8 p x).mp hu] with i g b
  exact g.pre b
 rw [z.button_eq m hu,← z.slide m hp ha (Knobs.id _) (z.slot u) ?_]
 ·exact (Hom.id_comp _).symm
 intro w hw
 obtain ⟨j,P,W,h,t⟩:=pair_rep_hy z.p w
 obtain ⟨q,U,ru⟩:=(z.scR8 h).exists_rep u
 obtain ⟨r,A,ra⟩:=(z.tableR8 (h.reidx q)).exists_rep a
 let J:=fun i=>P (q (r i))
 have p:Rep r.stage z.p J:=(h.reidx q).reidx r
 have x:=ru.reidx r
 have y:Rep r.stage (z.pre a u) (fun i=>(J i).stock.pre (A i) (U (r i))):=zr (zp (zp (z.settings8 p) ra) x)
 have v:=(t.reidx q).reidx r
 have f:Rep r.stage z.input.f (fun i=>(J i).frame):=mapH_rep p Production.frame
 have k:=(incl8 z.input z.padWire f (z.shape8 p)).2.2
 apply z.slides8 p v k (z.slot8 p x) y ra
 filter_upwards [(z.goodT8 p v).mp hw,(z.gateT8 p ra).mp ha,(z.scalarT8 p x).mp hu,(z.gateT8 p y).mp hp] with i g a b l
 exact ((J i).voice g).pre _ _ b a l
set_option maxHeartbeats 1700000 in
theorem play_lane (a k):
  (z.channel m k).comp (z.play m a)=(z.play m a).comp (z.channel m k):=by
 by_cases ha:z.Valid a
 ·apply z.slide m ha ha (z.lane k) (z.lane k)
  intro w hw
  obtain ⟨j,P,W,h,t⟩:=pair_rep_hy z.p w
  obtain ⟨q,A,ra⟩:=(z.tableR8 h).exists_rep a
  have l:Rep q.stage z.Lane (fun i=>(P (q i)).stage.D→(P (q i)).stage.D→ℤ):=
   mapH_rep (h.reidx q) (fun p=>p.stage.D→p.stage.D→ℤ)
  obtain ⟨r,K,rk⟩:=l.exists_rep k
  let J:=fun i=>P (q (r i))
  have p:Rep r.stage z.p J:=(h.reidx q).reidx r
  have v:=(t.reidx q).reidx r
  have x:=ra.reidx r
  have n:Rep r.stage (z.lane k) (fun i=>(J i).stage.laneMul (J i).shard (K i)):=by
   exact zr (zp (zv (D:=fun _=>Production) (I:=fixed Production) p) rk)
  apply z.slides8 p v n n x x
  filter_upwards [(z.goodT8 p v).mp hw,(z.gateT8 p x).mp ha] with i g a
  exact ((J i).voice g).lane _ _ a
 ·apply Hom.ext;intro; simp [z.play_invalid m ha]
set_option maxHeartbeats 1700000 in
theorem play_missing {a} (ha:z.Valid a)
  (h:Housing.Stencil.Miss z.env z.stock a):z.play m a=0:=by
 have he:=z.slide m ha ha (Knobs.id _) 0 (by
  intro w hw
  obtain ⟨j,P,W,l,t⟩:=pair_rep_hy z.p w
  obtain ⟨q,A,ra⟩:=(z.tableR8 l).exists_rep a
  have p:=l.reidx q
  have v:=t.reidx q
  have f:Rep q.stage z.input.f (fun i=>(P (q i)).frame):=mapH_rep p Production.frame
  have g:=z.shape8 p
  have k:=(incl8 z.input z.padWire f g).2.2
  have h0:=zero8 z.input z.padWire z.padWire f g g
  have b:Transfer.Tr q.stage (Housing.Stencil.Miss z.env z.stock a)
    (fun i=>Housing.Missing (P (q i)).dial.toEnv (P (q i)).stock (A i)):=
   tr_readProp _ _ _ _ (zp (z.settings8 p) ra)
  apply z.slides8 p v k h0 ra ra
  filter_upwards [(z.goodT8 p v).mp hw,(z.gateT8 p ra).mp ha,b.mp h] with i g a d
  exact ((P (q i)).voice g).missing _ a d)
 change (Hom.id (z.hall m)).comp _=(z.play m a).comp 0 at he
 rw [Hom.id_comp] at he
 rw [he]; apply Hom.ext;intro; simp
end EllipticRank.Casting.Performance
end OAI.NumberTheory
end
end
