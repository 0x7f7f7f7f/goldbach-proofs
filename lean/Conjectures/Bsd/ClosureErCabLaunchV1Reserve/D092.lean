import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D091
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX
set_option synthInstance.maxSize 2048 in
lemma paired_range {G:Scale} {σ:Sig G} {C:HX G σ} {X Y Z U:C.Obj}
   {f:(HX.Hom (X) (Y))} {g:(HX.Hom (X) (Z))} {a:(HX.Hom (Y) (U))} {b:(HX.Hom (Z) (U))}
   (h:a.comp f= b.comp g) (onto:f.Surjective) (fill:b.ker≤ g.image f.ker):
   (f.pair g).range= (a.copair (-b)).ker:=by
 apply HX.Obj.Sub.ext
 intro v
 rw [Hom.mem_range,Hom.mem_ker,Hom.copair_apply,Hom.neg_apply,← sub_eq_add_neg,sub_eq_zero]
 constructor
 · rintro ⟨x,rfl⟩
   rw [Hom.pair_apply,HX.Obj.El.fst_pair,HX.Obj.El.snd_pair,
     ← Hom.comp_apply,h,Hom.comp_apply]
 · intro l
   obtain ⟨x,e⟩:=onto v.fst
   have k:((b.ker).contains (v.snd- g x)):=by
     rw [Hom.mem_ker,Hom.apply_sub,sub_eq_zero,← l,← e,← Hom.comp_apply,h,Hom.comp_apply]
   obtain ⟨y,p,q⟩:=Hom.mem_image.mp (fill k)
   exact ⟨y+x,by rw [Hom.pair_apply,Hom.apply_add,Hom.apply_add,q,sub_add_cancel,
     Hom.mem_ker.mp p,e,zero_add]; simp⟩
namespace Boat
open Params
variable [PrismAPI] {z:Boat} [Fair z] {p:HPrime}
variable {s t:Slot} {k:(fixed Nat)} {x:(fixed Real)}
namespace Hinge
variable (h:z.Hinge s t p k) (hx:z.Width x)
include h hx
set_option synthInstance.maxSize 2048 in
lemma canPair:
   CanDraw (z.stageY p x) (z.deckPair s t p) (z.tailstock (p:=p)) z.stock
    (z.keelLens s t) (z.rimLens s t) 1:=by
 have m:=h.model_deckPair
 refine ⟨z.master_fitsY h.has hx.strip,m,Rod.sends_one.mpr ?_,Rod.sends_one.mpr ?_⟩
 · exact sup_le m.low (by rw [stroke_two_four]; exact Wind.mono _ (z.earth_joint ..))
 · exact sup_le m.high (Wind.mono _ (z.earth_joint ..))
set_option synthInstance.maxSize 2048 in
lemma toPort:h.canPort.draw.comp (h.canPair hx).draw= z.launch s p x:=
 (h.canPort.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.low hx.strip) (one_mul _)
set_option synthInstance.maxSize 2048 in
lemma toStar:h.canStar.draw.comp (h.canPair hx).draw= z.launch t p x:=
 (h.canStar.plot.comp (h.canPair hx).plot).eq (z.plot_launch h.has h.high hx.strip) (one_mul _)
set_option synthInstance.maxSize 2048 in
lemma sights_launch:
  (z.sightLo s t p).comp (z.launch s p x)= (z.sightHi s t p).comp (z.launch t p x):=by
 rw [← h.toPort hx,← h.toStar hx,← Hom.comp_assoc,h.fiberComm,Hom.comp_assoc]
set_option synthInstance.maxSize 2048 in
lemma fullJoint (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v ((s.t+t.t)*p.log) x)):
  ((h.canPair hx).draw.comp (z.lunar p x s.a s.b)).Surjective:=by
 have hs:=h.low; have ht:=h.high; have hp:=h.has
 exact z.floodArc hx h.model_deckPair (h.canPair hx).paints (z.earth_joint ..)
  (h.split.joint_roof _) (fun c off=> h.off_joint ((h.fit.lit c).not.mp off) _)
  (fun _ _ hy m lt=>h.joint_extra hy m (lt_of_le_of_lt
   ((Scale.res_le_iff (((hs.mod.2.2.add ht.mod.2.2).mono (WdB105.dockScale z.toParams)).mul (WdB105.dockLog z.toParams hp))
    (hx.2.mono (WdB105.dockScale z.toParams))).mpr l) lt))
set_option synthInstance.maxSize 2048 in
lemma sights_fill (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v ((s.t+t.t)*p.log) x)):
  ((z.launch s p x).pair (z.launch t p x)).image (z.lunar p x s.a s.b).range=
   ((z.sightLo s t p).copair (-(z.sightHi s t p))).ker:=by
 have e:(z.launch s p x).pair (z.launch t p x)=
   (h.canPort.draw.pair h.canStar.draw).comp (h.canPair hx).draw:=by
  rw [← h.toPort hx,← h.toStar hx]; apply Hom.ext; intro; simp [Hom.pair_apply,Hom.comp_apply]
 have b:=Hom.range_eq_top_iff.mpr (h.fullJoint hx l)
 unfold Hom.range at b ⊢
 rw [e]
 erw [Hom.image_comp]
 erw [Hom.image_comp] at b
 erw [b]
 exact paired_range h.fiberComm h.fullPort h.fiberFill
end Hinge
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Ping ANG
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {v:FinEmb E.K Beacon.two} {R:Arena E.C v}
theorem call [WAPI] (bank:Bank R):Call E:=by
 intro A P x h
 let:=Fintype.ofFinite A.X
 let:=Fintype.ofFinite A.Y
 obtain ⟨B,g,k⟩:=h.shine E.a
 apply le_of_mul_le_mul_left _ (div_pos beat_pos E.D_pos)
 refine le_trans ?_ (credit P g (Beacon.radar bank g))
 refine le_trans ?_ (div_le_div_of_nonneg_right k E.Z_pos.le)
 have hp:=E.D_pos
 have hz:=E.Z_pos
 exact le_of_eq (by field_simp)
end OAI.NumberTheory.EllipticRank.Apex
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
namespace AeroCost
open PF
variable [NumberField K] (F:Formula S K) (σ:Arch K)
 [Finite α] [Nonempty α] {x y z:Config S K α}
def pulseU:Ultrafilter ℕ:= .of atTop
def breeze:Ultrafilter ℝ:= .of (𝓝[>] 0)
def sweep:Ultrafilter (ℝ× ℕ):=breeze.bind fun r=> pulseU.map (Prod.mk r)
lemma pulse_pos: ∀ᶠ n in (pulseU:Filter ℕ),0< n:=
 Ultrafilter.of_le _ (eventually_gt_atTop 0)
lemma breeze_pos: ∀ᶠ r in (breeze:Filter ℝ),0< r:=
 Ultrafilter.of_le _ self_mem_nhdsWithin
lemma sweep_pos: ∀ᶠ t in (sweep:Filter (ℝ× ℕ)),0< t.1∧ 0< t.2:=
 breeze_pos.mono fun _ h=> pulse_pos.mono fun _ g=> ⟨h,g⟩
lemma swept {f:ℝ→ ℕ→ ℝ} {g:ℝ→ ℝ} {a:ℝ}
  (h: ∀ r,0< r→ Tendsto (f r) pulseU (𝓝 (g r)))
  (w:Tendsto g (𝓝[>] 0) (𝓝 a)):
  Tendsto (fun t:ℝ× ℕ=> f t.1 t.2) sweep (𝓝 a):=by
 intro s hs
 obtain ⟨t,sub,ht,ha⟩:=mem_nhds_iff.mp hs
 have p: ∀ᶠ r in (breeze:Filter ℝ),g r∈ t:=
  w.mono_left (Ultrafilter.of_le _ ) (ht.mem_nhds ha)
 exact (p.and breeze_pos).mono (fun r ⟨hr,h0⟩=>
  h r h0 (mem_of_superset (ht.mem_nhds hr) sub))
lemma u_limit {ι:Type} {u:Ultrafilter ι} {f g:ι→ ℝ} {b:ℝ}
  (hg:Tendsto g u (𝓝 b))
  (h: ∀ᶠ i in (u:Filter ι),0≤ f i∧ f i≤ g i):
  Tendsto f u (𝓝 (limUnder u f)):=by
 have r: ∀ᶠ i in (u:Filter ι),f i∈ Set.Icc 0 (b+1):=by
  filter_upwards [h,hg.eventually_le_const (lt_add_one b)] with i hi hb using ⟨hi.1,hi.2.trans hb⟩
 obtain ⟨x,_,hx⟩:=isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc
  (u.map f) (le_principal_iff.mpr r)
 exact tendsto_nhds_limUnder ⟨x,hx⟩
def cold (x:Config S K α):=(Inner.cold F.σ₀).toll F.cold x
def hot (v:FinPlace K) (x:Config S K α):=(Inner.fin v.2).toll (F.hot v) x
def wave (x:Config S K α):=
 limUnder pulseU fun n=> ticket (F.warm σ) σ standard n x
def warm (x:Config S K α):=
 limUnder sweep fun t:ℝ× ℕ=> ticket (F.warm σ) σ standard t.2 (swell t.1 x)
lemma cold_return (hx:Interior x):
  Tendsto (fun n=> ticket F.cold F.σ₀ standard n x) pulseU (𝓝 (cold F x)):=
 ((Inner.cold F.σ₀).returned standard F.cold hx.valid
  ((Inner.cold F.σ₀).returns_standard rfl hx.2)).mono_left (Ultrafilter.of_le _)
lemma cold_swell (hx:x.Valid):
  Tendsto (fun r=> cold F (swell r x)) (𝓝[>] 0) (𝓝 (cold F x)):=
 (Inner.cold F.σ₀).toll_swell _ hx
lemma cold_sweep (hx:x.Valid):
  Tendsto (fun t:ℝ× ℕ=> ticket F.cold F.σ₀ standard t.2 (swell t.1 x))
   sweep (𝓝 (cold F x)):=
 swept (f:=fun r n=> ticket F.cold F.σ₀ standard n (swell r x))
  (g:=fun r=> cold F (swell r x)) (fun _ h=> cold_return F (swell_interior hx h)) (cold_swell F hx)
lemma hot_sweep (v:FinPlace K) (hx:x.Valid):
  Tendsto (fun t:ℝ× ℕ=> hot F v (swell t.1 x)) sweep (𝓝 (hot F v x)):=
 swept (f:=fun r _=> hot F v (swell r x)) (fun _ _=> tendsto_const_nhds) ((Inner.fin v.2).toll_swell _ hx)
lemma wave_return (hx:Interior x):
  Tendsto (fun n=> ticket (F.warm σ) σ standard n x) pulseU (𝓝 (wave F σ x)):=by
 refine u_limit ((cold_return F hx).add_const (standard.fees.total x)) ?_
 filter_upwards [pulse_pos] with n hn using
  ⟨ticket_nn _ (.arch σ 1 zero_lt_one) _ hn hx.valid,ticket_arch _ hn F hx.valid σ⟩
lemma fee_swell (r:ℝ):
  standard.fees.total (swell r x)= standard.fees.total x:=by
 simp only [Fees.total,swell,Config.map,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
  Multiset.map_map]
 rfl
lemma swell_warm_cap {r:ℝ} (hr:0< r) (hn:0< n) (hx:x.Valid):
  ticket (F.warm σ) σ standard n (swell r x)≤
   ticket F.cold F.σ₀ standard n (swell r x)+ standard.fees.total x:=by
 simpa only [fee_swell] using ticket_arch standard hn F (swell_interior hx hr).valid σ
lemma warm_sweep (hx:x.Valid):
  Tendsto (fun t:ℝ× ℕ=> ticket (F.warm σ) σ standard t.2 (swell t.1 x))
    sweep (𝓝 (warm F σ x)):=by
 refine u_limit ((cold_sweep F hx).add_const (standard.fees.total x)) ?_
 filter_upwards [sweep_pos] with t h using
  ⟨ticket_nn _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid,
    swell_warm_cap F σ h.1 h.2 hx⟩
lemma wave_convex (hx:Interior x) (hy:Interior y)
  {t} (ht:t∈ Set.Icc 0 1) (hz:Mix t x y z):
  wave F σ z≤ (1-t)*wave F σ x+ t*wave F σ y:=
 le_of_tendsto_of_tendsto (wave_return F σ (interior_mix hz ht hx hy))
  (((wave_return F σ hx).const_mul _).add ((wave_return F σ hy).const_mul _))
  (pulse_pos.mono fun _ hn=> ticket_convex _ (.arch σ 1 zero_lt_one) _ hn hx hy ht hz)
lemma warm_eq (hx:Interior x):warm F σ x= wave F σ x:=
 tendsto_nhds_unique (warm_sweep F σ hx.valid)
  (swept (f:=fun r n=> ticket (F.warm σ) σ standard n (swell r x))
   (fun _ h=> wave_return F σ (swell_interior hx.valid h))
   (swell_limit (fun _ _ _ hx hy _ ht=> wave_convex F σ hx hy ht) hx))
lemma warm_le (hx:x.Valid):
  warm F σ x≤ cold F x+ standard.fees.total x:=
 le_of_tendsto_of_tendsto (warm_sweep F σ hx) ((cold_sweep F hx).add_const _)
  (sweep_pos.mono fun _ h=> swell_warm_cap F σ h.1 h.2 hx)
lemma hot_le_aux (v:FinPlace K) (hx:Interior x):hot F v x≤ cold F x:=by
 obtain ⟨r,h⟩:=((Inner.fin v.2).returns_flat hx.2).exists
 apply le_of_tendsto ((Inner.fin v.2).returned _ (F.hot v) hx.valid h)
 filter_upwards [eventually_gt_atTop 0] with n hn
 exact (ticket_fin _ hn F hx.valid v).trans
  ((Inner.cold F.σ₀).ticket_upper _ F.cold hn hx.valid)
lemma hot_le (v:FinPlace K) (hx:x.Valid):hot F v x≤ cold F x:=
 le_of_tendsto_of_tendsto ((Inner.fin v.2).toll_swell (F.hot v) hx) (cold_swell F hx)
  (eventually_mem_nhdsWithin.mono fun _ hr=> hot_le_aux F v (swell_interior hx hr))
lemma product_formula (hx:x.Valid) (s:Finset (FinPlace K)):
  ∑ v∈ s,(cold F x- hot F v x)≤ ∑ σ,(warm F σ x- cold F x):=by
 refine le_of_tendsto_of_tendsto
  (tendsto_finsetSum s fun v _=> (cold_sweep F hx).sub (hot_sweep F v hx))
  (tendsto_finsetSum Finset.univ fun σ _=> (warm_sweep F σ hx).sub (cold_sweep F hx)) ?_
 filter_upwards [sweep_pos] with t ht
 have h:=(swell_interior hx ht.1).valid
 exact (Finset.sum_le_sum (fun v _=> sub_le_sub le_rfl
  ((Inner.fin v.2).ticket_upper standard (F.hot v) ht.2 h))).trans (ticket_pf _ ht.2 F h s)
lemma warm_plain (hx:x.Valid) (hs:x.sensors= 0):
  warm F σ x= cold F x:=by
 have h (τ):warm F τ x≤ cold F x:=by simpa [Fees.total,hs] using warm_le F τ hx
 have g: ∑ τ,(warm F τ x- cold F x)= 0:=
  le_antisymm (Finset.sum_nonpos (fun _ _=> sub_nonpos.mpr (h _)))
   (by simpa using product_formula F hx ∅)
 exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos
  (fun _ _=> sub_nonpos.mpr (h _))).mp g σ (Finset.mem_univ _))
lemma cold_scale (hx:x.Valid) {r:ℝ} (hr:0≤ r):
   cold F (scale r x)= r* cold F x:=by
 rcases hr.eq_or_lt with e|hr
 · subst r
   rw [zero_mul]
   exact (Inner.cold F.σ₀).toll_zero_scale F.cold hx
 refine (Inner.cold F.σ₀).toll_scale_extend F.cold hr (fun y hy=> ?_) hx
 exact tendsto_nhds_unique_of_eventuallyEq (cold_return F (hy.scale hr))
   ((cold_return F hy).const_mul r) (pulse_pos.mono fun _ hn=> ticket_scale _ hn F hy.valid hr)
lemma warm_nn (hx:x.Valid):0≤ warm F σ x:=
 ge_of_tendsto (warm_sweep F σ hx) (sweep_pos.mono fun _ h=>
  ticket_nn _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid)
lemma warm_convex (hx:x.Valid) (hy:y.Valid)
  {t} (ht:t∈ Set.Icc 0 1) (hz:Mix t x y z):
  warm F σ z≤ (1-t)*warm F σ x+ t*warm F σ y:=
 le_of_tendsto_of_tendsto (warm_sweep F σ (hz.valid ht hx hy))
  (((warm_sweep F σ hx).const_mul _).add ((warm_sweep F σ hy).const_mul _))
  (sweep_pos.mono fun _ h=> ticket_convex _ (.arch σ 1 zero_lt_one) _ h.2
    (swell_interior hx h.1) (swell_interior hy h.1) ht (swell_mix' hz _))
lemma warm_shift (hx:x.Valid) (c):warm F σ (shift c x)= warm F σ x:=by
 refine shift_constant (fun _ _ _ hx hy _ ht=> warm_convex F σ hx hy ht)
  hx ⟨cold F x+ standard.fees.total x,fun r=> ?_⟩ c
 refine (warm_le F σ ((valid_shift r).mpr hx)).trans_eq ?_
 exact congrArg₂ _ ((Inner.cold F.σ₀).toll_shift F.cold hx r)
  (by simp [Fees.total,shift])
lemma warm_mono (hx:x.Valid) (hy:y.Good):
  warm F σ x≤ warm F σ (x+y):=by
 refine le_of_tendsto_of_tendsto (warm_sweep F σ hx) (warm_sweep F σ (hx.add hy)) ?_
 filter_upwards [sweep_pos] with t h
 rw [map_add]
 exact ticket_mono _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid
  (swell_strict hy h.1).good
lemma warm_free (hx:x.Valid) {p} {f:α→ β} (h:x.Holds p f):
  warm F σ (x+ record p f)= warm F σ x:=by
 refine tendsto_nhds_unique_of_eventuallyEq (warm_sweep F σ hx.record) (warm_sweep F σ hx) ?_
 filter_upwards [sweep_pos] with t ht
 rw [map_add,swell_record]
 exact ticket_free _ (.arch σ 1 zero_lt_one) _ ht.2 (swell_interior hx ht.1).valid
  ((holds_swell ..).mpr h)
lemma warm_move {p q:S.Site} {d} (h:Scene.Step p q d) {f:α→ β}
  (hx:(x+ record p f).Valid):
  warm F σ (x+ record q f)≤ warm F σ (x+ record p f)+ d* rangeLog f:=by
 refine le_of_tendsto_of_tendsto (warm_sweep F σ ((valid_move_record q).mp hx))
  ((warm_sweep F σ hx).add_const _) ?_
 filter_upwards [sweep_pos] with t ht
 have g:=(swell_interior hx ht.1).valid
 rw [map_add,swell_record] at g
 rw [map_add,swell_record,map_add,swell_record]
 exact ticket_move _ (.arch σ 1 zero_lt_one) _ ht.2 h g
lemma warm_prod [Finite β] [Nonempty β] {y:Config S K β}
  (hx:x.Valid) (hy:y.Valid):
  warm F σ (x.prod y)= warm F σ x+ warm F σ y:=by
 refine tendsto_nhds_unique_of_eventuallyEq (warm_sweep F σ (hx.prod hy))
  ((warm_sweep F σ hx).add (warm_sweep F σ hy)) ?_
 filter_upwards [sweep_pos] with t h
 rw [swell_prod]
 exact ticket_prod _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid
  (swell_interior hy h.1).valid
lemma warm_pull [Finite β] [Nonempty β] (hx:x.Valid) (e:β≃ α):
  warm F σ (pull e x)= warm F σ x:=by
 refine tendsto_nhds_unique_of_eventuallyEq (warm_sweep F σ (hx.pull e.injective)) (warm_sweep F σ hx) ?_
 filter_upwards [sweep_pos] with t h
 rw [swell_pull]
 exact ticket_pull _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid e
lemma warm_cert {I:Type} [Fintype I] {b:I→ Band} {z:I→ α→ 𝓞 K} {u:α→ β}
  {d:ℝ} (hd:0< d) (c:Cert b z u σ d) {ε:ℝ} (hε:0< ε):
  ∀ᶠ s in atTop,warm F σ (cluster S b z s+ record (S.core d) u)≤ Warm.ceiling c s+ ε:=by
 filter_upwards [eventually_gt_atTop 0,Warm.ticket_cert c (F.warm σ) standard hd hε] with s hs h
 rw [warm_eq _ _ (Warm.interior_cluster hs).record]
 exact le_of_tendsto (wave_return F σ (Warm.interior_cluster hs).record) (pulse_pos.mono h)
lemma warm_held (hx:x.Valid) {z:Sensor K α} (hz:0≤ z.size)
  (h:x.Holds (S.core z.plus) z.read) {B:ℝ} (hB:1≤ B)
  (hb: ∀ i,B+ Real.log (max 1 ‖σ (z.read i)‖)≤ z.size* z.band.a):
  warm F σ (x+ sensor z)≤ warm F σ x+ 100* Real.exp (-B)/ z.band.a:=by
 refine le_of_tendsto_of_tendsto (warm_sweep F σ (hx.add (good_sensor.mpr hz)))
  ((warm_sweep F σ hx).add_const _) ?_
 filter_upwards [sweep_pos] with t ht
 rw [map_add,swell_sensor]
 exact Warm.ticket_held _ _ _ ht.2 (swell_interior hx ht.1).valid (add_nonneg hz ht.1.le)
  (by rw [holds_swell,inflate_plus]; exact h) hB
  (fun i=> (hb i).trans (mul_le_mul_of_nonneg_right
   (le_add_of_nonneg_right ht.1.le) z.band.pos.le))
end AeroCost
end Aero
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
namespace Inner
open Chip Spectrum Set Filter Topology
variable {S:Scene} {K L:Type} [Field K] [NormedField L]
 (d:Inner K L) (i:d.State S)
open Spool
variable {R α β:Type} (n:ℕ)
variable (r:d.Rep S) [Finite α] [Finite β]
 {a b c:Config S K α} {t w j:Extras S R L α}
lemma fare_tap_mono (c:Config S K α) (z p):
  d.fare r c t≤ d.fare r c (t+ {.tap z p}):=
 d.fare_le r fun n i=> by
  rw [board_tap]
  exact play_mono (le_add_of_nonneg_right (d.stock_prong i).pos)
variable {z:Signal R L α} {u:R}
lemma fare_split_mono (c:Config S K α) (hu:u∉ used t) (hz:u∉ vars z) (s):
  d.fare r c t≤ d.fare r c (t+ {.split u z s}):=
 d.fare_le r fun n i=> by
  rw [d.board_fresh i n c hu hz s]
  exact play_mono (le_add_of_nonneg_right (d.fold_nonneg i _ _))
lemma fare_sensor (c:Config S K α) {m:Sensor K α} (hm:0< m.size) (hu:u∉ used t):
  d.fare r (c+ Config.sensor m) t=
   d.fare r c (t+ {.split u (reading d.σ m) (fun _=> sensorSplit S hm)}):=
 d.fare_eq r (.of_forall fun n i=> by
  rw [d.board_fresh i n c hu (by simp [vars,reading,ofFun]),fold_sensor,board_sensor])
private lemma margin {x:ℕ→ ℝ} {b e:ℝ} (h:AtMost x b) (he:b< e):
  ∀ᶠ n in atTop,x n< e:=by
 filter_upwards [h _ (half_pos (sub_pos.mpr he))] with _ hx
 linarith
variable (c:Config S K α) {F:Frame S} {A:ℕ→ Book F.M}
lemma fare_tap {p:ℕ→ Pair F.M}
  (h: ∀ᶠ n in atTop,TapGood F (A n) (p n)∧ HasBook t n z ((A n).map F.site))
  {v} (hb:AtMost (fun n=> tapBill F (A n) (p n)) v):
  d.fare r c (t+ {.tap z (fun n=> (p n).map F.site)})≤ d.fare r c t+ v:=by
 refine d.fare_charge r fun e he=> ?_
 filter_upwards [h,margin hb he] with n hn hbill
 filter_upwards [(d.rise_limit r F hn.1).eventually_le_const hbill] with i hi
 rw [board_tap]
 exact (play_pay ((d.board_has_book i n c hn.2).pay
  (d.rise_pay i hn.1.low _))).trans (add_le_add le_rfl (EReal.coe_le_coe hi))
lemma fare_split (hu:u∉ used t) (hz:u∉ vars z) {s:ℕ→ Split F.M}
  (h: ∀ᶠ n in atTop,SplitGood F (A n) (s n)∧ HasBook t n z ((A n).map F.site))
  (hb:AtMost (fun n=> splitBill F (A n) (s n)) 0):
  d.fare r c (t+ {.split u z (fun n=> (s n).map F.site)})= d.fare r c t:=by
 refine le_antisymm (d.fare_charge_zero r fun e he=> ?_) (d.fare_split_mono r c hu hz _)
 filter_upwards [h,margin hb he] with n hn hbill
 filter_upwards [(d.rise_split_limit r F hn.1).eventually_le_const hbill] with i hi
 rw [d.board_fresh i n c hu hz]
 exact (play_pay ((d.board_has_book i n c hn.2).pay
  (d.fold_pay i _ (fits_map hn.1.fits _) hn.1.low _))).trans (add_le_add le_rfl (EReal.coe_le_coe hi))
variable [Nonempty α]
lemma fare_free_tap (hd:d.Nominal) {p:ℕ→ Pair S.Site}
  (h: ∀ᶠ n in atTop,Free c t n z (p n)):
  d.fare r c (t+ {.tap z p})= d.fare r c t:=by
 refine le_antisymm (d.fare_charge_zero r fun e he=> ?_) (d.fare_tap_mono r c _ _)
 filter_upwards [h] with n hn
 simp_rw [board_tap]
 exact d.gratis n hd hn r he
open Config
omit [Nonempty α] in
lemma fare_raw_le (h: ∀ i,d.raw i a≤ d.raw i b):
  d.fare r a t≤ d.fare r b t:=
 d.fare_le r fun _ i=> play_mono (add_le_add (plant_le_plant (h i)) le_rfl)
lemma fare_bit (f:α→ Bool) (b:Band) (x s:ℝ) (hs:0< s):
  d.fare r (c+ record (S.core (x+s)) f) t≤
   d.fare r (c+ Config.mask b (fun i=> if f i then 1 else 0) x s) t+
    ↑(2*s* Real.log ((2*b.a+b.b)/(b.a+b.b))):=by
 let m:Sensor K α:=⟨b,(fun i=> if f i then 1 else 0),x,s⟩
 rw [← loss_unit]
 refine d.fare_raw_pay r t (d.leakage_tendsto (z:=m) hs.le zero_le_two le_rfl r) (fun i=> ?_)
 rw [map_add,map_add,raw_record,raw_sensor,add_assoc]
 exact add_le_add le_rfl (d.decode_bit i (z:=m) hs.le f rfl)
lemma fare_mask_zero (b f x):
   d.fare r (c+ Config.mask b f x 0) t= d.fare r (c+ record (S.core x) f) t:=by
 let m:Sensor K α:=⟨b,f,x,0⟩
 have hm:0≤ m.size:=le_rfl
 have e:m.plus= x:=add_zero _
 change d.fare r (c+ sensor m) t= _
 rw [← e]
 apply le_antisymm
 · apply d.fare_raw_le r
   intro i
   rw [map_add,map_add,raw_sensor,raw_record]
   exact add_le_add le_rfl (d.lens_le i hm)
 · suffices d.fare r (c+ record (S.core m.plus) f) t≤ d.fare r (c+ sensor m) t+ d.tollLoss m by
    simpa [show d.tollLoss m= 0 from loss_zero _]
   refine d.fare_raw_pay r t (d.spill_tendsto hm r) (fun i=> ?_)
   rw [map_add,map_add,raw_record,raw_sensor,add_assoc]
   exact add_le_add le_rfl (d.decode_lens i hm)
end Inner
end Aero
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
namespace Inner
open Chip Spectrum Set Filter Topology
variable {S:Scene} {K L:Type} [Field K] [NormedField L]
 (d:Inner K L) (i:d.State S)
open Spool
variable {R α β:Type} (n:ℕ)
variable (r:d.Rep S)
def engine (hd:d.Nominal) (R:Type):Engine S R d.σ where
 cost:=d.fare r
 prod _ _ _ _ _ _ _ _ h _ _:=d.fare_prod r h
 pull _ _ _ _ _ e:=d.fare_eq r (.of_forall fun _ _=> by rw [board_pull,play_link])
 mono _ _ _ h:=d.fare_raw_le r fun i=> by rw [map_add]; exact le_add_of_nonneg_right (d.raw_nn i h)
 mono_tap _ _ z p:=d.fare_tap_mono r _ z p
 mono_split _ _ _ _ s hr hz:=d.fare_split_mono r _ hr hz s
 free _ _ _ _ _ h:=d.fare_eq r (.of_forall fun _ i=> by rw [board,map_add (d.raw i),raw_record,(d.raw_hand i h).eq,board])
 convex ha _ _ _ hb _ _ _ _ hu h h' _ _:=d.fare_convex r hu ha hb h h'
 move _ _ _ _ _ h _ f:=d.fare_raw_pay r _ ((r.good.step h).mul_const _) (fun i=> d.raw_move i _ f _ _)
 copy _ _ F _ _ hs hr _ _ h:=d.fare_raw_pay r _
  (((d.limit_width r F.apt (hs.mono hr)).sub (d.limit_width r F.apt hs)).mul_const _)
  (fun i=> d.raw_copy i F.site hs hr h)
 mask_zero _ _ b:=d.fare_mask_zero r _ b
 bit _ _ z:=d.fare_bit r _ z
 sensor _ _ _ hm _ hr:=d.fare_sensor r _ hm hr
 free_sensor _ _ _ hm _ h:=d.fare_eq r (h.mono fun n hn i=> by rw [d.board_free_sensor i n _ hm hn.1 hn.2])
 free_tap _ _ _ _ h:=d.fare_free_tap r _ hd h
 tap _ _ _ _ _ _ h _:=d.fare_tap r _ h
 split _ _ _ _ hr hz _ _ _ h:=d.fare_split r _ hr hz h
lemma engine_empty (hd:d.Nominal) (R:Type) [Finite α] [Nonempty α]
  {c:Config S K α} (hc:c.Valid):
  (d.engine r hd R).cost c 0= resolve (d.spot c) r:=by
 refine tendsto_nhds_unique (d.tendsto_fare (R:=R) r c 0)
  ((EReal.tendsto_coe.mpr ((d.stable_spot hc r).comp (d.tendsto_snd_spin r))).congr ?_)
 intro
 rw [board_empty,play_plant]
 exact d.spot_coe hc _
theorem agree [NumberField K] (C:Config.Costs S K) {p} (v:FinEmb K p)
  (m:Mean ((fin v).Rep S))
  (h: ∀ {α} [Finite α] [Nonempty α] (c:Config S K α),c.Valid→
   C.cost (.fin ⟨p,v⟩) c= (fin v).toll m c):Agree C v:=by
 have hd:(fin v).Nominal:=⟨rfl,fun _=> rfl⟩
 intro R _
 exact ⟨_,(fun r=> (fin v).engine r hd R),m,
  fun c hc=> ⟨_,fun r=> (fin v).engine_empty r hd R hc,
   ((fin v).stable_spot hc).bounded,h c hc⟩⟩
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology
variable {S:Scene} {F:Fleet} {C:Frame S}
variable {D:F.Slot→ Set C.M} {K L α:Type} [Field K] [NormedField L]
open Aero Bose Device Spool
namespace Cage
variable (c:Cage D)
variable (d:Aero.Inner K L) (r:d.Rep S) (n:ℕ) (i:d.State S)
lemma gross_lower [CharZero L] {R:F.Slot→ ℝ} {q:ℝ}
   (wet:F.Wet R q) (rate: ∀ s,R s< C.mass (D s))
   {a:ℝ} (ha:1≤ a) {h:F.I→ ℝ} (hn: ∀ j,0≤ h j)
   (e:ℝ) (he: -(target D (fun _=> a)+ F.payoff R q h)< e):
   ∀ᶠ x in turn d r, ↑(c.fee d x.1 x.2- e)≤ c.gross d x.1 x.2 a h:=by
 let b:=target D (fun _=> a)
 obtain ⟨δ,pos,slack,gap⟩: ∃ δ:ℝ,0< δ∧
     δ< (e+ b+ F.payoff R q h)/2∧
     ∀ s,δ< (C.mass (D s)-R s)/3:=by
   refine Eventually.exists (f:=𝓝[>] (0:ℝ))
     (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds (by unfold b; linarith only [he])).and
       (eventually_all.mpr fun s=> gt_mem_nhds (by linarith only [rate s])))))
 let M s:=C.mass (D s)+ 2*δ
 have lo: ∀ᶠ x in turn d r, ∀ s,1/q≤ x.2.t*R s:=
   eventually_all.mpr fun s=>
     ((heat d r).atTop_mul_const (show 0< R s from (wet s.1).rate s.2)).eventually
      (eventually_ge_atTop _)
 have an:0≤ a:=zero_le_one.trans ha
 filter_upwards [lo,c.bounds d r (fun _=> a) (fun _=> an) pos,
   eventually_all.mpr (fun s=> c.upper_shift d r a s 1 an (by positivity) pos),
   eventually_all.mpr (fun s=> c.upper_shift d r a s (-1) an (by linarith only [ha]) pos),
   (heat d r).eventually (eventually_ge_atTop (1/δ)),
   (heat d r).eventually (Reg.eventually_loss d.v d.ultra d.k d.k_nn M pos)]
     with x high bnd plus minus huge loss
 have tp:=d.tpos x.2
 refine le_trans (EReal.coe_le_coe ?_) ((c.gas d x.1 x.2).yield_est
   (d.price x.2) R q wet _ tp high _ (fun j=> div_nonneg (hn j) tp.le) _ _
   bnd.1 (fun s=> M s* x.2.t) (1/x.2.t) (by positivity) ?_ ?_ δ
   (fun _ _ _=> loss _ (d.log_w x.2)))
 · rw [show (x.2.t:ℝ)* F.payoff R q (fun j=> h j/ x.2.t)=
      F.payoff R q h by
     simp [Fleet.payoff,Finset.mul_sum,←mul_assoc,mul_div_cancel₀ _ tp.ne']]
   unfold b at slack
   linarith only [slack]
 · intro s
   refine (plus s).trans (EReal.coe_le_coe ?_)
   rw [mul_comm (M s), ←mul_assoc,div_mul_cancel₀ _ tp.ne']
   unfold M; linarith only
 · intro s
   rw [←neg_div]
   refine (minus s).trans (EReal.coe_le_coe ?_)
   rw [mul_add,←mul_assoc (_/ _),div_mul_cancel₀ _ tp.ne']
   rw [neg_div]
   have bound:1/(x.2.t:ℝ)≤ δ:=by rw [div_le_iff₀ tp,mul_comm]; exact (div_le_iff₀ pos).mp huge
   linarith only [gap s,bound]
end Cage
theorem hydro [CharZero L] (d:Aero.Inner K L) (r:d.Rep S) (hd:d.Nominal):
   Hydro (d.engine r hd (Row S L)):=by
 constructor
 · intro α _ _ x t _ fresh s
   refine d.fare_eq r (.of_forall fun n i=> ?_)
   rw [d.board_fresh i n x fresh (by simp [vars]),map_zero,Inner.fold,
    same (mask_zero ..),model_coin _ _ (d.rentUp_eq i (s n).strict),
    ←map_add,add_neg_cancel,map_zero,add_zero]
 · intro F C D R q wet rate a ha h hn α _ _ x t c f inj fresh
   let p:=Cage.target D (fun _=> a)+ F.payoff R q h
   suffices d.fare r x t≤ d.fare r x (t+ c.ignite f+ Cage.flash f a h)+ ↑(-p) by
    exact (add_le_add_left this (p:EReal)).trans_eq (by
     rw [add_assoc,←EReal.coe_add,neg_add_cancel,EReal.coe_zero,add_zero]
     rfl)
   refine d.fare_charge r fun e he=> ?_
   filter_upwards [eventually_curry_iff.mp (c.gross_lower d r wet rate ha hn e he)]
    with n hn'
   filter_upwards [hn'] with i hi
   exact c.board_est d n i f _ _ x t inj fresh hi
end OAI.NumberTheory.EllipticRank.Apex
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
namespace AeroCost
open PF
variable [NumberField K] (F:Formula S K) (σ:Arch K)
 [Finite α] [Nonempty α] {x y z:Config S K α}
def cost:Flavor K→ Config S K α→ ℝ
| .cold=> cold F
| .fin v=> hot F v
| .arch σ=> warm F σ
lemma pair (v:Flavor K) {p q:S.Site} {d} (h:Scene.Step p q d):
  cost F v (record p (@id α)+ record q id)= d* Real.log (Nat.card α):=by
 cases v<;> simp only [cost,cold,hot]
 case' arch=> rw [warm_plain F _ valid_id.record (by simp),cold]
 all_goals exact Inner.toll_pair _ _ h
lemma diag {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (v:Flavor K) (a:S.Apt E)
  {s:Finset (FloorSpace E)} (hs:s.Nonempty):
  cost F v (∑ p∈ s,record (a.site p) (@id α))= gwidth s* Real.log (Nat.card α):=by
 have h:(∑ p∈ s,record (K:=K) (a.site p) (@id α)).Valid:=by
  obtain ⟨p,hp⟩:=hs
  rw [← Finset.add_sum_erase _ _ hp]
  exact valid_id.add (by simp)
 cases v<;> simp only [cost,cold,hot]
 case' arch=> rw [warm_plain F _ h (by simp),cold]
 all_goals exact Inner.toll_diag _ _ _ hs
def costs:Config.Costs S K where
 cost:=cost F
 nonneg v _ hx:=by
  cases v<;> simp only [cost,cold,hot]
  case arch=> exact warm_nn _ _ hx
  all_goals exact Inner.toll_nonneg _ _ hx
 prod v _ _ hx hy:=by
  cases v<;> simp only [cost,cold,hot]
  case arch=> exact warm_prod _ _ hx hy
  all_goals exact Inner.toll_prod _ _ hx hy
 pull v _ hx e:=by
  cases v<;> simp only [cost,cold,hot]
  case arch=> exact warm_pull _ _ hx e
  all_goals exact Inner.toll_pull _ _ e _
 mono v _ _ hx hy:=by
  cases v<;> simp only [cost,cold,hot]
  case arch=> exact warm_mono _ _ hx hy
  all_goals exact Inner.toll_mono _ _ hx hy
 free v _ hx _ _ _ h:=by
  cases v<;> simp only [cost,cold,hot]
  case arch=> exact warm_free _ _ hx h
  all_goals exact Inner.toll_free _ _ h
 shift v _ hx c:=by
  cases v<;> simp only [cost,cold,hot]
  case arch=> exact warm_shift _ _ hx c
  all_goals exact Inner.toll_shift _ _ hx c
 convex v _ _ _ hx hy _ ht hz:=by
  cases v<;> simp only [cost,cold,hot]
  case arch=> exact warm_convex _ _ hx hy ht hz
  all_goals exact Inner.toll_convex _ ht _ hx hy hz
 move v _ _ _ _ h _ _ hx:=by
  cases v<;> simp only [cost,cold,hot]
  case arch=> exact warm_move _ _ h hx
  all_goals exact Inner.toll_move _ _ h hx
 pair v _ _ _ _ _ _ h:=pair F v h
 diag v _ _ _ a _ hs:=diag F v a hs
 copy hv _ hx a _ _ hs hr _ _ h:=by
  cases hv<;> simp only [cost,cold,hot]<;> exact Inner.toll_copy _ _ a hx hs hr h
 held_sensor hv _ _ _ hz h:=by
  cases hv<;> simp only [cost,cold,hot]<;> exact Inner.toll_held _ _ hz h
 mask_zero hv _ hx b f c:=by
  cases hv<;> simp only [cost,cold,hot]<;> exact Inner.toll_mask_zero _ _ hx b f c
 fees:=standard.fees
 scale hx _ ht:=cold_scale F hx ht
 fin_le hx v:=hot_le F v hx
 arch_le hx σ:=warm_le F σ hx
 pf hx s:=product_formula F hx s
 arch_held hx _ hz h _ _ hB hb:=warm_held F _ hx hz h hB hb
 cert hd c _ hε:=warm_cert F _ hd c hε
end AeroCost
end OAI.NumberTheory.RankCircuits.Aero
namespace OAI.NumberTheory.RankCircuits
theorem Config.exists_costs {S:Scene} {K:Type} [Field K] [NumberField K]
   (F:PF.Formula S K):
   ∃ C:Config.Costs S K, ∀ {p} (v:FinEmb K p),Chip.Agree C v:=
 ⟨Aero.AeroCost.costs F,
   fun {_} v=> Aero.Inner.agree _ v (F.hot ⟨_,v⟩) (fun _ _=> rfl)⟩
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum
open Virtual Aero Aero.Inner
variable {S:Scene}
theorem from_scene (K:Type) [Field K] [NumberField K] (h:S.ModularPrices):
  ∃ C:Config.Costs S K, ∀ (p:Nat.Primes) (v:FinEmb K p),
    ∃ R:Arena C v,Bank R:=by
 obtain ⟨F⟩:=PF.exists_formula h K
 let C:=AeroCost.costs F
 refine ⟨C,fun p v=> ?_⟩
 have hd:(fin v).Nominal:=⟨rfl,fun _=> rfl⟩
 let L:=Row S (Cp p)
 let O:Pool C v:=
  ⟨_,fun r=> (fin v).engine r hd L,F.hot ⟨p,v⟩,
    fun _ hc=> ⟨_,fun r=> (fin v).engine_empty r hd L hc,
     ((fin v).stable_spot hc).bounded,rfl⟩⟩
 exact ⟨_,pool_bank O (fun i=> hydro (fin v) i hd)⟩
end OAI.NumberTheory.EllipticRank.Apex
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Playhouse
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
open HX Obj
variable (z:Playhouse) (v:View) (r:Rack)
set_option synthInstance.maxSize 2048 in
private theorem forward {G:Scale} {kx:HX.Sig G} {C:HX G kx}
  {X Y:C.Obj} [X.Whole] [Y.Whole] {a:(HX.Hom (X) (X))} {b:(HX.Hom (Y) (Y))}
  {r} (h:(X.byMap Y r).Links a b) (U:X.Sub) (ha:a.image U≤ U)
  (V:Y.Sub) (hv:V.zone= U.zone.image r):
  b.image V≤ V:=by
 have:V= (X.byMap Y r).image U:=by
  apply Sub.zone_inj.mp
  rw [hv,zone_byMap_image]
 rw [this]
 exact h.image ha
set_option synthInstance.maxSize 2048 in
theorem keeps_pins {u} (hu:(z.showing v).Sharp u) (k)
  (U:((HX.Obj.prod (z.box v) (z.box v))).Sub) (h:U.zone= z.pins v u):
  ((z.boxBeat v k).prod (z.boxBeat v k)).image U≤ U:=by
 have q:=(z.showing v).link_pick (z.fuel v).toMill 0 k
 have e:=q.prod q
 unfold Performance.solo at e
 let X:=(z.showing v).hall (z.fuel v).toMill
 let Y:=(z.showing v).booth (z.fuel v).toMill
 have r:=Hom.byMap_prod (X:=X) (Y:=Y) (Z:=X) (T:=Y)
  ((z.showing v).pick 0) ((z.showing v).pick 0)
 erw [← r] at e
 exact forward e _ ((z.showing v).strike_keeps _ k hu) U h
set_option synthInstance.maxSize 2048 in
private theorem fst_link {G:Scale} {kx:HX.Sig G} {C:HX G kx}
  {X Y:C.Obj} [X.Whole] [Y.Whole] (a:(HX.Hom (X) (X))) (b:(HX.Hom (Y) (Y))):
  (((HX.Obj.prod (X) (Y))).byMap X (Knobs.fst ..)).Links (a.prod b) a:=by
 have:((HX.Obj.prod (X) (Y))).byMap X (Knobs.fst ..)= Hom.fst X Y:=by
  apply Hom.ext; intro x; apply El.raw_inj.mp; simp
 rw [this]; unfold Hom.Links; apply Hom.ext; intro x; simp
set_option synthInstance.maxSize 2048 in
theorem keeps_pin {u} (hu:(z.showing v).Sharp u) (k)
  (V:(z.box v).Sub) (h:V.zone= z.pin v u):
  (z.boxBeat v k).image V≤ V:=
 forward (fst_link (z.boxBeat v k) (z.boxBeat v k))
  (((HX.Obj.prod (z.box v) (z.box v))).subzone (z.pins v u))
  (z.keeps_pins v hu k _ rfl) V h
end OAI.NumberTheory.EllipticRank.Casting.Playhouse
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Apex.Drum
open Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A:Problem ι} {R I:Type} {k:ℕ}
variable {f f' :E.Ω→ X A R I k} {g:E.Ω→ Y A R}
abbrev Paths (A:Problem ι) (z:A.Z):={p:A.X× A.Y // A.edge p.1 p.2 z}
lemma slot_paths (A:Problem ι) (f:A.X→ E.Ω→ Bits k) (g:A.Y→ E.Ω→ Dig) (z):
  A.slot f g z= ∑ᶠ p:Paths A z,beam (A.sz z) (f p.1.1) (g p.1.2):=by
 let:=Fintype.ofFinite A.X
 let:=Fintype.ofFinite A.Y
 unfold Problem.slot
 simp_rw [finsum_eq_sum_of_fintype]
 rw [← Fintype.sum_prod_type']
 rw [← Finset.sum_filter]
 exact Finset.sum_subtype (p:=fun p:A.X× A.Y=> A.edge p.1 p.2 z) _ (by simp) (fun p=> beam (A.sz z) (f p.1) (g p.2))
lemma output_paths (r i z):
  (fun t=> output A f g t r i z)=
   ∑ᶠ p:Paths A z,beam (A.sz z) (fun t=> f t r i p.1.1) (fun t=> g t r p.1.2):=
 slot_paths A (fun x t=> f t r i x) (fun y t=> g t r y) z
lemma output_typed (tx:XTyped f) (ty:YTyped g):
  ZTyped (output A f g):=by
 intro r i z
 rw [output_paths]
 exact typed_fin fun _=> beam.typed _ (tx ..).color (ty ..).color
variable [Finite R] [Finite I]
lemma output_add (tx:XTyped f) (tx' :XTyped f') (ty:YTyped g):
  Agree (output A (f+f') g) (output A f g+ output A f' g):=by
 refine agree_pi fun r=> agree_pi fun i=> agree_pi fun z=> ?_
 change Agree _ ((fun t=> output A f g t r i z)+ fun t=> output A f' g t r i z)
 rw [output_paths,output_paths,output_paths,← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
 exact agree_fin fun _=> beam.add _ (tx ..).color (tx' ..).color (ty ..).color
lemma output_live (tx:XTyped f) (ty:YTyped g)
  {τ:E.lex.Trace} {G:Exact E.Ω} (h:τ.Live G f) (j:τ.Live G g):
  τ.Live G (output A f g):=by
 refine Live.pi fun r=> Live.pi fun i=> Live.pi fun z=> ?_
 rw [output_paths]
 exact live_fin fun p=> beam.live _ (tx ..).color (ty ..).color
  (h.map fun f=> f r i p.1.1) (j.map fun g=> g r p.1.2)
lemma output_held (tx:XTyped f) (ty:YTyped g)
  {a b} (ran:A.Range a b)
  {d e c:ℝ} (eq: ∀ q∈ Set.Icc a b,c≤ d*(1-q)+ e*q)
  {S:Realm E} (h:S.Held f d) (j:S.Held g e):
  S.Held (output A f g) c:=by
 refine .pi fun r=> .pi fun i=> .pi fun z=> ?_
 rw [output_paths]
 refine holds_fin fun p=> beam.holds _ (tx ..) (ty ..)
  (h.map fun f=> f r i p.1.1) (j.map fun g=> g r p.1.2) ?_
 intro x hx y hy m e
 have k:=eq _ (ran _ _ _ p.2 x hx y hy m e)
 change x none+ y none= 1 at e
 rwa [← e,add_sub_cancel_right] at k
lemma output_may (tx:XTyped f) (ty:YTyped g)
  {a b} (ran:A.Range a b)
  {d e c:ℝ} (eq: ∀ q∈ Set.Icc a b,c≤ d*(1-q)+ e*q)
  (τ:E.lex.Trace):
  τ.May (tap (output A f g) c) (tap f d+ tap g e):=by
 apply may
 simp only [tap,Realm.has_add,Realm.has_tap]
 exact fun _ h=> output_held tx ty ran eq h.1 h.2
lemma output_may_fee (tx:XTyped f) (ty:YTyped g)
  {a b} (ran:A.Range a b)
  {d e c δ:ℝ} (nn:0≤ δ) (eq: ∀ q∈ Set.Icc a b,c≤ (d+δ)*(1-q)+ e*q)
  (τ:E.lex.Trace):
  τ.May (tap (output A f g) c) (tap f d+ tap g e) (δ* xCap E A R I k):=by
 have s:=(tx.cheap.climb τ (le_add_of_nonneg_right nn) (a:=d)).up
  (Test.fst_le (T:=tap g e))
 simpa using (output_may tx ty ran eq τ).trans (s.add (.le Test.snd_le))
end Drum
end Apex
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E:Env} {τ:E.Trace} {A B:Exact E.Ω}
variable {F G:Type} {f:E.Ω→ F} {g:E.Ω→ G}
lemma H_bounce {W:Type} {fuel:Station E.C W} {w:E.Seat fuel} {err:ℝ}
  (b:Bounce w f g 0 0 err)
  (n:w.root∉ τ.roots)
  (h:τ.Good A) (l:τ.Live A f)
  (m:(τ.enlarge {w.root}).Live (A+ tap w.sym) g):
  τ.H A f≤ (τ.enlarge {w.root}).H (A+ tap w.sym) g+ err:=by
 have i:=b τ n _ (h.read l 0)
 have j:=w.add_good h n 0
 have lf:=l.enlarge_left {w.root} (tap w.sym)
 have k:=(j.H_bid m).free (lf.at_depth 0) Test.fst_le
 have t:=(j.read lf 0).add ((m.tap 1).trans
  (Knows.stamp_r.mpr .refl |>.up Test.fst_le))
 have k' :=(k.down (by exact (Test.both (Test.both (Test.subleft _ (Test.subleft _ le_rfl)) Test.snd_le) (Test.subleft _ Test.snd_le)))).cold t
 rw [Test.add_stamp,show (tap w.sym).stamp 0= tap w.sym from rfl,
  (add_right_comm) _ (tap w.sym)] at k'
 rw [add_zero,zero_mul,add_zero] at i
 exact i.trans (add_le_add k' le_rfl)
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace Trace
open Config
variable {τ:E.Trace} {c d:E.Chart} {X:Exact E.Ω} {α:Type} {f:E.Ω→ α}
namespace Mount
variable (h:τ.Mount c d X f)
variable {z:Ctx E.flow} (r:E.Roster z) (l:Disjoint τ.roots r.roots)
include h l
lemma dis:Disjoint c r.chart:=
 h.holds.sound.disjoint (Chart.sound_roots _) h.within (Chart.within_roots _)
  (Finset.disjoint_coe.mpr l)
lemma joint_le [DecidableEq E.Spot]
  (T:Exact (α× z.Ω)) {s} (hs:0≤ s):
  E.tariff (h.basis.prod (Kit.rig z 0)) T≤
   (τ.enlarge r.roots).bill (c∪ r.chart) none
    ((X+ tap f).stamp 0+ tap r.vec+ T.pull (fun ω=> (f ω,r.vec ω))) s:=by
 let Y:=τ.prolog c s+ (X+ tap f).stamp 0
 have b:Scoped c Y:=
  ((h.holds.sound.lead _ _).add (h.holds.frozen _)).add h.small
 rw [bill_cold]
 let T' :=T.pull (fun ω=> (f ω,r.vec ω))
 have ineq:tap r.vec+ (Y+ T')≤ (τ.enlarge r.roots).prolog (c∪ r.chart) s+
   ((X+ tap f).stamp 0+ tap r.vec+ T'):=by
  unfold Y
  rw [add_assoc,add_left_comm, ← add_assoc (tap r.vec),add_comm (tap r.vec)]
  exact Test.add_le.mpr ⟨(prolog_union r (h.dis r l) _).trans Test.fst_le,Test.snd_le⟩
 refine le_trans ?_ (sub_le_sub (Chart.mono _ _ _ ineq) le_rfl)
 erw [Chart.right_price r (h.dis r l) _ b h.uses T,tariff,div_le_iff₀ E.Z_pos,sub_mul,
  div_mul_cancel₀ _ E.Z_pos.ne',fare_offset r l (h.dis r l)]
 have g:(manifest E.S E.K (T.dil E.D)).Good:=good_manifest _ _ _
 have u:=h.book.duet (Kit.rig_ready z) hs .cold g
 rw [h.echo.joint (Kit.rig_ready z).roll (good_send.add ((h.book.playable hs).good_aug _ g))] at u
 exact u
lemma basis_joint (T:Exact (α× z.Ω)):
  E.tariff (h.basis.prod (Kit.rig z 0)) T≤
    (τ.enlarge r.roots).p (X.stamp 0+ tap r.vec+ T.pull (fun ω=> (f ω,r.vec ω))):=by
 classical
 let Y:=T.pull (fun ω=> (f ω,r.vec ω))
 have lf:(τ.enlarge r.roots).Live (X+ tap r.vec) f:=
  (h.live.persist (τ.extends_left _)).trans (.le Test.fst_le)
 have j:=aug_p (h.frame.enlarge (r.good_vec _) l) lf
  ((lf.pair (.le Test.snd_le)).pull T)
 rw [add_right_comm X,Test.add_stamp,Test.add_stamp (T:=X) (U:=tap r.vec)] at j
 obtain ⟨a,e⟩:=j
 have rt:Scoped (c∪ r.chart:E.Chart) (tap r.vec):=
  Scoped.exact_iff.mpr (r.uses_vec.mono Finset.subset_union_right)
 have yy:Scoped (c∪ r.chart:E.Chart) Y:=
  Scoped.pull ((h.uses.mono Finset.subset_union_left).map₂
    (r.uses_vec.mono Finset.subset_union_right) Prod.mk) _
 have holds:(τ.enlarge r.roots).Holds (c∪ r.chart):=
  ⟨h.holds.sound.union (Chart.sound_roots _),
    fun _ m=> (h.holds.rows _ m).mono Finset.subset_union_left⟩
 refine le_trans ?_ e.le
 refine ge_of_tendsto ((a.cold.tendsto holds
  (((h.small.mono Finset.subset_union_left).add rt).add yy)).mono_left (fast.horizon_le _)) ?_
 exact (Clock.eventually_ge 0).mono (fun _ hs=> h.joint_le r l T hs)
lemma joint (T:Exact (α× z.Ω)):
  E.tariff (h.medal.reel.prod (Kit.rig z 0)) T≤
   (τ.enlarge r.roots).p (X.stamp 0+ tap r.vec+ T.pull (fun ω=> (f ω,r.vec ω))):=by
 refine le_trans (div_le_div_of_nonneg_right ?_ E.Z_pos.le) (h.basis_joint r l T)
 have b:=(Reel.flight_scripted h.basis id good_zero).cold h.stock
  h.stock.promote.toStock (Kit.rig_ready z).toStock (good_manifest _ _ (T.dil E.D))
 rw [show Prod.map id id= @id (α× z.Ω) from rfl,pull_id] at b
 exact b
omit l
lemma coin:τ.Coin X f h.medal where
 frame:=h.frame
 live:=h.live
 bound:=h.bound
 rate:=h.rate
 height:=h.height
 joint _:=h.joint
end Mount
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum
variable {ι:Type} [Fintype ι] {E:Studio ι} {A:Problem ι}
variable {τ:E.lex.Trace} {G:Exact E.Ω}
namespace Ping
variable {f g:A.Wire→ E.Ω→ Dig} {d ρ a:ℝ}
lemma paths (z:A.Z):
  sum f z= ∑ᶠ p:Paths A z,proj (A.sz z) (f (.inl p.1.1)* f (.inr p.1.2)):=by
 let:=Fintype.ofFinite A.X
 let:=Fintype.ofFinite A.Y
 simp_rw [sum,finsum_eq_sum_of_fintype]
 rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
 exact Finset.sum_subtype (p:=fun p:A.X× A.Y=> A.edge p.1 p.2 z) _ (by simp)
  (fun p=> proj (A.sz z) (f (.inl p.1)* f (.inr p.2)))
lemma Typed.live (hf:Typed f) (live:τ.Live G (wire f)):
  τ.Live G (gate f):=by
 refine Live.pi fun z=> ?_
 change τ.Live G (sum f z)
 rw [paths]
 exact live_fin fun p=> proj_live _ ((hf _).color.mul (hf _).color)
  (live.map (fun s=> s _* s _))
lemma Typed.sub (hf:Typed f) (hg:Typed g):
 Typed (f-g):=fun i=> (hf i).sub (hg i)
def fee (E:Studio ι) (i:A.Wire):=
 (A.color i).mass* Real.log 2* (E.D/ E.Z)
lemma Typed.cheap (hf:Typed f) (i):Cheap (f i) (fee E i):=by
 simpa [fee,Nat.card_eq_fintype_card,Dig,ZMod.card] using Cheap.typed (hf i)
lemma Typed.pack (hf:Typed f):Cheap (wire f) (cap E A):=
 Cheap.pi hf.cheap
lemma recover (hf:Typed f) (hg:Typed g) (pos:0< a)
  (r:A.Range a (1-a)) (le:ρ≤ 1):
  τ.May (tap (gate g) (d+ρ))
   (tap (wire f) d+ tap (wire g) d+
    tap (gate f) (d+ρ)+ tap (wire f- wire g) (d+1/a)):=by
 apply may
 simp only [tap,Realm.has_add,Realm.has_tap]
 rintro S ⟨⟨⟨l,m⟩,o⟩,n⟩
 change S.Held (wire (f-g)) _ at n
 suffices e:S.Held (gate f- gate g) (d+ρ) by
  simpa using o.sub e
 refine .pi fun z=> ?_
 change S.Held (sum f z- sum g z) _
 let:=Fintype.ofFinite (Paths A z)
 rw [paths,paths,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,← Finset.sum_sub_distrib]
 refine .sum fun t _=> ?_
 apply (proj_sub _ ((hf _).color.mul (hf _).color)
  ((hg _).color.mul (hg _).color)).holds
 let x:A.Wire:= .inl t.1.1
 let y:A.Wire:= .inr t.1.2
 rw [show f x* f y- g x* g y= f x* (f-g) y+ (f-g) x* g y by
  rw [Pi.sub_apply,Pi.sub_apply]; ring]
 have h:=hf.sub hg
 apply (proj_add _ ((hf _).color.mul (h _).color)
  ((h _).color.mul (hg _).color)).symm.holds
 refine ((l.map (· x)).product_vert (n.map (· y)) (hf x) (h y) ?_).add
  ((n.map (· x)).product_vert (m.map (· y)) (h x) (hg y) ?_)
 all_goals
  intro p hp q hq hz e
  obtain ⟨lo,hi⟩:=r _ _ _ t.2 p hp q hq hz e
  change p none+ q none= 1 at e
  apply le_trans (add_le_add le_rfl le)
  field_simp
  linarith only [lo,hi,e,congrArg (fun t=> d* a* t) e]
end Ping
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Showpiece
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
open HX Obj
variable {z:Playhouse} (b:Showpiece z) (v:View)
set_option synthInstance.maxSize 2048 in
abbrev pit (x:(fixed Real)):(z.box v).Sub:=(z.box v).subzone ((b.plates v .solo).v x)
set_option synthInstance.maxSize 2048 in
theorem legal_pit:Legal (b.pit v):=by
 refine legal_fun fun I x hx=> ?_
 have a:=(b.plates v .solo).toSheets.legal_v.map hx
 have m:=HX.Obj.legal_subzone.map (legal_auto (z.box v) I)
 exact (m.app (legal_auto (inferInstance:(z.box v).Whole) I)).app a
end OAI.NumberTheory.EllipticRank.Casting.Showpiece
namespace OAI.NumberTheory.EllipticRank
open Casting
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
open HX Obj
abbrev Casting.Playhouse.soloBand (z:Playhouse) (v:View):
  Housing.Action (z.showing v).env (z.showing v).stock (z.box v):=
 z.band v .solo
end OAI.NumberTheory.EllipticRank
namespace OAI.NumberTheory.EllipticRank.Casting.Showpiece
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
open HX Obj
variable {z:Playhouse} (b:Showpiece z) (v:View)
namespace Signed
variable {b} {t:Souvenirs z} (s:b.Signed t)
include s
theorem stable {x} (hx:(z.raw v).Width x):
  (z.soloBand v).Stable (b.pit v x):=
 fun k=> z.keeps_pin v (s.sharp v hx) k _ (s.solo v hx)
def session {x} (hx:(z.raw v).Width x):
  Housing.Action (z.showing v).env (z.showing v).stock ((b.plates v .solo).V x):=
 (z.soloBand v).sub (b.pit v x) (s.stable v hx)
theorem spark {x} (hx:(z.raw v).Width x)
  {a tol} (h:(z.showing v).Ready tol a) (nn:0≤ tol) (mod:v.level.Mod tol):
  ((s.session v hx).gate a).ker.dim≤ v.level.res tol* (z.box v).dim:=
 ((z.soloBand v).ker_sub_le (b.pit v x) (.inr a) (s.stable v hx)).trans
  (z.beat_active v .solo h nn mod)
variable (k:(z.showing v).Key)
abbrev op {x} (hx:(z.raw v).Width x):=(s.session v hx).atKey k
theorem legal_op:Legal (fun x hx=> s.op v k (x:=x) hx):=by
 change Legal (fun x hx=> (z.soloBand v).atSub (b.pit v x) k (s.stable v hx))
 suffices ∀ f:(U:(z.box v).Sub)→ (z.soloBand v).Stable U→ ((HX.Hom (U.obj) (U.obj))),
   Legal f→ Legal (fun x hx=> f (b.pit v x) (s.stable v hx)) from
  this (fun U e=> (z.soloBand v).atSub U k e) ((z.soloBand v).legal_atSub k)
 intro f h
 apply legal_fun
 intro I x hx
 apply plot_fun
 intro J ρ y hy
 exact (h.map ((b.legal_pit v).map (hx.reindex ρ))).app hy
theorem links {x y} (hx:(z.raw v).Width x) (hy:(z.raw v).Width y)
  (f:(HX.Hom ((b.plates v .solo).V x) ((b.plates v .solo).V y)))
  {u} (hu:(z.showing v).Sharp u) (e:f.graph.zone= z.pins v u):
  f.Links (s.op v k hx) (s.op v k hy):=by
 refine (z.soloBand v).links_of_billboard (b.pit v x) (b.pit v y) k
  (s.stable v hx) (s.stable v hy) f ?_
 apply z.keeps_pins v hu k
 exact (Hom.zone_billboard (U:=b.pit v x) (V:=b.pit v y) f).trans e
def jam:Jam (b.plates v .solo) (b.grid v .solo) where
 op:=s.op v k
 legal_op:=s.legal_op v k
 clean {x} hx:=by
  have:=(z.raw v).g_small
  exact (z.soloBand v).sub_weight (b.pit v x) k (s.stable v hx)
   (z.gauge v).ht_isWeight (z.ht_beat v .solo k) ((b.plates v .solo).ht_v x)
 strut {x y M} hx hy d:=
  (z.soloBand v).links_of_map (b.pit v x) (b.pit v y) k
   (s.stable v hx) (s.stable v hy) d (z.beat_bank v .solo k M)
 ev hs hx hy:=
  s.links v k hx hy _ (s.ev v hs hx).sharp (s.ev v hs hx).solo
 br hs ha:=
  s.links v k hs.mu hs.mu _ (s.br v hs ha).sharp (s.br v hs ha).solo
end Signed
end OAI.NumberTheory.EllipticRank.Casting.Showpiece
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Apex.Drum
open Gate
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι:Type} [Fintype ι] {E:Studio ι}
variable {A:Problem ι} {R I:Type} {k:ℕ}
variable {f f' :E.Ω→ X A R I k} {g:E.Ω→ Y A R}
variable [Finite R] [Finite I]
 (spirit:Spirit E) {a b M claim:ℝ}
 (ready:Ready A k a b M claim) (small:(Nat.card I:ℝ)* k≤ M)
 (w:E.lex.Seat (fuel E A R))
include spirit ready small
lemma forwardH (tx:XTyped f)
  {τ:E.lex.Trace} {G:Exact E.Ω}
  (h:τ.Good G) (l:τ.Live G f) (n:w.root∉ τ.roots):
  val E R I k a b claim≤
    (τ.enlarge {w.root}).H (G+ tap w.sym) (output A f w.sym)+
     (2*k+ 1/a)* (xCap E A R I k- τ.H G f):=by
 have j:=spirit.lower ready small (w.add_good h n 0) (l.enlarge_left _ _)
  (.le Test.snd_le) tx (fuel_typed w)
 rwa [H_fresh w h n l,(fuel_open ..).rate,add_sub_add_right_eq_sub] at j
omit spirit ready small in
structure Safe (a b:ℝ) (m u δ:ℝ):Prop where
 nn:0≤ δ
 fwd: ∀ q∈ Set.Icc a b,1+u≤ (1+δ)*(1-q)+ m*q
 down: ∀ q∈ Set.Icc a b, -(1+u)≤ (-1+δ)*(1-q)+ (-m)*q
 up: ∀ q∈ Set.Icc a b,1≤ (1+δ)*(1-q)+ 0*q
lemma return_trip (tx:XTyped f) {m u δ} (safe:Safe a b m u δ):
  Bounce w f (output A f w.sym) m u
   ((xCap E A R I k- val E R I k a b claim)+ 3*(δ*xCap E A R I k)):=by
 have tw:=fuel_typed w
 apply Trampoline.bounce (p:=xPad E A R I k)
  (yp:=fun z=> output A z.sym w.sym) (cap:=xCap E A R I k)
 exact {
  xknown _:=output_live tx tw (.le Test.fst_le) (.le Test.snd_le)
  pknown z _:=output_live (xPad_typed z) tw (.le Test.fst_le) (.le Test.snd_le)
  copy z _:=(tx.add (xPad_typed z)).cheap.unit _
  forward z τ:=by
   simpa using (agreed_at (output_add tx (xPad_typed z) tw) _ τ).trans
    (output_may_fee (tx.add (xPad_typed z)) tw ready.range safe.nn safe.fwd τ)
  up z:=output_may_fee (xPad_typed z) tw ready.range safe.nn safe.up
  down z:=output_may_fee (xPad_typed z) tw ready.range safe.nn safe.down
  active z hz:=by
   have h:=forwardH spirit ready small w (xPad_typed z) (z.good 0) .refl (by simpa)
   rw [H_self,(xPad_open ..).rate,sub_self,mul_zero,add_zero,start_enlarge,
    Finset.union_comm,Finset.singleton_union] at h
   rw [add_comm]
   exact (sub_add_cancel _ _).ge.trans (add_le_add le_rfl h)
 }
omit spirit ready small in
lemma safe_zero (ha:0≤ a) (hab:a≤ b) (hb:b≤ 1/2):
   Safe a b 0 0 (2*b):=by
 have t: ∀ q∈ Set.Icc a b,b≤ 2*b*(1-q):=by
   intro q h
   nlinarith only [ha,hab,h.2.trans hb]
 constructor
 · linarith only [ha,hab]
 all_goals
   intro q h
   linarith only [ha,h.1,h.2,t q h]
lemma liftH (tx:XTyped f)
  {τ:E.lex.Trace} {G:Exact E.Ω}
  (h:τ.Good G) (l:τ.Live G f) (n:w.root∉ τ.roots):
  τ.H G f≤
    (τ.enlarge {w.root}).H (G+ tap w.sym) (output A f w.sym)+
     ((xCap E A R I k- val E R I k a b claim)+ 3*(2*b*xCap E A R I k)):=
 H_bounce (return_trip spirit ready small w tx (safe_zero ready.a_pos.le ready.a_le ready.b_le))
  n h l (output_live tx (fuel_typed w) (l.enlarge_left _ _) (.le Test.snd_le))
end Drum
end Apex
end EllipticRank
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace Trace
open Config
variable {τ:E.Trace} {c d:E.Chart} {X:Exact E.Ω} {α:Type} {f:E.Ω→ α}
theorem Good.mint (g:τ.Good X) (l:τ.Live X f) (o:Function.Surjective f):
  ∀ᶠ d in E.charts, ∃ y,τ.Coin X f y∧ d.Colors f y:=
 (g.mount l o).mono fun _ ⟨_,h⟩=> ⟨_,h.coin,h.colors⟩
lemma Live.wrap (l:τ.Live X f):τ.Live X (Env.wrap f):=
 l.of fun _ _ h=> Subtype.ext h
lemma Good.mint_range (g:τ.Good X) (l:τ.Live X f):
  ∀ᶠ d in E.charts, ∃ y,τ.Coin X (wrap f) y∧ d.Colors (wrap f) y:=
 g.mint l.wrap (wrap_onto _)
lemma Good.H_wrap (g:τ.Good X) (l:τ.Live X f):
  τ.H X (wrap f)= τ.H X f:=
 le_antisymm (g.H_mono l (fun _ _ e=> Subtype.ext e))
  (g.H_mono l.wrap (fun _ _ e=> congrArg Subtype.val e))
namespace Coin
variable {x:Station E.C α} (h:τ.Coin X f x)
include h
lemma H_le {F:Type} (k:α→ F):
  x.reel.H k* (E.D/ E.Z)≤ τ.H X (k∘ f):=by
 rw [← tariff_tap x.ready.toStock]
 exact h.bound (.exact 1 k)
lemma Q_le (T:Exact α):
  (E.single x).Q none 0 (T.dil E.D)/ E.Z≤ τ.p (X.stamp 0+ T.pull f):=
 (div_le_div_of_nonneg_right (Kit.Q_single_cold _ _).le E.Z_pos.le).trans (h.bound _)
lemma H_roster {z:Ctx E.flow} (r:E.Roster z) (l:Disjoint τ.roots r.roots)
  {F:Type} (k:α× z.Ω→ F):
  (x.reel.prod (Kit.rig z 0)).H k* (E.D/ E.Z)≤
    (τ.enlarge r.roots).H (X+ tap r.vec) (fun w=> k (f w,r.vec w)):=by
 rw [← tariff_tap (x.ready.prod (Kit.rig_ready z)).toStock]
 rw [H,Test.add_stamp]
 exact h.joint z r l (.exact 1 k)
lemma H_ctx {z:Ctx E.flow} (r:E.Roster z) (l:Disjoint τ.roots r.roots)
  {F:Type} (k:α× z.Ω→ F):
  ((E.single x).prod z).ent k* (E.D/ E.Z)≤
    (τ.enlarge r.roots).H (X+ tap r.vec) (fun w=> k (f w,r.vec w)):=by
 have i:=(Kit.prod_zero_iso (E.single x) z).trans
  ((Kit.single_iso (E.kit.box x)).prod (.refl _))
 have t:=i.H (x.ready.prod (Kit.rig_ready z)).roll k
 rw [Kit.ent_eq]
 exact le_trans (mul_eq_mul_right_iff.mpr (.inl t)).le (h.H_roster r l k)
lemma H_seat {β:Type} {y:Station E.C β} (s:E.Seat y)
  (m:s.root∉ τ.roots) {F:Type} (k:α× β→ F):
  (x.reel.prod y.reel).H k* (E.D/ E.Z)≤
   (τ.enlarge {s.root}).H (X+ tap s.sym) (fun w=> k (f w,s.sym w)):=by
 have i:=(Reel.Iso.refl x.reel).prod (Kit.single_iso (E.kit.box y))
 rw [← i.H (x.ready.prod y.ready).roll k,← s.roots_roster]
 exact h.H_roster s.roster (by simpa [s.roots_roster]) k
end Coin
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum
variable {ι:Type} [Fintype ι] {E:Studio ι} {A:Problem ι}
variable {τ:E.lex.Trace} {G:Exact E.Ω}
namespace Roll
variable {R I:Type} [Finite R] [Finite I] {k:ℕ}
structure Pack (E:Studio ι) (A:Problem ι) (R I:Type) (k:ℕ) where
 f:E.Ω→ X A R I k
 g:E.Ω→ Y A R
 tx:XTyped f
 ty:YTyped g
namespace Pack
variable (P:Pack E A R I k)
def bit:((A.repeatOn R (I× Fin k))).Wire→ E.Ω→ Dig:=
 Sum.elim (fun x t=> read (P.f t x.1 x.2.1.1 x.2.2) x.2.1.2)
  (fun y t=> P.g t y.1 y.2)
lemma typed:Ping.Typed P.bit:=by
 rintro (x | y)
 · exact (P.tx ..).map (fun b=> read b x.2.1.2)
 · exact P.ty ..
def all (t):=(P.f t,P.g t)
lemma live (l:τ.Live G P.all):τ.Live G (Ping.wire P.bit):=by
 refine Live.pi ?_
 rintro (x | y)
 · exact l.map fun p=> read (p.1 x.1 x.2.1.1 x.2.2) x.2.1.2
 · exact l.map fun p=> p.2 y.1 y.2
lemma height (l:τ.Live G P.all) (g:τ.Good G):
   τ.H G P.all≤ τ.H G (Ping.wire P.bit):=by
 refine g.H_mono (P.live l) fun _ _ h=> Prod.ext ?_ ?_
 · exact funext fun r=> funext fun i=> funext fun x=>
    ext fun j=> congrFun h (.inl (r,(i,j),x))
 · exact funext fun r=> funext fun y=> congrFun h (.inr (r,y))
def tick (z:((A.repeatOn R (I× Fin k))).Z):=z.2.1.2
def atX (s:Bits k→ Bits k):E.Ω→ X A R I k:=
 fun t r i x=> s (P.f t r i x)
omit [Finite R] [Finite I] in
lemma type_at (s):XTyped (P.atX s):=fun r i x=> (P.tx r i x).map _
def view (s:Bits k→ Bits k) (z:((A.repeatOn R (I× Fin k))).Z):=
 fun t=> output A (P.atX s) P.g t z.1 z.2.1.1 z.2.2
def raise (j:Fin k) (x:Bits k):=scale j* x
def loft (j:Fin k) (x:Bits k):=lift j (read x j)
def raised (z):=P.view (raise (tick z)) z
private lemma map_sum {J M N:Type} [Finite J] [AddCommMonoid M] [AddCommMonoid N]
  (e:M →+ N) (v:J→ E.Ω→ M):
  (fun t=> e ((∑ᶠ i,v i) t))= ∑ᶠ i,fun t=> e (v i t):=by
 let:=Fintype.ofFinite J
 funext
 simp [finsum_eq_sum_of_fintype]
lemma raised_agree (z):
  Agree (P.raised z) (fun t=> scale (tick z)* P.view id z t):=by
 have via:=map_sum (E:=E) (AddMonoidHom.mulLeft (scale (tick z)))
  (J:=Paths A z.2.2)
 rw [show (fun t=> scale (tick z)* P.view id z t)=
  (fun t=> AddMonoidHom.mulLeft (scale (tick z))
   ((fun u=> output A P.f P.g u z.1 z.2.1.1 z.2.2) t)) from rfl]
 rw [output_paths,via,raised]
 unfold view
 rw [output_paths]
 exact agree_fin fun p=> beam.mul _ (P.tx ..).color (P.ty ..).color _
lemma raised_peel (z):
  Agree (P.raised z) (P.view (low (tick z)) z+ P.view (loft (tick z)) z):=by
 unfold raised view
 rw [show P.atX (raise (tick z))= P.atX (low (tick z))+ P.atX (loft (tick z)) from
  funext fun _=> funext fun _=> funext fun _=> funext fun _=> peel ..]
 intro S p
 exact (output_add (P.type_at _) (P.type_at _) P.ty S p).map
  (fun v=> v z.1 z.2.1.1 z.2.2)
def paths (z:((A.repeatOn R (I× Fin k))).Z):Paths A z.2.2≃ Paths (A.repeatOn R (I× Fin k)) z where
 toFun p:=⟨((z.1,z.2.1,p.1.1),(z.1,p.1.2)),rfl,rfl,rfl,p.2⟩
 invFun p:=⟨(p.1.1.2.2,p.1.2.2),p.2.2.2.2⟩
 left_inv _:=rfl
 right_inv p:=Subtype.ext <| Prod.ext
  (Prod.ext p.2.1.symm (Prod.ext p.2.2.2.1.symm rfl)) (Prod.ext p.2.2.1.symm rfl)
lemma loft_agree (z:((A.repeatOn R (I× Fin k))).Z):
  Agree (P.view (loft (tick z)) z) (fun t=> lift (tick z) (Ping.sum P.bit z t)):=by
 rw [Ping.paths z, ← finsum_comp_equiv (paths z),map_sum]
 unfold view
 rw [output_paths]
 refine agree_fin fun p=> ?_
 refine Agree.trans (Agree.of_eq ?_)
  (proj_map _ ((P.typed _).color.mul (P.typed _).color) _)
 unfold beam
 apply congrArg (ANG.proj (A.sz z.2.2))
 funext
 exact (link ..).symm
end Pack
end Roll
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum
variable {ι:Type} [Fintype ι] {E:Studio ι} {A:Problem ι}
variable {τ:E.lex.Trace} {G:Exact E.Ω}
namespace Ping
variable {f g:A.Wire→ E.Ω→ Dig} {d ρ a:ℝ}
def strike (G:Exact E.Ω) (f:A.Wire→ E.Ω→ Dig) (d ρ:ℝ):=
 G.stamp 0+ tap (wire f) d+ tap (gate f) (d+ρ)
lemma exchange {cost:ℝ} (hf:Typed f) (live:τ.Live G (wire f)) (good:τ.Good G)
   (bid:τ.Bid none (strike G f d ρ) cost)
   (pos:0< a) (r:A.Range a (1-a)) (low:0≤ ρ) (le:ρ≤ 1) (nn:0≤ d)
   (P:Crowd E A) (apart:Disjoint τ.roots P.roots):
   ρ* activation P≤ cost+ (1/a)* cap E A- (d+1/a)* τ.H G (wire f):=by
 have meal (t):τ.Good (G.stamp 0+ tap (wire f) t):=
   (good.stamp 0).tap (Knows.stamp_r.mpr live) _
 have hot:τ.Good (strike G f d ρ):=
   (meal d).tap ((Knows.stamp_r.mpr (hf.live live)).up Test.fst_le) _
 let σ:=τ.enlarge P.roots
 have prep:σ.Bid none (strike G f d ρ+ tap P.sym d) (cost+ d* cap E A):=
   (hot.enlarge (P.good d) apart).bid.mono (by
    rw [hot.enlarge_p (P.good d) apart,base]
    exact add_le_add (bid.cold hot) le_rfl)
 let D:=1/a
 have dn:0≤ D:=by unfold D; positivity
 have pay:σ.May (tap (wire f- P.sym) (d+D)) (tap (wire f- P.sym) d)
    (((d+D)-d)* cap E A):=
   (hf.sub (typed P)).pack.climb σ (le_add_of_nonneg_right dn)
 unfold strike at prep
 have half:=(prep.use pay (Test.tap_sub (Test.subleft _ (Test.subleft _ Test.snd_le)) Test.snd_le)).free
   (recover hf (typed P) pos r le (d:=d)) (by
    rw [show wire (crew P)= P.sym from rfl]
    exact (Test.both (Test.both (Test.both (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.snd_le))) (Test.subleft _ Test.snd_le)) (Test.subleft _ (Test.subleft _ Test.snd_le))) Test.snd_le))
 have late:σ.Bid none (G.stamp 0+ tap (wire f)+ tap P.sym D) (D* cap E A):=
   ((meal 0).enlarge (P.good D) apart).bid.mono (by
    rw [(meal 0).enlarge_p (P.good D) apart,base,good.H_at live le_rfl,zero_mul,zero_add])
 have bell:=late.free ((gate_live P σ D).at_depth D) Test.snd_le
 have hang:=bell.free
   (May.le (A:=tap (wire f- P.sym)) (B:=tap (wire f)+ tap P.sym D)
    (Test.tap_sub Test.fst_le ((Test.exact_mono dn).trans Test.snd_le))) (Test.both (Test.subleft _ (Test.subleft _ Test.snd_le)) (Test.subleft _ Test.snd_le))
 have hunt:σ.Bid none (G.stamp 0+ (tap (wire f- P.sym) (d+D)+ high P (d+D) ρ)) _:=
   half.stitch hang (.add
    (.retain_plain (Test.subleft _ (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le))))
     (by rw [Test.stamp_stamp]; exact (Test.subleft _ (Test.subleft _ (Test.subleft _ Test.fst_le)))))
    (.add (.tap (d+D) 0 (Test.subleft _ Test.snd_le) Test.snd_le (by linarith only))
     (.add (.tap d D (Test.subleft _ (Test.subleft _ Test.snd_le)) (Test.subleft _ (Test.subleft _ Test.snd_le)) le_rfl)
      (.tap (d+ρ) D Test.snd_le (Test.subleft _ Test.snd_le) (by linarith only)))))
 have result:=(hunt.down ?_).cold
   ((meal (d+D)).enlarge (high_good P (d+D) ρ) apart)
 · rw [(meal (d+D)).enlarge_p (high_good P (d+D) ρ) apart,
    good.H_at live (add_nonneg nn dn)] at result
   change _≤ cost+ D* _- (d+D)*_
   linarith only [result,high_bound P (d+D) ρ low]
 · exact Test.both (Test.both Test.fst_le
    (Test.tap_of_sub P.sym (Test.subright _ Test.fst_le) (Test.subright _ (Test.subright _ Test.fst_le)))) (Test.subright _ Test.snd_le)
end Ping
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Showpiece
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
open HX Obj
variable {z:Playhouse} (b:Showpiece z) (v:View)
set_option synthInstance.maxSize 2048 in
theorem double {plain} (a:Plates plain) [SectionPage a] {x} (hx:a.Width x):
  (Hom.id (a.V x)+ Hom.id (a.V x)).Injective:=by
 have e:a.natMat 2= 1+ 1:=by
  have t:a.k.nn 2= 1+ 1:=by
   obtain ⟨j,k,h⟩:=exists_rep_hy a.k
   have u:=NF.rep_fieldOne h
   apply ((NF.rep_nn h (rep_std j (2:ℕ))).eq_iff (NF.rep_fieldAdd h u u)).mpr
   exact .of_forall fun i=> by norm_num
  rw [Params.natMat,t,Params.scalar_add,Params.scalar_one]
 rw [← a.vx_one hx, ← a.vx_add hx.diag hx.diag, ← e]
 apply a.vx_nat_inj hx hx (std_lt.mpr (by decide:(0:ℕ)< 2))
 have k:Grow a.sharp.v 1 ((a.T:Hy ℝ)^4):=by simpa using a.bounds.1.grow.pow 4
 have q:a.sharp.Mod (hlog 2):=
  a.sharp.mod_one.of_between ((by norm_num:(0:Hy ℝ)≤ 1/2).trans ScaleSeq.hlog_two.1)
   ScaleSeq.hlog_two.2
 have t:a.sharp.Tiny (a.logSize 2):=by
  unfold Params.logSize
  rw [show ((2:fixed ℕ):fixed ℝ)= 2 by norm_num]
  intro b
  apply Grow.trans_much q (k.trans_much a.on_n.2)
  simpa only [one_mul,div_mul_cancel₀ _ a.on_n.1.ne'] using Grow.mul b (Grow.refl (a.n:Hy ℝ))
 change a.sharp.Tiny (max (x+ a.logSize 2- x) 0)
 rw [add_sub_cancel_left]
 exact t.max a.sharp.tiny_zero
open ScaleSeq
private theorem ejHeight9 {i j:ℕ} (p:i< j):EjS i≤ EjS j:=by
 apply le_of_lt
 intro e
 exact Ej_gap p (Grow.change (Grow.change (EjS_cmp j).2 e) (EjS_cmp i).1)
private theorem firstRoll9 {w:Hy ℝ} (nn:0≤ w) (b:w≤ Q 500000000):
  (EjS 8).Mod w:=by
 have v:Q 500000000≤ Ej 8:=by
  have c:=Much.abs_lt (Q_gap (show 500000000< 510000000 by decide))
  have d:Q 500000000< Q 510000000:=by
   have u:=Much.abs_lt (show Much (Q 500000000) (Q 500000000) (Q 510000000) from
    (Grow.base_of_le le_rfl).trans_much (Q_gap (by decide)))
   rwa [abs_of_pos (Q_pos _),abs_of_pos (Q_pos _)] at u
  exact d.le.trans (Ej_zero ▸ (Ej_trigger 8).1)
 exact Scale.Mod.of_between (EjS_cmp 8).2 nn (b.trans v)
private theorem smallCharge9:
  (EjS 50).Mod (Ej 20)⁻¹∧ (EjS 8).Tiny (Ej 20)⁻¹:=by
 have h:1≤ Ej 20:=(by norm_num:(1:Hy ℝ)≤ 2).trans (Ej_two_le 20)
 have p:=zero_lt_one.trans_le h
 refine ⟨(EjS 50).mod_one.of_between (inv_nonneg.mpr p.le) (inv_le_one_of_one_le₀ h),?_⟩
 intro e
 have t:=(Grow.change e (EjS_cmp 8).1).mul (Grow.refl (Ej 20))
 rw [one_mul,inv_mul_cancel₀ p.ne'] at t
 exact Ej_gap (show 8< 20 by decide) t
private theorem smallGate9 (w:Hy ℝ) (c:1≤ w) (b:w≤ Q 500000000)
  (x:(EjS 50).R) (nx:0≤ x)
  (h:x≤ (EjS 50).res (Ej 20)⁻¹* (EjS 50).res w):
  (EjS 8).Tiny x.val:=by
 have l:=ejHeight9 (show 8< 50 by decide)
 have wm:=firstRoll9 (zero_le_one.trans c) b
 have m:=smallCharge9.1.mul (wm.mono l)
 rw [← Scale.res_mul smallCharge9.1 (wm.mono l)] at h
 have u:(EjS 8).Tiny ((Ej 20)⁻¹* w):=Much.mul_bounded smallCharge9.2 wm
 have e:(EjS 50).Tiny (((Ej 20)⁻¹* w)- ((EjS 50).res ((Ej 20)⁻¹* w)).val):=
  Scale.res_approx m
 have v:=u.sub (e.mono l)
 rw [sub_sub_cancel] at v
 apply Grow.trans_much _ v
 apply Grow.of_abs_le
 have a:0≤ x.val:=nx
 have d:=Scale.R.val_le.mpr h
 rwa [abs_of_nonneg a,abs_of_nonneg (a.trans d)]
namespace Signed
variable {b} {t:Souvenirs z} (s:b.Signed t)
set_option synthInstance.maxSize 2048 in
abbrev opener:=s.session .high (x:=1) ⟨zero_le_one,Scale.mod_one _⟩
set_option synthInstance.maxSize 2048 in
theorem start {a} (h:(z.showing .high).Ready (Ej 20)⁻¹ a):
  (EjS 8).Tiny (s.opener.gate a).ker.dim.val:=by
 have n:=(by norm_num:(0:Hy ℝ)≤ 2).trans (Ej_two_le 20)
 have h₁:=s.spark .high (x:=1) ⟨zero_le_one,Scale.mod_one _⟩ h
  (inv_nonneg.mpr n) smallCharge9.1
 rw [(z.showing .high).dim_booth] at h₁
 exact smallGate9 _ (z.showing .high).dimensions.2.1 z.width _
  (s.opener.gate a).ker.dim_nonneg h₁
end Signed
end OAI.NumberTheory.EllipticRank.Casting.Showpiece
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
namespace Trace
open Config
variable {τ:E.Trace} {c d:E.Chart} {X:Exact E.Ω} {α:Type} {f:E.Ω→ α}
open Spectrum
variable [WAPI]
lemma Mount.casts (h:τ.Mount c d X f) (e:Estate E.kit):d.Casts f h.medal:=by
 intro v
 have wx:=e.watch h.echo.left v
 have wy:=h.stock.watches (e.arena v)
 have wz:=e.watch h.stock.promote v
 refine World.Carries.trans ?_
   ((h.book.carries wx wy).trans (wy.flight h.stock.promote.toStock wz))
 refine Sees.carries (e.watch d.reel_ready v) wx (g:=id) (m:=0) ?_ ?_
 · refine .of_forall fun s=> Reel.bare_grows Function.surjective_id ?_
   rw [pull_id,shift_zero]
   exact ⟨0,(add_zero _).symm⟩
 · exact funext fun z=> h.uses.emb (d.emb (d.reel.port z))
theorem Good.mint_cast (g:τ.Good X) (e:Estate E.kit)
  (l:τ.Live X f) (o:Function.Surjective f):
  ∀ᶠ d in E.charts, ∃ y,τ.Coin X f y∧ d.Colors f y∧ d.Casts f y:=
 (g.mount l o).mono fun _ ⟨_,h⟩=> ⟨_,h.coin,h.colors,h.casts e⟩
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum
variable {ι:Type} [Fintype ι] {E:Studio ι} {A:Problem ι}
variable {τ:E.lex.Trace} {G:Exact E.Ω}
namespace Ping
variable {f g:A.Wire→ E.Ω→ Dig} {d ρ a:ℝ}
variable {α β:Type}
variable {p p₁ p₂:A.Wire→ ℝ} {q q₁ q₂:A.Z→ ℝ}
variable {V:A.Z→ E.Ω→ α}
variable {x y:ℝ}
def cost (E:Studio ι) (p:A.Wire→ ℝ):=
 ∑ᶠ i,p i* fee E i
def Tray (τ:E.lex.Trace) (G:Exact E.Ω) (f:A.Wire→ E.Ω→ Dig)
  (V:A.Z→ E.Ω→ α) (p:A.Wire→ ℝ) (q:A.Z→ ℝ) (x:ℝ):=
 τ.Bid none (G.stamp 0+ (∑ᶠ i,tap (f i) (p i))+ ∑ᶠ z,tap (V z) (q z)) (x+ cost E p)
private lemma pass {B C:Exact E.Ω} (h:τ.Bid none B x)
  (e: ∀ S:Realm E,S.Has B→ S.Has C):
  τ.Bid none C x:=
 (h.free (may e) le_rfl).down Test.snd_le
namespace Tray
lemma serve (hf:Typed f) (live:τ.Live G (wire f)) (good:τ.Good G)
  (pos: ∀ i,0≤ p i) (out: ∀ S:Realm E,
   (∀ i,S.Held (f i) (p i))→ ∀ z,S.Held (V z) (q z)):
  Tray τ G f V p q 0:=by
 let:=Fintype.ofFinite A.Wire
 let:=Fintype.ofFinite A.Z
 simp only [Tray,cost,finsum_eq_sum_of_fintype]
 have fill:=(good.stamp 0).bid
 rw [good.zero] at fill
 have charge i:τ.May (tap (f i) (p i)) (G.stamp 0) (p i* fee E i):=by
  simpa using ((hf.cheap i).climb τ (pos i)).trans ((live.map (· i)).at_depth 0)
 apply pass (fill.use (May.sum fun i _=> charge i) le_rfl)
 simp only [tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
  Finset.mem_univ,true_implies]
 exact fun S h=> ⟨h,out S h.2⟩
lemma toast (live:τ.Live G (wire f)) (good:τ.Good G)
  {F:E.Ω→ β} (meal:τ.Live G F)
  (out: ∀ S:Realm E,S.Held F 1→ ∀ z,S.Held (V z) (q z)):
  Tray τ G f V (fun _=> 0) q (τ.H G F):=by
 let:=Fintype.ofFinite A.Wire
 let:=Fintype.ofFinite A.Z
 simp only [Tray,cost,finsum_eq_sum_of_fintype,zero_mul,Finset.sum_const_zero,add_zero]
 apply pass ((good.H_bid meal).free (live.at_depth 0) Test.fst_le)
 simp only [tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
  Finset.mem_univ,true_implies]
 exact fun S h=> ⟨⟨h.1.1,fun i=> h.2.map (· i)⟩,out S h.1.2⟩
lemma replace {W:A.Z→ E.Ω→ β} (h:Tray τ G f V p q x)
  (out: ∀ S:Realm E,(∀ i,S.Held (f i) (p i))→
   ∀ z,S.Held (V z) (q z)→ S.Held (W z) (q z)):
  Tray τ G f W p q x:=by
 let:=Fintype.ofFinite A.Wire
 let:=Fintype.ofFinite A.Z
 simp only [Tray,finsum_eq_sum_of_fintype] at*
 apply pass h
 simp only [tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
  Finset.mem_univ,true_implies]
 exact fun S s=> ⟨s.1,fun z=> out S s.1.2 z (s.2 z)⟩
lemma carry (h:Tray τ G f V p₁ q₁ x) (k:Tray τ G f V p₂ q₂ 0)
   (e: ∀ i,p i= p₁ i+ p₂ i) (l: ∀ z,q z≤ q₁ z+ q₂ z):
   Tray τ G f V p q x:=by
 let:=Fintype.ofFinite A.Wire
 let:=Fintype.ofFinite A.Z
 simp only [Tray,finsum_eq_sum_of_fintype] at*
 rw [show cost E p= cost E p₁+ (0+ cost E p₂) by
   simp [cost,finsum_eq_sum_of_fintype,e,add_mul,Finset.sum_add_distrib], ← add_assoc]
 refine h.stitch k (.add (.add (.retain_plain (Test.subleft _ Test.fst_le)
    (by rw [Test.stamp_stamp]; exact (Test.subleft _ Test.fst_le)))
   (.sum fun i _=> .tap _ _ ?_ ?_ (e i).le)) (.sum fun z _=> .tap _ _ ?_ ?_ (l z)))
 · exact (Test.le_total (fun i=> tap (f i) (p₁ i)) i).trans (Test.subleft _ Test.snd_le)
 · exact (Test.le_total (fun i=> tap (f i) (p₂ i)) i).trans (Test.subleft _ Test.snd_le)
 · exact (Test.le_total (fun z=> tap (V z) (q₁ z)) z).trans Test.snd_le
 · exact (Test.le_total (fun z=> tap (V z) (q₂ z)) z).trans Test.snd_le
lemma settle (h:Tray τ G f (sum f) (fun _=> d) (fun _=> d+ρ) x):
  τ.Bid none (strike G f d ρ) (x+ d* cap E A):=by
 let:=Fintype.ofFinite A.Wire
 let:=Fintype.ofFinite A.Z
 unfold Tray at h
 simp only [finsum_eq_sum_of_fintype] at h
 rw [show d* cap E A= cost E (A:=A) (fun _=> d) by rw [cap,cost,mul_finsum]; rfl]
 apply pass h
 simp only [strike,tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
  Finset.mem_univ,true_implies]
 exact fun _ s=> ⟨⟨s.1.1,.pi s.1.2⟩,.pi s.2⟩
end Tray
end Ping
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Showpiece
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
open HX Obj
variable {z:Playhouse} (b:Showpiece z) (v:View)
open Flux ScaleSeq
section
open NSA.Transfer.Prog
set_option maxHeartbeats 850000 in
private theorem readyInverse9 (e:Hy Housing.Env) (S:Housing.Stencil.Stocks e)
  (t:Hy ℝ) (g:Housing.Stencil.Tables e S)
  (h:readProp _ (fun q=> Housing.Ready q.1.1.1.2 q.1.1.2 q.1.2⁻¹ q.2)
   (push _ (fun q=> Housing.Stock.Table q.1.2) _
    (push _ (fun _=> ℝ) _ (push _ (fun q=> Housing.Stock q.2.d) _
     (push Unit (fun _=> Housing.Env) _ empty e) S) t) g)):
  Housing.Stencil.ReadyAt e S t⁻¹ g:=by
 obtain ⟨j,E,T,he,ht⟩:=pair_rep_hy e t
 have m:=models_push _ (fun _=> Housing.Env) _ _ _ _ _ (@models_empty j) he
 obtain ⟨r,R,hR⟩:=(rep_readType _ (fun q=> Housing.Stock q.2.d) _ _ m).exists_rep S
 have n:=models_push _ (fun q=> Housing.Stock q.2.d) _ _ _ _ _ (m.reidx r) hR
 obtain ⟨u,U,hU⟩:=(rep_readType _ (fun q=> Housing.Stock.Table q.2) _ _ n).exists_rep g
 have v:=(ht.reidx r).reidx u
 have l:=models_push _ (fun _=> ℝ) _ _ _ _ _ (n.reidx u) v
 have k:=models_push _ (fun _=> ℝ) _ _ _ _ _ (n.reidx u) (Lift.rep_map (fun x:ℝ=> x⁻¹) v)
 have a:=models_push _ (fun q=> Housing.Stock.Table q.1.2) _ _ _ _ _ l hU
 have b:=models_push _ (fun q=> Housing.Stock.Table q.1.2) _ _ _ _ _ k hU
 exact (tr_readProp _ (fun q=> Housing.Ready q.1.1.1.2 q.1.1.2 q.1.2 q.2) _ _ b).mpr
  ((tr_readProp _ (fun q=> Housing.Ready q.1.1.1.2 q.1.1.2 q.1.2⁻¹ q.2) _ _ a).mp h)
end
set_option synthInstance.maxSize 2048 in
theorem Premiere.setup {b:Showpiece z} (p:b.Premiere)
  (a:Request (z.fuel .high).toMill)
  (e:(b.plates .high .solo).V 1= a.V)
  (h: ∀ j:Jam (b.plates .high .solo) (b.grid .high .solo),
   a.Good (e ▸ (j.first))):
  Nonempty a.Setup:=by
 cases a with
 | mk V=>
  change _= V at e
  subst V
  obtain ⟨t,s⟩:=p.souvenirs
  exact ⟨{
   e:=(z.showing .high).env
   S:=(z.showing .high).stock
   tolInv:=Ej 20
   veto:=p.veto
   action:=s.opener
   good_scalar:=fun c _=> h (s.jam .high (.inl c))
   good_gate:=fun g _=> h (s.jam .high (.inr g))
   activate:=fun g _ h=> s.start (readyInverse9 (z.showing .high).env
    (z.showing .high).stock (Ej 20) g h)
   double:=double (b.plates .high .solo) ⟨zero_le_one,Scale.mod_one _⟩
  }⟩
end OAI.NumberTheory.EllipticRank.Casting.Showpiece
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open OAI.NumberTheory.RankCircuits.Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField
namespace Env
variable {E:Env}
open Config
variable {α β:Type}
def value (E:Env) (x:Station E.C α) (g:α→ β):=
 x.reel.H g* (E.D/ E.Z)
lemma value_nn (E:Env) (x:Station E.C α) (g:α→ β):0≤ E.value x g:=
 mul_nonneg (x.ready.roll.H_nonneg _) (div_nonneg E.D_pos.le E.Z_pos.le)
local instance cabLaunchInst0276x1:(fun {t:Sort _} (_:t)=> t) (@Kit.flow_laws):= @Kit.flow_laws
lemma value_pair (E:Env) (x:Station E.C α) {γ:Type} (g:α→ β) (k:α→ γ)
  (j:Function.Injective (fun a=> (g a,k a))):
  E.rate x≤ E.value x g+ E.value x k:=by
 rw [rate,value,value,← add_mul]
 apply mul_le_mul_of_nonneg_right _ (div_nonneg E.D_pos.le E.Z_pos.le)
 let b:=E.kit.box x
 have t:b.H (fun a=> (g a,k a))≤ b.H g+ b.H k:=b.ctx.ent_pair_le ..
 rw [b.H_inj j,Kit.e_eq,Kit.H_eq,Kit.H_eq] at t
 exact t
variable {c:E.Chart} {x:Station E.C α} {f:E.Ω→ α} {g:α→ β}
variable {y:Reel E.C x.Ω β}
lemma scripted_price (ry:y.Ready) (s:x.reel.Scripted y g)
  {T:Config E.S E.K β} (t:T.Good):
  y.price .cold T≤ x.reel.price .cold (pull g T):=by
 obtain ⟨a,h⟩:=s.zero
 have p:=h.price s.port x.ready.roll ry.roll .cold t
 simp only [shift_zero,sub_zero] at p
 rwa [add_comm,x.ready.roll.collapse x.ready.ported ((good_pull _).mpr t)] at p
lemma Chart.Colors.post (h:c.Colors f x) (ry:y.Ready) (s:x.reel.Scripted y g):
  c.Colors (g∘ f) ry.box where
 uses:=h.uses.map _
 cold t:=by
  have p:=(scripted_price ry s t).trans (h.cold ((good_pull _).mpr t))
  rw [pull_pull] at p
  exact p
namespace Trace
variable {τ:E.Trace} {X:Exact E.Ω}
lemma Coin.value_le (h:τ.Coin X f x) (g:α→ β):
 E.value x g≤ τ.H X (g∘ f):=h.H_le g
lemma Coin.post (h:τ.Coin X f x) (ry:y.Ready) (s:x.reel.Scripted y g)
   (ht:ry.ht≤ x.ready.ht)
   (low:τ.H X (g∘ f)≤ E.rate ry.box):
   τ.Coin X (g∘ f) ry.box:=by
 have b (T:Exact β):E.tariff y T≤ τ.p (X.stamp 0+ T.pull (g∘ f)):=by
   rw [← Test.pull_pull]
   apply le_trans _ (h.bound (T.pull g))
   rw [tariff,tariff,Test.pull_dil,manifest_pull]
   exact div_le_div_of_nonneg_right (scripted_price ry s (good_manifest _ _ _)) E.Z_pos.le
 refine ⟨h.frame,h.live.map _,le_antisymm ?_ low,b,?_,?_⟩
 · change y.H id* _≤ _
   rw [← tariff_tap ry.toStock]
   exact b (.exact 1 id)
 · intro z r l T
   have p:=h.joint z r l (T.pull (Prod.map g id))
   rw [Test.pull_pull] at p
   refine le_trans ?_ p
   rw [tariff,tariff,Test.pull_dil,manifest_pull]
   exact div_le_div_of_nonneg_right
    (s.cold x.ready.toStock ry.toStock (Kit.rig_ready z).toStock
     (good_manifest _ _ _)) E.Z_pos.le
 · exact fun S=> le_trans (add_le_add
    (div_le_div_of_nonneg_right ht E.Z_pos.le) le_rfl) (h.height S)
end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB114
open OAI.NumberTheory.RankCircuits.NSA
noncomputable section
universe u v w
variable {A:Type u} {B:Type v} {C:Type w}
private def mapH (s:Hy A) (f:A→ B):Hy B:=
 (germEquiv _).symm (GermKit.G.map f (germEquiv _ s))
private theorem mapH_rep {j:ShelfModel.Stage} {s:Hy A} {a:ShelfModel.Sample→ A}
  (h:Rep j s a) (f:A→ B):Rep j (mapH s f) (fun i=> f (a i)):=by
 apply rep_hy.mpr
 rw [mapH,Equiv.apply_symm_apply,rep_hy.mp h]
 rfl
private theorem mapH_comp (s:Hy A) (f:A→ B) (g:B→ C):
  mapH (mapH s f) g= mapH s (fun i=> g (f i)):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep (mapH_rep hs f) g).trans (mapH_rep hs (fun i=> g (f i))).symm)
private theorem mapH_id (s:Hy A):mapH s id= s:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have hs:Rep j s a:=rep_hy.mpr h.symm
 exact payload_inj ((mapH_rep hs id).trans hs.symm)
private theorem mapH_const (s:Hy A) (b:B):mapH s (fun _=> b)= std b:=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 exact payload_inj ((mapH_rep (rep_hy.mpr h.symm) (fun _=> b)).trans (rep_std j b).symm)
private theorem pairH_exists (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F): ∃ z:Hy (Sigma F),mapH z Sigma.fst= s∧
   ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ Sigma F),
    Rep j z a∧ Rep j x (fun i=> (a i).2):=by
 obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
 have h₀:Rep j s a:=rep_hy.mpr h.symm
 have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
 obtain ⟨r,y,hy⟩:=h₁.exists_rep x
 let p:ShelfModel.Sample→ Sigma F:=fun i=> ⟨a (r i),y i⟩
 exact ⟨germ r.stage p,payload_inj ((mapH_rep (rep_germ r.stage p) Sigma.fst).trans (h₀.reidx r).symm),
  r.stage,p,rep_germ _ _,hy⟩
private def pairH (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F):Hy (Sigma F):=
 (pairH_exists s F x e).choose
private theorem mapH_pair (s:Hy A) (F:A→ Type v) {I:Obj.{v}} (x:I)
  (e:I= mapH s F) (g:A→ C):
  mapH (pairH s F x e) (fun p=> g p.1)= mapH s g:=by
 rw [← mapH_comp _ Sigma.fst g]
 exact congrArg (fun q=> mapH q g) (pairH_exists s F x e).choose_spec.1
private def readH (s:Hy A) (F:A→ Type v) (f: ∀ a,F a)
  {I:Obj.{v}} (e:I= mapH s F):I:=by
 have h: ∃ x:I, ∃ (j:ShelfModel.Stage) (a:ShelfModel.Sample→ A),
    Rep j s a∧ Rep j x (fun i=> f (a i)):=by
  obtain ⟨j,a,h⟩:=GermKit.g_surj _ (germEquiv _ s)
  have h₀:Rep j s a:=rep_hy.mpr h.symm
  have h₁:Rep j I (fun i=> F (a i)):=e.symm ▸ mapH_rep h₀ F
  obtain ⟨x,hx⟩:=h₁.exists_represented (fun i=> f (a i))
  exact ⟨x,j,a,h₀,hx⟩
 exact h.choose
private def zipH (x:Hy A) (y:Hy B):Hy (A× B):=
 (germEquiv _).symm (GermKit.G.map₂ Prod.mk (germEquiv _ x) (germEquiv _ y))
private theorem mapH_fst (x:Hy A) (y:Hy B) (f:A→ C):
  mapH (zipH x y) (fun p=> f p.1)= mapH x f:=by
 obtain ⟨j,a,b,h,k⟩:=GermKit.pair_surj (germEquiv _ x) (germEquiv _ y)
 unfold mapH zipH
 rw [Equiv.apply_symm_apply,← h,← k]
 rfl
private def valH (s:Hy A) (f:A→ GermKit.D.{v}) {I:Obj.{v}}
  (e:I= mapH s (fun i=> (f i).type)):I:=
 readH s (fun i=> (f i).type) (fun i=> (f i).val) e
private def tyH (s:Hy A) (F:A→ Type v):Obj.{v}:=mapH s F
end
end WdB114
open WdB114
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
variable {I:Type} [Fintype I]
set_option synthInstance.maxSize 2048 in
def Duet (s t:Stamp) (M N:Msg k₀ p I) (r:A.Rod I I):=
 A.Note s r M∧ A.Note t r N∧ A.earth I≤ r.pull (A.earth I)
set_option synthInstance.maxSize 2048 in
def duet (s t:Stamp) (M N:Msg k₀ p I):=
 Classical.epsilon (A.Duet s t M N)
end Atlas
end
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open NSA.Pin21 Transfer Transfer.Prog ShelfModel
section
variable (z:Params)
open ShelfModel Transfer Transfer.Prog
section
universe u v
variable{j b:ShelfModel.Stage}{q₀:Prop}{G:Type u}{A:G->Type v}{I:NSA.Obj.{v}}{e:Prog.Env G}
variable{s:ShelfModel.Sample->G}{y: ∀i,A (s i)}{x:I}{f: ∀t,A t}
private abbrev jp{A:Type u}{B:Type v}{x:Hy A}{y:Hy B}{a:ShelfModel.Sample->A}{b:ShelfModel.Sample->B} (p:Rep j x a)(q:Rep j y b):=Lift.rep_map₂ Prod.mk p q
private abbrev zm:=@models_empty j
private abbrev zp:=@models_push j G A I e x s y
private abbrev zt:=@rep_readType j G A e s
private abbrev zf:=@Prog.fits j G A f e I s
private abbrev zd (w:I)(a:ShelfModel.Sample->Type v):=@discharge j b q₀ I w a
private abbrev zx (w:I)(a:Type v):=@dischargeFixed j b q₀ I w a
private abbrev zb:=doneBase j q₀
private abbrev zc:=doneClose b q₀
private abbrev zs{C:Type u}:=@rep_std j C
private abbrev zi{C:ShelfModel.Sample->Type v}{w: ∀i,C i}:=@Rep.reidx j I C x w
private abbrev zu (u:Prog.Env G)(F:G->Type v){J:NSA.Obj.{v}}(w:J):=Prog.push G F J u w
private abbrev zv (u:Prog.Env G)(A:G->Type v)(f: ∀t,A t)(I:NSA.Obj.{v}) (h:Prog.Fits G A f u I):=Prog.read G A f u I h
private abbrev za114m (e:Prog.Env G)(P:G->Prop){q:Prop}(h:q):=Prog.assumeProof G P q e h
private abbrev zw (u:Prog.Env G)(P:G->Prop):=Prog.readProp G P u
private abbrev zr{h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
private abbrev zwp{P:G->Prop}:=@tr_readProp j G P e s
end
private abbrev zAh (z:Params)(p:HPrime):=(zu (zu (zu (zu (zu Prog.empty (λ ρ=>StationField) z.k) (λ ρ=>Nat.Primes) p) (λ ρ=>ℕ) z.n) (λ ρ=>ℝ) z.bar) (λ ρ=>∀p₀:Nat.Primes,Atlas ρ.1.1.1.2 p₀ ρ.1.2 ρ.2) z.maps)
private abbrev zCh114m (s:Slot)(M:z.localMat p):=zu (zu (zu (zAh z p) (λ _=>Type) z.L) (λ _=>Stamp) s) (λ ρ=>let e:=ρ.1.1;Atlas.Msg e.1.1.1.1.2 e.1.1.1.2 ρ.1.2) M
private abbrev cp114 (z:Params) (p:HPrime):=
 extend (extend (extend (extend (extend start z.k constV) p constV) z.n constV) z.bar constV)
  z.maps (a:=fun t=>∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2)
  ⟨fun g=>NSA.Transfer.Prog.rep_readType _ _ _ _ (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
    (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
    (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _ NSA.Transfer.Prog.models_empty g.1.1.1.2) g.1.2) g.2)⟩
private abbrev lp114 (z:Params) (p:HPrime):=extend (cp114 z p) z.L constV
section
universe u114 v114
variable {j:ShelfModel.Stage} {G:Type u114} {A:G→Type v114} {I:NSA.Obj.{v114}} {e:Prog.Env G}
 {s:ShelfModel.Sample→G} {y:∀i,A (s i)} {x:I} {f:∀t,A t}
private abbrev p114:=@models_push j G A I e x s y
private abbrev r114 {h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
private abbrev t114:=@rep_readType j G A e s
private abbrev w114 {P:G→Prop}:=@tr_readProp j G P e s
end
private theorem highRep114 {j:ShelfModel.Stage} {p:HPrime} {k:ShelfModel.Sample→StationField}
  {P:ShelfModel.Sample→Nat.Primes} (a:Rep j z.k k) (b:Rep j p P)
  {v:z.k.fin p} {V:∀ i,FinEmb (k i).K (P i)} (c:Rep j v V)
  {n:fixed ℕ} {N:ShelfModel.Sample→ℕ} (d:Rep j n N)
  {g:z.k.Gal} {G:∀ i,(k i).K≃ₐ[ℚ] (k i).K} (e:Rep j g G):
  Rep j (z.k.asHigh v n g) (fun i=>(frobeniusAt (V i))^(N i)*G i):=by
 unfold NF.asHigh
 exact rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
   (models_push _ _ _ _ _ _ _ models_empty a) b) c) d) e)
private abbrev MAt114 (f:StationField) (L:Type) (p:Nat.Primes):=
 FinEmb f.K p→(f.K≃ₐ[ℚ] f.K)→Matrix L L f.K
private def linkAt114 {f:StationField} {L:Type} {p:Nat.Primes}
 (A B:MAt114 f L p) (k:ℕ):=∀ v σ,A v σ=B v ((frobeniusAt v)^k*σ)
set_option maxHeartbeats 1600000 in
private theorem linkRep114 {j:ShelfModel.Stage} {p:HPrime} {k:ShelfModel.Sample→StationField}
  {P:ShelfModel.Sample→Nat.Primes} {L:ShelfModel.Sample→Type} (a:Rep j z.k k) (b:Rep j p P)
  (c:Rep j z.L L) {A B:z.localMat p}
  {X Y:∀ i,MAt114 (k i) (L i) (P i)} (u:Rep j A X) (w:Rep j B Y)
  {n:fixed ℕ} {N:ShelfModel.Sample→ℕ} (d:Rep j n N):
  Tr j (∀ v σ,A v σ=B v (z.k.asHigh v n σ)) (fun i=>linkAt114 (X i) (Y i) (N i)):=by
 have g:=NF.rep_Gal a
 have m:=NF.rep_mat a c c
 have l:=NF.rep_fin a b
 refine tr_all _ _ _ _ l ?_
 intro v r V t
 refine tr_all _ _ _ _ (g.reidx r) ?_
 intro σ s S x
 have F:=(l.reidx r).reidx s
 have G:=(g.reidx r).reidx s
 have M:=(m.reidx r).reidx s
 have h:=highRep114 z ((a.reidx r).reidx s) ((b.reidx r).reidx s) (t.reidx s) ((d.reidx r).reidx s) x
 exact (rep_ieval G M (rep_ieval F (rep_arr G M) ((u.reidx r).reidx s) (t.reidx s)) x).eq_iff
  (rep_ieval G M (rep_ieval F (rep_arr G M) ((w.reidx r).reidx s) (t.reidx s)) h)
private abbrev mat114 (s t:Slot) (M:z.localMat p):=
 extend (extend (extend (lp114 z p) s constV) t constV) M
  (a:=fun e=>let d:=e.1.1;Atlas.Msg d.1.1.1.1.1.2 d.1.1.1.1.2 d.2)
  ⟨fun g=>let u:=g.1.1;let a:=u.1.1.1.1.1.2; rep_arr (NF.rep_fin a u.1.1.1.1.2) (rep_arr (NF.rep_Gal a) (NF.rep_mat a u.2 u.2))⟩
private abbrev duet114 (s t:Slot) (M N:z.localMat p):=
 hold (extend (mat114 z s t M) N
  (a:=fun e=>let d:=e.1.1.1;Atlas.Msg d.1.1.1.1.1.2 d.1.1.1.1.2 d.2)
  ⟨fun g=>let u:=g.1.1.1;let a:=u.1.1.1.1.1.2; rep_arr (NF.rep_fin a u.1.1.1.1.2) (rep_arr (NF.rep_Gal a) (NF.rep_mat a u.2 u.2))⟩)
  z.finite.out (q:=fun e=>Finite e.1.1.1.1.2) ⟨fun g=>rep_finite g.1.1.1.1.2⟩
end
set_option synthInstance.maxSize 2048 in
def duet (s t:Slot) (M N:z.localMat p):z.Pen p:=
 (Image.mk (C:=duet114 z.toParams s t M N) (I:=z.rods p z.L z.L)
  (fun e=>let d:=e.val.1.1.1.1;(d.1.2 d.1.1.1.1.2).Rod d.2 d.2)
  ⟨fun g=>let u:=g.1.1.1.1;t114 (p114 ((lp114 z.toParams p).sound u) u.2)⟩).pick
  (fun e=>let d:=e.val.1.1.1.1;letI:=e.property;letI:=Fintype.ofFinite d.2; (d.1.2 d.1.1.1.1.2).duet e.val.1.1.1.2 e.val.1.1.2 e.val.1.2 e.val.2)
variable {s t:Slot} {k:(fixed Nat)} {M N:z.localMat p}
set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
lemma Hinge.duet {z:Boat} {M N:z.localMat p} (h:z.Hinge s t p k)
  (i:z.OkLocal M) (j:z.OkLocal N)
  (a:z.Coherent M) (b:z.Coherent N)
  (e: ∀ v σ,M v σ= N v (z.k.asHigh v k σ)):
  z.Note s (z.duet s t M N) M∧ z.Note t (z.duet s t M N) N∧
   (z.duet s t M N).Sends z.earth z.earth:=by
 rw [← Rod.pull_iff]
 obtain ⟨u,W,g⟩:=(extend (duet114 z.toParams s t M N) k constV).ok
 have d:=g.1.1.1.1.1
 have v:=d.1.1.1.1.1.2
 have y:=d.1.1.1.1.2
 have l:=d.2
 have hs:=g.1.1.1.1.2
 have ht:=g.1.1.1.2
 have m:=g.1.1.2
 have n:=g.1.2
 have a₀:=(cp114 z.toParams p).sound d.1
 have a₁:=(lp114 z.toParams p).sound d
 have R:Rep u (z.duet s t M N) _:=r114 ((duet114 z.toParams s t M N).sound g.1)
 have E:Rep u (z.earth (p:=p) (I:=z.L)) _:=r114 a₁
 have ht₁:Tr u (z.LensMatch s t p k) _:=w114 (p114 (p114 (p114 a₀ hs) ht) g.2)
 have hx:=linkRep114 z.toParams v y l m n g.2
 have hM:Tr u (z.OkLocal M) _:=w114 (p114 (p114 (p114 (p114 models_empty v) y) l) m)
 have hN:Tr u (z.OkLocal N) _:=w114 (p114 (p114 (p114 (p114 models_empty v) y) l) n)
 have cM:Tr u (z.Coherent M) _:=w114 (p114 (p114 (p114 (p114 models_empty v) y) l) m)
 have cN:Tr u (z.Coherent N) _:=w114 (p114 (p114 (p114 (p114 models_empty v) y) l) n)
 have n₁:=models_assumeProof _ (fun v=>Finite v.1.1.2) _ (zCh114m z.toParams s M) z.finite.out _ (fun i=>(W i).1.property) (p114 (p114 a₁ hs) m)
 have h₁:Tr u (z.Note s (z.duet s t M N) M) _:=w114 (p114 n₁ R)
 have n₂:=models_assumeProof _ (fun v=>Finite v.1.1.2) _ (zCh114m z.toParams t N) z.finite.out _ (fun i=>(W i).1.property) (p114 (p114 a₁ ht) n)
 have h₂:Tr u (z.Note t (z.duet s t M N) N) _:=w114 (p114 n₂ R)
 have h₃:Tr u (z.earth≤ (z.duet s t M N).pull z.earth) _:=
  w114 (p114 (p114 a₁ E) (r114 (p114 (p114 (p114 a₁ l) R) E)))
 apply (tr_and _ _ _ _ h₁ (tr_and _ _ _ _ h₂ h₃)).mpr
 filter_upwards [ht₁.mp h.fit,hx.mp e,hM.mp i,hN.mp j,cM.mp a,cN.mp b] with r f q i j a b
 let U:=(W r).1.val
 let d:=U.1.1.1.1
 letI:Finite d.2:=(W r).1.property
 letI:=Fintype.ofFinite d.2
 let A:=d.1.2 d.1.1.1.1.2
 change A.Duet U.1.1.1.2 U.1.1.2 U.1.2 U.2 (A.duet U.1.1.1.2 U.1.1.2 U.1.2 U.2)
 unfold Atlas.duet; apply Classical.epsilon_spec
 classical
 have l (c:A.Chip):=Cabin.common (X:=c.room U.1.1.1.2) (Y:=c.room U.1.1.2) (k:=(W r).2)
  (if y:c.Lit U.1.1.2 then Or.inr ⟨(f.lt y).ne,f.step y⟩ else Or.inl (f.off y))
  (i c.v) (j c.v) (a c.v) (b c.v) (q c.v)
 choose x a b c using l
 exact ⟨x,a,b,c⟩
set_option synthInstance.maxSize 2048 in
def shine (s t:Slot) (p:HPrime) (M N:z.localMat p):=
 z.refract s t s t p (z.duet s t M N)
set_option maxHeartbeats 600000 in
set_option synthInstance.maxSize 2048 in
theorem legal_shine:Legal z.shine:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ t=>plot_fun fun _ j _ p=>
  plot_fun fun _ k _ m=>plot_fun fun J l _ n=>?_
 have a:=(((s.reindex i).reindex j).reindex k).reindex l
 have b:=((t.reindex j).reindex k).reindex l
 have c:=(p.reindex k).reindex l
 refine (((((z.legal_refract.map a).app b).app a).app b).app c).app ?_
 refine plot_read _ _ _ (plot_assumeProof _ _ (x:=fun _=>z.finite) (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ ?_ a) b) (m.reindex l)) n))
 repeat' first | exact c | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
namespace Hinge
variable {z}
set_option synthInstance.maxSize 2048 in
lemma shine_comm (h:z.Hinge s t p k)
   (i:z.OkLocal M) (j:z.OkLocal N)
   (a:z.Coherent M) (b:z.Coherent N)
   (e: ∀ v σ,M v σ= N v (z.k.asHigh v k σ)):
   (z.shine s t p M N).comp (z.sightLo s t p)=
    (z.sightLo s t p).comp (z.carry s p .canon .canon M)∧
   (z.shine s t p M N).comp (z.sightHi s t p)=
    (z.sightHi s t p).comp (z.carry t p .canon .canon N):=by
 obtain ⟨x,y,m⟩:=h.duet i j a b e
 have s₁:=x.stable .canon i (Or.inr a)
 have s₂:=y.stable .canon j (Or.inr b)
 have g:=h.refract h (h.split.sends_joint m)
   ((s₁.on inf_le_left).inf (s₂.on inf_le_right))
 constructor
 · exact (g.comp h.plot_Lo).eq (h.plot_Lo.comp
    (z.cruise_note h.has h.low z.valid_canon z.valid_canon x s₁))
    (z.polaris_comm ..).symm
 · exact square_neg_hom ((g.comp h.plot_aux).eq (h.plot_aux.comp
    (z.cruise_note h.has h.high z.valid_canon z.valid_canon y s₂))
    (z.polaris_comm ..).symm)
end Hinge
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable (hp:z.Has p) (hs:z.Live s)
variable (ha:z.Valid a) (hb:z.Valid b)
include hp hs ha
set_option maxHeartbeats 600000 in
set_option synthInstance.maxSize 2048 in
lemma tiny_power {e:(fixed Nat)} (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.fare p e) 0)):
  (z.rowPower s p a e).range= ⊤ :=by
 have ml:z.d.Mod (z.load e):=by
  have a:=z.fare_nonneg p e
  have b:=Much.abs_lt l
  rw [sub_zero,abs_one,z.fare_eq] at b
  rw [z.fare_eq] at a
  have u:=(mul_nonneg_iff_of_pos_right p.log_pos).mp a
  refine (B35.twoMod z.d).of_between u ?_
  have g:=(le_abs_self _).trans b.le
  nlinarith only [g,mul_le_mul_of_nonneg_left p.log_bounds.1 u]
 have g:(Params.Wind.blow (z.stroke 4) (z.berth (p:=p) s a))≤ (Params.Wind.blow (z.ballast e) (z.berth s a)):=
  (z.stroke_anti (show (1:(fixed Nat))≤ 4 by norm_num) _).trans
   (z.stroke_one_ballast hp hs a (ml.mono z.gaps_buoy.1.le))
 have m:=z.model_hull hp hs ha
 have d:=m.leak m.marks_top m.le le_rfl (z.marks_power hp hs ha e)
  (by rw [wake_eq]; exact le_sup_left)
 rw [wake,sup_of_le_right g,bowtop,Wind.vol,← z.debt_eq (z.ballast_le_nat ..)] at d
 have q:=AlmostEq.trans d (z.debt_ballast hp hs (ml.mono (WdB105.dockScale z.toParams)) a)
 have k:=AlmostEq.trans q (AlmostEq.mul_right l (WdB105.dockNu z.toParams hs))
 rw [zero_mul] at k
 have w:=(Scale.res_eq (AlmostEq.symm k)).symm.trans z.G.res_zero
 exact top_unique (HX.Obj.Sub.leak_eq_zero.mp ((div_eq_zero_iff.mp w).resolve_right z.unit_pos.ne'))
set_option synthInstance.maxSize 2048 in
lemma rowPower_add (e f):z.rowPower s p a (e+f)=
  (z.rowPower s p a e).comp (z.rowPower s p a f):=by
 refine (z.cruise_power hp hs ha _).eq
  ((z.cruise_power hp hs ha _).comp (z.cruise_power hp hs ha _)) ?_
 rw [← Wind.pen_mul,← ballast_add,
  hnatCast_add]
set_option synthInstance.maxSize 2048 in
lemma rowPower_anti {e f:(fixed Nat)} (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.fare p e) (z.fare p f))):
   (z.rowPower s p a f).range≤ (z.rowPower s p a e).range:=by
 rcases le_total e f with g|g
 · exact (z.marks_power hp hs ha _).le (z.marks_power hp hs ha _)
    (z.wake_le (z.ballast_anti (hnatCast_le.mpr g) _))
 obtain ⟨d,rfl⟩: ∃ d,e= f+ d:=⟨e-f,(add_tsub_cancel_of_le g).symm⟩
 rw [z.fare_add_nat] at l
 have k:=z.tiny_power hp hs ha (e:=d) (by
   apply AlmostLE.antisymm _ (AlmostLE.of_le (z.fare_nonneg p d))
   unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE at l
   unfold AlmostLE
   simp only [add_sub_cancel_left,sub_zero] at l ⊢
   exact l)
 rw [z.rowPower_add hp hs ha]
 unfold Hom.range at*
 rw [Hom.image_comp,k]
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
open Classical
open Transfer.Prog
private theorem plotLive114 {J:Probe} {u:J→Slot} (h:NSA.Plot u):
  NSA.Plot (fun j=>z.Live (u j)):=by
 have q:=Lift.plot_map Stamp.toBand h
 have a:=Lift.plot_map (fun r:ℝ=>r⁻¹) (Lift.plot_map Band.a q)
 have l {x:J→Hy ℝ} (f:NSA.Plot x):NSA.Plot (fun i=>x i≤ z.slotCap):=
  legal_truth.map (Lift.plot_map₂ (fun r t:ℝ=>r≤ t) f (legal_auto z.slotCap J))
 exact (legal_and.map (l (Lift.plot_map Band.b q))).app
  ((legal_and.map (l a)).app (l (Lift.plot_map Stamp.t h)))
private theorem plotStow114 {J:Probe} {u:J→Mode} (h:NSA.Plot u):
  NSA.Plot (fun j=>z.stow (u j)):=by
 have g:=Lift.plot_map (fun r:ℤ=>(r:ℝ)) (Lift.plot_map Gauge.shift h)
 have a:=Lift.plot_map₂ (fun r t:ℝ=>r/ t) g (legal_auto (z.n:Hy ℝ) J)
 exact plot_ite (legal_truth.map (Lift.plot_map₂ (fun r t:ℝ=>r≤ t)
  (legal_abs.map a) (legal_auto z.buoy.v J))) h (legal_auto Mode.canon J)
private theorem plotBerth114 {J:Probe} {d:J→HPrime} {u:J→Slot} {a:J→Mode}
  (hp:NSA.Plot d) (hs:NSA.Plot u) (ha:NSA.Plot a):
  NSA.Plot (fun j=>z.berth (p:=d j) (u j) (a j)):=by
 exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty J) (legal_auto z.k J)) hp) (legal_auto z.n J)) (legal_auto z.bar J)) (legal_auto z.maps J)) (legal_auto z.L J)) hs) ha)
private theorem plotOne114 {J:Probe} {d:J→HPrime} (hp:NSA.Plot d):
  NSA.Plot (fun j=>(1:z.Pen (d j))):=by
 refine plot_read _ _ _ ?_
 repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
set_option maxHeartbeats 750000 in
private theorem plotStroke114 {J:Probe} {d:J→HPrime}
  {X:∀ j,z.soil (d j)} (hp:NSA.Plot d) (hx:NSA.Plot X) (n:Hy ℕ):
  NSA.Plot (fun j=>Params.Wind.blow (z.stroke n) (X j)):=by
 have a:NSA.Plot (fun j=>z.rhythm (p:=d j) n):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 have b:NSA.Plot (fun j=>z.stroke (p:=d j) n):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact a | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 have e:NSA.Plot (fun j=>(z.stroke (p:=d j) n).pen):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact b | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 refine plot_read _ _ _ ?_
 repeat' first | exact hx | exact e | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
private theorem winch114 {J:Probe} {d:J→HPrime} {v:J→Hy ℕ}
  (hp:NSA.Plot d) (hq:NSA.Plot v):NSA.Plot (fun j=>z.winch (p:=d j) (v j)):=by
 refine plot_read _ _ _ (plot_push _ _ (plot_push _ _ ?_ (legal_auto z.q J)) (Lift.plot_map (fun n:ℕ=>(n:ℤ)) hq))
 repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
private theorem row114 {J:Probe} {d:J→HPrime} {v:J→Hy ℕ} {u:J→Slot} {a:J→Mode}
  (hp:NSA.Plot d) (hq:NSA.Plot v) (hs:NSA.Plot u) (ha:NSA.Plot a):
  NSA.Plot (fun j=>Wind.blow (z.winch (p:=d j) (v j)) (z.bowtop (u j) (z.stow (a j)))):=by
 have w:=winch114 z hp hq
 have r:NSA.Plot (fun j=>(z.winch (p:=d j) (v j)).pen):=by
  refine plot_read _ _ _ ?_
  repeat' first | exact w | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 have x:=plotStroke114 z hp (plotBerth114 z hp hs (plotStow114 z ha)) 2
 refine plot_read _ _ _ ?_
 repeat' first | exact r | exact x | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
set_option synthInstance.maxSize 2048 in
def basket (s p q a):=
 tile (z.hull₂ s p) ((Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a))))
set_option synthInstance.maxSize 2048 in
abbrev basketStage (s p q a):=(z.hull₂ s p).sub (z.basket s p q a)
set_option synthInstance.maxSize 2048 in
theorem legal_basket:Legal z.basket:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ p=>plot_fun fun _ j _ q=>plot_fun fun J k _ a=>?_
 have u:=((s.reindex i).reindex j).reindex k
 have d:=(p.reindex j).reindex k
 have v:=q.reindex k
 exact ((z.legal_tile.map d).app ((z.legal_hull₂.map u).app d)).app (row114 z d v u a)
set_option synthInstance.maxSize 2048 in
theorem legal_basketStage:Legal z.basketStage:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ p=>plot_fun fun _ j _ q=>plot_fun fun J k _ a=>?_
 have u:=((s.reindex i).reindex j).reindex k
 have d:=(p.reindex j).reindex k
 have v:=q.reindex k
 exact (Stage.legal_sub.map ((z.legal_hull₂.map u).app d)).app ((((z.legal_basket.map u).app d).app v).app a)
variable {q:(fixed Nat)}
variable (hp:z.Has p) (hs:z.Live s)
include hp hs
set_option synthInstance.maxSize 2048 in
lemma marks_basket_aux (l:z.baseboard s≤ (Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))):
  Marks (z.hull₂ s p) (z.basket s p q a) ((Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))):=
 (z.model_hull₂ hp hs).marks l
set_option synthInstance.maxSize 2048 in
lemma model_basket_aux
  (l:z.baseboard s≤ (Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a))))
  (u:(Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))≤ z.plain s):
  Model (z.basketStage s p q a) (z.baseboard s)
   ((Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))):=
 (z.model_hull₂ hp hs).sub (z.marks_basket_aux hp hs l) l u
variable (hq:z.Seat q)
include hq
set_option synthInstance.maxSize 2048 in
lemma model_basket_any (a):
  Model (z.basketStage s p q a) (z.baseboard s)
   ((Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))):=
 let h:=z.stirs hp hs hq (z.light_stow a)
 z.model_basket_aux hp hs h.base h.safe
set_option synthInstance.maxSize 2048 in
lemma roll_basket (a):(z.hull₂ s p).obj.rollIm z.B≤ z.basket s p q a:=
 let h:=z.stirs hp hs hq (z.light_stow a)
 ((z.model_hull₂ hp hs).wind (z.plays_bar p)).le
  (z.marks_basket_aux hp hs h.base) (sup_le h.base h.roll)
set_option synthInstance.maxSize 2048 in
lemma marks_basket (ha:z.Valid a):
  Marks (z.hull₂ s p) (z.basket s p q a) ((Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s a))):=by
 have:=z.marks_basket_aux hp hs (z.stirs hp hs hq (z.light_stow a)).base
 rwa [z.stow_valid ha] at this
open Classical in
set_option synthInstance.maxSize 2048 in
lemma basket_dim (ha:z.Valid a):
  (z.basket s p q a).dim/ z.unit= 3*z.B/2*z.G.res s.mu+ z.wharf s p a-
   (if p= z.q then z.G.res (z.fare z.q q* s.nu) else 0):=by
 have:=(z.model_basket_any hp hs hq a).size
 rw [z.stow_valid ha] at this
 exact Scale.R.eq_iff.mpr (this.trans (z.hoist_size hp hs hq ha))
set_option synthInstance.maxSize 2048 in
lemma basket_unwind:
  z.basket s p q (z.unwind p q .canon)= (z.hull₂ s p).obj.rollIm (z.B/2):=by
 have d:=z.marks_basket hp hs hq (z.valid_unwind' (p:=p) hq z.valid_canon)
 rw [winch_bowtop,rewind_unwind] at d
 have r:=(z.model_hull₂ hp hs).wind (z.plays_film p)
 rw [sup_of_le_right (z.stroke_anti (by norm_num) _)] at r
 exact d.eq r
omit hp hs hq
set_option synthInstance.maxSize 2048 in
def drain (s p q a):(HX.Hom ((z.basket s p q a).obj) ((z.hull s p a).obj)):=
 render
  (z.Live s∧ z.baseboard s≤ (Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))∧
   (Params.Wind.blow (z.winch (p:=p) q) (z.bowtop s (z.stow a)))≤ z.plain s)
  (z.basketStage s p q a) _ _ _ _ _ (z.winch q)⁻¹.pen
  (fun h hp=> ⟨(z.model_basket_aux hp h.1 h.2.1 h.2.2).fits,z.model_hull_any hp h.1 a⟩)
set_option synthInstance.maxSize 2048 in
theorem legal_drain:Legal z.drain:=by
 refine legal_fun fun _ _ s=>plot_fun fun _ i _ p=>plot_fun fun _ j _ q=>plot_fun fun J k _ a=>?_
 have u:=((s.reindex i).reindex j).reindex k
 have d:=(p.reindex j).reindex k
 have v:=q.reindex k
 have x:=plotBerth114 z d u (plotStow114 z a)
 have y:=plotBerth114 z d u (legal_auto Mode.canon J)
 have c:=plotStroke114 z d y 8
 have b:=row114 z d v u a
 have le {p:J→HPrime} (hp:NSA.Plot p) {X Y:∀j,z.soil (p j)} (m:NSA.Plot X) (n:NSA.Plot Y):
   NSA.Plot (fun j=>X j≤ Y j):=by
  refine plot_readProp _ _ (plot_push _ _ (plot_push _ _ ?_ m) n)
  repeat' first | exact hp | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
 have h:=(legal_and.map (plotLive114 z u)).app ((legal_and.map (le d c b)).app (le d b y))
 have t:=(z.legal_render.map d).app h
 have A:=(t.app ((((z.legal_basketStage.map u).app d).app v).app a)).app (((z.legal_hull.map u).app d).app a)
 have B:=(((A.app c).app b).app (plotStroke114 z d x 6)).app (plotStroke114 z d x 2)
 refine (B.app ?_).app (plot_proof fun _ h hp=>⟨(z.model_basket_aux hp h.1 h.2.1 h.2.2).fits,z.model_hull_any hp h.1 _⟩)
 have w:=winch114 z d v
 refine plot_read _ _ _ (plot_push _ _ ?_ (plot_read _ _ _ (plot_push _ _ ?_ w)))
 all_goals repeat' first | exact d | exact legal_auto _ J | refine plot_push _ _ ?_ ?_
include hp hs hq
set_option synthInstance.maxSize 2048 in
lemma plot_drain_any (a):
  Plot (z.basketStage s p q a) (z.hull s p a) (z.drain s p q a)
   (z.baseboard s) ((Params.Wind.blow (z.winch q) (z.bowtop s (z.stow a))))
   (z.stern s (z.stow a)) (z.bowtop s (z.stow a)) (z.winch (p:=p) q)⁻¹.pen:=by
 have h:=z.stirs hp hs hq (z.light_stow a)
 exact plot_render ⟨hs,h.base,h.safe⟩ hp
  ((Rod.send_iff _).mp ((Wind.le_right ..).mp h.deep))
  ((Rod.send_iff _).mp (Wind.inv ..).le)
set_option synthInstance.maxSize 2048 in
lemma plot_drain (ha:z.Valid a):
  Plot (z.basketStage s p q a) (z.hull s p a) (z.drain s p q a)
   (z.baseboard s) ((Params.Wind.blow (z.winch q) (z.bowtop s a)))
   (z.stern s a) (z.bowtop s a) (z.winch (p:=p) q)⁻¹.pen:=by
 have:=z.plot_drain_any hp hs hq a
 rwa [z.stow_valid ha] at this
set_option synthInstance.maxSize 2048 in
lemma drain_surj (a):(z.drain s p q a).Surjective:=by
 refine (z.plot_drain_any hp hs hq a).surj (z.model_basket_any hp hs hq a)
  (z.model_hull_any hp hs a) ?_
 rw [Wind.send,Wind.inv]; exact le_sup_right
set_option synthInstance.maxSize 2048 in
lemma drain_ker (a):(z.drain s p q a).ker= (z.basket s p q a).obj.rollIm z.B:=by
 have k:=(z.plot_drain_any hp hs hq a).ker
 rw [Wind.pull,inv_inv] at k
 have r:=(z.model_basket_any hp hs hq a).wind (z.plays_bar p)
 rw [Wind.swap,bowtop,stroke_four_two,sup_of_le_right (z.stirs hp hs hq (z.light_stow a)).deep] at r
 exact k.eq r
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed Real)}
variable {y w:(fixed Real)} {j:(fixed Nat)}
private theorem shift114 {G:Scale} {x a b y:fixed ℝ}
  (h:AlmostLE G.v (x+a) b) (v:AlmostEq G.v y b):AlmostLE G.v a (y-x):=by
 have w:=AlmostLE.trans h (AlmostEq.le (AlmostEq.symm v))
 unfold AlmostLE at w ⊢
 rw [show a-(y-x)=x+a-y by ring];exact w
private theorem barM114 (v:Params):v.G.Mod v.bar:=v.gaps.2.2.2.1.mono v.rG.le
private theorem timeM114 (v:Params) {r:Slot} (h:v.Live r):v.G.Mod r.t:=
 h.mod.2.2.mono (WdB105.dockScale v)
private theorem invM114 (v:Params) {r:Slot} (h:v.Live r):v.G.Mod r.b⁻¹:=
 (h.mod.2.1.mono (WdB105.dockScale v)).of_between (inv_pos.mpr r.b_pos).le (inv_anti₀ r.a_pos r.lt.le)
private theorem bandM114 (v:Params) {r:Slot} (h:v.Live r):v.G.Mod r.b:=
 B35.down (((B35.twoMod v.d).mul h.mod.1).mono (WdB105.dockScale v)) r.b_pos.le r.b_le
variable {s:Slot} {d:z.Pulse p} {t:z.G.R}
set_option synthInstance.maxSize 2048 in
abbrev levelSlot (s:Slot) (p x) (j:(fixed Nat)) (t:z.G.R):(z.stageY p x).Sub:=
 (z.launch s p x).preimage ((z.rowPower s p .canon j).range⊔
  (z.hull s p .canon).obj.rollIm t)
set_option synthInstance.maxSize 2048 in
abbrev levelArc (s:Slot) (p x) (y:(fixed Real)) (t:z.G.R):(z.stageY p x).Sub:=
 ((z.lunar p y s.a s.b).comp (z.snip p x y)).preimage ((z.stageY p y).obj.rollIm t)
set_option synthInstance.maxSize 2048 in
lemma marks_levelArc (s:Slot) (hx:z.Strip x) (hy:z.Digits p j y)
  (u:z.Plays d t):
  Marks (z.stageY p x) (z.levelArc s p x y t)
   ((z.bow s.a s.b).pull (z.raise (z.grid j d z.earth))):=by
 have f:=(z.sign_lunar hy s.a s.b).bow_comp (z.sign_snip hx hy)
 rw [mul_one] at f
 rw [←rim_grid]
 exact f.preimage ((z.model_stageY hy).wind u) le_sup_left
variable (hs:z.Live s) (hx:z.Strip x)
include hs hx
set_option synthInstance.maxSize 2048 in
lemma marks_levelSlot (hp:z.Has p) (j) (u:z.Plays d t):
  Marks (z.stageY p x) (z.levelSlot s p x j t)
   ((Params.Wind.blow (z.stroke 2) (z.grid j d (z.plain s)))):=by
 have r:=z.marks_hull_roll hp hs z.valid_canon u
 have l:=z.marks_power hp hs z.valid_canon j
 rw [wake_eq] at r l
 have m:=z.model_hull hp hs z.valid_canon
 have k:=(z.plot_launch hp hs hx).paints.preimage
  (m.sup l le_sup_left (sup_le m.le (z.ballast_le_nat ..)) r le_sup_left
   (sup_le m.le (z.gust_le ..))) (le_sup_left.trans le_sup_left)
 rw [Rod.one_pull,←wake_eq,←wake_eq,wake,wake,←Wind.sup] at k
 rwa [←sup_assoc,sup_eq_left.mpr le_sup_left,sup_assoc] at k
set_option synthInstance.maxSize 2048 in
lemma level_le (hy:z.Digits p j y) (u:z.Plays d t):
  z.levelArc s p x y t≤ z.levelSlot s p x j t:=
 (z.marks_levelArc s hx hy u).le (z.marks_levelSlot hs hx hy.hp j u)
  (z.pull_grid (z.sea_plain hy.hp hs) j d)
variable {h:(fixed Real)}
set_option synthInstance.maxSize 2048 in
lemma level_eq (hy:z.Digits p j y) (mh:z.G.Mod h)
   (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (y+ h*s.b) (s.t*p.log))):
   z.levelSlot s p x j (z.G.res h)= z.levelArc s p x y (z.G.res h):=by
 rcases le_or_gt (z.G.res h) 0 with n|pos
 · simp [levelSlot,levelArc,rollIm_nonpos' _ n]
   symm;apply top_unique
   intro o u _
   erw [Hom.mem_preimage]
   exact HX.Obj.Sub.mem_top
 obtain ⟨d,u,k⟩:=z.pulse_low (p:=p) hs mh pos (x:=z.ask p s- z.fare p j)
   (AlmostLE.trans (shift114 l (z.ask_approx hy.hp s))
    (AlmostEq.le (AlmostEq.symm (AlmostEq.sub (AlmostEq.refl _) hy.approx))))
 refine le_antisymm ?_ (z.level_le hs hx hy u)
 rw [← inf_top_eq (z.levelSlot ..)]
 exact ((z.marks_levelSlot hs hx hy.hp j u).inf (z.master_fitsY hy.hp hx).marks_top).le
   (z.marks_levelArc s hx hy u) (z.stock_grid (z.sea_plain hy.hp hs) j d (fun c g=> le_sub_iff_add_le'.mp (k c g)))
set_option synthInstance.maxSize 2048 in
lemma level_slot (hp:z.Has p) (hy:z.Strip y) (mh:z.G.Mod h)
   (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (s.t*p.log+ h*s.b) y)):
   z.levelArc s p x y (z.G.res h)≤
    (z.launch s p x).preimage ((z.hull s p .canon).obj.rollIm (z.G.res h)):=by
 rcases le_or_gt (z.G.res h) 0 with n|pos
 · simp [rollIm_nonpos' _ n]
 have nh:0≤h:=le_of_not_gt (fun d=>by
   have g:=(Scale.res_le_iff mh z.G.mod_zero).mpr (AlmostLE.of_le d.le)
   rw [Scale.res_zero] at g
   exact pos.not_ge g)
 have u:=z.plays_of_beats (z.beats_pulse nh p) mh
 have hy:=z.step_digits hp hy
 have k:=z.level_le hs hx hy u
 have g:=z.power_range_le hp hs z.valid_canon (e:=z.step p y) mh
   (by rw [flag_canon,mul_one]; exact shift114 l hy.approx)
 rwa [levelSlot,sup_of_le_right g] at k
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable (hp:z.Has p) (hs:z.Live s)
include hp hs
set_option synthInstance.maxSize 2048 in
lemma extra_plain {x j} (hx:z.Width x) (m:z.Digits p j x)
  (l:z.G.res (s.t*p.log)< z.G.res x):
  ∃ h,0< h∧ ∃ d:z.Pulse p,z.Plays d h∧
   (Params.Wind.blow (z.ballast j) (z.plain s))≤ (Params.Wind.blow (z.gust d) (z.plain s)):=by
 let a:=(x- s.t*p.log)/ s.b
 have m₁:=hx.2.mono (WdB105.dockScale z.toParams)
 have m₂:=(timeM114 z.toParams hs).mul (WdB105.dockLog z.toParams hp)
 have m₃:=invM114 z.toParams hs
 have m₄:=bandM114 z.toParams hs
 have pos:0<z.G.res a:=by
  unfold a
  rw [div_eq_mul_inv,Scale.res_mul (m₁.sub m₂) m₃,Scale.res_sub m₁ m₂]
  apply mul_pos (sub_pos.mpr l)
  have e:=(Scale.res_le_iff z.G.mod_zero m₃).mpr (AlmostLE.of_le (inv_pos.mpr s.b_pos).le)
  rw [Scale.res_zero] at e
  refine lt_of_le_of_ne e ?_
  intro i
  have d:=Scale.res_mul m₄ m₃
  rw [mul_inv_cancel₀ s.b_pos.ne',Scale.res_one,←i,mul_zero] at d
  exact one_ne_zero d
 refine ⟨_,pos,z.ballast_le_roll hp hs (by unfold a; rw [div_eq_mul_inv];exact (m₁.sub m₂).mul m₃) pos ?_⟩
 unfold a; rw [div_mul_cancel₀ _ s.b_pos.ne',flag_canon,mul_one]
 exact AlmostEq.le (AlmostEq.symm (AlmostEq.sub m.approx (AlmostEq.refl _)))
variable {x:(fixed Real)}
set_option synthInstance.maxSize 2048 in
lemma launch_arc (hx:z.Width x) (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (s.t*p.log) x)):
  ((z.launch s p x).comp (z.lunar p x s.a s.b)).Surjective:=
 z.floodArc hx (z.model_hull hp hs z.valid_canon)
  (z.plot_launch hp hs hx.strip).paints (z.earth_plain s) (z.plain_roof (z.ghost_for ..))
  (fun _ hc _=> (z.ghost_all hc _).mono (z.ghost_for ..))
  (fun _ _ hy m lt=>z.extra_plain hp hs hy m (lt_of_le_of_lt
   ((Scale.res_le_iff ((timeM114 z.toParams hs).mul (WdB105.dockLog z.toParams hp))
    (hx.2.mono (WdB105.dockScale z.toParams))).mpr l) lt))
set_option synthInstance.maxSize 2048 in
lemma launch_full (hx:z.Width x) (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (s.t*p.log) x)):
  (z.launch s p x).Surjective:=by
 intro _ u; obtain ⟨v,rfl⟩:=z.launch_arc hp hs hx l u; erw [Hom.comp_apply]; exact ⟨_,rfl⟩
set_option synthInstance.maxSize 2048 in
lemma launch₂_full (hx:z.Wide x):(z.launch₂ s p x).Surjective:=by
 have m:=z.step_digits hp hx.width.strip
 have big:z.G.res (s.t*p.log)<z.G.res x:=by
  let g:=z.u.mid (z.u.mid z.basic)
  have u:z.u< g:=z.gaps_slotCap.2.1
  have a:g.Mod z.slotCap:=Scale.le_def.mp (le_refl g)
  have small:=(a.of_between s.t_pos.le hs.2.2).mul ((z.on_p _ hp).mono u.le)
  have w:g.Mod 1:=g.mod_one
  have v:=K36.cap (small.add w) z.gaps_slotCap.2.2 (zero_lt_one.trans z.gaps_floorWide.1)
  have r:=(timeM114 z.toParams hs).mul (WdB105.dockLog z.toParams hp)
  have d:=(Scale.res_le_iff (r.add z.G.mod_one) (hx.width.2.mono (WdB105.dockScale z.toParams))).mpr
   (AlmostLE.of_le (v.le.trans hx.2))
  rw [Scale.res_add r z.G.mod_one,Scale.res_one] at d
  exact lt_of_lt_of_le (lt_add_one _) d
 obtain ⟨h,pos,d,u,k⟩:=z.extra_plain hp hs hx.width m big
 have a:=z.earth_plain (p:=p) s
 have b:=z.model_hull₂ hp hs
 exact flood (z.model_stage₂ m) b pos u
  (sup_le (((Wind.mono _ a).trans k).trans le_sup_right)
   ((Wind.mono _ a).trans le_sup_left))
  (le_antisymm (sup_le b.le a) (z.plain_roof (z.ghost_for ..)))
  ((z.plot_launch₂ hp hs hx.width.strip).paints.mono le_sup_left)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
namespace Boat
open HX Flow
variable [PrismAPI] (z:Boat) [Fair z]
set_option synthInstance.maxSize 2048 in
abbrev stencil:Printing z.toSheets:=
 { z.printing with
   Y s p a:=(z.hull s p a).obj
   ey:=z.launch
   resY:=z.clipHull
   radY:=z.radar
   permit:=z.permits
   fly:=z.carry
   cost s p m:=z.unit* z.wharf s p m
   Y₂ s p:=(z.hull₂ s p).obj
   ey₂:=z.launch₂
   ver₂:=z.upright₂
   res₂:=z.clipHull₂
   tray:=z.basket
   pour:=z.drain
   Lens s t p:=(z.glass s t p).obj
   lo:=z.sightLo
   hi:=z.sightHi
   focus:=z.shrinkGlass
   beam:=z.shine
   cut:=z.snip
   arc:=z.lunar
   legal_Y:=legal_fun fun _ _ a=> plot_fun fun _ r _ b=> plot_fun fun _ t _ c=>
    Stage.legal_obj.map (((z.legal_hull.map ((a.reindex r).reindex t)).app (b.reindex t)).app c)
   legal_ey:=z.legal_launch
   legal_resY:=z.legal_clipHull
   legal_radY:=z.legal_radar
   legal_fly:=z.legal_carry
   legal_cost:=legal_fun fun _ _ a=> plot_fun fun _ r _ b=> plot_fun fun J t _ c=>
    (Scale.legal_mul.map (legal_auto z.unit J)).app
     (((z.legal_wharf.map ((a.reindex r).reindex t)).app (b.reindex t)).app c)
   legal_Y₂:=legal_fun fun _ _ a=> plot_fun fun _ r _ b=>
    Stage.legal_obj.map ((z.legal_hull₂.map (a.reindex r)).app b)
   legal_ey₂:=z.legal_launch₂
   legal_ver₂:=z.legal_upright₂
   legal_res₂:=z.legal_clipHull₂
   legal_tray:=z.legal_basket
   legal_pour:=z.legal_drain
   legal_Lens:=legal_fun fun _ _ a=> plot_fun fun _ r _ b=> plot_fun fun _ t _ c=>
    Stage.legal_obj.map (((z.legal_glass.map ((a.reindex r).reindex t)).app (b.reindex t)).app c)
   legal_lo:=z.legal_sightLo
   legal_hi:=z.legal_sightHi
   legal_focus:=z.legal_shrinkGlass
   legal_beam:=z.legal_shine
   legal_cut:=z.legal_snip
   legal_arc:=z.legal_lunar
 }
set_option synthInstance.maxSize 2048 in
abbrev press:=z.hoist z.stencil
set_option synthInstance.maxSize 2048 in
lemma mild {x y:(fixed Real)} (h:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.sharp.v x y)):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x y):=z.sharp_eq ▸ h
set_option synthInstance.maxSize 2048 in
lemma mildEq {x y:(fixed Real)} (h:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.sharp.v x y)):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v x y):=z.sharp_eq ▸ h
variable {z} {s:Slot} {p:HPrime} {a b:Mode} {A:z.localMat p}
set_option synthInstance.maxSize 2048 in
lemma flies_iff:z.press.Flies s p a b A↔ z.Visa s a b A:=z.permits_spec ..
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {z} {s t:Slot} {k:(fixed Nat)}
namespace Hinge
variable (h:z.Hinge s t p k)
include h
set_option synthInstance.maxSize 2048 in
lemma fourth_slits:
  (Params.Wind.blow (z.stroke 4) (z.plain (p:=p) s))≤ z.slit s t∧
  (Params.Wind.blow (z.stroke 4) (z.plain (p:=p) t))≤ z.slit t s:=by
 have l:(1:(fixed Nat))≤ 4:=by norm_num
 exact ⟨(z.stroke_anti l _).trans h.stroke_slits.1,(z.stroke_anti l _).trans h.stroke_slits.2⟩
set_option synthInstance.maxSize 2048 in
lemma ker_Hi_above {e:(fixed Nat)} (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v ((s.t+ t.t/ p.num^k)* p.log) (z.fare p e))):
  (z.rowPower t p .canon e).range≤ (z.sightHi s t p).ker:=by
 obtain ⟨g,c,a⟩:=h.slit_high_above
 exact (z.rowPower_anti h.has h.high z.valid_canon
  (e:=g) (AlmostLE.trans (AlmostEq.le c) l)).trans
   ((z.marks_power h.has h.high z.valid_canon g).le h.marks_Hi
    (Wind.mono _ (sup_le h.fourth_slits.2 a)))
set_option synthInstance.maxSize 2048 in
lemma ker_Hi_below {e:(fixed Nat)} (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.fare p e) ((s.t- t.t/ p.num^k)* p.log))):
  (z.sightHi s t p).ker≤ (z.rowPower t p .canon e).range:=by
 obtain ⟨g,c,a⟩:=h.slit_high_below
 exact (h.marks_Hi.le (z.marks_power h.has h.high z.valid_canon g)
  (Wind.mono _ (a.trans le_sup_right))).trans
   (z.rowPower_anti h.has h.high z.valid_canon (AlmostLE.trans l c))
set_option synthInstance.maxSize 2048 in
lemma ker_Lo_above:
  (z.hull s p .canon).obj.rollIm (z.G.res ((t.t+s.t)*p.log/t.a))≤
   (z.sightLo s t p).ker:=by
 have hs:=h.low; have ht:=h.high; have hp:=h.has
 obtain ⟨d,u,r⟩:=z.pulse_high (p:=p) ht (by rw [div_eq_mul_inv];exact (((timeM114 z.toParams ht).add (timeM114 z.toParams hs)).mul (WdB105.dockLog z.toParams hp)).mul (ht.mod.2.1.mono (WdB105.dockScale z.toParams))) (AlmostLE.of_le (div_nonneg (mul_nonneg (add_nonneg t.t_pos.le s.t_pos.le) p.log_pos.le) t.a_pos.le))
  (show (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.ask p s+ z.ask p t) (((t.t+s.t)*p.log/t.a)*t.a)) by
   rw [div_mul_cancel₀ _ t.a_pos.ne',add_mul]
   rw [add_comm (t.t*p.log)]
   exact AlmostEq.le (AlmostEq.add (z.ask_approx hp s) (z.ask_approx hp t)))
 exact (z.marks_hull_roll hp hs z.valid_canon u).le h.marks_Lo
  (Wind.mono _ (sup_le h.fourth_slits.1 (h.slits_u r).1))
set_option synthInstance.maxSize 2048 in
lemma ker_Lo_below:
   (z.sightLo s t p).ker≤
    (z.hull s p .canon).obj.rollIm (z.G.res ((t.t-s.t)*p.log/t.b)):=by
 have hs:=h.low; have ht:=h.high; have hp:=h.has
 rcases le_or_gt (z.G.res ((t.t-s.t)*p.log/t.b)) 0 with neg|pos
 · rw [rollIm_nonpos' _ neg]; exact le_top
 obtain ⟨d,u,r⟩:=z.pulse_low (p:=p) ht (by rw [div_eq_mul_inv];exact (((timeM114 z.toParams ht).sub (timeM114 z.toParams hs)).mul (WdB105.dockLog z.toParams hp)).mul (invM114 z.toParams ht)) pos
   (x:=z.ask p t- z.ask p s) (by
    rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul]
    exact AlmostEq.le (AlmostEq.symm (AlmostEq.sub (z.ask_approx hp t) (z.ask_approx hp s))))
 exact h.marks_Lo.le (z.marks_hull_roll hp hs z.valid_canon u)
   (Wind.mono _ ((h.slit_u r).trans le_sup_right))
set_option synthInstance.maxSize 2048 in
lemma ker_Lo_layer {w:Slot} (l:w≤ s) (e:w.I= s.I):
   (z.sightLo s t p).ker⊓ (z.clipHull s w p .canon).ker≤
    (z.hull s p .canon).obj.rollIm (z.G.res ((t.t- (s.t-w.t))*p.log/t.b)):=by
 have hs:=h.low; have ht:=h.high; have hp:=h.has; have hw:=hs.mono l
 rcases le_or_gt (z.G.res ((t.t- (s.t-w.t))*p.log/t.b)) 0 with neg|pos
 · rw [rollIm_nonpos' _ neg]; exact le_top
 obtain ⟨d,u,r⟩:=z.pulse_low (p:=p) ht (by rw [div_eq_mul_inv];exact (((timeM114 z.toParams ht).sub ((timeM114 z.toParams hs).sub (timeM114 z.toParams hw))).mul (WdB105.dockLog z.toParams hp)).mul (invM114 z.toParams ht)) pos
   (x:=z.ask p t+ z.ask p w- z.ask p s) (by
    rw [div_mul_cancel₀ _ t.b_pos.ne',sub_mul,sub_mul]
    rw [show t.t*p.log-(s.t*p.log-w.t*p.log)=t.t*p.log+w.t*p.log-s.t*p.log by ring]
    exact AlmostEq.le (AlmostEq.symm (AlmostEq.sub (AlmostEq.add (z.ask_approx hp t) (z.ask_approx hp w)) (z.ask_approx hp s))))
 refine (h.marks_Lo.inf (z.plot_clipHull hp hs z.valid_canon l).ker).le
   (z.marks_hull_roll hp hs z.valid_canon u) ?_
 rw [Rod.one_pull,stern,← z.stroke_two_four,wake,← Wind.inf,Wind.le_iff,
   ← z.berth_pad l .canon,Wind.sup,z.ghost_wind,
   inf_comm,sup_inf_assoc_of_le _ h.fourth_slits.1,inf_comm]
 exact sup_le_sup le_rfl (h.slit_layer l e r)
end Hinge
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX Params Obj
namespace Boat
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s:Slot} {x y h:(fixed Real)}
set_option synthInstance.maxSize 2048 in
lemma launch₂_kernel (hp:z.Has p) (hs:z.Live s) (hx:z.Width x):
  z.red₂ p (z.ev s x).ker.zone≤ (z.launch₂ s p x).ker.zone:=by
 have f:=z.plot_launch₂ hp hs hx.strip
 rw [f.source.mark_zone f.ker f.low.pull]
 refine le_inf (z.Q.red_mono p (z.ev s x).ker.hi)
  ((z.monochrome hp (.inl hs) hx).trans (z.hot_mono hp le_sup_right ?_))
 rw [Rod.pull_iff,Rod.sends_one]
 exact sup_le (z.ghost_for ..) f.target.low
open NSA.Pin21 Transfer Filter
private theorem extraB114 (v:Params) {r:Slot} (h:v.Extra r):v.basic.Mod r.b:=by
 have a:v.u.mid (v.u.mid v.basic)<v.u.mid v.basic:=v.gaps_slotCap.2.2
 have b:v.u.mid v.basic<v.basic:=(Scale.mid_gap v.gaps_basic.1).2
 have w:v.basic.Mod v.slotCap:=Scale.le_def.mp (a.trans b).le
 exact w.of_between r.b_pos.le h.2.2
variable (hs:z.Extra s)
include hs
omit [Fair z] in
set_option synthInstance.maxSize 2048 in
private lemma freq114 {c:z.Cell p} (t:c.Lit s):s.a< c.pitch s∧ c.pitch s< s.b:=by
 have l:=B35.far (extraB114 z.toParams hs) z.gaps_basic.2 z.gaps.2.2.1
 obtain ⟨j,R,m⟩:=(cp114 z.toParams p).ok
 have d:Rep _ (z.chip p) _:=t114 ((cp114 z.toParams p).sound m)
 obtain ⟨u,C,a⟩:=d.exists_rep c
 obtain ⟨v,S,b⟩:=(rep_std u.stage Stamp).exists_rep s
 have w:=(((cp114 z.toParams p).sound m).reidx u).reidx v
 have g:Tr _ (c.Lit s) _:=w114 (p114 (p114 w (a.reidx v)) b)
 have k:Rep _ (c.pitch s) _:=r114 (p114 (p114 w (a.reidx v)) b)
 have h:=Lift.rep_map Band.b (Lift.rep_map Stamp.toBand b)
 have a₀:=Lift.rep_map Band.a (Lift.rep_map Stamp.toBand b)
 apply (Transfer.tr_and _ _ _ _ (plt a₀ k) (plt k h)).mpr
 filter_upwards [g.mp t,(ple h ((m.1.2.reidx u).reidx v)).mp l.le] with i h₁ h₂
 exact Atlas.Chip.freq_lit h₁ h₂
omit [Fair z] in
private lemma pitch {c:z.Cell p} (t:c.Lit s):c.pitch s< s.b:=(z.freq114 hs t).2
variable (hp:z.Has p)
include hp
omit [Fair z] in
set_option synthInstance.maxSize 2048 in
private lemma shadow:z.sea≤ (Params.Wind.blow (z.stroke 8) (z.plain (p:=p) s)):=by
 have e:z.earth≤ z.plain (p:=p) s:=by rw [plain_eq]; exact le_sup_left
 rw [sea_formula]
 refine sup_le ((Wind.mono _ e).trans (z.ballast_vs_gust (fun c k=> ?_))) (Wind.mono _ e)
 have l:z.wideMaster≤ z.fare p (z.countMaster p):=(z.fare_step ..).1
 rw [flag_canon,mul_one]
 refine le_trans ?_ l
 have bp:=z.gaps.2.2.1
 have c₀:z.bigger.Mod (c.pitch s):=by
  exact ((extraB114 z.toParams hs).mono z.gaps_bigger.1.le).of_between
   (s.a_pos.trans (z.freq114 hs k).1).le (z.pitch hs k).le
 have n:z.bigger.Mod (c.height (z.rhythm 8 c)- 2*z.bar):=Grow.of_abs_le (Much.abs_lt (z.beats_full p c)).le
 have w:z.bigger.Mod z.loft:=Scale.le_def.mp (show z.basic.mid z.bigger< z.bigger from z.loft_gaps.2.2).le
 have m:z.bigger.Mod (z.ask p s):=by
  have e:z.bigger.Mod (z.ask p s-s.t*p.log):=Grow.of_abs_le (Much.abs_lt (z.ask_approx hp s)).le
  simpa only [sub_add_cancel] using e.add ((w.of_between s.t_pos.le hs.1).mul
   ((z.on_p p hp).mono (z.gaps_basic.1.le.trans z.gaps_bigger.1.le)))
 have a:=m.add (n.mul c₀)
 have i:=B35.far (a.add a) z.gaps_bigger.2 bp
 have j:=B35.far ((show z.bigger.Mod 4 from z.bigger.mod_std 4).mul c₀) z.gaps_bigger.2 bp
 have g:=B35.far z.bigger.mod_one z.gaps_bigger.2 bp
 unfold wideMaster
 linarith only [i,mul_le_mul_of_nonneg_right j.le bp.le,mul_le_mul_of_nonneg_right g.le bp.le]
set_option synthInstance.maxSize 2048 in
lemma aux (e:x= s.t* p.log) (ny:0≤ y) (nh:0≤ h)
  (mh:h≤ z.bar) (l:z.G.res (y+ h*s.b)< z.G.res x) (ly:y≤ x):
  z.onMiddle p (z.ev s x).ker≤ z.levelArc s p x y (z.G.res h):=by
 have md:z.d.Mod z.loft:=by
  unfold d;rw [z.space];exact Scale.le_def.mp (show z.basic.mid z.bigger< z.bigger from z.loft_gaps.2.2).le
 have hx:z.Width x:=by
  rw [e]
  exact ⟨(mul_pos s.t_pos p.log_pos).le,(md.of_between s.t_pos.le hs.1).mul ((z.on_p p hp).mono z.gaps_d.1.le)⟩
 have hy:z.Width y:=⟨ny,hx.2.of_between ny ly⟩
 let j:=z.step p y
 let d:=z.pulse p h
 have beat:z.Beats d h:=z.beats_pulse nh p
 have hm:=(barM114 z.toParams).of_between nh mh
 have plays:=z.plays_of_beats beat hm
 have k:=z.stock_grid (z.shadow hs hp) j d fun c t=> by
  have le:c.height (d c)* c.pitch s≤ c.height (d c)* s.b:=
   mul_le_mul_of_nonneg_left (z.pitch hs t).le (c.height_nonneg _)
  have cost:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.fare p j) y):=z.step_approx hp ny
  have mb:=(extraB114 z.toParams hs).mono (z.basic_le.trans (WdB105.dockScale z.toParams))
  have fee:=AlmostEq.mul_right (beat c) mb
  have ax:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.ask p s) x):=by rw [e]; exact z.ask_approx hp s
  have my:=(hy.2.mono (WdB105.dockScale z.toParams)).add (hm.mul mb)
  have mx:=hx.2.mono (WdB105.dockScale z.toParams)
  refine (add_le_add_right le _).trans (le_of_not_gt fun d=>l.not_ge ?_)
  exact (Scale.res_le_iff mx my).mpr (AlmostLE.trans (AlmostEq.le (AlmostEq.symm ax))
   (AlmostLE.trans (AlmostLE.of_le d.le) (AlmostEq.le (AlmostEq.add cost fee))))
 have ghost:z.ghost s⊔ z.sea≤ (Params.Wind.blow (z.stroke 2) (z.grid j d (z.plain s))):=
  sup_le (by rw [grid_plain,Wind.sup,ghost_wind]; exact le_sup_left)
   (z.sea_grid (z.shadow hs hp) j d)
 intro o u prev
 obtain ⟨v,m,rfl⟩:=Hom.mem_image.mp prev
 induction v using El.ind with | view w n=>
 erw [Hom.mem_preimage,Sub.inc_view,Sub.view_mem] at m
 have low:(z.onDouble p (z.ev s x).ker).zone≤ z.red₂ p (z.ev s x).ker.zone:=
  sup_le inf_le_left (show (⊥ :z.H.Zone z.w)≤ _ from bot_le)
 have wh:=z.monochrome hp (.inr hs) hx (low m)
 have a:=(z.dyeHot_member hp le_sup_right wh).mono ghost
 erw [Sheets.slice,Sub.proj_view]
 exact (z.marks_levelArc s hx.strip (z.step_digits hp hy.strip) plays n).mpr
  ((hue_inf.mpr ⟨a,(z.master_fitsY hp hx.strip).hue n⟩).mono k)
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
variable {s t:Slot} {a b:Mode}
variable (hp:z.Has p) (hs:z.Live s)
variable {q:(fixed Nat)} (hq:z.Seat q)
variable (ha:z.Valid a) (hb:z.Valid b)
variable {X Y:z.Stage} {U:X.Sub} {r c d:z.Pen p}
include hp hs hq ha
set_option synthInstance.maxSize 2048 in
lemma drain_square
  {f:(HX.Hom (X.obj) ((z.hull₂ s p).obj))} {π:(HX.Hom (U.obj) (Y.obj))} {g:(HX.Hom (Y.obj) ((z.hull s p a).obj))}
  {K L M:z.soil p}
  (m:Marks X U K)
  (up:Paints X (z.hull₂ s p) f (z.baseboard s) r)
  (down:Paints (X.sub U) Y π L c)
  (bot:Plot Y (z.hull s p a) g L M (z.stern s a) (z.bowtop s a) d)
  (send:r.Sends K ((Params.Wind.blow (z.winch q) (z.bowtop s a))))
  (eq:(z.winch q)⁻¹.pen*r= d*c):
  Mounts f g π (z.drain s p q a):=by
 have plot:=z.plot_drain hp hs hq ha
 have i:=up.maps m (z.marks_basket hp hs hq ha) plot.source.le send
 exact ⟨i,(plot.paints.comp (up.subMap i) plot.low).eq_same
  (bot.paints.comp down bot.low) plot.target eq⟩
include hb
set_option synthInstance.maxSize 2048 in
lemma drain_mount (ht:z.Live t)
  {f:(HX.Hom ((z.hull₂ s p).obj) ((z.hull₂ t p).obj))}
  {g:(HX.Hom ((z.hull s p a).obj) ((z.hull t p b).obj))}
  (up:z.Cruise₂ f r) (bot:z.Cruise g r):
  Mounts f g (z.drain s p q a) (z.drain t p q b):=
 z.drain_square hp ht hq hb (z.marks_basket hp hs hq ha)
  up.paints (z.plot_drain hp hs hq ha).paints bot
  ((Wind.sends ..).mpr bot.high) (Wind.comm ..)
set_option synthInstance.maxSize 2048 in
lemma drain_change (h:z.Visa (p:=p) s a b 1):
  Mounts (Hom.id _) (z.carry s p a b 1) (z.drain s p q a) (z.drain s p q b):=
 z.drain_mount hp hs hq ha hb hs (z.model_hull₂ hp hs).idPlot
  (z.cruise_one hp hs ha hb h)
set_option synthInstance.maxSize 2048 in
lemma drain_ver {A} (ok:z.OK A) (h:z.Visa s a b (z.vertical p A)):
  Mounts (z.upright₂ s p A) (z.upright s p a b A) (z.drain s p q a) (z.drain s p q b):=
 z.drain_mount hp hs hq ha hb hs (z.cruise_upright₂ hp hs ok)
  (z.cruise_visa hp hs ha hb h (z.note_nib ..))
omit hb
set_option synthInstance.maxSize 2048 in
lemma drain_res (l:t≤ s):
  Mounts (z.clipHull₂ s t p) (z.clipHull s t p a)
   (z.drain s p q a) (z.drain t p q a):=
 z.drain_mount hp hs hq ha ha (hs.mono l) (z.plot_clipHull₂ hp hs l)
  (z.plot_clipHull hp hs ha l)
set_option synthInstance.maxSize 2048 in
lemma drain_more {q'} (hq' :z.Seat q') (l:q≤ q'):
   Mounts (z.upright₂ s p (z.powMat z.q ((q':(fixed Int))-(q:(fixed Int))))) (Hom.id _)
    (z.drain s p q a) (z.drain s p q' a):=by
 obtain ⟨e,k⟩: ∃ e:(fixed Nat),(q':(fixed Int))-(q:(fixed Int))= e:=by
   refine ⟨q'-q,sub_eq_iff_eq_add.mpr ?_⟩
   rw [← hnatCast_add,tsub_add_cancel_of_le l]
 rw [k]
 have u:=z.cruise_upright₂ hp hs (z.ok_powMat z.q e)
 have w:z.winch (p:=p) q'= z.jib z.q e* z.winch q:=by
   rw [winch,winch,← jib_add,←k,sub_add_cancel]
 rw [nib_pow] at u
 refine z.drain_square hp hs hq' ha (z.marks_basket hp hs hq ha)
   u.paints (z.plot_drain hp hs hq ha).paints (z.model_hull hp hs ha).idPlot ?_ ?_
 · rw [w,Wind.mul]; exact Rod.into ..
 · rw [one_mul,←Wind.pen_mul,w,mul_inv_rev,inv_mul_cancel_right]
omit hp hs hq ha in
set_option synthInstance.maxSize 2048 in
lemma paint_proj {U:X.Sub} {K L:z.soil p} (h:Fits (X.quo U) K L):
  Paints X (X.quo U) U.proj K 1:=by
 intro _ x y hx hy e
 exact h.paints_id (hx:=hx) (hy:=hy) (by
  rw [Hom.id_apply]; exact (U.proj_view x hx).symm.trans e)
omit ha
set_option synthInstance.maxSize 2048 in
lemma drain_launch {x} (hx:z.Strip x):
   Mounts ((z.upright₂ s p (z.powMat z.q q)).comp (z.launch₂ s p x))
    (z.launch s p x) (z.slice x p) (z.drain s p q .canon):=by
 have m:=z.master_marks_film hp hx
 rw [←raise_earth] at m
 have t:=(z.cruise_upright₂ hp hs (z.ok_powMat z.q q)).comp (z.plot_launch₂ hp hs hx)
 rw [mul_one,nib_pow,←winch] at t
 have b:=z.plot_launch hp hs hx
 refine z.drain_square hp hs hq z.valid_canon m t.paints
   (z.paint_proj b.source) b ?_ ?_
 · exact (Rod.into ..).on (Rod.sends_one.mp b.high)
 · rw [one_mul,←Wind.pen_mul,inv_mul_cancel,Wind.pen_one]
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
end
