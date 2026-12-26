import Mathlib.Analysis.Convex.Continuous
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase17
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase25
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase15
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase18
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase24
import Mathlib.Tactic.DeriveFintype
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase12
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase21
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase22
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase11

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Aero_Contact -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Extending to zero-size -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


/-- Interior continuity suffices to justify the boundary convention for
positive sizes. -/
lemma swell_limit {f : Config S K α → ℝ}
    (hc : ∀ ⦃x y z⦄, Interior x → Interior y → ∀ ⦃t⦄, t ∈ Set.Icc 0 1 →
      Mix t x y z → f z ≤ (1-t)*f x + t*f y)
    {x} (hx : Interior x) :
    Tendsto (fun r => f (swell r x)) (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨a,b,h0,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hx.nhds
  have hv : ConvexOn ℝ (Set.Ioo a b) (fun r => f (swell r x)) := by
    refine ⟨convex_Ioo .., ?_⟩
    intro r hr s hs' u t hu ht e
    obtain rfl : u = 1-t := eq_sub_of_add_eq e
    exact hc (hs hr) (hs hs') ⟨ht,sub_nonneg.mp hu⟩ (swell_mix (.refl _) r s)
  simpa using ((hv.continuousOn isOpen_Ioo).continuousAt (Ioo_mem_nhds h0.1 h0.2)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi _))


lemma shift_mix (x : Config S K α) (t r s) :
    Mix t (shift r x) (shift s x) (shift ((1-t)*r+t*s) x) := by
  induction x using Config.induction_on with
  | zero => simp; exact .refl _
  | add _ _ a b => simpa using a.add b
  | record p f =>
    simp only [shift_record]
    exact Mix.record _ (by
      unfold Scene.shift
      convert Scene.Mix.horiz p.2 t (p.1+r) (p.1+s) using 2
      ring)
  | mask =>
    simp only [shift_mask]
    convert Mix.mask using 2 <;> ring

lemma shift_constant {f : Config S K α → ℝ} {x : Config S K α}
    (hc : ∀ ⦃x y z⦄, x.Valid → y.Valid → ∀ ⦃t⦄, t ∈ Set.Icc 0 1 →
      Mix t x y z → f z ≤ (1-t)*f x + t*f y)
    (hx : x.Valid) (hb : ∃ C, ∀ r, f (shift r x) ≤ C) (c : ℝ) :
    f (shift c x) = f x := by
  let g r := f (shift r x)
  have h : BddAbove (Set.range g) := hb.imp fun _ h => by rintro _ ⟨r,rfl⟩; exact h r
  have eq (r) : g r = ⨆ s, g s := by
    apply le_antisymm (le_ciSup h _)
    suffices ⨆ s, g s ≤ (g r + (⨆ s, g s)) / 2 by linarith
    apply ciSup_le
    intro s
    have m := shift_mix x (1/2) r (2*s-r)
    rw [show _*r + _ = s by ring] at m
    have he : g s ≤ (1-1/2)*g r + 1/2*g (2*s-r) :=
      hc ((valid_shift _).mpr hx) ((valid_shift _).mpr hx) (by constructor <;> norm_num) m
    linarith [le_ciSup h (2*s-r)]
  simpa [g] using (eq c).trans (eq 0).symm


namespace Inner
variable [Finite α] [Nonempty α]
  (d : Inner K L) (m : Mean (d.Rep S)) {x : Config S K α}

lemma toll_shift (hx : x.Valid) (c) : d.toll m (shift c x) = d.toll m x :=
  shift_constant (fun _ _ _ hx hy _ ht => d.toll_convex ht m hx hy)
    hx (d.toll_shift_le m hx) c

omit [Finite α] [Nonempty α] in
private lemma pop (hx : x.Valid) (h : ¬Interior x) :
    ∃ y b f c, y.Valid ∧ x = y + Config.mask b f c 0 := by
  have bad : ¬Strict x := fun hs => h ⟨hx.sep,hs⟩
  simp only [Strict,not_forall,not_lt] at bad
  obtain ⟨z,hz,hn⟩ := bad
  have e := le_antisymm hn (hx.good _ hz)
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hz
  refine ⟨⟨x.records,t⟩,z.band,z.read,z.center,⟨hx.sep,?_⟩,?_⟩
  · intro w hw
    exact hx.good _ (ht.symm ▸ Multiset.mem_cons_of_mem hw)
  · rw [←e]; apply Config.ext <;> simp [Config.mask,ht, add_comm t]


lemma toll_swell (hx : x.Valid) :
    Tendsto (fun r => d.toll m (swell r x)) (𝓝[>] 0) (𝓝 (d.toll m x)) := by
  induction e : Multiset.card x.sensors using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases h : Interior x
    · exact swell_limit (fun _ _ _ h g _ ht => d.toll_convex ht m h.valid g.valid) h
    obtain ⟨y,b,f,c,hy,rfl⟩ := pop hx h
    subst n
    rw [d.toll_mask_zero m hy]
    have up := ih _ (by simp [Config.mask]) (hy.record (p:=S.core c) (f:=f)) rfl
    simp only [map_add,swell_record] at up
    have lo := up.sub ((loss_contact (M:=count f) (r:=d.dust f) b).mono_left nhdsWithin_le_nhds)
    rw [sub_zero] at lo
    simp only [map_add,swell_mask,zero_add]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
    · filter_upwards [self_mem_nhdsWithin] with r hr
      apply sub_le_iff_le_add.mpr
      have hd := d.toll_decode m (swell_interior hy hr).valid (z:=⟨b,f,c-r,r⟩)
        (le_of_lt (Set.mem_Ioi.mp hr))
      simpa [Sensor.plus] using! hd
    · filter_upwards [self_mem_nhdsWithin] with r hr
      simpa [Sensor.plus] using d.toll_encode m (swell_interior hy hr).valid (z:=⟨b,f,c-r,r⟩)
        (le_of_lt (Set.mem_Ioi.mp hr))


private lemma raw_zero_scale (x : Config S K α) (i : d.State S) :
    d.raw i (scale 0 x) ≤ stamp _ (0 : S.Site) id := by
  induction x using Config.induction_on with
  | zero => rw [map_zero,map_zero]; exact (stock_stamp ..).pos
  | add _ _ a b => rw [map_add,map_add]; exact (stock_stamp ..).combine a b
  | record =>
    rw [scale_record,Scene.zero_smul_site,raw_record]
    exact stamp_mono _ (fun _ _ => congrArg _)
  | mask =>
    rw [scale_mask,zero_mul,zero_mul,raw_sensor]
    exact (d.lens_le i le_rfl).trans (by
      simp [Sensor.plus]
      exact stamp_mono _ (fun _ _ => congrArg _))

lemma toll_zero_scale (hx : x.Valid) : d.toll m (scale 0 x) = 0 := by
  have g := hx.scale (d:=0) le_rfl
  apply le_antisymm _ (d.toll_nonneg m g)
  refine (d.quote_spot m g).le (quote_const m _) (fun i => ?_)
  rw [← EReal.coe_le_coe_iff,d.spot_coe g]
  exact (cost_mono (d.raw_zero_scale x i)).trans (by
    rw [cost_stamp,d.width i (by simp),i.price.width_singleton_na,zero_mul])

lemma toll_scale_extend {a : ℝ} (ha : 0 < a)
    (h : ∀ y : Config S K α, Interior y → d.toll m (scale a y) = a*d.toll m y)
    (hx : x.Valid) : d.toll m (scale a x) = a*d.toll m x := by
  have ht : Tendsto (a * ·) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_id'.tendsto 0).const_mul a),
      eventually_mem_nhdsWithin.mono (fun _ hr => mul_pos ha hr)⟩
  apply tendsto_nhds_unique ((d.toll_swell m (hx.scale ha.le)).comp ht)
  refine ((d.toll_swell m hx).const_mul a).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Function.comp_apply,← scale_swell,h _ (swell_interior hx hr)]
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Cloud -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Arch extension -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace AeroCost

open PF
variable [NumberField K] (F : Formula S K) (σ : Arch K)
  [Finite α] [Nonempty α] {x y z : Config S K α}

def pulseU : Ultrafilter ℕ := .of atTop

def breeze : Ultrafilter ℝ := .of (𝓝[>] 0)

def sweep : Ultrafilter (ℝ × ℕ) := breeze.bind fun r => pulseU.map (Prod.mk r)


lemma pulse_pos : ∀ᶠ n in (pulseU : Filter ℕ), 0 < n :=
  Ultrafilter.of_le _ (eventually_gt_atTop 0)

lemma breeze_pos : ∀ᶠ r in (breeze : Filter ℝ), 0 < r :=
  Ultrafilter.of_le _ self_mem_nhdsWithin

lemma sweep_pos : ∀ᶠ t in (sweep : Filter (ℝ × ℕ)), 0 < t.1 ∧ 0 < t.2 :=
  breeze_pos.mono fun _ h => pulse_pos.mono fun _ g => ⟨h,g⟩


lemma swept {f : ℝ → ℕ → ℝ} {g : ℝ → ℝ} {a : ℝ}
    (h : ∀ r, 0 < r → Tendsto (f r) pulseU (𝓝 (g r)))
    (w : Tendsto g (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t : ℝ × ℕ => f t.1 t.2) sweep (𝓝 a) := by
  intro s hs
  obtain ⟨t,sub,ht,ha⟩ := mem_nhds_iff.mp hs
  have p : ∀ᶠ r in (breeze : Filter ℝ), g r ∈ t :=
    w.mono_left (Ultrafilter.of_le _ ) (ht.mem_nhds ha)
  exact (p.and breeze_pos).mono (fun r ⟨hr,h0⟩ =>
    h r h0 (mem_of_superset (ht.mem_nhds hr) sub))

lemma u_limit {ι : Type} {u : Ultrafilter ι} {f g : ι → ℝ} {b : ℝ}
    (hg : Tendsto g u (𝓝 b))
    (h : ∀ᶠ i in (u : Filter ι), 0 ≤ f i ∧ f i ≤ g i) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  have r : ∀ᶠ i in (u : Filter ι), f i ∈ Set.Icc 0 (b+1) := by
    filter_upwards [h,hg.eventually_le_const (lt_add_one b)] with i hi hb using ⟨hi.1, hi.2.trans hb⟩
  obtain ⟨x,_,hx⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc
    (u.map f) (le_principal_iff.mpr r)
  exact tendsto_nhds_limUnder ⟨x,hx⟩


def cold (x : Config S K α) := (Inner.cold F.σ₀).toll F.cold x

def hot (v : FinPlace K) (x : Config S K α) := (Inner.fin v.2).toll (F.hot v) x

def wave (x : Config S K α) :=
  limUnder pulseU fun n => ticket (F.warm σ) σ standard n x

def warm (x : Config S K α) :=
  limUnder sweep fun t : ℝ × ℕ => ticket (F.warm σ) σ standard t.2 (swell t.1 x)


lemma cold_return (hx : Interior x) :
    Tendsto (fun n => ticket F.cold F.σ₀ standard n x) pulseU (𝓝 (cold F x)) :=
  ((Inner.cold F.σ₀).returned standard F.cold hx.valid
    ((Inner.cold F.σ₀).returns_standard rfl hx.2)).mono_left (Ultrafilter.of_le _)

lemma cold_swell (hx : x.Valid) :
    Tendsto (fun r => cold F (swell r x)) (𝓝[>] 0) (𝓝 (cold F x)) :=
  (Inner.cold F.σ₀).toll_swell _ hx


lemma cold_sweep (hx : x.Valid) :
    Tendsto (fun t : ℝ × ℕ => ticket F.cold F.σ₀ standard t.2 (swell t.1 x))
      sweep (𝓝 (cold F x)) :=
  swept (f := fun r n => ticket F.cold F.σ₀ standard n (swell r x))
    (g := fun r => cold F (swell r x)) (fun _ h => cold_return F (swell_interior hx h)) (cold_swell F hx)

lemma hot_sweep (v : FinPlace K) (hx : x.Valid) :
    Tendsto (fun t : ℝ × ℕ => hot F v (swell t.1 x)) sweep (𝓝 (hot F v x)) :=
  swept (f := fun r _ => hot F v (swell r x)) (fun _ _ => tendsto_const_nhds) ((Inner.fin v.2).toll_swell _ hx)


lemma wave_return (hx : Interior x) :
    Tendsto (fun n => ticket (F.warm σ) σ standard n x) pulseU (𝓝 (wave F σ x)) := by
  refine u_limit ((cold_return F hx).add_const (standard.fees.total x)) ?_
  filter_upwards [pulse_pos] with n hn using
    ⟨ticket_nn _ (.arch σ 1 zero_lt_one) _ hn hx.valid, ticket_arch _ hn F hx.valid σ⟩


lemma fee_swell (r : ℝ) :
    standard.fees.total (swell r x) = standard.fees.total x := by
  simp only [Fees.total, swell, Config.map, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.map_map]
  rfl

lemma swell_warm_cap {r : ℝ} (hr : 0 < r) (hn : 0 < n) (hx : x.Valid) :
    ticket (F.warm σ) σ standard n (swell r x) ≤
      ticket F.cold F.σ₀ standard n (swell r x) + standard.fees.total x := by
  simpa only [fee_swell] using ticket_arch standard hn F (swell_interior hx hr).valid σ


lemma warm_sweep (hx : x.Valid) :
    Tendsto (fun t : ℝ × ℕ => ticket (F.warm σ) σ standard t.2 (swell t.1 x))
      sweep (𝓝 (warm F σ x)) := by
  refine u_limit ((cold_sweep F hx).add_const (standard.fees.total x)) ?_
  filter_upwards [sweep_pos] with t h using
    ⟨ticket_nn _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid,
      swell_warm_cap F σ h.1 h.2 hx⟩


lemma wave_convex (hx : Interior x) (hy : Interior y)
    {t} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    wave F σ z ≤ (1-t)*wave F σ x + t*wave F σ y :=
  le_of_tendsto_of_tendsto (wave_return F σ (interior_mix hz ht hx hy))
    (((wave_return F σ hx).const_mul _).add ((wave_return F σ hy).const_mul _))
    (pulse_pos.mono fun _ hn => ticket_convex _ (.arch σ 1 zero_lt_one) _ hn hx hy ht hz)


lemma warm_eq (hx : Interior x) : warm F σ x = wave F σ x :=
  tendsto_nhds_unique (warm_sweep F σ hx.valid)
    (swept (f := fun r n => ticket (F.warm σ) σ standard n (swell r x))
      (fun _ h => wave_return F σ (swell_interior hx.valid h))
      (swell_limit (fun _ _ _ hx hy _ ht => wave_convex F σ hx hy ht) hx))

lemma warm_le (hx : x.Valid) :
    warm F σ x ≤ cold F x + standard.fees.total x :=
  le_of_tendsto_of_tendsto (warm_sweep F σ hx) ((cold_sweep F hx).add_const _)
    (sweep_pos.mono fun _ h => swell_warm_cap F σ h.1 h.2 hx)


lemma hot_le_aux (v : FinPlace K) (hx : Interior x) : hot F v x ≤ cold F x := by
  obtain ⟨r,h⟩ := ((Inner.fin v.2).returns_flat hx.2).exists
  apply le_of_tendsto ((Inner.fin v.2).returned _ (F.hot v) hx.valid h)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (ticket_fin _ hn F hx.valid v).trans
    ((Inner.cold F.σ₀).ticket_upper _ F.cold hn hx.valid)


lemma hot_le (v : FinPlace K) (hx : x.Valid) : hot F v x ≤ cold F x :=
  le_of_tendsto_of_tendsto ((Inner.fin v.2).toll_swell (F.hot v) hx) (cold_swell F hx)
    (eventually_mem_nhdsWithin.mono fun _ hr => hot_le_aux F v (swell_interior hx hr))

lemma product_formula (hx : x.Valid) (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (cold F x - hot F v x) ≤ ∑ σ, (warm F σ x - cold F x) := by
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum s fun v _ => (cold_sweep F hx).sub (hot_sweep F v hx))
    (tendsto_finsetSum Finset.univ fun σ _ => (warm_sweep F σ hx).sub (cold_sweep F hx)) ?_
  filter_upwards [sweep_pos] with t ht
  have h := (swell_interior hx ht.1).valid
  exact (Finset.sum_le_sum (fun v _ => sub_le_sub le_rfl
    ((Inner.fin v.2).ticket_upper standard (F.hot v) ht.2 h))).trans (ticket_pf _ ht.2 F h s)


lemma warm_plain (hx : x.Valid) (hs : x.sensors = 0) :
    warm F σ x = cold F x := by
  have h (τ) : warm F τ x ≤ cold F x := by simpa [Fees.total,hs] using warm_le F τ hx
  have g : ∑ τ, (warm F τ x - cold F x) = 0 :=
    le_antisymm (Finset.sum_nonpos (fun _ _ => sub_nonpos.mpr (h _)))
      (by simpa using product_formula F hx ∅)
  exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos
    (fun _ _ => sub_nonpos.mpr (h _))).mp g σ (Finset.mem_univ _))


lemma cold_scale (hx : x.Valid) {r : ℝ} (hr : 0 ≤ r) :
    cold F (scale r x) = r * cold F x := by
  rcases hr.eq_or_lt with e|hr
  · subst r
    rw [zero_mul]
    exact (Inner.cold F.σ₀).toll_zero_scale F.cold hx
  refine (Inner.cold F.σ₀).toll_scale_extend F.cold hr (fun y hy => ?_) hx
  exact tendsto_nhds_unique_of_eventuallyEq (cold_return F (hy.scale hr))
    ((cold_return F hy).const_mul r) (pulse_pos.mono fun _ hn => ticket_scale _ hn F hy.valid hr)


lemma warm_nn (hx : x.Valid) : 0 ≤ warm F σ x :=
  ge_of_tendsto (warm_sweep F σ hx) (sweep_pos.mono fun _ h =>
    ticket_nn _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid)


lemma warm_convex (hx : x.Valid) (hy : y.Valid)
    {t} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    warm F σ z ≤ (1-t)*warm F σ x + t*warm F σ y :=
  le_of_tendsto_of_tendsto (warm_sweep F σ (hz.valid ht hx hy))
    (((warm_sweep F σ hx).const_mul _).add ((warm_sweep F σ hy).const_mul _))
    (sweep_pos.mono fun _ h => ticket_convex _ (.arch σ 1 zero_lt_one) _ h.2
      (swell_interior hx h.1) (swell_interior hy h.1) ht (swell_mix' hz _))


lemma warm_shift (hx : x.Valid) (c) : warm F σ (shift c x) = warm F σ x := by
  refine shift_constant (fun _ _ _ hx hy _ ht => warm_convex F σ hx hy ht)
    hx ⟨cold F x + standard.fees.total x, fun r => ?_⟩ c
  refine (warm_le F σ ((valid_shift r).mpr hx)).trans_eq ?_
  exact congrArg₂ _ ((Inner.cold F.σ₀).toll_shift F.cold hx r)
    (by simp [Fees.total,shift])

lemma warm_mono (hx : x.Valid) (hy : y.Good) :
    warm F σ x ≤ warm F σ (x+y) := by
  refine le_of_tendsto_of_tendsto (warm_sweep F σ hx) (warm_sweep F σ (hx.add hy)) ?_
  filter_upwards [sweep_pos] with t h
  rw [map_add]
  exact ticket_mono _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid
    (swell_strict hy h.1).good


lemma warm_free (hx : x.Valid) {p} {f : α → β} (h : x.Holds p f) :
    warm F σ (x + record p f) = warm F σ x := by
  refine tendsto_nhds_unique_of_eventuallyEq (warm_sweep F σ hx.record) (warm_sweep F σ hx) ?_
  filter_upwards [sweep_pos] with t ht
  rw [map_add,swell_record]
  exact ticket_free _ (.arch σ 1 zero_lt_one) _ ht.2 (swell_interior hx ht.1).valid
    ((holds_swell ..).mpr h)


lemma warm_move {p q : S.Site} {d} (h : Scene.Step p q d) {f : α → β}
    (hx : (x + record p f).Valid) :
    warm F σ (x + record q f) ≤ warm F σ (x + record p f) + d * rangeLog f := by
  refine le_of_tendsto_of_tendsto (warm_sweep F σ ((valid_move_record q).mp hx))
    ((warm_sweep F σ hx).add_const _) ?_
  filter_upwards [sweep_pos] with t ht
  have g := (swell_interior hx ht.1).valid
  rw [map_add,swell_record] at g
  rw [map_add,swell_record,map_add,swell_record]
  exact ticket_move _ (.arch σ 1 zero_lt_one) _ ht.2 h g

lemma warm_prod [Finite β] [Nonempty β] {y : Config S K β}
    (hx : x.Valid) (hy : y.Valid) :
    warm F σ (x.prod y) = warm F σ x + warm F σ y := by
  refine tendsto_nhds_unique_of_eventuallyEq (warm_sweep F σ (hx.prod hy))
    ((warm_sweep F σ hx).add (warm_sweep F σ hy)) ?_
  filter_upwards [sweep_pos] with t h
  rw [swell_prod]
  exact ticket_prod _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid
    (swell_interior hy h.1).valid


lemma warm_pull [Finite β] [Nonempty β] (hx : x.Valid) (e : β ≃ α) :
    warm F σ (pull e x) = warm F σ x := by
  refine tendsto_nhds_unique_of_eventuallyEq (warm_sweep F σ (hx.pull e.injective)) (warm_sweep F σ hx) ?_
  filter_upwards [sweep_pos] with t h
  rw [swell_pull]
  exact ticket_pull _ (.arch σ 1 zero_lt_one) _ h.2 (swell_interior hx h.1).valid e


lemma warm_cert {I : Type} [Fintype I] {b : I → Band} {z : I → α → 𝓞 K} {u : α → β}
    {d : ℝ} (hd : 0 < d) (c : Cert b z u σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, warm F σ (cluster S b z s + record (S.core d) u) ≤ Warm.ceiling c s + ε := by
  filter_upwards [eventually_gt_atTop 0, Warm.ticket_cert c (F.warm σ) standard hd hε] with s hs h
  rw [warm_eq _ _ (Warm.interior_cluster hs).record]
  exact le_of_tendsto (wave_return F σ (Warm.interior_cluster hs).record) (pulse_pos.mono h)

lemma warm_held (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) {B : ℝ} (hB : 1 ≤ B)
    (hb : ∀ i, B + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    warm F σ (x + sensor z) ≤ warm F σ x + 100 * Real.exp (-B) / z.band.a := by
  refine le_of_tendsto_of_tendsto (warm_sweep F σ (hx.add (good_sensor.mpr hz)))
    ((warm_sweep F σ hx).add_const _) ?_
  filter_upwards [sweep_pos] with t ht
  rw [map_add,swell_sensor]
  exact Warm.ticket_held _ _ _ ht.2 (swell_interior hx ht.1).valid (add_nonneg hz ht.1.le)
    (by rw [holds_swell,inflate_plus]; exact h) hB
    (fun i => (hb i).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right ht.1.le) z.band.pos.le))
end AeroCost
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Spin -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Chip cost: spinning to infinite temperature then infinite steepness -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)
variable (r : d.Rep S) [Finite α] [Finite β]
  {a b c : Config S K α} {t w j : Extras S R L α}

def spin : Ultrafilter (ℕ × d.State S) :=
  (Ultrafilter.of atTop).bind fun n => r.u.map (Prod.mk n)

lemma eventually_spin {P : ℕ × d.State S → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ i in r.f, P (n,i)) :
    ∀ᶠ x in d.spin r, P x :=
  eventually_bind.mpr (h.filter_mono (Ultrafilter.of_le _))

lemma tendsto_snd_spin : Tendsto Prod.snd (d.spin r).toFilter r.f :=
  fun _ h => d.eventually_spin r (.of_forall fun _ => h)

def fare (c : Config S K α) (t : Extras S R L α) :=
  limUnder (d.spin r).toFilter fun x => Spool.play (d.board x.2 x.1 c t)

private lemma settle {ι : Type*} (l : Ultrafilter ι) (x : ι → EReal) :
    Tendsto x l (𝓝 (limUnder l x)) :=
  tendsto_nhds_limUnder ⟨_, (l.map x).le_nhds_lim⟩

lemma tendsto_fare (c : Config S K α) (t : Extras S R L α) :
    Tendsto (fun x => Spool.play (d.board x.2 x.1 c t)) (d.spin r).toFilter (𝓝 (d.fare r c t)) :=
  settle (d.spin r) (fun x => Spool.play (d.board x.2 x.1 c t))

lemma fare_eq {x : Config S K β} {y : Extras S R L β}
    (h : ∀ᶠ n in atTop, ∀ i, Spool.play (d.board i n a t) = Spool.play (d.board i n x y)) :
    d.fare r a t = d.fare r x y :=
  tendsto_nhds_unique ((d.tendsto_fare r a t).congr'
    (d.eventually_spin r (h.mono fun _ hn => .of_forall hn))) (d.tendsto_fare r x y)

lemma fare_le (h : ∀ n i, Spool.play (d.board i n a t) ≤ Spool.play (d.board i n b w)) :
    d.fare r a t ≤ d.fare r b w :=
  le_of_tendsto_of_tendsto' (d.tendsto_fare r a t) (d.tendsto_fare r b w) (fun _ => h _ _)

private lemma plus_fee {ι : Type*} {l : Filter ι} {x y : ι → EReal} {a : EReal} {b : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 (b:EReal))) :
    Tendsto (fun i => x i + y i) l (𝓝 (a+b)) :=
  (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))).tendsto.comp
    (hx.prodMk_nhds hy)

lemma fare_charge {p : ℝ}
    (h : ∀ e : ℝ, p < e → ∀ᶠ n in atTop, ∀ᶠ i in r.f,
      Spool.play (d.board i n a t) ≤ Spool.play (d.board i n b w) + e) :
    d.fare r a t ≤ d.fare r b w + p := by
  refine ge_of_tendsto (plus_fee tendsto_const_nhds
    (EReal.tendsto_coe.mpr (tendsto_id'.mpr (nhdsWithin_le_nhds (s:=Ioi p))))) ?_
  refine (eventually_mem_nhdsWithin).mono fun e he => ?_
  exact le_of_tendsto_of_tendsto (d.tendsto_fare r a t)
    (plus_fee (d.tendsto_fare r b w) (tendsto_const_nhds (x:=(e:EReal)))) (d.eventually_spin r (h e he))

lemma fare_charge_zero
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ᶠ i in r.f,
      Spool.play (d.board i n a t) ≤ Spool.play (d.board i n b w) + e) :
    d.fare r a t ≤ d.fare r b w := by simpa using d.fare_charge r h

lemma fare_raw_pay (t : Extras S R L α) {f : d.State S → ℝ} {p}
    (hf : Tendsto f r.f (𝓝 p)) (h : ∀ i, d.raw i a ≤ d.raw i b + coin (f i)) :
    d.fare r a t ≤ d.fare r b t + p := by
  refine d.fare_charge r fun e he => .of_forall fun n => ?_
  filter_upwards [hf.eventually_le_const he] with i hi
  refine play_pay ?_
  rw [board,board,add_right_comm _ _ (coin e),← plant_coin,← map_add]
  gcongr
  exact (h i).trans (add_le_add le_rfl (coin_mono hi))

variable [Nonempty α] [Nonempty β]

lemma fare_prod {x : Config S K β} {y : Extras S R L β}
    (h : Disjoint (used t) (used y))
    {f g : ℝ} (hf : d.fare r a t = f) (hg : d.fare r x y = g) :
    d.fare r (a.prod x) (t.map (Extra.pull Prod.fst) + y.map (Extra.pull Prod.snd)) = ↑(f+g) := by
  rw [EReal.coe_add,← hf]
  refine tendsto_nhds_unique (d.tendsto_fare r _ _)
    ((plus_fee (d.tendsto_fare r a t) (hg ▸ d.tendsto_fare r x y)).congr fun _ => ?_)
  rw [Config.prod,board_add,board_pull,board_pull,
    play_prod (d.board_wound _ _ _ Subset.rfl) (d.board_wound _ _ _ Subset.rfl) h]

lemma fare_convex {u : ℝ} (hu : u ∈ Icc 0 1)
    (ha : a.Good) (hb : b.Good) (h : Config.Mix u a b c) (h' : Mix u t w j)
    {f g : ℝ} (hf : d.fare r a t = f) (hg : d.fare r b w = g) :
    d.fare r c j ≤ ↑((1-u)*f+u*g) := by
  obtain ⟨fee,hl,hh⟩ := d.board_convoy hu r ha hb h h'
  by_contra! bad
  obtain ⟨v,hv,hv'⟩ := EReal.exists_between_coe_real bad
  let e := (v-((1-u)*f+u*g))/2
  have he : 0 < e := half_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hv))
  apply hv'.not_ge
  refine le_of_tendsto (d.tendsto_fare r c j) ?_
  have hfee : Tendsto (fun x => fee x.2) (d.spin r).toFilter (𝓝 0) := hl.comp (d.tendsto_snd_spin r)
  filter_upwards [
    (d.tendsto_fare r a t).eventually_le_const (show _ < ↑(f+e) by rw [hf,EReal.coe_lt_coe_iff]; simpa),
    (d.tendsto_fare r b w).eventually_le_const (show _ < ↑(g+e) by rw [hg,EReal.coe_lt_coe_iff]; simpa),
    hfee.eventually_le_const he,
    d.eventually_spin r (P:=fun x => Convoy (d.window hu x.2)
      (d.board x.2 x.1 a t) (d.board x.2 x.1 b w) (d.board x.2 x.1 c j) (fee x.2)) (.of_forall hh)] with x h₁ h₂ h₃ h₄
  exact (h₄.le echo h₁ h₂).trans (EReal.coe_le_coe (by unfold e at *; linarith))
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Gratis -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Tap pledges -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [NormedField L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)

variable {z w : Signal R L α} {p : Pair S.Site}

lemma prong_sub :
    d.prong i p (z-w) ≤ d.prong i p z + d.prong i p w := by
  unfold prong port
  rw [map_sub,← mint_prod]
  exact via (tap_sub ..)

lemma prong_mul {x : S.Site} {a b : ℝ} :
    d.prong i ⟨x,a+b⟩ (z*w) ≤ d.prong i ⟨x,a⟩ z + d.prong i ⟨x,b⟩ w := by
  simp only [prong,port,heat,billPair,map_mul,add_div,← mint_prod]
  exact via (tap_mul ..)

lemma prong_root {x : S.Site} {a b : ℝ} {k : ℕ} (hk : 0 < k) :
    d.prong i ⟨x,a⟩ z ≤ d.prong i ⟨x,k*a⟩ (z^k) + d.prong i ⟨x,b⟩ z +
      coin (|a-b| * k/i.t) := by
  simp only [prong,port,heat,billPair,map_pow,mul_div_assoc,← mint_prod]
  have e : |a-b| * (k / i.t) = |a/i.t-b/i.t| * k := by
    rw [← sub_div,abs_div,abs_of_nonneg (d.tpos i).le]; ring
  rw [e,← mint_bonus]
  exact via (tap_pow_recover _ _ _ _ _ hk)

/-- Inner in finite normed mode. -/
structure Nominal : Prop where
  k_eq : d.k = 1
  norm : ∀ x, d.v x = ‖x‖

variable [Finite α] [Nonempty α]

omit [Nonempty α] in
lemma prong_held (hd : d.Nominal) {f : α → L} (h : ∀ a, ‖f a‖ ≤ Real.exp (-p.score)) :
    d.prong (R:=R) i p (ofFun f) ≤ plant (stamp (d.market i) p.site f) := by
  rw [prong,route_ofFun,← issue_port]
  refine plant_le_plant (stamp_port fun a ha => ?_)
  rw [d.log_w,congrArg (· * Real.log (d.v (f a))) hd.k_eq,hd.norm,one_mul]
  change p.score / _ + _ ≤ _
  rw [← add_div]
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith [(Real.log_le_iff_le_exp (norm_pos_iff.mpr ha)).mpr (h a)]) (d.tpos i).le

lemma gratis (hd : d.Nominal) {t : Extras S R L α} {c : Config S K α}
    (h : Free c t n z p) (r : d.Rep S) {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in r.f,
      Spool.play (d.board i n c t + d.prong i p z) ≤ Spool.play (d.board i n c t) + e := by
  have pad i : Spool.play (d.board i n c t) ≤ Spool.play (d.board i n c t) + e :=
    le_add_of_nonneg_right (EReal.coe_nonneg.mpr he.le)
  cases h with
  | weaken g => exact .of_forall fun i => by rw [(d.board_has i n c g).eq]; exact pad i
  | held hf hb =>
    exact .of_forall fun i => (play_mono
      (((d.raw_hand i hf).map plant).more.take (d.prong_held i hd hb))).trans (pad i)
  | sub h g =>
    exact .of_forall fun i => (play_mono
      (((d.board_has i n c h).add (d.board_has i n c g)).take (d.prong_sub i))).trans (pad i)
  | mul h g =>
    exact .of_forall fun i => (play_mono
      (((d.board_has i n c h).add (d.board_has i n c g)).take (d.prong_mul i))).trans (pad i)
  | bridge h g hu hl =>
    exact (d.board_bridge n (Ioo_subset_Icc_self hu) r c h g hl.le).mono fun i hi => hi.trans (pad i)
  | @root z x a b k hk low high' =>
    filter_upwards [((high r).const_div_atTop (|a-b| * k)).eventually_lt_const he] with i hi
    exact (play_pay (((d.board_has i n c high').add (d.board_has i n c low)).pay
      (d.prong_root i hk))).trans (add_le_add le_rfl (EReal.coe_le_coe hi.le))
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Fare -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Bill rules for fares -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [NormedField L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)
variable (r : d.Rep S) [Finite α] [Finite β]
  {a b c : Config S K α} {t w j : Extras S R L α}

lemma fare_tap_mono (c : Config S K α) (z p) :
    d.fare r c t ≤ d.fare r c (t + {.tap z p}) :=
  d.fare_le r fun n i => by
    rw [board_tap]
    exact play_mono (le_add_of_nonneg_right (d.stock_prong i).pos)

variable {z : Signal R L α} {u : R}

lemma fare_split_mono (c : Config S K α) (hu : u ∉ used t) (hz : u ∉ vars z) (s) :
    d.fare r c t ≤ d.fare r c (t + {.split u z s}) :=
  d.fare_le r fun n i => by
    rw [d.board_fresh i n c hu hz s]
    exact play_mono (le_add_of_nonneg_right (d.fold_nonneg i _ _))

lemma fare_sensor (c : Config S K α) {m : Sensor K α} (hm : 0 < m.size) (hu : u ∉ used t) :
    d.fare r (c + Config.sensor m) t =
      d.fare r c (t + {.split u (reading d.σ m) (fun _ => sensorSplit S hm)}) :=
  d.fare_eq r (.of_forall fun n i => by
    rw [d.board_fresh i n c hu (by simp [vars,reading,ofFun]),fold_sensor,board_sensor])

private lemma margin {x : ℕ → ℝ} {b e : ℝ} (h : AtMost x b) (he : b < e) :
    ∀ᶠ n in atTop, x n < e := by
  filter_upwards [h _ (half_pos (sub_pos.mpr he))] with _ hx
  linarith

variable (c : Config S K α) {F : Frame S} {A : ℕ → Book F.M}

lemma fare_tap {p : ℕ → Pair F.M}
    (h : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ HasBook t n z ((A n).map F.site))
    {v} (hb : AtMost (fun n => tapBill F (A n) (p n)) v) :
    d.fare r c (t + {.tap z (fun n => (p n).map F.site)}) ≤ d.fare r c t + v := by
  refine d.fare_charge r fun e he => ?_
  filter_upwards [h, margin hb he] with n hn hbill
  filter_upwards [(d.rise_limit r F hn.1).eventually_le_const hbill] with i hi
  rw [board_tap]
  exact (play_pay ((d.board_has_book i n c hn.2).pay
    (d.rise_pay i hn.1.low _))).trans (add_le_add le_rfl (EReal.coe_le_coe hi))

lemma fare_split (hu : u ∉ used t) (hz : u ∉ vars z) {s : ℕ → Split F.M}
    (h : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ HasBook t n z ((A n).map F.site))
    (hb : AtMost (fun n => splitBill F (A n) (s n)) 0) :
    d.fare r c (t + {.split u z (fun n => (s n).map F.site)}) = d.fare r c t := by
  refine le_antisymm (d.fare_charge_zero r fun e he => ?_) (d.fare_split_mono r c hu hz _)
  filter_upwards [h, margin hb he] with n hn hbill
  filter_upwards [(d.rise_split_limit r F hn.1).eventually_le_const hbill] with i hi
  rw [d.board_fresh i n c hu hz]
  exact (play_pay ((d.board_has_book i n c hn.2).pay
    (d.fold_pay i _ (fits_map hn.1.fits _) hn.1.low _))).trans (add_le_add le_rfl (EReal.coe_le_coe hi))

variable [Nonempty α]

lemma fare_free_tap (hd : d.Nominal) {p : ℕ → Pair S.Site}
    (h : ∀ᶠ n in atTop, Free c t n z (p n)) :
    d.fare r c (t + {.tap z p}) = d.fare r c t := by
  refine le_antisymm (d.fare_charge_zero r fun e he => ?_) (d.fare_tap_mono r c _ _)
  filter_upwards [h] with n hn
  simp_rw [board_tap]
  exact d.gratis n hd hn r he

open Config

omit [Nonempty α] in
lemma fare_raw_le (h : ∀ i, d.raw i a ≤ d.raw i b) :
    d.fare r a t ≤ d.fare r b t :=
  d.fare_le r fun _ i => play_mono (add_le_add (plant_le_plant (h i)) le_rfl)

lemma fare_bit (f : α → Bool) (b : Band) (x s : ℝ) (hs : 0 < s) :
    d.fare r (c + record (S.core (x+s)) f) t ≤
      d.fare r (c + Config.mask b (fun i => if f i then 1 else 0) x s) t +
        ↑(2*s * Real.log ((2*b.a+b.b)/(b.a+b.b))) := by
  let m : Sensor K α := ⟨b,(fun i => if f i then 1 else 0),x,s⟩
  rw [← loss_unit]
  refine d.fare_raw_pay r t (d.leakage_tendsto (z:=m) hs.le zero_le_two le_rfl r) (fun i => ?_)
  rw [map_add,map_add,raw_record,raw_sensor,add_assoc]
  exact add_le_add le_rfl (d.decode_bit i (z:=m) hs.le f rfl)

lemma fare_mask_zero (b f x) :
    d.fare r (c + Config.mask b f x 0) t = d.fare r (c + record (S.core x) f) t := by
  let m : Sensor K α := ⟨b,f,x,0⟩
  have hm : 0 ≤ m.size := le_rfl
  have e : m.plus = x := add_zero _
  change d.fare r (c + sensor m) t = _
  rw [← e]
  apply le_antisymm
  · apply d.fare_raw_le r
    intro i
    rw [map_add,map_add,raw_sensor,raw_record]
    exact add_le_add le_rfl (d.lens_le i hm)
  · suffices d.fare r (c + record (S.core m.plus) f) t ≤ d.fare r (c + sensor m) t + d.tollLoss m by
      simpa [show d.tollLoss m = 0 from loss_zero _]
    refine d.fare_raw_pay r t (d.spill_tendsto hm r) (fun i => ?_)
    rw [map_add,map_add,raw_record,raw_sensor,add_assoc]
    exact add_le_add le_rfl (d.decode_lens i hm)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Chipped -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Finite inner toll has a Chip engine -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [NormedField L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)

variable (r : d.Rep S)

def engine (hd : d.Nominal) (R : Type) : Engine S R d.σ where
  cost := d.fare r
  prod _ _ _ _ _ _ _ _ h _ _ := d.fare_prod r h
  pull _ _ _ _ _ e := d.fare_eq r (.of_forall fun _ _ => by rw [board_pull,play_link])
  mono _ _ _ h := d.fare_raw_le r fun i => by rw [map_add]; exact le_add_of_nonneg_right (d.raw_nn i h)
  mono_tap _ _ z p := d.fare_tap_mono r _ z p
  mono_split _ _ _ _ s hr hz := d.fare_split_mono r _ hr hz s
  free _ _ _ _ _ h := d.fare_eq r (.of_forall fun _ i => by rw [board,map_add (d.raw i),raw_record,(d.raw_hand i h).eq,board])
  convex ha _ _ _ hb _ _ _ _ hu h h' _ _ := d.fare_convex r hu ha hb h h'
  move _ _ _ _ _ h _ f := d.fare_raw_pay r _ ((r.good.step h).mul_const _) (fun i => d.raw_move i _ f _ _)
  copy _ _ F _ _ hs hr _ _ h := d.fare_raw_pay r _
    (((d.limit_width r F.apt (hs.mono hr)).sub (d.limit_width r F.apt hs)).mul_const _)
    (fun i => d.raw_copy i F.site hs hr h)
  mask_zero _ _ b := d.fare_mask_zero r _ b
  bit _ _ z := d.fare_bit r _ z
  sensor _ _ _ hm _ hr := d.fare_sensor r _ hm hr
  free_sensor _ _ _ hm _ h := d.fare_eq r (h.mono fun n hn i => by rw [d.board_free_sensor i n _ hm hn.1 hn.2])
  free_tap _ _ _ _ h := d.fare_free_tap r _ hd h
  tap _ _ _ _ _ _ h _ := d.fare_tap r _ h
  split _ _ _ _ hr hz _ _ _ h := d.fare_split r _ hr hz h

lemma engine_empty (hd : d.Nominal) (R : Type) [Finite α] [Nonempty α]
    {c : Config S K α} (hc : c.Valid) :
    (d.engine r hd R).cost c 0 = resolve (d.spot c) r := by
  refine tendsto_nhds_unique (d.tendsto_fare (R:=R) r c 0)
    ((EReal.tendsto_coe.mpr ((d.stable_spot hc r).comp (d.tendsto_snd_spin r))).congr ?_)
  intro
  rw [board_empty,play_plant]
  exact d.spot_coe hc _

/-- Any Config costs defined at the finite place by the inner toll
have Chip agreement. -/
theorem agree [NumberField K] (C : Config.Costs S K) {p} (v : FinEmb K p)
    (m : Mean ((fin v).Rep S))
    (h : ∀ {α} [Finite α] [Nonempty α] (c : Config S K α), c.Valid →
      C.cost (.fin ⟨p,v⟩) c = (fin v).toll m c) : Agree C v := by
  have hd : (fin v).Nominal := ⟨rfl,fun _ => rfl⟩
  intro R _
  exact ⟨_, (fun r => (fin v).engine r hd R), m,
    fun c hc => ⟨_, fun r => (fin v).engine_empty r hd R hc,
      ((fin v).stable_spot hc).bounded, h c hc⟩⟩
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Result -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Configurations priced from a PF formula -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace AeroCost

open PF
variable [NumberField K] (F : Formula S K) (σ : Arch K)
  [Finite α] [Nonempty α] {x y z : Config S K α}

def cost : Flavor K → Config S K α → ℝ
| .cold => cold F
| .fin v => hot F v
| .arch σ => warm F σ


lemma pair (v : Flavor K) {p q : S.Site} {d} (h : Scene.Step p q d) :
    cost F v (record p (@id α) + record q id) = d * Real.log (Nat.card α) := by
  cases v <;> simp only [cost,cold,hot]
  case' arch => rw [warm_plain F _ valid_id.record (by simp),cold]
  all_goals exact Inner.toll_pair _ _ h


lemma diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : Flavor K) (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost F v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α) := by
  have h : (∑ p ∈ s, record (K:=K) (a.site p) (@id α)).Valid := by
    obtain ⟨p,hp⟩ := hs
    rw [← Finset.add_sum_erase _ _ hp]
    exact valid_id.add (by simp)
  cases v <;> simp only [cost,cold,hot]
  case' arch => rw [warm_plain F _ h (by simp),cold]
  all_goals exact Inner.toll_diag _ _ _ hs

def costs : Config.Costs S K where
  cost := cost F
  nonneg v _ hx := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_nn _ _ hx
    all_goals exact Inner.toll_nonneg _ _ hx
  prod v _ _ hx hy := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_prod _ _ hx hy
    all_goals exact Inner.toll_prod _ _ hx hy
  pull v _ hx e := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_pull _ _ hx e
    all_goals exact Inner.toll_pull _ _ e _
  mono v _ _ hx hy := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_mono _ _ hx hy
    all_goals exact Inner.toll_mono _ _ hx hy
  free v _ hx _ _ _ h := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_free _ _ hx h
    all_goals exact Inner.toll_free _ _ h
  shift v _ hx c := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_shift _ _ hx c
    all_goals exact Inner.toll_shift _ _ hx c
  convex v _ _ _ hx hy _ ht hz := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_convex _ _ hx hy ht hz
    all_goals exact Inner.toll_convex _ ht _ hx hy hz
  move v _ _ _ _ h _ _ hx := by
    cases v <;> simp only [cost,cold,hot]
    case arch => exact warm_move _ _ h hx
    all_goals exact Inner.toll_move _ _ h hx
  pair v _ _ _ _ _ _ h := pair F v h
  diag v _ _ _ a _ hs := diag F v a hs
  copy hv _ hx a _ _ hs hr _ _ h := by
    cases hv <;> simp only [cost,cold,hot] <;> exact Inner.toll_copy _ _ a hx hs hr h
  held_sensor hv _ _ _ hz h := by
    cases hv <;> simp only [cost,cold,hot] <;> exact Inner.toll_held _ _ hz h
  mask_zero hv _ hx b f c := by
    cases hv <;> simp only [cost,cold,hot] <;> exact Inner.toll_mask_zero _ _ hx b f c
  fees := standard.fees
  scale hx _ ht := cold_scale F hx ht
  fin_le hx v := hot_le F v hx
  arch_le hx σ := warm_le F σ hx
  pf hx s := product_formula F hx s
  arch_held hx _ hz h _ _ hB hb := warm_held F _ hx hz h hB hb
  cert hd c _ hε := warm_cert F _ hd c hε


end AeroCost
end OAI.NumberTheory.RankCircuits.Aero

namespace OAI.NumberTheory.RankCircuits

/-- Export. -/
theorem Config.exists_costs {S : Scene} {K : Type} [Field K] [NumberField K]
    (F : PF.Formula S K) :
    ∃ C : Config.Costs S K, ∀ {p} (v : FinEmb K p), Chip.Agree C v :=
  ⟨Aero.AeroCost.costs F,
    fun {_} v => Aero.Inner.agree _ v (F.hot ⟨_,v⟩) (fun _ _ => rfl)⟩
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Lesson_Wings -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env}

variable {τ : E.Trace} {A B : Exact E.Ω} {F G : Type} {f : E.Ω → F} {g : E.Ω → G}

lemma H_congr (h : τ.Good A) (i : τ.Good B) (l : τ.Live A f)
    (u : τ.Knows A B) (v : τ.Knows B A) :
    τ.H A f = τ.H B f :=
  (i.H_frame h l u).antisymm (h.H_frame i (l.trans u) v)

/-- Foot with taps at zero on a set of extra roots. -/
abbrev wings (A : Exact E.Ω) (s) := A + rootsTest s 0
/-- Frame entropy after adjoining spectators. -/
abbrev Hw (τ : E.Trace) (A : Exact E.Ω) (s) (f : E.Ω → F) :=
  (τ.enlarge s).H (wings A s) f
abbrev Lw (τ : E.Trace) (A : Exact E.Ω) (s) (f : E.Ω → F) :=
  (τ.enlarge s).Live (wings A s) f

variable {s t : Finset E.Root}

lemma good_wings (h : τ.Good A) (d : Disjoint τ.roots s) :
    (τ.enlarge s).Good (wings A s) :=
  h.enlarge (good_roots ..) d

lemma left_Lw (l : τ.Live A f) : Lw τ A s f :=
  l.enlarge_left _ _

lemma Hw_subset (h : τ.Good A) (d : Disjoint τ.roots t)
    (e : s ⊆ t) (l : Lw τ A s f) :
    Hw τ A t f = Hw τ A s f := by
  let u := t \ s
  have su : s ∪ u = t := Finset.union_sdiff_of_subset e
  have sd : Disjoint s u := Finset.disjoint_sdiff
  unfold Hw wings
  rw [← su,enlarge_union,rootsTest_union sd,← add_assoc]
  refine (good_wings h (d.mono_right e)).H_left (good_roots ..) ?_ l
  rw [roots_enlarge,Finset.disjoint_union_left]
  exact ⟨d.mono_right Finset.sdiff_subset,sd⟩

/-- A clean start. -/
abbrev H₀ (s) (f : E.Ω → F) := (start s).H (rootsTest s 0) f
/-- Liveness at clean start. -/
abbrev L₀ (s) (f : E.Ω → F) := (start s).Live (rootsTest s 0) f

lemma right_Lw (l : L₀ s f) : Lw τ A s f :=
  l.enlarge_right _ _

lemma H₀_right (h : τ.Good A) (d : Disjoint τ.roots s) (l : L₀ s f) :
    Hw τ A s f = H₀ s f :=
  h.H_right (good_roots ..) d l

lemma H₀_splice (h : τ.Good A) (d : Disjoint τ.roots s)
    (l : τ.Live A f) (m : L₀ s g) :
    Hw τ A s (fun u => (f u,g u)) = τ.H A f + H₀ s g :=
  H_pair_eq h (good_roots ..) d l m

lemma H₀_subset (e : s ⊆ t) (l : L₀ s f) :
    H₀ t f = H₀ s f := by
  let u := t \ s
  have su : s ∪ u = t := Finset.union_sdiff_of_subset e
  have sd : Disjoint s u := Finset.disjoint_sdiff
  unfold H₀
  rw [← su,rootsTest_union sd,← start_enlarge]
  exact (good_roots ..).H_left (good_roots ..) sd l

lemma H₀_pair (d : Disjoint s t) (l : L₀ s f) (m : L₀ t g) :
    H₀ (s ∪ t) (fun u => (f u,g u)) = H₀ s f + H₀ t g := by
  unfold H₀
  rw [rootsTest_union d,← start_enlarge]
  exact H₀_splice (good_roots ..) d l m

lemma L₀_iff : L₀ s f ↔ On s f :=
  ⟨fun h => h.on (good_roots ..).based,fun h => (start s).live_on h _⟩

lemma L₀_sub (e : s ⊆ t) (l : L₀ s f) : L₀ t f :=
  L₀_iff.mpr ((L₀_iff.mp l).mono e)

lemma H₀_right_sub (h : τ.Good A) (d : Disjoint τ.roots t)
    (e : s ⊆ t) (l : L₀ s f) :
    Hw τ A t f = H₀ s f :=
  (H₀_right h d (L₀_sub e l)).trans (H₀_subset e l)

variable {I : Type} {X : I → Type} {x : ∀ i, Station E.C (X i)} (w : E.Batch x)

lemma H₀_batch [Finite I] (l : L₀ w.roots f) :
    H₀ w.roots f = (start w.roots).H (tap w.sym) f :=
  H_congr (good_roots ..) (w.good _) l (.le (w.to_roots _)) (.le (w.from_roots _))

lemma Hw_batch [Finite I] (h : τ.Good A) (d : Disjoint τ.roots w.roots)
    (l : Lw τ A w.roots f) :
    Hw τ A w.roots f = (τ.enlarge w.roots).H (A + tap w.sym) f :=
  H_congr (good_wings h d) (h.enlarge (w.good _) d) l
    (.le (add_le_add le_rfl (w.to_roots _))) (.le (add_le_add le_rfl (w.from_roots _)))

lemma L₀_batch [Finite I] : L₀ w.roots w.sym :=
  L₀_iff.mpr w.on_roots

lemma H₀_batch_rate [Fintype I] :
    H₀ w.roots w.sym = ∑ i, E.rate (x i) := by
  refine ((good_roots ..).read (L₀_batch w) 1).p_congr
    (Test.both ?_ (w.from_roots _)) ((w.to_roots _).trans Test.snd_le) |>.trans ?_
  · rw [rootsTest_stamp]
    exact (w.to_roots _).trans ((Test.exact_mono zero_le_one).trans (w.from_roots _))
  · rw [← w.sum_rate]
    simpa using price_roots w.roots 1 none

variable {y : Station E.C G} (z : E.Seat y)

lemma L₀_mem (m : z.root ∈ s) : L₀ s z.sym :=
  L₀_iff.mpr (z.support m)

lemma L₀_one : L₀ {z.root} z.sym := L₀_mem z (by simp)

lemma H₀_seat (l : L₀ {z.root} f) :
    H₀ {z.root} f = (start {z.root}).H (tap z.sym) f :=
  H_congr (good_roots ..) (z.good _) l
    (.le (by rw [rootsTest_singleton]; exact z.to_root _))
    (.le (by rw [rootsTest_singleton]; exact z.from_root _))

lemma H₀_one : H₀ {z.root} z.sym = E.rate y :=
  (H₀_seat z (L₀_one z)).trans (H_self z)

lemma H₀_mem (m : z.root ∈ s) : H₀ s z.sym = E.rate y :=
  (H₀_subset (Finset.singleton_subset_iff.mpr m) (L₀_one z)).trans (H₀_one z)

lemma Hw_mem (h : τ.Good A) (d : Disjoint τ.roots s) (m : z.root ∈ s) :
    Hw τ A s z.sym = E.rate y :=
  (H₀_right h d (L₀_mem z m)).trans (H₀_mem z m)

lemma H_symm (h : τ.Good A) (l : τ.Live A f) (m : τ.Live A g) :
    τ.H A (fun u => (f u,g u)) = τ.H A (fun u => (g u,f u)) :=
  (h.H_mono (m.pair l) fun _ _ e => congrArg Prod.swap e).antisymm
    (h.H_mono (l.pair m) fun _ _ e => congrArg Prod.swap e)

/-- A past-depth rebate certifies entropy still available. -/
lemma rebate (h : τ.Good (tap f + A)) (eq : A.stamp 0 = A) :
    0 ≤ τ.p (tap f (-1) + A) + τ.H (tap f + A) f := by
  have i : τ.Knows (tap f (-1) + A) (tap f + A) :=
    .blind (by simp [tap])
  have j := h.transfer i (.blind (by simp [tap]))
  have b := j.bid.extend (by rwa [Test.solid_plain]) h (.le Test.fst_le) Test.fst_le 0 (by norm_num)
  have e := (b.down (Test.both Test.snd_le (Test.snd_le.trans Test.fst_le))).cold h
  have z : τ.p (tap f + A) = 0 := by simpa [tap,eq] using h.zero
  rw [z] at e
  simpa using e
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Lesson_DPI -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

/-! Following OAI.NumberTheory.RankCircuits/Flow/DPI. -/

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env}

variable {A B : Type} {s t : Finset E.Root}

/-- Signal covering root symbols at a clean start. -/
structure Over (s : Finset E.Root) (x : E.Ω → A) : Prop where
  live : L₀ s x
  covers (d) : rootsTest s d ≤ tap x d

namespace Over
variable {x : E.Ω → A} (h : Over s x)
include h

lemma map {z : E.Ω → B}
    (l : ∀ u v, x u = x v → z u = z v) (m : ∀ u v, z u = z v → x u = x v) :
    Over s z :=
  ⟨Live.of h.live l, fun d => (h.covers d).trans
    (Test.exact_le.mpr fun _ _ e => m _ _ (e.eq le_rfl))⟩

lemma pair {z : E.Ω → B} (i : Over t z) (d : Disjoint s t) :
    Over (s ∪ t) (fun u => (x u,z u)) :=
  ⟨Live.pair (L₀_sub Finset.subset_union_left h.live)
      (L₀_sub Finset.subset_union_right i.live), by
    intro b
    rw [rootsTest_union d]
    exact (add_le_add (h.covers _) (i.covers _)).trans (tap_pair_lo _)⟩

lemma good (d) : (start s).Good (tap x d) :=
  (good_roots s 0).transfer (Live.tap h.live _) (.blind (by simpa [tap] using h.covers 0))

lemma price (d) : (start s).p (tap x d) = d * ∑ r ∈ s, r.e := by
  have e : (start s).p (rootsTest s d) = d * ∑ r ∈ s, r.e := by simpa using price_roots s d none
  rw [← e]
  have m := (h.live.at_depth d)
  rw [rootsTest_stamp] at m
  exact (((good_roots ..).bid.free m le_rfl).down Test.snd_le |>.cold (h.good d)).antisymm
    (((h.good d).bid.down (h.covers _)).cold (good_roots ..))

lemma entropy : H₀ s x = ∑ r ∈ s, r.e :=
  ((good_roots ..).read h.live 1).p_congr
    (Test.both (by rw [rootsTest_stamp]; exact (h.covers _).trans (Test.exact_mono zero_le_one)) le_rfl)
    Test.snd_le |>.trans (by rw [h.price,one_mul])

lemma good_past (f : A → B) : (start s).Good (tap x (-1) + tap (f ∘ x)) :=
  (h.good _).tap (Live.map (Knows.blind (by simp [tap])) f) _

lemma past (f : A → B) :
    (start s).p (tap x (-1) + tap (f ∘ x)) ≤ -H₀ s x + H₀ s (f ∘ x) := by
  have b := (h.good (-1)).bid.extend
    (by rw [Test.solid_plain]; exact Live.tap h.live _) (good_roots ..)
    (Live.map h.live f)
    (a := -1) (Test.exact_le.mpr fun _ _ e => congrArg f (e.eq le_rfl)) 0 (by norm_num)
  have c := b.cold (h.good_past _)
  rw [h.entropy]
  simpa [h.price] using c

lemma past_bid {C : Type} {y : E.Ω → C} (l : L₀ t y)
    (d : Disjoint s t) (f : A → B) :
    (start (s ∪ t)).Bid none
      (tap x (-1) + tap (f ∘ x) + rootsTest t 0 + tap y)
      (-H₀ s x + H₀ s (f ∘ x)) := by
  rw [← start_enlarge]
  have g := h.good_past f
  have b := (g.enlarge (good_roots _ 0) d).bid
  rw [g.enlarge_p (good_roots ..) d] at b
  have z := (good_roots t 0).zero
  rw [rootsTest_stamp] at z
  rw [z,add_zero] at b
  have m := l.at_depth 0
  rw [rootsTest_stamp] at m
  exact (b.mono (h.past f)).free (m.persist (extends_right ..)) Test.snd_le

/-- Perturb such a signal from disjoint roots. Additive post-processing
does not increase the entropy gain. -/
lemma dpi [AddCommGroup A] [AddCommGroup B] {y : E.Ω → A} (l : L₀ t y)
    (d : Disjoint s t) (f : A →+ B) :
    H₀ (s ∪ t) (f ∘ (x+y)) ≤ H₀ (s ∪ t) (x+y) - H₀ s x + H₀ s (f ∘ x) := by
  have i := L₀_sub (t := s ∪ t) Finset.subset_union_right l
  have j : L₀ (s ∪ t) (x+y) :=
    Live.map₂ (L₀_sub Finset.subset_union_left h.live) i (·+·)
  have b := ((good_roots ..).H_bid j).free (i.at_depth 0) Test.fst_le
  rw [rootsTest_stamp] at b
  nth_rw 1 [rootsTest_union d] at b
  have c := b.stitch (v := none) (h.past_bid l d f)
    (T := tap (f ∘ (x+y)) 1 + tap (x+y) + rootsTest t 0 + tap y) (by
      refine Test.Stitch.add (.add (.add ?_ ?_) ?_) ?_
      · refine .tap 1 0 ?_ ?_ (by norm_num)
        · exact Test.exact_le.mpr fun _ _ e => congrArg f (e.eq (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
        · refine Test.exact_le.mpr fun _ _ e => ?_
          simp only [Function.comp_apply, Pi.add_apply, map_add]
          exact congrArg₂ (·+·) (e.eq (f := f ∘ x) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)))
            (congrArg f (e.eq Test.snd_le))
      · exact .tap 1 (-1) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (Test.tap_add (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by apply Test.subtap (e := 0) <;> first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | norm_num)) (by norm_num)
      · exact .retain_plain (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by rw [rootsTest_stamp]; (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
      · exact .tap 0 0 (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by norm_num))

  rw [sub_eq_add_neg,add_assoc]
  refine (c.down ?_).boundH (good_roots ..) (Live.map j f)
  rw [rootsTest_stamp,rootsTest_union d]
  exact Test.both (Test.both ((h.covers 0).trans (Test.tap_of_add y (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both)) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))))
    (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))) (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))
end Over
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Bridge_Roster -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env}

variable {c d : Ctx E.flow} (x : E.Roster c) (y : E.Roster d)

def pairRoster (h : Disjoint x.roots y.roots) : E.Roster (c.prod d) where
  seat
    | .inl i => x.seat i
    | .inr j => y.seat j
  inj := by
    have n i j : x.root i ≠ y.root j := Finset.disjoint_iff_ne.mp h _ (x.mem i) _ (y.mem j)
    rintro (i|j) (k|l) e
    · exact congrArg Sum.inl (x.inj e)
    · exact (n i l e).elim
    · exact (n k j e.symm).elim
    · exact congrArg Sum.inr (y.inj e)

lemma pairRoster_roots (h) : (pairRoster x y h).roots = x.roots ∪ y.roots := by
  ext
  rw [Finset.mem_union, Batch.mem_iff, Batch.mem_iff, Batch.mem_iff, Sum.exists]
  rfl

lemma pairRoster_vec (h) : (pairRoster x y h).vec = fun u => (x.vec u,y.vec u) := rfl

lemma from_roots (t) : tap x.vec t ≤ rootsTest x.roots t :=
  le_trans (Test.exact_le.mpr fun _ _ e => congrArg c.symbols.symm (e.eq le_rfl))
    (x.from_roots t)

lemma L₀_vec : L₀ x.roots x.vec := L₀_iff.mpr x.on_vec

variable {B : Type} {f : E.Ω → B} {τ : E.Trace} {A : Exact E.Ω}

lemma Hw_vec (g : τ.Good A) (d : Disjoint τ.roots x.roots)
    (l : Lw τ A x.roots f) :
    Hw τ A x.roots f = (τ.enlarge x.roots).H (A + tap x.vec) f :=
  H_congr (good_wings g d) (g.enlarge (x.good_vec _) d) l
    (.le (add_le_add le_rfl (x.feed_vec _))) (.le (add_le_add le_rfl (from_roots x _)))

lemma H₀_vec (l : L₀ x.roots f) :
    H₀ x.roots f = (start x.roots).H (tap x.vec) f :=
  H_congr (good_roots ..) (x.good_vec _) l
    (.le (x.feed_vec _)) (.le (from_roots x _))
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Bridge_Display -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env}

variable {A B : Type}

/-- Display an ordinary deck among given fresh roots. -/
def Display (s : Finset E.Root) (f : E.Ω → A) (a : Deck E.flow A) : Prop :=
  ∃ (c : Ctx E.flow) (x : E.Roster c) (p : c.Ω → A),
    s = x.roots ∧ f = p ∘ x.vec ∧ a = Deck.mk c 0 p

local instance {K : Type} [Field K] [NumberField K] {S : OAI.NumberTheory.RankCircuits.Scene}
    {C : OAI.NumberTheory.RankCircuits.Config.Costs S K} (k : Kit C) :
    OAI.NumberTheory.RankCircuits.Flow.Laws k.flow := Kit.flow_laws k
namespace Display
variable {s t : Finset E.Root} {f : E.Ω → A} {g : E.Ω → B}
  {a : Deck E.flow A} {b : Deck E.flow B}

lemma live (h : Display s f a) : L₀ s f := by
  rcases h with ⟨_,x,p,rfl,rfl,rfl⟩
  exact (L₀_vec x).map p

lemma H (h : Display s f a) : H₀ s f = a.ent * (E.D / E.Z) := by
  have l := h.live
  rcases h with ⟨_,x,p,rfl,rfl,rfl⟩
  rw [Deck.ent_mk]
  exact (H₀_vec x l).trans (x.H_start p)

lemma pair (h : Display s f a) (i : Display t g b) (d : Disjoint s t) :
    Display (s ∪ t) (fun u => (f u,g u)) (a.prod b) := by
  rcases h with ⟨_,x,p,rfl,rfl,rfl⟩
  rcases i with ⟨_,y,q,rfl,rfl,rfl⟩
  refine ⟨_,pairRoster x y d,Prod.map p q,(pairRoster_roots ..).symm,rfl,?_⟩
  simp [Deck.prod_mk]
  rfl

lemma push (h : Display s f a) (p : A → B) :
    Display s (p ∘ f) (a.push p) := by
  rcases h with ⟨_,x,q,rfl,rfl,rfl⟩
  exact ⟨_,x,p ∘ q,rfl,rfl,rfl⟩

lemma packet (p : Packet E.flow A) (x : E.Seat (Kit.st p.desk.2)) :
    Display {x.root} (p.signal ∘ x.sym) p.deck :=
  ⟨_,x.roster,p.signal,x.roots_roster.symm,rfl,rfl⟩
end Display
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Bridge_Share -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env}

local instance {K : Type} [Field K] [NumberField K] {S : OAI.NumberTheory.RankCircuits.Scene}
    {C : OAI.NumberTheory.RankCircuits.Config.Costs S K} (k : Kit C) :
    OAI.NumberTheory.RankCircuits.Flow.Laws k.flow := Kit.flow_laws k

variable {A : Type}

/-- A packet cashing a signal. -/
def Share (τ : E.Trace) (X : Exact E.Ω) (f : E.Ω → A) (p : Packet E.flow A) : Prop :=
  ∃ z, τ.Coin X z (Kit.st p.desk.2) ∧ f = p.signal ∘ z

variable {τ : E.Trace} {X : Exact E.Ω} {f : E.Ω → A}
  {p : Packet E.flow A}

namespace Share
variable (h : Share τ X f p)
include h

lemma ht (s : Finset E.Place) :
    E.ht (Kit.st p.desk.2) + wt E.K * (∑ v ∈ s, τ.earned v) ≤ ∑ r ∈ τ.roots, r.ht :=
  h.choose_spec.1.height s

lemma rate : E.rate (Kit.st p.desk.2) = τ.H X f := by
  rcases h with ⟨_,c,rfl⟩
  refine c.rate.trans (le_antisymm ?_ ?_)
  · exact c.frame.H_mono (c.live.map p.signal) fun _ _ e => p.inj e
  · exact c.frame.H_mono c.live fun _ _ => congrArg p.signal

lemma rank (T : Exact A) :
    p.deck.rank none (T.dil E.D) / E.Z ≤ τ.p (X.stamp 0 + T.pull f) := by
  rcases h with ⟨_,c,rfl⟩
  rw [Packet.deck,Deck.rank_mk]
  have l := c.Q_le (T.pull p.signal)
  rw [Test.pull_dil,Test.pull_pull] at l
  exact l

lemma joint {s} {B F : Type} {g : E.Ω → B} {b : Deck E.flow B}
    (x : Display s g b) (d : Disjoint τ.roots s) (k : A × B → F) :
    ((p.deck.prod b).push k).ent * (E.D / E.Z) ≤
      Hw τ X s (fun u => k (f u,g u)) := by
  rcases h with ⟨z,c,rfl⟩
  rcases x with ⟨_,r,q,rfl,rfl,rfl⟩
  simp only [Function.comp_apply]
  rw [Hw_vec r c.frame d ((left_Lw c.live).map₂ (right_Lw (L₀_vec r))
    (fun u v => k (p.signal u,q v)))]
  rw [Packet.deck,Deck.prod_mk,Deck.push_mk,Deck.ent_mk]
  exact c.H_ctx r d (fun z => k (p.signal z.1,q z.2))

end Share

abbrev rangePacket (x : Station E.C (Set.range f)) : Packet E.flow A :=
  ⟨E.bundle x,Subtype.val,Subtype.val_injective⟩

lemma rangePacket_share (x : Station E.C (Set.range f))
    (c : τ.Coin X (wrap f) x) :
    Share τ X f (rangePacket x) := ⟨_,c,rfl⟩
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Lesson_Triangle -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Flow
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env}

variable {A : Type} [AddCommGroup A] {s t : Finset E.Root}
  {x y z : E.Ω → A}

lemma Over.triangle (h : Over s z) (d : Disjoint s t) (l : L₀ t x) (m : L₀ t y) :
    H₀ t (x+y) ≤ H₀ (s ∪ t) (z+x) + H₀ (s ∪ t) (z+ -y) - H₀ s z := by
  have p : Over s (fun u => (z u,z u)) :=
    h.map (fun _ _ => congrArg (fun a => (a,a))) (fun _ _ => congrArg Prod.fst)
  let f := AddMonoidHom.fst A A - AddMonoidHom.snd A A
  have n : L₀ t (-y) := Live.map m (- ·)
  have j := p.dpi (Live.pair l n) d f
  change H₀ _ ((z+x) - (z+ -y)) ≤
    H₀ _ (fun u => ((z+x) u,(z+ -y) u)) - _ + H₀ _ (z-z) at j
  have e : H₀ s (z-z) = 0 := by
    rw [sub_self]; exact (good_roots ..).H_zero fun _ _ => rfl
  have xy : L₀ t (x+y) := Live.map₂ l m (·+·)
  rw [e,add_zero,show (z+x) - (z+ -y) = x+y by abel,
    H₀_subset Finset.subset_union_right xy, p.entropy,← h.entropy] at j
  exact j.trans (sub_le_sub ((good_roots ..).H_pair
    (Live.map₂ (L₀_sub Finset.subset_union_left h.live) (L₀_sub Finset.subset_union_right l) (·+·))
    (Live.map₂ (L₀_sub (by simp) h.live) (L₀_sub (by simp) n) _)) le_rfl)
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Lesson_Bounce -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env} {τ : E.Trace} {A B : Exact E.Ω}
variable {F G : Type} {f : E.Ω → F} {g : E.Ω → G}

lemma H_bounce {W : Type} {fuel : Station E.C W} {w : E.Seat fuel} {err : ℝ}
    (b : Bounce w f g 0 0 err)
    (n : w.root ∉ τ.roots)
    (h : τ.Good A) (l : τ.Live A f)
    (m : (τ.enlarge {w.root}).Live (A + tap w.sym) g) :
    τ.H A f ≤ (τ.enlarge {w.root}).H (A + tap w.sym) g + err := by
  have i := b τ n _ (h.read l 0)
  have j := w.add_good h n 0
  have lf := l.enlarge_left {w.root} (tap w.sym)
  have k := (j.H_bid m).free (lf.at_depth 0) Test.fst_le
  have t := (j.read lf 0).add ((m.tap 1).trans
    (Knows.stamp_r.mpr .refl |>.up Test.fst_le))
  have k' := (k.down (by (repeat' first | solve_by_elim (maxDepth := 12) only [le_refl,Test.subright,Test.subleft] | apply Test.both))).cold t
  rw [Test.add_stamp,show (tap w.sym).stamp 0 = tap w.sym from rfl, add_right_comm _ (tap w.sym)] at k'
  rw [add_zero,zero_mul,add_zero] at i
  exact i.trans (add_le_add k' le_rfl)
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Arrow_Lyric -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open Gems

variable {g : Grid}

abbrev Duo (S : Shape g) := S.prod S

abbrev aln (S : Shape g) (M : Type) (_ : M) := (Duo S).Label

/-- Report: four syndromes, plus two answer ports. -/
abbrev Report (S : Shape g) := (Duo (Duo S)).prod (Duo S)

/-- Lyric coefficients. -/
structure Lyric (S : Shape g) where
  ua : (Duo S).Hom S := 0
  ub : (Duo S).Hom S := 0
  uc : (Duo S).Hom S := 0
  ac : S.Hom S := 0
  x : (Duo S).Hom (Duo S) := 0
  a : S.Hom (Duo S) := 0
  b : S.Hom (Duo S) := 0
  c : S.Hom (Duo S) := 0
  d : S.Hom (Duo S) := 0

namespace Lyric

inductive Col | x | y | a | b | c | d
deriving DecidableEq

instance : Fintype Col :=
  ⟨{.x, .y, .a, .b, .c, .d}, by intro column; cases column <;> simp⟩

abbrev Col.tuple {A : Type*} (x y a b c d : A) : Col → A
  | .x => x
  | .y => y
  | .a => a
  | .b => b
  | .c => c
  | .d => d

abbrev Read (S : Shape g) := Shape.pi fun _ : Col => Duo S

abbrev fst {S : Shape g} : (Duo S).Hom S := .fst _ _ _
abbrev snd {S : Shape g} : (Duo S).Hom S := .snd _ _ _
abbrev inl {S : Shape g} : S.Hom (Duo S) := .inl _ _ _
abbrev inr {S : Shape g} : S.Hom (Duo S) := .inr _ _ _

variable {S : Shape g} {M : Type}

/-- Charge by reading this report vector, layerwise. -/
def matrix (L : Lyric S) : (Read S).Hom (Report S) :=
  let p : Col → (Read S).Hom (Duo S) := LinearMap.proj
  let sa := fst.comp (p .a) - L.ua.comp (p .x)
  let sb := fst.comp (p .b) - L.ub.comp (p .x)
  let y g := snd.comp (p g)
  let sc := fst.comp (p .c) - (L.uc.comp (p .x) + L.ac.comp (y .a))
  let sd := fst.comp (p .d) - y .b
  ((sa.prod sb).prod (sc.prod sd)).prod <| p .y +
    (L.x.comp (p .x) + L.a.comp (y .a) + L.b.comp (y .b)
    + L.c.comp (y .c) + L.d.comp (y .d))

theorem matrix_def (L : Lyric S) (v : Col → (Duo S).Sig) :
    L.matrix v =
    (( ((v .a).1 - L.ua (v .x), (v .b).1 - L.ub (v .x)),
       ((v .c).1 - (L.uc (v .x) + L.ac (v .a).2), (v .d).1 - (v .b).2) ),
      v .y + (L.x (v .x) + L.a (v .a).2 + L.b (v .b).2 + L.c (v .c).2 + L.d (v .d).2)) := rfl

abbrev ctx (S : Shape g) (m : Col → M) : Ctx (aln S M) where
  I := Col
  slot := m
  Ω := (Read S).Label
  symbols := {
    toFun v i r := v r i
    invFun v r i := v i r
    left_inv _ := rfl
    right_inv _ := rfl
  }

variable {K : Clock}

def ent (L : Lyric S) (p : Db (aln S M) K) (m : Col → M) : ℝ :=
  p.ent (ctx S m) (L.matrix.compLeft g.Rep)

/-- Error measured here in register length units. -/
def Echo (L : Lyric S) (p : Db (aln S M) K) (err : ℝ)
    (X Y A B C D : M) : Prop :=
  L.ent p (Col.tuple X Y A B C D) ≤ 4*S.vol + p.rate Y + err

/-- Response (a X₀, b X₁). -/
def mask (S : Shape g) : Lyric S :=
  { ua := fst, ub := snd, a := inl, b := inr }

/-- Direct linear response. -/
def direct (s : (Duo S).Hom (Duo S)) : Lyric S := { x := s }

/-- Response (0, a X₀ + b X₀ - c X₀). -/
def add (S : Shape g) : Lyric S :=
  { ua := fst, ub := fst, uc := fst, a := inr, b := inr, c := -inr }

/-- Response (0, s a X₀ - b t X₀). -/
def slide (s t : S.Hom S) : Lyric S :=
  { ua := fst, ub := t.comp fst, a := inr.comp s, b := -inr }

/-- Response (0, c a X₀ - d b X₀). -/
def square (S : Shape g) : Lyric S :=
  { ua := fst, ub := fst, ac := LinearMap.id, c := inr, d := -inr }

end Lyric
open Lyric

variable {S : Shape g} {M : Type} {K : Clock}

/-- Unary reading. -/
def face (p : Db (aln S M) K) (m : M) {T : Shape g}
    (s : (Duo S).Hom T) : ℝ :=
  p.ent (.single _ m) (s.compLeft g.Rep)

/-- Projection on first input certifies the graph property. -/
def IsGraph (p : Db (aln S M) K) (err : ℝ) (A : M) : Prop :=
  p.rate A ≤ S.vol + err ∧ S.vol ≤ face p A fst + err

/-- Lower bound for map rank. -/
def Active (p : Db (aln S M) K) (err : ℝ) (A : M) : Prop :=
  S.vol ≤ face p A snd + err

/-- a,b carry X into Y. -/
def Keeps (p : Db (aln S M) K) (err : ℝ) (X Y A B : M) : Prop :=
  (mask S).Echo p err X Y A B A A

/-- a + b = c. -/
def Adds (p : Db (aln S M) K) (err : ℝ) (A B C : M) : Prop :=
  (Lyric.add S).Echo p err A A A B C A

/-- s a = b t. Includes multiplying either side and commuting actions.
With s=id, t=0 tests missing path (a=0). -/
def Slides (p : Db (aln S M) K) (err : ℝ) (s t : S.Hom S) (A B : M) : Prop :=
  (slide s t).Echo p err A A A B A A

/-- c a = d b. -/
def Squares (p : Db (aln S M) K) (err : ℝ) (A B C D : M) : Prop :=
  (square S).Echo p err A A A B C D

end OAI.NumberTheory.EllipticRank.Arrow
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Path -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

/-- Signal supported on one side. -/
def Half [Zero A] (f : Face ι) (x : E.Ω → A) : Prop :=
  x = 0 ∨ ∃ k, Typed k x ∧ k.carrier ⊆ side f

variable [AddCommGroup A] [AddCommGroup B]
    {x y z : E.Ω → A} {f : Face ι}
    {b : Realm E} {p : Temp ι}

namespace Half

lemma add (h : Half f x) (j : Half f y) : Half f (x+y) := by
  rcases h with rfl|⟨k,h,m⟩
  · simpa
  rcases j with rfl|⟨l,j,n⟩
  · rw [add_zero]; exact .inr ⟨_,h,m⟩
  exact .inr ⟨hull k l,(h.mono (hull_left ..)).add (j.mono (hull_right ..)),
    hull_side m n⟩

lemma neg (h : Half f x) : Half f (-x) := by
  rcases h with rfl|⟨k,h,m⟩
  · exact .inl (neg_zero)
  exact .inr ⟨_,h.neg,m⟩

lemma map (h : Half f x) (g : A →+ B) : Half f (fun u => g (x u)) := by
  rcases h with rfl|⟨k,h,m⟩
  · exact .inl (funext fun _ => map_zero g)
  exact .inr ⟨_,h.map g,m⟩

end Half

/-- Characterization of one binary angular projection by support.
Retained sum agrees with input minus discarded term. -/
def Piece (f : Face ι) (x y : E.Ω → A) : Prop :=
  Half f y ∧ ∃ z, Half (-f) z ∧ (f = 0 → z = 0) ∧ Agree x (y+z)

namespace Piece

lemma low (h : Half f x) : Piece f x x :=
  ⟨h,0,.inl rfl,fun _ => rfl, by simp⟩

lemma high (h : Half (-f) x) (ne : f ≠ 0) : Piece f x 0 :=
  ⟨.inl rfl,x,h,fun e => (ne e).elim, by simp⟩

lemma add {w : E.Ω → A} (h : Piece f x y) (j : Piece f z w) :
    Piece f (x+z) (y+w) := by
  obtain ⟨hy,u,hu,du,au⟩ := h
  obtain ⟨hw,v,hv,dv,av⟩ := j
  exact ⟨hy.add hw,u+v,hu.add hv,fun e => by rw [du e,dv e,add_zero],
    (au.add av).trans (.of_eq (add_add_add_comm ..))⟩

lemma neg (h : Piece f x y) : Piece f (-x) (-y) := by
  obtain ⟨hy,u,hu,du,au⟩ := h
  exact ⟨hy.neg,-u,hu.neg,fun e => by rw [du e,neg_zero],
    au.neg.trans (.of_eq (neg_add ..))⟩

lemma map (h : Piece f x y) (g : A →+ B) : Piece f (fun u => g (x u)) (fun u => g (y u)) := by
  obtain ⟨hy,u,hu,du,au⟩ := h
  exact ⟨hy.map g,_,hu.map g,fun e => by rw [du e]; exact funext fun _ => map_zero g,
    (au.map g).trans (.of_eq (funext fun _ => map_add g _ _))⟩

lemma holds (h : Piece f x y) (j : b.Holds x p) : b.Holds y p := by
  obtain ⟨hy,z,hz,t,a⟩ := h
  have m := a.holds j
  by_cases e : f = 0
  · simpa [t e] using m
  rcases hy with rfl|⟨k,hy,hk⟩
  · exact .zero
  rcases hz with rfl|⟨l,hz,hl⟩
  · simpa using m
  exact b.pivot f e hy hz (fun _ s => hk s)
    (fun _ s => by simpa [side] using hl s) m

end Piece

/-- Path taking low side at each cut. -/
def Path : List (Face ι) → (E.Ω → A) → (E.Ω → A) → Prop
  | [], x, y => Agree x y
  | f :: t, x, y => ∃ z, Piece f x z ∧ Path t z y

namespace Path
variable {t : List (Face ι)}

lemma holds (h : Path t x y) (j : b.Holds x p) : b.Holds y p := by
  induction t generalizing x with
  | nil => exact Agree.holds h j
  | cons _ _ ih =>
    obtain ⟨_,a,h⟩ := h
    exact ih h (a.holds j)

lemma add {w : E.Ω → A} (h : Path t x y) (j : Path t z w) :
    Path t (x+z) (y+w) := by
  induction t generalizing x z with
  | nil => exact Agree.add h j
  | cons _ _ ih =>
    obtain ⟨_,a,h⟩ := h
    obtain ⟨_,b,j⟩ := j
    exact ⟨_,a.add b,ih h j⟩

lemma neg (h : Path t x y) : Path t (-x) (-y) := by
  induction t generalizing x with
  | nil => exact Agree.neg h
  | cons _ _ ih =>
    obtain ⟨_,a,h⟩ := h
    exact ⟨_,a.neg,ih h⟩

lemma agree {w : E.Ω → A} (h : Path t x y) (j : Path t z w) (e : Agree x z) :
    Agree y w := by
  intro b p
  have n := e b p
  rw [sub_eq_add_neg] at n ⊢
  exact (h.add j.neg).holds n

lemma map (h : Path t x y) (g : A →+ B) : Path t (fun u => g (x u)) (fun u => g (y u)) := by
  induction t generalizing x with
  | nil => exact Agree.map h g
  | cons _ _ ih =>
    obtain ⟨_,a,h⟩ := h
    exact ⟨_,a.map g,ih h⟩

lemma low (h : ∀ f ∈ t, Half f x) : Path t x x := by
  induction t with
  | nil => exact Agree.refl x
  | cons f _ ih =>
    exact ⟨x,.low (h f List.mem_cons_self),ih fun _ m => h _ (List.mem_cons_of_mem _ m)⟩

end Path
end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Pads -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof

section Fresh
variable {S : Scene} {K : Type} [Field K] [NumberField K]
    (C : Config.Costs S K) (a : Chart S ι) (k : Sector ι)
    (A : Type) [Finite A] [Nonempty A]

lemma fresh_hue :
    Hue a (sectorStation C a k A) k id :=
  Hue.of_faces fun _ m =>
    (Aperture.stock A (frame a) C _ k.zero_notMem_normals).promote_ray
      (Aperture.free _ _ _ _ k.zero_notMem_normals (Finset.mem_image_of_mem (dual ι) m))

lemma fresh_e :
    (sectorStation C a k A).reel.e = k.mass * Real.log (Nat.card A) := by
  rw [← weight_eq_mass a]
  exact (Aperture.stock A (frame a) C _ k.zero_notMem_normals).promote_e.trans
    (Aperture.entropy _ _ _ _ k.zero_notMem_normals)

lemma fresh_ht :
    (sectorStation C a k A).ready.ht = 0 :=
  Aperture.height A (frame a) C _ k.zero_notMem_normals

end Fresh

section Pads

variable (E : Studio ι) (j : Studio.Kind ι)

lemma pad_l : Hue E.a (E.lex.pad j) j.l Prod.fst :=
  (hue_fst E.a (sectorStation E.C E.a j.l (ZMod j.m)) (sectorStation E.C E.a j.r (ZMod j.m)) id).mpr (fresh_hue _ _ _ _)

lemma pad_r : Hue E.a (E.lex.pad j) j.r Prod.snd :=
  (hue_snd E.a (sectorStation E.C E.a j.l (ZMod j.m)) (sectorStation E.C E.a j.r (ZMod j.m)) id).mpr (fresh_hue _ _ _ _)

lemma pad_ht : (E.lex.pad j).ready.ht = 0 := by
  apply le_antisymm _ (E.lex.pad j).ready.ht_nonneg
  apply (((sectorStation E.C E.a j.l (ZMod j.m))).ready.ht_prod ((sectorStation E.C E.a j.r (ZMod j.m))).ready).trans
  rw [fresh_ht,fresh_ht,add_zero]

lemma pad_e :
    (E.lex.pad j).reel.e = (j.l.mass + j.r.mass) * Real.log j.m := by
  apply (((sectorStation E.C E.a j.l (ZMod j.m))).ready.roll.e_prod ((sectorStation E.C E.a j.r (ZMod j.m))).ready.roll).trans
  rw [fresh_e,fresh_e,add_mul,Nat.card_eq_fintype_card,ZMod.card]

end Pads

namespace Split

open MeasureTheory

variable {k : Sector ι} {f : Face ι} (s : Split k f)

lemma mass_le : k.mass ≤ s.l.mass + s.r.mass := by
  have sub : k.carrier ⊆ s.l.carrier ∪ s.r.carrier := by
    intro x mx
    rcases le_total (f (dir x)) 0 with h|h
    · exact Or.inl (s.left.symm.subset ⟨mx,h⟩)
    · exact Or.inr (s.right.symm.subset ⟨mx, (mem_side_neg _).mpr h⟩)
  exact (measureReal_mono sub).trans (measureReal_union_le _ _)

lemma budget (E : Studio ι) (m : ℕ) [NeZero m] :
    k.mass * Real.log m ≤ (E.lex.pad (s.kind m)).reel.e := by
  rw [pad_e]
  exact mul_le_mul_of_nonneg_right s.mass_le (Real.log_nonneg (by exact_mod_cast Nat.pos_of_neZero m))

end Split

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Enable -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Ctx)
open LEX.Env Filter
open scoped NumberField

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

lemma rangeLog_zmod {α : Type} [Nonempty α] (x : α → ZMod m) :
    Config.rangeLog x ≤ Real.log m := by
  apply Real.log_le_log (by exact_mod_cast (Nat.card_pos (α := Set.range x)))
  have h := Nat.card_le_card_of_injective (α := Set.range x) _ Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := ZMod m),ZMod.card] at h
  exact_mod_cast h

omit [NeZero m] in
private lemma recover {S : Scene} {K : Type} [Field K] [NumberField K]
    {C : Config.Costs S K} {kit : Kit C} (c : Ctx kit.flow)
    (a : Wind.Chart S ι) (s : Split k f)
    (x : c.Ω → ZMod m) (y : c.Ω → ZMod m × ZMod m)
    (L : Hue a (rigSt c) s.l (Prod.fst ∘ y))
    (R : Hue a (rigSt c) s.r (Prod.snd ∘ y))
    (v : Option (FinPlace K)) (u d : ℝ) (T : Test (ports S v) c.Ω) :
    let z := x - Prod.fst ∘ y - Prod.snd ∘ y
    c.Q v (fun _ => u) (T + .exact d x + .exact d z + .exact d y)
      ≤ c.Q v (fun _ => u) (T + .exact d x + .exact d z) := by
  intro z
  rw [add_assoc T, add_comm T, add_right_comm _ T,
      ← widen_exact d x, ← widen_exact d z, ← widen_exact d y, ← map_add, ← map_add]
  apply vertical c a
  intro b be h hold r mr
  replace be : b.x = rigSt c := be
  rw [← be] at L R
  simp at mr
  subst r
  let p := (d-u) • coord (ι := ι) none
  change ANG.Knows b h a y p
  have hx : ANG.Knows b h a x p := hold (.exact d x) (by simp)
  have hz : ANG.Knows b h a z p := hold (.exact d z) (by simp)
  have sum : ANG.Knows b h a (Prod.fst ∘ y + Prod.snd ∘ y) p := by
    rw [show Prod.fst ∘ y + Prod.snd ∘ y = x - z by unfold z; abel]
    exact (hx.fetch₂ hz fun _ _ => congrArg₂ (·-·)).weaken (by simp)
  have low := Offer.pivot L R f s.ne (fun _ t => s.low t)
    (fun z m => (mem_side_neg z).mp (s.high m)) sum
  refine (low.fetch₂ sum ?_).weaken (by simp)
  intro i j e t
  apply Prod.ext e
  exact add_left_cancel ((congrArg (· + (y i).2) e.symm).trans t)

namespace Split
variable (s : Split k f) {x : E.Ω → ZMod m}

/-- This split is enabled in LEX. -/
lemma enabled (t : Typed k x) : Enabled (E := E.lex) (s.kind m : E.lex.Kind) x := by
  refine ⟨t.on_, ?_⟩
  intro n name h
  let a := Key.mk (E := E.lex) n (s.kind m : E.lex.Kind) name
  let y : E.Ω → ZMod m × ZMod m := a.pad
  have ht : Typed k (a.arg : E.Ω → ZMod m) := h.2.1.symm ▸ t
  have left (c : E.lex.Chart) (mem : Spot.key a ∈ c) :
      Hue E.a (gallery c) s.l (Prod.fst ∘ (y ∘ c.emb)) :=
    (hue_spot (k := s.l) (F := E.lex) (p := .key a) E.a mem
      (Prod.fst (α := ZMod m) (β := ZMod m))).mpr (pad_l E (s.kind m))
  have right (c : E.lex.Chart) (mem : Spot.key a ∈ c) :
      Hue E.a (gallery c) s.r (Prod.snd ∘ (y ∘ c.emb)) :=
    (hue_spot (k := s.r) (F := E.lex) (p := .key a) E.a mem
      (Prod.snd (α := ZMod m) (β := ZMod m))).mpr (pad_r E (s.kind m))
  refine ⟨?_,pad_ht E (s.kind m),?_,fun c _ mem =>
    recover c.ctx E.a s (a.arg ∘ c.emb) (y ∘ c.emb)
      (left c mem) (right c mem)⟩
  · rw [h.2.1]; exact h.1
  intro c use mem
  let z : c.ctx.Ω → ZMod m := a.res ∘ c.emb
  have g : Hue E.a (gallery c) k z :=
    ((ht.every use).sub ((left c mem).mono s.l_le)).sub ((right c mem).mono s.r_le)
  apply le_trans _ (s.budget E m)
  change c.ctx.ent z ≤ _
  rw [Kit.ent_eq]
  exact g.capacity.trans (mul_le_mul_of_nonneg_left (rangeLog_zmod z) MeasureTheory.measureReal_nonneg)
end Split

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Splice -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open LEX.Env Filter

namespace Split

variable {k : Sector ι} {f : Face ι} (s : Split k f)
variable {m : ℕ} [NeZero m] {x : E.Ω → ZMod m}

abbrev key (n : ℕ) (name : E.lex.Name n (s.kind m)) : E.lex.Key :=
  ⟨n, s.kind m, name⟩

lemma cases (h : Typed k x) :
    ((∀ u v, x u = x v) ∧ ∀ u v, s.pad x u = s.pad x v) ∨
    ∃ (n : ℕ) (name : E.lex.Name n (s.kind m)),
      (s.key n name).arg = x ∧ (s.key n name).pad = s.pad x ∧
      ∀ᶠ c in E.lex.charts, Spot.key (s.key n name) ∈ c := by
  by_cases hx : ∀ u v, x u = x v
  · left
    refine ⟨hx, ?_⟩
    rw [pad, split_of_const (E := E.lex) (k := s.kind m) hx]
    exact fun _ _ => rfl
  push Not at hx
  obtain ⟨n,name,j⟩ := On.exists_first (E := E.lex) (k := s.kind m) h.on_ hx
  exact .inr ⟨n,name,j.2.1,j.split_eq.symm,(s.enabled h).key_charts j⟩

lemma pad_typed (h : Typed k x) {l : Sector ι}
    (g : ZMod m × ZMod m → A)
    (hg : Hue E.a (E.lex.pad (s.kind m)) l g) :
    Typed l (g ∘ s.pad x) := by
  rcases s.cases h with ⟨_,m⟩ | ⟨n,name,_,p,v⟩
  · exact Typed.const fun _ _ => congrArg g (m _ _)
  rw [← p]
  exact Typed.spot (E := E) (p := .key (s.key n name)) (f := g) v hg

lemma left_typed (h : Typed k x) : Typed s.l (s.L x) :=
  s.pad_typed h Prod.fst (pad_l E (s.kind m))

lemma right_typed (h : Typed k x) : Typed s.r (s.R x) :=
  s.pad_typed h Prod.snd (pad_r E (s.kind m))

lemma pad_on (h : Typed k x) {r : Set E.lex.Root} (m : On r x) :
    On r (s.pad x) :=
  m.split (s.enabled h)

lemma holds_residual (h : Typed k x) (b : Realm E) (d : ℝ → ℝ) :
    b.Holds (x - s.L x - s.R x) (fun v => vert (d v) v) := by
  rcases s.cases h with ⟨hx,m⟩ | ⟨n,name,hx,p,v⟩
  · refine .const fun u v => ?_
    change x u - (s.pad x u).1 - (s.pad x u).2 = x v - (s.pad x v).1 - (s.pad x v).2
    rw [m u v,hx u v]
  · unfold L R
    rw [← p]
    rw [← hx]
    exact b.key _ v d

end Split

lemma Typed.everywhere {k : Sector ι} {x : E.Ω → A} {b : Realm E}
    (t : Typed k x) (h : ∀ d : ℝ → ℝ, b.Holds x (fun v => vert (d v) v))
    (p : Temp ι) : b.Holds x p := by
  choose d hd using fun v => k.compact.bddAbove_image
    (show Continuous (fun s => p v (dir s)) from (p v).continuous.comp continuous_dir).continuousOn
  exact (h d).move t fun v s m => by
    simpa using hd v (show p v (dir s) ∈ _ from ⟨s,m,rfl⟩)

lemma Split.agree {k : Sector ι} {f : Face ι} (s : Split k f)
    {m : ℕ} [NeZero m] {x : E.Ω → ZMod m} (h : Typed k x) :
    Agree x (s.L x + s.R x) := by
  intro b p
  rw [← sub_sub]
  exact ((h.sub ((s.left_typed h).mono s.l_le)).sub
    ((s.right_typed h).mono s.r_le)).everywhere (s.holds_residual h b) p

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Algebra -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open LEX.Env
variable {k l : Sector ι} {m n : ℕ} [NeZero m] [NeZero n]
variable {x y : E.Ω → ZMod m}

lemma trim_path (t : List (Face ι)) (h : Typed k x) :
    Path t x (trim t k x) := by
  induction t generalizing k x with
  | nil => rw [trim]; exact Agree.refl x
  | cons f t ih =>
    rw [trim]
    cases slice k f with
    | all low => exact ⟨_,.low (.inr ⟨_,h,low⟩), ih h⟩
    | none ne high =>
      exact ⟨_,.high (.inr ⟨_,h,high⟩) ne,.low (fun _ _ => .inl rfl)⟩
    | split s =>
      exact ⟨_, ⟨.inr ⟨_,s.left_typed h,s.low⟩,_,.inr ⟨_,s.right_typed h,s.high⟩,
        fun e => (s.ne e).elim,s.agree h⟩, ih (s.left_typed h)⟩

lemma trim_on {r : Set E.lex.Root} (t : List (Face ι)) (h : Typed k x) (g : On r x) :
    On r (trim t k x) := by
  induction t generalizing k x with
  | nil => simpa [trim]
  | cons f t ih =>
    rw [trim]
    cases slice k f with
    | all low => exact ih h g
    | none => exact On.const _
    | split s => exact ih (s.left_typed h) ((s.pad_on h g).map Prod.fst)

lemma trim_support (t : List (Face ι)) (h : Typed k x) :
    trim t k x = 0 ∨ ∃ l ≤ k, (∀ f ∈ t, l.carrier ⊆ side f) ∧ Typed l (trim t k x) := by
  induction t generalizing k x with
  | nil => rw [trim]; exact .inr ⟨_,le_rfl,by simp,h⟩
  | cons f t ih =>
    rw [trim]
    cases slice k f with
    | all low =>
      rcases ih h with e|⟨l,m,j,u⟩
      · exact .inl e
      exact .inr ⟨_,m, List.forall_mem_cons.mpr ⟨fun _ p => low (m p),j⟩,u⟩
    | none => exact .inl rfl
    | split s =>
      rcases ih (s.left_typed h) with e|⟨l,m,j,u⟩
      · exact .inl e
      exact .inr ⟨_,m.trans s.l_le, List.forall_mem_cons.mpr ⟨fun _ p => s.low (m p),j⟩,u⟩

private lemma trim_sector (l : Sector ι) (h : Typed k x) :
    trim l.faces.toList k x = 0 ∨
      ∃ j ≤ k, j ≤ l ∧ Typed j (trim l.faces.toList k x) := by
  rcases trim_support l.faces.toList h with e|⟨j,m,n,t⟩
  · exact .inl e
  exact .inr ⟨_,m,fun _ p =>
    Sector.mem_iff_faces.mpr (fun _ q => n _ (by simpa) p),t⟩

section Colorful
variable {x : E.Ω → A} {y : E.Ω → B}

lemma Typed.color (h : Typed k x) : Colorful x := ⟨_,h⟩

namespace Colorful

lemma start (h : Colorful x) : Typed (origin x) x :=
  Classical.epsilon_spec h

lemma supp (h : Colorful x) : On Set.univ x := h.start.on_

lemma map (h : Colorful x) (f : A → B) : Colorful (fun u => f (x u)) :=
  (h.start.map f).color

lemma constant (a : A) : Colorful (fun _ : E.Ω => a) :=
  ⟨Classical.ofNonempty,.constant _⟩

lemma by_pair {z : E.Ω → D} (h : Colorful x) (j : Colorful y)
    (e : ∀ u v, x u = x v → y u = y v → z u = z v) : Colorful z :=
  ((h.start.mono (hull_left ..)).by_pair (j.start.mono (hull_right ..)) e).color

lemma zero [Zero A] : Colorful (0 : E.Ω → A) := constant 0

lemma neg [Neg A] (h : Colorful x) : Colorful (-x) := h.map _

lemma add [Add A] {y : E.Ω → A} (h : Colorful x) (j : Colorful y) : Colorful (x + y) :=
  h.by_pair j fun _ _ => congrArg₂ (·+·)

lemma sub [Sub A] {y : E.Ω → A} (h : Colorful x) (j : Colorful y) : Colorful (x - y) :=
  h.by_pair j fun _ _ => congrArg₂ (·-·)

lemma mul [Mul A] {y : E.Ω → A} (h : Colorful x) (j : Colorful y) : Colorful (x * y) :=
  h.by_pair j fun _ _ => congrArg₂ (·*·)

lemma sum {I : Type} [AddCommMonoid A] {s : Finset I} {x : I → E.Ω → A}
    (h : ∀ i ∈ s, Colorful (x i)) : Colorful (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Colorful
end Colorful

lemma proj_path (k : Sector ι) (h : Colorful x) : Path k.faces.toList x (proj k x) :=
  trim_path _ h.start

lemma proj_on (k : Sector ι) (h : Colorful x) {r : Set E.lex.Root} (g : On r x) :
    On r (proj k x) :=
  trim_on _ h.start g

lemma proj_typed (k : Sector ι) (h : Colorful x) : Typed k (proj k x) := by
  unfold proj
  rcases trim_sector k h.start with e|⟨_,_,j,t⟩
  · rw [e]
    exact .zero
  exact t.mono j

lemma proj_holds {b : Realm E} {p : Temp ι} (k : Sector ι) (h : Colorful x)
    (m : b.Holds x p) : b.Holds (proj k x) p :=
  (proj_path k h).holds m

lemma proj_agree (k : Sector ι) (h : Colorful x) (j : Colorful y) (m : Agree x y) :
    Agree (proj k x) (proj k y) :=
  (proj_path k h).agree (proj_path k j) m

lemma proj_black (k : Sector ι) (h : Colorful x) (m : Black x) :
    Black (proj k x) :=
  fun _ _ => proj_holds k h (m ..)

lemma proj_zero (k : Sector ι) : Black (proj k (0 : E.Ω → ZMod m)) :=
  proj_black k .zero .zero

lemma proj_add (k : Sector ι) (h : Colorful x) (j : Colorful y) :
    Agree (proj k (x + y)) (proj k x + proj k y) :=
  (proj_path k (h.add j)).agree ((proj_path k h).add (proj_path k j)) (.refl _)

lemma proj_map (k : Sector ι) (h : Colorful x) (f : ZMod m →+ ZMod n) :
    Agree (proj k (fun u => f (x u))) (fun u => f (proj k x u)) :=
  (proj_path k (h.map f)).agree ((proj_path k h).map f) (.refl _)

lemma proj_neg (k : Sector ι) (h : Colorful x) :
    Agree (proj k (-x)) (-proj k x) :=
  (proj_path k h.neg).agree ((proj_path k h).neg) (.refl _)

lemma proj_sub (k : Sector ι) (h : Colorful x) (j : Colorful y) :
    Agree (proj k (x-y)) (proj k x - proj k y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact (proj_add k h j.neg).trans ((Agree.refl _).add (proj_neg k j))

lemma proj_sum (k : Sector ι) {I : Type} {s : Finset I} {x : I → E.Ω → ZMod m}
    (h : ∀ i ∈ s, Colorful (x i)) :
    Agree (proj k (∑ i ∈ s, x i)) (∑ i ∈ s, proj k (x i)) := by
  classical induction s using Finset.induction with
  | empty => simp [proj_zero]
  | insert i s is ih =>
    rw [Finset.sum_insert is,Finset.sum_insert is]
    rw [Finset.forall_mem_insert] at h
    obtain ⟨a,b⟩ := h
    exact (proj_add k a (.sum b)).trans ((Agree.refl _).add (ih b))

lemma proj_of_typed (h : Typed k x) : Agree (proj k x) x :=
  (proj_path k h.color).agree (.low fun f m =>
    .inr ⟨_, h, fun _ s => Sector.mem_iff_faces.mp s f (by simpa using m)⟩)
    (.refl _)

/-- Either transparent or agreeing with a representative typed within both sectors. -/
lemma proj_support (l : Sector ι) (h : Typed k x) :
    Black (proj l x) ∨ ∃ y j, Agree (proj l x) y ∧ j ≤ k ∧ j ≤ l ∧ Typed j y := by
  have a := (proj_path l h.color).agree (trim_path _ h) (.refl _)
  rcases trim_sector l h with e|⟨_,m,j,t⟩
  · left
    simpa [e] using a
  exact .inr ⟨_,_,a,m,j,t⟩

lemma proj_orthogonal (h : Typed k x)
    (d : Disjoint (interior (k : Set (Slope ι))) (interior (l : Set (Slope ι)))) :
    Black (proj l x) := by
  rcases proj_support l h with m|⟨_,j,_,p,q,_⟩
  · exact m
  obtain ⟨s,g⟩ := j.solid
  exact (Set.disjoint_left.mp d (interior_mono p g) (interior_mono q g)).elim

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Spill_Cut -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {f : Face ι} {m : ℕ} [NeZero m]

abbrev modSignal {α : Type} (m : ℕ) (x : α → ℤ) : α → ZMod m :=
  fun u => (x u : ZMod m)

abbrev onPaper {m : ℕ} {α : Type} (x : α → ZMod m) : α → ℤ :=
  fun u => ((x u).val : ℤ)

def fits {α : Type} (x : α → ℤ) (w : ℝ) : Prop :=
  ∀ u, |(x u : ℝ)| ≤ w

lemma onPaper_fits {α : Type} (x : α → ZMod m) : fits (onPaper x) m :=
  fun u => by
    rw [onPaper,Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact_mod_cast (x u).val_lt.le

lemma fits.mono {α : Type} {x : α → ℤ} {w v} (h : fits x w) (l : w ≤ v) :
    fits x v :=
  fun u => (h u).trans l

omit [NeZero m] in
lemma fits.mod_eq {α : Type} {x : α → ℤ} {w} (h : fits x w)
    (l : 2 * w < m) (u v : α) (eq : modSignal m x u = modSignal m x v) :
    x u = x v := by
  have b : |x u - x v| < m := by
    exact_mod_cast ((abs_sub _ _).trans (add_le_add (h u) (h v))).trans_lt (by linarith : w+w < m)
  have d : (m : ℤ) ∣ x u - x v := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr eq)
  by_contra he
  exact b.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr he)) (by
    rcases abs_choice (x u - x v) with j | j <;> rw [j]
    exact d
    exact dvd_neg.mpr d))

lemma fits.rangeLog {α : Type} [Finite α] [Nonempty α]
    {x : α → ℤ} {H : ℝ} (h : fits x (m/H^2)) (hh : 0 < H) (y : α → ZMod m) :
    Config.rangeLog (x - onPaper y) ≤ Real.log m + 2/H^2 := by
  let r := ⌊(m:ℝ)/H^2⌋
  have rp : 0 ≤ r := Int.floor_nonneg.mpr (by positivity)
  have mp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_neZero m
  have le : Set.range (x - onPaper y) ⊆ Set.Icc (-r - m + 1) r := by
    rintro _ ⟨u,rfl⟩
    have j : |x u| ≤ r := Int.le_floor.mpr (by exact_mod_cast h u)
    have k := (y u).val_lt
    simp only [Pi.sub_apply,onPaper, Set.mem_Icc]
    rw [abs_le] at j
    omega
  have b := Nat.card_mono (Set.finite_Icc _ _) le
  conv_rhs at b => rw [← Finset.coe_Icc,Nat.card_coe_set_eq,Set.ncard_coe_finset,Int.card_Icc]
  let a := Nat.card (Set.range (x - onPaper y))
  have k : (a:ℝ) ≤ m + 2 * (r:ℝ) := by
    exact_mod_cast (show (a:ℤ) ≤ m + 2*r by unfold a; omega)
  have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a from Nat.card_pos)
  change Real.log a ≤ _
  rw [← sub_le_iff_le_add',← Real.log_div ap.ne' mp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ap mp)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ mp]
  have : (r:ℝ) ≤ m/H^2 := Int.floor_le _
  linear_combination k + 2 * this

namespace Split

variable (s : Split k f) {x : E.Ω → ℤ}

abbrev minus (m : ℕ) [NeZero m] (x : E.Ω → ℤ) := onPaper (s.L (modSignal m x))
abbrev plus (m : ℕ) [NeZero m] (x : E.Ω → ℤ) := onPaper (s.R (modSignal m x))
def spill (m : ℕ) [NeZero m] (x : E.Ω → ℤ) := x - s.minus m x - s.plus m x

lemma minus_typed (h : Typed k x) : Typed s.l (s.minus m x) :=
  (s.left_typed (x := modSignal m x) (h.map _)).by_eq fun _ _ => congrArg (fun z : ZMod m => (z.val : ℤ))
lemma plus_typed (h : Typed k x) : Typed s.r (s.plus m x) :=
  (s.right_typed (x := modSignal m x) (h.map _)).by_eq fun _ _ => congrArg (fun z : ZMod m => (z.val : ℤ))
lemma spill_typed (h : Typed k x) : Typed k (s.spill m x) :=
  (h.sub ((s.minus_typed h).mono s.l_le)).sub ((s.plus_typed h).mono s.r_le)

lemma spill_mod :
    modSignal m (s.spill m x) = modSignal m x - s.L (modSignal m x) - s.R (modSignal m x) := by
  funext u
  simp only [modSignal,spill,minus,plus,onPaper,Pi.sub_apply, Int.cast_sub, Int.cast_natCast,
    ZMod.natCast_zmod_val]

variable {H : ℝ}

private lemma see {c : E.lex.Chart} (hh : 2 ≤ H) (j : fits x (m/H^2))
    (tx : Hue E.a (gallery c) k (x ∘ c.emb))
    (tl : Hue E.a (gallery c) s.l (s.L (modSignal m x) ∘ c.emb))
    (tr : Hue E.a (gallery c) s.r (s.R (modSignal m x) ∘ c.emb)) :
    ∃ z : ℝ, 0 ≤ z ∧
      (gallery c).reel.price .cold (send 1 (s.spill m x ∘ c.emb) +
        send z (modSignal m (s.spill m x ∘ c.emb))) ≤
        spillage (Real.log m) H + z * (k.mass * Real.log m) := by
  let l := s.L (modSignal m x) ∘ c.emb
  let r := s.R (modSignal m x) ∘ c.emb
  have i : fits (x ∘ c.emb) (m/H^2) := fun _ => j _
  have a : Hue E.a (gallery c) k (onPaper l) := (tl.mono s.l_le).by_eq fun _ _ => congrArg (fun z : ZMod m => (z.val : ℤ))
  have b : Hue E.a (gallery c) k (onPaper r) := (tr.mono s.r_le).by_eq fun _ _ => congrArg (fun z : ZMod m => (z.val : ℤ))
  have v : Hue E.a (gallery c) k (s.spill m x ∘ c.emb) := (tx.sub a).sub b
  refine short (a := E.a) (fun _ _ => congrArg (fun z : ℤ => (z : ZMod m))) (v.by_eq fun _ _ => congrArg Int.cast) (rangeLog_zmod _)
    (Real.log_nonneg (by exact_mod_cast Nat.pos_of_neZero m)) (by linarith) s.ne ?_ ?_
  · refine ⟨s.l, s.left.subset.trans Set.inter_subset_right, _, _, l, _, tl, rangeLog_zmod _,
      tx.sub b, i.rangeLog (by positivity) _, fun u w m n => ?_⟩
    change x (c.emb u) - onPaper r u = x (c.emb w) - onPaper r w at n
    change x (c.emb u) - onPaper l u - onPaper r u = x (c.emb w) - onPaper l w - onPaper r w
    rw [sub_right_comm,n,sub_right_comm, show onPaper l u = onPaper l w by rw [onPaper,onPaper,m]]
  · refine ⟨s.r, s.right.subset.trans Set.inter_subset_right, _, _, r, _, tr, rangeLog_zmod _,
      tx.sub a, i.rangeLog (by positivity) _, fun u w m n => ?_⟩
    exact congrArg₂ (·-·) n (show onPaper r u = onPaper r w by rw [onPaper,onPaper,m])

/-- Entropy fee of an integral residual, at any live transaction. -/
lemma spill_fee {τ : E.lex.Trace} {X : Exact E.Ω}
    (hh : 2 ≤ H) (j : fits x (m/H^2)) (h : Typed k x)
    (g : τ.Good X) (live : τ.Live X (s.spill m x)) :
    τ.H X (s.spill m x) ≤ spillage (Real.log m) H * (E.D / E.Z) := by
  have b : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.pos_of_neZero m
  have sm : 2 * (m/H^2) < m := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [show (2:ℝ)^2 ≤ H^2 by gcongr, b]
  have t : Typed k (modSignal m x) := h.map _
  rcases s.cases t with ⟨c,d⟩ | ⟨n,name,a,p,e⟩
  · rw [g.H_zero (fun u v => by
      simp only [spill,minus,plus,onPaper,L,R,Function.comp_apply,Pi.sub_apply]
      rw [d u v, j.mod_eq sm u v (c u v)])]
    have := Real.log_nonneg b
    have := div_pos E.D_pos E.Z_pos
    unfold spillage
    positivity
  refine recede_key ?_ g live
  filter_upwards [e,h.hue,(s.left_typed t).hue,(s.right_typed t).hue] with c hc tx tl tr
  obtain ⟨z,hz,k⟩ := s.see hh j tx tl tr
  refine ⟨_,hc,z,hz,?_⟩
  have eq : (s.key n name).res = modSignal m (s.spill m x) := by
    rw [spill_mod]
    unfold L R
    rw [← p,← a]
    rfl
  rw [eq,Kit.Q_cold,map_add,manifest_exact,manifest_exact]
  exact k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (s.budget E m) hz))

end Split
end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Refine -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

variable {m : ℕ} [NeZero m]
variable {k l j : Sector ι}
variable {x y z : E.Ω → ZMod m}

open Set

lemma side_strict {f : Face ι} (ne : f ≠ 0) (low : k.carrier ⊆ side f)
    {p : Mom ι} (m : p ∈ interior k.cone) : f p < 0 := by
  have h : k.cone ⊆ f ⁻¹' Iic 0 := fun _ => side_cone low
  have t := interior_mono h m
  rw [interior_half ne] at t
  exact t

/-- Cellwise comparison. -/
def Facing (k l : Sector ι) : Prop :=
  k ≤ l ∨ Disjoint (interior k.cone) l.cone

private def Fixed (k : Sector ι) (f : Face ι) : Prop :=
  k.carrier ⊆ side f ∨ (f ≠ 0 ∧ k.carrier ⊆ side (-f))

private lemma Fixed.down {f : Face ι} (m : Fixed k f) (e : l ≤ k) : Fixed l f := by
  rcases m with a|⟨n,a⟩
  · exact .inl fun _ u => a (e u)
  · exact .inr ⟨n,fun _ u => a (e u)⟩

private lemma facing (m : ∀ f ∈ l.faces, Fixed k f) : Facing k l := by
  by_cases d : Disjoint (interior k.cone) l.cone
  · exact .inr d
  rw [Set.not_disjoint_iff] at d
  obtain ⟨p,i,j⟩ := d
  refine .inl fun _ u => Sector.mem_iff_faces.mpr fun f fm => ?_
  rcases m f fm with a|⟨n,a⟩
  · exact a u
  · have t := side_strict (neg_ne_zero.mpr n) a i
    rw [neg_apply,neg_lt_zero] at t
    exact (t.not_ge (Sector.facets_le j f fm)).elim

private lemma refine_rec (P : (E.Ω → ZMod m) → Prop)
    (add : ∀ x y z, Colorful x → Colorful y → Colorful z →
      Agree x (y+z) → P y → P z → P x)
    (L : List (Face ι)) (t : Typed k x)
    (cell : ∀ j ≤ k, (∀ f ∈ L, Fixed j f) → ∀ y, Typed j y → P y) : P x := by
  induction L generalizing k x with
  | nil => exact cell _ le_rfl (by simp) x t
  | cons f L ih =>
    have step (j) (le : j ≤ k) (m : Fixed j f) (y) (s : Typed j y) : P y :=
      ih s fun i u c => cell i (u.trans le)
        (List.forall_mem_cons.mpr ⟨m.down u,c⟩)
    cases slice k f with
    | all h => exact step _ le_rfl (.inl h) _ t
    | none n h => exact step _ le_rfl (.inr ⟨n,h⟩) _ t
    | split s =>
      exact add x _ _ t.color (s.left_typed t).color (s.right_typed t).color
        (s.agree t) (step _ s.l_le (.inl s.low) _ (s.left_typed t))
        (step _ s.r_le (.inr ⟨s.ne,s.high⟩) _ (s.right_typed t))

/-- Sector induction principle. Prove a predicate additive modulo
transparency on cells refining the chosen sector family. -/
lemma Typed.refine (t : Typed k x)
    {I : Type} (l : I → Sector ι) (S : Finset I)
    (P : (E.Ω → ZMod m) → Prop)
    (add : ∀ x y z, Colorful x → Colorful y → Colorful z →
      Agree x (y+z) → P y → P z → P x)
    (cell : ∀ j ≤ k, (∀ i ∈ S, Facing j (l i)) → ∀ y, Typed j y → P y) : P x :=
  refine_rec P add (S.toList.flatMap (fun i => (l i).faces.toList)) t fun j le m =>
    cell j le fun i mi => facing fun f mf => m f (List.mem_flatMap.mpr
      ⟨i,by simpa,by simpa⟩)

lemma slope_disjoint (d : Disjoint (interior k.cone) (interior l.cone)) :
    Disjoint (interior (k : Set (Slope ι))) (interior (l : Set (Slope ι))) :=
  Set.disjoint_left.mpr fun _ m n =>
    Set.disjoint_left.mp d ((Sector.dir_mem_interior_cone _).mpr m)
      ((Sector.dir_mem_interior_cone _).mpr n)

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Spill_Peel -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set
variable {ι : Type} [Fintype ι] {z k l : Sector ι} {f : Face ι}

/-- Peel off shards, retaining left child. -/
inductive Peel (z : Sector ι) : Sector ι → ℕ → Prop
  | refl : Peel z z 0
  | step {k f n} (s : Split k f) (p : Peel z s.l n) : Peel z k (n+1)

lemma Peel.le {n} (p : Peel z k n) : z ≤ k := by
  induction p with
  | refl => exact le_rfl
  | step s _ ih => exact ih.trans s.l_le

private lemma peel_aux (T : Finset (Face ι)) (h : z ≤ k)
    (low : ∀ f ∈ T, z.carrier ⊆ side f)
    (finish : ∀ x ∈ k.carrier, (∀ f ∈ T, x ∈ side f) → x ∈ z.carrier) :
    ∃ n ≤ T.card, Peel z k n := by
  classical
  induction T using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl := le_antisymm h (fun x m => finish x m (by simp))
    exact ⟨0,Nat.zero_le _,.refl⟩
  | @insert f T ne ih =>
    rw [Finset.card_insert_of_notMem ne]
    simp only [Finset.mem_insert, forall_eq_or_imp] at low finish
    rcases slice k f with left|⟨nz,right⟩|s
    · obtain ⟨n,m,p⟩ := ih h low.2 (fun x a b => finish x a ⟨left a,b⟩)
      exact ⟨n,by omega,p⟩
    · obtain ⟨x,m⟩ := z.solid
      exact ((side_strict nz low.1 ((Sector.dir_mem_interior_cone _).mpr m)).not_ge
        ((mem_side_neg x).mp (right (h (interior_subset m))))).elim
    · have sub : z ≤ s.l := fun x m => s.left.symm.subset ⟨h m,low.1 m⟩
      obtain ⟨n,m,p⟩ := ih sub low.2 (fun x a b => finish x (s.l_le a) ⟨s.low a,b⟩)
      exact ⟨n+1,Nat.succ_le_succ m,.step s p⟩

private lemma rect_faces (c w : Slope ι) :
    ∃ T : Finset (Face ι), T.card ≤ 2 * Fintype.card ι ∧
      ∀ x, x ∈ rect c w ↔ ∀ f ∈ T, x ∈ side f := by
  classical
  let l : ι → Face ι := fun i => (c i - w i/2) • coord none - coord (some i)
  let r : ι → Face ι := fun i => coord (some i) - (c i + w i/2) • coord none
  refine ⟨Finset.univ.image l ∪ Finset.univ.image r, (Finset.card_union_le ..).trans ?_,?_⟩
  · simpa [two_mul] using add_le_add (Finset.card_image_le (f := l) (s := Finset.univ))
      (Finset.card_image_le (f := r) (s := Finset.univ))
  intro x
  simp [rect_Icc,Pi.le_def, or_imp,forall_and,l,r,side]

lemma peel_path [Nonempty ι] (k l : Sector ι)
    (box : ∃ c w, z.carrier = rect c w) :
    ∃ K n, k ≤ K ∧ l ≤ K ∧ Peel z K n ∧ 0 < n ∧ n ≤ 2 * Fintype.card ι := by
  obtain ⟨c,w,e⟩ := box
  obtain ⟨T,b,m⟩ := rect_faces c w
  simp only [← e] at m
  have e : z.carrier ≠ univ := z.compact.ne_univ
  obtain ⟨x,out⟩ := not_forall.mp (mt eq_univ_of_forall e)
  let X := Sector.ofRect x 1 (fun _ => zero_lt_one)
  have inX : x ∈ X.carrier := fun _ => by simp
  let K := hull (hull k l) (hull z X)
  have zk : z ≤ K := (hull_left z X).trans (hull_right ..)
  obtain ⟨n,p,j⟩ := peel_aux T zk (fun f mf x mx => (m x).mp mx f mf)
    (fun x _ => (m x).mpr)
  refine ⟨K,n,(hull_left k l).trans (hull_left ..),(hull_right k l).trans (hull_left ..),j,?_,
    p.trans b⟩
  by_contra! h
  obtain rfl := Nat.eq_zero_of_le_zero h
  have eq : z = K := by
    generalize K = L at j ⊢
    cases j
    rfl
  rw [eq] at out
  exact out ((hull_right (hull k l) _) ((hull_right z X) inX))

lemma Split.out (s : Split k f) (h : z ≤ s.l) :
    ∀ p ∈ z.cone, p ∉ interior s.r.cone := by
  intro p m j
  have low := side_cone s.low (Sector.cone_mono h m)
  have high := side_strict (neg_ne_zero.mpr s.ne) s.high j
  exact (not_lt_of_ge low) (by simpa using high)

lemma Split.ortho (s : Split k f) (h : z ≤ s.l) :
    Disjoint (interior s.r.carrier) (interior z.carrier) :=
  disjoint_left.mpr fun x m j => s.out h (Wind.dir x)
    (interior_subset ((Sector.dir_mem_interior_cone _).mpr j))
    ((Sector.dir_mem_interior_cone _).mpr m)

end OAI.NumberTheory.EllipticRank.ANG
end
end
end

/- OAI_NumberTheory_EllipticRank_Inv_Block -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

def SlotList.size (l : SlotList W) : ℕ := Fintype.card l.I

abbrev SlotList.nil (W : Type*) := ofFamily (Empty.elim : Empty → W)

variable (α) in
/-- A query: joint alphabet of a list of slots, requested reads at real depths.
Reads include each slot symbol at its specified start depth (`s`); `t` for the rest.
Block prices are gross (starts contribute too). -/
structure Block (P : Ports) where
  c : Ctx α
  s : c.I → ℝ
  t : Test P c.Ω

variable {K : Clock} {P : Ports}

/-- Price a block at a mode (`none`: cold; `some v`: hot at place `v`). -/
def Db.cost (p : Db α K) (v) (A : Block α (K.ports v)) : ℝ := p ⟨A.c, v, A.s, A.t⟩

namespace Block

abbrev slots (A : Block α P) : SlotList W := A.c.toSlotList

/-- Rename inputs. -/
abbrev map (r : Rename α β) (A : Block α P) : Block β P :=
  ⟨r.ctx A.c, A.s, A.t⟩

/-- Two disjoint blocks priced jointly. -/
abbrev prod (A B : Block α P) : Block α P where
  c := A.c.prod B.c
  s := Sum.elim A.s B.s
  t := A.t.pull Prod.fst + B.t.pull Prod.snd

/-- Many disjoint blocks priced jointly. -/
abbrev pi [Fintype ι] (A : ι → Block α P) : Block α P where
  c := Ctx.pi fun i => (A i).c
  s j := (A j.1).s j.2
  t := ∑ i, (A i).t.pull (· i)

/-- Untouched block. -/
abbrev noop (c : Ctx α) : Block α P := ⟨c, 0, 0⟩

/-- Empty. -/
abbrev nil : Block α P := noop ((SlotList.nil W).ctx α)

end Block

end OAI.NumberTheory.EllipticRank.Gems
end
end
end
