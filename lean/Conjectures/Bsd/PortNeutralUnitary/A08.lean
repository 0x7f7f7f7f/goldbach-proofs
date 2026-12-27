import Conjectures.Bsd.PortNeutralUnitary.A07

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Slope.Optimizer.lean
section
section
open Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.Deg.Increment
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology DistRank
variable {L : Type*} [ValLat L] {D E : Deg L ℝ}
variable {x y : L} {s t : ℝ}
section Cone
variable [PseudoMetricSpace L] [DistRank L]

lemma Feasible.exists_cone_of_loc (h : D.Feasible) {c : ℝ}
    (loc : ∀ᶠ y in 𝓝 x, D.Reg y → D.deg y ≤ c) :
    ∃ K : ℝ, ∀ y, D.Reg y → D.deg y ≤ c + K * d1 y x := by
  obtain ⟨b, hb⟩ := h.bdd
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp loc
  let K := max 0 ((b-c)/r)
  have hk : 0 ≤ K := le_max_left ..
  refine ⟨K, fun y hy ↦ ?_⟩
  rw [← DistRank.eq]
  rcases lt_or_ge (dist y x) r with hl | hl
  · exact (hnear hl hy).trans (le_add_of_nonneg_right (mul_nonneg hk dist_nonneg))
  · have hc : b-c ≤ K*r := (div_le_iff₀ hr).mp (le_max_right ..)
    exact (hb hy).trans (sub_le_iff_le_add'.mp
      (hc.trans (mul_le_mul_of_nonneg_left hl hk)))

lemma RelativeLaw.exists_cone (h : D.RelativeLaw) (hx : D.Reg x) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ y, D.Reg y → D.deg y ≤ D.deg x + ε + K * d1 y x := by
  apply h.exists_cone_of_loc
  have loc := h.usc x hx _ (lt_add_of_pos_right _ hε)
  exact (eventually_nhdsWithin_iff.mp loc).mono fun _ h hy ↦ (h hy).le
end Cone
variable [OrderBot L] [LenZero L]
section Tail
variable [PseudoMetricSpace L] [DistRank L]

lemma RelativeLaw.H_tail_atTop (h : D.RelativeLaw) (hx : D.Reg x)
    (lo : ∀ ⦃y⦄, D.Reg y → x ≤ y) :
    Tendsto (fun t ↦ D.H t - D.score t x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl ↦ Eventually.of_forall fun t ↦
    hl.trans_le (sub_nonneg.mpr (h.score_le_H t hx)), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := h.exists_cone hx (half_pos hε)
  filter_upwards [eventually_ge_atTop K] with t ht
  refine lt_of_le_of_lt (sub_le_iff_le_add'.mpr (h.H_le_iff.mpr fun y hy ↦ ?_)) (half_lt_self hε)
  rw [score, score]
  specialize hK y hy
  rw [d1_of_ge (lo hy)] at hK
  linear_combination hK + mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (len_mono (lo hy)))

lemma RelativeLaw.H_tail_atBot (h : D.RelativeLaw) (hx : D.Reg x)
    (hi : ∀ ⦃y⦄, D.Reg y → y ≤ x) :
    Tendsto (fun t ↦ D.H t - D.score t x) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hl ↦ Eventually.of_forall fun t ↦
    hl.trans_le (sub_nonneg.mpr (h.score_le_H t hx)), fun ε hε ↦ ?_⟩
  obtain ⟨K, hK⟩ := h.exists_cone hx (half_pos hε)
  filter_upwards [eventually_le_atBot (-K)] with t ht
  refine lt_of_le_of_lt (sub_le_iff_le_add'.mpr (h.H_le_iff.mpr fun y hy ↦ ?_)) (half_lt_self hε)
  rw [score, score]
  specialize hK y hy
  rw [d1_of_le (hi hy)] at hK
  linear_combination hK + mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (len_mono (hi hy)))

lemma Good.H_tail (h : D.Good) : Tendsto D.H atTop (𝓝 0) := by
  simpa [score, h.deg_bot, LenZero.len_bot] using h.relativeLaw.H_tail_atTop h.bot (fun _ _ ↦ bot_le)

lemma FullOn.H_tail' (h : D.FullOn x) :
    Tendsto (fun t ↦ D.H t - D.score t x) atBot (𝓝 0) :=
  h.relativeLaw.H_tail_atBot h.top (fun _ ↦ h.le)
variable {ι : Type*} {l : Filter ι} {z : ι → ℝ} {p : ι → L}

lemma RelativeLaw.opt_atTop (h : D.RelativeLaw) (hx : D.Reg x)
    (lo : ∀ ⦃y⦄, D.Reg y → x ≤ y) (tz : Tendsto z l atTop)
    (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 x) := by
  have tu : Tendsto (fun i ↦ z i - 1) l atTop := tendsto_atTop_add_const_right _ _ tz
  rw [DistRank.tendsto_iff]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ d1_nonneg ..) _
    ((h.H_tail_atTop hx lo).comp tu)
  filter_upwards [hp] with i hi
  rw [d1_of_ge (lo hi.1), Function.comp_apply]
  have k := h.score_le_H (z i) hx
  rw [score] at k ⊢
  linear_combination k + h.tangent_of_opt hi (z i - 1)

lemma RelativeLaw.opt_atBot (h : D.RelativeLaw) (hx : D.Reg x)
    (up : ∀ ⦃y⦄, D.Reg y → y ≤ x) (tz : Tendsto z l atBot)
    (hp : ∀ᶠ i in l, D.Opt (z i) (p i)) :
    Tendsto p l (𝓝 x) := by
  have tu : Tendsto (fun i ↦ z i + 1) l atBot := tendsto_atBot_add_const_right _ _ tz
  rw [DistRank.tendsto_iff]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ d1_nonneg ..) _
    ((h.H_tail_atBot hx up).comp tu)
  filter_upwards [hp] with i hi
  rw [d1_of_le (up hi.1), Function.comp_apply]
  have k := h.score_le_H (z i) hx
  rw [score] at k ⊢
  linear_combination k + h.tangent_of_opt hi (z i + 1)
end Tail
section
variable [MetricSpace L] [DistRank L] [IicComplete L]

lemma Good.tendsto_hi (h : D.Good) : Tendsto D.hi atTop (𝓝 ⊥) :=
  h.relativeLaw.opt_atTop h.bot (fun _ _ ↦ bot_le) tendsto_id (Eventually.of_forall h.hi_opt)

lemma Good.tendsto_lo (h : D.Good) : Tendsto D.lo atTop (𝓝 ⊥) :=
  h.relativeLaw.opt_atTop h.bot (fun _ _ ↦ bot_le) tendsto_id (Eventually.of_forall h.lo_opt)

lemma FullOn.tendsto_hi' (h : D.FullOn x) : Tendsto D.hi atBot (𝓝 x) :=
  h.relativeLaw.opt_atBot h.top (fun _ ↦ h.le) tendsto_id (Eventually.of_forall h.hi_opt)

lemma FullOn.tendsto_lo' (h : D.FullOn x) : Tendsto D.lo atBot (𝓝 x) :=
  h.relativeLaw.opt_atBot h.top (fun _ ↦ h.le) tendsto_id (Eventually.of_forall h.lo_opt)
end

structure SortLe (D E : Deg L ℝ) (b : ℝ) : Prop where
  inf {x y : L} : D.Reg x → E.Reg y → D.Reg (x ⊓ y)
  sup {x y : L} : D.Reg x → E.Reg y → E.Reg (x ⊔ y)
  le {x y : L} : D.Reg x → E.Reg y →
    D.deg x + E.deg y + b * gap x y ≤ D.deg (x ⊓ y) + E.deg (x ⊔ y)
variable {b l u : ℝ}
namespace SortLe
section
omit [OrderBot L] [LenZero L]

lemma refl (h : D.Sortable) : D.SortLe D 0 where
  inf := h.inf
  sup := h.sup
  le hx hy := by simpa using h.supermod hx hy

lemma of_increment (hd : D.Sortable) (e : ∀ x, D.Reg x ↔ E.Reg x)
    (inc : ∀ ⦃x y⦄, D.Reg x → D.Reg y → x ≤ y →
      b * (len y - len x) ≤ E.deg y - D.deg y - (E.deg x - D.deg x)) :
    D.SortLe E b where
  inf hx hy := hd.inf hx ((e _).mpr hy)
  sup hx hy := (e _).mp (hd.sup hx ((e _).mpr hy))
  le {x y} hx hy := by
    rw [← e y] at hy
    rw [gap_eq_sup]
    linear_combination hd.supermod hx hy + inc hy (hd.sup hx hy) le_sup_right
variable (h : D.SortLe E b)
include h

lemma mono {a : ℝ} (hab : a ≤ b) : D.SortLe E a where
  inf := h.inf
  sup := h.sup
  le hx hy := (add_le_add le_rfl (mul_le_mul_of_nonneg_right hab (gap_nonneg ..))).trans (h.le hx hy)

lemma restrict {p q : L → Prop}
    (inf : ∀ x y, p x → q y → p (x ⊓ y))
    (sup : ∀ x y, p x → q y → q (x ⊔ y)) :
    (D.restrict p).SortLe (E.restrict q) b where
  inf hx hy := ⟨h.inf hx.1 hy.1, inf _ _ hx.2 hy.2⟩
  sup hx hy := ⟨h.sup hx.1 hy.1, sup _ _ hx.2 hy.2⟩
  le hx hy := h.le hx.1 hy.1

lemma restrict_le {a c : L} (le : a ≤ c) :
    (D.restrict (· ≤ a)).SortLe (E.restrict (· ≤ c)) b :=
  h.restrict (fun _ _ hx _ ↦ inf_le_left.trans hx) (fun _ _ hx hy ↦ sup_le (hx.trans le) hy)

lemma restrict_ge {a c : L} (le : a ≤ c) :
    (D.restrict (a ≤ ·)).SortLe (E.restrict (c ≤ ·)) b :=
  h.restrict (fun _ _ hx hy ↦ le_inf hx (le.trans hy)) (fun _ _ _ hy ↦ hy.trans le_sup_right)

lemma restrict_Icc {a c a' c' : L} (ha : a ≤ a') (hc : c ≤ c') :
    (D.restrict (· ∈ Icc a c)).SortLe (E.restrict (· ∈ Icc a' c')) b :=
  h.restrict (fun _ _ hx hy ↦ ⟨le_inf hx.1 (ha.trans hy.1), inf_le_left.trans hx.2⟩)
    (fun _ _ hx hy ↦ ⟨hy.1.trans le_sup_right, sup_le (hx.2.trans hc) hy.2⟩)

lemma sort (hx : D.Reg x) (hy : E.Reg y) (s t : ℝ) :
    D.score s x + E.score t y + (s+b-t) * gap x y ≤
      D.score s (x ⊓ y) + E.score t (x ⊔ y) := by
  unfold score
  have hg : gap x y = len x - len (x ⊓ y) := rfl
  linear_combination h.le hx hy + s * hg
    - t * gap_eq_sup x y

lemma sort_strikes (hx : D.Reg x) (hy : E.Reg y) (hst : s ≤ t) :
    D.score s x + E.score (t+b) y ≤ D.score t (x ⊓ y) + E.score (s+b) (x ⊔ y) := by
  have hh := mul_nonneg (sub_nonneg.mpr hst)
    (sub_nonneg.mpr (len_mono (show x ⊓ y ≤ y from inf_le_right)))
  unfold score
  linear_combination h.le hx hy + hh + s * len_val x y - b * gap_eq_sup x y
end
section
variable (h : D.SortLe E b) (hd : D.Feasible) (he : E.Feasible)
include h hd he

lemma gap_le (hx : D.Reg x) (hy : E.Reg y) (s t : ℝ) :
    (s+b-t) * gap x y ≤ D.H s - D.score s x + (E.H t - E.score t y) := by
  linear_combination h.sort hx hy s t + hd.score_le_H s (h.inf hx hy)
    + he.score_le_H t (h.sup hx hy)

lemma opt (hx : D.Opt s x) (hy : E.Opt t y) (le : t ≤ s+b) :
    D.Opt s (x ⊓ y) ∧ E.Opt t (x ⊔ y) := by
  have hi := h.inf hx.1 hy.1
  have hs := h.sup hx.1 hy.1
  have si := hd.score_le_H s hi
  have ss := he.score_le_H t hs
  have k := (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr le) (gap_nonneg x y))).trans (h.sort hx.1 hy.1 s t)
  rw [hx.2, hy.2] at k
  refine ⟨⟨hi, si.antisymm ?_⟩, ⟨hs, ss.antisymm ?_⟩⟩
  · linear_combination k + ss
  · linear_combination k + si

lemma opt_le [Strict L] (hx : D.Opt s x) (hy : E.Opt t y) (lt : t < s+b) : x ≤ y := by
  have k := h.gap_le hd he hx.1 hy.1 s t
  rw [hx.2, hy.2, sub_self, sub_self, zero_add] at k
  exact gap_eq_zero.mp ((nonpos_of_mul_nonpos_right k (sub_pos.mpr lt)).antisymm (gap_nonneg ..))

lemma antitone_sub_H : Antitone (fun t ↦ E.H (t+b) - D.H t) := by
  intro s t hst
  change _ - _ ≤ _ - _
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, he.H_le_iff]
  intro y hy
  rw [le_sub_comm, hd.H_le_iff]
  intro x hx
  linear_combination h.sort_strikes hx hy hst + hd.score_le_H t (h.inf hx hy)
    + he.score_le_H (s+b) (h.sup hx hy)
end
variable [MetricSpace L] [DistRank L] [IicComplete L]
variable (h : D.SortLe E b)
include h

lemma le_hi (hd : D.Feasible) (he : E.ClosedLaw) (hx : D.Opt s x) (le : t ≤ s+b) :
    x ≤ E.hi t :=
  le_sup_left.trans (he.le_hi (h.opt hd he.toFeasible hx (he.hi_opt t) le).2)

lemma lo_le (hd : D.ClosedLaw) (he : E.Feasible) (hy : E.Opt t y) (le : t ≤ s+b) :
    D.lo s ≤ y :=
  (hd.lo_le (h.opt hd.toFeasible he (hd.lo_opt s) hy le).1).trans inf_le_right

lemma hi (hd : D.ClosedLaw) (he : E.ClosedLaw) (le : t ≤ s+b) :
    D.hi s ≤ E.hi t :=
  h.le_hi hd.toFeasible he (hd.hi_opt s) le

lemma lo (hd : D.ClosedLaw) (he : E.ClosedLaw) (le : t ≤ s+b) :
    D.lo s ≤ E.lo t :=
  h.lo_le hd he.toFeasible (he.lo_opt t) le
end SortLe
namespace Increment

lemma symm {M : Type*} [LE M] [Len M] {D E : Deg M ℝ} (h : D.Increment E l u) :
    E.Increment D (-u) (-l) where
  iff x := (h.iff x).symm
  lower hx hy le := by
    linear_combination h.upper ((h.iff _).mpr hx) ((h.iff _).mpr hy) le
  upper hx hy le := by
    linear_combination h.lower ((h.iff _).mpr hx) ((h.iff _).mpr hy) le
variable (h : D.Increment E l u)
include h

omit [OrderBot L] [LenZero L] in
lemma sortLe (hd : D.Sortable) : D.SortLe E l :=
  SortLe.of_increment hd h.iff fun _ _ ↦ h.lower
variable [MetricSpace L] [DistRank L] [IicComplete L]

lemma hi (hd : D.Good) (he : E.Good) (t : ℝ) :
    D.hi t ≤ E.hi (t+l) ∧ E.hi (t+u) ≤ D.hi t :=
  ⟨(h.sortLe hd.sortable).hi hd.closedLaw he.closedLaw le_rfl,
   (h.symm.sortLe he.sortable).hi he.closedLaw hd.closedLaw (by simp)⟩

lemma lo (hd : D.Good) (he : E.Good) (t : ℝ) :
    D.lo t ≤ E.lo (t+l) ∧ E.lo (t+u) ≤ D.lo t :=
  ⟨(h.sortLe hd.sortable).lo hd.closedLaw he.closedLaw le_rfl,
   (h.symm.sortLe he.sortable).lo he.closedLaw hd.closedLaw (by simp)⟩
end Increment
variable [MetricSpace L] [DistRank L] [IicComplete L]

lemma Good.H_zero_iff (h : D.Good) : D.H t = 0 ↔ D.lo t = ⊥ := by
  have hb : D.score t ⊥ = 0 := by simp [score, h.deg_bot, LenZero.len_bot]
  refine ⟨fun he ↦ bot_unique (h.lo_le ⟨h.bot, hb.trans he.symm⟩), fun he ↦ ?_⟩
  rw [← (h.lo_opt t).2, he, hb]

lemma FullOn.H_eq_score_iff (h : D.FullOn x) :
    D.H t = D.score t x ↔ D.hi t = x :=
  ⟨fun he ↦ (h.le (h.hi_reg _)).antisymm (h.le_hi ⟨h.top, he.symm⟩),
    fun he ↦ by rw [← (h.hi_opt t).2, he]⟩

lemma ClosedLaw.le_hi_of_score (h : D.ClosedLaw) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → y ≤ x → D.score t y ≤ D.score t x) : x ≤ D.hi t := by
  have hy := h.hi_opt t
  have s := h.sup hx hy.1
  refine le_sup_left.trans (h.le_hi ⟨s, (h.score_le_H t s).antisymm ?_⟩)
  linear_combination h.score_supermod hx hy.1 t + hu _ (h.inf hx hy.1) inf_le_left - hy.2

lemma ClosedLaw.lo_le_of_score (h : D.ClosedLaw) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → x ≤ y → D.score t y ≤ D.score t x) : D.lo t ≤ x := by
  have hy := h.lo_opt t
  have i := h.inf hx hy.1
  refine (h.lo_le ⟨i, (h.score_le_H t i).antisymm ?_⟩).trans inf_le_left
  linear_combination h.score_supermod hx hy.1 t + hu _ (h.sup hx hy.1) le_sup_left - hy.2

lemma Good.le_hi_of_score (h : D.Good) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → y ≤ x → D.score t y ≤ D.score t x) : x ≤ D.hi t :=
  h.closedLaw.le_hi_of_score hx hu

lemma Good.lo_le_of_score (h : D.Good) (hx : D.Reg x)
    (hu : ∀ y, D.Reg y → x ≤ y → D.score t y ≤ D.score t x) : D.lo t ≤ x :=
  h.closedLaw.lo_le_of_score hx hu
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- C03.Slope.Slope.lean
section
section
open Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03.Deg.FullOn
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
open Set Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {L : Type*} {D : Deg L ℝ} {u x : L} {t : ℝ}

lemma slope_eq [Len L] {a : SLaw} (h : ∀ t, D.H t = a.call t) : D.slope = a :=
  have ex : ∃ b : SLaw, b.call = D.H := ⟨a, (funext h).symm⟩
  SLaw.call_ext fun t => (congrFun (Classical.epsilon_spec ex) t).trans (h t)

lemma slope_congr {M : Type*} [Len L] [Len M] {E : Deg M ℝ}
    (h : ∀ t, D.H t = E.H t) : D.slope = E.slope := by
  rw [Deg.slope, Deg.slope, funext h]
variable [ValLat L] [OrderBot L] [LenZero L]

lemma Feasible.monotone_sub (h : D.Feasible) (le : ∀ ⦃x⦄, D.Reg x → len x ≤ len u) :
    Monotone (fun t => D.H t - D.score t u) := by
  intro s t st
  dsimp only
  rw [sub_le_iff_le_add, h.H_le_iff]
  intro x hx
  have p := h.score_le_H t hx
  unfold score at p ⊢
  linear_combination p + mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr (le hx))
open scoped Topology in
lemma Feasible.slope_law (h : D.Feasible) (hu : D.Reg u)
    (le : ∀ ⦃x⦄, D.Reg x → x ≤ u)
    (ct : Tendsto D.H atTop (𝓝 0))
    (pt : Tendsto (fun t => D.H t - D.score t u) atBot (𝓝 0)) :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u := by
  have cp (t) : 0 ≤ D.H t :=
    le_of_tendsto ct ((eventually_ge_atTop t).mono fun _ le => h.antitone_H le)
  have e (t : ℝ) : D.H t - (D.H t - D.score t u) = D.deg u - len u * t := by
    unfold score; ring
  obtain ⟨a, hc, hp, hm, hm'⟩ :=
    SLaw.exists_law (P := fun t => D.H t - D.score t u)
      (LenZero.nonneg u) cp
      (fun t => sub_nonneg.mpr (h.score_le_H t hu))
      h.antitone_H (h.monotone_sub (fun _ hx => len_mono (le hx)))
      e h.convexOn_H ct pt
  rw [slope_eq (fun t => congrFun hc.symm t)]
  exact ⟨congrFun hc, congrFun hp, hm, hm'⟩
variable [PseudoMetricSpace L] [DistRank L]

lemma RelativeLaw.slope_data (h : D.RelativeLaw) (hb : D.Reg ⊥)
    (db : D.deg ⊥ = 0) (hu : D.Reg u) (le : ∀ ⦃x⦄, D.Reg x → x ≤ u) :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u := by
  apply h.slope_law hu le _ (h.H_tail_atBot hu le)
  simpa [score, db, LenZero.len_bot] using h.H_tail_atTop hb (fun _ _ => bot_le)
namespace FullOn
variable (h : D.FullOn u)
include h

private lemma data :
    (∀ t, D.slope.call t = D.H t) ∧
    (∀ t, D.slope.put t = D.H t - D.score t u) ∧
    D.slope.mass = len u ∧ D.slope.moment = D.deg u :=
  h.relativeLaw.slope_data h.bot h.deg_bot h.top (fun _ => h.le)

lemma call (t) : D.slope.call t = D.H t := h.data.1 t

lemma put (t) : D.slope.put t = D.H t - D.score t u := h.data.2.1 t

lemma mass : D.slope.mass = len u := h.data.2.2.1

lemma moment : D.slope.moment = D.deg u := h.data.2.2.2

lemma lower_iff_opt : D.slope.Lower t ↔ D.Opt t u := by
  rw [SLaw.lower_iff, h.put, sub_eq_zero, eq_comm, Opt, and_iff_right h.top]

lemma upper_iff_opt : D.slope.Upper t ↔ D.Opt t ⊥ := by
  rw [SLaw.upper_iff, h.call, Opt, and_iff_right h.bot, score, LenZero.len_bot,
    h.deg_bot, mul_zero, sub_zero, eq_comm]

lemma lower_iff :
    D.slope.Lower t ↔
      ∀ ⦃x⦄, D.Reg x → t * (len u - len x) ≤ D.deg u - D.deg x := by
  rw [SLaw.lower_iff, eq_comm, ← (D.slope.put_nonneg t).ge_iff_eq, h.put, sub_nonpos,
    h.feasible.H_le_iff]
  refine forall_congr' fun _ => imp_congr_right fun _ => ?_
  unfold score
  constructor <;> intro k <;> linarith

lemma upper_iff :
    D.slope.Upper t ↔ ∀ ⦃x⦄, D.Reg x → D.deg x ≤ t * len x := by
  rw [SLaw.upper_iff, h.call, eq_comm, ← (h.H_nonneg t).ge_iff_eq, h.feasible.H_le_iff]
  simp [score]
end FullOn
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Deg
end
end

-- C03.Slope.LawConv.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.SLaw
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
variable (a b : SLaw) {s t : ℝ}

@[simp] lemma mass_mul : (a * b).mass = a.mass * b.mass := by
  rw [mass, μ_mul, Measure.conv, Measure.real, Measure.map_apply (by fun_prop)
    MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

@[simp] lemma dirac_mul (s t) : dirac s * dirac t = dirac (s + t) :=
  ext (Measure.dirac_conv_dirac ..)

@[simp] lemma dirac_zero : dirac 0 = 1 := rfl

lemma prod_int {f : ℝ → ℝ} (hf : Integrable f (a * b).μ) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (a.μ.prod b.μ) :=
  (integrable_map_measure (f := fun p : ℝ × ℝ ↦ p.1 + p.2) hf.1
    (by fun_prop)).mp hf

lemma integral_mul {f : ℝ → ℝ} (hf : Integrable f (a * b).μ) :
    ∫ z, f z ∂(a * b).μ = ∫ p : ℝ × ℝ, f (p.1 + p.2) ∂a.μ.prod b.μ :=
  integral_map (by fun_prop) hf.1

@[simp] lemma moment_mul :
    (a * b).moment = a.moment * b.mass + a.mass * b.moment := by
  rw [moment, integral_mul a b (a * b).integrable, integral_add
    (a.integrable.comp_fst _) (b.integrable.comp_snd _),
    integral_fun_fst (fun x ↦ x), integral_fun_snd (fun x ↦ x),
    mul_comm a.moment]
  rfl

@[simp] lemma reflect_mul : (a * b).reflect = a.reflect * b.reflect :=
  ext (Measure.map_conv_addMonoidHom (-AddMonoidHom.id ℝ) measurable_neg)

lemma integral_mul_iter {f : ℝ → ℝ} (hf : Integrable f (a * b).μ) :
    ∫ z, f z ∂(a * b).μ = ∫ x, ∫ y, f (x + y) ∂b.μ ∂a.μ := by
  rw [a.integral_mul b hf]
  exact integral_prod _ (a.prod_int b hf)

lemma call_mul (t) : (a * b).call t = ∫ x, b.call (t - x) ∂a.μ := by
  rw [call, a.integral_mul_iter b ((a * b).call_int t)]
  simp only [call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]

lemma call_mul_int (t) : Integrable (fun x ↦ b.call (t - x)) a.μ := by
  simpa only [call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]
    using (a.prod_int b ((a * b).call_int t)).integral_prod_left

lemma put_mul (t) : (a * b).put t = ∫ x, b.put (t - x) ∂a.μ := by
  rw [put, a.integral_mul_iter b ((a * b).put_int t)]
  simp only [put, ← sub_sub]

lemma put_mul_int (t) : Integrable (fun x ↦ b.put (t - x)) a.μ := by
  simpa only [put, ← sub_sub] using (a.prod_int b ((a * b).put_int t)).integral_prod_left

lemma dev_mul (t) : (a * b).dev t = ∫ x, b.dev (t - x) ∂a.μ := by
  rw [dev, a.integral_mul_iter b ((a * b).dev_int t)]
  simp only [dev, show ∀ x y, x + y - t = y - (t - x) by intros; ring]

lemma dev_mul_int (t) : Integrable (fun x ↦ b.dev (t - x)) a.μ := by
  simpa only [dev, show ∀ x y, x + y - t = y - (t - x) by intros; ring]
    using (a.prod_int b ((a * b).dev_int t)).integral_prod_left

lemma call_mul_le (s t) :
    (a * b).call (s + t) ≤ a.call s * b.mass + a.mass * b.call t := by
  rw [call, integral_mul _ _ ((a * b).call_int _), call, call,
    mul_comm _ b.mass, mass, mass, ← smul_eq_mul, ← smul_eq_mul,
    ← integral_fun_fst, ← integral_fun_snd, ← integral_add
      ((a.call_int s).comp_fst _) ((b.call_int t).comp_snd _)]
  refine integral_mono (a.prod_int b ((a * b).call_int _)) ?_ ?_
  · exact ((a.call_int s).comp_fst _).add ((b.call_int t).comp_snd _)
  · intro p; grind

lemma put_mul_le (s t) :
    (a * b).put (s + t) ≤ a.put s * b.mass + a.mass * b.put t := by
  simpa only [← reflect_mul, call_reflect, ← neg_add, neg_neg, mass_reflect]
    using a.reflect.call_mul_le b.reflect (-s) (-t)

lemma dev_mul_le (s t) :
    (a * b).dev (s + t) ≤ a.dev s * b.mass + a.mass * b.dev t := by
  simp only [← call_add_put]
  exact (add_le_add (a.call_mul_le b s t) (a.put_mul_le b s t)).trans_eq (by ring)

lemma le_call_mul (s) (ht : b.mass * t ≤ b.moment) :
    a.call s * b.mass ≤ (a * b).call (s + t) := by
  rw [call_mul, call, ← integral_mul_const]
  refine integral_mono ((a.call_int _).mul_const _) (a.call_mul_int ..) ?_
  intro x
  dsimp only
  rw [max_mul_of_nonneg _ _ b.mass_nonneg, zero_mul]
  refine max_le ?_ (b.call_nonneg _)
  linarith [b.moment_sub_le_call (s + t - x)]

lemma le_put_mul (s) (ht : b.moment ≤ b.mass * t) :
    a.put s * b.mass ≤ (a * b).put (s + t) := by
  have h : b.reflect.mass * -t ≤ b.reflect.moment := by simpa
  simpa only [← reflect_mul, call_reflect, ← neg_add, neg_neg, mass_reflect]
    using a.reflect.le_call_mul b.reflect (-s) h

lemma le_dev_mul (s) (ht : b.moment = b.mass * t) :
    a.dev s * b.mass ≤ (a * b).dev (s + t) := by
  rw [← call_add_put, add_mul, ← call_add_put]
  exact add_le_add (a.le_call_mul b s ht.ge) (a.le_put_mul b s ht.le)

lemma call_mul_ge (s t) :
    a.call s * b.mass - a.mass * b.put t ≤ (a * b).call (s + t) := by
  rw [call_mul, call, ← integral_mul_const, show a.mass * b.put t = a.μ.real univ • b.put t by rfl,
    ← integral_const, ← integral_sub ((a.call_int _).mul_const _) (integrable_const _)]
  apply integral_mono (((a.call_int _).mul_const _).sub (integrable_const _))
    (a.call_mul_int ..)
  intro x
  change max (x - s) 0 * b.mass - b.put t ≤ _
  rw [sub_le_iff_le_add, max_mul_of_nonneg _ _ b.mass_nonneg, zero_mul]
  refine max_le ?_ (add_nonneg (b.call_nonneg _) (b.put_nonneg _))
  linarith [b.parity t, b.call_nonneg t, b.moment_sub_le_call (s + t - x)]

lemma Upper.mul {a b : SLaw} (ha : a.Upper s) (hb : b.Upper t) : (a * b).Upper (s + t) := by
  rw [upper_iff]
  exact le_antisymm ((a.call_mul_le b s t).trans_eq (by simp [ha.call, hb.call]))
    ((a * b).call_nonneg _)

lemma Lower.mul {a b : SLaw} (ha : a.Lower s) (hb : b.Lower t) : (a * b).Lower (s + t) := by
  rw [lower_iff]
  exact le_antisymm ((a.put_mul_le b s t).trans_eq (by simp [ha.put, hb.put]))
    ((a * b).put_nonneg _)

lemma CallLE.mul_left {a b : SLaw} (h : a.CallLE b) (c : SLaw) : (c * a).CallLE (c * b) := by
  intro t; rw [call_mul, call_mul]
  exact integral_mono (c.call_mul_int ..) (c.call_mul_int ..) (fun _ ↦ h _)
namespace CallLE
variable {a b : SLaw} {c d : SLaw}

lemma rfl : a.CallLE a := fun _ ↦ le_rfl

lemma trans (h : a.CallLE b) (h' : b.CallLE c) : a.CallLE c :=
  fun _ ↦ le_trans (h _) (h' _)

lemma antisymm (h : a.CallLE b) (h' : b.CallLE a) : a = b :=
  call_ext fun _ ↦ le_antisymm (h _) (h' _)

lemma add (h : a.CallLE b) (k : c.CallLE d) : (a + c).CallLE (b + d) := by
  intro t; rw [call_add, call_add]; exact add_le_add (h _) (k _)

lemma smul (h : a.CallLE b) (r : ℝ≥0) : (r • a).CallLE (r • b) := by
  intro t; rw [call_smul, call_smul]
  exact mul_le_mul_of_nonneg_left (h _) r.coe_nonneg

lemma mul_right (h : a.CallLE b) (c : SLaw) : (a * c).CallLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left _

lemma mul (h : a.CallLE b) (k : c.CallLE d) : (a * c).CallLE (b * d) :=
  (h.mul_right _).trans (k.mul_left _)
end CallLE

lemma PutLE.mul_left {a b : SLaw} (h : a.PutLE b) (c : SLaw) : (c * a).PutLE (c * b) := by
  intro t; rw [put_mul, put_mul]
  exact integral_mono (c.put_mul_int ..) (c.put_mul_int ..) (fun _ ↦ h _)
namespace PutLE
variable {a b : SLaw} {c d : SLaw}

lemma rfl : a.PutLE a := fun _ ↦ le_rfl

lemma trans (h : a.PutLE b) (h' : b.PutLE c) : a.PutLE c :=
  fun _ ↦ le_trans (h _) (h' _)

lemma antisymm (h : a.PutLE b) (h' : b.PutLE a) : a = b :=
  put_ext fun _ ↦ le_antisymm (h _) (h' _)

lemma add (h : a.PutLE b) (k : c.PutLE d) : (a + c).PutLE (b + d) := by
  intro t; rw [put_add, put_add]; exact add_le_add (h _) (k _)

lemma smul (h : a.PutLE b) (r : ℝ≥0) : (r • a).PutLE (r • b) := by
  intro t; rw [put_smul, put_smul]
  exact mul_le_mul_of_nonneg_left (h _) r.coe_nonneg

lemma mul_right (h : a.PutLE b) (c : SLaw) : (a * c).PutLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left _

lemma mul (h : a.PutLE b) (k : c.PutLE d) : (a * c).PutLE (b * d) :=
  (h.mul_right _).trans (k.mul_left _)
end PutLE
section
variable {a b}

lemma CallLE.reflect (h : a.CallLE b) : a.reflect.PutLE b.reflect := by
  intro t; simpa only [put_reflect] using h (-t)

lemma PutLE.reflect (h : a.PutLE b) : a.reflect.CallLE b.reflect := by
  intro t; simpa only [call_reflect] using h (-t)

lemma callLE_iff_putLE (hm : a.mass = b.mass) (hM : a.moment = b.moment) :
    a.CallLE b ↔ a.PutLE b := by
  unfold CallLE PutLE
  simp only [put_eq, hm, hM, sub_le_sub_iff_right]

lemma CallLE.mass (h : a.CallLE b) : a.mass ≤ b.mass := by
  by_contra! hlt
  obtain ⟨t, ht, ht'⟩ := (eventually_gt_atTop
    ((b.moment - a.moment + b.put 0) / (a.mass - b.mass)) |>.and (eventually_ge_atTop 0)).exists
  have hmul := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ht
  linarith [a.moment_sub_le_call (-t), h (-t), b.parity (-t),
    b.put_monotone (neg_nonpos.mpr ht')]

lemma CallLE.moment (h : a.CallLE b) (hm : a.mass = b.mass) : a.moment ≤ b.moment := by
  rw [← add_zero b.moment]
  apply ge_of_tendsto (tendsto_const_nhds.add b.put_tail)
  filter_upwards with t
  have := a.moment_sub_le_call t
  rw [hm] at this
  linarith [h t, b.parity t]

lemma PutLE.mass (h : a.PutLE b) : a.mass ≤ b.mass := by
  simpa using h.reflect.mass

lemma PutLE.moment (h : a.PutLE b) (hm : a.mass = b.mass) : b.moment ≤ a.moment := by
  simpa using h.reflect.moment (by simpa)

lemma CallLE.upper (h : a.CallLE b) (hb : b.Upper t) : a.Upper t :=
  (a.upper_iff _).mpr (le_antisymm ((h t).trans_eq hb.call) (a.call_nonneg t))

lemma PutLE.lower (h : a.PutLE b) (hb : b.Lower t) : a.Lower t :=
  (a.lower_iff _).mpr (le_antisymm ((h t).trans_eq hb.put) (a.put_nonneg t))
end

@[simp] lemma mass_shift (s) : (a.shift s).mass = a.mass := by simp [shift]

@[simp] lemma moment_shift (s) : (a.shift s).moment = a.moment + a.mass * s := by simp [shift]

@[simp] lemma call_shift (s t) : (a.shift s).call t = a.call (t - s) := by
  rw [shift, mul_comm, call_mul, μ_dirac, integral_dirac]

@[simp] lemma put_shift (s t) : (a.shift s).put t = a.put (t - s) := by
  rw [shift, mul_comm, put_mul, μ_dirac, integral_dirac]

@[simp] lemma dev_shift (s t) : (a.shift s).dev t = a.dev (t - s) := by
  rw [← call_add_put, call_shift, put_shift, call_add_put]

@[simp] lemma shift_zero : a.shift 0 = a := by simp [shift]

@[simp] lemma shift_shift (s t) : (a.shift s).shift t = a.shift (s + t) := by
  simp [shift, mul_assoc]

lemma shift_mul_shift (s t) : a.shift s * b.shift t = (a * b).shift (s+t) := by
  unfold shift; rw [mul_mul_mul_comm, dirac_mul]

@[simp] lemma μ_shift (t) : (a.shift t).μ = a.μ.map (· + t) := Measure.conv_dirac ..

instance : NoZeroDivisors SLaw where
  eq_zero_or_eq_zero_of_mul_eq_zero h := by simpa using congrArg mass h

lemma scale_mul_scale {s t : ℝ} (h : 0 ≤ s) :
    a.scale s * b.scale t = (a * b).scale (s * t) := by
  unfold scale; rw [Real.toNNReal_mul h, mul_smul, smul_mul_assoc,
    mul_comm a, smul_mul_assoc, mul_comm b]

lemma normalize_mul : (a * b).normalize = a.normalize * b.normalize := by
  unfold SLaw.normalize
  rw [mass_mul, mul_inv, scale_mul_scale a b (inv_nonneg.mpr a.mass_nonneg)]

@[simp] lemma μ_dilate (c) : (a.dilate c).μ = a.μ.map (c * ·) := rfl

@[simp] lemma mass_dilate (c) : (a.dilate c).mass = a.mass := mass_map ..

@[simp] lemma moment_dilate (c) : (a.dilate c).moment = c * a.moment := by
  rw [dilate, moment_map]; exact integral_const_mul ..

lemma call_dilate {c : ℝ} (hc : 0 ≤ c) (t) :
    (a.dilate c).call (c * t) = c * a.call t := by
  rw [dilate, call_map, call, ← integral_const_mul]
  congr 1; funext x; rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_sub]

lemma put_dilate {c : ℝ} (hc : 0 ≤ c) (t) :
    (a.dilate c).put (c * t) = c * a.put t := by
  rw [dilate, put_map, put, ← integral_const_mul]
  congr 1; funext x; rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_sub]

lemma dev_dilate (c t) : (a.dilate c).dev (c * t) = |c| * a.dev t := by
  rw [dilate, dev_map, dev, ← integral_const_mul]
  congr 1; funext x; rw [← mul_sub, abs_mul]

@[simp] lemma dilate_mul (c) : (a * b).dilate c = a.dilate c * b.dilate c :=
  ext (Measure.map_conv_addMonoidHom (c • AddMonoidHom.id ℝ)
    (show Measurable (c * ·) by fun_prop))

lemma dilate_neg (c) : a.dilate (-c) = (a.dilate c).reflect := by
  apply SLaw.ext
  rw [μ_dilate, μ_reflect, μ_dilate, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

@[simp] lemma dilate_dilate (c d) : (a.dilate c).dilate d = a.dilate (d * c) := by
  apply SLaw.ext
  rw [μ_dilate, μ_dilate, μ_dilate, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_assoc]

@[simp] lemma dilate_one : a.dilate 1 = a := by
  apply SLaw.ext
  simp

lemma callLE_dirac (t) (h : a.mass * t ≤ a.moment) : ((dirac t).scale a.mass).CallLE a := by
  intro s
  rw [call_scale _ a.mass_nonneg, call_dirac, mul_max_of_nonneg _ _ a.mass_nonneg, mul_zero]
  exact max_le (by rw [mul_sub]; exact le_trans (sub_le_sub_right h _) (a.moment_sub_le_call s))
    (a.call_nonneg s)

lemma CallLE.cancel {a b c : SLaw} (h : a.CallLE b) (hc : c ≠ 0) (hm : c * a = c * b) : a = b := by
  have hae : ∀ᵐ x ∂c.μ, ∀ q : ℚ, b.call (q - x) - a.call (q - x) = 0 := by
    rw [ae_all_iff]
    intro q
    apply (integral_eq_zero_iff_of_nonneg _
      ((c.call_mul_int b q).sub (c.call_mul_int a q))).mp
    · rw [integral_sub' (c.call_mul_int ..) (c.call_mul_int ..),
        ← call_mul, ← call_mul, hm, sub_self]
    · intro x; exact sub_nonneg.mpr (h _)
  have : (ae c.μ).NeBot := ae_neBot.mpr fun H ↦ hc (ext H)
  obtain ⟨x, hx⟩ := hae.exists
  have heq : (fun t ↦ a.call (t - x)) = (fun t ↦ b.call (t - x)) :=
    Rat.denseRange_cast.equalizer (a.call_continuous.comp (continuous_id'.sub (continuous_const (y := x))))
      (b.call_continuous.comp (continuous_id'.sub (continuous_const (y := x))))
      (funext fun q ↦ (sub_eq_zero.mp (hx q)).symm)
  apply call_ext
  intro t; simpa using congrFun heq (t + x)

lemma eq_one_of_mul (ha : a ≠ 0) (h : a * b = a) : b = 1 := by
  have ha' := a.mass_pos.mpr ha
  have hb : b.mass = 1 := mul_left_cancel₀ ha'.ne' (by rw [← mass_mul, h, mul_one])
  have hm : b.moment = 0 := by
    have H := congrArg moment h
    rw [moment_mul, hb, mul_one, add_eq_left] at H
    exact (mul_eq_zero.mp H).resolve_left ha'.ne'
  have hc := b.callLE_dirac 0 (by simp [hm])
  rw [hb, scale, Real.toNNReal_one, one_smul, dirac_zero] at hc
  exact (hc.cancel ha (by rw [h, mul_one])).symm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
end
end
end

-- C03.Slope.BundleLaw.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Bundle
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Metric] {A B : W.C.Ob} {s t : ℝ}
namespace Bundle
variable (h : W.Bundle A)
include h

theorem slope_call (t : ℝ) : (W.slope A).call t = (W.D A).H t := h.fullOn.call t

theorem slope_put (t : ℝ) :
    (W.slope A).put t = (W.D A).H t - (W.d A - t * W.r A) := by
  rw [Coh.slope, h.fullOn.put, Deg.score, D_deg, W.deg_full]
  rfl

theorem slope_mass : (W.slope A).mass = W.r A := h.fullOn.mass

theorem slope_moment : (W.slope A).moment = W.d A :=
  h.fullOn.moment.trans (W.deg_full A)

theorem upper_iff :
    (W.slope A).Upper t ↔ ∀ ⦃X⦄, W.Reg A X → W.deg A X ≤ t * len X :=
  h.fullOn.upper_iff

theorem lower_iff :
    (W.slope A).Lower t ↔
      ∀ ⦃X⦄, W.Reg A X → t * (W.r A - len X) ≤ W.d A - W.deg A X := by
  rw [Coh.slope, h.fullOn.lower_iff, D_Reg, D_deg, W.deg_full]
  rfl
end Bundle

theorem Semi.upper (h : W.Semi A t) : (W.slope A).Upper t :=
  h.bundle.upper_iff.mpr fun _ => h.le

theorem Semi.lower (h : W.Semi A t) : (W.slope A).Lower t :=
  h.upper.lower (by rw [h.bundle.slope_moment, h.bundle.slope_mass, h.eq, mul_comm])

theorem Bundle.semi_iff (h : W.Bundle A) :
    W.Semi A t ↔ (W.slope A).Lower t ∧ (W.slope A).Upper t := by
  refine ⟨fun k => ⟨k.lower, k.upper⟩, fun ⟨hl,hu⟩ => ⟨h, ?_, fun hx => h.upper_iff.mp hu hx⟩⟩
  rw [← h.slope_moment, ← h.slope_mass, mul_comm]
  exact hu.moment.antisymm hl.moment

theorem Neutral.lower (h : W.Neutral A) : (W.slope A).Lower 0 := h.semi.lower

theorem Neutral.upper (h : W.Neutral A) : (W.slope A).Upper 0 := h.semi.upper

theorem Semi.slope_eq (h : W.Semi A t) :
    W.slope A = (SLaw.dirac t).scale (W.r A) := by
  rw [← h.bundle.slope_mass]
  exact SLaw.eq_dirac h.lower h.upper

theorem Neutral.slope_eq (h : W.Neutral A) :
    W.slope A = (1 : SLaw).scale (W.r A) :=
  h.semi.slope_eq
variable [W.TensorCompat]

theorem Semi.mul (h : W.Semi A s) (k : W.Semi B t) :
    W.Semi (A*B) (s+t) := by
  rw [(h.bundle.mul k.bundle).semi_iff, W.slope_mul h.bundle k.bundle]
  exact ⟨h.lower.mul k.lower, h.upper.mul k.upper⟩

theorem Neutral.mul (h : W.Neutral A) (k : W.Neutral B) : W.Neutral (A*B) := by
  rw [Neutral]
  simpa only [add_zero] using h.semi.mul k.semi

theorem neutral_one (W : Coh) [W.Metric] [W.TensorCompat] : W.Neutral 1 := by
  rw [Neutral, W.bundle_one.semi_iff, SLaw.lower_iff, SLaw.upper_iff]
  by_cases h : W.slope 1 = 0
  · simp [h]
  have e : W.slope 1 = 1 := SLaw.eq_one_of_mul _ _ h (by
    rw [← W.slope_mul W.bundle_one W.bundle_one, mul_one])
  simp [e]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.LawTail.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.SLaw
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
variable (a b : SLaw) {s t : ℝ}

lemma Ici_antitone : Antitone (fun t ↦ a.μ.real (Ici t)) :=
  fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)

lemma Ioi_antitone : Antitone (fun t ↦ a.μ.real (Ioi t)) :=
  fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)

lemma Ioi_le_Ici (t) : a.μ.real (Ioi t) ≤ a.μ.real (Ici t) :=
  measureReal_mono Ioi_subset_Ici_self

lemma Ici_le_Ioi (h : s < t) : a.μ.real (Ici t) ≤ a.μ.real (Ioi s) :=
  measureReal_mono (Ici_subset_Ioi.mpr h)

private lemma real_tendsto {ι : Type*} {S : ι → Set ℝ} {T : Set ℝ}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hS : ∀ i, MeasurableSet (S i)) (hT : MeasurableSet T)
    (h : ∀ x, ∀ᶠ i in l, x ∈ S i ↔ x ∈ T) :
    Tendsto (fun i ↦ a.μ.real (S i)) l (𝓝 (a.μ.real T)) := by
  classical
  suffices Tendsto (fun i ↦ ∫ x, (S i).indicator (fun _ ↦ (1 : ℝ)) x ∂a.μ)
      l (𝓝 (∫ x, T.indicator (fun _ ↦ (1 : ℝ)) x ∂a.μ)) by
    simpa only [integral_indicator_const _ (hS _), integral_indicator_const _ hT,
      smul_eq_mul, mul_one] using this
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (.of_forall fun i ↦ aestronglyMeasurable_const.indicator (hS i))
    _ (integrable_const _)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [h x] with i hi
    simp only [indicator_apply, hi]
  · filter_upwards with i
    filter_upwards with x
    rw [indicator_apply]
    split <;> simp

lemma Ici_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) := by
  apply a.real_tendsto (fun _ ↦ measurableSet_Ici) measurableSet_Ici
  intro x
  rcases lt_or_ge x t with h|h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds h)] with s hs
    exact iff_of_false hs.not_ge h.not_ge
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_true (le_trans (le_of_lt hs) h) h

lemma Ioi_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (a.Ici_left t)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)
    (.of_forall a.Ioi_le_Ici)

lemma Ioi_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) := by
  apply a.real_tendsto (fun _ ↦ measurableSet_Ioi) measurableSet_Ioi
  intro x
  rcases lt_or_ge t x with h|h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h)] with s hs
    exact iff_of_true hs h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (lt_of_le_of_lt h hs).not_gt h.not_gt

lemma Ici_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ioi_right t) tendsto_const_nhds
    (.of_forall a.Ioi_le_Ici)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)

lemma call_secant_right (t) :
    Tendsto (fun s ↦ (a.call t - a.call s) / (s - t)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ici_right t) tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).1)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).2)

lemma Ici_atTop : Tendsto (fun s ↦ a.μ.real (Ici s)) atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := a.μ)]
  apply a.real_tendsto (fun _ ↦ measurableSet_Ici) MeasurableSet.empty
  intro x
  filter_upwards [eventually_gt_atTop x] with t ht
  exact iff_of_false ht.not_ge (notMem_empty _)

lemma Ioi_atBot : Tendsto (fun s ↦ a.μ.real (Ioi s)) atBot (𝓝 a.mass) := by
  apply a.real_tendsto (fun _ ↦ measurableSet_Ioi) MeasurableSet.univ
  intro x
  filter_upwards [eventually_lt_atBot x] with t ht
  exact iff_of_true ht (mem_univ _)

lemma Ioi_atTop : Tendsto (fun s ↦ a.μ.real (Ioi s)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a.Ici_atTop
    (fun _ ↦ measureReal_nonneg) a.Ioi_le_Ici

lemma Ici_atBot : Tendsto (fun s ↦ a.μ.real (Ici s)) atBot (𝓝 a.mass) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le a.Ioi_atBot tendsto_const_nhds
    a.Ioi_le_Ici (fun _ ↦ a.measureReal_le_mass _)

lemma Ici_eq_Ioi_iff (t) : a.μ.real (Ici t) = a.μ.real (Ioi t) ↔ a.μ {t} = 0 := by
  rw [← sub_eq_zero, ← measureReal_sdiff Ioi_subset_Ici_self measurableSet_Ioi,
    measureReal_eq_zero_iff, show Ici t \ Ioi t = {t} by ext; simp]

lemma countable_atoms : {t | a.μ {t} ≠ 0}.Countable := by
  simp only [← pos_iff_ne_zero]
  apply Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _)
  intro s t h
  exact disjoint_singleton.mpr h

lemma dense_no_atom : Dense {t | a.μ {t} = 0} := by
  exact Measure.dense_of_ae (μ := volume) (ae_iff.mpr (a.countable_atoms.measure_zero volume))

lemma Iic_eq (t) : a.μ.real (Iic t) = a.mass - a.μ.real (Ioi t) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi]; rfl

lemma Iio_eq (t) : a.μ.real (Iio t) = a.mass - a.μ.real (Ici t) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici]; rfl

lemma Ici_reflect (t) : a.reflect.μ.real (Ici t) = a.mass - a.μ.real (Ioi (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ici, ← Iic_eq]
  simp [Measure.real]

lemma Ioi_reflect (t) : a.reflect.μ.real (Ioi t) = a.mass - a.μ.real (Ici (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, ← Iio_eq]
  simp [Measure.real]

lemma upper_iff_Ioi (t) : a.Upper t ↔ a.μ.real (Ioi t) = 0 := by
  rw [Upper, ae_iff, measureReal_eq_zero_iff]; simp [Ioi]

lemma lower_iff_Ici (t) : a.Lower t ↔ a.μ.real (Ici t) = a.mass := by
  rw [eq_comm, ← sub_eq_zero, ← Iio_eq, measureReal_eq_zero_iff, Lower, ae_iff]; simp [Iio]

lemma Ici_shift (s t) : (a.shift s).μ.real (Ici t) = a.μ.real (Ici (t - s)) := by
  rw [μ_shift, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  simp [Measure.real]

lemma Ioi_shift (s t) : (a.shift s).μ.real (Ioi t) = a.μ.real (Ioi (t - s)) := by
  rw [μ_shift, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  simp [Measure.real]
variable {r : ℝ}

lemma le_quant_iff (hr : r ∈ Ioo 0 a.mass) :
    t ≤ a.quant r ↔ r ≤ a.μ.real (Ici t) := by
  rw [quant, ite_eq_left (mem_Ioo.mp hr)]
  let S := {t | r ≤ a.μ.real (Ici t)}
  have hne : S.Nonempty := by
    obtain ⟨t,h⟩ := (a.Ici_atBot.eventually (eventually_gt_nhds hr.2)).exists
    exact ⟨t,h.le⟩
  have hb : BddAbove S := by
    obtain ⟨t,h⟩ := (a.Ici_atTop.eventually (eventually_lt_nhds hr.1)).exists
    exact ⟨t, fun _ hs ↦ le_of_not_ge fun h' ↦ h.not_ge (le_trans hs (a.Ici_antitone h'))⟩
  refine ⟨fun ht ↦ ?_, fun ht ↦ le_csSup hb ht⟩
  apply ge_of_tendsto (a.Ici_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup hne (lt_of_lt_of_le hs ht)
  exact le_trans hu (a.Ici_antitone hsu.le)

lemma quant_lt_iff (hr : r ∈ Ioo 0 a.mass) :
    a.quant r < t ↔ a.μ.real (Ici t) < r := by
  rw [← not_le, a.le_quant_iff hr, not_le]

lemma quant_antitone : AntitoneOn a.quant (Ioo 0 a.mass) :=
  fun _ hr _ hs hrs ↦ (a.le_quant_iff hr).mpr (hrs.trans ((a.le_quant_iff hs).mp le_rfl))

lemma quant_mem (hr : r ∈ Ioo 0 a.mass) :
    r ∈ Icc (a.μ.real (Ioi (a.quant r))) (a.μ.real (Ici (a.quant r))) := by
  refine ⟨le_of_tendsto (a.Ici_right _) ?_, (a.le_quant_iff hr).mp le_rfl⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((a.quant_lt_iff hr).mp hs).le

lemma quant_of_notMem (hr : r ∉ Ioo 0 a.mass) : a.quant r = 0 :=
  ite_eq_right (mt mem_Ioo.mpr hr)

lemma quant_left (hr : r ∈ Ioo 0 a.mass) :
    Tendsto a.quant (𝓝[<] r) (𝓝 (a.quant r)) := by
  have ev : Ioo 0 a.mass ∈ 𝓝[<] r := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [ev, self_mem_nhdsWithin] with s hs hsr
    exact hb.trans_le (a.quant_antitone hs hr (le_of_lt hsr))
  · intro b hb
    have h := eventually_gt_nhds ((a.quant_lt_iff hr).mp hb)
    filter_upwards [ev, eventually_nhdsWithin_of_eventually_nhds h] with s hs hs'
    exact (a.quant_lt_iff hs).mpr hs'

lemma quant_measurable : Measurable a.quant := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioo 0 a.mass) measurableSet_Ioo
  · exact Antitone.measurable (fun x y ↦ a.quant_antitone x.property y.property)
  · rw [show (Ioo 0 a.mass)ᶜ.domRestrict a.quant = (fun _ ↦ 0)
        from funext fun x ↦ a.quant_of_notMem x.property]
    exact measurable_const

lemma map_quant : (volume.restrict (Ioo 0 a.mass)).map a.quant = a.μ := by
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply a.quant_measurable measurableSet_Ici,
    Measure.restrict_apply (a.quant_measurable measurableSet_Ici)]
  calc
    _ = volume (Ioc 0 (a.μ.real (Ici t))) := by
      apply measure_congr
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := a.mass)] with r hr
      change (r ∈ Ioo 0 a.mass) ↔ (r ∈ Ioc 0 a.mass) at hr
      change (t ≤ a.quant r ∧ r ∈ Ioo 0 a.mass) ↔ (r ∈ Ioc _ _)
      refine ⟨fun h ↦ ⟨h.2.1,(a.le_quant_iff h.2).mp h.1⟩, fun h ↦ ?_⟩
      have hr' : r ∈ Ioo 0 a.mass := hr.mpr ⟨h.1,h.2.trans (a.measureReal_le_mass _)⟩
      exact ⟨(a.le_quant_iff hr').mpr h.2,hr'⟩
    _ = _ := by rw [Real.volume_Ioc, sub_zero, ofReal_measureReal]

lemma integral_quant {f : ℝ → ℝ} (hf : Integrable f a.μ) :
    (∫ r in Ioo 0 a.mass, f (a.quant r)) = ∫ x, f x ∂a.μ := by
  rw [← integral_map a.quant_measurable.aemeasurable _, map_quant]
  rw [map_quant]; exact hf.1

lemma integrable_quant {f : ℝ → ℝ} (hf : Integrable f a.μ) :
    Integrable (fun r ↦ f (a.quant r)) (volume.restrict (Ioo 0 a.mass)) := by
  rw [← a.map_quant] at hf
  exact (integrable_map_measure hf.1 a.quant_measurable.aemeasurable).mp hf

lemma quant_int_on : Integrable a.quant (volume.restrict (Ioo 0 a.mass)) :=
  a.integrable_quant a.integrable

lemma quant_int : Integrable a.quant volume := by
  have h : (Ioo 0 a.mass).indicator a.quant = a.quant := by
    funext r; by_cases hr : r ∈ Ioo 0 a.mass
    · exact indicator_of_mem hr _
    · rw [indicator_of_notMem hr, a.quant_of_notMem hr]
  rw [← h]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr a.quant_int_on

lemma integral_quant_full {f : ℝ → ℝ} (hf : Integrable f a.μ) (h0 : f 0 = 0) :
    (∫ r, f (a.quant r)) = ∫ x, f x ∂a.μ := by
  rw [← a.integral_quant hf]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr; rw [a.quant_of_notMem hr, h0]

lemma integral_quant_eq : (∫ r, a.quant r) = a.moment :=
  a.integral_quant_full (f := fun x => x) a.integrable rfl

lemma integral_abs_quant_eq : (∫ r, |a.quant r|) = a.dev 0 := by
  rw [a.integral_quant_full a.integrable.abs (by simp)]
  simp [dev]

lemma quant_shift (hr : r ∈ Ioo 0 a.mass) (t) :
    (a.shift t).quant r = a.quant r + t := by
  apply eq_of_forall_le_iff
  intro x
  rw [(a.shift t).le_quant_iff (by simpa), Ici_shift,
    ← a.le_quant_iff hr, sub_le_iff_le_add]
variable {a b}

lemma Upper.quant (h : a.Upper t) (hr : r ∈ Ioo 0 a.mass) : a.quant r ≤ t := by
  by_contra! hh
  have hle := (a.quant_mem hr).2.trans (a.Ici_le_Ioi hh)
  rw [(a.upper_iff_Ioi _).mp h] at hle
  exact hr.1.not_ge hle

lemma Lower.quant (h : a.Lower t) (hr : r ∈ Ioo 0 a.mass) : t ≤ a.quant r := by
  rw [a.le_quant_iff hr, (a.lower_iff_Ici _).mp h]
  exact hr.2.le

lemma TailLE.mass (h : a.TailLE b) : a.mass ≤ b.mass :=
  le_of_tendsto_of_tendsto' a.Ici_atBot b.Ici_atBot h

lemma TailLE.Ioi (h : a.TailLE b) (t) : a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  le_of_tendsto_of_tendsto' (a.Ici_right t) (b.Ici_right t) h

lemma tailLE_iff_Ioi : a.TailLE b ↔ ∀ t, a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  ⟨TailLE.Ioi, fun h t ↦ le_of_tendsto_of_tendsto' (a.Ioi_left t) (b.Ioi_left t) h⟩

lemma tailLE_of_lt
    (h : ∀ s t, s < t → a.μ.real (Ioi t) ≤ b.μ.real (Ici s)) : a.TailLE b := by
  intro t
  apply ge_of_tendsto (b.Ici_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hu'⟩ := exists_between (show s < t from hs)
  exact (a.Ici_le_Ioi hu').trans (h s u hu)

lemma TailLE.quant (h : a.TailLE b) (hr : r ∈ Ioo 0 a.mass) : a.quant r ≤ b.quant r :=
  (b.le_quant_iff ⟨hr.1,hr.2.trans_le h.mass⟩).mpr ((a.quant_mem hr).2.trans (h _))

lemma tailLE_of_quant (hm : a.mass ≤ b.mass)
    (h : ∀ r ∈ Ioo 0 a.mass, a.quant r ≤ b.quant r) : a.TailLE b := by
  intro t
  by_contra! hh
  obtain ⟨r, hr, hr'⟩ := exists_between hh
  have hra : r ∈ Ioo 0 a.mass :=
    ⟨measureReal_nonneg.trans_lt hr, hr'.trans_le (a.measureReal_le_mass _)⟩
  apply hr.not_ge
  rw [← b.le_quant_iff ⟨hra.1,hra.2.trans_le hm⟩]
  exact ((a.le_quant_iff hra).mpr hr'.le).trans (h r hra)

lemma TailLE.reflect (h : a.TailLE b) (hm : a.mass = b.mass) :
    b.reflect.TailLE a.reflect := by
  intro t; rw [Ici_reflect, Ici_reflect, hm]; exact sub_le_sub_left (h.Ioi _) _

lemma TailLE.shift (h : a.TailLE b) (hst : s ≤ t) :
    (a.shift s).TailLE (b.shift t) := by
  intro x; rw [Ici_shift, Ici_shift]
  exact (h _).trans (b.Ici_antitone (sub_le_sub_left hst _))

lemma TailLE.integral_nonneg_test (h : a.TailLE b) {f : ℝ → ℝ} (hf : Monotone f)
    (hn : ∀ x, 0 ≤ f x) (ha : Integrable f a.μ) (hb : Integrable f b.μ) :
    ∫ x, f x ∂a.μ ≤ ∫ x, f x ∂b.μ := by
  have hsub : Ioo 0 a.mass ⊆ Ioo 0 b.mass := Ioo_subset_Ioo le_rfl h.mass
  rw [← a.integral_quant ha, ← b.integral_quant hb]
  refine le_trans ?_ (setIntegral_mono_set (b.integrable_quant hb)
    (.of_forall fun _ ↦ hn _) (Eventually.of_forall hsub))
  exact setIntegral_mono_on (a.integrable_quant ha)
    (IntegrableOn.mono_set (b.integrable_quant hb) hsub) measurableSet_Ioo
    (fun _ hr ↦ hf (h.quant hr))

lemma TailLE.integral_test (h : a.TailLE b) (hm : a.mass = b.mass)
    {f : ℝ → ℝ} (hf : Monotone f) (ha : Integrable f a.μ) (hb : Integrable f b.μ) :
    ∫ x, f x ∂a.μ ≤ ∫ x, f x ∂b.μ := by
  rw [← a.integral_quant ha, ← b.integral_quant hb, ← hm]
  refine setIntegral_mono_on (a.integrable_quant ha) ?_ measurableSet_Ioo
    (fun _ hr ↦ hf (h.quant hr))
  rw [hm]; exact b.integrable_quant hb

lemma TailLE.callLE (h : a.TailLE b) : a.CallLE b := fun t ↦
  h.integral_nonneg_test (fun _ _ he ↦ max_le_max (sub_le_sub_right he _) le_rfl)
    (fun _ ↦ le_max_right ..) (a.call_int t) (b.call_int t)

lemma TailLE.putLE (h : a.TailLE b) (hm : a.mass = b.mass) : b.PutLE a := by
  simpa using (h.reflect hm).callLE.reflect

lemma TailLE.moment (h : a.TailLE b) (hm : a.mass = b.mass) : a.moment ≤ b.moment :=
  h.callLE.moment hm

lemma TailLE.eq (h : a.TailLE b) (hm : a.mass = b.mass)
    (hM : a.moment = b.moment) : a = b :=
  h.callLE.antisymm ((callLE_iff_putLE hm.symm hM.symm).mpr (h.putLE hm))

lemma TailLE.rfl : a.TailLE a := fun _ ↦ le_rfl

lemma TailLE.trans {c : SLaw} (h : a.TailLE b) (k : b.TailLE c) : a.TailLE c :=
  fun _ ↦ le_trans (h _) (k _)

lemma TailLE.antisymm (h : a.TailLE b) (k : b.TailLE a) : a = b :=
  h.callLE.antisymm k.callLE

lemma TailLE.call_sub (h : a.TailLE b) (hst : s ≤ t) :
    a.call s - a.call t ≤ b.call s - b.call t := by
  rw [call, call, call, call, ← integral_sub (a.call_int _) (a.call_int _),
    ← integral_sub (b.call_int _) (b.call_int _)]
  refine h.integral_nonneg_test ?_ ?_
    ((a.call_int _).sub (a.call_int _)) ((b.call_int _).sub (b.call_int _))
  · intro x y hxy; grind
  · intro x; exact sub_nonneg.mpr (max_le_max (sub_le_sub_left hst x) le_rfl)

lemma tailLE_iff_call_sub : a.TailLE b ↔
    ∀ s t, s ≤ t → a.call s - a.call t ≤ b.call s - b.call t := by
  refine ⟨fun h _ _ ↦ h.call_sub, fun h t ↦ ?_⟩
  apply le_of_tendsto_of_tendsto (a.call_secant_left t) (b.call_secant_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_le_div_of_nonneg_right (h _ _ (le_of_lt hs)) (sub_nonneg.mpr (le_of_lt hs))

lemma TailLE.add {c d : SLaw} (h : a.TailLE b) (k : c.TailLE d) :
    (a + c).TailLE (b + d) := by
  intro t
  simp only [μ_add, Measure.real, Measure.add_apply, ENNReal.toReal_add
    (measure_ne_top _ _) (measure_ne_top _ _)]
  exact add_le_add (h t) (k t)

lemma TailLE.smul (h : a.TailLE b) (c : ℝ≥0) : (c • a).TailLE (c • b) := by
  intro t
  simp only [μ_smul, measureReal_nnreal_smul_apply]
  exact mul_le_mul_of_nonneg_left (h t) c.coe_nonneg

lemma TailLE.mul_left (h : a.TailLE b) (c : SLaw) : (c * a).TailLE (c * b) := by
  rw [tailLE_iff_call_sub]
  intro s t hst
  rw [call_mul, call_mul, call_mul, call_mul,
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..),
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..)]
  exact integral_mono ((c.call_mul_int ..).sub (c.call_mul_int ..))
    ((c.call_mul_int ..).sub (c.call_mul_int ..))
    (fun _ ↦ h.call_sub (sub_le_sub_right hst _))

lemma TailLE.mul_right (h : a.TailLE b) (c : SLaw) : (a * c).TailLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left c

lemma TailLE.mul {c d : SLaw} (h : a.TailLE b) (k : c.TailLE d) :
    (a * c).TailLE (b * d) :=
  (h.mul_right _).trans (k.mul_left _)
variable (a b)

lemma real_mul {S : Set ℝ} (hS : MeasurableSet S) :
    (a * b).μ.real S = ∫ x, b.μ.real ((x + ·) ⁻¹' S) ∂a.μ := by
  classical
  have hi := (integrable_const (μ := (a * b).μ) (1 : ℝ)).indicator hS
  have H (x : ℝ) : (∫ y, S.indicator (fun _ ↦ (1 : ℝ)) (x + y) ∂b.μ) =
      b.μ.real ((x + ·) ⁻¹' S) := by
    simp only [show ∀ y, S.indicator (fun _ ↦ (1 : ℝ)) (x + y) =
        ((x + ·) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) y by simp [indicator_apply]]
    rw [integral_indicator_const _ (hS.preimage (by fun_prop)), smul_eq_mul, mul_one]
  have E := a.integral_mul_iter b hi
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one] at E
  simpa only [H] using E

lemma Ici_mul (t) : (a * b).μ.real (Ici t) = ∫ x, b.μ.real (Ici (t - x)) ∂a.μ := by
  rw [real_mul _ _ measurableSet_Ici]; simp

lemma Ioi_mul (t) : (a * b).μ.real (Ioi t) = ∫ x, b.μ.real (Ioi (t - x)) ∂a.μ := by
  rw [real_mul _ _ measurableSet_Ioi]; simp

lemma restrict_add (S) : (a + b).restrict S = a.restrict S + b.restrict S :=
  ext (Measure.restrict_add ..)

lemma restrict_eq_self {S} (h : ∀ᵐ x ∂a.μ, x ∈ S) : a.restrict S = a :=
  ext (Measure.restrict_eq_self_of_ae_mem h)
variable {a b}

lemma restrict_Ici_add (ha : a.Lower t)
    (hm : (a + b).μ.real (Ici t) ≤ a.mass) : (a + b).restrict (Ici t) = a := by
  rw [← mass_restrict, restrict_add, a.restrict_eq_self (S := Ici t) ha, mass_add] at hm
  have hz : b.restrict (Ici t) = 0 := (mass_eq_zero _).mp
    (le_antisymm (by linarith) (mass_nonneg _))
  rw [restrict_add, a.restrict_eq_self (S := Ici t) ha, hz, add_zero]

lemma restrict_Ioi_add (hb : b.Upper t)
    (hm : a.mass ≤ (a + b).μ.real (Ioi t)) : (a + b).restrict (Ioi t) = a := by
  have hz : b.restrict (Ioi t) = 0 := by rwa [← mass_eq_zero, mass_restrict, ← upper_iff_Ioi]
  rw [← mass_restrict, restrict_add, hz, add_zero] at hm
  rw [restrict_add, hz, add_zero]
  have e := a.restrict_add_compl (S := Ioi t) measurableSet_Ioi
  rw [← congrArg mass e, mass_add] at hm
  have hz' : a.restrict (Ioi t)ᶜ = 0 := (mass_eq_zero _).mp
    (le_antisymm (by linarith) (mass_nonneg _))
  rwa [hz', add_zero] at e

lemma Lower.mass_le_Ici_add (ha : a.Lower t) (b : SLaw) :
    a.mass ≤ (a + b).μ.real (Ici t) := by
  rw [← mass_restrict, restrict_add, a.restrict_eq_self (S := Ici t) ha, mass_add]
  exact le_add_of_nonneg_right (mass_nonneg _)

lemma Upper.Ioi_add_le_mass (hb : b.Upper t) (a : SLaw) :
    (a + b).μ.real (Ioi t) ≤ a.mass := by
  rw [← mass_restrict, restrict_add, mass_add, mass_restrict, mass_restrict,
    (b.upper_iff_Ioi _).mp hb, add_zero]
  exact a.measureReal_le_mass _
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
end
end
end

-- C03.Slope.LawTopology.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
variable (a b : SLaw) {s t : ℝ}
variable {ι : Type*} {l : Filter ι} {f : ι → SLaw} {a b}
open Topology

namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
lemma tendsto_iff : Tendsto f l (𝓝 a) ↔
    (∀ t, Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t))) ∧
    (∀ t, Tendsto (fun i ↦ (f i).put t) l (𝓝 (a.put t))) := by
  have he : IsInducing (fun a : SLaw ↦ (a.call, a.put)) := ⟨rfl⟩
  rw [he.tendsto_nhds_iff]
  exact ⟨fun h ↦ ⟨tendsto_pi_nhds.mp (h.fst_nhds : _), tendsto_pi_nhds.mp (h.snd_nhds : _)⟩,
    fun h ↦ (tendsto_pi_nhds.mpr h.1).prodMk_nhds (tendsto_pi_nhds.mpr h.2)⟩

end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
section
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slCall (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t)) :=
  (tendsto_iff.mp h).1 t

lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slPut (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i ↦ (f i).put t) l (𝓝 (a.put t)) :=
  (tendsto_iff.mp h).2 t

lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slDev (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i ↦ (f i).dev t) l (𝓝 (a.dev t)) := by
  simpa only [call_add_put] using (h.slCall t).add (h.slPut t)

lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slMoment (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).moment) l (𝓝 a.moment) := by
  simpa only [← moment_eq] using (h.slCall 0).sub (h.slPut 0)

lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slMass (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).mass) l (𝓝 a.mass) := by
  simpa only [parity, mul_one, sub_sub_cancel] using h.slMoment.sub ((h.slCall 1).sub (h.slPut 1))

lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slCall₂ (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ (f i).call (g i)) l (𝓝 (a.call t)) := by
  apply (h.slCall t).congr_dist
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ (f i).call_lip t (g i)) ?_
  simpa using h.slMass.mul ((tendsto_const_nhds (x := t)).sub hg).abs

lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slPut₂ (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ (f i).put (g i)) l (𝓝 (a.put t)) := by
  apply (h.slPut t).congr_dist
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ (f i).put_lip t (g i)) ?_
  simpa using h.slMass.mul ((tendsto_const_nhds (x := t)).sub hg).abs

lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slDev₂ (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) :
    Tendsto (fun i ↦ (f i).dev (g i)) l (𝓝 (a.dev t)) := by
  apply (h.slDev t).congr_dist
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ (f i).dev_lip t (g i)) ?_
  simpa using h.slMass.mul ((tendsto_const_nhds (x := t)).sub hg).abs

end
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
lemma tendsto_of_call (hm : Tendsto (fun i ↦ (f i).mass) l (𝓝 a.mass))
    (hM : Tendsto (fun i ↦ (f i).moment) l (𝓝 a.moment))
    (hc : ∀ t, Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t))) :
    Tendsto f l (𝓝 a) := by
  refine tendsto_iff.mpr ⟨hc, fun t ↦ ?_⟩
  simp only [put_eq]
  exact (hc t).sub (hM.sub (hm.mul_const t))

lemma continuous_mass : Continuous mass :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_id.slMass

lemma continuous_moment : Continuous moment :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_id.slMoment

lemma continuous_call (t) : Continuous (fun a : SLaw ↦ a.call t) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_id.slCall t

lemma continuous_call₂ {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).call (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf.tendsto x).slCall₂ (hg.tendsto x)

lemma continuous_put (t) : Continuous (fun a : SLaw ↦ a.put t) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_id.slPut t

lemma continuous_put₂ {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).put (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf.tendsto x).slPut₂ (hg.tendsto x)

lemma continuous_dev (t) : Continuous (fun a : SLaw ↦ a.dev t) :=
  continuous_iff_continuousAt.mpr fun _ ↦ tendsto_id.slDev t

lemma continuous_dev₂ {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).dev (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf.tendsto x).slDev₂ (hg.tendsto x)

lemma tendsto_of_dense_antitone {g : ι → ℝ → ℝ} {G : ℝ → ℝ} {s : Set ℝ}
    (hg : ∀ i, Antitone (g i)) (hs : Dense s)
    (ht : ContinuousAt G t)
    (h : ∀ r ∈ s, Tendsto (fun i ↦ g i r) l (𝓝 (G r))) :
    Tendsto (fun i ↦ g i t) l (𝓝 (G t)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨U,hU,ho,htU⟩ := mem_nhds_iff.mp (ht.eventually (eventually_gt_nhds hb))
    obtain ⟨x,hxS,hxU,hx⟩ := hs.exists_mem_open (ho.inter (isOpen_Ioi (a := t)))
      (((frequently_gt_nhds t).and_eventually (ho.eventually_mem htU)).mono
        (fun _ hx ↦ ⟨hx.2,hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_gt_nhds (hU hxU))] with i hi
    exact hi.trans_le (hg i (le_of_lt hx))
  · intro b hb
    obtain ⟨U,hU,ho,htU⟩ := mem_nhds_iff.mp (ht.eventually (eventually_lt_nhds hb))
    obtain ⟨x,hxS,hxU,hx⟩ := hs.exists_mem_open (ho.inter (isOpen_Iio (a := t)))
      (((frequently_lt_nhds t).and_eventually (ho.eventually_mem htU)).mono
        (fun _ hx ↦ ⟨hx.2,hx.1⟩) |>.exists)
    filter_upwards [(h x hxS).eventually (eventually_lt_nhds (hU hxU))] with i hi
    exact (hg i (le_of_lt hx)).trans_lt hi

lemma tendsto_call_of_dense {s : Set ℝ} (hs : Dense s)
    (h : ∀ r ∈ s, Tendsto (fun i ↦ (f i).call r) l (𝓝 (a.call r))) (t) :
    Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t)) :=
  tendsto_of_dense_antitone (fun i ↦ (f i).call_antitone) hs a.call_continuous.continuousAt h

lemma tendsto_of_dense {s : Set ℝ} (hs : Dense s)
    (hc : ∀ r ∈ s, Tendsto (fun i ↦ (f i).call r) l (𝓝 (a.call r)))
    (hp : ∀ r ∈ s, Tendsto (fun i ↦ (f i).put r) l (𝓝 (a.put r))) :
    Tendsto f l (𝓝 a) := by
  refine tendsto_iff.mpr ⟨tendsto_call_of_dense hs hc, fun t ↦ ?_⟩
  have H := tendsto_of_dense_antitone (g := fun i x ↦ -(f i).put x) (G := fun x ↦ -a.put x)
    (fun i _ _ h ↦ neg_le_neg ((f i).put_monotone h)) hs
    (a.put_continuous.neg.continuousAt (x := t)) (fun r hr ↦ (hp r hr).neg)
  simpa using H.neg

lemma isEmbedding_rat :
    IsEmbedding (fun a : SLaw ↦ fun q : ℚ ↦ (a.call q, a.put q)) := by
  let F := fun a : SLaw ↦ fun q : ℚ ↦ (a.call q, a.put q)
  change IsEmbedding F
  constructor
  · rw [isInducing_iff_nhds]
    intro a
    apply le_antisymm
    · exact map_le_iff_le_comap.mp (show Tendsto F (𝓝 a) _ from
        tendsto_pi_nhds.mpr fun q ↦ (tendsto_id.slCall q).prodMk_nhds (tendsto_id.slPut q))
    · rw [← tendsto_id']
      have h : Tendsto F (comap F (𝓝 (F a))) (𝓝 (F a)) := tendsto_comap
      apply tendsto_of_dense Rat.denseRange_cast
      · rintro _ ⟨q,rfl⟩; exact ((tendsto_pi_nhds.mp h q).fst_nhds : _)
      · rintro _ ⟨q,rfl⟩; exact ((tendsto_pi_nhds.mp h q).snd_nhds : _)
  · intro a b h
    apply call_ext
    exact congrFun (Rat.denseRange_cast.equalizer a.call_continuous b.call_continuous
      (funext (fun q ↦ congrArg Prod.fst (congrFun h q))))

instance : SecondCountableTopology SLaw := isEmbedding_rat.secondCountableTopology

instance : TopologicalSpace.MetrizableSpace SLaw := isEmbedding_rat.metrizableSpace

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → SLaw} :
    Continuous f ↔ (∀ t, Continuous (fun x ↦ (f x).call t)) ∧
      (∀ t, Continuous (fun x ↦ (f x).put t)) :=
  ⟨fun h ↦ ⟨fun _ ↦ (continuous_call _).comp h, fun _ ↦ (continuous_put _).comp h⟩,
    fun h ↦ continuous_iff_continuousAt.mpr fun x ↦ tendsto_iff.mpr
      ⟨fun t ↦ (h.1 t).tendsto x, fun t ↦ (h.2 t).tendsto x⟩⟩

instance : ContinuousAdd SLaw where
  continuous_add := by
    rw [continuous_iff]
    simp only [call_add, put_add]
    exact ⟨fun t => ((continuous_call t).comp continuous_fst).add ((continuous_call t).comp continuous_snd), fun t => ((continuous_put t).comp continuous_fst).add ((continuous_put t).comp continuous_snd)⟩

instance : ContinuousSMul ℝ≥0 SLaw where
  continuous_smul := by
    rw [continuous_iff]
    simp only [call_smul, put_smul]
    exact ⟨fun t => (by fun_prop : Continuous (fun x : ℝ≥0 × SLaw => (x.1 : ℝ))).mul ((continuous_call t).comp continuous_snd), fun t => (by fun_prop : Continuous (fun x : ℝ≥0 × SLaw => (x.1 : ℝ))).mul ((continuous_put t).comp continuous_snd)⟩

lemma continuous_dirac : Continuous dirac := by
  rw [continuous_iff]
  simp only [call_dirac, put_dirac]
  constructor <;> intros <;> fun_prop

lemma continuous_reflect : Continuous reflect := by
  rw [continuous_iff]
  simp only [call_reflect, put_reflect]
  exact ⟨fun _ ↦ continuous_put _, fun _ ↦ continuous_call _⟩

lemma continuous_shift {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).shift (g x)) := by
  rw [continuous_iff]
  simp only [call_shift, put_shift]
  exact ⟨fun t => continuous_call₂ hf (continuous_const.sub hg), fun t => continuous_put₂ hf (continuous_const.sub hg)⟩

lemma continuous_scale {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).scale (g x)) := by
  unfold scale; fun_prop

private lemma tendstoOp {R S T : Type*} [TopologicalSpace R] [TopologicalSpace S] [TopologicalSpace T]
    (op : R → S → T) (hc : Continuous (fun p : R × S => op p.1 p.2))
    {r : R} {s : S} {u : ι → R} {v : ι → S}
    (h : Tendsto u l (𝓝 r)) (k : Tendsto v l (𝓝 s)) :
    Tendsto (fun i => op (u i) (v i)) l (𝓝 (op r s)) :=
  (hc.tendsto (r,s)).comp (h.prodMk_nhds k)

end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
section
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slShift (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) : Tendsto (fun i ↦ (f i).shift (g i)) l (𝓝 (a.shift t)) :=
  tendstoOp shift (continuous_shift continuous_fst continuous_snd) h hg

lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slScale (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) : Tendsto (fun i ↦ (f i).scale (g i)) l (𝓝 (a.scale t)) :=
  tendstoOp scale (continuous_scale continuous_fst continuous_snd) h hg

lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slNormalize (h : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun i ↦ (f i).normalize) l (𝓝 a.normalize) :=
  h.slScale (h.slMass.inv₀ (a.mass_pos.mpr ha).ne')
end
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
section
variable {X : Type*} [TopologicalSpace X] {f g : X → SLaw} {u : X → ℝ}

lemma isClosed_upper (hf : Continuous f) (hu : Continuous u) :
    IsClosed {x | (f x).Upper (u x)} := by
  simp only [upper_iff]; exact isClosed_eq (continuous_call₂ hf hu) continuous_const

lemma isClosed_lower (hf : Continuous f) (hu : Continuous u) :
    IsClosed {x | (f x).Lower (u x)} := by
  simp only [lower_iff]; exact isClosed_eq (continuous_put₂ hf hu) continuous_const

lemma isClosed_callLE (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | (f x).CallLE (g x)} := by
  simp only [CallLE, ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le ((continuous_call t).comp hf)
    ((continuous_call t).comp hg)

lemma isClosed_putLE (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | (f x).PutLE (g x)} := by
  simp only [PutLE, ofPred_forall]
  exact isClosed_iInter fun t ↦ isClosed_le ((continuous_put t).comp hf)
    ((continuous_put t).comp hg)

lemma isClosed_tailLE (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | (f x).TailLE (g x)} := by
  simp only [tailLE_iff_call_sub, ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le (((continuous_call _).comp hf).sub ((continuous_call _).comp hf)) (((continuous_call _).comp hg).sub ((continuous_call _).comp hg))
end
section
variable [l.NeBot] {g : ι → SLaw} {u : ι → ℝ}

lemma upper_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto u l (𝓝 t))
    (h : ∀ᶠ i in l, (f i).Upper (u i)) : a.Upper t :=
  (isClosed_upper continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

lemma lower_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto u l (𝓝 t))
    (h : ∀ᶠ i in l, (f i).Lower (u i)) : a.Lower t :=
  (isClosed_lower continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

lemma tailLE_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, (f i).TailLE (g i)) : a.TailLE b :=
  (isClosed_tailLE continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

lemma callLE_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, (f i).CallLE (g i)) : a.CallLE b :=
  (isClosed_callLE continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h

lemma putLE_of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (h : ∀ᶠ i in l, (f i).PutLE (g i)) : a.PutLE b :=
  (isClosed_putLE continuous_fst continuous_snd).mem_of_tendsto (hf.prodMk_nhds hg) h
end

lemma eventually_Ici_lt (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) {r : ℝ} (hr : a.μ.real (Ici t) < r) :
    ∀ᶠ i in l, (f i).μ.real (Ici (g i)) < r := by
  obtain ⟨s, hsr, hst⟩ := (((a.call_secant_left t).eventually (eventually_lt_nhds hr)).and
    (eventually_mem_nhdsWithin)).exists
  have hst' : s < t := hst
  have hsec := ((h.slCall s).sub (h.slCall₂ hg)).div (hg.sub_const s) (sub_pos.mpr hst').ne'
  filter_upwards [hsec.eventually (eventually_lt_nhds hsr),
    hg.eventually (eventually_gt_nhds hst')] with i hi hi'
  exact ((f i).call_secant hi').1.trans_lt hi

lemma eventually_lt_Ioi (h : Tendsto f l (𝓝 a)) {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 t)) {r : ℝ} (hr : r < a.μ.real (Ioi t)) :
    ∀ᶠ i in l, r < (f i).μ.real (Ioi (g i)) := by
  obtain ⟨s, hsr, hts⟩ := (((a.call_secant_right t).eventually (eventually_gt_nhds hr)).and
    (eventually_mem_nhdsWithin)).exists
  have hts' : t < s := hts
  have hsec := ((h.slCall₂ hg).sub (h.slCall s)).div (hg.const_sub s) (sub_pos.mpr hts').ne'
  filter_upwards [hsec.eventually (eventually_gt_nhds hsr),
    hg.eventually (eventually_lt_nhds hts')] with i hi hi'
  exact hi.trans_le ((f i).call_secant hi').2

lemma tendsto_Ici (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).μ.real (Ici (g i))) l (𝓝 (a.μ.real (Ici t))) := by
  refine tendsto_order.mpr ⟨fun r hr ↦ ?_, fun _ ↦ eventually_Ici_lt h hg⟩
  rw [(a.Ici_eq_Ioi_iff _).mpr ht] at hr
  filter_upwards [eventually_lt_Ioi h hg hr] with i hi
  exact hi.trans_le ((f i).Ioi_le_Ici _)

lemma tendsto_Ioi (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).μ.real (Ioi (g i))) l (𝓝 (a.μ.real (Ioi t))) := by
  refine tendsto_order.mpr ⟨fun _ ↦ eventually_lt_Ioi h hg, fun r hr ↦ ?_⟩
  rw [← (a.Ici_eq_Ioi_iff _).mpr ht] at hr
  filter_upwards [eventually_Ici_lt h hg hr] with i hi
  exact ((f i).Ioi_le_Ici _).trans_lt hi

lemma call_restrict_Ici (a : SLaw) (t s : ℝ) :
    (a.restrict (Ici t)).call s = a.call (max s t) + a.μ.real (Ici t) * max (t - s) 0 := by
  rw [call, μ_restrict, ← integral_indicator measurableSet_Ici,
    call, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici,
    ← integral_add (a.call_int _) ((integrable_const _).indicator measurableSet_Ici)]
  congr 1; funext; simp [indicator_apply]; grind

lemma moment_restrict_Ici (a : SLaw) (t : ℝ) :
    (a.restrict (Ici t)).moment = a.call t + a.μ.real (Ici t) * t := by
  have := (a.restrict (Ici t)).parity t
  rw [(a.lower_restrict_Ici t).put, call_restrict_Ici, mass_restrict] at this
  simp only [max_self, sub_self, mul_zero, add_zero, sub_zero] at this
  linarith

lemma tendsto_restrict_Ici (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).restrict (Ici (g i))) l (𝓝 (a.restrict (Ici t))) := by
  have hm := tendsto_Ici h hg ht
  apply tendsto_of_call
  · simpa only [mass_restrict]
  · simp only [moment_restrict_Ici]
    exact (h.slCall₂ hg).add (hm.mul hg)
  · intro s
    simp only [call_restrict_Ici]
    exact (h.slCall₂ (tendsto_const_nhds.max hg)).add
      (hm.mul ((hg.sub_const s).max tendsto_const_nhds))

lemma call_restrict_Ioi (a : SLaw) (t s : ℝ) :
    (a.restrict (Ioi t)).call s = a.call (max s t) + a.μ.real (Ioi t) * max (t - s) 0 := by
  rw [call, μ_restrict, ← integral_indicator measurableSet_Ioi,
    call, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ioi,
    ← integral_add (a.call_int _) ((integrable_const _).indicator measurableSet_Ioi)]
  congr 1; funext; simp [indicator_apply]; grind

lemma moment_restrict_Ioi (a : SLaw) (t : ℝ) :
    (a.restrict (Ioi t)).moment = a.call t + a.μ.real (Ioi t) * t := by
  have := (a.restrict (Ioi t)).parity t
  rw [(show (a.restrict (Ioi t)).Lower t from
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ hx ↦ le_of_lt hx)).put, call_restrict_Ioi, mass_restrict] at this
  simp only [max_self, sub_self, mul_zero, add_zero, sub_zero] at this
  linarith

lemma tendsto_restrict_Ioi (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).restrict (Ioi (g i))) l (𝓝 (a.restrict (Ioi t))) := by
  have hm := tendsto_Ioi h hg ht
  apply tendsto_of_call
  · simpa only [mass_restrict]
  · simp only [moment_restrict_Ioi]
    exact (h.slCall₂ hg).add (hm.mul hg)
  · intro s
    simp only [call_restrict_Ioi]
    exact (h.slCall₂ (tendsto_const_nhds.max hg)).add
      (hm.mul ((hg.sub_const s).max tendsto_const_nhds))

lemma tendsto_add_cancel_left {g : ι → SLaw} (h : Tendsto f l (𝓝 a))
    (h' : Tendsto (fun i ↦ f i + g i) l (𝓝 (a + b))) : Tendsto g l (𝓝 b) := by
  rw [tendsto_iff]
  constructor
  · intro t; simpa using (h'.slCall t).sub (h.slCall t)
  · intro t; simpa using (h'.slPut t).sub (h.slPut t)

lemma tendsto_restrict_compl {S : ι → Set ℝ} {s : Set ℝ}
    (h : Tendsto f l (𝓝 a)) (hS : ∀ i, MeasurableSet (S i)) (hs : MeasurableSet s)
    (h' : Tendsto (fun i ↦ (f i).restrict (S i)) l (𝓝 (a.restrict s))) :
    Tendsto (fun i ↦ (f i).restrict (S i)ᶜ) l (𝓝 (a.restrict sᶜ)) :=
  tendsto_add_cancel_left h' (by
    simpa only [restrict_add_compl _ (hS _), restrict_add_compl _ hs])

lemma tendsto_restrict_Iic (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).restrict (Iic (g i))) l (𝓝 (a.restrict (Iic t))) := by
  simpa using tendsto_restrict_compl h (fun _ ↦ measurableSet_Ioi) measurableSet_Ioi
    (tendsto_restrict_Ioi h hg ht)

lemma tendsto_restrict_Iio (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} (hg : Tendsto g l (𝓝 t))
    (ht : a.μ {t} = 0) :
    Tendsto (fun i ↦ (f i).restrict (Iio (g i))) l (𝓝 (a.restrict (Iio t))) := by
  simpa using tendsto_restrict_compl h (fun _ ↦ measurableSet_Ici) measurableSet_Ici
    (tendsto_restrict_Ici h hg ht)

lemma call_error (a : SLaw) (s t) :
    |a.call s - a.mass * max (t - s) 0| ≤ a.dev t := by
  rw [call, mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub (a.call_int _) (integrable_const _), ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm ..).trans
  refine integral_mono ((a.call_int _).sub (integrable_const _)).norm (a.dev_int _) ?_
  intro x
  simp only [Real.norm_eq_abs]
  exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [sub_sub_sub_cancel_right])

lemma tendsto_dirac_scale {m : ℝ} (hm : 0 ≤ m)
    (h : Tendsto (fun i ↦ (f i).mass) l (𝓝 m))
    (hd : Tendsto (fun i ↦ (f i).dev t) l (𝓝 0)) :
    Tendsto f l (𝓝 ((dirac t).scale m)) := by
  apply tendsto_of_call
  · simpa [mass_scale _ hm]
  · rw [moment_scale _ hm, moment_dirac]
    apply (h.mul_const t).congr_dist
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hd
    intro i
    rw [dist_comm, Real.dist_eq]
    exact (f i).le_dev t
  · intro s
    rw [call_scale _ hm, call_dirac]
    apply (h.mul_const _).congr_dist
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hd
    intro i
    rw [dist_comm, Real.dist_eq]
    exact (f i).call_error s t

lemma tendsto_zero (h : Tendsto (fun i ↦ (f i).mass) l (𝓝 0))
    (hd : Tendsto (fun i ↦ (f i).dev t) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by simpa [scale] using tendsto_dirac_scale le_rfl h hd

lemma tendsto_dirac (h : Tendsto (fun i ↦ (f i).mass) l (𝓝 1))
    (hd : Tendsto (fun i ↦ (f i).dev t) l (𝓝 0)) :
    Tendsto f l (𝓝 (dirac t)) := by simpa [scale] using tendsto_dirac_scale zero_le_one h hd
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
end
end
end
