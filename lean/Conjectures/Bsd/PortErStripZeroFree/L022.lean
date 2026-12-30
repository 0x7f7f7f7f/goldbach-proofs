import Conjectures.Bsd.PortErStripZeroFree.L011
import Conjectures.Bsd.PortErStripZeroFree.L015

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Graphs/Bump.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology MeasureTheory Set Function Metric

structure Agreement (Z : Flow) where
  s : Z → ℝ → ℝ
  γ : ℝ
  t₁ : ℝ
  C₀ : ℝ
  t₁_pos : 0 < t₁
  t₁_lt : t₁ < γ
  γ_le_one : γ ≤ 1
  C₀_pos : 0 < C₀
  s_nonneg (σ h) : 0 ≤ s σ h
  s_le (σ h) : s σ h ≤ γ
  antitone_s (σ) : Antitone (s σ)
  exists_lt_s {σ t h} : t < s σ h → ∃ h' > h, t < s σ h'
  s_eq_iff {σ} : s σ 0 = γ ↔ σ = 1
  dist_le_one {σ} : t₁ < s σ 0 → dist σ 1 ≤ 1
  s_near : ∀ ε > 0, ∃ δ > 0, ∀ σ σ', dist σ σ' < δ → ∀ h, s σ h ≤ s σ' h + ε
  lintegral_le : ∫⁻ σ, ∫⁻ h in Ioi 0, .ofReal (s σ h - t₁) ≤ .ofReal C₀

namespace Agreement
variable {Z : Flow} (S : Agreement Z) {t t' a : ℝ} {σ : Z}

def q (t : ℝ) (σ : Z) : ℝ := sInf {h | 0 ≤ h ∧ S.s σ h ≤ t}

def bump (t : ℝ) (σ : Z) : ℝ := ∫ h in Ioi 0, max (S.s σ h - t) 0

theorem continuous_s (h : ℝ) : Continuous fun σ => S.s σ h := Metric.continuous_iff.2 fun σ ε hε =>
  let ⟨δ, hδ, e⟩ := S.s_near _ (half_pos hε)
  ⟨δ, hδ, fun σ' d => abs_lt.2 ⟨by linarith [e σ σ' (dist_comm σ σ' ▸ d) h], by linarith [e σ' σ d h]⟩⟩

theorem measurable_s {α : Type*} [MeasurableSpace α] {σ : α → Z} {h : α → ℝ} (m : Measurable σ) (m' : Measurable h) :
    Measurable fun x => S.s (σ x) (h x) := by
  refine measurable_of_Ioi fun t => ?_
  convert MeasurableSet.iUnion fun r : ℚ => (m' (measurableSet_Iio (a := (r : ℝ)))).inter ((S.continuous_s r).measurable.comp m (measurableSet_Ioi (a := t)))
  ext x; simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_Iio, comp]
  refine ⟨fun l => ?_, fun ⟨r, l, k⟩ => k.trans_le (S.antitone_s _ l.le)⟩
  obtain ⟨b, hb, l⟩ := S.exists_lt_s l
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hb
  exact ⟨r, h1, l.trans_le (S.antitone_s _ h2.le)⟩

@[simp] theorem s_one : S.s 1 0 = S.γ := S.s_eq_iff.2 rfl

theorem exists_bound (ht : S.t₁ < t) : ∃ H > 0, ∀ σ, S.s σ H ≤ t := by
  have hε := half_pos (sub_pos.2 ht)
  obtain ⟨δ, hδ, e⟩ := S.s_near _ hε
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := .ofReal ((t - S.t₁) / 2) * volume (ball (1 : Z) δ)) (b := .ofReal S.C₀)
    (mul_ne_zero (ENNReal.ofReal_pos.2 hε).ne' (measure_ball_pos _ _ hδ).ne') (by simp)
  refine ⟨n, Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)), fun σ => not_lt.1 fun l => hn.not_ge (le_trans ?_ S.lintegral_le)⟩
  calc _ = ∫⁻ _ in ball σ δ, ∫⁻ _ in Ioc (0 : ℝ) n, .ofReal ((t - S.t₁) / 2) := by
        rw [← measure_preimage_mul_right volume σ⁻¹]; simp; ring
    _ ≤ _ := le_trans (setLIntegral_mono' measurableSet_ball fun σ' d => le_trans (setLIntegral_mono' measurableSet_Ioc fun h m =>
        ENNReal.ofReal_le_ofReal (by linarith [e σ σ' (mem_ball'.1 d) h, S.antitone_s σ m.2])) (lintegral_mono_set Ioc_subset_Ioi_self))
        (setLIntegral_le_lintegral _ _)

@[simp] theorem q_nonneg (t σ) : 0 ≤ S.q t σ := Real.sInf_nonneg fun _ h => h.1
theorem q_le (ha : 0 ≤ a) (h : S.s σ a ≤ t) : S.q t σ ≤ a := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ha, h⟩

theorem lt_q_iff (ht : S.t₁ < t) (ha : 0 ≤ a) : a < S.q t σ ↔ t < S.s σ a := by
  refine ⟨fun l => not_le.1 fun h => (S.q_le ha h).not_gt l, fun l => ?_⟩
  obtain ⟨b, hb, l⟩ := S.exists_lt_s l
  obtain ⟨H, hH, e⟩ := S.exists_bound ht
  exact hb.trans_le (le_csInf ⟨H, hH.le, e σ⟩ fun c h => ((S.antitone_s σ).reflect_lt (h.2.trans_lt l)).le)

theorem q_le_iff (ht : S.t₁ < t) (ha : 0 ≤ a) : S.q t σ ≤ a ↔ S.s σ a ≤ t := le_iff_le_iff_lt_iff_lt.2 (S.lt_q_iff ht ha)
theorem s_q_le (ht : S.t₁ < t) (σ) : S.s σ (S.q t σ) ≤ t := (S.q_le_iff ht (by simp)).1 le_rfl
theorem q_pos_iff (ht : S.t₁ < t) : 0 < S.q t σ ↔ t < S.s σ 0 := S.lt_q_iff ht le_rfl
theorem q_one_pos (ht : S.t₁ < t) (l : t < S.γ) : 0 < S.q t 1 := (S.q_pos_iff ht).2 (by simpa)
theorem q_eq_zero (l : S.s σ 0 ≤ t) : S.q t σ = 0 := (S.q_le le_rfl l).antisymm (by simp)
theorem q_anti (ht : S.t₁ < t) (l : t ≤ t') (σ) : S.q t' σ ≤ S.q t σ := S.q_le (by simp) ((S.s_q_le ht σ).trans l)
theorem antitoneOn_q (σ) : AntitoneOn (S.q · σ) (Ioi S.t₁) := fun _ h _ _ l => S.q_anti h l σ

theorem exists_q_le (ht : S.t₁ < t) : ∃ H > 0, ∀ t' ≥ t, ∀ σ, S.q t' σ ≤ H :=
  let ⟨H, h, e⟩ := S.exists_bound ht; ⟨H, h, fun _ l σ => S.q_le h.le ((e σ).trans l)⟩

theorem lowerSemicontinuous_q (ht : S.t₁ < t) : LowerSemicontinuous (S.q t) := fun σ a l => by
  obtain ha | ha := lt_or_ge a 0
  · exact .of_forall fun _ => ha.trans_le (by simp)
  · exact (((S.continuous_s a).tendsto σ).eventually_const_lt ((S.lt_q_iff ht ha).1 l)).mono fun _ => (S.lt_q_iff ht ha).2

theorem measurable_q (ht : S.t₁ < t) : Measurable (S.q t) := (S.lowerSemicontinuous_q ht).measurable

theorem support_q (ht : S.t₁ < t) : support (S.q t) = {σ | t < S.s σ 0} :=
  ext fun σ => (S.q_nonneg t σ).lt_iff_ne'.symm.trans (S.q_pos_iff ht)

theorem hasCompactSupport_q (ht : S.t₁ < t) : HasCompactSupport (S.q t) :=
  .of_support_subset_isCompact (isCompact_closedBall 1 1) (S.support_q ht ▸ fun _ h => S.dist_le_one (ht.trans h))

theorem isProfile_q (ht : S.t₁ < t) : IsProfile (S.q t) := by
  obtain ⟨H, -, e⟩ := S.exists_q_le ht
  refine ⟨by simp, (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1 ?_, S.hasCompactSupport_q ht⟩
  exact Measure.integrableOn_of_bounded (M := H) (S.hasCompactSupport_q ht).measure_ne_top (S.measurable_q ht).aestronglyMeasurable
    (.of_forall fun σ => by simpa [abs_of_nonneg] using e t le_rfl σ)

theorem q_near (ht : S.t₁ < t) (l : t < t') : ∃ δ > 0, ∀ σ σ', dist σ σ' < δ → S.q t' σ ≤ S.q t σ' :=
  let ⟨δ, hδ, e⟩ := S.s_near _ (sub_pos.2 l)
  ⟨δ, hδ, fun σ σ' d => S.q_le (by simp) (by linarith [e σ σ' d (S.q t σ'), S.s_q_le ht σ'])⟩

theorem continuousAt_q (ht : S.t₁ < t) (c : ContinuousAt (S.q · σ) t) : ContinuousAt (S.q t) σ := by
  refine tendsto_order.2 ⟨S.lowerSemicontinuous_q ht σ, fun a l => ?_⟩
  obtain ⟨t', h, h1, h2⟩ := ((c.tendsto.eventually_lt_const l).and (lt_mem_nhds ht)).exists_lt
  obtain ⟨δ, hδ, e⟩ := S.q_near h2 h
  exact Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun σ' d => (e σ' σ d).trans_lt h1⟩

theorem countable_not_continuousAt (σ : Z) : {t | S.t₁ < t ∧ ¬ContinuousAt (S.q t) σ}.Countable :=
  (S.antitoneOn_q σ).countable_not_continuousWithinAt.mono fun t h => by
    exact ⟨h.1, fun c => h.2 (S.continuousAt_q h.1 (c.continuousAt (Ioi_mem_nhds h.1)))⟩

theorem exists_level {V : Set Z} (hV : V ∈ 𝓝 1) : ∃ t, S.t₁ < t ∧ t < S.γ ∧ ∀ σ, t ≤ S.s σ 0 → σ ∈ V := by
  have : ∀ᶠ t in 𝓝 S.γ, ∀ σ ∈ closedBall 1 1 \ interior V, S.s σ 0 < t :=
    ((isCompact_closedBall _ _).diff isOpen_interior).eventually_forall_of_forall_eventually fun σ h =>
      (isOpen_lt ((S.continuous_s 0).comp continuous_snd) continuous_fst).mem_nhds
        ((S.s_le σ 0).lt_of_ne fun e => h.2 (S.s_eq_iff.1 e ▸ mem_interior_iff_mem_nhds.2 hV))
  obtain ⟨t, l, h, ht⟩ := (this.and (lt_mem_nhds S.t₁_lt)).exists_lt
  exact ⟨t, ht, l, fun σ k => interior_subset (by_contra fun n => (h σ ⟨S.dist_le_one (ht.trans_le k), n⟩).not_ge k)⟩

@[simp] theorem bump_nonneg (t σ) : 0 ≤ S.bump t σ := integral_nonneg fun _ => le_max_right ..

theorem bump_eq_of_le {H : ℝ} (h : S.s σ H ≤ t) : S.bump t σ = ∫ h in Ioc 0 H, max (S.s σ h - t) 0 :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun a m =>
    max_eq_right (sub_nonpos.2 ((S.antitone_s σ (not_le.1 fun l => m.2 ⟨m.1, l⟩).le).trans h))

theorem integrableOn_bump (ht : S.t₁ < t) (σ) : IntegrableOn (fun h => max (S.s σ h - t) 0) (Ioi 0) := by
  obtain ⟨H, -, e⟩ := S.exists_bound ht
  have : Antitone fun h => max (S.s σ h - t) 0 := fun a b l => by have := S.antitone_s σ l; dsimp only; gcongr
  exact (this.intervalIntegrable (a := 0) (b := H)).1.of_forall_sdiff_eq_zero measurableSet_Ioi fun a m =>
    max_eq_right (sub_nonpos.2 ((S.antitone_s σ (not_le.1 fun l => m.2 ⟨m.1, l⟩).le).trans (e σ)))

theorem ofReal_bump (ht : S.t₁ < t) (σ) : .ofReal (S.bump t σ) = ∫⁻ h in Ioi 0, .ofReal (S.s σ h - t) := by
  simp [bump, ofReal_integral_eq_lintegral_ofReal (S.integrableOn_bump ht σ) (.of_forall fun _ => le_max_right ..)]

theorem continuous_bump (ht : S.t₁ < t) : Continuous (S.bump t) := by
  obtain ⟨H, -, e⟩ := S.exists_bound ht
  rw [show S.bump t = _ from funext fun σ => S.bump_eq_of_le (e σ)]
  refine continuous_of_dominated (bound := fun _ => max (S.γ - t) 0) (fun σ => Measurable.aestronglyMeasurable (by (have fRule := @measurable_s; fun_prop)))
    (fun σ => .of_forall fun h => ?_) (integrable_const _) (.of_forall fun h => by (have fRule := @continuous_s; fun_prop))
  rw [Real.norm_of_nonneg (le_max_right ..)]; have := S.s_le σ h; gcongr

theorem bump_eq_integral_q (ht : S.t₁ < t) (σ) : S.bump t σ = ∫ t' in Ioc t S.γ, S.q t' σ := by
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun a m =>
    S.q_eq_zero ((S.s_le σ 0).trans (not_le.1 fun l => m.2 ⟨m.1, l⟩).le),
    ← (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t), preimage_add_const_Ioi, sub_self,
    bump, (S.integrableOn_bump ht σ).integral_eq_integral_meas_lt (.of_forall fun _ => le_max_right ..)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  rw [measureReal_restrict_apply' measurableSet_Ioi]
  trans volume.real (Ioo 0 (S.q (x + t) σ))
  · congr 1; ext a; rw [mem_inter_iff, and_comm]
    exact and_congr_right fun ha => by simp [S.lt_q_iff (show S.t₁ < x + t by linarith) (le_of_lt ha), hx.not_gt, lt_sub_iff_add_lt]
  · simp

theorem bump_pos_iff (ht : S.t₁ < t) : 0 < S.bump t σ ↔ t < S.s σ 0 := by
  refine ⟨fun l => not_le.1 fun h => by simp [S.bump_eq_of_le h] at l, fun l => ?_⟩
  obtain ⟨b, hb, l⟩ := S.exists_lt_s l
  refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => le_max_right ..) (S.integrableOn_bump ht σ)).2 ?_
  refine lt_of_lt_of_le (b := volume (Ioc 0 b)) (by simpa) (measure_mono fun a m => ⟨?_, m.1⟩)
  simpa using l.trans_le (S.antitone_s σ m.2)

theorem bump_one_pos (ht : S.t₁ < t) (l : t < S.γ) : 0 < S.bump t 1 := (S.bump_pos_iff ht).2 (by simpa)

theorem support_bump (ht : S.t₁ < t) : support (S.bump t) = {σ | t < S.s σ 0} :=
  ext fun σ => (S.bump_nonneg t σ).lt_iff_ne'.symm.trans (S.bump_pos_iff ht)

theorem tsupport_bump (ht : S.t₁ < t) : tsupport (S.bump t) = tsupport (S.q t) := by simp only [tsupport, S.support_bump ht, S.support_q ht]

theorem tsupport_q_subset (ht : S.t₁ < t) : tsupport (S.q t) ⊆ {σ | t ≤ S.s σ 0} := by
  rw [tsupport, S.support_q ht]; exact closure_lt_subset_le continuous_const (S.continuous_s 0)

theorem isProfile_bump (ht : S.t₁ < t) : IsProfile (S.bump t) :=
  .of_continuous (S.continuous_bump ht) (by rw [HasCompactSupport, S.tsupport_bump ht]; exact S.hasCompactSupport_q ht) (by simp)

theorem integral_bump_pos (ht : S.t₁ < t) (l : t < S.γ) : 0 < ∫ σ, S.bump t σ :=
  (S.continuous_bump ht).integral_pos_of_hasCompactSupport_nonneg_nonzero (S.isProfile_bump ht).compact (S.bump_nonneg t) (S.bump_one_pos ht l).ne'

theorem integral_q_pos (ht : S.t₁ < t) (l : t < S.γ) : 0 < ∫ σ, S.q t σ := by
  rw [integral_pos_iff_support_of_nonneg (S.q_nonneg t) (S.isProfile_q ht).integrable, S.support_q ht]
  exact (isOpen_lt continuous_const (S.continuous_s 0)).measure_pos _ ⟨1, by simpa⟩

theorem integral_bump_le (ht : S.t₁ < t) : ∫ σ, S.bump t σ ≤ S.C₀ := by
  rw [← ENNReal.ofReal_le_ofReal_iff S.C₀_pos.le, ofReal_integral_eq_lintegral_ofReal (S.isProfile_bump ht).integrable (.of_forall (S.bump_nonneg t))]
  simp only [S.ofReal_bump ht]
  exact le_trans (by gcongr) S.lintegral_le

theorem exists_bump {V : Set Z} (hV : V ∈ 𝓝 1) : ∃ t, S.t₁ < t ∧ t < S.γ ∧ tsupport (S.bump t) ⊆ V :=
  let ⟨t, ht, l, h⟩ := S.exists_level hV; ⟨t, ht, l, S.tsupport_bump ht ▸ (S.tsupport_q_subset ht).trans h⟩

end Agreement
end GaussianFoundations
end
end

-- Graphs/Boxes/Nakayama.lean
section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X X₁ X₂ N N' : L.Sub ι} {ε : ℝ}

theorem le_of_forall_bdl_of_continuous {f g : L.Sub ι → ℝ} (h : ∀ X, Bdl X → f X ≤ g X) (cf : Continuous f) (cg : Continuous g) (X) : f X ≤ g X :=
  Degrees.dense.induction h (isClosed_le cf cg) X

theorem exc_map_eq_exc_comap (f : Mat κ ι) (X : L.Sub κ) (N : L.Sub ι) : exc (X.map f) N = exc X (N.comap f) := by
  have := rk_exact f (X ⊓ N.comap f)
  rw [inf_assoc, inf_eq_right.2 (comap_mono f bot_le), Lin.Sub.map_inf_comap] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

variable [Sheaves L] [Places L] {J J' : L.Place → ℝ}

theorem excMod_add (hJ : Integrable J) (hJ' : Integrable J') (d : ∀ v, J v = 0 ∨ J' v = 0) (X N : L.Sub ι) :
    excMod (J + J') X N = excMod J X N + excMod J' X N := by
  simp only [excMod, ← integral_add (integrable_excessUpToDepth X N hJ) (integrable_excessUpToDepth X N hJ')]
  congr with v; obtain h | h := d v <;> simp [h]

variable (hJ : Integrable J) (h0 : 0 ≤ᵐ[volume] J)
include hJ h0

theorem excMod_sub_le (hJ' : Integrable J') (l : J ≤ J') (X N : L.Sub ι) : excMod J' X N - excMod J X N ≤ exc X N * ((∫ v, J' v) - ∫ v, J v) := by
  rw [excMod, excMod, ← integral_sub (integrable_excessUpToDepth X N hJ') (integrable_excessUpToDepth X N hJ), ← integral_sub hJ' hJ, ← integral_const_mul]
  refine integral_mono_ae ((integrable_excessUpToDepth X N hJ').sub (integrable_excessUpToDepth X N hJ)) ((hJ'.sub hJ).const_mul _) (h0.mono fun v (p : 0 ≤ J v) => ?_)
  simp only [excessUpToDepth]
  rw [← Set.Ioc_union_Ioc_eq_Ioc p (l v), setIntegral_union (by simp) measurableSet_Ioc (integrableOn_excessAtDepth ..) (integrableOn_excessAtDepth ..), add_sub_cancel_left, ← Real.volume_real_Ioc_of_le (l v)]
  exact (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const (by simp) fun a _ => by simpa [abs_of_nonneg] using excessAt_le_excess X N v a)

theorem lenMod_map_sup (f : Mat κ ι) (F : L.Sheaf κ) (n : Neutral N) :
    lenMod J (F.map f ⊔ sheaf N) - rk N * ∫ v, J v = lenMod J (F ⊔ sheaf (N.comap f)) - rk (N.comap f) * ∫ v, J v := by
  have e : (F.map f ⊔ sheaf N).comap f = F ⊔ sheaf (N.comap f) := by
    rw [sheaf_comap f n.1]
    refine le_antisymm (fun x m => ?_) (sup_le (map_le_iff.1 le_sup_left) (comap_mono f le_sup_right))
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩ := Lin.Sub.mem_sup.1 m
    exact Lin.Sub.mem_sup.2 ⟨a, ha, x - a, by simpa [← e], by simp⟩
  have T := tail_eq_of_bijective f (F := F ⊔ sheaf (N.comap f)) (G := F.map f ⊔ sheaf N) (by rw [e, inf_eq_right.2 (le_sheaf_sat _)]) fun x m => by
    have : sheaf (sat (F.map f ⊔ sheaf N)) ≤ (sheaf ⊤).map f ⊔ sheaf N := by
      rw [← sheaf_map f Neutral.top, ← sheaf_sup (Neutral.map Neutral.top) n]
      exact sheaf_mono (Bdl.sup (Bdl.map Bdl.top) n.1) (by rw [Hom.map_sup, Hom.map_map, sat_sheaf n.1]; apply sup_le_sup _ le_rfl; apply Lin.Sub.map_mono; exact le_top)
    obtain ⟨_, ⟨a, -, rfl⟩, b, hb, rfl⟩ := Lin.Sub.mem_sup.1 (this m)
    have hb : b ∈ F.map f ⊔ sheaf N := le_sup_right (a := F.map f) hb
    refine Lin.Sub.mem_sup.2 ⟨_, Lin.Sub.mem_map.2 ⟨a, ?_, rfl⟩, b, hb, rfl⟩
    rw [← e, Hom.map_comap, sheaf_comap f (isBundle_sat _)]
    exact (add_mem_cancel_right (le_sheaf_sat _ hb)).1 m
  have r := exc_map_eq_exc_comap f (sat F) N
  simp only [sheafCorank, Hom.map_sup, Hom.map_map, sat_sheaf n.1, sat_sheaf (Bdl.comap n.1), exc] at T r
  rw [sub_eq_sub_iff_sub_eq_sub, lenMod, lenMod, ← integral_sub (integrable_lenTo _ hJ) (integrable_lenTo _ hJ), ← sub_mul, ← integral_const_mul]
  refine integral_congr_ae (h0.mono fun v (p : 0 ≤ J v) => ?_)
  simp only [lenTo]
  rw [← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..),
    integral_congr_ae (g := fun _ => rk N - rk (N.comap f)) (.of_forall fun a => by dsimp only; linarith [T v a])]
  simp [p, mul_comm]

theorem excMod_comap_le (f : Mat κ ι) (n : Neutral N) : ∀ X : L.Sub κ, excMod J X (N.comap f) ≤ excMod J (X.map f) N := by
  refine le_of_forall_bdl_of_continuous (fun X b => ?_) (continuous_excMod hJ h0 (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; fun_prop))) (continuous_excMod hJ h0 (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; fun_prop)))
  rw [excMod_eq hJ h0 b (Bdl.comap n.1), excMod_eq hJ h0 (Bdl.map b) n.1, ← lenMod_map_sup hJ h0 f _ n]
  exact sub_le_sub_right (lenMod_mono hJ (sup_le_sup_right (le_sheaf (Bdl.map b) (by simp [b])) _)) _

theorem lenMod_sheaf_sup_le {F : L.Sheaf ι} (b : Bdl X) (l : F ≤ sheaf X) (G : L.Sheaf ι) :
    lenMod J (sheaf X ⊔ G) + ∫ v, J v * rk (image v F) ≤ lenMod J (F ⊔ G) + rk X * ∫ v, J v := by
  have : ∫ v, J v * rk (image v F) ≤ lenMod J F :=
    integral_mono_of_nonneg (h0.mono fun v p => mul_nonneg p (rk_nonneg _)) (integrable_lenTo F hJ) (h0.mono fun v p =>
      (mul_le_mul_of_nonneg_left (le_sub_comm.1 (tail_le_share F v 0)) p).trans (le_lenTo F v p))
  linarith [lenMod_sup_sub_le hJ l G, lenMod_sheaf h0 b]

theorem le_integral_rk (f : Mat κ ι) (X : L.Sub κ) {r : ℝ} (h : ∀ᵐ v, J v ≠ 0 → r ≤ rk ((val v X).map f)) :
    r * ∫ v, J v ≤ ∫ v, J v * rk ((val v X).map f) := by
  rw [mul_comm, ← integral_mul_const]
  refine integral_mono_ae (hJ.mul_const r) (integrable_mul_rk f hJ X) ((h.and h0).mono fun v h => ?_)
  by_cases z : J v = 0
  exacts [by simp [z], mul_le_mul_of_nonneg_left (h.1 z) h.2]

theorem excMod_map_le (f : Mat κ ι) {X : L.Sub κ} (b : Bdl X) (n : Bdl N) (h : ∀ᵐ v, J v ≠ 0 → val v (X.map f) = (val v X).map f) :
    excMod J (X.map f) N ≤ lenMod J ((sheaf X).map f ⊔ sheaf N) - rk N * ∫ v, J v := by
  have := lenMod_sheaf_sup_le hJ h0 (F := (sheaf X).map f) (Bdl.map (f := f) b) (le_sheaf (Bdl.map b) (by simp [b])) (sheaf N)
  simp only [image_map, image_sheaf _ b] at this
  linarith [excMod_eq hJ h0 (Bdl.map (f := f) b) n, le_integral_rk hJ h0 f X (r := rk (X.map f)) (h.mono fun v h z => by simp [← h z])]

theorem excMod_le_of_span (n : Bdl N) (l₁ : X₁ ≤ X) (l₂ : X₂ ≤ X) (l : X₁ ≤ N) (h : ∀ᵐ v, J v ≠ 0 → exc (val v X) (val v X₁ ⊔ val v X₂) ≤ ε) :
    excMod J X N ≤ excMod J X₂ N + ε * ∫ v, J v := by
  have c : Continuous fun X => excMod J X N := continuous_excMod hJ h0 continuous_id continuous_const
  have key (p : L.Sub ι × L.Sub ι × L.Sub ι) : excMod J (p.1 ⊔ (p.2.1 ⊔ p.2.2)) N + ∫ v, J v * rk ((val v (p.2.1.prod p.2.2)).map (.fst + .snd)) ≤
      excMod J p.2.1 N + excMod J p.2.2 N + rk (p.1 ⊔ (p.2.1 ⊔ p.2.2)) * ∫ v, J v := by
    revert p
    refine (Degrees.dense.prod (Degrees.dense.prod Degrees.dense)).induction (fun ⟨X, X₁, X₂⟩ ⟨(b : Bdl X), (b₁ : Bdl X₁), (b₂ : Bdl X₂)⟩ => ?_)
      (isClosed_le ((c.comp (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_prod.{0}; fun_prop))).add ((continuous_integral_rk _ hJ).comp (f := fun p : _ × L.Sub ι × L.Sub ι => p.2.1.prod p.2.2) (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_prod.{0}; fun_prop))))
        (((c.comp (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop))).add (c.comp (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)))).add (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop))))
    have B := Bdl.sup b (Bdl.sup b₁ b₂)
    have := lenMod_sheaf_sup_le hJ h0 (F := sheaf X₁ ⊔ sheaf X₂) B (le_sheaf B (by rw [Hom.map_sup, sat_sheaf b₁, sat_sheaf b₂]; exact le_sup_right)) (sheaf N)
    have s := lenMod_sup_sub_le hJ (le_sup_right (a := sheaf X₁) (b := sheaf N)) (sheaf X₂)
    rw [sup_right_comm, sup_comm (sheaf N)] at s
    simp only [image_sup, image_sheaf _ b₁, image_sheaf _ b₂] at this
    simp only [excMod_eq hJ h0 B n, excMod_eq hJ h0 b₁ n, excMod_eq hJ h0 b₂ n, Lax.map_prod, ← Lin.Sub.sup_eq_map]
    linarith [lenMod_sheaf h0 n]
  have key := key (X, X₁, X₂)
  have z := excMod_le_exc_mul_integral hJ h0 X₁ N
  simp only [sup_eq_left.2 (sup_le l₁ l₂), excess_eq_zero₂.2 l] at key z
  linarith [le_integral_rk hJ h0 (.fst + .snd) (X₁.prod X₂) (r := rk X - ε) (h.mono fun v h z => by
    rw [Lax.map_prod, ← Lin.Sub.sup_eq_map]; linarith [h z, rk_le_rk_add_excess (val v X) (val v X₁ ⊔ val v X₂), (val v).rk_eq X])]

theorem excMod_inf_le (n : Neutral N) (n' : Neutral N') : ∀ X, excMod J X (N ⊓ N') ≤ excMod J X N + excMod J X N' := by
  have c (N : L.Sub ι) : Continuous fun X => excMod J X N := continuous_excMod hJ h0 continuous_id continuous_const
  refine le_of_forall_bdl_of_continuous (fun X b => ?_) (c _) ((c _).add (c _))
  rw [excMod_eq hJ h0 b n.1, excMod_eq hJ h0 b n'.1, excMod_eq hJ h0 b (Bdl.inf n.1 n'.1), sheaf_inf n.1 n'.1]
  have := lenMod_mono hJ (sup_le_sup (le_sup_right (a := sheaf X) (b := sheaf N)) (le_sup_right (a := sheaf X) (b := sheaf N')))
  rw [← sheaf_sup n n', lenMod_sheaf h0 (Bdl.sup n.1 n'.1)] at this
  linarith [lenMod_sup_add_inf hJ (sheaf X ⊔ sheaf N) (sheaf X ⊔ sheaf N'), lenMod_mono hJ (sup_inf_le (a := sheaf X) (b := sheaf N) (c := sheaf N')),
    congrArg (· * ∫ v, J v) (rk_sup_add_inf N N')]

theorem le_excMod_inf (n : Bdl N) (n' : Bdl N') : ∀ X, excMod J X N + excMod J (X ⊓ N) N' ≤ excMod J X (N ⊓ N') := by
  have c (N : L.Sub ι) : Continuous fun X => excMod J X N := continuous_excMod hJ h0 continuous_id continuous_const
  refine le_of_forall_bdl_of_continuous (fun X b => ?_) ((c _).add ((c _).comp (by fun_prop))) (c _)
  grw [excMod_mono hJ h0 (le_refl (X ⊓ N)) (inf_le_right (a := N) (b := N'))]
  rw [excMod_eq hJ h0 b n, excMod_eq hJ h0 b (Bdl.inf n n'), excMod_eq hJ h0 (Bdl.inf b n) (Bdl.inf n n'), sheaf_inf n n', sheaf_inf b n]
  have := lenMod_sup_sub_le hJ (sup_le_sup_right (inf_le_left (a := sheaf X) (b := sheaf N)) (sheaf N ⊓ sheaf N')) (sheaf N)
  simp only [sup_assoc, inf_le_left, inf_le_right, sup_of_le_right] at this
  linarith [lenMod_sheaf h0 n]

end GaussianFoundations.Boxes
end

-- Graphs/Boxes/Sorting.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {J J' : L.Place → ℝ} {S T : Set Site} {g : ℕ → Equiv.Perm Site}
  {I : L.Sheaf Unit} {V : L.Sub ι} {m k : ℕ}

abbrev copies (g : ℕ → Equiv.Perm Site) (F : L.Sheaf ι) (m k : ℕ) : L.Sheaf ι := sorted (fun i => move (g i) F) m k

theorem separate_copies (C : Copies S T g) (l : Lies T I) (m) : Separate (fun i => move (g i) I) m :=
  ⟨fun i => g i '' T, fun i _ => Lies.image l (g i), fun _ _ _ h => C.pairwise h.ne⟩

theorem sum_lenMod_copies (hJ : Integrable J) (s : Separate (fun i => move (g i) I) m) : ∑ k ∈ range m, lenMod J (copies g I m (k + 1)) = m * lenMod J I := by
  simp only [lenMod]
  rw [← integral_finsetSum _ fun k _ => integrable_lenTo _ hJ, ← integral_const_mul]
  congr with v
  simp only [lenTo]
  rw [← integral_finsetSum _ fun k _ => integrableOn_sub_tail .., ← integral_const_mul]
  congr with a
  simp only [Places.tail_sorted s (v := v) (a := a) (s := tail I v a) (by simp), Nat.card_unique, Nat.cast_one, sub_sub_cancel, sum_binTail]

theorem lenMod_sup_pow (hJ : Integrable J) (h0 : 0 ≤ᵐ[volume] J) (b : Bdl V) (h : Sheaf.Apart I (sheaf V)) :
    lenMod J (sheaf V ⊔ I.pow ι) = rk V * (∫ v, J v) + exc ⊤ V * lenMod J I := by
  rw [← lenMod_sheaf h0 b, ← sub_eq_iff_eq_add', lenMod_sub hJ, lenMod, ← integral_const_mul]
  congr with v
  simp only [lenTo]
  rw [← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..), ← integral_const_mul]
  congr with a
  rw [tail_sup_pow h, tail_sheaf, sheafCorank_sheaf b, excess_of_ge₂ le_top, rk_top, Nat.card_unique (α := Unit)]; ring

def slack (J : L.Place → ℝ) (g : ℕ → Equiv.Perm Site) (I : L.Sheaf Unit) (V X : L.Sub ι) (m k : ℕ) : ℝ :=
  lenMod J (copies g (sheaf V ⊔ I.pow ι ⊔ sheaf X) m k) - lenMod J (sheaf V ⊔ (copies g I m k).pow ι)

variable (C : Copies S T g) (o : On S V)
include C o

theorem le_copies (l : k ≤ m) (X : L.Sub ι) : sheaf V ⊔ (copies g I m k).pow ι ≤ copies g (sheaf V ⊔ I.pow ι ⊔ sheaf X) m k := by
  simp only [copies, pow_sorted, Hom.map_sup, move_sheaf, On.fixed o (C.fix _), Lax.map_pow]
  exact sup_le (le_sorted (fun _ _ => le_sup_of_le_left le_sup_left) l) (sorted_mono (fun _ _ => le_sup_of_le_left le_sup_right) k)

theorem slack_nonneg (hJ : Integrable J) (l : k ≤ m) (X) : 0 ≤ slack J g I V X m k := sub_nonneg.2 (lenMod_mono hJ (le_copies C o l X))

variable (lies : Lies T I)
include lies

theorem apart_copies (m k) : Sheaf.Apart (copies g I m k) (sheaf V) :=
  apart_sorted (fun i _ => Lies.apart (Lies.image lies (g i)) (lies_sheaf o) (C.shared i).symm) k

variable (b : Bdl V) (hJ : Integrable J)
include b hJ

theorem sum_slack_le (h0 : 0 ≤ᵐ[volume] J) {X N : L.Sub ι} (bX : Bdl X) (bN : Bdl N) (l : sheaf N ≤ sheaf V ⊔ I.pow ι) (m) :
    ∑ k ∈ range m, slack J g I V X m (k + 1) ≤ m * (exc X N * ∫ v, J v) := by
  have one := lenMod_sup_sub_le hJ l (sheaf X)
  have e := lenMod_sup_pow hJ h0 b (apart_copies C o lies 1 1)
  rw [show copies g I 1 1 = move (g 0) I by simp [sorted_succ], ← On.fixed o (C.fix 0), ← move_sheaf, ← Lax.map_pow, ← Hom.map_sup,
    lenMod_move, lenMod_move, On.fixed o (C.fix 0)] at e
  simp only [slack, sum_sub_distrib, lenMod_sup_pow hJ h0 b (apart_copies C o lies ..), sum_add_distrib, ← mul_sum _ _ (exc ⊤ V),
    sum_lenMod_copies hJ (separate_copies C lies m), copies]
  grw [sum_sorted_le (fun _ => True) (lenMod J) (by simp) (by simp) (fun _ _ => lenMod_sup_add_inf hJ ..) (by simp), ← excMod_le_exc_mul_integral hJ h0, excMod_eq hJ h0 bX bN]
  simp only [lenMod_move, sum_const, card_range, nsmul_eq_mul, ← mul_assoc (exc ⊤ V)]
  rw [lenMod_sheaf h0 bN, e, sup_comm (sheaf N)] at one
  linarith [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg m)]

theorem le_slack (hJ' : Integrable J') (h0 : 0 ≤ᵐ[volume] J') (l : J' ≤ J) (hk : k ≤ m) (X : L.Sub ι) :
    lenMod J' (copies g (sheaf X ⊔ I.pow ι) m k ⊔ sheaf V) - rk V * ∫ v, J' v ≤ slack J g I V X m k + exc ⊤ V * lenMod J' (copies g I m k) := by
  have le := le_copies (I := I) C o hk X
  have : slack J' g I V X m k ≤ slack J g I V X m k := by
    rw [slack, slack, lenMod_sub hJ, lenMod_sub hJ']
    refine integral_mono_ae ((integrable_lenTo _ hJ').sub (integrable_lenTo _ hJ')) ((integrable_lenTo _ hJ).sub (integrable_lenTo _ hJ)) (h0.mono fun v p => ?_)
    dsimp only
    rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff, lenTo_sub _ v p (l v), lenTo_sub _ v p (l v)]
    exact integral_mono (integrableOn_sub_tail ..) (integrableOn_sub_tail ..) fun a => sub_le_sub_left (tail_anti le v a) _
  rw [slack, lenMod_sup_pow hJ' h0 b (apart_copies C o lies ..)] at this
  have mono : copies g (sheaf X ⊔ I.pow ι) m k ≤ copies g (sheaf V ⊔ I.pow ι ⊔ sheaf X) m k := sorted_mono (fun _ _ => Lax.mono _ (by order)) k
  linarith [lenMod_mono hJ' (sup_le mono (le_sup_left.trans le))]

end GaussianFoundations.Boxes
end
end

-- Graphs/Heights/Words.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf Places
variable {L : Lin} [World L] [Sheaves L] {m k : ℕ} {U : ℕ → Set Site}

def pairs (m k : ℕ) : Finset (Finset ℕ × Finset ℕ) := {p ∈ (range m).powerset ×ˢ (range m).powerset | Disjoint p.1 p.2 ∧ k ≤ #p.1 + #p.2}

theorem mem_pairs {p} : p ∈ pairs m k ↔ p.1 ⊆ range m ∧ p.2 ⊆ range m ∧ Disjoint p.1 p.2 ∧ k ≤ #p.1 + #p.2 := by
  simp [pairs, and_assoc]

theorem swap_mem_pairs {p} (h : p ∈ pairs m k) : p.swap ∈ pairs m k := by
  obtain ⟨a, b, c, d⟩ := mem_pairs.1 h
  exact mem_pairs.2 ⟨b, a, c.symm, d.trans (add_comm ..).le⟩

theorem sup_pairs_swap {α : Type*} [SemilatticeSup α] [OrderBot α] (f : Finset ℕ → Finset ℕ → α) :
    ((pairs m k).sup fun p => f p.1 p.2) = (pairs m k).sup fun p => f p.2 p.1 := by
  apply le_antisymm <;> exact Finset.sup_le fun p h => le_sup_of_le (swap_mem_pairs h) le_rfl

theorem subset_mem_pairs {p S d} (h : p ∈ pairs m (k + d)) (l : S ⊆ p.1) (c : #(p.1 \ S) ≤ d) : (S, p.2) ∈ pairs m k := by
  obtain ⟨a, b, e, _⟩ := mem_pairs.1 h
  exact mem_pairs.2 ⟨l.trans a, b, e.mono_left l, by have := card_sdiff_add_card_eq_card l; dsimp only; omega⟩

theorem words_eq_sup {B Y : ℕ → L.Sub Unit} (hU : Pairwise fun i j => Disjoint (U i) (U j)) (oB : ∀ i, On (U i) (B i))
    (oY : ∀ i, On (U i) (Y i)) (hB : ∀ i, Bdl (B i)) (hY : ∀ i, Bdl (Y i)) (m k) :
    words (fun i => sheaf (B i) ⊔ sheaf (Y i)) m k = (pairs m k).sup fun p => sheaf (p.1.inf B ⊓ p.2.inf Y) := by
  have E (S S' : Finset ℕ) : sheaf (S.inf B ⊓ S'.inf Y) = (S.inf fun i => sheaf (B i)) ⊓ S'.inf fun i => sheaf (Y i) := by
    rw [sheaf_inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_finsetInf fun i _ => hB i, sheaf_finsetInf fun i _ => hY i]
  simp only [E]
  have Z m : ⊤ = (pairs m 0).sup fun p => (p.1.inf fun i => sheaf (B i)) ⊓ p.2.inf fun i => sheaf (Y i) :=
    (top_le_iff.1 (le_sup_of_le (b := (∅, ∅)) (by simp [mem_pairs]) (by simp))).symm
  induction m generalizing k with
  | zero =>
    obtain _ | k := k
    · exact Z 0
    · simp +contextual [words, eq_comm (a := (⊥ : L.Sheaf Unit)), mem_pairs]
  | succ m ih =>
    obtain _ | k := k
    · exact Z _
    have A {X : L.Sub Unit} (h : On (U m) X) : Sheaf.Apart (words (fun i => sheaf (B i) ⊔ sheaf (Y i)) m k) (sheaf X) :=
      apart_words (fun i l => Lies.apart ((Lies _).sup (lies_sheaf (oB i)) (lies_sheaf (oY i))) (lies_sheaf h) (hU l.ne)) k
    have A' {X : L.Sub Unit} (h : On (U m) X) p (hp : p ∈ pairs m k) :
        Sheaf.Apart ((p.1.inf fun i => sheaf (B i)) ⊓ p.2.inf fun i => sheaf (Y i)) (sheaf X) := by
      obtain ⟨a, b, -⟩ := mem_pairs.1 hp
      exact (Lies.apart_compl (lies_sheaf h) ((Lies _).inf
        ((Lies _).finsetInf fun i l => lies_sheaf (On.compl (oB i) (hU (mem_range.1 (a l)).ne')))
        ((Lies _).finsetInf fun i l => lies_sheaf (On.compl (oY i) (hU (mem_range.1 (b l)).ne'))))).symm
    rw [words, (A (oB m)).mul_sup (A (oY m)), ih, ih, Sheaf.mul_def, Sheaf.mul_def, finsetSup_smul (A' (oB m)), finsetSup_smul (A' (oY m))]
    refine le_antisymm (sup_le ?_ (sup_le ?_ ?_)) ?_ <;> refine Finset.sup_le fun ⟨S, S'⟩ hp => ?_ <;>
      obtain ⟨a, b, c, d⟩ := mem_pairs.1 hp <;> simp only [disjoint_left, subset_iff, mem_range] at a b c d
    · exact le_sup_of_le (b := (S, S')) (by simp only [mem_pairs, disjoint_left, subset_iff]; grind) le_rfl
    · refine le_sup_of_le (b := (insert m S, S')) (by simp only [mem_pairs, disjoint_left, subset_iff]; grind) ((mul_le_inf ..).trans ?_)
      simp only [inf_insert]; order
    · refine le_sup_of_le (b := (S, insert m S')) (by simp only [mem_pairs, disjoint_left, subset_iff]; grind) ((mul_le_inf ..).trans ?_)
      simp only [inf_insert]; order
    by_cases h : m ∈ S
    · have q : (S.erase m, S') ∈ pairs m k := by simp only [mem_pairs, disjoint_left, subset_iff]; grind
      refine le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le q ?_))
      rw [smul_sheaf (A' (oB m) _ q), pow_unit]
      exact le_inf (inf_le_of_left_le (inf_le h)) (inf_le_inf_right _ (inf_mono (erase_subset ..)))
    by_cases h' : m ∈ S'
    · have q : (S, S'.erase m) ∈ pairs m k := by simp only [mem_pairs, disjoint_left, subset_iff]; grind
      refine le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le q ?_))
      rw [smul_sheaf (A' (oY m) _ q), pow_unit]
      exact le_inf (inf_le_of_right_le (inf_le h')) (inf_le_inf_left _ (inf_mono (erase_subset ..)))
    · exact le_sup_of_le_left (le_sup_of_le (b := (S, S')) (by simp only [mem_pairs, disjoint_left, subset_iff]; grind) le_rfl)

end GaussianFoundations.Heights
end
end

-- Graphs/Heights/PruningInduction.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {p : Bool} {F F' G G' N H Y : L.Sheaf ι} {I I' : L.Sheaf Unit}

def gap (p : Bool) (F G : L.Sheaf ι) : ℝ := bif p then len F G else exc (sat F) (sat G)

theorem gap_of_le (h : F ≤ G) : gap p F G = 0 := by
  cases p; exacts [excess_eq_zero₂.2 (sat.mono h), len_of_le h]

theorem gap_mono (h : F ≤ F') (h' : G' ≤ G) (s : p → sat F' ≤ sat G') : gap p F G ≤ gap p F' G' := by
  cases p; exacts [excess_mono₃ (sat.mono h) (sat.mono h'), len_mono h h' (s rfl)]

theorem gap_sup (p) (F F' G : L.Sheaf ι) : gap p (F ⊔ F') G = gap p F (F' ⊔ G) + gap p F' G := by
  cases p; exacts [by simp [gap, exc, sup_assoc], len_sup_eq ..]

theorem gap_inf (p) (F G : L.Sheaf ι) : gap p F (F ⊓ G) = gap p F G := by
  cases p; exacts [by simp [gap, excess_eq_rank_sub_rank_inf₂], len_self_inf ..]

theorem gap_smul (h : Sheaf.Apart I F) (h' : Sheaf.Apart I G) (s : p → sat F ≤ sat G) : gap p (I • F) (I • G) = rk (sat I) * gap p F G := by
  cases p
  · simp only [gap, Bool.cond_false, sat_smul h, sat_smul h', excess_inf_pow₃ h.indep.symm h'.indep.symm, mul_comm]
  · exact len_smul_right h h' (s rfl)

theorem gap_layer {S} {B₀ B : L.Sub Unit} (o₀ : On S B₀) (o : On S B) (h₀ : Bdl B₀) (h : Bdl B) (l : B₀ ≤ B) (hF : Lies Sᶜ F) (hG : Lies Sᶜ G)
    (s : p → sat F ≤ sat G) : gap p (sheaf B • F) (sheaf B₀ • F ⊔ sheaf B • G) = (rk B - rk B₀) * gap p F G := by
  have A {B : L.Sub Unit} {F : L.Sheaf ι} (o : On S B) (h : Lies Sᶜ F) := Lies.apart_compl (lies_sheaf o) h
  have e := gap_sup p (sheaf B • F) (sheaf B₀ • F) (sheaf B • G)
  have m : (sheaf B₀).pow ι ≤ (sheaf B).pow ι := by simpa using smul_le_smul_left (F := (⊤ : L.Sheaf ι)) (by simp) (sheaf_mono h l)
  have : gap p (sheaf B₀ • F) (sheaf B • G) = gap p (sheaf B₀ • F) (sheaf B₀ • G) := by
    rw [← gap_inf, ← gap_inf p _ (sheaf B₀ • G), sheaf_smul (A o₀ hF), sheaf_smul (A o₀ hG), sheaf_smul (A o hG)]; congr 1; order
  rw [sup_eq_left.2 (smul_le_smul_left (A o hF) (sheaf_mono h l)), this, gap_smul (A o hF) (A o hG) s, gap_smul (A o₀ hF) (A o₀ hG) s,
    sat_sheaf h, sat_sheaf h₀] at e
  linarith

def letters (ι : Type) [Finite ι] (B : ℕ → L.Sub Unit) (S : Finset ℕ) : L.Sheaf ι := S.inf fun i => (sheaf (B i)).pow ι

variable {U : ℕ → Set Site} {B₀ B : ℕ → L.Sub Unit} (hU : Pairwise fun i j => Disjoint (U i) (U j))

theorem letters_eq (h : ∀ i, Bdl (B i)) (S) : letters ι B S = sheaf ((S.inf B).pow ι) := by
  rw [sheaf_pow (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), sheaf_finsetInf fun i _ => h i]; apply GaussianFoundations.Lin.Sub.ext; intro; simp only [letters, mem_finsetInf, Lin.Sub.mem_pow]; tauto

include hU

theorem lies_letters (o : ∀ i, On (U i) (B i)) {S i} (h : i ∉ S) : Lies (U i)ᶜ (letters ι B S) :=
  (Lies _).finsetInf fun j hj => (Lies _).pow (lies_sheaf (On.compl (o j) (hU fun e => h (e ▸ hj))))

theorem gap_flagCountCondition (o₀ : ∀ i, On (U i) (B₀ i)) (o : ∀ i, On (U i) (B i)) (h₀ : ∀ i, Bdl (B₀ i)) (h : ∀ i, Bdl (B i)) (l : ∀ i, B₀ i ≤ B i)
    (hH : ∀ i, Lies (U i)ᶜ H) (hp : p → sat N ≤ sat H) {β : Type} (s : Finset ℕ) (n : ℝ) (J : Finset β) (S : β → Finset ℕ) (G : β → L.Sheaf ι)
    (hG : ∀ j ∈ J, S j ⊆ s ∧ G j ≤ N ∧ ∀ i ∈ S j, Lies (U i)ᶜ (G j)) (lY : H ≤ Y)
    (hY : ∀ j ∈ J, ∀ T ⊆ S j, #T ≤ n → letters ι B T ⊓ (letters ι B₀ (S j \ T) ⊓ G j) ≤ Y) :
    gap p (J.sup fun j => letters ι B (S j) ⊓ G j) Y ≤ Real.exp (3 * ∑ i ∈ s, (rk (B i) - rk (B₀ i)) - n) * gap p N H := by
  have ok {F G} (a : F ≤ N) (b : H ≤ G) (t : p) : sat F ≤ sat G := (sat.mono a).trans ((hp t).trans (sat.mono b))
  have z : 0 ≤ gap p N H := (gap_of_le bot_le).ge.trans (gap_mono bot_le le_rfl hp)
  have le {J : Finset β} {X G : β → L.Sheaf ι} (h : ∀ j ∈ J, G j ≤ N) : (J.sup fun j => X j ⊓ G j) ≤ N :=
    Finset.sup_le fun j hj => inf_le_of_right_le (h j hj)
  induction s using Finset.induction generalizing n J S G Y with
  | empty =>
    obtain c | c := le_total 0 n
    · rw [gap_of_le (Finset.sup_le fun j hj => by simpa [subset_empty.1 (hG j hj).1, letters, c] using hY j hj ∅)]; positivity
    · exact (gap_mono (le fun j hj => (hG j hj).2.1) lY hp).trans (le_mul_of_one_le_left z (by simpa))
  | insert i s hi ih =>
    let J₁ := {j ∈ J | i ∈ S j}
    let X₁ := J₁.sup fun j => letters ι B ((S j).erase i) ⊓ G j
    let Y₁ := H ⊔ (J₁.sigma fun j => {T ∈ ((S j).erase i).powerset | #T ≤ n - 1}).sup fun x =>
      letters ι B x.2 ⊓ (letters ι B₀ ((S x.1).erase i \ x.2) ⊓ G x.1)
    let G₂ j := letters ι B₀ (S j ∩ {i}) ⊓ G j
    let X₂ := J.sup fun j => letters ι B ((S j).erase i) ⊓ G₂ j
    have sub j (hj : j ∈ J) : (S j).erase i ⊆ s := subset_insert_iff.1 (hG j hj).1
    have m₁ {j} (hj : j ∈ J₁) : j ∈ J ∧ i ∈ S j := mem_filter.1 hj
    have a₁ : gap p X₁ Y₁ ≤ _ := ih (n - 1) J₁ _ G
      (fun j hj => ⟨sub j (m₁ hj).1, (hG j (m₁ hj).1).2.1, fun a ha => (hG j (m₁ hj).1).2.2 a (mem_of_mem_erase ha)⟩) le_sup_left
      fun j hj T hT c => le_sup_of_le_right (le_sup_of_le (b := ⟨j, T⟩) (by simp [hj, hT, c]) le_rfl)
    have N₂ j (hj : j ∈ J) : G₂ j ≤ N := inf_le_of_right_le (hG j hj).2.1
    have a₂ : gap p X₂ Y ≤ _ := ih n J _ G₂
      (fun j hj => ⟨sub j hj, N₂ j hj, fun a ha => (Lies _).inf (lies_letters hU o₀ (by simp [ne_of_mem_erase ha]))
        ((hG j hj).2.2 a (mem_of_mem_erase ha))⟩) lY
      fun j hj T hT c => (hY j hj T (hT.trans (erase_subset ..)) c).trans' (by
        simp only [G₂, letters, ← inf_assoc _ _ (G j), ← inf_union]
        exact inf_le_inf_right _ (inf_le_inf_left _ (inf_mono (by clear * - hT; grind))))
    have oX j (hj : j ∈ J₁) : Lies (U i)ᶜ (letters ι B ((S j).erase i) ⊓ G j) :=
      (Lies _).inf (lies_letters hU o (by simp)) ((hG j (m₁ hj).1).2.2 i (m₁ hj).2)
    have oY x (hx : x ∈ J₁.sigma fun j => {T ∈ ((S j).erase i).powerset | #T ≤ n - 1}) :
        Lies (U i)ᶜ (letters ι B x.2 ⊓ (letters ι B₀ ((S x.1).erase i \ x.2) ⊓ G x.1)) := by
      simp only [Finset.mem_sigma, mem_filter, mem_powerset, subset_erase] at hx
      exact (Lies _).inf (lies_letters hU o hx.2.1.2) ((Lies _).inf (lies_letters hU o₀ (by simp)) ((hG _ (m₁ hx.1).1).2.2 i (m₁ hx.1).2))
    have A {B : L.Sub Unit} {F : L.Sheaf ι} (o : On (U i) B) (h : Lies (U i)ᶜ F) := Lies.apart_compl (lies_sheaf o) h
    have oX₁ : Lies (U i)ᶜ X₁ := (Lies _).finsetSup oX
    have oY₁ : Lies (U i)ᶜ Y₁ := (Lies _).sup (hH i) ((Lies _).finsetSup oY)
    have N₁ : X₁ ≤ N := le fun j hj => (hG j (m₁ hj).1).2.1
    have l₁ : (J.sup fun j => letters ι B (S j) ⊓ G j) ≤ sheaf (B i) • X₁ ⊔ X₂ := Finset.sup_le fun j hj => by
      have e : letters ι B (S j) ⊓ G j ≤ letters ι B ((S j).erase i) ⊓ G j := inf_le_inf_right _ (inf_mono (erase_subset ..))
      by_cases c : i ∈ S j
      · rw [sheaf_smul (A (o i) oX₁)]
        exact le_sup_of_le_left (le_inf (le_sup_of_le (mem_filter.2 ⟨hj, c⟩) e) (inf_le_of_left_le (inf_le c)))
      · exact le_sup_of_le_right (le_sup_of_le hj (e.trans_eq (by simp [G₂, letters, c])))
    have l₂ : sheaf (B₀ i) • X₁ ≤ X₂ := (smul_finsetSup fun j hj => A (o₀ i) (oX j hj)).trans_le <| Finset.sup_le fun j hj =>
      le_sup_of_le (m₁ hj).1 (by
        rw [sheaf_smul (A (o₀ i) (oX j hj)), inf_assoc, inf_comm (G j)]
        simp only [G₂, letters, inter_singleton_of_mem (m₁ hj).2, inf_singleton, le_rfl])
    have l₃ : sheaf (B i) • Y₁ ≤ Y := by
      rw [(A (o i) (hH i)).smul_sup (A (o i) ((Lies _).finsetSup oY)), smul_finsetSup fun x hx => A (o i) (oY x hx)]
      refine sup_le ((smul_le_self ..).trans lY) (Finset.sup_le fun x hx => ?_)
      rw [sheaf_smul (A (o i) (oY x hx))]
      simp only [Finset.mem_sigma, mem_filter, mem_powerset, subset_erase] at hx
      refine le_trans (le_of_eq ?_) (hY _ (m₁ hx.1).1 (insert i x.2) (insert_subset (m₁ hx.1).2 hx.2.1.1)
        (by rw [card_insert_of_notMem hx.2.1.2]; push_cast; linarith [hx.2.2]))
      rw [inf_comm, ← inf_assoc, sdiff_insert, erase_sdiff_comm]; simp only [letters, inf_insert]
    have s₁ := ok N₁ (le_sup_left : H ≤ Y₁)
    have b₁ := gap_mono l₁ (le_refl Y) (ok (sup_le ((smul_le_self ..).trans N₁) (le N₂)) lY)
    have b₂ := gap_mono (p := p) (le_refl (sheaf (B i) • X₁)) (sup_le_sup l₂ l₃) fun t => by
      rw [Hom.map_sup, sat_smul (A (o i) oX₁), sat_smul (A (o i) oY₁)]; exact le_sup_of_le_right (inf_le_inf_right _ (s₁ t))
    rw [gap_sup] at b₁
    rw [gap_layer (o₀ i) (o i) (h₀ i) (h i) (l i) oX₁ oY₁ s₁] at b₂
    have r := sub_nonneg.2 (rk_mono (l i))
    rw [← sub_add, Real.exp_add] at a₁
    rw [sum_insert hi, mul_add, add_sub_assoc, Real.exp_add]
    grw [b₁, b₂, a₁, a₂, Real.exp_one_lt_three.le, ← Real.add_one_le_exp (3 * (rk (B i) - rk (B₀ i)))]
    exact le_of_eq (by ring)

end GaussianFoundations.Heights
end
end

-- Graphs/Heights/Pruning.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf
variable {L : Lin} [World L] {ι : Type} [Finite ι] {U : ℕ → Set Site} {B : ℕ → L.Sub Unit} {S : Finset ℕ} {w : ℝ}

structure Letters (U : ℕ → Set Site) (B : ℕ → L.Sub Unit) : Prop where
  disjoint : Pairwise fun i j => Disjoint (U i) (U j)
  on (i) : On (U i) (B i)
  bdl (i) : Bdl (B i)

def pruned (B : ℕ → L.Sub Unit) (w : ℝ) (S : Finset ℕ) : L.Sub Unit := step ⊥ (S.inf B) (-w)

namespace Letters
variable (h : Letters U B)
include h

theorem isBundle_finset_inf (S : Finset ℕ) : Bdl (S.inf B) := Bdl.finsetInf fun i _ => h.bdl i
theorem finiteHeight_pruned : Bdl (pruned B w S) := bundle_step (isSubbundlePair_bot (h.isBundle_finset_inf S)) _
theorem pruned_le : pruned B w S ≤ S.inf B := step_le (isSubbundlePair_bot (h.isBundle_finset_inf S)) _
theorem slopes_pruned : SlopesGe 0 ⊥ (pruned B w S) (-w) := slopesGe_step (isSubbundlePair_bot (h.isBundle_finset_inf S)) _
theorem on_inf {T} (l : ∀ i ∈ S, U i ⊆ T) : On T (S.inf B) := (On T).finsetInf fun i hi => On.mono (h.on i) (l i hi)
theorem on_pruned {T} (l : ∀ i ∈ S, U i ⊆ T) : On T (pruned B w S) := on_step (isSubbundlePair_bot (h.isBundle_finset_inf S)) (by simp) (h.on_inf l) _

theorem slopes_inf {c : ℝ} (H : ∀ i, SlopesGe 0 ⊥ (B i) c) (S : Finset ℕ) : SlopesGe 0 ⊥ (S.inf B) (#S * c) := by
  induction S using Finset.induction with
  | empty => simpa using slopesGe_top ⊥
  | insert i S n ih =>
    rw [inf_insert, card_insert_of_notMem n]
    exact ((adds_sub_sub (h.bdl i) (h.isBundle_finset_inf S) (On.indep_compl (h.on i)
      (h.on_inf fun j hj => (h.disjoint (ne_of_mem_of_not_mem hj n)).subset_compl_right))).ge (H i) ih).mono (by push_cast; linarith)

protected theorem step (c : ℝ) : Letters U fun i => step ⊥ (B i) c :=
  ⟨h.disjoint, fun i => on_step (isSubbundlePair_bot (h.bdl i)) (by simp) (h.on i) _, fun i => bundle_step (isSubbundlePair_bot (h.bdl i)) _⟩

variable [Sheaves L] {p : Bool} {N H Y : L.Sheaf ι}

theorem gap_quotas (hH : ∀ i, Lies (U i)ᶜ H) (hp : p → sat N ≤ sat H) (lY : H ≤ Y) {s : Finset ℕ} {a q d : ℝ} (ha : ∑ i ∈ s, ht (B i) ≤ a)
    (hq : 0 ≤ q) (l : ℕ) {c n w : ℝ} (hc : 0 < c) (n0 : 0 ≤ n) (hn : (n - q) * c ≤ 3 * a) (hd : 3 * a ≤ (d - q) * (2 ^ l * c))
    (hw : 2 * c * n + 12 * ∑ i ∈ s, h1 ⊥ (B i) c + 4 * c * q * (2 ^ l - 1) ≤ w) {β : Type} (J : Finset β) (S : β → Finset ℕ) (G : β → L.Sheaf ι)
    (hS : ∀ j ∈ J, #(S j) ≤ n) (hG : ∀ j ∈ J, S j ⊆ s ∧ G j ≤ N ∧ ∀ i ∈ S j, Lies (U i)ᶜ (G j))
    (hY : ∀ j ∈ J, ∀ T ⊆ S j, #(S j \ T) ≤ d → sheaf ((pruned B w T).pow ι) ⊓ G j ≤ Y) :
    gap p (J.sup fun j => letters ι B (S j) ⊓ G j) Y ≤ l * Real.exp (-q) * gap p N H := by
  have sq i := isSubbundlePair_bot (h.bdl i)
  induction l generalizing c n w β with
  | zero =>
    have w0 : 0 ≤ w := by nlinarith [sum_nonneg (s := s) fun i _ => h1_nonneg (sq i) c]
    have e : pruned B w ∅ = ⊤ := (step_eq_right (isSubbundlePair_bot Bdl.top)).2 ((slopesGe_top ⊥).mono (by linarith))
    rw [gap_of_le (Finset.sup_le fun j hj => inf_le_of_right_le (by
      simpa [e, show (⊤ : L.Sub Unit).pow ι = ⊤ by apply GaussianFoundations.Lin.Sub.ext; intro; simp] using hY j hj ∅ (by simp) (by rw [sdiff_empty]; nlinarith [hS j hj])))]
    simp
  | succ l ih =>
    have h₀ := h.step (-(2 * c))
    set B₀ := fun i => step ⊥ (B i) (-(2 * c))
    obtain ⟨r, hr⟩ : ∃ r, ∑ i ∈ s, (rk (B i) - rk (B₀ i)) = r := ⟨_, rfl⟩
    have r0 : 0 ≤ r := hr ▸ sum_nonneg fun i _ => sub_nonneg.2 (rk_mono (step_le (sq i) _))
    have r1 : 2 * c * r ≤ a := by rw [← hr, mul_sum]; exact (sum_le_sum fun i _ => mul_quot_step_le_ht (sq i) _).trans ha
    have r2 : c * r + ∑ i ∈ s, h1 ⊥ (B i) (2 * c) ≤ ∑ i ∈ s, h1 ⊥ (B i) c := by
      rw [← hr, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := h1_step (sq i) (-(2 * c))
      rw [neg_neg] at this
      linarith [le_h1 (sq i) (h₀.bdl i) bot_le (step_le (sq i) _) c]
    let J' := J.sigma fun j => {T ∈ (S j).powerset | #T ≤ 3 * r + q}
    have M {x} (hx : x ∈ J') : x.1 ∈ J ∧ x.2 ⊆ S x.1 ∧ #x.2 ≤ 3 * r + q := by simpa [J'] using hx
    let X := J'.sup fun x => letters ι B x.2 ⊓ (letters ι B₀ (S x.1 \ x.2) ⊓ G x.1)
    have a₁ := gap_flagCountCondition (Y := X ⊔ Y) h.disjoint h₀.on h.on h₀.bdl h.bdl (fun i => step_le (sq i) _) hH hp s (3 * r + q) J S G hG
      (le_sup_of_le_right lY) fun j hj T hT c => le_sup_of_le_left (le_sup_of_le (b := ⟨j, T⟩) (by simp [J', hj, hT, c]) le_rfl)
    have a₂ : gap p X Y ≤ _ := ih (c := 2 * c) (n := 3 * r + q) (w := w - 2 * c * n) (by positivity) (by positivity) (by linarith)
      (by rwa [pow_succ, mul_assoc] at hd) (by rw [pow_succ] at hw; linarith) J' _ _ (fun x hx => (M hx).2.2)
      (fun x hx => have g := hG _ (M hx).1; ⟨(M hx).2.1.trans g.1, inf_le_of_right_le g.2.1, fun i hi =>
        (Lies _).inf (lies_letters h.disjoint h₀.on (by simp [hi])) (g.2.2 i ((M hx).2.1 hi))⟩) fun ⟨j, R⟩ hx T hT e => by
        obtain ⟨hj, hR, -⟩ := M hx
        dsimp only at hj hR hT e ⊢
        refine le_trans ?_ (hY j hj (T ∪ S j \ R) (union_subset (hT.trans hR) sdiff_subset)
          (by rwa [show S j \ (T ∪ S j \ R) = R \ T by clear * - hR; grind]))
        have A := adds_sub_sub (h.finiteHeight_pruned (w := w - 2 * c * n) (S := T)) (h₀.isBundle_finset_inf (S j \ R))
          (Indep.finsetInf fun i hi => On.indep_compl (h₀.on i) (h.on_pruned fun k hk =>
            (h.disjoint (ne_of_mem_of_not_mem (hT hk) (mem_sdiff.1 hi).2)).subset_compl_right)).symm
        have k : (#(S j \ R) : ℝ) ≤ n := (Nat.cast_le.2 (card_le_card sdiff_subset)).trans (hS j hj)
        have : pruned B (w - 2 * c * n) T ⊓ (S j \ R).inf B₀ ≤ pruned B w (T ∪ S j \ R) :=
          SlopesGe.le_step (isSubbundlePair_bot (h.isBundle_finset_inf _)) ((A.ge h.slopes_pruned (h₀.slopes_inf (fun i => slopesGe_step (sq i) _) _)).mono
            (by nlinarith)) A.isSubbundlePair_tensor bot_le (by rw [inf_union]; exact inf_le_inf h.pruned_le (inf_mono_fun fun i _ => step_le (sq i) _))
        rw [← inf_assoc, letters_eq h₀.bdl, ← sheaf_inf (Bdl.pow h.finiteHeight_pruned) (Bdl.pow (h₀.isBundle_finset_inf _))]
        exact inf_le_inf_right _ (sheaf_mono (Bdl.pow h.finiteHeight_pruned) fun x hx => Lin.Sub.mem_pow.2 fun i =>
          this ⟨Lin.Sub.mem_pow.1 hx.1 i, Lin.Sub.mem_pow.1 hx.2 i⟩)
    rw [hr, sub_add_cancel_left] at a₁
    refine (gap_mono (le_sup_left (b := X)) le_rfl fun t => le_trans (sat.mono (sup_le ?_ ?_)) ((hp t).trans (sat.mono lY))).trans ?_
    · exact Finset.sup_le fun j hj => inf_le_of_right_le (hG j hj).2.1
    · exact Finset.sup_le fun x hx => inf_le_of_right_le (inf_le_of_right_le (hG _ (M hx).1).2.1)
    · rw [gap_sup]; push_cast; linarith

end Letters

def Prunes (m d : ℕ) (r : ℝ) : Prop := ∃ l q : ℕ, 0 < m ∧ 4 * q * 2 ^ l ≤ m ∧ 4 * m ≤ d * 2 ^ l ∧ l * Real.exp (-q) ≤ r

open Filter Topology in
theorem exists_prunes : ∃ (m d : ℕ → ℕ) (r : ℕ → ℝ), Tendsto m atTop atTop ∧ Tendsto (fun n => (d n : ℝ) / m n) atTop (𝓝 0) ∧
    Tendsto r atTop (𝓝 0) ∧ ∀ n, Prunes (m n) (d n) (r n) := by
  refine ⟨fun n => 4 * (n + 1) * 2 ^ n, fun n => 16 * (n + 1), fun n => n * Real.exp (-n),
    tendsto_atTop_mono (fun n => show n ≤ _ by nlinarith [n.one_le_two_pow]) tendsto_id, ?_, ?_,
    fun n => ⟨n, n, by positivity, by dsimp only; gcongr; omega, by linarith, le_rfl⟩⟩
  · refine ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop 4).congr fun n => ?_
    push_cast; field_simp; norm_num
  · simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop

theorem Prunes.pos {m d r} : Prunes m d r → 0 < m := fun ⟨_, _, h, _⟩ => h
theorem Prunes.nonneg {m d r} : Prunes m d r → 0 ≤ r := fun ⟨_, _, _, _, _, h⟩ => le_trans (by positivity) h

theorem Letters.prune [Sheaves L] (h : Letters U B) {p : Bool} {N H Y : L.Sheaf ι} {m d : ℕ} {a r : ℝ} (P : Prunes m d r) (a0 : 0 < a)
    (ha : ∀ i, ht (B i) ≤ a / m) (hH : ∀ i, Lies (U i)ᶜ H) (hp : p → sat N ≤ sat H) (lY : H ≤ Y) {β : Type} (J : Finset β) (S : β → Finset ℕ)
    (G : β → L.Sheaf ι) (hG : ∀ j ∈ J, S j ⊆ range m ∧ G j ≤ N ∧ ∀ i ∈ S j, Lies (U i)ᶜ (G j))
    (hY : ∀ j ∈ J, ∀ T ⊆ S j, #(S j \ T) ≤ d → sheaf ((pruned B (15 * a) T).pow ι) ⊓ G j ≤ Y) :
    gap p (J.sup fun j => sheaf (((S j).inf B).pow ι) ⊓ G j) Y ≤ r * gap p N H := by
  obtain ⟨l, q, m0, hq, hd, hr⟩ := P
  have z : 0 ≤ gap p N H := (gap_of_le bot_le).ge.trans (gap_mono bot_le le_rfl hp)
  have c0 : 0 < a / m := by positivity
  have e : m * (a / m) = a := by field_simp
  generalize a / m = c at ha c0 e
  have s : ∑ i ∈ range m, ht (B i) ≤ a := by simpa [e] using sum_le_sum (s := range m) fun i _ => ha i
  have := sum_le_sum (s := range m) fun i _ => h1_le_ht (isSubbundlePair_bot (h.bdl i)) c0.le
  have hq : (4 * q * 2 ^ l : ℝ) * c ≤ m * c := by gcongr ?_ * _; exact_mod_cast hq
  have hd : (4 * m : ℝ) * c ≤ (d * 2 ^ l) * c := by gcongr ?_ * _; exact_mod_cast hd
  have q0 : 0 ≤ q * c := by positivity
  simp only [← letters_eq h.bdl]
  exact (h.gap_quotas (d := d) (n := m) hH hp lY s q.cast_nonneg l c0 m.cast_nonneg (by linarith) (by linarith) (w := 15 * a) (by linarith) J S G
    (fun j hj => by simpa using card_le_card (hG j hj).1) hG fun j hj T hT c => hY j hj T hT (mod_cast c)).trans (by gcongr)

end GaussianFoundations.Heights
end
end

-- Graphs/Heights/Relations.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Lin.Sub Sheaf
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {P R : L.Sub ι} {P' : L.Sub κ} {Q : L.Sub Unit} {w₀ w : ℝ}

theorem h1_inf_pow (h : Bdl R) (h' : Bdl Q) (i : Indep R Q) (w) : h1 (R ⊓ Q.pow ι) R w ≤ (1 - rk Q) * h1 ⊥ R w := by
  have a := (adds_pow_quot (isSubbundlePair_bot h) h').symm.h0_le_add 0 w
  have b := h0_sub_h1 (R ⊓ Q.pow ι) R w
  have c := h0_sub_h1 ⊥ R w
  simp only [bot_sup_eq, neg_zero, h0_top h' le_rfl, zero_add, rk_top, rk_bot, ht_bot, Nat.card_unique, Nat.cast_one,
    ht_inf_pow h h' i, rk_inf_pow i] at a b c
  linear_combination a - b + (1 - rk Q) * c

theorem h1_ker_le (f : Mat ι Unit) (h : Bdl P) (s : SlopesGe 0 ⊥ P (-w₀)) (w0 : 0 ≤ w₀) (l : w₀ ≤ w) :
    (ht P - ht (P ⊓ ker f)) + h1 ⊥ (P ⊓ ker f) w ≤ w₀ := by
  have r : Bdl (P ⊓ ker f) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have a := h0_sub_le (isSubbundlePair_bot r) ⟨r, h, inf_le_left⟩ w₀
  have b := h0_sub_h1 ⊥ (P ⊓ ker f) w₀
  rw [s.h0_eq (isSubbundlePair_bot h) (by simp), ← rk_exact f P] at a
  linarith [h1_anti (isSubbundlePair_bot r) l, mul_le_mul_of_nonneg_left (rk_le_one (P.map f)) w0]

theorem h1_relations (f : Mat ι Unit) (f' : Mat κ Unit) (h : Bdl P) (h' : Bdl P') (i : Indep P P') (s : SlopesGe 0 ⊥ P (-w₀))
    (s' : SlopesGe 0 ⊥ P' (-w₀)) (l : 2 * w₀ ≤ w) : h1 ⊥ (P.prod P' ⊓ ker (f.copair f')) w ≤
      (1 - rk (P'.map f')) * h1 ⊥ (P ⊓ ker f) w + (1 - rk (P.map f)) * h1 ⊥ (P' ⊓ ker f') w := by
  let φ : Mat (ι × κ) (ι ⊕ κ) := .pair ((Mat.pull (·, ())).comp (f'.right ι)) (-(Mat.pull ((), ·)).comp (f.left κ))
  have app (u : ι × κ → L.M) : φ.app u = Sum.elim (fun i => f'.app (fun k => u (i, k)) ()) (-fun k => f.app (fun i => u (i, k)) ()) := by
    simp [φ]
  have mem (x : ι → L.M) (x' : κ → L.M) : Sum.elim x x' ∈ P.prod P' ⊓ ker (f.copair f') ↔ (x ∈ P ∧ x' ∈ P') ∧ f.app x + f'.app x' = 0 := by simp
  have comm (u : ι × κ → L.M) : f.app (fun i => f'.app (fun k => u (i, k)) ()) = f'.app fun k => f.app (fun i => u (i, k)) () :=
    funext fun _ => Mat.app_comm f f' (fun i k => u (i, k)) () ()
  have r : Bdl (P ⊓ ker f) := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have r' : Bdl (P' ⊓ ker f') := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  have q : IsSubbundlePair ((P.tens P').map φ) (P.prod P' ⊓ ker (f.copair f')) := ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, b⟩ := mem_tens.1 hu
    rw [app, mem, map_neg, comm]
    exact ⟨⟨by simpa only [Mat.app_pi] using f'.app_mem a (), neg_mem (by simpa only [Mat.app_pi] using f.app_mem b ())⟩, by simp⟩⟩
  have a : h1 ⊥ ((P.tens P').map φ) w ≤ 0 := by
    have A := adds_tens_sub (isSubbundlePair_bot h) h'
    rw [show (⊥ : L.Sub ι).tens P' = ⊥ from isProduct_tens.bot P'] at A
    simpa [(A.ge s s').h1_eq (w := w) A.isSubbundlePair_tensor (by linarith)] using h1_map_le φ A.isSubbundlePair_tensor w
  have q₁ : IsSubbundlePair (P ⊓ ker f ⊓ (P'.map f').pow ι) (P ⊓ ker f) := ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), r, inf_le_left⟩
  have q₂ : IsSubbundlePair (P' ⊓ ker f' ⊓ (P.map f).pow κ) (P' ⊓ ker f') := ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), r', inf_le_left⟩
  have split (z : ι ⊕ κ → L.M) : ∃ x x', z = Sum.elim x x' := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  have b := h1_le_of_sup (HarderNarasimhanLattice.Pair.prod q₁ q₂) q (fun z hz => by
      obtain ⟨x, x', rfl⟩ := split z
      obtain ⟨hx, hx'⟩ := mem_prod.1 hz
      obtain ⟨u, hu, e⟩ := (tens_map (X := P ⊓ ker f) (Y := P') (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) f').le
        (show (fun p => x p.1) ∈ _ from mem_tens.2 ⟨fun _ => hx.1, mem_pow.1 hx.2⟩)
      obtain ⟨v, hv, e'⟩ := (map_tens (X := P) (Y := P' ⊓ ker f') (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) f).le
        (show (fun p => x' p.2) ∈ _ from mem_tens.2 ⟨mem_pow.1 hx'.2, fun _ => hx'.1⟩)
      replace hu := mem_tens.1 hu
      replace hv := mem_tens.1 hv
      simp only [mem_inf, mem_comap, mem_bot, forall_and] at hu hv
      refine ⟨u - v, sub_mem (mem_tens.2 ⟨hu.1.1, hu.2⟩) (mem_tens.2 ⟨hv.1, hv.2.1⟩), ?_⟩
      rw [map_sub, app, app]; ext (j | j)
      · simpa [hv.2.2] using congrFun e (j, ())
      · simpa [hu.1.2] using congrFun e' ((), j))
    (le_antisymm (sup_le (fun z hz => by simp_all) q.le) fun z hz => by
      obtain ⟨x, x', rfl⟩ := split z
      obtain ⟨⟨hx, hx'⟩, e⟩ := (mem ..).1 hz
      have : (fun _ => f.app x ()) ∈ (P.map f).tens (P'.map f') :=
        mem_tens.2 ⟨fun _ => ⟨x, hx, rfl⟩, fun _ => ⟨-x', neg_mem hx', (map_neg ..).trans (neg_eq_of_add_eq_zero_left e)⟩⟩
      rw [map_tens (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), tens_map i] at this
      obtain ⟨_, ⟨u, hu, rfl⟩, e'⟩ := this
      have e' : f.app (fun i => f'.app (fun k => u (i, k)) ()) = f.app x := funext fun _ => by simpa using congrFun e' ((), ())
      have d := sub_mem hz (q.le ⟨u, hu, rfl⟩)
      refine mem_sup.2 ⟨_, ?_, _, ⟨u, hu, rfl⟩, sub_add_cancel ..⟩
      rw [app, ← Sum.elim_sub_sub] at d ⊢
      have z := (map_sub f.app x _).trans (sub_eq_zero.2 e'.symm)
      rw [mem, z, zero_add] at d
      exact mem_prod.2 ⟨⟨d.1.1, z⟩, d.1.2, d.2⟩) w
  rw [h1_prod q₁ q₂] at b
  linarith [h1_subadd (isSubbundlePair_bot q.left) q w, h1_inf_pow r (Bdl.map (f := f') h') (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) w, h1_inf_pow r' (Bdl.map (f := f) h) (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) w]

theorem height_sup_le_of_small [Sheaves L] {S} {F F' I : L.Sheaf Unit} {r : ℝ} (o : Lies S F) (oI : Lies S I) (o' : Lies Sᶜ F') (r0 : 0 ≤ r)
    (h : len (I ⊓ sheaf (sat F')) (F ⊔ F') ≤ r * len (sheaf (sat F')) F') :
    height (F ⊔ F') ≤ height I + (1 - rk (sat F')) * height F + ((1 - rk (sat F)) + (1 - rk (sat I)) + r) * height F' := by
  have E {F G : L.Sheaf Unit} (a : Sheaf.Apart F (sheaf (sat G))) :
      height (F ⊓ sheaf (sat G)) = rk (sat G) * height F + rk (sat F) * ht (sat G) := by
    rw [← mul_sheaf a, height_mul a, sat_sheaf (isBundle_sat G), height_sheaf (isBundle_sat G)]
  have oX := lies_sheaf (Lies.on_sat o')
  have oJ := lies_sheaf (Lies.on_sat oI)
  have l := le_sheaf_sat F'
  have s (G : L.Sheaf Unit) := sat_sheaf (isBundle_sat G)
  have t (G : L.Sheaf Unit) := height_sheaf (isBundle_sat G)
  have a := len_triangle (F := sheaf (sat F')) (G := sheaf (sat I) ⊓ sheaf (sat F') ⊔ F') (H := F ⊔ F') (by simp [s])
    (by simp [s, le_sup_of_le_right])
  have b := len_triangle (F := sheaf (sat I) ⊓ sheaf (sat F')) (G := I ⊓ sheaf (sat F')) (H := F ⊔ F') (by simp [s])
    (by simp [s, le_sup_of_le_right])
  have c := height_sup_add_inf (sheaf (sat I) ⊓ sheaf (sat F')) F'
  have d := height_sup_add_inf F (sheaf (sat F'))
  rw [len_sup_eq, len_of_le (le_sup_right : F' ≤ F ⊔ F'), sup_eq_right.2 (le_sup_right : F' ≤ F ⊔ F'), len_of_ge (sup_le inf_le_right l), len,
    show sheaf (sat F') ⊔ (F ⊔ F') = F ⊔ sheaf (sat F') by order] at a
  rw [len_of_ge (inf_le_inf_right _ (le_sheaf_sat I))] at b
  rw [show sheaf (sat I) ⊓ sheaf (sat F') ⊓ F' = F' ⊓ sheaf (sat I) by order] at c
  rw [len_of_ge l] at h
  simp only [E (Lies.apart_compl o oX), E (Lies.apart_compl oI oX), E (Lies.apart_compl oJ oX), E (Lies.apart_compl oJ o').symm, s, t] at a b c d h
  have x := ht_nonneg (isBundle_sat F')
  have k (G : L.Sheaf Unit) := sub_nonneg.2 (rk_le_one (sat G))
  linarith [mul_nonneg r0 x, mul_nonneg (k I) x, mul_nonneg (k F') (height_nonneg I), mul_nonneg (rk_nonneg (sat F')) (ht_nonneg (isBundle_sat I)),
    mul_le_mul_of_nonneg_left (ht_sat_le F') (k F)]

end GaussianFoundations.Heights
end
end

-- Graphs/Heights/Binomial.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Finset Filter Topology MeasureTheory

def binMean (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m + 1, f => (1 - p) * binMean p m f + p * binMean p m fun j => f (j + 1)

variable {p r : ℝ} {f g : ℕ → ℝ}

@[simp] theorem binMean_const (p m c) : binMean p m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [binMean, ih]; ring

theorem binMean_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) (m) (h : ∀ j, f j ≤ g j) : binMean p m f ≤ binMean p m g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (by linarith)) (mul_le_mul_of_nonneg_left (ih fun j => h _) h0)

theorem binMean_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (m) (h : ∀ j, 0 ≤ f j) : 0 ≤ binMean p m f := by
  simpa using binMean_mono h0 h1 m h

theorem binMean_sq (p a b c : ℝ) (m) :
    binMean p m (fun j => a + b * (j + c) ^ 2) = a + b * ((m * p + c) ^ 2 + m * (p * (1 - p))) := by
  induction m generalizing c with
  | zero => simp [binMean]
  | succ m ih => simp only [binMean, Nat.cast_succ, add_assoc, ih]; ring

theorem binMean_le_sqrt (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ} {a : ℝ} (h : ∀ j, f j ≤ a + |j - m * p|) : binMean p m f ≤ a + √m := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simpa [binMean] using h 0
  have s : 0 < √m := by positivity
  have e := Real.mul_self_sqrt m.cast_nonneg
  refine (binMean_mono (g := fun j => (a + √m / 2) + (2 * √m)⁻¹ * (j + -(m * p)) ^ 2) h0 h1 m fun j => (h j).trans ?_).trans ?_
  · have : |j - m * p| - √m / 2 ≤ (2 * √m)⁻¹ * (j + -(m * p)) ^ 2 := by
      rw [le_inv_mul_iff₀ (by positivity)]; nlinarith [sq_nonneg (|j - m * p| - √m), sq_abs (j - m * p)]
    linarith
  · have : (2 * √m)⁻¹ * ((m * p + -(m * p)) ^ 2 + m * (p * (1 - p))) ≤ √m / 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show p * (1 - p) ≤ 1 by nlinarith) m.cast_nonneg]
    rw [binMean_sq]; linarith

def deficit (p : ℝ) (m k : ℕ) : ℝ := binMean p m fun j => (k - j : ℕ)

@[simp] theorem deficit_zero (p m) : deficit p m 0 = 0 := by simp [deficit]
@[simp] theorem deficit_nil (p k) : deficit p 0 k = k := rfl

theorem deficit_succ (p m k) : deficit p (m + 1) (k + 1) = (1 - p) * deficit p m (k + 1) + p * deficit p m k := by
  simp [deficit, binMean]

theorem deficit_add_one (p m k) : deficit p m (k + 1) = deficit p m k + (1 - binTail p m (k + 1)) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => cases k <;> simp only [deficit_succ, binTail_succ, ih, deficit_zero, binTail_zero] <;> ring

theorem binTail_succ_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (m k) : binTail p (m + 1) (k + 1) ≤ binTail p m k := by
  rw [binTail_succ]; nlinarith [binTail_antitone h0 h1 m k.le_succ]

theorem deficit_sub_le (h0 : 0 ≤ p) (l : p ≤ r) (h1 : r ≤ 1) (m k) :
    deficit p m k - deficit r m k ≤ (r - p) * m * (1 - binTail p m (k + 1)) := by
  have h := l.trans h1
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    obtain _ | k := k
    · rw [deficit_zero, deficit_zero, sub_self]
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sub_nonneg.2 (binTail_le_one h0 h ..))
    have a := mul_le_mul_of_nonneg_left (ih (k + 1)) (sub_nonneg.2 h)
    have b := mul_le_mul_of_nonneg_left (ih k) h0
    have c := mul_le_mul_of_nonneg_left ((binTail_succ_le h0 h m (k + 1)).trans (binTail_mono h0 l h1 ..)) (sub_nonneg.2 l)
    rw [binTail_succ] at c ⊢
    rw [deficit_succ, deficit_succ]
    rw [deficit_add_one r] at a ⊢
    push_cast; linarith

variable {β : Type*} {l : Filter β} {m k : β → ℕ} {t t₁ δ : ℝ} (hm : Tendsto m l atTop)
  (hk : Tendsto (fun n => (k n : ℝ) / m n) l (𝓝 (1 - t)))
include hm hk

theorem eventually_error (hδ : 0 < δ) : ∀ᶠ n in l, |k n - m n * (1 - t)| + √(m n) ≤ m n * δ := by
  have a := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  filter_upwards [((hk.sub_const (1 - t)).abs.add a).eventually_le_const (by simpa using hδ), hm.eventually_gt_atTop 0] with n h p
  have p : (0 : ℝ) < m n := mod_cast p
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h p.le)
  simp only [Function.comp, mul_add, ← div_eq_mul_inv, Real.div_sqrt, div_sub' p.ne', abs_div, abs_of_pos p, mul_div_cancel₀ _ p.ne']

theorem eventually_binTail (ht : t₁ < t) (hδ : 0 < δ) :
    ∀ᶠ n in l, ∀ p, 0 ≤ p → p ≤ 1 → 1 - t₁ ≤ p → 1 - binTail p (m n) (k n + 1) ≤ δ := by
  have e : 0 < (t - t₁) / 2 := by linarith
  filter_upwards [((tendsto_hoeffding e).comp hm).eventually_le_const hδ, eventually_error hm hk e] with n a b p h0 h1 h
  refine (one_sub_binTail_hoeffding h0 h1 e.le ?_).trans a
  push_cast
  linarith [le_abs_self (k n - m n * (1 - t)), Real.sqrt_nonneg (m n), mul_le_mul_of_nonneg_left h (m n).cast_nonneg]

theorem eventually_deficit (ht : t₁ < t) (hδ : 0 < δ) : ∀ᶠ n in l, ∀ p r, 0 ≤ p → p ≤ r → r ≤ 1 → 1 - t₁ ≤ r →
    deficit p (m n) (k n) - deficit r (m n) (k n) ≤ m n * max (1 - p - t) 0 + m n * δ * (r - p) ∧
      binMean p (m n) (fun j => max (m n * max (1 - p - t) 0 - (k n - j : ℕ)) 0) ≤ m n * δ * (r - p) := by
  have e : 0 < (t - t₁) / 2 := by linarith
  filter_upwards [eventually_binTail (t₁ := (t + t₁) / 2) hm hk (by linarith) hδ, eventually_error hm hk (mul_pos hδ e)]
    with n a b p r h0 h h1 hr
  have hp := h.trans h1
  have big (H : (t - t₁) / 2 ≤ r - p) : |k n - m n * (1 - t)| + √(m n) ≤ m n * δ * (r - p) := b.trans (by rw [mul_assoc]; gcongr)
  have z : 0 ≤ m n * max (1 - p - t) 0 := by positivity
  have d := sub_nonneg.2 h
  constructor
  · obtain H | H := le_total ((t - t₁) / 2) (r - p)
    · have : deficit p (m n) (k n) ≤ m n * max (1 - p - t) 0 + |k n - m n * (1 - t)| + √(m n) := binMean_le_sqrt h0 hp fun j => by
        obtain c | c := le_total j (k n)
        · rw [Nat.cast_sub c]
          linarith [le_abs_self (k n - m n * (1 - t)), neg_abs_le (j - m n * p),
            mul_le_mul_of_nonneg_left (le_max_left (1 - p - t) 0) (m n).cast_nonneg]
        · rw [Nat.sub_eq_zero_of_le c, Nat.cast_zero]; positivity
      have : 0 ≤ deficit r (m n) (k n) := binMean_nonneg (h0.trans h) h1 _ fun _ => Nat.cast_nonneg _
      linarith [big H]
    · have := mul_le_mul_of_nonneg_left (a p h0 hp (by linarith)) (show 0 ≤ (r - p) * m n by positivity)
      linarith [deficit_sub_le h0 h h1 (m n) (k n)]
  · obtain H | H := le_total (1 - p - t) 0
    · simp only [max_eq_right H, mul_zero, zero_sub, fun j : ℕ => max_eq_right (neg_nonpos.2 (j.cast_nonneg (α := ℝ))), binMean_const]
      positivity
    · refine (binMean_le_sqrt h0 hp fun j => max_le ?_ (by positivity)).trans (big (by linarith))
      have : (k n : ℝ) ≤ (k n - j : ℕ) + j := mod_cast le_tsub_add
      rw [max_eq_left H]
      linarith [neg_abs_le (k n - m n * (1 - t)), le_abs_self (j - m n * p)]

end GaussianFoundations.Heights
end
end

-- Graphs/Heights/OrderStatistics.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Finset MeasureTheory Places
open scoped ENNReal

open Classical in
def hits {m : ℕ} (A : Set ℝ≥0∞) (e : Fin m → ℝ≥0∞) : ℕ := #{i | e i ∈ A}

abbrev upTo (a : ℝ) : Set ℝ≥0∞ := Set.Iic (ENNReal.ofReal a)

variable {m k : ℕ} {A : Set ℝ≥0∞}

theorem measurable_hits {X : Type*} [MeasurableSpace X] {A : X → Set ℝ≥0∞} {e : X → Fin m → ℝ≥0∞}
    (h : ∀ i, MeasurableSet {x | e x i ∈ A x}) : Measurable fun x => hits (A x) (e x) := by
  simp only [hits, card_filter]
  exact Finset.measurable_sum _ fun i _ => .ite (h i) measurable_const measurable_const

theorem measurable_hits_upTo : Measurable fun x : (Fin m → ℝ≥0∞) × ℝ => hits (upTo x.2) x.1 :=
  measurable_hits fun _ => by simp only [Set.mem_Iic]; exact measurableSet_le (by fun_prop) (by fun_prop)

theorem volume_below (x : ℝ≥0∞) : volume.restrict (Set.Ioi 0) {a | ENNReal.ofReal a < x} = x := by
  rw [Measure.restrict_apply' measurableSet_Ioi]
  obtain rfl | h := eq_or_ne x ∞
  · simp
  rw [show {a | ENNReal.ofReal a < x} ∩ Set.Ioi 0 = Set.Ioo 0 x.toReal from
    Set.ext fun a => and_comm.trans (and_congr_right fun p => ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt p) h)]
  simp [h]

theorem sum_eq_lintegral (e : Fin m → ℝ≥0∞) (s : Finset (Fin m)) :
    ∑ i ∈ s, e i = ∫⁻ a in Set.Ioi 0, (#{i ∈ s | ENNReal.ofReal a < e i} : ℕ) := by
  have M i : MeasurableSet {a | ENNReal.ofReal a < e i} := measurableSet_lt (by fun_prop) (by fun_prop)
  simp only [card_filter]; push_cast
  rw [lintegral_finsetSum _ fun i _ => .ite (M i) measurable_const measurable_const]
  exact sum_congr rfl fun i _ => (volume_below (e i)).symm.trans (by simpa [Set.indicator_apply] using
    (lintegral_indicator_one (μ := volume.restrict (Set.Ioi 0)) (M i)).symm)

theorem exists_least (e : Fin m → ℝ≥0∞) (h : k ≤ m) : ∃ s : Finset (Fin m), #s = k ∧ ∀ i ∈ s, ∀ j ∉ s, e i ≤ e j := by
  induction k with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨s, c, H⟩ := ih (by omega)
    obtain ⟨i, hi, l⟩ := sᶜ.exists_min_image e (card_pos.1 (by simp [card_compl]; omega))
    simp only [mem_compl] at hi l
    exact ⟨insert i s, by simp [hi, c], by grind⟩

theorem wordOrder_eq (h : k ≤ m) (e : Fin m → ℝ≥0∞) : wordOrder k e = ∫⁻ a in Set.Ioi 0, (k - hits (upTo a) e : ℕ) := by
  refine le_antisymm ?_ (Finset.le_inf fun s hs => ?_)
  · obtain ⟨s, c, H⟩ := exists_least e h
    refine (inf_le (mem_powersetCard_univ.2 c)).trans ?_
    rw [sum_eq_lintegral]
    refine lintegral_mono fun a => Nat.cast_le.2 ?_
    obtain E | ⟨i, hi⟩ := ({i ∈ s | ENNReal.ofReal a < e i}).eq_empty_or_nonempty
    · simp [E]
    have := s.card_filter_add_card_filter_not fun i => ENNReal.ofReal a < e i
    have : hits (upTo a) e ≤ #{i ∈ s | ¬ENNReal.ofReal a < e i} := card_le_card fun j hj => by
      simp only [mem_filter, Set.mem_Iic, not_lt] at hi hj ⊢
      exact ⟨by_contra fun n => hi.2.not_ge ((H i hi.1 j n).trans hj.2), hj.2⟩
    omega
  · rw [sum_eq_lintegral]
    refine lintegral_mono fun a => Nat.cast_le.2 ?_
    have := s.card_filter_add_card_filter_not fun i => ENNReal.ofReal a < e i
    have := mem_powersetCard_univ.1 hs
    have : #{i ∈ s | ¬ENNReal.ofReal a < e i} ≤ hits (upTo a) e := card_le_card fun j => by simp
    omega

theorem le_hits {e : Fin m → ℝ≥0∞} (h : wordOrder k e < ∞) : k ≤ hits (Set.Iio ∞) e := by
  obtain ⟨s, hs, H⟩ := Finset.inf_lt_iff.1 h
  exact mem_powersetCard_univ.1 hs ▸ card_le_card fun i hi => by simpa using ENNReal.sum_lt_top.1 H i hi

variable (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ]

theorem lintegral_hits (hA : MeasurableSet A) {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∫⁻ e, ENNReal.ofReal (f (hits A e)) ∂Measure.pi (fun _ : Fin m => μ) = ENNReal.ofReal (binMean (μ.real A) m f) := by
  classical
  induction m generalizing f with
  | zero => simp [hits, binMean]
  | succ m ih =>
    have M {m} : Measurable fun e : Fin m → ℝ≥0∞ => ENNReal.ofReal (f (hits A e)) :=
      (measurable_of_countable fun j => ENNReal.ofReal (f j)).comp (measurable_hits fun i => measurable_pi_apply i hA)
    have P := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
    have E x (e : Fin m → ℝ≥0∞) : hits A ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ≥0∞) 0).symm (x, e)) =
        hits A e + if x ∈ A then 1 else 0 := by
      simp only [hits, card_filter, Fin.sum_univ_succ]; simp [add_comm, Fin.insertNthEquiv]
    have N {f} := binMean_nonneg (f := f) (measureReal_nonneg (μ := μ) (s := A)) measureReal_le_one m
    rw [← P.lintegral_comp M, lintegral_prod _ (by exact (M.comp P.measurable).aemeasurable), ← lintegral_add_compl _ hA,
      setLIntegral_congr_fun hA (g := fun _ => _) fun x h => by simpa only [E, h, ite_true] using ih (f := fun j => f (j + 1)) fun j => hf _,
      setLIntegral_congr_fun hA.compl (g := fun _ => _) fun x (h : x ∉ A) => by simpa only [E, h, ite_false, add_zero] using ih hf,
      binMean, ← probReal_compl_eq_one_sub hA, ENNReal.ofReal_add (mul_nonneg (by simp) (N hf)) (mul_nonneg (by simp) (N fun j => hf _))]
    simp only [ENNReal.ofReal_mul measureReal_nonneg]
    simp [mul_comm, add_comm]

theorem lintegral_deficit (hA : MeasurableSet A) :
    ∫⁻ e, (k - hits A e : ℕ) ∂Measure.pi (fun _ : Fin m => μ) = ENNReal.ofReal (deficit (μ.real A) m k) := by
  simpa only [ENNReal.ofReal_natCast] using! lintegral_hits μ hA (f := fun j => (k - j : ℕ)) fun _ => Nat.cast_nonneg _

def wordLaw (m k : ℕ) : Measure ℝ≥0∞ := (Measure.pi fun _ : Fin m => μ).map (wordOrder k)

theorem lintegral_wordLaw_Ioo (h : k ≤ m) : ∫⁻ a in Set.Ioi 0, wordLaw μ m k (Set.Ioo (.ofReal a) ∞) ≤
    ∫⁻ a in Set.Ioi 0, .ofReal (deficit (μ.real (upTo a)) m k - deficit (μ.real (Set.Iio ∞)) m k) := by
  have W := measurable_wordOrder (m := m) k
  have S : MeasurableSet {x : (Fin m → ℝ≥0∞) × ℝ | wordOrder k x.1 ∈ Set.Ioo (.ofReal x.2) ∞} :=
    (measurableSet_lt measurable_snd.ennreal_ofReal (W.comp measurable_fst)).inter (W.comp measurable_fst measurableSet_Iio)
  have C := measurable_of_countable fun j : ℕ => ((k - j : ℕ) : ℝ≥0∞)
  have M := C.comp (measurable_hits (m := m) (A := fun _ => Set.Iio ∞) (e := id) fun i => measurable_pi_apply i measurableSet_Iio)
  simp only [wordLaw, Measure.map_apply W measurableSet_Ioo]
  refine ((Measure.prod_apply_symm S).symm.trans (Measure.prod_apply S)).trans_le ?_
  calc _ ≤ ∫⁻ e, (∫⁻ a in Set.Ioi 0, ((k - hits (upTo a) e : ℕ) - (k - hits (Set.Iio ∞) e : ℕ))) ∂Measure.pi fun _ : Fin m => μ :=
        lintegral_mono fun e => by
          by_cases l : wordOrder k e < ∞
          · simp only [Nat.sub_eq_zero_of_le (le_hits l), Nat.cast_zero, tsub_zero, ← wordOrder_eq h]
            refine le_trans ?_ (volume_below _).le
            apply measure_mono
            exact fun _ h => h.1
          · simp [l]
    _ = _ := by
      rw [lintegral_lintegral_swap (by exact ((C.comp measurable_hits_upTo).sub (M.comp measurable_fst)).aemeasurable)]
      congr 1; ext a
      rw [lintegral_sub (by exact M), lintegral_deficit μ measurableSet_Iic, lintegral_deficit μ measurableSet_Iio, ENNReal.ofReal_sub]
      · exact binMean_nonneg (by simp) measureReal_le_one _ fun _ => Nat.cast_nonneg _
      · rw [lintegral_deficit μ measurableSet_Iio]; simp
      · refine .of_forall fun e => Nat.cast_le.2 (Nat.sub_le_sub_left (card_le_card fun i => ?_) _)
        simpa using fun h : e i ≤ .ofReal a => h.trans_lt ENNReal.ofReal_lt_top

set_option maxHeartbeats 2400000 in
theorem lintegral_wordLaw_upTo (h : k ≤ m) {g : ℝ → ℝ} (hg : Measurable g) {J : ℝ}
    (hJ : .ofReal J ≤ ∫⁻ a in Set.Ioi 0, .ofReal (g a)) : ∫⁻ b in Set.Ioc 0 J, wordLaw μ m k (upTo b) ≤
      ∫⁻ a in Set.Ioi 0, .ofReal (binMean (μ.real (upTo a)) m fun j => max (g a - (k - j : ℕ)) 0) := by
  have W := measurable_wordOrder (m := m) k
  have S : MeasurableSet {x : (Fin m → ℝ≥0∞) × ℝ | wordOrder k x.1 ≤ .ofReal x.2} := measurableSet_le (by fun_prop) (by fun_prop)
  simp only [wordLaw, Measure.map_apply W measurableSet_Iic, ← lintegral_hits μ measurableSet_Iic fun _ => le_max_right _ _]
  refine ((Measure.prod_apply_symm S).symm.trans (Measure.prod_apply S)).trans_le ?_
  rw [← lintegral_lintegral_swap (by exact (((hg.comp measurable_snd).sub
    ((measurable_of_countable fun j : ℕ => ((k - j : ℕ) : ℝ)).comp measurable_hits_upTo)).max measurable_const).ennreal_ofReal.aemeasurable)]
  refine lintegral_mono fun e => ?_
  calc _ ≤ .ofReal J - wordOrder k e := by
        obtain l | l := eq_or_ne (wordOrder k e) ∞
        · simp [l]
        rw [Measure.restrict_apply' measurableSet_Ioc]
        refine le_trans (b := volume (Set.Icc (wordOrder k e).toReal J)) ?_ ?_
        · apply measure_mono
          exact fun b hb => ⟨ENNReal.toReal_le_of_le_ofReal hb.2.1.le hb.1, hb.2.2⟩
        simp [ENNReal.ofReal_sub, l]
    _ ≤ _ := by
      rw [wordOrder_eq h]
      refine (tsub_le_tsub_right hJ _).trans ((lintegral_sub_le _ _ ?_).trans (lintegral_mono fun a => ?_))
      · exact (measurable_of_countable fun j : ℕ => ((k - j : ℕ) : ℝ≥0∞)).comp (measurable_hits_upTo.comp measurable_prodMk_left)
      · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_sub _ (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (le_max_left ..)

end GaussianFoundations.Heights
end
end

-- Graphs/Heights/WordsCutDivisor.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Set Filter Topology MeasureTheory Sheaf Places
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {I : L.Sheaf Unit} {t t₁ δ : ℝ}

def area (I : L.Sheaf Unit) (t : ℝ) (v : L.Place) : ℝ := ∫ a in Ioi 0, max (tail I v a - t) 0

theorem ae_area (h : sheafCorank I ≤ t) : ∀ᵐ v : L.Place, IntegrableOn (fun a => max (tail I v a - t) 0) (Ioi 0) ∧ ‖area I t v‖ ≤ locLen I v := by
  filter_upwards [ae_integrableOn_tail I] with v i
  have b a : ‖max (tail I v a - t) 0‖ ≤ tail I v a - sheafCorank I := by
    rw [Real.norm_of_nonneg (le_max_right ..)]; exact max_le (by linarith) (sub_nonneg.2 (corank_le_tail ..))
  exact ⟨i.mono' (Measurable.aestronglyMeasurable (by (have mathRule0 := @Measurable.tail; fun_prop))) (.of_forall b), norm_integral_le_of_norm_le i (.of_forall b)⟩

theorem integrable_area (h : sheafCorank I ≤ t) : Integrable (area I t) :=
  (integrable_locLen I).mono' (((measurable_tail I).sub_const t).max measurable_const).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    ((ae_area h).mono fun _ h => h.2)

theorem real_upTo (I : L.Sheaf Unit) (v a) : (law I v).real (upTo a) = 1 - tail I v a := by
  rw [Places.tail, ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]

theorem ae_real_Iio (I : L.Sheaf Unit) : ∀ᵐ v : L.Place, (law I v).real (Iio ∞) = 1 - sheafCorank I := by
  filter_upwards [ae_tendsto_tail I] with v h
  have e : ⋃ a, upTo a = Iio ∞ := ext fun x => mem_iUnion.trans
    ⟨fun ⟨a, h⟩ => lt_of_le_of_lt h ENNReal.ofReal_lt_top, fun h => ⟨x.toReal, (ENNReal.ofReal_toReal (ne_of_lt h)).ge⟩⟩
  refine tendsto_nhds_unique ?_ (h.const_sub 1)
  simp only [← real_upTo, ← e]
  exact (ENNReal.tendsto_toReal (by simp)).comp (tendsto_measure_iUnion_atTop fun a b l => Iic_subset_Iic.2 (ENNReal.ofReal_le_ofReal l))

theorem integral_le_of_lintegral {μ ν : Measure ℝ} {f g : ℝ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (i : Integrable g ν)
    (h : ∫⁻ a, .ofReal (f a) ∂μ ≤ ∫⁻ a, .ofReal (g a) ∂ν) : ∫ a, f a ∂μ ≤ ∫ a, g a ∂ν := by
  by_cases j : Integrable f μ
  · rwa [← ofReal_integral_eq_lintegral_ofReal i (.of_forall hg), ← ofReal_integral_eq_lintegral_ofReal j (.of_forall hf),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg hg)] at h
  · rw [integral_undef j]; exact integral_nonneg hg

theorem words_estimate {g : ℕ → Equiv.Perm Site} {m k : ℕ} (s : Separate (fun i => move (g i) I) m) (l : k ≤ m) (h : sheafCorank I ≤ t) (hδ : 0 ≤ δ)
    (H : ∀ p, 0 ≤ p → p ≤ 1 - sheafCorank I → deficit p m k - deficit (1 - sheafCorank I) m k ≤ m * max (1 - p - t) 0 + δ * (1 - sheafCorank I - p) ∧
      binMean p m (fun j => max (m * max (1 - p - t) 0 - (k - j : ℕ)) 0) ≤ δ * (1 - sheafCorank I - p)) :
    ∫ v, locLen (words (fun i => move (g i) I) m k) v ≤ (∫ v, m * area I t v) + δ * ∫ v, locLen I v ∧
      lenMod (fun v => m * area I t v) (words (fun i => move (g i) I) m k) ≤ δ * ∫ v, locLen I v := by
  have E v : law (words (fun i => move (g i) I) m k) v = wordLaw (law I v) m k := by simp only [law_words s, law_move, wordLaw]
  generalize words (fun i => move (g i) I) m k = W at E ⊢
  have H v a := H (1 - tail I v a) (by simp) (by linarith [corank_le_tail I v a])
  simp only [sub_sub_cancel, sub_sub_sub_cancel_left] at H
  have N v a : 0 ≤ δ * (tail I v a - sheafCorank I) := mul_nonneg hδ (sub_nonneg.2 (corank_le_tail ..))
  have i := (integrable_area h).const_mul m
  have j := (integrable_locLen I).const_mul δ
  rw [← integral_const_mul, ← integral_add i j]
  refine ⟨integral_mono_ae (integrable_locLen W) (i.add j) ?_, integral_mono_ae (integrable_lenTo W i) j ?_⟩ <;>
    filter_upwards [ae_area h, ae_integrableOn_tail I, ae_real_Iio I, ae_real_Iio W] with v ⟨i, _⟩ j e e' <;>
    simp only [locLen, lenTo, area, ← integral_const_mul]
  · rw [← integral_add (i.const_mul _) (j.const_mul _)]
    refine integral_le_of_lintegral (fun a => sub_nonneg.2 (corank_le_tail ..)) (fun a => add_nonneg (by positivity) (N v a))
      ((i.const_mul _).add (j.const_mul _)) ((lintegral_mono fun a => ?_).trans ((lintegral_wordLaw_Ioo (law I v) l).trans
        (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (by rw [real_upTo, e]; exact (H v a).1))))
    rw [← E, ← ofReal_measureReal, ← Iio_sdiff_Iic, measureReal_sdiff (Iic_subset_Iio.2 ENNReal.ofReal_lt_top) measurableSet_Iic, real_upTo, e',
      sub_sub_sub_cancel_left]
  · refine integral_le_of_lintegral (fun a => by simp) (N v) (j.const_mul _) ((lintegral_mono fun a => ?_).trans
      ((lintegral_wordLaw_upTo (law I v) l (g := fun a => m * max (tail I v a - t) 0) (by (have mathRule0 := @Measurable.tail; fun_prop))
        (ofReal_integral_eq_lintegral_ofReal (i.const_mul _) (.of_forall fun a => by simp only [Pi.zero_apply]; positivity)).le).trans
          (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (by rw [real_upTo]; exact (H v a).2))))
    rw [← E, ← ofReal_measureReal, real_upTo]; simp

theorem words_tend {β : Type*} {l : Filter β} {m k : β → ℕ} (hm : Tendsto m l atTop) (hk : Tendsto (fun n => (k n : ℝ) / m n) l (𝓝 (1 - t)))
    {I : β → L.Sheaf Unit} {g : β → ℕ → Equiv.Perm Site} {J : L.Place → ℝ} {C : ℝ} (h0 : 0 ≤ t₁) (ht : t₁ < t)
    (H : ∀ᶠ n in l, Separate (fun i => move (g n i) (I n)) (m n) ∧ sheafCorank (I n) ≤ t₁ ∧ m n * height (I n) ≤ C ∧
      (fun v => m n * area (I n) t v) =ᵐ[volume] J) :
    let W n := words (fun i => move (g n i) (I n)) (m n) (k n)
    Tendsto (fun n => sheafCorank (W n)) l (𝓝 0) ∧ Tendsto (fun n => lenMod J (W n)) l (𝓝 0) ∧ Tendsto (fun n => height (W n)) l (𝓝 (∫ v, J v)) := by
  intro W
  have K δ (hδ : 0 < δ) : ∀ᶠ n in l, sheafCorank (W n) ≤ δ ∧ lenMod J (W n) ≤ δ * C ∧ |height (W n) - ∫ v, J v| ≤ δ * (C + |∫ v, J v|) := by
    filter_upwards [H, eventually_deficit hm hk ht hδ, eventually_binTail hm hk ht hδ, hm.eventually_gt_atTop 0,
      hk.eventually_le_const (show 1 - t < 1 by linarith)] with n ⟨s, c, hC, e⟩ D T p le
    have le : k n ≤ m n := by exact_mod_cast (div_le_one (by positivity)).1 le
    obtain ⟨a, b⟩ := words_estimate s le (c.trans ht.le) (by positivity) fun p h h' => D p _ h h' (by simp) (by linarith)
    rw [integral_congr_ae e, integral_locLen, integral_locLen] at a
    rw [lenMod_congr e, integral_locLen] at b
    have r0 := rk_nonneg (sat (I n))
    have r1 := rk_le_one (sat (I n))
    have T := T _ r0 r1 (by linarith [sheafCorank_unit (I n)])
    have z : 0 ≤ m n * δ * hid (I n) := mul_nonneg (by positivity) (hiddenDegree_nonneg _)
    have hC := mul_le_mul_of_nonneg_left hC hδ.le
    have c' : sheafCorank (W n) ≤ δ := by
      have A := separate_iff.1 s
      have P : Set.Pairwise (Finset.range (m n)) fun i j => Indep (sat (move (g n i) (I n))) (sat (move (g n j) (I n))) :=
        fun i hi j hj n => n.lt_or_gt.elim (fun l => (A j (by simpa using hj) i l).indep) fun l => (A i (by simpa using hi) j l).indep.symm
      rw [sheafCorank_unit, sat_words s, sat_sorted, sorted_eq_atLeast P, rk_atLeast P (p := rk (sat (I n))) (by simp), Finset.card_range]
      linarith [binTail_antitone r0 r1 (m n) (Nat.le_add_right (k n) 1)]
    have h : hid (W n) ≤ m n * δ * hid (I n) := by
      refine (hiddenLength_words s _).trans_le ((hiddenLength_sorted_le s (r := rk (sat (I n))) (d := hid (I n)) (by simp) (by simp [hid, locLen, sheafCorank]) _).trans ?_)
      have := binTail_succ_le r0 r1 (m n - 1) (k n)
      rw [Nat.sub_add_cancel p] at this
      gcongr; exacts [hiddenDegree_nonneg _, by linarith]
    have lo := add_le_height (((integrable_area (c.trans ht.le)).const_mul _).congr e) (W n)
    have := (mul_le_mul_of_nonneg_left (le_abs_self (∫ v, J v)) (sheafCorank_nonneg (W n))).trans (mul_le_mul_of_nonneg_right c' (abs_nonneg _))
    rw [sheafCorank_unit] at this
    exact ⟨c', by linarith, abs_le.2 ⟨by linarith [hiddenDegree_nonneg (W n)], by linarith [mul_nonneg hδ.le (abs_nonneg (∫ v, J v))]⟩⟩
  have T {f : β → ℝ} {a} (c) (h : ∀ δ > 0, ∀ᶠ n in l, |f n - a| ≤ δ * c) : Tendsto f l (𝓝 a) := Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨δ, p, e⟩ := exists_pos_mul_lt hε c
    exact (h δ p).mono fun n h => h.trans_lt (by linarith)
  exact ⟨T 1 fun δ p => (K δ p).mono fun n h => by simpa [abs_of_nonneg] using h.1,
    T C fun δ p => (K δ p).mono fun n h => by simpa [abs_of_nonneg] using h.2.1, T _ fun δ p => (K δ p).mono fun n h => h.2.2⟩

end GaussianFoundations.Heights
end
end

-- Graphs/Heights/Sections.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {α β ι : Type} [Finite ι] {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) {k k' : ℕ}
  {w₀ w w₀' w' : ℝ} {S : Set Site} {J J' : Finset β}

def sec (k : ℕ) (w : ℝ) (F : L.Sheaf Unit) : L.Sub (Fin k) := (σ.Γw k w F).reindex (.prodPUnit _)

theorem const_sec (k w F) : C (sec σ k w F) := C.reindex σ.const_Γw
theorem on_sec {F} (h : Lies S F) : On (σ.sites ∪ S) (sec σ k w F) := (On _).reindex (σ.on_Γw h)

structure Generator (w₀ : ℝ) (X : L.Sub ι) : Prop where
  regular : C.regular A X
  off : On σ.sitesᶜ X
  bdl : Bdl X
  slopes : SlopesGe 0 ⊥ X (-w₀)

variable {σ}

theorem sec_mono {F G} (hF : σ.Dom F) (hG : σ.Dom G) (l : F ≤ G) : sec σ k w F ≤ sec σ k w G := comap_mono _ (σ.Γw_mono hF hG l le_rfl)

theorem sec_inf_const {F} {Q : L.Sub Unit} (hF : σ.Dom F) (h : C Q) (o : On σ.sitesᶜ Q) : sec σ k w (F ⊓ sheaf Q) = sec σ k w F ⊓ Q.pow _ := by
  apply GaussianFoundations.Lin.Sub.ext; intro; simp [sec, Sections.Γw, σ.Γ_inf_const hF h o, and_right_comm]

theorem Generator.dom {X : L.Sub ι} (h : Generator σ w₀ X) : σ.Dom (sheaf X) := σ.dom_sheaf h.regular h.off

theorem Generator.h1_eq {X : L.Sub ι} (h : Generator σ w₀ X) (l : w₀ ≤ w) : h1 ⊥ X w = 0 := h.slopes.h1_eq (isSubbundlePair_bot h.bdl) (by linarith)

omit [World L] [Sheaves L] in
theorem reindex_finsetSup {κ : Type} [Finite κ] (e : ι ≃ κ) (X : β → L.Sub ι) : (J.sup X).reindex e = J.sup fun j => (X j).reindex e := by
  simp only [reindex_eq_map]
  induction J using Finset.cons_induction <;> simp [Lin.Sub.map_sup, *]

theorem exists_sum {X : β → L.Sub ι} (h : ∀ j ∈ J, Generator σ w₀ (X j)) (o : ∀ j ∈ J, On S (X j)) (k w) :
    ∃ (κ : Type) (_ : Finite κ) (P : L.Sub κ) (f : Mat κ ι), Generator σ w₀ P ∧ On S P ∧ (sheaf P).map f = (J.sup fun j => sheaf (X j)) ∧
      (σ.Γw k w (sheaf P)).map (f.right _) ≤ J.sup fun j => σ.Γw k w (sheaf (X j)) := by
  have h (j : J) := h j j.2
  have b j := (h j).bdl
  have e : (pi fun _ : J => (⊥ : L.Sub ι)) = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff]
  refine ⟨_, inferInstance, pi fun j : J => X j, .sumFst J, ⟨Class.pi _ fun j => (h j).regular, Class.pi _ fun j => (h j).off, Bdl.pi b, ?_⟩,
    Class.pi _ fun j => o j j.2, ?_, ?_⟩
  · rw [← step_eq_right (isSubbundlePair_bot (Bdl.pi b)), ← e, step_pi fun j => isSubbundlePair_bot (b j)]
    simp only [(step_eq_right (isSubbundlePair_bot (b _))).2 (h _).slopes]
  · classical
    rw [sheaf_pi b]
    refine le_antisymm ?_ (Finset.sup_le fun j hj x hx => ⟨fun p => if p.1 = ⟨j, hj⟩ then x p.2 else 0, mem_pi.2 fun a => ?_, by simp⟩)
    · rintro _ ⟨x, hx, rfl⟩
      rw [Mat.sumFst_app, ← Finset.sum_fn]
      exact sum_mem fun j _ => Finset.le_sup (f := fun j => sheaf (X j)) j.2 (mem_pi.1 hx j)
    · by_cases c : a = ⟨j, hj⟩ <;> simp [c, hx]
  · rw [sheaf_pi b]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Mat.right_app, Mat.sumFst_app]
    rw [← Finset.sum_fn]
    exact sum_mem fun j _ => Finset.le_sup (f := fun j => σ.Γw k w (sheaf (X j))) j.2
      ⟨(σ.mem_Γ_pi fun j => (h j).dom).1 hx.1 j, mem_left.2 fun i => mem_left.1 hx.2 (j, i)⟩

theorem two_copies {X X' : β → L.Sub Unit} {F F' I : L.Sheaf Unit} {ε : ℝ} (h : ∀ j ∈ J, Generator σ w₀ (X j))
    (h' : ∀ j ∈ J', Generator σ w₀ (X' j)) (o : ∀ j ∈ J, On S (X j)) (o' : ∀ j ∈ J', On Sᶜ (X' j)) (oI : Lies S I)
    (hF : (J.sup fun j => sheaf (X j)) = F) (hF' : (J'.sup fun j => sheaf (X' j)) = F')
    (c : 1 - rk (sat F) ≤ ε) (c' : 1 - rk (sat F') ≤ ε) (cI : 1 - rk (sat I) ≤ ε)
    (small : len (I ⊓ sheaf (sat F')) (F ⊔ F') ≤ ε * len (sheaf (sat F')) F') (w0 : 0 ≤ w₀) (l : 2 * w₀ ≤ w) (hk : w ≤ k) :
    w - height I - 3 * ε * w ≤ rk ((J.sup fun j => sec σ k w (sheaf (X j))) ⊔ J'.sup fun j => sec σ k w (sheaf (X' j))) := by
  obtain ⟨κ, _, P, f, g, o, e, s⟩ := exists_sum h o k w
  obtain ⟨κ', _, P', f', g', o', e', s'⟩ := exists_sum h' o' k w
  rw [hF] at e
  rw [hF'] at e'
  have ε0 : 0 ≤ ε := by linarith [rk_le_one (sat F)]
  have l' : w₀ ≤ w := by linarith
  have b := Bdl.prod g.bdl g'.bdl
  have E : (sheaf (P.prod P')).map (f.copair f') = F ⊔ F' := by
    rw [← e, ← e', sheaf_prod g.bdl g'.bdl]; apply GaussianFoundations.Lin.Sub.ext; intro z
    rw [mem_sup]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, hx.1, rfl⟩, _, ⟨_, hx.2, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩; exact ⟨Sum.elim x x', mem_prod.2 ⟨hx, hx'⟩, by simp⟩
  have le : (σ.Γw k w (sheaf (P.prod P'))).map ((f.copair f').right _) ≤ _ := (sup_le_sup s s').trans' <| by
    rw [sheaf_prod g.bdl g'.bdl]
    rintro _ ⟨x, ⟨hx, t⟩, rfl⟩
    rw [σ.Γ_prod g.dom g'.dom] at hx
    have hx := mem_prod.1 (mem_reindex.1 hx)
    exact mem_sup.2 ⟨_, ⟨_, ⟨hx.1, mem_left.2 fun i => mem_left.1 t (.inl i)⟩, rfl⟩, _,
      ⟨_, ⟨hx.2, mem_left.2 fun i => mem_left.1 t (.inr i)⟩, rfl⟩, by ext; simp⟩
  simp only [sec, ← reindex_finsetSup]
  rw [reindex_eq_map, reindex_eq_map, ← Lin.Sub.map_sup, ← reindex_eq_map, rk_reindex]
  refine le_trans ?_ (rk_mono le)
  rw [σ.rk_map_Γw _ (σ.dom_sheaf (Class.prod _ g.regular g'.regular) (Class.prod _ g.off g'.off)) (by linarith) hk, ← sheaf_ker,
    ← sheaf_inf b (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), H0_bot_sheaf b, H0_bot_sheaf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]
  have R {κ : Type} [Finite κ] {P : L.Sub κ} {f : Mat κ Unit} {F} (b : Bdl P) (e : (sheaf P).map f = F) :
      P.map f = sat F ∧ ht P - ht (P ⊓ ker f) = height F := by simp [← e, height_map_sheaf f b, sat_sheaf b]
  have a := h1_relations f f' g.bdl g'.bdl (On.indep_compl o o') g.slopes g'.slopes l
  have a₁ := h1_ker_le f g.bdl g.slopes w0 l'
  have a₂ := h1_ker_le f' g'.bdl g'.slopes w0 l'
  have a₃ := height_sup_le_of_small (e ▸ (Lies S).map (lies_sheaf o)) oI (e' ▸ (Lies _).map (lies_sheaf o')) ε0 small
  have a₄ := h0_sub_h1 ⊥ (P.prod P') w
  have a₅ := h1_prod (isSubbundlePair_bot g.bdl) (isSubbundlePair_bot g'.bdl) w
  rw [g.h1_eq l', g'.h1_eq l', show (⊥ : L.Sub κ).prod (⊥ : L.Sub κ') = ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff]] at a₅
  rw [← rk_exact (f.copair f'), (R b E).1] at a₄
  have n := h1_nonneg (isSubbundlePair_bot (Bdl.inf g.bdl (Bdl.comap (f := f) Bdl.bot))) w
  have n' := h1_nonneg (isSubbundlePair_bot (Bdl.inf g'.bdl (Bdl.comap (f := f') Bdl.bot))) w
  have p := height_nonneg F
  have p' := height_nonneg F'
  grw [(R g.bdl e).1, (R g'.bdl e').1, c, c'] at a
  grw [c, c', cI] at a₃
  rw [(R g.bdl e).2] at a₁
  rw [(R g'.bdl e').2] at a₂
  have r : 1 - ε ≤ rk (sat (F ⊔ F')) := by linarith [rk_mono (sat.mono (le_sup_left : F ≤ F ⊔ F'))]
  linarith [h0_sub_h1 ⊥ (P.prod P' ⊓ ker (f.copair f')) w, (R b E).2, mul_le_mul_of_nonneg_left a₁ ε0, mul_le_mul_of_nonneg_left a₂ ε0,
    mul_nonneg ε0 n', mul_le_mul_of_nonneg_left l ε0, mul_le_mul_of_nonneg_left r (w0.trans l')]

theorem rk_sup_sections {X : β → L.Sub ι} (h : ∀ j ∈ J, Generator σ w₀ (X j)) (w0 : 0 ≤ w₀) (l : w₀ ≤ w) (hk : w ≤ k) :
    rk (J.sup fun j => σ.Γw k w (sheaf (X j))) ∈ Set.Icc ((w - w₀) * rk (J.sup X)) (w * rk (J.sup X) - ht (J.sup X)) := by
  constructor
  · obtain ⟨κ, _, P, f, g, -, e, s⟩ := exists_sum h (fun _ _ => on_univ _) k w
    have a := σ.generation f g.dom w0 l hk
    rw [← Hom.map_map, e, Hom.map_finsetSup, Finset.sup_congr rfl fun j hj => sat_sheaf (h j hj).bdl, H1_bot_sheaf g.bdl, g.h1_eq le_rfl,
      sub_zero] at a
    exact a.trans ((excess_le_rk₂ ..).trans (rk_mono s))
  · have g : Generator σ w₀ (J.sup X) := ⟨Class.finsetSup _ fun j hj => (h j hj).regular, Class.finsetSup _ fun j hj => (h j hj).off,
      Class.finsetSup _ fun j hj => (h j hj).bdl, by simpa using SlopesGe.finsetSup (fun j hj => (h j hj).slopes) fun j hj => isSubbundlePair_bot (h j hj).bdl⟩
    refine (rk_mono (Finset.sup_le fun j hj => σ.Γw_mono (h j hj).dom g.dom (sheaf_mono g.bdl (Finset.le_sup hj)) le_rfl)).trans ?_
    rw [σ.rk_Γw g.dom (w0.trans l) hk, H0_bot_sheaf g.bdl, g.slopes.h0_eq (isSubbundlePair_bot g.bdl) (by linarith), ht_bot, rk_bot]
    linarith

theorem count {P P' : β → L.Sub Unit} (h : ∀ j ∈ J, Generator σ w₀ (P j)) (h' : ∀ j ∈ J, Generator σ w₀' (P' j)) (i : ∀ j ∈ J, Indep (P' j) (P j))
    (w0 : 0 ≤ w₀) (l : w₀ ≤ w) (hk : w ≤ k) (w0' : 0 ≤ w₀') (l' : w₀' ≤ w') (hk' : w' ≤ k') :
    ht (J.sup fun j => sec σ k w (sheaf (P j)) ⊓ (P' j).pow _) ≤ w' * rk (J.sup fun j => sec σ k w (sheaf (P j)) ⊓ (P' j).pow _) -
      (w - w₀) * rk (J.sup fun j => sec σ k' w' (sheaf (P' j)) ⊓ (P j).pow _) := by
  have side {P P' : β → L.Sub Unit} {w₀ w w₀' : ℝ} {k : ℕ} (k' w') (g : Equiv.Perm Site) (d : ∀ s ∈ σ.sites, g s ∉ σ.sites)
      (e : ∀ j ∈ J, perm g (P j) = P j) (e' : ∀ j ∈ J, On (g ⁻¹' σ.sitesᶜ) (P' j)) (h : ∀ j ∈ J, Generator σ w₀ (P j))
      (h' : ∀ j ∈ J, Generator σ w₀' (P' j)) (i : ∀ j ∈ J, Indep (P' j) (P j)) (w0 : 0 ≤ w₀) (l : w₀ ≤ w) (hk : w ≤ k) :
      let K := J.sup fun j => sec σ k' w' (sheaf (P' j)) ⊓ (P j).pow _
      rk (J.sup fun j => (sec σ k w (sheaf (P j))).tens (perm g (sec σ k' w' (sheaf (P' j))))) ∈ Set.Icc ((w - w₀) * rk K) (w * rk K - ht K) := by
    intro K
    have c j := C.perm g (const_sec σ k' w' (sheaf (P' j)))
    have o j hj : On σ.sitesᶜ (perm g (sec σ k' w' (sheaf (P' j)))) := on_perm.2 (On.mono (on_sec σ (lies_sheaf (e' j hj))) (Set.union_subset d le_rfl))
    have E : perm g K = J.sup fun j => perm g (sec σ k' w' (sheaf (P' j))) ⊓ (P j).pow _ := by
      rw [Hom.map_finsetSup]; exact Finset.sup_congr rfl fun j hj => by simp [e j hj]
    rw [← (perm g).rk_eq K, ← ht_perm g (X := K) (Bdl.finsetSup fun j hj => Bdl.inf (C.bundle_of_constant (const_sec ..)) (Bdl.pow (h j hj).bdl)), E]
    refine Set.mem_of_eq_of_mem (congrArg rk (Finset.sup_congr rfl fun j hj => ?_)).symm
      (rk_sup_sections (σ := σ) (J := J) (X := fun j => perm g (sec σ k' w' (sheaf (P' j))) ⊓ (P j).pow _) (fun j hj => ?_) w0 l hk)
    · rw [inf_comm, sheaf_inf (Bdl.pow (h j hj).bdl) (C.bundle_of_constant (c j)), sheaf_pow (h j hj).bdl, Sections.Γw,
        σ.Γ_inf_const (Class.pow _ (h j hj).dom) (c j) (o j hj)]
      apply GaussianFoundations.Lin.Sub.ext; intro x
      generalize perm g (sec σ k' w' (sheaf (P' j))) = X
      simp [σ.mem_Γ_pow (h j hj).dom, sec, Sections.Γw, forall_and]; tauto
    · have G := h j hj
      obtain ⟨S, a, b⟩ := i j hj
      have I := (On.indep_compl (on_sec σ (k := k') (w := w') (lies_sheaf a)) (Set.compl_union .. ▸ On.inter G.off b)).perm g
      rw [e j hj] at I
      exact ⟨Class.inf _ (C.regular_const (c j)) (Class.pow _ G.regular), Class.inf _ (o j hj) (Class.pow _ G.off), Bdl.inf (C.bundle_of_constant (c j)) (Bdl.pow G.bdl),
        by simpa using (adds_pow_sub (isSubbundlePair_bot (C.bundle_of_constant (c j))) G.bdl).ge (slopesGe_neutral (C.neutral (c j)) _) G.slopes⟩
  obtain ⟨V, off, cV, o⟩ := On.exists_countable_family (S := σ.sitesᶜ) (X := Sum.elim (fun j : J => P j) fun j : J => P' j)
    (by rintro (j | j); exacts [(h j j.2).off, (h' j j.2).off])
  obtain ⟨g, f, d⟩ := exists_copy cV σ.countable σ.countable (Set.subset_compl_iff_disjoint_right.1 off)
  have f' s (m : s ∈ V) : g⁻¹ s = s := Equiv.Perm.inv_eq_iff_eq.2 (f s m).symm
  have a := (side k' w' g (fun s m => d.notMem_of_mem_right ⟨s, m, rfl⟩) (fun j m => On.fixed (o (.inl ⟨j, m⟩)) f)
    (fun j m => On.mono (o (.inr ⟨j, m⟩)) fun s m => by rw [Set.mem_preimage, f s m]; exact off m) h h' i w0 l hk).1
  have b := (side k w g⁻¹ (fun s m n => d.notMem_of_mem_left m ⟨_, n, by simp⟩) (fun j m => On.fixed (o (.inr ⟨j, m⟩)) f')
    (fun j m => On.mono (o (.inl ⟨j, m⟩)) fun s m => by rw [Set.mem_preimage, f' s m]; exact off m) h' h (fun j m => (i j m).symm) w0' l' hk').2
  have := a.trans (b.trans_eq' (by
    rw [← (perm g).rk_eq, ← rk_reindex (.prodComm ..), Hom.map_finsetSup, reindex_finsetSup]
    congr 2; funext i; apply Lin.Sub.ext; intro; simp [and_comm]))
  linarith

end GaussianFoundations.Heights
end
end

-- Graphs/Heights/SpanSheaves.lean
section
noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf Places
variable {L : Lin} [World L] [Sheaves L] {α : Type} {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) {U : ℕ → Set Site}
  {B B' Y : ℕ → L.Sub Unit} {k m d j : ℕ} {a r w₀ w : ℝ} {S : Finset ℕ}

structure Alphabet (U : ℕ → Set Site) (B : ℕ → L.Sub Unit) : Prop extends Letters U B where
  off (i) : U i ⊆ σ.sitesᶜ
  regular (i) : C.regular A (B i)

def span (k : ℕ) (w : ℝ) (P P' : Finset ℕ → L.Sub Unit) (m j : ℕ) : L.Sub (Fin k) :=
  (pairs m j).sup fun p => sec σ k w (sheaf (P p.1)) ⊓ (P' p.2).pow _

def half {γ : Type} (b : Bool) (f : ℕ → γ) (i : ℕ) : γ := f (Nat.bit b i)

abbrev mixed (B Y : ℕ → L.Sub Unit) : ℕ → ℕ → L.Sheaf Unit := words fun i => sheaf (B i) ⊔ sheaf (Y i)

variable {σ}

omit [Sheaves L] in
theorem Letters.subset_compl (h : Letters U B) {i} (n : i ∉ S) : ∀ j ∈ S, U j ⊆ (U i)ᶜ :=
  fun _ hj => (h.disjoint (ne_of_mem_of_not_mem hj n)).subset_compl_right

theorem Letters.gap_mixed (h : Letters U B) (h' : Letters U Y) (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B i) ≤ a / m) {p : Bool}
    {M : L.Sub Unit} {H : L.Sheaf Unit} (hM : ∀ i, On (U i)ᶜ M) (hH : ∀ i, Lies (U i)ᶜ H) (hp : p → sat (sheaf M) ≤ sat H) (j) :
    gap p (mixed B Y m (j + d) ⊓ sheaf M) (((pairs m j).sup fun q => sheaf (pruned B (15 * a) q.1 ⊓ q.2.inf Y)) ⊔ H) ≤ r * gap p (sheaf M) H := by
  have A (q : Finset ℕ × Finset ℕ) : Sheaf.Apart (sheaf (q.1.inf B ⊓ q.2.inf Y)) (sheaf M) := apart_sheaf <|
    (Indep.finsetInf fun i _ => On.indep_compl (h.on i) (hM i)).inf_left (Indep.finsetInf fun i _ => On.indep_compl (h'.on i) (hM i))
  refine le_of_eq_of_le (congrArg (gap p · _) ?_) (h.prune P a0 ha hH hp le_sup_right (pairs m (j + d)) (·.1)
    (fun q => sheaf (q.2.inf Y) ⊓ sheaf M) (fun q hq => ⟨(mem_pairs.1 hq).1, inf_le_right, fun i hi => (Lies _).inf
      (lies_sheaf (h'.on_inf (h'.subset_compl (disjoint_left.1 (mem_pairs.1 hq).2.2.1 hi)))) (lies_sheaf (hM i))⟩) fun q hq T hT c => ?_)
  · rw [mixed, words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl, ← mul_sheaf (Apart.of_mem (Class.finsetSup _ fun q _ => (A q).mem)), Sheaf.mul_def,
      finsetSup_smul fun q _ => A q]
    exact sup_congr rfl fun q _ => by rw [← Sheaf.mul_def, mul_sheaf (A q), pow_unit, sheaf_inf (h.isBundle_finset_inf _) (h'.isBundle_finset_inf _), inf_assoc]
  · refine le_sup_of_le_left (le_sup_of_le (subset_mem_pairs hq hT c) ?_)
    rw [pow_unit, sheaf_inf h.finiteHeight_pruned (h'.isBundle_finset_inf _)]; exact inf_le_inf_left _ inf_le_left

namespace Alphabet
variable (h : Alphabet σ U B)
include h

protected theorem half (b : Bool) : Alphabet σ (half b U) (half b B) :=
  ⟨⟨fun i j n => h.disjoint (by simp only [Nat.bit_val]; omega), fun _ => h.on _, fun _ => h.bdl _⟩, fun _ => h.off _, fun _ => h.regular _⟩

theorem regular_inf (S : Finset ℕ) : C.regular A (S.inf B) := Class.finsetInf _ fun i _ => h.regular i
theorem off_inf (S : Finset ℕ) : On σ.sitesᶜ (S.inf B) := h.on_inf fun i _ => h.off i

theorem generator (w₀ S) : Generator σ w₀ (pruned B w₀ S) :=
  ⟨C.regular_step (isSubbundlePair_bot (h.isBundle_finset_inf S)) (by simp) (h.regular_inf S) _, h.on_pruned fun i _ => h.off i, h.finiteHeight_pruned, h.slopes_pruned⟩

theorem dom_mixed (h' : Alphabet σ U Y) : σ.Dom (mixed B Y m j) := by
  rw [mixed, words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl]
  exact Class.finsetSup _ fun p _ => σ.dom_sheaf (Class.inf _ (h.regular_inf _) (h'.regular_inf _)) (Class.inf _ (h.off_inf _) (h'.off_inf _))

theorem span_pruned_le (P) : span σ k w P (pruned B w₀) m j ≤ span σ k w P (·.inf B) m j :=
  sup_mono_fun fun _ _ => inf_le_inf_left _ fun _ hx => Lin.Sub.mem_pow.2 fun i => h.pruned_le (Lin.Sub.mem_pow.1 hx i)

theorem exc_span_pruned_le (h' : Alphabet σ U B') (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B' i) ≤ a / m) :
    exc (span σ k w (pruned B w₀) (·.inf B') m (j + d)) (span σ k w (pruned B w₀) (pruned B' (15 * a)) m j) ≤ r * k := by
  have b S := C.bundle_of_constant (const_sec σ k w (sheaf (pruned B w₀ S)))
  have := h'.prune (p := false) (N := ⊤) (H := ⊥)
    (Y := (pairs m j).sup fun p => sheaf ((pruned B' (15 * a) p.2).pow _) ⊓ sheaf (sec σ k w (sheaf (pruned B w₀ p.1))))
    P a0 ha (by simp) (by simp) bot_le (pairs m (j + d)) (·.2) (fun p => sheaf (sec σ k w (sheaf (pruned B w₀ p.1))))
    (fun p hp => ⟨(mem_pairs.1 hp).2.1, le_top, fun i hi => lies_sheaf (On.mono (on_sec σ (lies_sheaf (h.on_pruned
      (h.subset_compl (disjoint_right.1 (mem_pairs.1 hp).2.2.1 hi))))) (Set.union_subset (Set.subset_compl_comm.1 (h.off i)) le_rfl))⟩)
    fun p hp T hT c => le_sup_of_le (swap_mem_pairs (subset_mem_pairs (swap_mem_pairs hp) hT c)) le_rfl
  simpa [gap, span, sat_sheaf (b _), sat_sheaf (Bdl.pow h'.finiteHeight_pruned), sat_sheaf (Bdl.pow (h'.isBundle_finset_inf _)), inf_comm] using this

theorem span_le_sec (h' : Alphabet σ U Y) (c : ∀ i, C (Y i)) : span σ k w (pruned B w₀) (·.inf Y) m j ≤ sec σ k w (mixed B Y m j) := by
  refine Finset.sup_le fun p hp => ?_
  have c : C (p.2.inf Y) := C.finsetInf fun i _ => c i
  rw [← sec_inf_const (h.generator ..).dom c (h'.off_inf _)]
  refine sec_mono (Class.inf _ (h.generator ..).dom (σ.dom_const c (h'.off_inf _))) (h.dom_mixed h') ?_
  rw [mixed, words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl]
  exact le_sup_of_le hp (by rw [sheaf_inf (h.isBundle_finset_inf _) (h'.isBundle_finset_inf _)]; exact inf_le_inf_right _ (sheaf_mono (h.isBundle_finset_inf _) h.pruned_le))

theorem le_rk_span (h' : Alphabet σ U Y) (c : ∀ i, C (Y i)) (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B i) ≤ a / m) {ε : ℝ}
    (hε : ∀ b, sheafCorank (mixed (half b B) (half b Y) m (j + d)) ≤ ε) (l : 30 * a ≤ w) (hk : w ≤ k) :
    w - height (mixed (half true B) (half true Y) m (j + d)) - 3 * (ε + r) * w ≤
      rk (univ.sup fun b => span σ k w (pruned (half b B) (15 * a)) (·.inf (half b Y)) m j) := by
  let X b (p : Finset ℕ × Finset ℕ) := pruned (half b B) (15 * a) p.1 ⊓ p.2.inf (half b Y)
  let F b := (pairs m j).sup fun p => sheaf (X b p)
  have c b (S : Finset ℕ) : C (S.inf (half b Y)) := C.finsetInf fun i _ => c _
  have o b {T} (l : ∀ i, half b U i ⊆ T) p : On T (X b p) := (On T).inf ((h.half b).on_pruned fun i _ => l i) ((h'.half b).on_inf fun i _ => l i)
  have g b p (hp : p ∈ pairs m j) : Generator σ (15 * a) (X b p) := by
    have G := (h.half b).generator (15 * a) p.1
    refine ⟨Class.inf _ G.regular (C.regular_const (c ..)), o b (h.half b).off p, Bdl.inf G.bdl (C.bundle_of_constant (c ..)), ?_⟩
    simpa using (adds_sub_sub G.bdl (C.bundle_of_constant (c b p.2)) (Indep.finsetInf fun i hi => On.indep_compl ((h'.half b).on i) ((h.half b).on_pruned
      ((h.half b).subset_compl (disjoint_right.1 (mem_pairs.1 hp).2.2.1 hi)))).symm).ge G.slopes (slopesGe_neutral (C.neutral (c ..)) _)
  have D i i' : half false U i ⊆ (half true U i')ᶜ := (h.disjoint (by simp [Nat.bit_val]; omega)).subset_compl_right
  have oF i : Lies (half true U i)ᶜ (F false) := (Lies _).finsetSup fun p _ => lies_sheaf (o false (D · i) p)
  have co b : 1 - rk (sat (F b)) ≤ ε + r := by
    have : gap false _ (F b ⊔ ⊥) ≤ _ := (h.half b).gap_mixed (h'.half b).1 P a0 (fun _ => ha _) (M := ⊤) (by simp) (by simp) (by simp) j
    simp [gap] at this
    linarith [hε b, sheafCorank_unit (mixed (half b B) (half b Y) m (j + d)), rk_le_rk_add_excess (sat (mixed (half b B) (half b Y) m (j + d))) (sat (F b))]
  have s := (h.half true).gap_mixed (h'.half true).1 P a0 (fun _ => ha _) (p := true) (fun i => Lies.on_sat (oF i)) oF (fun _ => sat_sheaf_le _) j
  refine (two_copies (S := ⋃ i, half true U i) (I := mixed (half true B) (half true Y) m (j + d)) (g true) (g false)
    (fun p _ => o true (Set.subset_iUnion _) p) (fun p _ => o false (by simpa using D) p)
    (lies_words (fun i _ => Lies.mono ((Lies _).sup (lies_sheaf ((h.half true).on i)) (lies_sheaf ((h'.half true).on i))) (Set.subset_iUnion _ i)) _)
    rfl rfl (co true) (co false) (by rw [← sheafCorank_unit]; linarith [hε true, P.nonneg])
    (s.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ((sheafCorank_nonneg _).trans (hε true))) (len_nonneg (sat_sheaf_le _))))
    (by positivity) (by linarith) hk).trans_eq ?_
  simp only [Fintype.univ_bool, sup_insert, sup_singleton, span, X, sheaf_inf (h.half _).finiteHeight_pruned (C.bundle_of_constant (c ..)),
    sec_inf_const ((h.half _).generator ..).dom (c ..) ((h'.half _).off_inf _)]

theorem ht_span {k' : ℕ} {w₀' w' : ℝ} (h' : Alphabet σ U B') (w0 : 0 ≤ w₀) (l : w₀ ≤ w) (hk : w ≤ k) (w0' : 0 ≤ w₀') (l' : w₀' ≤ w') (hk' : w' ≤ k')
    (m j) :
    let K := univ.sup fun b => span σ k w (pruned (half b B) w₀) (pruned (half b B') w₀') m j
    Bdl K ∧ ht K ≤ w' * rk K - (w - w₀) * rk (univ.sup fun b => span σ k' w' (pruned (half b B') w₀') (pruned (half b B) w₀) m j) := by
  refine ⟨Bdl.finsetSup fun b _ => Bdl.finsetSup fun p _ => Bdl.inf (C.bundle_of_constant (const_sec ..)) (Bdl.pow (h'.half b).finiteHeight_pruned), ?_⟩
  have := count (J := univ ×ˢ pairs m j) (fun x _ => (h.half x.1).generator w₀ x.2.1) (fun x _ => (h'.half x.1).generator w₀' x.2.2)
    (fun x hx => Indep.step (by simp) (Indep.finsetInf fun i hi => On.indep_compl ((h'.half _).on i) ((h.half _).on_pruned
      ((h.half _).subset_compl (disjoint_right.1 (mem_pairs.1 (mem_product.1 hx).2).2.2.1 hi)))) (isSubbundlePair_bot ((h'.half _).isBundle_finset_inf _)) _)
    w0 l hk w0' l' hk'
  simp only [sup_product_left, fun b => sup_pairs_swap (m := m) (k := j) fun S S' =>
    sec σ k' w' (sheaf (pruned (half b B') w₀' S')) ⊓ (pruned (half b B) w₀ S).pow _] at this
  exact this

end Alphabet
end GaussianFoundations.Heights
end
end

-- Graphs/Boxes/BumpSymmetry.lean
section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ω : ℝ → ℝ} {C t : ℝ}

theorem ae_continuousAt_q (S : Agreement Z) (σ : Z) : ∀ᵐ t, S.t₁ < t → ContinuousAt (S.q t) σ :=
  ((S.countable_not_continuousAt σ).ae_notMem volume).mono fun _ h l => not_not.1 fun n => h ⟨l, n⟩

variable (R : Rules Λ) {S : Agreement Z} (s : ∀ t ∈ Ioo S.t₁ S.γ, Symmetric Λ (S.q t))
include R s

theorem Rules.isEven_of_q : IsEven (ell Λ) := by
  obtain ⟨t, c, m⟩ := (Measure.dense_of_ae (ae_continuousAt_q S 1)).exists_between S.t₁_lt
  exact R.isEven (s t m) (c m.1) (S.q_one_pos m.1 m.2)

theorem Rules.adj_bump (hC : 0 < C) (T : ∀ b > 0, ell Λ 1 1 b ≤ C * b * ω (C * b)) (o : Tendsto ω (𝓝[>] 0) (𝓝 0)) (ht : S.t₁ < t) :
    Z.adj (S.bump t) = S.bump t := by
  ext σ
  simp only [Flow.adj, S.bump_eq_integral_q ht, ← integral_const_mul, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [ae_continuousAt_q S σ, ae_continuousAt_q S σ⁻¹] with u c c' m
  have l := ht.trans m.1
  exact R.adj_eq (s u ⟨l, m.2⟩) (R.isEven_of_q s) hC T o (c l) (c' l)

end GaussianFoundations.Boxes
end

-- Graphs/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι]

class Graphs.Units (c : Curve L Z) where
  unit : c.Point → L.Place → ℝ

class Graphs.Data (c : Curve L Z) where
  B : L.Sub Unit
  S : Agreement Z

namespace Curve
variable (c : Curve L Z) [Graphs.Units c] [Graphs.Data c]

def B : L.Sub Unit := Graphs.Data.B c

def S : Agreement Z := Graphs.Data.S c

variable {c} in
def Point.unit (y : c.Point) (v : L.Place) : ℝ := Graphs.Units.unit y v

def drift (X Y : L.Sub ι) (a : ℝ) : ℝ := Classical.epsilon fun d =>
  ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → Graphs.excessAtDepth X (y (c.tr (y.offset v) Y)) v (y.unit v * a) = d

def modulus (X : L.Sub ι) (σ : Z) (h : ℝ) : ℝ := (∫ a in Ioc 0 h, c.drift X (c.tr σ⁻¹ X) a) / h

namespace Point
variable {c} (y : c.Point)

def graph (φ : Z → ℝ) (v : L.Place) : ℝ := y.unit v * φ (y.offset v)

def meet (z z' : Z) : L.Sheaf Unit := sheaf (c.tr z c.B) ⊔ sheaf (y (c.tr z' c.B))

end Point
variable [c.Divisors]

def graph (φ : Z → ℝ) : c.Div := .of fun y => y.graph φ

def K (k : ℕ) (φ : Z → ℝ) : L.Sub (Fin k) := (c.graph φ).K k

variable {c}

structure Point.Normal (y : c.Point) : Prop where
  ae_unit_pos : ∀ᵐ v, v ∈ y.Ω univ → 0 < y.unit v
  preserving : MeasurePreserving y.offset (volume.withDensity fun v => .ofReal (y.unit v)) volume
  unit_smul (u : Z) : (u • y).unit =ᵐ[volume] y.unit
  tailOf_tr {v v' : L.Place} {u : Z} : 0 < y.unit v → 0 < y.unit v' → y.offset v = u * y.offset v' →
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, c.Alg X → ∀ a,
      tailOf f (c.tr u X) v' (y.unit v' * (Z.exp u * a)) = tailOf f X v (y.unit v * a)

structure Point.Fine (y : c.Point) : Prop extends y.Normal where
  dom_B : y.Dom c.B
  tail_meet {v : L.Place} : 0 < y.unit v → ∀ z z' h, tail (y.meet z z') v (y.unit v * (Z.exp z * h)) = c.S.s (z * y.offset v * z'⁻¹) h
  share_meet_le {v : L.Place} : v ∉ y.Ω univ → ∀ z z', share (y.meet z z') v ≤ c.S.t₁
  corank_meet_le (z z') : sheafCorank (y.meet z z') ≤ c.S.t₁
  regular {φ} : IsProfile φ → c.Regular (y.graph φ)
  dom_K {φ} : IsProfile φ → ∀ k, y.Dom (c.K k φ)
  apply_K {φ} : IsProfile φ → ∀ k, y (c.K k φ) = c.σ.van k (y.graph φ)

def Point.Λ (y : c.Point) (ψ φ' φ : Z → ℝ) : ℝ := ⨆ k, Graphs.excMod (y.graph φ') (c.K k ψ) (y (c.K k φ))

end Curve

class Graphs.Normalised (c : Curve L Z) extends Graphs.Units c where
  unit_nonneg (y : c.Point) (v) : 0 ≤ y.unit v
  measurable_unit (y : c.Point) : Measurable y.unit
  pure_of_unit {y : c.Point} {v} : 0 < y.unit v → y.Pure v (y.offset v)
  normal : ∀ᶠ y in c.generic, y.Normal

class Graphs.Core (c : Curve L Z) extends Graphs.Normalised c where
  movingDiv_graph {φ} : IsProfile φ → c.MovingDiv fun y => y.graph φ

class Graphs (c : Curve L Z) [MovingDivisors c] extends Graphs.Core c, Graphs.Data c where
  fine : ∀ᶠ y in c.generic, y.Fine
  excessAt_eq_drift {ι : Type} [Finite ι] {X Y : L.Sub ι} : c.Alg X → c.Alg Y → ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → ∀ z z' a,
    Graphs.excessAtDepth (c.tr z X) (y (c.tr z' Y)) v (y.unit v * (Z.exp z * a)) = c.drift X (c.tr (z * y.offset v * z'⁻¹)⁻¹ Y) a
  expr_B : c.Expr c.B
  off_B : On c.σ.sitesᶜ c.B
  rk_B : rk c.B = 1 - c.S.γ
  ht_B (z) : ht (c.tr z c.B) ≤ c.S.C₀ * Z.exp z
  s_eq (σ h) : c.S.s σ h = c.S.γ - c.drift c.B (c.tr σ⁻¹ c.B) h
  drift_le_mul : c.Lipschitz → ∃ C, ∀ h > 0, c.drift c.B c.B h ≤ C * h

namespace Curve
export Graphs.Normalised (normal)
export Graphs.Core (movingDiv_graph)
export Graphs (fine excessAt_eq_drift expr_B off_B rk_B ht_B s_eq drift_le_mul)
namespace Point
export Graphs.Normalised (unit_nonneg measurable_unit pure_of_unit)
end Point
end Curve

class GraphHeights (c : Curve L Z) [MovingDivisors c] [Graphs c] : Prop where
  out {t h w : ℝ} {k : ℕ} (z : Z) : c.S.t₁ < t → t < c.S.γ → 0 < h → 0 ≤ w → w ≤ k →
    let K := c.K k (h • Z.shift z (c.S.bump t)) ⊓ c.σ.T k w
    Bdl K ∧ ht K ≤ h * Z.exp z * ((∫ σ, c.S.bump t σ) * w + 450 * c.S.C₀ ^ 2 * h)

def Graphs.boxIntegral (ℓ : ℝ → ℝ → ℝ → ℝ) (ψ φ' φ : Z → ℝ) : ℝ :=
  ∫ p : Z × Z, Z.exp p.1 * ℓ (ψ p.1) ((Z.exp p.1)⁻¹ * φ' p.2) (φ (p.1 * p.2))

class GraphBoxes (c : Curve L Z) [MovingDivisors c] [Graphs c] where
  ℓ : ℝ → ℝ → ℝ → ℝ
  isEven : Boxes.IsEven ℓ
  continuous : Continuous fun p : ℝ × ℝ × ℝ => ℓ p.1 p.2.1 p.2.2
  nonneg (m a b) : 0 ≤ ℓ m a b
  symm (m a b) : ℓ m a b = ℓ m b a
  zero {a b} : 0 ≤ a → 0 ≤ b → ℓ 0 a b = a * b
  mono {m a b m' a' b'} : m' ≤ m → a ≤ a' → b ≤ b' → ℓ m a b ≤ ℓ m' a' b'
  smul {h} (m a b) : 0 < h → ℓ (h * m) (h * a) (h * b) = h ^ 2 * ℓ m a b
  Λ_eq {ψ φ' φ} : IsProfile ψ → IsProfile φ' → IsProfile φ → ∀ᶠ y in c.generic, y.Λ ψ φ' φ = Graphs.boxIntegral ℓ ψ φ' φ
  thin : ∃ C > 0, ∀ m a b, 0 < a → a ≤ m → 0 ≤ b → ℓ m a b ≤ C * a * b * c.modulus c.B 1 (C * b / a)
  thin_lipschitz : c.Lipschitz → ∃ C, ∀ m a b, 0 ≤ m → 0 ≤ a → 0 ≤ b → ℓ m a b ≤ b * max (a - m) 0 + C * b ^ 2
  exc_le {ψ φ' φ} {g : Equiv.Perm Site} {k : ℕ} (k' : ℕ) {Y : L.Sub (Fin k)} : IsProfile ψ → IsProfile φ' → IsProfile φ →
    Disjoint (g '' c.σ.sites) c.σ.sites → c.Reg Y → On (g '' c.σ.sites)ᶜ Y → Y ≤ c.K k ψ →
    exc ((c.σ.copy g).Γ k' (sheaf Y)) ((perm g (c.K k' φ')).left (Fin k) ⊔ (c.K k φ).right (Fin k')) ≤ Graphs.boxIntegral ℓ ψ φ' φ
  adj_bump {t} : c.S.t₁ < t → Z.adj (c.S.bump t) = c.S.bump t

end GaussianFoundations
end
end

