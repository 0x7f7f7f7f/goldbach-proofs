import Conjectures.Bsd.PortErStripZeroFree.L015
import Conjectures.Bsd.PortErStripZeroFree.L039

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Cube/Centre/ViewFromLattice.lean
section
noncomputable section
namespace GaussianFoundations.Cube.Space
open Filter Topology Set MeasureTheory

theorem tendsto_of_integrable {ψ : ℝ → ℝ} (m : Antitone ψ) (h0 : ∀ a, 0 ≤ ψ a) (i : IntegrableOn ψ (Ioi 0)) : Tendsto ψ atTop (𝓝 0) := by
  have t := tendsto_atTop_ciInf m ⟨0, forall_mem_range.2 h0⟩
  rwa [IntegrableAtFilter.eq_zero_of_tendsto ⟨_, Ioi_mem_atTop 0, i⟩ (fun s hs => ?_) t] at t
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
  exact top_le_iff.1 ((Real.volume_Ici (a := b)).ge.trans (measure_mono hb))

theorem tail_integral {G ψ : ℝ → ℝ} (m : Antitone G) (h0 : ∀ a, 0 ≤ G a) (e : ∀ a b, ∫ t in a..b, G t = ψ a - ψ b)
    (t : Tendsto ψ atTop (𝓝 0)) : Tendsto G atTop (𝓝 0) ∧ ∀ a, ∫ t in Ioi a, G t = ψ a := by
  have l a : Tendsto (fun b => ∫ t in a..b, G t) atTop (𝓝 (ψ a)) := by simpa [e] using t.const_sub (ψ a)
  have i a : IntegrableOn G (Ioi a) := integrableOn_Ioi_of_intervalIntegral_norm_tendsto (ψ a) a
    (fun b => (m.intervalIntegrable (a := a) (b := b)).1) tendsto_id (by simpa [abs_of_nonneg (h0 _)] using l a)
  exact ⟨tendsto_of_integrable m h0 (i 0), fun a => tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi a (i a) tendsto_id) (l a)⟩

variable {α : Type*} {β : Type} [Lattice α] [Building α] [Lattice β] [BoundedOrder β] [RankLattice β] {X Y Z A B M : α}

def Under (X Y : α) : Prop := IntegrableOn (fun a => ex (tw a X) Y) (Ioi 0)

def auxiliarySquare (X Y : α) : ℝ := 2 * ∫ a in Ioi 0, (ex (tw a X) Y + ex (tw a Y) X)

theorem Under.of_le {f : ℝ → ℝ} (i : IntegrableOn f (Ioi 0)) (h : ∀ a, ex (tw a X) Y ≤ f a) : Under X Y :=
  Integrable.mono' i (Continuous.aestronglyMeasurable (by (have mathRule := @continuous_ex; fun_prop))) (.of_forall fun a => by simpa [abs_of_nonneg (ex_nonneg ..)] using h a)

theorem Under.scale (h : Under X Y) {c : ℝ} (hc : 0 < c) : IntegrableOn (fun a => ex (tw (c * a) X) Y) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff (fun a => ex (tw a X) Y) 0 hc).2 (by rwa [mul_zero])

theorem Under.trans (h : Under X Y) (h' : Under Y Z) : Under X Z :=
  .of_le ((h.scale (c := 2⁻¹) (by simp)).add (h'.scale (c := 2⁻¹) (by simp))) fun a => by simpa using ex_two_le X Z Y (2⁻¹ * a)

theorem under_tw {c : ℝ} (h : tw c X ≤ Y) : Under X Y :=
  IntegrableOn.of_forall_sdiff_eq_zero (s := Icc 0 c) (Continuous.integrableOn_Icc (by (have mathRule := @continuous_ex; fun_prop))) measurableSet_Ioi fun a l =>
    ex_of_le ((tw_anti X (not_lt.1 fun k => l.2 ⟨le_of_lt l.1, k.le⟩)).trans h)

theorem Under.sup (h : Under X Z) (h' : Under Y Z) : Under (X ⊔ Y) Z :=
  .of_le (Integrable.add h h') fun a => by simpa [tw_sup] using ex_sup (tw a X) (tw a Y) Z Z

theorem Under.tendsto (h : Under X Y) : Tendsto (fun a => ex (tw a X) Y) atTop (𝓝 0) :=
  tendsto_of_integrable (fun _ _ l => ex_mono (tw_anti _ l) le_rfl) (fun _ => ex_nonneg ..) h

def Near (X Y : α) : Prop := Under X Y ∧ Under Y X

theorem Near.tw_right (h : Near X Y) (c : ℝ) : Near X (tw c Y) := ⟨h.1.trans (under_tw le_rfl), (under_tw (c := -c) (by simp)).trans h.2⟩

theorem dsq_le_two_mul_add_and_isMid_iff (hA : Near A M) (hB : Near B M) :
    auxiliarySquare A B ≤ 2 * auxiliarySquare A M + 2 * auxiliarySquare B M ∧ (IsMid A B M ↔ 2 * auxiliarySquare A M + 2 * auxiliarySquare B M ≤ auxiliarySquare A B) := by
  let f (A B : α) (a : ℝ) := ex (tw a A) M + ex (tw a M) B - ex (tw (2 * a) A) B
  have pos A B a : 0 ≤ f A B a := sub_nonneg.2 (ex_two_le ..)
  have sy a : f B A a = f A B (-a) := by simp only [f, mid_defect, neg_neg, inf_comm (tw a B) (tw _ A)]; ring
  have k {A B} (hA : Near A M) (hB : Near B M) : IntegrableOn (f A B) (Ioi 0) ∧ ∫ a in Ioi 0, f A B a =
      (∫ a in Ioi 0, ex (tw a A) M) + (∫ a in Ioi 0, ex (tw a M) B) - 2⁻¹ * ∫ a in Ioi 0, ex (tw a A) B := by
    have i := (hA.1.trans hB.2).scale two_pos
    refine ⟨(Integrable.add hA.1 hB.2).sub i, (integral_sub (Integrable.add hA.1 hB.2) i).trans ?_⟩
    rw [integral_add' hA.1 hB.2, integral_comp_mul_left_Ioi (fun a => ex (tw a A) B) 0 two_pos]; simp
  have e : 2 * auxiliarySquare A M + 2 * auxiliarySquare B M - auxiliarySquare A B = 4 * ∫ a in Ioi 0, (f A B + f B A) a := by
    unfold auxiliarySquare
    rw [integral_add' (k hA hB).1 (k hB hA).1, (k hA hB).2, (k hB hA).2, integral_add hA.1 hA.2, integral_add hB.1 hB.2,
      integral_add (hA.1.trans hB.2) (hB.1.trans hA.2)]; ring
  have p : 0 ≤ f A B + f B A := fun a => add_nonneg (pos ..) (pos ..)
  have n := integral_nonneg (μ := volume.restrict (Ioi 0)) p
  refine ⟨by linarith, fun h => ?_, fun h a => ?_⟩
  · have z a : f A B a = 0 := (sub_nonpos.2 (h a)).antisymm (pos ..)
    simp [sy, z] at e; linarith
  have c : Continuous (f A B + f B A) := .add (by (have mathRule := @continuous_ex; fun_prop)) (by (have mathRule := @continuous_ex; fun_prop))
  have z := (Measure.eqOn_open_of_ae_eq ((integral_eq_zero_iff_of_nonneg p ((k hA hB).1.add (k hB hA).1)).1 (by linarith)) isOpen_Ioi
    c.continuousOn continuousOn_const).closure c continuous_const (x := |a|) (by simp)
  refine sub_nonpos.1 (show f A B a ≤ 0 from ?_)
  obtain e | e := abs_choice a <;> simp [e, sy] at z <;> linarith [pos A B (-a)]

structure View (β : Type) [Lattice β] [BoundedOrder β] [RankLattice β] (M : α) where
  top : α → β
  top_inf (X : α) : top (X ⊓ M) = top X
  top_sup {X Y : α} : X ≤ M → Y ≤ M → top (X ⊔ Y) = top X ⊔ top Y
  one : rk (⊤ : β) = 1
  tendsto (X : α) : Tendsto (fun ε => (ex (tw (-ε) X) M - ex X M) / ε) (𝓝[>] 0) (𝓝 (rk (top X)))

namespace View
variable (W : View β M)

theorem mono (h : X ≤ Y) : W.top X ≤ W.top Y := by
  rw [← W.top_inf X, ← W.top_inf Y, ← sup_eq_right, ← W.top_sup inf_le_right inf_le_right, sup_eq_right.2 (inf_le_inf_right _ h)]

theorem anti (X : α) : Antitone fun t => rk (W.top (tw t X)) := fun _ _ h => rk_mono (W.mono (tw_anti _ h))

theorem integral_above (X : α) (a b : ℝ) : ∫ t in a..b, rk (W.top (tw t X)) = ex (tw a X) M - ex (tw b X) M := by
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := fun b => ex (tw (-b) X) M) (f' := fun b => rk (W.top (tw (-b) X)))
    (a := -b) (b := -a) (Continuous.continuousOn (by (have mathRule := @continuous_ex; fun_prop))) (fun x _ => ?_) ((W.anti X).comp fun _ _ => neg_le_neg).intervalIntegrable
  · simpa [intervalIntegral.integral_comp_neg fun t => rk (W.top (tw t X))] using this
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine ((W.tendsto (tw (-x) X)).comp (f := (· - x)) (tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left inf_le_left, eventually_nhdsWithin_of_forall (by simp)⟩)).congr fun y => ?_
  simp [slope_def_field, sub_add_eq_add_sub]

theorem integral_below (X : α) (a b : ℝ) : ∫ t in a..b, (1 - rk (W.top (tw (-t) X))) = ex (tw a M) X - ex (tw b M) X := by
  rw [intervalIntegral.integral_comp_neg fun t => 1 - rk (W.top (tw t X)), intervalIntegral.integral_sub (by simp) (W.anti X).intervalIntegrable,
    integral_above, ex_swap X (tw a M), ex_swap X (tw b M), ex_tw_right, ex_tw_right]
  simp; ring

theorem le_one (x : β) (W : View β M) : rk x ≤ 1 := W.one ▸ rk_mono le_top

theorem above (h : Near X M) : Tendsto (fun t => rk (W.top (tw t X))) atTop (𝓝 0) ∧ ∀ a, ∫ t in Ioi a, rk (W.top (tw t X)) = ex (tw a X) M :=
  tail_integral (W.anti X) (by simp) (W.integral_above X) h.1.tendsto

theorem anti' (X : α) : Antitone fun t => 1 - rk (W.top (tw (-t) X)) := fun _ _ l => sub_le_sub_left (W.anti X (neg_le_neg l)) _

theorem below (h : Near X M) : Tendsto (fun t => 1 - rk (W.top (tw (-t) X))) atTop (𝓝 0) ∧
    ∀ a, ∫ t in Ioi a, (1 - rk (W.top (tw (-t) X))) = ex (tw a M) X :=
  tail_integral (W.anti' X) (fun _ => sub_nonneg.2 (W.le_one _)) (W.integral_below X) h.2.tendsto

theorem exists_law (h : Near X M) : ∃ μ, Flag.IsLaw (fun t => W.top (tw t X)) μ := by
  have step {G : ℝ → ℝ} (m : Antitone G) {a b} (l : a ≤ b) : (b - a) * G b ≤ ∫ t in a..b, G t := by
    simpa using intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const m.intervalIntegrable fun x hx => m hx.2
  have left t : Tendsto (fun t => rk (W.top (tw t X))) (𝓝[≤] t) (𝓝 (rk (W.top (tw t X)))) := by
    refine tendsto_order.2 ⟨fun c l => eventually_nhdsWithin_of_forall fun s hs => l.trans_le (W.anti X hs), fun c l => ?_⟩
    obtain ⟨ε, h1, (h2 : 0 < ε)⟩ := (((W.tendsto (tw t X)).eventually_lt_const l).and self_mem_nhdsWithin).exists
    have : Continuous fun s => (ex (tw (-ε + s) X) M - ex (tw s X) M) / ε := by (have mathRule := @continuous_ex; fun_prop)
    rw [tw_tw] at h1
    filter_upwards [nhdsWithin_le_nhds ((this.tendsto t).eventually_lt_const h1)] with s hs
    exact lt_of_le_of_lt ((le_div_iff₀' h2).2 (by simpa [integral_above] using step (W.anti X) (by linarith : -ε + s ≤ s))) hs
  have bot : Tendsto (fun t => rk (W.top (tw t X))) atBot (𝓝 1) := by simpa using ((W.below h).1.comp tendsto_neg_atBot_atTop).const_sub 1
  obtain ⟨μ, f, e⟩ := Flag.exists_tail (W.anti X) left (W.above h).1 bot
  refine ⟨μ, f, tendsto_nhds_unique (Flag.tail_atBot μ) (by simpa [e, W.one] using bot), e, ?_⟩
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall sq_nonneg)).2 ?_⟩
  have := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun x => |x|) (.of_forall abs_nonneg) (by fun_prop) two_pos
  norm_num at this; rw [this]
  refine ENNReal.mul_lt_top (by simp) (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_)
    (((h.1.scale (c := 2⁻¹) (by simp)).add (h.2.scale (c := 2⁻¹) (by simp))).const_mul 2).lintegral_lt_top)
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]; refine ENNReal.ofReal_le_ofReal ?_
  have h1 := step (W.anti X) (by linarith : 2⁻¹ * t ≤ t); have h2 := step (W.anti' X) (by linarith : 2⁻¹ * t ≤ t)
  have h3 := (measureReal_mono (μ := μ) (show {a | t < |a|} ⊆ Ici t ∪ (Ici (-t))ᶜ from
    fun a (l : t < |a|) => (lt_abs.1 l).imp le_of_lt fun l (k : -t ≤ a) => by linarith)).trans (measureReal_union_le ..)
  rw [measureReal_compl measurableSet_Ici, e, e, tendsto_nhds_unique (Flag.tail_atBot μ) (b := 1) (by simpa [e] using bot)] at h3
  rw [integral_above] at h1; rw [integral_below] at h2; dsimp
  nlinarith [ex_nonneg (tw t X) M, ex_nonneg (tw t M) X]

def flag (h : Near X M) : Flag β := ⟨fun t => W.top (tw t X), fun _ _ l => W.mono (tw_anti _ l), W.exists_law h⟩

theorem flag_apply (h : Near X M) (t : ℝ) : W.flag h t = W.top (tw t X) := rfl

theorem pos_part (h : Near X M) (a : ℝ) : ∫ x, max (x - a) 0 ∂(W.flag h).law = ex (tw a X) M :=
  ((W.flag h).integral_above a).2.symm.trans ((W.above h).2 a)

theorem neg_part (h : Near X M) (a : ℝ) : ∫ x, max (-a - x) 0 ∂(W.flag h).law = ex (tw a M) X := by
  rw [← ((W.flag h).integral_below (-a)).2, ← integral_comp_neg_Ioi, W.one]; exact (W.below h).2 a

theorem mean_flag (h : Near X M) : (W.flag h).mean = vl X - vl M := by
  have h1 := W.pos_part h 0; have h2 := W.neg_part h 0
  have := integral_sub (W.flag h).integrable.pos_part (W.flag h).integrable.neg_part
  simp at h1 h2 this; rw [Flag.mean, this, h1, h2, ex_swap X M]; ring

theorem dsq_tw_eq_norm_sq_add_mean_add_sq (h : Near X M) (c : ℝ) : auxiliarySquare X (tw c M) = ‖W.flag h‖ ^ 2 + 2 * c * (W.flag h).mean + c ^ 2 := by
  have h1 := (Flag.integral_sq_eq (X := fun x => x + c) (by fun_prop) ((W.flag h).memLp.add (memLp_const c))).2
  rw [← Flag.integral_fst _ (W.flag h) (fun x => (x + c) ^ 2), Flag.integral_quad _ _ 1 0 0 (2 * c) 0 (c ^ 2), W.one] at h1
  refine Eq.trans ?_ (h1.symm.trans (by ring))
  unfold auxiliarySquare; congr 2; ext a
  rw [ex_tw_right, tw_tw, tw_tw, ← W.pos_part h, ← W.neg_part h]; congr 2 <;> ext <;> ring_nf

theorem norm_flag (h : Near X M) : ‖W.flag h‖ ^ 2 = auxiliarySquare X M := by simpa using (W.dsq_tw_eq_norm_sq_add_mean_add_sq h 0).symm

theorem tail_le (h : Near X M) (h' : Near Y M) (a : ℝ) :
    ∫ p, max (p.1 - p.2 - a) 0 ∂(W.flag h).joint (W.flag h') ≤ ex (tw a X) Y := by
  have n : Near (tw a X ⊔ Y) M := ⟨((under_tw (c := -a) (by simp)).trans h.1).sup h'.1, h'.2.trans (under_tw (c := 0) (by simp))⟩
  refine ((Flag.integrates_excess_shift ..).le (Flag.integrates_rk_sub (W.flag n) (W.flag h')) fun t => ?_).trans (by simp [mean_flag, ex])
  exact sub_le_sub_right (rk_mono (sup_le (W.mono (by simp [tw_sup])) (W.mono (by simp [tw_sup])))) _

theorem d2_le (h : Near X M) (h' : Near Y M) : auxiliarySquare X M - 2 * (W.flag h).pair (W.flag h') + auxiliarySquare Y M ≤ auxiliarySquare X Y := by
  obtain ⟨i, e⟩ := Flag.integral_sq_eq (by fun_prop) (Flag.memLp_sub (W.flag h) (W.flag h'))
  rw [← W.norm_flag h, ← W.norm_flag h', ← Flag.d2_sq, Flag.d2_sq_eq_integral, e]
  refine mul_le_mul_of_nonneg_left (integral_mono i (Integrable.add (h.1.trans h'.2) (h'.1.trans h.2)) fun a => ?_) two_pos.le
  refine add_le_add (W.tail_le h h' a) ?_
  rw [Flag.integral_swap]; simpa using W.tail_le h' h a

theorem opposite (hA : Near A M) (hB : Near B M) (m : IsMid A B M) :
    (W.flag hA).mean + (W.flag hB).mean = 0 ∧ ∀ᵐ p ∂(W.flag hA).joint (W.flag hB), p.1 + p.2 = 0 := by
  have z : (W.flag hA).mean + (W.flag hB).mean = 0 := by
    have h1 := (dsq_le_two_mul_add_and_isMid_iff hA hB).2.1 m
    have h2 := (dsq_le_two_mul_add_and_isMid_iff (hA.tw_right (-((W.flag hA).mean + (W.flag hB).mean) / 2)) (hB.tw_right _)).1
    rw [W.dsq_tw_eq_norm_sq_add_mean_add_sq hA, W.dsq_tw_eq_norm_sq_add_mean_add_sq hB, norm_flag, norm_flag] at h2; nlinarith
  have s (a : ℝ) : 1 ≤ rk (W.flag hA a ⊔ W.flag hB (-a)) := by
    rw [flag_apply, flag_apply, ← W.top_inf, ← W.top_inf (tw _ B), ← W.top_sup inf_le_right inf_le_right]
    refine ge_of_tendsto (W.tendsto _) (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
    rw [le_div_iff₀ hε, ex_of_le (X := _ ⊔ _) (by simp), ex_swap, volume_twist₂]
    linarith [m a, mid_defect A B M a, volume_modular (tw a A ⊓ M) (tw (-a) B ⊓ M), ex_nonneg M (tw (-ε) (tw a A ⊓ M ⊔ tw (-a) B ⊓ M)),
      volume_mono₂ (inf_le_inf (inf_le_left : tw a A ⊓ M ≤ _) (inf_le_left : tw (-a) B ⊓ M ≤ _))]
  have q (a : ℚ) : ∀ᵐ p ∂(W.flag hA).joint (W.flag hB), (a : ℝ) ≤ p.1 ∨ -(a : ℝ) ≤ p.2 := by
    refine (measureReal_eq_zero_iff (s := {p : ℝ × ℝ | (a : ℝ) ≤ p.1 ∨ -(a : ℝ) ≤ p.2}ᶜ)).1 (le_antisymm ?_ measureReal_nonneg)
    rw [measureReal_compl (by measurability), Flag.joint_or, Flag.joint_univ, W.one]; linarith [s a]
  refine ⟨z, (integral_eq_zero_iff_of_nonneg_ae ((ae_all_iff.2 q).mono fun p hp => not_lt.1 fun l => ?_)
    ((Flag.memLp_add ..).integrable one_le_two)).1 (by simpa [integral_add (Flag.integrable_fst ..) (Flag.integrable_snd ..)] using z)⟩
  obtain ⟨a, h1, h2⟩ := exists_rat_btwn (lt_neg_iff_add_neg.2 l)
  obtain h | h := hp a <;> linarith

open scoped symmDiff in
theorem cube [CompleteSpace β] {s : Type} [Fintype s] [DecidableEq s] (Q : Finset s → α) (g : Finset s → ℝ → ℝ) {D : ℝ} (hD : 0 < D)
    (hg : ∀ Z Z' a, ex (tw a (Q Z)) (Q Z') = g (Z ∆ Z') a) (eu : ∀ Z, ∫ a in Ioi 0, g Z a = D * Z.card) (m : IsMid (Q ∅) (Q .univ) M) :
    ∃ y : Finset s → Flag β, (∀ Z t, y Z t = W.top (tw t (Q Z))) ∧ (∀ Z, (y Z).mean = 0) ∧
      (∀ Z, ∀ᵐ p ∂(y Z).joint (y Zᶜ), p.1 + p.2 = 0) ∧ (∀ Z, ‖y Z‖ ^ 2 = D * Fintype.card s) ∧
      (∀ Z Z', D * (Fintype.card s - 2 * (Z ∆ Z').card) ≤ (y Z).pair (y Z')) ∧
      ∀ Z Z' a, ∫ p, max (p.1 - p.2 - a) 0 ∂(y Z).joint (y Z') ≤ g (Z ∆ Z') a := by
  have u Z Z' : Under (Q Z) (Q Z') := by
    obtain rfl | h := eq_or_ne Z Z'
    · exact under_tw (c := 0) (by simp)
    · exact Integrable.of_integral_ne_zero (by simp [hg, eu, hD.ne', h])
  have n Z : Near (Q Z) M :=
    ⟨(u Z ∅).trans (.of_le ((u ∅ .univ).scale two_pos) fun a => (le_add_of_nonneg_right (ex_nonneg ..)).trans (m a)),
      .trans (.of_le ((u ∅ .univ).scale two_pos) fun a => (le_add_of_nonneg_left (ex_nonneg ..)).trans (m a)) (u .univ Z)⟩
  have d Z Z' : auxiliarySquare (Q Z) (Q Z') = 4 * D * (Z ∆ Z').card := by
    rw [auxiliarySquare, integral_add (u ..) (u ..)]; simp only [hg, eu, symmDiff_comm Z']; ring
  have cc (Z : Finset s) : (Zᶜ.card : ℝ) = Fintype.card s - Z.card := eq_sub_of_add_eq (mod_cast Z.card_compl_add_card)
  have le Z : auxiliarySquare (Q Z) M ≤ D * Fintype.card s := by
    have h1 := W.d2_le (n ∅) (n Z); have h2 := W.d2_le (n .univ) (n Z); have h3 := (dsq_le_two_mul_add_and_isMid_iff (n ∅) (n .univ)).1
    have h4 := Flag.le_pair_add_right (W.flag (n Z)) (W.flag (n ∅)) (W.flag (n .univ))
    rw [Flag.pair_comm] at h1 h2
    rw [Flag.add_eq_zero_iff_ae.2 (W.opposite (n ∅) (n .univ) m).2] at h4
    simp only [d, show ∀ Z : Finset s, ∅ ∆ Z = Z from bot_symmDiff, show Finset.univ ∆ Z = Zᶜ from top_symmDiff Z, cc, Finset.card_univ] at h1 h2 h3
    simp at h4; linarith
  have dc Z : auxiliarySquare (Q Z) (Q Zᶜ) = 4 * D * Fintype.card s := by simp [d]
  have e Z : auxiliarySquare (Q Z) M = D * Fintype.card s := by linarith [le Z, le Zᶜ, dc Z, (dsq_le_two_mul_add_and_isMid_iff (n Z) (n Zᶜ)).1]
  have o Z := W.opposite (n Z) (n Zᶜ) ((dsq_le_two_mul_add_and_isMid_iff (n Z) (n Zᶜ)).2.2 (by linarith [le Z, le Zᶜ, dc Z]))
  refine ⟨fun Z => W.flag (n Z), fun _ _ => rfl, fun Z => ?_, fun Z => (o Z).2, fun Z => by rw [norm_flag, e], fun Z Z' => ?_,
    fun Z Z' a => hg Z Z' a ▸ W.tail_le ..⟩
  · have h1 := hg Z Zᶜ 0; have h2 := hg Zᶜ Z 0
    rw [tw_zero] at h1 h2; rw [symmDiff_comm] at h2
    linarith [(o Z).1, W.mean_flag (n Z), W.mean_flag (n Zᶜ), ex_swap (Q Z) (Q Zᶜ)]
  · linarith [W.d2_le (n Z) (n Z'), e Z, e Z', d Z Z']

end View
end GaussianFoundations.Cube.Space
end
end

-- Sites/GridRule.lean
section
noncomputable section
namespace GaussianFoundations
open Finset Lin.Sub

section lattice
variable {α β γ P P' : Type*} [Lattice γ] [OrderBot γ] [RankLattice γ] [PartialOrder P] [PartialOrder P']

structure IsGrid (Q : P → γ) (w : P → ℝ) : Prop where
  antitone : Antitone Q
  rk_sup {U : Finset P} : IsUpperSet (U : Set P) → rk (U.sup Q) = ∑ p ∈ U, w p

namespace IsGrid
variable {Q : P → γ} {w : P → ℝ} (g : IsGrid Q w) {U V : Finset P}
include g

theorem sup_inter [DecidableEq P] (hU : IsUpperSet (U : Set P)) (hV : IsUpperSet (V : Set P)) : (U ∩ V).sup Q = U.sup Q ⊓ V.sup Q := by
  refine eq_of_le_of_rk_le (le_inf (sup_mono inter_subset_left) (sup_mono inter_subset_right)) ?_
  have := rk_sup_add_inf (U.sup Q) (V.sup Q)
  rw [← sup_union, g.rk_sup hU, g.rk_sup hV, g.rk_sup (by simpa using hU.union hV), ← sum_union_inter] at this
  rw [g.rk_sup (by simpa using hU.inter hV)]; linarith

theorem comp (e : P' ≃ P) (he : ∀ p q, e p ≤ e q ↔ p ≤ q) {Q' w'} (hQ : ∀ p, Q (e p) = Q' p) (hw : ∀ p, w (e p) = w' p) : IsGrid Q' w' where
  antitone p q h := by simpa only [hQ] using g.antitone ((he p q).2 h)
  rk_sup {U} hU := by
    simpa [Function.comp_def, hQ, hw] using g.rk_sup (U := U.map e.toEmbedding) fun p q l h =>
      mem_map_equiv.2 (hU ((he ..).1 (by simpa)) (mem_map_equiv.1 h))

variable [Fintype P]

theorem sup_ge [DecidableLE P] (p : P) : ({q | p ≤ q} : Finset P).sup Q = Q p :=
  le_antisymm (Finset.sup_le fun _ h => g.antitone (by simpa using h)) (le_sup (by simp))

theorem rk_eq [DecidableLE P] (p : P) : rk (Q p) = ∑ q with p ≤ q, w q := by
  rw [← g.sup_ge, g.rk_sup (by simp; exact isUpperSet_Ici p)]

theorem weight_eq [DecidableLT P] (p : P) : w p = rk (Q p) - rk (({q | p < q} : Finset P).sup Q) := by
  classical
  rw [g.rk_eq, g.rk_sup (by simp; exact isUpperSet_Ioi p), eq_sub_iff_add_eq, ← sum_insert (by simp)]
  congr 1; ext; simp [le_iff_eq_or_lt, eq_comm]

theorem nonneg (p : P) : 0 ≤ w p := by
  classical
  rw [g.weight_eq, sub_nonneg]; exact rk_mono (Finset.sup_le fun q h => g.antitone (mem_filter.1 h).2.le)

theorem inf_sup [DecidableLT P] (hU : IsUpperSet (U : Set P)) {p : P} (hp : p ∉ U) (h : ∀ q, p < q → q ∈ U) :
    Q p ⊓ U.sup Q = ({q | p < q} : Finset P).sup Q := by
  classical
  rw [← g.sup_ge, ← g.sup_inter (by simp; exact isUpperSet_Ici p) hU]; congr 1; ext q
  simpa using ⟨fun k => k.1.lt_of_ne fun e => hp (e ▸ k.2), fun l => ⟨l.le, h q l⟩⟩

end IsGrid

theorem isGrid_chain {P : Type*} [LinearOrder P] [Fintype P] {C : P → γ} {w : P → ℝ} (hC : Antitone C)
    (h : ∀ p, rk (C p) = ∑ q with p ≤ q, w q) : IsGrid C w := by
  refine ⟨hC, fun {U} hU => ?_⟩
  obtain rfl | n := U.eq_empty_or_nonempty
  · simp
  rw [le_antisymm (Finset.sup_le fun q m => hC (U.min'_le q m)) (le_sup (U.min'_mem n)), h]; congr 1; ext q
  rw [mem_filter_univ]; exact ⟨fun l => hU l (U.min'_mem n), U.min'_le q⟩

theorem isGrid_fin {C : ℕ → γ} {n : ℕ} (hC : Antitone C) (h : C n = ⊥) : IsGrid (fun i : Fin n => C i) fun i => rk (C i) - rk (C (i + 1)) := by
  refine isGrid_chain (fun _ _ l => hC l) fun p => ?_
  have := sum_Ico_sub (fun i => -rk (C i)) p.2.le
  rw [← Fin.map_valEmbedding_Ici, sum_map] at this
  simpa [h, filter_le_eq_Ici, neg_add_eq_sub] using this.symm

namespace IsProduct
variable [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β] [Fintype P] [Fintype P']
  {I : α → β → Prop} {t : α → β → γ} (m : IsProduct I t) {Q : P → β} {w : P → ℝ} {F G : P → α} {U : Finset P}
include m

theorem rk_stairs {F : ℕ → α} {C : ℕ → β} (hF : Monotone F) (hC : Antitone C) (h : ∀ i j, I (F i) (C j)) (n : ℕ) :
    rk ((range (n + 1)).sup fun i => t (F i) (C i)) = ∑ i ∈ range n, rk (F i) * (rk (C i) - rk (C (i + 1))) + rk (F n) * rk (C n) := by
  induction n with
  | zero => simp [m.rk_eq, h]
  | succ n ih =>
    have e : t (F (n + 1)) (C (n + 1)) ⊓ (range (n + 1)).sup (fun i => t (F i) (C i)) = t (F n) (C (n + 1)) := by
      refine le_antisymm ((inf_le_inf_left _ (Finset.sup_le fun i l => m.mono (hF (mem_range_succ_iff.1 l)) le_top)).trans ?_)
        (le_inf (m.mono (hF n.le_succ) le_rfl) (le_sup_of_le (self_mem_range_succ n) (m.mono le_rfl (hC n.le_succ))))
      rw [m.inf]; exact m.mono inf_le_right inf_le_left
    rw [range_add_one, sup_insert, eq_sub_of_add_eq (rk_sup_add_inf ..), e, ih, sum_range_succ, m.rk_eq (h ..), m.rk_eq (h ..)]; ring

variable (g : IsGrid Q w)
include g

theorem rk_grid (hF : Monotone F) (h : ∀ p q, I (F p) (Q q)) (hU : IsUpperSet (U : Set P)) :
    rk (U.sup fun p => t (F p) (Q p)) = ∑ p ∈ U, rk (F p) * w p := by
  classical
  induction U using Finset.eraseInduction with | H U ih =>
  obtain rfl | n := U.eq_empty_or_nonempty
  · simp
  obtain ⟨p, hp⟩ := U.exists_minimal n
  have up : IsUpperSet (U.erase p : Set P) := by rw [coe_erase]; exact hU.erase fun q => hp.eq_of_le
  have mem q (l : p < q) : q ∈ U.erase p := mem_erase.2 ⟨l.ne', hU l.le hp.1⟩
  have e : t (F p) (Q p) ⊓ (U.erase p).sup (fun p => t (F p) (Q p)) = t (F p) (({q | p < q} : Finset P).sup Q) := by
    refine le_antisymm ((inf_le_inf_left _ (Finset.sup_le fun q l => m.mono le_top (le_sup l))).trans ?_) ?_
    · rw [m.inf, inf_top_eq, g.inf_sup up (by simp) mem]
    rw [m.flip.finsetSup fun q _ => h p q]
    refine Finset.sup_le fun q l => ?_
    rw [mem_filter_univ] at l
    exact le_inf (m.mono le_rfl (g.antitone l.le)) (le_sup_of_le (mem q l) (m.mono (hF l.le) le_rfl))
  rw [← insert_erase hp.1, sup_insert, sum_insert (by simp), eq_sub_of_add_eq (rk_sup_add_inf ..), e, ih p hp.1 up, m.rk_eq (h ..),
    m.rk_eq (m.flip.indep_finsetSup fun q _ => h p q), g.weight_eq p]; ring

omit g in
theorem grid_sup (h : ∀ p, I (F p) (Q p)) (k : ∀ p, I (G p) (Q p)) :
    (U.sup fun p => t (F p ⊔ G p) (Q p)) = (U.sup fun p => t (F p) (Q p)) ⊔ U.sup fun p => t (G p) (Q p) := by
  simp only [m.sup (h _) (k _)]; exact sup_sup

section
variable (hF : Monotone F) (hG : Monotone G) (h : ∀ p q, I (F p) (Q q)) (k : ∀ p q, I (G p) (Q q)) (hU : IsUpperSet (U : Set P))
include hF hG h k hU

theorem excess_grid : exc (U.sup fun p => t (F p) (Q p)) (U.sup fun p => t (G p) (Q p)) = ∑ p ∈ U, exc (F p) (G p) * w p := by
  rw [exc, ← m.grid_sup (fun _ => h ..) fun _ => k .., m.rk_grid g hG k hU,
    m.rk_grid g (F := fun p => F p ⊔ G p) (hF.sup hG) (fun _ _ => (m.left (h ..) (k ..)).1) hU]
  simp [exc, sub_mul]

theorem dist_grid : dist (U.sup fun p => t (F p) (Q p)) (U.sup fun p => t (G p) (Q p)) = ∑ p ∈ U, dist (F p) (G p) * w p := by
  simp only [dist_eq_excess_add_excess, m.excess_grid g hF hG h k hU, m.excess_grid g hG hF k h hU, add_mul, sum_add_distrib]

theorem grid_inf : (U.sup fun p => t (F p ⊓ G p) (Q p)) = (U.sup fun p => t (F p) (Q p)) ⊓ U.sup fun p => t (G p) (Q p) := by
  refine eq_of_le_of_rk_le (le_inf (sup_mono_fun fun _ _ => m.mono inf_le_left le_rfl) (sup_mono_fun fun _ _ => m.mono inf_le_right le_rfl)) ?_
  have := m.excess_grid g hF hG h k hU
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, m.rk_grid g hF h hU, sub_mul, sum_sub_distrib] at this
  rw [m.rk_grid g (F := fun p => F p ⊓ G p) (hF.inf hG) (fun _ _ => (m.left (h ..) (k ..)).2) hU]; linarith

end

theorem isGrid {A : P' → α} {v : P' → ℝ} (a : IsGrid A v) (h : ∀ p q, I (A p) (Q q)) :
    IsGrid (fun p : P' × P => t (A p.1) (Q p.2)) fun p => v p.1 * w p.2 := by
  classical
  refine ⟨fun _ _ l => m.mono (a.antitone l.1) (g.antitone l.2), fun {U} hU => ?_⟩
  have up {p p' q q'} (l : p ≤ p') (l' : q ≤ q') : (p, q) ∈ U → (p', q') ∈ U := hU ⟨l, l'⟩
  convert m.rk_grid g (U := univ) (F := fun q => ({p | (p, q) ∈ U} : Finset P').sup A)
    (fun _ _ l => sup_mono fun p => by simpa using up le_rfl l) (fun _ _ => m.indep_finsetSup fun _ _ => h ..) (by simp [isUpperSet_univ])
  · refine eq_of_forall_ge_iff fun x => ?_
    simpa [m.finsetSup, h] using forall_comm
  · rw [sum_finset_product_right U univ (fun q => {p | (p, q) ∈ U}) (by simp)]; congr! 1 with q
    rw [a.rk_sup fun _ _ l => by simpa using up l le_rfl, sum_mul]

end IsProduct
end lattice

variable {L : Lin} [Tensor L] {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → Type} [∀ a, PartialOrder (P a)] [∀ a, Fintype (P a)]
  {C : ∀ a, P a → L.Sub Unit} {w : ∀ a, P a → ℝ}

theorem isGrid_pi (g : ∀ a, IsGrid (C a) (w a)) (h : Pairwise fun a b => ∀ p q, Indep (C a p) (C b q)) :
    IsGrid (fun i : ∀ a, P a => univ.inf fun a => C a (i a)) fun i => ∏ a, w a (i a) := by
  suffices ∀ n (e : Fin n → σ), e.Injective →
      IsGrid (fun i : ∀ a, P (e a) => univ.inf fun a => C (e a) (i a)) fun i => ∏ a, w (e a) (i a) by
    let e := Fintype.equivFin σ
    refine (this _ _ e.symm.injective).comp (e.piCongrLeft' P) (fun p q => (e.symm.surjective.forall (p := fun a => p a ≤ q a)).symm)
      (fun i => ?_) fun i => e.symm.prod_comp fun a => w a (i a)
    apply GaussianFoundations.Lin.Sub.ext; intro x; simpa using (e.symm.surjective.forall (p := fun a => x ∈ C a (i a))).symm
  intro n e he
  induction n with
  | zero =>
    refine ⟨by simp [antitone_const], fun {U} _ => ?_⟩
    obtain rfl | n := U.eq_empty_or_nonempty
    · simp
    · simp [n.eq_univ]
  | succ n ih =>
    refine (isProduct_inf.isGrid (ih (fun a => e a.succ) (he.comp (Fin.succ_injective n))) (g (e 0)) fun p q => ?_).comp
      (Fin.consEquiv fun a => P (e a)).symm (fun p q => (Fin.forall_fin_succ (P := fun a => p a ≤ q a)).symm) (fun i => ?_) fun i => ?_
    · exact .symm ((Apart _).finsetInf fun a _ => h (he.ne a.succ_ne_zero) ..)
    · apply GaussianFoundations.Lin.Sub.ext; intro; simp [Fin.forall_fin_succ, Fin.tail]
    · simp [Fin.prod_univ_succ, Fin.tail]

theorem grid_coordinate [∀ a, OrderBot (P a)] [∀ a, DecidableLE (P a)] (h : ∀ a, C a ⊥ = ⊤) {a : σ} (hC : Antitone (C a)) (p : P a) :
    ({i | p ≤ i a} : Finset (∀ a, P a)).sup (fun i => univ.inf fun a => C a (i a)) = C a p := by
  refine le_antisymm (Finset.sup_le fun i l => (inf_le (mem_univ a)).trans (hC (by simpa using l)))
    (le_sup_of_le (b := Function.update ⊥ a p) (by simp) (Finset.le_inf fun b _ => ?_))
  obtain rfl | n := eq_or_ne b a <;> simp [*]

theorem isGrid_events {B : σ → L.Sub Unit} (h : Pairwise fun a b => Indep (B a) (B b)) :
    IsGrid (fun t : Finset σ => t.inf B) fun t => ∏ a, if a ∈ t then rk (B a) else 1 - rk (B a) := by
  refine (isGrid_pi (C := fun a (b : Bool) => if b then B a else ⊤) (w := fun a b => if b then rk (B a) else 1 - rk (B a))
    (fun a => isGrid_chain (by simp [Antitone, Bool.le_iff_imp]) (by simp only [sum_filter]; simp [Bool.le_iff_imp]))
    fun a b n => by simp [h n]).comp (P' := Finset σ) ⟨fun t a => a ∈ t, fun i => univ.filter (i ·), fun _ => by simp, fun _ => by simp⟩
    (by simp [Pi.le_def, Bool.le_iff_imp, subset_iff]) (fun t => by simp [inf_ite]) (by simp)

end GaussianFoundations
end
end

-- Sites/Main.lean
section
namespace GaussianFoundations
open Lin.Sub Equiv
variable {L : Lin} {ι κ μ : Type} {α : Type*} [Finite ι] [Finite κ] [Finite μ] {S T A : Set Site} {X : L.Sub ι} {Y Y' : L.Sub κ}

section
variable [Sited L]

theorem exists_indep_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (hA : A.Countable) (X : ∀ a, L.Sub (ι a)) :
    ∃ g : α → Perm Site, (∀ a, On Aᶜ (perm (g a) (X a))) ∧ Pairwise fun a b => Indep (perm (g a) (X a)) (perm (g b) (X b)) := by
  obtain ⟨T, hT, o⟩ := exists_on_family X
  obtain ⟨g, c, d⟩ := exists_copies α Set.countable_empty hT hA (by simp)
  exact ⟨g, fun a => On.compl (On.image (o a) _) (d a), fun a b n => c.indep (o a) (o b) n⟩

theorem On.of_tendsto_dist {l : Filter α} [l.NeBot] {X : α → L.Sub κ} (hS : S.Countable) (lim : Filter.Tendsto X l (nhds Y))
    (h : ∀ g : Perm Site, (∀ s ∈ S, g s = s) → Filter.Tendsto (fun a => dist (X a) (perm g (X a))) l (nhds 0)) : On S Y :=
  (on_iff hS).2 fun g hg => tendsto_nhds_unique (((perm g).continuous.tendsto _).comp lim) (lim.congr_dist (h g hg))

end

variable [Tensor L]

theorem layer_tens_map (h : Indep X Y) (f : Mat ι μ) :
    Y'.right μ ⊔ (Y'.right ι ⊔ X.tens Y).map (f.left κ) = Y'.right μ ⊔ (X.map f).tens Y := by
  rw [Lin.Sub.map_sup, map_tens h, ← sup_assoc, sup_eq_left.2 (map_le_iff.2 (right_le_comap Y' f))]

theorem comap_left_sup_right (h : Indep X Y) (f : Mat μ ι) : (X.left κ ⊔ Y.right ι).comap (f.left κ) = (X.comap f).left κ ⊔ Y.right μ := by
  refine (eq_of_le_of_rk_le (sup_le ((left_comap ..).trans_le (comap_mono _ le_sup_left))
    ((right_le_comap Y f).trans (comap_mono _ le_sup_right))) ?_).symm
  have e : exc (map (f.left κ) ⊤) (X.left κ ⊔ Y.right ι) = exc (Y.right ι ⊔ (map f ⊤).tens ⊤) (Y.right ι ⊔ X.tens ⊤) := by
    simp only [exc, tens_top, left_map, left_top]; congr 2 <;> order
  rw [rk_left_sup_right (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), rk_comap, rk_comap, e, exc_right_sup_tens .top_right (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) .top_right h le_top]; simp

theorem layer_tens_comap (h : Indep X Y') (l : Y' ≤ Y) (f : Mat μ ι) :
    (Y'.right ι ⊔ X.tens Y).comap (f.left κ) ⊓ Y.right μ = Y'.right μ ⊔ (X.comap f).tens Y := by
  rw [tens, tens, ← sup_inf_assoc_of_le _ (right_mono (κ := ι) l), ← sup_inf_assoc_of_le _ (right_mono (κ := μ) l)]
  rw [comap_inf, inf_assoc, inf_eq_right.2 (right_le_comap Y f), sup_comm, comap_left_sup_right h, sup_comm]

theorem exc_tens_tens_le_add {X' : L.Sub ι} (h : Indep X Y) (h' : Indep X' Y) (k : Indep X' Y') :
    exc (X.tens Y) (X'.tens Y') ≤ exc X X' * rk Y + rk X' * exc Y Y' := by
  rw [← exc_tens_left_eq_mul_rk h h', ← exc_tens_right_eq_rk_mul h' k]; exact excess_triangle₄ ..

theorem dist_tens_tens_le {X' : L.Sub ι} (h : Indep X Y) (h' : Indep X' Y) (k : Indep X' Y') :
    dist (X.tens Y) (X'.tens Y') ≤ dist X X' * rk Y + rk X' * dist Y Y' := by
  rw [← dist_tens_left h h', ← dist_tens_right h' k]; exact dist_triangle ..

end GaussianFoundations
end

-- Integers/FinitenessCriterion/Hull.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Filter Topology
variable {L : Lin} [Tensor L] {ι κ : Type} [Finite ι] [Finite κ] {c ε : ℝ} {T : Set Site}

def HasComplements (L : Lin) [Ranked L] : Prop :=
  ∀ {ι : Type} [Finite ι] (U : L.Sub ι), ∀ ε > 0, ∃ V, rk (U ⊓ V) ≤ ε ∧ exc ⊤ (U ⊔ V) ≤ ε

theorem HasComplements.lift (h : HasComplements L) (X U : L.Sub Unit) (hε : 0 < ε) :
    ∃ X', rk X' ≤ exc X U + ε ∧ exc X (U ⊔ X') ≤ ε := by
  obtain ⟨V, a, b⟩ := h U ε hε
  refine ⟨V ⊓ (X ⊔ U), ?_, ?_⟩
  · unfold exc
    linarith [rk_sup_add_inf U (V ⊓ (X ⊔ U)), rk_mono (show U ⊔ V ⊓ (X ⊔ U) ≤ X ⊔ U by order),
      rk_mono (show U ⊓ (V ⊓ (X ⊔ U)) ≤ U ⊓ V by order)]
  · have := excess_mono₃ (le_top (a := X)) (le_refl (U ⊔ V))
    rw [← sup_inf_assoc_of_le _ le_sup_right]
    linarith [excess_inf_le₂ X (U ⊔ V) (X ⊔ U), excess_eq_zero₂.2 (le_sup_left : X ≤ X ⊔ U)]

variable [Complete L] (K : SubField L) {X U : L.Sub ι}

theorem exists_best (p : L.Sub ι → Prop) (f : L.Sub ι → ℝ) (C : ℝ) (top : p ⊤) (cl : IsClosed {X | p X})
    (lat : ∀ {X Y}, p X → p Y → p (X ⊔ Y) ∧ p (X ⊓ Y)) (cont : Continuous f) (bd : ∀ X, f X ≤ C)
    (super : ∀ X Y, f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y)) : ∃ X, p X ∧ (∀ Y, p Y → f Y ≤ f X) ∧ ∀ Y, p Y → f X ≤ f Y → Y ≤ X := by
  let S : Super (L.Sub ι) := ⟨p, f, ⟨_, top⟩, fun h k => (lat h k).1, fun h k => (lat h k).2, fun _ _ => super .., ⟨C, fun X _ => bd X⟩,
    fun _ => cl.inter (isClosed_le continuous_const cont)⟩
  have e : S.H 0 = f (S.best 0) := by simpa using S.H_eq 0
  exact ⟨S.best 0, S.best_mem 0, fun Y h => by simpa [e] using S.le_H h 0, fun Y h l => S.le_best h (by simpa [Super.gap, e] using l)⟩

theorem exists_hull (X : L.Sub ι) : ∃ U, K U ∧ X ≤ U ∧ ∀ V, K V → X ≤ V → U ≤ V := by
  obtain ⟨U, h, m, -⟩ := exists_best (fun U => K U ∧ X ≤ U) (fun U => -rk U) 0 ⟨K.top, le_top⟩ ((K.closed ι).inter isClosed_Ici)
    (fun h k => ⟨⟨K.sup h.1 k.1, le_sup_of_le_left h.2⟩, K.inf h.1 k.1, le_inf h.2 k.2⟩) (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)) (by simp)
    fun U V => by linarith [rk_sup_add_inf U V]
  exact ⟨U, h.1, h.2, fun V k l => inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <| neg_le_neg_iff.1 <| m _ ⟨K.inf h.1 k, le_inf h.2 l⟩⟩

def hull : Lax L L where
  toFun X := (exists_hull K X).choose
  map_top := top_le_iff.1 (exists_hull K ⊤).choose_spec.2.1
  map_bot := le_bot_iff.1 ((exists_hull K ⊥).choose_spec.2.2 _ K.bot le_rfl)
  le_comap {_ _ _ _ f X Y} l := have h := (exists_hull K Y).choose_spec
    (exists_hull K X).choose_spec.2.2 _ (K.comap h.1) (l.trans (comap_mono f h.2.1))

@[simp] theorem hull_mem (X : L.Sub ι) : K (hull K X) := (exists_hull K X).choose_spec.1
theorem le_hull (X : L.Sub ι) : X ≤ hull K X := (exists_hull K X).choose_spec.2.1
theorem hull_le {K : SubField L} (h : K U) (l : X ≤ U) : hull K X ≤ U := (exists_hull K X).choose_spec.2.2 U h l

theorem hull_map (f : Mat ι κ) (X : L.Sub ι) : hull K (X.map f) = (hull K X).map f :=
  (hull_le (K.map (hull_mem K X)) (map_mono f (le_hull K X))).antisymm ((hull K).map_le X f)

theorem hull_sup (X Y : L.Sub ι) : hull K (X ⊔ Y) = hull K X ⊔ hull K Y := by simp [Lin.Sub.sup_eq_map, hull_map]

@[simp] theorem perm_hull (g) (X : L.Sub ι) : perm g (hull K X) = hull K (perm g X) := by
  have l g (X : L.Sub ι) : hull K (perm g X) ≤ perm g (hull K X) := hull_le (by simp) ((perm g).mono (le_hull K X))
  exact le_antisymm (by simpa using (perm g).mono (l g⁻¹ (perm g X))) (l g X)

theorem on_hull : On T X → On T (hull K X) := fun ⟨S, l, c, h⟩ => ⟨S, l, c, fun g f => by rw [perm_hull, h g f]⟩

structure Degree (c : ℝ) : Prop where
  pos : 0 < c
  exc_le {ι : Type} [Finite ι] (X : L.Sub ι) {U} : K U → c * exc (hull K X) U ≤ exc X U

variable {K}

theorem Degree.rk_le (h : Degree K c) (X : L.Sub ι) : c * rk (hull K X) ≤ rk X := by simpa using h.exc_le X K.bot

theorem Degree.rk_inf_le (h : Degree K c) (X : L.Sub ι) (k : K U) : rk (U ⊓ X) ≤ c * rk U + (rk X - c * rk (hull K X)) := by
  have := h.exc_le X k
  rw [excess_eq_rank_sub_rank_inf₂ X, inf_comm] at this
  nlinarith [rk_le_rk_add_excess (hull K X) U, h.pos]

theorem Degree.of_unit (a : K.Ample) (pos : 0 < c) (h : ∀ X U : L.Sub Unit, K U → c * exc (hull K X) U ≤ exc X U) : Degree K c := by
  refine ⟨pos, fun {ι} _ X U k => ?_⟩
  obtain _ | _ := isEmpty_or_nonempty ι
  · rw [(excess_eq_zero₂ (a := hull K X)).2 fun x _ => Subsingleton.elim 0 x ▸ zero_mem U]; simp
  obtain ⟨S, cS, x, u⟩ := Site.exists_large ((eventually_on X).and (eventually_on U))
  obtain ⟨Φ, p, m, o⟩ := a.exists_packing ι cS
  replace x := On.indep_compl x o; replace u := On.indep_compl u o
  let ψ (V : L.Sub Unit) : L.Sub ι := pack (packAlong ι Φ) ((unpack Φ V).left ι)
  have e {X : L.Sub ι} (i : Indep X Φ) : ψ (pack Φ X) = X := by
    refine Eq.trans ?_ (((p.along ι).pack_inf_base _).trans (p.pack_left i))
    simp only [ψ, p.packs.unpack_pack]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simpa [forall_and] using fun _ => forall_comm
  have lip V V' : exc (ψ V) (ψ V') ≤ Nat.card ι * exc V V' := by
    rw [← p.packs.exc_unpack_unpack, ← excess_left₂]
    exact (excess_map_le₃ ..).trans <| (excess_inf_inf ..).trans (by rw [excess_self₃, zero_add]; exact excess_comap_le₄ ..)
  have l : hull K X ≤ ψ (hull K (pack Φ X)) := hull_le (K.pack (K.packAlong m) (K.left (K.unpack m (hull_mem ..)))) <|
    excess_eq_zero₂.1 <| le_antisymm (by simpa [e x, excess_eq_zero₂.2 (le_hull K (pack Φ X))] using lip (pack Φ X) (hull K (pack Φ X))) (exc_nonneg ..)
  have h1 := (excess_mono₃ l le_rfl).trans (lip _ (pack Φ U))
  have h2 := h (pack Φ X) _ (K.pack m k)
  rw [e u] at h1; rw [p.excess_pack_eq_div_card x u, le_div_iff₀ (by simpa using Nat.card_pos)] at h2
  nlinarith

theorem Degree.of_near (co : HasComplements L) (a : K.Ample) (pos : 0 < c)
    (h : ∀ X : L.Sub Unit, ∀ η > 0, ∃ U, K U ∧ c * rk U ≤ rk X + η ∧ exc X U ≤ η) : Degree K c := by
  refine .of_unit a pos fun X U k => ?_
  suffices ∀ s > 1, c * exc (hull K X) U ≤ s * exc X U from
    ge_of_tendsto (x := 𝓝[>] 1) (((continuous_mul_const _).tendsto' 1 _ (one_mul _)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall this)
  intro s hs
  obtain ⟨V, v, m, -⟩ := exists_best (fun V => K V ∧ U ≤ V) (fun V => -(c * rk V + s * exc X V)) 0 ⟨K.top, le_top⟩
    ((K.closed _).inter isClosed_Ici) (fun h k => ⟨⟨K.sup h.1 k.1, le_sup_of_le_left h.2⟩, K.inf h.1 k.1, le_inf h.2 k.2⟩) (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; (have mathRule0 := @GaussianFoundations.continuous_excess₃.{0,0}; fun_prop)))
    (fun V => by nlinarith [rk_nonneg V, exc_nonneg X V]) fun A B => by
      have : exc X (A ⊔ B) + exc X (A ⊓ B) ≤ exc X A + exc X B := by
        simp only [excess_swap₂ _ X]; linarith [Super.excess_submodular₃ A B X, rk_sup_add_inf A B]
      nlinarith [rk_sup_add_inf A B]
  have z : exc X V = 0 := by
    refine le_antisymm (le_of_not_gt fun p => ?_) (exc_nonneg ..)
    obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 hs) p) (2 + 2 * s)
    obtain ⟨X', r, x⟩ := co.lift X V hη
    obtain ⟨W, w, r', x'⟩ := h X' η hη
    have : exc X (V ⊔ W) ≤ 2 * η := by linarith [excess_triangle₄ X (V ⊔ X') (V ⊔ W), excess_sup_sup V X' V W, excess_self₃ V]
    nlinarith [m (V ⊔ W) ⟨K.sup v.1 w, le_sup_of_le_left v.2⟩, rk_sup_le V W]
  have := excess_mono₃ (hull_le v.1 (excess_eq_zero₂.1 z)) (le_refl U)
  rw [excess_of_ge₂ v.2] at this
  nlinarith [m U ⟨k, le_rfl⟩]

theorem Degree.fill (h : Degree K c) (co : HasComplements L) {b : ℝ} {X : L.Sub Unit} (x : rk X < b * rk (hull K X)) (hε : 0 < ε) :
    ∃ E : L.Sub Unit, rk E ≤ b ∧ 1 - ε ≤ rk (hull K E) := by
  have hb : 0 < b := pos_of_mul_pos_left ((rk_nonneg X).trans_lt x) (rk_nonneg _)
  have hx : 0 < rk (hull K X) := pos_of_mul_pos_right ((rk_nonneg X).trans_lt x) hb.le
  by_contra! no
  have step (n : ℕ) : ∃ E : L.Sub Unit, rk E < b * rk (hull K E) ∧ n * (ε * rk (hull K X)) < rk (hull K E) := by
    induction n with
    | zero => exact ⟨X, x, by simpa using hx⟩
    | succ n i =>
      obtain ⟨E, e, l⟩ := i
      have s := no E (by nlinarith [rk_le_one (hull K E)])
      obtain ⟨S, cS, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on (hull K E)))
      obtain ⟨g, d⟩ := Site.exists_disjoint cS cS
      have ex {X : L.Sub Unit} (o : On S X) : exc (perm g X) (hull K E) = rk X * (1 - rk (hull K E)) := by
        rw [excess_eq_rank_sub_rank_inf₂, (On.indep (On.image o g) o' d.symm).rk_inf, Emb.rk_eq]; ring
      obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 e) (sub_pos.2 l)) (1 + b + c)
      rw [lt_min_iff] at small
      obtain ⟨X', r, x'⟩ := co.lift (perm g X) (hull K E) (mul_pos h.pos hη)
      have h1 : exc (perm g (hull K X)) (hull K (E ⊔ X')) ≤ η := le_of_mul_le_mul_left
        (perm_hull K g X ▸ (h.exc_le _ (hull_mem ..)).trans (le_trans (by rw [hull_sup]; exact excess_mono₃ le_rfl (sup_le_sup le_rfl (le_hull ..))) x')) h.pos
      have h2 := excess_triangle₄ (perm g (hull K X)) (hull K (E ⊔ X')) (hull K E)
      rw [ex (on_hull K o), excess_of_ge₂ ((hull K).mono (le_sup_left : E ≤ E ⊔ X'))] at h2; rw [ex o] at r
      refine ⟨E ⊔ X', ?_, ?_⟩
      · nlinarith [rk_sup_le E X', mul_le_mul_of_nonneg_right x.le (sub_nonneg.2 (rk_le_one (hull K E)))]
      · push_cast; nlinarith [mul_pos hb hη, mul_pos h.pos hη]
  obtain ⟨n, hn⟩ := exists_lt_nsmul (mul_pos hε hx) 1
  obtain ⟨E, -, l⟩ := step n
  rw [nsmul_eq_mul] at hn; linarith [rk_le_one (hull K E)]

theorem exists_degree (co : HasComplements L) (a : K.Ample) (h : FiniteDegreeCondition K ⊤) : ∃ (c : ℝ) (E : ℕ → L.Sub Unit), Degree K c ∧
    Tendsto (fun m => rk (E m)) atTop (𝓝 c) ∧ Tendsto (fun m => rk (hull K (E m))) atTop (𝓝 1) := by
  obtain ⟨d, h⟩ := h
  have h0 : Degree K (max d 1)⁻¹ := .of_near co a (by positivity) fun X η hη => (h X trivial η hη).imp fun U u =>
    ⟨u.1, (inv_mul_le_iff₀ (by positivity)).2 (by nlinarith [le_max_left d 1, le_max_right d 1, rk_nonneg X, u.2.1]), u.2.2⟩
  obtain ⟨c, m, top⟩ : ∃ c, IsGreatest {c | ∀ X : L.Sub Unit, c * rk (hull K X) ≤ rk X} c :=
    ⟨_, IsClosed.isGreatest_csSup (by rw [Set.ofPred_forall]; exact isClosed_iInter fun X => isClosed_le (by fun_prop) (by fun_prop))
      ⟨_, h0.rk_le⟩ ⟨1, fun c h => by simpa using h ⊤⟩⟩
  have deg : Degree K c := .of_near co a (h0.pos.trans_le (top h0.rk_le)) fun X η hη =>
    ⟨_, hull_mem K X, by linarith [m X], (excess_eq_zero₂.2 (le_hull K X)).trans_le hη.le⟩
  have (n : ℕ) : ∃ E : L.Sub Unit, rk E ≤ c + 1 / (n + 1) ∧ 1 - 1 / (n + 1 : ℝ) ≤ rk (hull K E) := by
    have p : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨X, x⟩ := not_forall.1 (mt (@top _) (lt_add_of_pos_right c p).not_ge)
    exact deg.fill co (not_le.1 x) p
  choose E e e' using this
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t : Tendsto (fun m => rk (hull K (E m))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using z.const_sub 1) tendsto_const_nhds e' fun _ => rk_le_one _
  exact ⟨c, E, deg, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using t.const_mul c)
    (by simpa only [add_zero] using z.const_add c) (fun n => m (E n)) e, t⟩

end GaussianFoundations.Integers.Criterion
end
end

-- Integers/FinitenessCriterion/RationalMatrices.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub
variable {L : Lin} [Tensor L] [Complete L] {ι κ : Type} [Finite ι] [Finite κ]

structure Eigen (K : SubField L) (c : ℝ) (T : Set Site) (E : L.Sub Unit) : Prop extends Degree K c where
  countable : T.Countable
  on : On T E
  rk_eq : rk E = c
  hull_eq : hull K E = ⊤

def tilde (K : SubField L) (E : L.Sub Unit) (B : L.Sub ι) : L.Sub ι := hull K (B ⊓ E.pow ι)

variable {K : SubField L} {c : ℝ} {T : Set Site} {E : L.Sub Unit} {A B U : L.Sub ι}

@[simp] theorem tilde_mem : K (tilde K E B) := hull_mem ..
theorem le_tilde : B ⊓ E.pow ι ≤ tilde K E B := le_hull ..
theorem tilde_mono (l : A ≤ B) : tilde K E A ≤ tilde K E B := (hull K).mono (inf_le_inf_right _ l)
theorem perm_tilde (g) : perm g (tilde K E B) = tilde K (perm g E) (perm g B) := by simp [tilde]
theorem on_tilde {S} (e : On T E) (b : On S B) : On (T ∪ S) (tilde K E B) := on_hull K ((On _).inf (On.inr b) ((On _).pow (On.inl e)))

namespace Eigen
variable (h : Eigen K c T E)
include h

theorem indep (o : On Tᶜ B) : Indep B E := (On.indep_compl h.on o).symm

theorem rk_inf (k : K U) : rk (U ⊓ E.pow ι) ≤ c * rk U := by simpa [h.hull_eq, h.rk_eq, mul_comm] using h.rk_inf_le (E.pow ι) k

theorem rk_tilde (o : On Tᶜ B) : rk (tilde K E B) = rk B := by
  refine mul_left_cancel₀ h.pos.ne' (((h.rk_le _).antisymm ((rk_mono (le_inf le_tilde inf_le_right)).trans (h.rk_inf tilde_mem))).trans ?_)
  rw [rk_inf_pow (h.indep o), h.rk_eq, mul_comm]

theorem tilde_inf_pow (o : On Tᶜ B) : tilde K E B ⊓ E.pow ι = B ⊓ E.pow ι :=
  .symm <| eq_of_le_of_rk_le (le_inf le_tilde inf_le_right) <| (h.rk_inf tilde_mem).trans <| by
    rw [rk_inf_pow (h.indep o), h.rk_tilde o, h.rk_eq, mul_comm]

theorem tilde_of_mem (o : On Tᶜ B) (k : K B) : tilde K E B = B := eq_of_le_of_rk_le (hull_le k inf_le_left) (h.rk_tilde o).ge

theorem tilde_map (f : Mat ι κ) (o : On Tᶜ B) : tilde K E (B.map f) = (tilde K E B).map f := by
  rw [tilde, ← map_inf_pow (h.indep o), hull_map, tilde]

theorem tilde_sup (a : On Tᶜ A) (b : On Tᶜ B) : tilde K E (A ⊔ B) = tilde K E A ⊔ tilde K E B := by
  simp only [tilde, sup_inf_pow (h.indep a) (h.indep b), hull_sup]

theorem tilde_inf (a : On Tᶜ A) (b : On Tᶜ B) : tilde K E (A ⊓ B) = tilde K E A ⊓ tilde K E B := by
  refine eq_of_le_of_rk_le (le_inf (tilde_mono inf_le_left) (tilde_mono inf_le_right)) ?_
  have := rk_sup_add_inf (tilde K E A) (tilde K E B)
  rw [← h.tilde_sup a b] at this
  linarith [rk_sup_add_inf A B, h.rk_tilde a, h.rk_tilde b, h.rk_tilde ((On _).sup a b), h.rk_tilde ((On _).inf a b)]

theorem tilde_comap (f : Mat κ ι) (o : On Tᶜ B) : tilde K E (B.comap f) = (tilde K E B).comap f := by
  refine eq_of_le_of_rk_le (map_le_iff.1 (h.tilde_map f ((On _).comap o) ▸ tilde_mono (map_le_iff.2 le_rfl))) ?_
  have := h.rk_tilde (B := map f ⊤ ⊔ B) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
  rw [h.tilde_sup (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) o, h.tilde_map f (On _).top, h.tilde_of_mem (On _).top K.top] at this
  rw [h.rk_tilde ((On _).comap o), rk_comap, rk_comap, exc, this, h.rk_tilde o, exc]

def emb : PartialRankEmbedding (On (L := L) Tᶜ) L := ⟨⟨tilde K E, h.tilde_inf, fun f _ => h.tilde_map f, fun f _ => h.tilde_comap f⟩, h.rk_tilde⟩

@[simp] theorem emb_apply : h.emb B = tilde K E B := rfl

end Eigen

structure Split (K : SubField L) (c : ℝ) (T : Set Site) (E Y : L.Sub Unit) : Prop extends Eigen K c T E where
  on' : On T Y
  disjoint : Disjoint E Y
  le {g : Equiv.Perm Site} : Disjoint T (g '' T) → tilde K E (perm g E) ≤ Y ⊔ perm g E

theorem Split.le' {Y} (h : Split K c T E Y) {g : Equiv.Perm Site} (d : Disjoint T (g '' T)) : tilde K E (perm g E) ≤ perm g Y ⊔ E := by
  simpa [tilde, inf_comm] using (perm g).mono (h.le (g := g⁻¹) (Set.disjoint_left.2 fun _ a ⟨s, b, e⟩ => d.notMem_of_mem_left b ⟨_, a, by simp [← e]⟩))

end GaussianFoundations.Integers.Criterion
end
end

-- Integers/Minimality/LayerSorting.lean
section
namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Finset Filter

theorem eventually_sum_var {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p, 0 ≤ p → p ≤ 1 → ∑ j ∈ range n, binTail p n (j + 1) * (1 - binTail p n (j + 1)) ≤ n * ε := by
  filter_upwards [eventually_sum_min_binTail (ε := ε / 3) (by positivity)] with n k p a b
  have l (q : ℝ) : q * (1 - q) + q ≤ min 1 (2 * q) := le_min (by nlinarith [sq_nonneg (1 - q)]) (by nlinarith [sq_nonneg q])
  have := (sum_le_sum fun j _ => l (binTail p n (j + 1))).trans (k p 1 2 a b zero_le_one zero_le_two)
  rw [sum_add_distrib, sum_binTail] at this
  linarith

variable {L : Lin} [Tensor L] {R T : Set Site} {g : ℕ → Equiv.Perm Site} {X S : L.Sub Unit} {m M : ℝ}

theorem sort_unit {K E V : L.Sub Unit} (c : Copies R T g) (x : On R X) (s : On R S) (k : On T K) (e : On T E) (l : K ≤ E) (hM : 0 ≤ M)
    (h : ∀ n j, m ≤ exc (sorted (fun i => perm (g i) V) n j) S + M * exc X (sorted (fun i => perm (g i) V) n j)) :
    m * (rk E - rk K) ≤ exc V (S ⊔ K) + M * exc (X ⊓ E) V := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, rfl⟩ : ∃ η > 0, ε = (1 + M) * η := ⟨ε / (1 + M), by positivity, by field_simp⟩
  obtain ⟨n, var, pos⟩ := ((eventually_sum_var hη).and (eventually_gt_atTop 0)).exists
  let U (Y : L.Sub Unit) (j) := sorted (fun i => perm (g i) Y) n (j + 1)
  have sum Y Y' : ∑ j ∈ range n, exc (U Y j) (U Y' j) ≤ n * exc Y Y' := (sum_excess_sorted_le₂ ..).trans (by simp)
  have key : ∀ j ∈ range n, m * (rk (U E j) - rk (U K j)) ≤ exc (U V j) (U (S ⊔ K) j) + rk (U K j) * (1 - rk (U K j)) +
      M * (exc (U (X ⊓ E) j) (U V j) + rk (U E j) * (1 - rk (U E j))) := fun j hj => by
    have a : U (S ⊔ K) j = S ⊔ U K j := by
      simpa [U, fun i => On.fixed s (c.fix i)] using sorted_sup_pow (fun i _ => c.indep_shared s k i) (mem_range.1 hj)
    have b : U (X ⊓ E) j = X ⊓ U E j := by
      simpa [U, fun i => On.fixed x (c.fix i)] using sorted_inf_pow (j := n) (fun i _ => c.indep_shared x e i) j.succ_pos
    have a' : exc (S ⊔ U K j) S ≤ rk (U K j) := (excess_sup_le₂ ..).trans (by simp [excess_le_rk₂])
    have b' : exc X (X ⊓ U E j) ≤ 1 - rk (U E j) := (excess_inf_le₂ ..).trans (by simpa [exc] using rk_le_one _)
    have i : m ≤ exc (U V j) (S ⊔ U K j) + rk (U K j) + M * (exc (X ⊓ U E j) (U V j) + (1 - rk (U E j))) := by
      refine (h n (j + 1)).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hM))
      · linarith [excess_triangle₄ (U V j) (S ⊔ U K j) S]
      · linarith [excess_triangle₄ X (X ⊓ U E j) (U V j)]
    have le : rk (U K j) ≤ rk (U E j) := rk_mono (sorted_mono (by simp [l]) _)
    have k0 := rk_nonneg (U K j); have e1 := rk_le_one (U E j)
    have d : 0 ≤ 1 - (rk (U E j) - rk (U K j)) := by linarith
    rw [a, b]
    linarith [mul_le_mul_of_nonneg_right i (sub_nonneg.2 le), mul_nonneg d (exc_nonneg (U V j) (S ⊔ U K j)),
      mul_nonneg hM (mul_nonneg d (exc_nonneg (X ⊓ U E j) (U V j))), mul_nonneg k0 (sub_nonneg.2 e1), mul_nonneg hM (mul_nonneg k0 (sub_nonneg.2 e1))]
  have := sum_le_sum key
  have r {Y} (o : On T Y) j : rk (U Y j) = binTail (rk Y) n (j + 1) := c.rk_sorted o ..
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, r k, r e, sum_binTail] at this
  grw [sum, sum, var _ (rk_nonneg K) (rk_le_one K), var _ (rk_nonneg E) (rk_le_one E)] at this
  exact le_of_mul_le_mul_left (a := (n : ℝ)) (by linarith) (by positivity)

theorem sort_layer {κ : Type} [Finite κ] {K E V : L.Sub κ} {Φ} {A : Set Site} (c : Copies R T g) (p : IsPacking Φ) (φ : On T Φ) (φ' : On Aᶜ Φ)
    (x : On R X) (s : On R S) (k : On (T ∩ A) K) (e : On (T ∩ A) E) (v : On A V) (l : K ≤ E) (hM : 0 ≤ M)
    (h : ∀ n j, m ≤ exc (sorted (fun i => perm (g i) (pack Φ V)) n j) S + M * exc X (sorted (fun i => perm (g i) (pack Φ V)) n j)) :
    m * (rk E - rk K) ≤ exc V (S.pow κ ⊔ K) + M * exc (X.pow κ ⊓ E) V := by
  have := p.nonempty
  have key := sort_unit c x s (Class.pack _ φ (On.mono k Set.inter_subset_left)) (Class.pack _ φ (On.mono e Set.inter_subset_left)) (pack_mono l) hM h
  have ix := On.indep x φ c.disjoint; have is := On.indep s φ c.disjoint; have iv := On.indep_compl v φ'
  have ik := On.indep_compl (On.mono k Set.inter_subset_right) φ'; have ie := On.indep_compl (On.mono e Set.inter_subset_right) φ'
  have a : S ⊔ pack Φ K = pack Φ (S.pow κ ⊔ K) := by
    rw [p.packs.pack_sup (Indep.base (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))) ik.base, p.packs.pack_pow is.symm]; simp
  have b : X ⊓ pack Φ E = pack Φ (X.pow κ ⊓ E) := by rw [p.packs.pack_inf, p.packs.pack_pow ix.symm]; simp
  rw [a, b, p.rk_pack ik, p.rk_pack ie, p.excess_pack_eq_div_card iv (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))), p.excess_pack_eq_div_card (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) iv] at key
  refine (div_le_div_iff_of_pos_right (Nat.cast_pos.2 (Nat.card_pos (α := κ)))).1 ?_
  convert key using 1 <;> ring

end GaussianFoundations.Integers.Minimal
end

-- Integers/FinitenessCriterion/UltrapowerHulls.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Filter Topology
variable {L L' N N' : Lin} [Tensor L] [Tensor L'] [Tensor N] [Tensor N'] {ι : Type} [Finite ι] {c : ℝ}

abbrev Power (L L' : Lin) [Ranked L] [Ranked L'] := Ultra (hyperfilter ℕ) (fun _ => L) L'

variable (Λ : Power L L')

include Λ in
theorem HasComplements.power (h : HasComplements L) : HasComplements L' := fun U ε hε => by
  obtain ⟨U, rfl⟩ := Λ.surjective U
  choose V a b using fun m => h (U m) ε hε
  exact ⟨Λ.lim V, by simpa using le_of_tendsto' (Λ.tendsto_rk _) a, by simpa using le_of_tendsto' (Λ.tendsto_excess₂ ..) b⟩

variable [Λ.Termwise]

def diag : SitedFieldEmbedding L L' := ⟨Λ.diag, Λ.diag_perm⟩

theorem diag_apply (X : L.Sub ι) : diag Λ X = Λ.lim fun _ => X := rfl

theorem exists_termwise (Γ : Power N N') [Γ.Termwise] (σ : SitedFieldEmbedding L N) :
    ∃ τ : SitedFieldEmbedding L' N', ∀ {ι : Type} [Finite ι] (X : ℕ → L.Sub ι), τ (Λ.lim X) = Γ.lim fun m => σ (X m) := by
  obtain ⟨τ, e⟩ := Λ.exists_emb Γ (fun _ => σ.toEmb) id
  refine ⟨⟨τ, fun g X => ?_⟩, fun _ => e trivial⟩
  obtain ⟨X, rfl⟩ := Λ.surjective X
  rw [← Λ.lim_perm g trivial, e trivial, e trivial]; simp

def star (K : SubField L) : SubField L' where
  toClass := Λ.image ⟨fun X => ∀ m, K (X m), fun _ => K.top, fun h k m => K.inf (h m) (k m), fun h m => K.map (h m), fun h m => K.comap (h m)⟩
  perm_mem g _ := fun ⟨X, _, k, e⟩ => ⟨_, trivial, fun m => K.perm_mem g (k m), by simp [e]⟩
  closed ι _ := isClosed_of_closure_subset fun X h => by
    obtain ⟨X, rfl⟩ := Λ.surjective X
    have : Nonempty {U : L.Sub ι // K U} := ⟨⊤, K.top⟩
    obtain ⟨U, u⟩ := exists_diagonal_pos (l := hyperfilter ℕ) (p := fun ε m (U : {U : L.Sub ι // K U}) => dist (X m) U.1 < ε) (fun ε hε => by
      obtain ⟨_, ⟨U, -, k, rfl⟩, d⟩ := Metric.mem_closure_iff.1 h ε hε
      exact ((Λ.tendsto_dist X U).eventually_lt_const d).mono fun m d => ⟨⟨_, k m⟩, d⟩) fun _ l d => d.trans_le l
    exact ⟨_, trivial, fun m => (U m).2, (Λ.lim_eq_iff.2 (Metric.tendsto_nhds.2 (by simpa using u))).symm⟩

variable {K : SubField L}

theorem star_apply {Y : L'.Sub ι} : star Λ K Y ↔ ∃ X : ℕ → L.Sub ι, (∀ m, K (X m)) ∧ Λ.lim X = Y := exists_congr fun _ => and_iff_right trivial

theorem star_lim {X : ℕ → L.Sub ι} (h : ∀ m, K (X m)) : star Λ K (Λ.lim X) := (star_apply Λ).2 ⟨X, h, rfl⟩

theorem preimage_star : (star Λ K).preimage (diag Λ) = K := by
  apply SubField.ext; intro ι _ X
  refine ⟨fun h => K.closed.of_dist fun ε hε => ?_, fun h => star_lim Λ fun _ => h⟩
  obtain ⟨U, k, e⟩ := (star_apply Λ).1 h
  obtain ⟨m, d⟩ := ((Λ.lim_eq_iff.1 e.symm).eventually_lt_const hε).exists
  exact ⟨_, k m, d⟩

variable [Complete L] [Complete L'] (h : Degree K c)
include h

omit [Complete L'] in
theorem Degree.mul_exc_lim_hull_le (X : ℕ → L.Sub ι) {U} (k : star Λ K U) : c * exc (Λ.lim fun m => hull K (X m)) U ≤ exc (Λ.lim X) U := by
  obtain ⟨U, u, rfl⟩ := (star_apply Λ).1 k
  exact le_of_tendsto_of_tendsto' ((Λ.tendsto_excess₂ ..).const_mul c) (Λ.tendsto_excess₂ ..) fun m => h.exc_le _ (u m)

theorem Degree.lim_hull (X : ℕ → L.Sub ι) : Λ.lim (fun m => hull K (X m)) = hull (star Λ K) (Λ.lim X) :=
  le_antisymm (excess_eq_zero₂.1 <| le_antisymm (nonpos_of_mul_nonpos_right ((h.mul_exc_lim_hull_le Λ X (hull_mem ..)).trans (excess_eq_zero₂.2 (le_hull ..)).le) h.pos)
    (exc_nonneg ..)) (hull_le (star_lim Λ fun _ => hull_mem ..) (Λ.lim_mono (.of_forall fun _ => le_hull ..)))

theorem Degree.power : Degree (star Λ K) c := ⟨h.pos, fun X _ k => by
  obtain ⟨X, rfl⟩ := Λ.surjective X; exact h.lim_hull Λ X ▸ h.mul_exc_lim_hull_le Λ X k⟩

omit h in
theorem exists_eigen (co : HasComplements L) (p : K.HasPackings) (a : FiniteDegreeCondition K ⊤) :
    ∃ (c : ℝ) (T : Set Site) (E : ℕ → L.Sub Unit), Degree K c ∧ (∀ m, On T (E m)) ∧ Eigen (star Λ K) c T (Λ.lim E) := by
  obtain ⟨c, E, h, t, t'⟩ := exists_degree co ⟨⟨K.closed, K.perm_mem⟩, p⟩ a
  obtain ⟨T, cT, o⟩ := exists_on_family E
  refine ⟨c, T, E, h, o, h.power Λ, cT, Λ.on_lim trivial (.of_forall o), tendsto_nhds_unique (Λ.tendsto_rk E) (t.mono_left Nat.hyperfilter_le_atTop), ?_⟩
  rw [← h.lim_hull Λ, ← rk_eq_card]
  simpa using tendsto_nhds_unique (Λ.tendsto_rk _) (t'.mono_left Nat.hyperfilter_le_atTop)

end GaussianFoundations.Integers.Criterion
end
end

-- Integers/FinitenessCriterion/InvariantComplement.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Filter Topology Equiv
variable {L L' : Lin} [Tensor L] [Tensor L'] {c t ε : ℝ} {T T' : Set Site} {k : ℕ → Perm Site} {g : Perm Site} {A B C Y : L.Sub Unit}

def common (k : ℕ → Perm Site) (j : ℕ) (C : L.Sub Unit) : L.Sub Unit := (Finset.range j).inf fun i => perm (k i) C

theorem excess_mul_rk_pow_le_excess_common (h : Copies T T' k) (a : On T A) (y : On T Y) (b : On T' B) (j : ℕ) {δ : ℝ} (l : exc (B ⊓ A) C ≤ δ) :
    exc A Y * rk B ^ j ≤ exc (common k j C) Y + j * δ := by
  have i {A : L.Sub Unit} (a : On T A) : Indep A (common k j B) := (Indep.finsetInf fun i _ => (h.indep_shared a b i).symm).symm
  have r : rk (common k j B) = rk B ^ j := by simp [common, rk_finsetInf_indep ((h.indep b b).set_pairwise _)]
  have e (Z) : exc (A ⊓ Z) (Y ⊓ Z) = exc (A ⊓ Z) Y := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order
  rw [← r, ← isProduct_inf.excess_tensor_eq (i a) (i y), e, add_comm]
  refine (excess_triangle₄ _ (common k j C) _).trans (add_le_add_left ?_ _)
  calc _ ≤ exc (common k j (B ⊓ A)) (common k j C) := excess_mono₃ (Finset.le_inf fun i m => by
        rw [Hom.map_inf, On.fixed a (h.fix i), inf_comm]; exact inf_le_inf_right _ (Finset.inf_le m)) le_rfl
    _ ≤ j * exc (B ⊓ A) C := (exc_finsetInf_le_sum₂ ..).trans (by simp only [Emb.excess_hom_eq]; simp)
    _ ≤ _ := by gcongr

theorem two_cases (ht : 0 < t) (l : t < 2 * c) (hε : 0 < ε) : ∃ j : ℕ, ∃ δ > 0, ∀ r a s u : ℝ, c - δ ≤ r → s + a = r + r →
    a * s ^ j ≤ c ^ j + δ + j * δ → u * s ^ j ≤ t ^ j + j * δ → s - r ≤ ε ∨ u ≤ ε := by
  have large {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : ∀ᶠ j : ℕ in atTop, x ^ j < z * (x + y) ^ j :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := x / (x + y)) (by positivity) ((div_lt_one (by positivity)).2 (by linarith))).eventually_lt_const hz).mono
      fun j h => by rwa [div_pow, div_lt_iff₀ (by positivity)] at h
  obtain ⟨γ, hγ, small⟩ := exists_pos_mul_lt (sub_pos.2 l) 4
  have hc : 0 < c := by linarith
  obtain ⟨j, j1, j2⟩ := ((large hc (half_pos hε) hγ).and (large ht hγ hε)).exists
  have e1 : ∀ᶠ δ in 𝓝 0, c ^ j + δ + j * δ < γ * (c + ε / 2) ^ j := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  have e2 : ∀ᶠ δ in 𝓝 0, t ^ j + j * δ < ε * (t + γ) ^ j := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  obtain ⟨δ, hδ, ⟨d1, d2⟩, d3, d4⟩ := ((e1.and e2).and ((eventually_lt_nhds hγ).and (eventually_lt_nhds (half_pos hε)))).exists_gt
  refine ⟨j, δ, hδ, fun r a s u hr e h1 h2 => ?_⟩
  by_contra! ⟨hs, hu⟩
  have : a < γ := lt_of_not_ge fun _ => (h1.trans_lt d1).not_ge (by gcongr <;> linarith)
  exact (h2.trans_lt d2).not_ge (by gcongr <;> linarith)

theorem near_eigen (h : Copies T (g '' T) k) (ht : 0 < t) (l : t < 2 * c) (hε : 0 < ε) : ∃ j : ℕ, ∃ δ > 0,
    ∀ {L : Lin} [Tensor L] (E E' Y D : L.Sub Unit), On T E → On T E' → On T Y → c - δ ≤ rk E → rk E' = rk E →
      perm g E ⊓ E ≤ D → exc (perm g E' ⊓ E') D ≤ δ → rk (common k j D) ≤ c ^ j + δ → exc (common k j (D ⊔ perm g E)) Y ≤ t ^ j →
        exc E' (E ⊔ Y) ≤ ε := by
  obtain ⟨j, δ, hδ, H⟩ := two_cases ht l hε
  refine ⟨j, δ, hδ, fun E E' Y D o o' y r r' d d' a b => ?_⟩
  have s := On.image ((On T).sup o' o) g
  have e {A} (a : On T A) : perm g (E' ⊔ E) ⊓ A = perm g E' ⊓ A ⊔ perm g E ⊓ A := by
    rw [Hom.map_sup, (On.indep (On.image o' g) a h.disjoint.symm).sup_inf (On.indep (On.image o g) a h.disjoint.symm)]
  have h1 := excess_mul_rk_pow_le_excess_common h ((On T).inf o' o) (On T).bot s j (C := D) <| le_trans
    (by rw [e ((On T).inf o' o)]; exact excess_mono₃ (by order) (by order)) ((excess_sup_right_le _ _ D).trans d')
  have h2 := excess_mul_rk_pow_le_excess_common h o' y s j (C := D ⊔ perm g E) <| le_trans
    (by rw [e o']; exact excess_mono₃ (by order) le_rfl) ((excess_sup_right_le _ _ (perm g E)).trans d')
  simp only [Emb.rk_eq, excess_bot₂] at h1 h2
  obtain z | z := H _ _ _ (exc E' Y) r (r' ▸ rk_sup_add_inf E' E) (by linarith) (by linarith)
  exacts [(excess_mono₃ le_rfl le_sup_left).trans z, (excess_mono₃ le_rfl le_sup_right).trans z]

variable [Complete L] {K : SubField L}

theorem exists_dense (h : Copies T T' k) (cT : (T ∪ T').Countable) (o : On (T ∪ T') C) (ht : 0 ≤ t) :
    ∃ Y, On T Y ∧ t * rk Y ≤ rk (C ⊓ Y) ∧ ∀ j, exc (common k j C) Y ≤ t ^ j := by
  obtain ⟨Y, y, m, top⟩ := exists_best (fun X => On T'ᶜ X) (fun X => rk (C ⊓ X) - t * rk X) 1 (On _).top (On.closed _ _)
    (fun a b => ⟨(On _).sup a b, (On _).inf a b⟩) (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)) (fun X => by nlinarith [rk_le_one (C ⊓ X), rk_nonneg X]) fun X Y => by
      have := Super.excess_submodular₃ X Y C
      simp only [excess_eq_rank_sub_rank_inf₂, inf_comm _ C] at this
      linear_combination this + (t - 1) * rk_sup_add_inf X Y
  have y' : On (T ∪ T') Y := (on_iff cT).2 fun g f => by
    refine eq_of_le_of_rk_le (top _ ?_ ?_) (by simp)
    · simpa only [g.image_compl, Site.image_of_fix fun s h => f s (.inr h)] using On.image y g
    · rw [← (perm g).rk_eq (C ⊓ Y), Hom.map_inf, On.fixed o f, Emb.rk_eq]
  replace y' : On T Y := On.mono (On.inter y y') fun _ h => h.2.resolve_right h.1
  refine ⟨Y, y', by simpa using m ⊥ (On _).bot, fun j => ?_⟩
  have step X (x : On T'ᶜ X) : exc (C ⊓ X) Y ≤ t * exc X Y := by
    refine (excess_mono₃ (inf_le_inf_left C (le_sup_left (b := Y))) le_rfl).trans ?_
    rw [excess_eq_rank_sub_rank_inf₂, exc, show C ⊓ (X ⊔ Y) ⊓ Y = C ⊓ Y by order]; linarith [m _ ((On _).sup x y)]
  induction j with
  | zero => exact (excess_le_rk₂ ..).trans (by simpa using rk_le_one _)
  | succ j i =>
    have x : On (k j '' T')ᶜ (common k j C) := (On _).finsetInf fun i l => On.compl (On.copy o (h.fix i))
      (Set.disjoint_union_right.2 ⟨(h.shared j).symm, h.pairwise (Finset.mem_range.1 l).ne'⟩)
    have := step (perm (k j)⁻¹ (common k j C)) ((on_image_perm (g := k j)).1 (by rwa [perm_perm_inv, Equiv.image_compl]))
    rw [← (perm (k j)).excess_hom_eq, ← (perm (k j)).excess_hom_eq _ Y, Hom.map_inf, perm_perm_inv, On.fixed y' (h.fix j)] at this
    rw [common, Finset.range_add_one, Finset.inf_insert, pow_succ']; exact this.trans (by gcongr)

theorem exists_near_split (deg : Degree K c) (b : SeparabilityCondition K ⊤) (cT : T.Countable) (h : Copies T (g '' T) k) (hε : 0 < ε) : ∃ j : ℕ, ∃ δ > 0,
    ∀ E, On T E → c - δ ≤ rk E → rk (common k j (tilde K E (perm g E))) ≤ c ^ j + δ →
      ∃ Y, On T Y ∧ 2 * c * rk Y ≤ rk ((tilde K E (perm g E) ⊔ perm g E) ⊓ Y) + ε ∧ rk (hull K E) ≤ rk (E ⊔ Y) + ε := by
  have hc := deg.pos
  obtain ⟨t, ht, l⟩ := exists_between (show max 0 (2 * c - ε) < 2 * c by simp [hc, hε])
  rw [max_lt_iff] at ht
  obtain ⟨ε', hε', small⟩ := exists_pos_mul_lt (mul_pos hc hε) (1 + c)
  obtain ⟨η, hη, b⟩ := b ε' hε'
  obtain ⟨j, δ, hδ, H⟩ := near_eigen h ht.1 l hη
  refine ⟨j, δ, hδ, fun E o r a => ?_⟩
  have d : perm g E ⊓ E ≤ tilde K E (perm g E) := by simpa using le_tilde (K := K) (E := E) (B := perm g E)
  obtain ⟨Y, oY, dense, thin⟩ := exists_dense h (cT.union (cT.image g)) ((On _).sup (on_tilde (K := K) o (On.image o g)) (On.inr (On.image o g))) ht.1.le
  have mem := tilde_mem (K := K) (E := E) (B := perm g E)
  generalize tilde K E (perm g E) = D at *
  obtain ⟨U, u, u1, u2⟩ := b D Y E (E ⊔ Y) mem trivial trivial trivial δ hδ fun Ω _ x P y s pD pY pE _ near => by
    have p g {Z : L.Sub Unit} z := (s g (Z := Z) z).1
    have e g {Z : L.Sub Unit} z := (s g (Z := Z) z).2
    have on {Z : L.Sub Unit} (z : P Z) (o : On T Z) : On T (y Z) := (on_iff cT).2 fun g f => by rw [← e g z, On.fixed o f]
    have pc {Z} (z : P Z) : P (common k j Z) := P.finsetInf fun _ _ => p _ z
    have ec {Z} (z : P Z) : common k j (y Z) = y (common k j Z) := by simp only [common, y.map_finsetInf fun _ _ => p _ z, e _ z]
    have i : x (perm g E ⊓ E) = perm g (x E) ⊓ x E := eq_of_le_of_rk_le (x.map_perm g E ▸ x.inf_le ..) <| by
      simp [(On.indep (On.image o g) o h.disjoint.symm).rk_inf, (On.indep (On.image (x.on o) g) (x.on o) h.disjoint.symm).rk_inf]
    have pC := P.sup pD (p g pE)
    rw [y.map_sup pE pY]
    refine H _ _ _ (y D) (on pE o) (x.on o) (on pY oY) (by rwa [y.rk_eq pE]) (by simp [y.rk_eq pE]) ?_ ?_ ?_ ?_
    · rw [← e g pE, ← y.map_inf (p g pE) pE]; exact y.mono (P.inf (p g pE) pE) pD d
    · exact i ▸ (excess_mono₃ (x.mono d) le_rfl).trans ((excess_le_dist₂ ..).trans near)
    · rwa [ec pD, y.rk_eq (pc pD)]
    · rw [← e g pE, ← y.map_sup pD (p g pE), ec pC, y.exc_apply_apply (pc pC) pY]; exact thin j
  exact ⟨Y, oY, by nlinarith [rk_le_one Y, rk_nonneg Y], by nlinarith [deg.exc_le E u, rk_le_rk_add_excess (hull K E) U]⟩

theorem exists_split [Complete L'] (Λ : Power L L') [Λ.Termwise] (deg : Degree K c) (b : SeparabilityCondition K ⊤) {E : ℕ → L.Sub Unit}
    (o : ∀ m, On T (E m)) (h : Eigen (star Λ K) c T (Λ.lim E)) : ∃ Y, Split (star Λ K) c T (Λ.lim E) Y := by
  have cT := h.countable
  obtain ⟨g, d⟩ := Site.exists_disjoint cT cT
  obtain ⟨k, hk, -⟩ := exists_copies ℕ cT (cT.image g) cT d
  have eD : Λ.lim (fun m => tilde K (E m) (perm g (E m))) = tilde (star Λ K) (Λ.lim E) (perm g (Λ.lim E)) := by simp [tilde, deg.lim_hull Λ]
  have o2 := On.image h.on g
  obtain ⟨Y, y⟩ := exists_diagonal_pos (l := hyperfilter ℕ) (p := fun ε m Y => On T Y ∧
      2 * c * rk Y ≤ rk ((tilde K (E m) (perm g (E m)) ⊔ perm g (E m)) ⊓ Y) + ε ∧ rk (hull K (E m)) ≤ rk (E m ⊔ Y) + ε) (fun ε hε => by
    obtain ⟨j, δ, hδ, H⟩ := exists_near_split deg b cT hk hε
    have : rk (Λ.lim fun m => common k j (tilde K (E m) (perm g (E m)))) = c ^ j := by
      have p i (_ : i ∈ Finset.range j) := On.compl (On.image o2 (k i)) (hk.shared i)
      have := h.emb.rk_eq ((On _).finsetInf p)
      rw [h.emb.map_finsetInf p, rk_finsetInf_indep ((hk.indep o2 o2).set_pairwise _)] at this
      simp only [common, Λ.lim_finsetInf fun _ _ => trivial, Λ.lim_perm _ trivial, eD]
      simpa [perm_tilde, On.fixed h.on (hk.fix _), h.rk_eq] using this
    filter_upwards [(Λ.tendsto_rk E).eventually_const_le ((sub_lt_self c hδ).trans_eq h.rk_eq.symm),
      (Λ.tendsto_rk _).eventually_le_const (this.trans_lt (lt_add_of_pos_right _ hδ))] with m using H _ (o m))
    fun _ l h => ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩
  have oY := Λ.on_lim trivial ((y 1 one_pos).mono fun _ h => h.1)
  have h1 := le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto ((Λ.tendsto_rk Y).const_mul (2 * c)) ((Λ.tendsto_rk _).add_const ε)
    ((y ε hε).mono fun _ h => h.2.1)
  have h2 := le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto (Λ.tendsto_rk fun m => hull K (E m)) ((Λ.tendsto_rk _).add_const ε)
    ((y ε hε).mono fun _ h => h.2.2)
  simp [eD, deg.lim_hull Λ, h.hull_eq] at h1 h2
  clear y eD; generalize Λ.lim Y = Y, Λ.lim E = E, star Λ K = K at *
  have rD := h.rk_tilde (On.compl o2 d)
  have lD := rk_mono (le_inf (le_tilde (K := K) (E := E) (B := perm g E)) inf_le_left)
  set D := tilde K E (perm g E)
  have key : exc D (Y ⊔ perm g E) + c * rk (E ⊓ Y) ≤ 0 := by
    have e1 := rk_sup_add_inf D (perm g E)
    have e2 := rk_sup_add_inf E Y
    rw [exc, (On.indep oY o2 d).rk_sup, show D ⊔ (Y ⊔ perm g E) = D ⊔ perm g E ⊔ Y by order]
    simp only [pow_unit, (On.indep o2 h.on d.symm).rk_inf, Emb.rk_eq, h.rk_eq] at rD lD e1 e2 ⊢
    linear_combination rk_sup_add_inf (D ⊔ perm g E) Y + e1 + c * e2 + rD + lD + h1 + mul_le_mul_of_nonneg_left h2 h.pos.le
  have := exc_nonneg D (Y ⊔ perm g E); have := rk_nonneg (E ⊓ Y); have := h.pos
  refine ⟨Y, h, oY, disjoint_iff.2 (rk_eq_zero.1 (by nlinarith)), fun {g'} d' => ?_⟩
  obtain ⟨p, f, e⟩ := Site.exists_glue₂ cT (cT.image g) 1 (g' * g⁻¹) d (by simpa [Set.image_image] using d')
  have e : perm p (perm g E) = perm g' E := perm_mul p g E ▸ On.congr h.on fun s m => by simpa using e _ ⟨s, m, rfl⟩
  simpa [D, perm_tilde, e, On.fixed h.on f, On.fixed oY f] using (perm p).mono (excess_eq_zero₂.1 (show exc D (Y ⊔ perm g E) = 0 by nlinarith))

end GaussianFoundations.Integers.Criterion
end
end

-- Cube/InfinitelyManySites/DegreeLimits.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ]

theorem inf_eq_ker {L : Lin} (X Y : L.Sub ι) : X ⊓ Y = (X.prod Y ⊓ ker (.fst - .snd)).map .fst := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; refine ⟨fun h => ⟨Sum.elim x x, by simpa using h, by simp⟩, ?_⟩
  rintro ⟨y, h, rfl⟩; simp [sub_eq_zero] at h ⊢; grind

theorem comap_eq_ker {L : Lin} (f : Mat ι κ) (X : L.Sub κ) :
    X.comap f = ((⊤ : L.Sub ι).prod X ⊓ ker (f.comp .fst - .snd)).map .fst := by
  apply GaussianFoundations.Lin.Sub.ext; intro x; refine ⟨fun h => ⟨Sum.elim x (f.app x), by simpa using h, by simp⟩, ?_⟩
  rintro ⟨y, h, rfl⟩; simp [sub_eq_zero] at h ⊢; grind

structure PreDegrees (𝒟 : Divisors) (L : Lin) [Ranked L] where
  degree : 𝒟.group → ℝ
  Def : Class L
  ht {ι : Type} [Finite ι] : L.Sub ι → ℝ
  vol {ι : Type} [Finite ι] (D : ι → 𝒟.group) (X : L.Sub ι) : ℝ
  ht_nonneg {ι : Type} [Finite ι] {X : L.Sub ι} : Def X → 0 ≤ ht X
  ht_top {ι : Type} [Finite ι] : ht (⊤ : L.Sub ι) = 0
  ht_prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} : Def X → Def Y → ht (X.prod Y) = ht X + ht Y
  lipschitz {ι : Type} [Finite ι] {D E} {X Y : L.Sub ι} : (∀ i, D i ≤ E ∧ -D i ≤ E) → 0 ≤ E → Def X → Def Y →
    dist (vol D X) (vol D Y) ≤ degree E * dist X Y
  vol_bot {ι : Type} [Finite ι] (D) : vol D (⊥ : L.Sub ι) = 0
  vol_zero {ι : Type} [Finite ι] (X : L.Sub ι) : vol (fun _ => 0) X = 0
  vol_add {ι : Type} [Finite ι] (D E) {X : L.Sub ι} : Def X → vol (fun i => D i + E) X = vol D X + rk X * degree E
  vol_prod {ι κ : Type} [Finite ι] [Finite κ] (D E) {X : L.Sub ι} {Y : L.Sub κ} : Def X → Def Y →
    vol (Sum.elim D E) (X.prod Y) = vol D X + vol E Y
  vol_diagonal (D E : 𝒟.group) :
    vol (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = degree (D ⊓ E)
  exact {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E} {X : L.Sub ι} : f.Integral D E → Def X →
    vol D X - ht X ≤ (vol D (X ⊓ ker f) - ht (X ⊓ ker f)) + (vol E (X.map f) - ht (X.map f))

variable {𝒟 : Divisors}

theorem integral_zero (f : Mat ι κ) : f.Integral (fun _ => (0 : 𝒟.group)) fun _ => 0 := fun k x h => by
  simp [show x = 0 from funext fun i => h i le_rfl]

theorem PreDegrees.ht_le {L : Lin} [Ranked L] (p : PreDegrees 𝒟 L) {X : L.Sub ι} (d : p.Def X) (f : Mat ι κ) :
    p.ht (X ⊓ ker f) ≤ p.ht X ∧ p.ht (X.map f) ≤ p.ht X := by
  have := p.exact (integral_zero f) d
  simp only [p.vol_zero] at this
  constructor <;> linarith [p.ht_nonneg (X := X ⊓ ker f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), p.ht_nonneg (X := X.map f) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]

namespace InfiniteSiteLimit
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {p : ∀ i, PreDegrees 𝒟 (L i)}
  {X : ∀ i, (L i).Sub ι}

variable (𝒰 p) in
def Tame (X : ∀ i, (L i).Sub ι) : Prop := (∀ i, (p i).Def (X i)) ∧ ∀ ε > 0, ∃ (Z : ∀ i, (L i).Sub ι) (C : ℝ),
  (∀ i, (p i).Def (Z i)) ∧ ∀ᶠ i in 𝒰, dist (X i) (Z i) ≤ ε ∧ (p i).ht (Z i) ≤ C

theorem Tame.of_le {C : ℝ} (d : ∀ i, (p i).Def (X i)) (h : ∀ᶠ i in 𝒰, (p i).ht (X i) ≤ C) : Tame 𝒰 p X :=
  ⟨d, fun ε e => ⟨X, C, d, by simpa [e.le]⟩⟩

theorem Tame.top : Tame 𝒰 p fun _ => (⊤ : Lin.Sub _ ι) := .of_le (C := 0) (by simp) (by simp [PreDegrees.ht_top])

theorem Tame.map (h : Tame 𝒰 p X) (f : Mat ι κ) : Tame 𝒰 p fun i => (X i).map f :=
  ⟨fun i => Class.map _ (h.1 i), fun ε e => let ⟨Z, C, d, h⟩ := h.2 ε e; ⟨fun i => (Z i).map f, C,
    fun i => Class.map _ (d i), h.mono fun i h => ⟨(dist_map_le ..).trans h.1, ((p i).ht_le (d i) f).2.trans h.2⟩⟩⟩

theorem Tame.ker (h : Tame 𝒰 p X) (f : Mat ι κ) : Tame 𝒰 p fun i => X i ⊓ ker f :=
  ⟨fun i => by have := h.1 i; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), fun ε e => let ⟨Z, C, d, h⟩ := h.2 ε e; ⟨fun i => Z i ⊓ .ker f, C,
    fun i => by have := d i; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))),
    h.mono fun i h => ⟨(dist_inf_inf ..).trans (by simpa using h.1), ((p i).ht_le (d i) f).1.trans h.2⟩⟩⟩

theorem Tame.prod {Y : ∀ i, (L i).Sub κ} (h : Tame 𝒰 p X) (h' : Tame 𝒰 p Y) : Tame 𝒰 p fun i => (X i).prod (Y i) := by
  refine ⟨fun i => Class.prod _ (h.1 i) (h'.1 i), fun ε e => ?_⟩
  obtain ⟨Z, C, d, h⟩ := h.2 _ (half_pos e)
  obtain ⟨Z', C', d', h'⟩ := h'.2 _ (half_pos e)
  refine ⟨fun i => (Z i).prod (Z' i), C + C', fun i => Class.prod _ (d i) (d' i), ?_⟩
  filter_upwards [h, h'] with i h h'
  exact ⟨(dist_inf_inf ..).trans ((add_le_add (dist_comap_le ..) (dist_comap_le ..)).trans (by linarith)),
    by rw [(p i).ht_prod (d i) (d' i)]; linarith⟩

theorem Tame.comap (h : Tame 𝒰 p X) (f : Mat κ ι) : Tame 𝒰 p fun i => (X i).comap f := by
  have := (((Tame.top (ι := κ)).prod h).ker (f.comp .fst - .snd)).map .fst
  rwa [← funext fun i => comap_eq_ker f (X i)] at this

variable (𝒰 p) in
def tame : Families L where
  Mem X := Tame 𝒰 p X
  top := .top
  map h := h.map _
  inf h h' := by simpa only [← inf_eq_ker] using ((h.prod h').ker (.fst - .snd)).map .fst
  comap h := h.comap _

theorem closed_tame : (tame 𝒰 p).Closed 𝒰 := fun X k h a => ⟨fun i => (h _).1 i, fun ε e => by
  obtain ⟨n, hn⟩ := a _ (half_pos e)
  obtain ⟨Z, C, d, h⟩ := (h n).2 _ (half_pos e)
  exact ⟨Z, C, d, (hn.and h).mono fun i h => ⟨by linarith [dist_triangle (X (k i) i) (X n i) (Z i)], h.2.2⟩⟩⟩

variable {K : Lin} [Ranked K] (Λ : UltraOn 𝒰 (tame 𝒰 p) K)

def volume (D : ι → 𝒟.group) (Y : K.Sub ι) : ℝ := limUnder (𝒰 : Filter I) fun i => (p i).vol D ((Λ.surjective Y).choose i)

def reps : Set (K.Sub ι × ℝ) := {y | ∃ X, tame 𝒰 p X ∧ Λ.lim X = y.1 ∧ ∀ᶠ i in 𝒰, (p i).ht (X i) ≤ y.2}

def HtLe (Y : K.Sub ι) (c : ℝ) : Prop := (Y, c) ∈ closure (reps Λ)

variable {Λ} {Y : K.Sub ι} {c : ℝ}

theorem HtLe.of_tendsto (t : tame 𝒰 p X) {b : I → ℝ} (l : ∀ᶠ i in 𝒰, (p i).ht (X i) ≤ b i) (h : Tendsto b 𝒰 (𝓝 c)) :
    HtLe Λ (Λ.lim X) c :=
  map_mem_closure (f := fun c => (Λ.lim X, c)) (s := Set.Ioi c) (t := reps Λ) (by fun_prop) (by simp) fun d hd =>
    ⟨X, t, rfl, (l.and (h.eventually_le_const hd)).mono fun _ h => h.1.trans h.2⟩

theorem HtLe.nonneg (h : HtLe Λ Y c) : 0 ≤ c :=
  closure_minimal (s := reps Λ) (t := {y : K.Sub ι × ℝ | 0 ≤ y.2})
    (fun _ ⟨_, t, _, h⟩ => let ⟨i, h⟩ := h.exists; ((p i).ht_nonneg (t.1 i)).trans h)
    (isClosed_le continuous_const continuous_snd) h

theorem HtLe.top : HtLe Λ (⊤ : K.Sub ι) 0 := subset_closure ⟨_, Tame.top, Λ.lim_top, by simp [PreDegrees.ht_top]⟩

theorem HtLe.mono {d : ℝ} (h : HtLe Λ Y c) (l : c ≤ d) : HtLe Λ Y d := by
  simpa [HtLe] using map_mem_closure (f := fun y : K.Sub ι × ℝ => (y.1, y.2 + (d - c))) (t := reps Λ) (by fun_prop) h
    fun y ⟨X, t, e, h⟩ => ⟨X, t, e, h.mono fun i h => by dsimp; linarith⟩

theorem HtLe.prod {Z : K.Sub κ} {d : ℝ} (h : HtLe Λ Y c) (h' : HtLe Λ Z d) : HtLe Λ (Y.prod Z) (c + d) := by
  refine map_mem_closure₂ (f := fun (y : K.Sub ι × ℝ) (z : K.Sub κ × ℝ) => (y.1.prod z.1, y.2 + z.2))
    (x := (Y, c)) (y := (Z, d)) (s := reps Λ) (t := reps Λ) (u := reps Λ) ?_ h h' ?_
  · exact (((continuous_comap _).comp continuous_fst.fst).inf ((continuous_comap _).comp continuous_snd.fst)).prodMk
      (continuous_fst.snd.add continuous_snd.snd)
  rintro ⟨y, c⟩ ⟨X, t, e : _ = y, h⟩ ⟨z, d⟩ ⟨X', t', e' : _ = z, h'⟩
  exact ⟨fun i => (X i).prod (X' i), Tame.prod t t', by rw [Λ.lim_prod t t', e, e'],
    (h.and h').mono fun i h => ((p i).ht_prod (t.1 i) (t'.1 i)).trans_le (add_le_add h.1 h.2)⟩

theorem HtLe.le (h : HtLe Λ Y c) : sInf {c | HtLe Λ Y c} ≤ c := csInf_le ⟨0, fun _ => HtLe.nonneg⟩ h

theorem HtLe.least (h : ∃ c, HtLe Λ Y c) : HtLe Λ Y (sInf {c | HtLe Λ Y c}) :=
  IsClosed.csInf_mem (s := {c | HtLe Λ Y c}) (isClosed_closure.preimage (Continuous.prodMk_right Y)) h ⟨0, fun _ => HtLe.nonneg⟩

variable (hp : ∀ D, ∀ᶠ i in 𝒰, (p i).degree D = 𝒟.degree D)
include hp

theorem exists_lipschitz (D : ι → 𝒟.group) : ∃ C, ∀ᶠ i in 𝒰, ∀ X Y, (p i).Def X → (p i).Def Y →
    dist ((p i).vol D X) ((p i).vol D Y) ≤ C * dist X Y := by
  obtain ⟨E, hE⟩ := Finite.exists_le fun i => D i ⊔ -D i
  exact ⟨_, (hp (E ⊔ 0)).mono fun i e _ _ =>
    e ▸ (p i).lipschitz (fun i => sup_le_iff.1 ((hE i).trans le_sup_left)) le_sup_right⟩

variable (Λ) in
theorem tendsto_volume (D : ι → 𝒟.group) (t : tame 𝒰 p X) :
    Tendsto (fun i => (p i).vol D (X i)) 𝒰 (𝓝 (volume Λ D (Λ.lim X))) := by
  obtain ⟨C, hC⟩ := exists_lipschitz hp D
  obtain ⟨t', e⟩ := (Λ.surjective (Λ.lim X)).choose_spec
  unfold volume; generalize (Λ.surjective (Λ.lim X)).choose = Z at *
  refine (tendsto_nhds_limUnder ?_).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hC.mono fun i h => h _ _ (t'.1 i) (t.1 i)) (by simpa using ((Λ.lim_eq_iff t' t).1 e).const_mul C))
  obtain ⟨B, hB⟩ := ((Λ.tendsto_dist t' (Families.bot _)).const_mul C).isBoundedUnder_le
  refine ((isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' (𝒰.map fun i => (p i).vol D (Z i)) ?_).imp fun _ h => h.2
  exact (hC.and hB).mono fun i h => by simpa [PreDegrees.vol_bot] using (h.1 _ ⊥ (t'.1 i) (by simp)).trans h.2

variable (Λ) in
theorem continuous_volume (D : ι → 𝒟.group) : Continuous (volume Λ D) := by
  obtain ⟨C, hC⟩ := exists_lipschitz hp D
  refine (LipschitzWith.of_dist_le' (K := C) fun Y Y' => ?_).continuous
  obtain ⟨X, t, rfl⟩ := Λ.surjective Y; obtain ⟨X', t', rfl⟩ := Λ.surjective Y'
  exact le_of_tendsto_of_tendsto ((tendsto_volume Λ hp D t).dist (tendsto_volume Λ hp D t'))
    ((Λ.tendsto_dist t t').const_mul C) (hC.mono fun i h => h _ _ (t.1 i) (t'.1 i))

theorem volume_zero (Y : K.Sub ι) : volume Λ (fun _ => 0) Y = 0 := by
  obtain ⟨X, t, rfl⟩ := Λ.surjective Y
  simpa [PreDegrees.vol_zero, eq_comm] using tendsto_volume Λ hp (fun _ => 0) t

theorem HtLe.exact (h : HtLe Λ Y c) {f : Mat ι κ} {D E} (hf : f.Integral D E) : ∃ a, HtLe Λ (Y ⊓ ker f) a ∧
    HtLe Λ (Y.map f) (c + volume Λ D (Y ⊓ ker f) + volume Λ E (Y.map f) - volume Λ D Y - a) := by
  let T (y : K.Sub ι × ℝ) := y.2 + volume Λ D (y.1 ⊓ ker f) + volume Λ E (y.1.map f) - volume Λ D y.1
  have cT : Continuous T := by have := continuous_volume Λ hp D; have := continuous_volume Λ hp E; (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; fun_prop)
  have key : ∀ y ∈ reps Λ, ∃ a, HtLe Λ (y.1 ⊓ ker f) a ∧ HtLe Λ (y.1.map f) (T y - a) := by
    rintro ⟨_, c⟩ ⟨X, t, rfl, h⟩
    have tk : tame 𝒰 p fun i => X i ⊓ ker f := Tame.ker t f
    have tm : tame 𝒰 p fun i => (X i).map f := Tame.map t f
    have e : Λ.lim X ⊓ ker f = Λ.lim fun i => X i ⊓ ker f := by
      rw [Λ.lim_inf t (by (repeat' with_reducible (first | assumption | exact Families.top _ | exact Families.bot _ | apply Families.inf | apply Families.sup | apply Families.map | apply Families.comap | apply Families.prod | apply Families.reindex | apply Families.left | apply Families.right | apply Families.pow | apply Families.tens | (apply Families.pi; intro) | (apply Families.sigma; intro) | (apply Families.inter; intro) | (apply Families.finsetInf; intro _ _) | (apply Families.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), Λ.lim_comap _ (Families.bot _), Λ.lim_bot]
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := 0) (b := c)).ultrafilter_le_nhds' (𝒰.map fun i => (p i).ht (X i ⊓ ker f))
      (h.mono fun i h => ⟨(p i).ht_nonneg (tk.1 i), ((p i).ht_le (t.1 i) f).1.trans h⟩)
    simp only [T, e, ← Λ.lim_map f t]
    exact ⟨a, .of_tendsto tk (.of_forall fun _ => le_rfl) ha, .of_tendsto tm
      (h.mono fun i h => by linarith [(p i).exact hf (t.1 i)])
      (((((tendsto_volume Λ hp D tk).const_add c).add (tendsto_volume Λ hp E tm)).sub (tendsto_volume Λ hp D t)).sub ha)⟩
  obtain ⟨y, hy, t⟩ := mem_closure_iff_seq_limit.1 h
  choose a ha hb using fun n => key _ (hy n)
  obtain ⟨B, hB⟩ := ((cT.tendsto _).comp t).bddAbove_range
  obtain ⟨b, -, φ, hφ, tb⟩ := (isCompact_Icc (a := 0) (b := B)).tendsto_subseq (x := a)
    fun n => ⟨(ha n).nonneg, (sub_nonneg.1 (hb n).nonneg).trans (hB ⟨n, rfl⟩)⟩
  have t := (t.comp hφ.tendsto_atTop).prodMk_nhds tb
  exact ⟨b, IsClosed.mem_of_tendsto (s := {z : (K.Sub ι × ℝ) × ℝ | HtLe Λ (z.1.1 ⊓ ker f) z.2 ∧ HtLe Λ (z.1.1.map f) (T z.1 - z.2)})
    (.and (isClosed_closure.preimage (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; fun_prop))) (isClosed_closure.preimage (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_map; fun_prop)))) t
    (.of_forall fun n => ⟨ha _, hb _⟩)⟩

theorem HtLe.split (h : HtLe Λ Y c) (f : Mat ι κ) : ∃ a, HtLe Λ (Y ⊓ ker f) a ∧ HtLe Λ (Y.map f) (c - a) := by
  simpa [volume_zero hp] using h.exact hp (integral_zero f)

theorem HtLe.map (h : HtLe Λ Y c) (f : Mat ι κ) : HtLe Λ (Y.map f) c :=
  let ⟨_, a, b⟩ := h.split hp f; b.mono (by linarith [a.nonneg])

theorem HtLe.ker (h : HtLe Λ Y c) (f : Mat ι κ) : HtLe Λ (Y ⊓ ker f) c :=
  let ⟨_, a, b⟩ := h.split hp f; a.mono (by linarith [b.nonneg])

variable (Λ) in
abbrev degrees : Degrees K where
  divisors := 𝒟
  Bdl := ⟨fun Y => ∃ c, HtLe Λ Y c, ⟨_, .top⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => by rw [inf_eq_ker]; exact ⟨_, ((h.prod h').ker hp _).map hp _⟩,
    fun ⟨_, h⟩ => ⟨_, h.map hp _⟩,
    fun ⟨_, h⟩ => by rw [comap_eq_ker]; exact ⟨_, ((HtLe.top.prod h).ker hp _).map hp _⟩⟩
  ht Y := sInf {c | HtLe Λ Y c}
  vol := volume Λ
  dense Y := Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨X, t, rfl⟩ := Λ.surjective Y
    obtain ⟨Z, C, d, h⟩ := t.2 _ (half_pos e)
    rw [eventually_and] at h
    exact ⟨Λ.lim Z, ⟨C, subset_closure ⟨Z, Tame.of_le d h.2, rfl, h.2⟩⟩,
      (le_of_tendsto (Λ.tendsto_dist t (Tame.of_le d h.2)) h.1).trans_lt (half_lt_self e)⟩
  closed {ι} _ c := by
    convert (isClosed_closure (s := reps Λ (ι := ι))).preimage (Continuous.prodMk_left c) using 1
    exact Set.ext fun Y => ⟨fun h => (HtLe.least h.1).mono h.2, fun h => ⟨⟨c, h⟩, HtLe.le h⟩⟩
  ht_nonneg h := (HtLe.least h).nonneg
  ht_top := HtLe.top.le.antisymm (HtLe.least ⟨_, .top⟩).nonneg
  ht_prod {ι κ _ _ Y Z} h h' := by
    have b := (HtLe.least h).prod (HtLe.least h')
    obtain ⟨a, k, m⟩ := (HtLe.least ⟨_, b⟩).split hp .fst
    have k := k.map hp .snd
    rw [show map .fst (Y.prod Z) = Y from Lin.Sub.ext fun x =>
      ⟨by rintro ⟨y, h, rfl⟩; exact h.1, fun h => ⟨Sum.elim x 0, by simpa using h, by simp⟩⟩] at m
    rw [show map .snd (Y.prod Z ⊓ ker .fst) = Z from Lin.Sub.ext fun x =>
      ⟨by rintro ⟨y, h, rfl⟩; exact h.1.2, fun h => ⟨Sum.elim 0 x, by simpa [funext_iff] using h, by simp⟩⟩] at k
    linarith [b.le, k.le, m.le]
  continuous_vol := continuous_volume Λ hp
  vol_zero := volume_zero hp
  vol_bot D := by simpa [PreDegrees.vol_bot, eq_comm] using tendsto_volume Λ hp D (Families.bot _)
  vol_add D E Y := by
    obtain ⟨X, t, rfl⟩ := Λ.surjective Y
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_volume Λ hp _ t) ((tendsto_volume Λ hp D t).add
      ((Λ.tendsto_rk t).mul_const _)) ((hp E).mono fun i e => e ▸ (p i).vol_add D E (t.1 i))
  vol_prod D E Y Y' := by
    obtain ⟨X, t, rfl⟩ := Λ.surjective Y; obtain ⟨X', t', rfl⟩ := Λ.surjective Y'
    rw [← Λ.lim_prod t t']
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_volume Λ hp _ (Tame.prod t t')) ((tendsto_volume Λ hp D t).add
      (tendsto_volume Λ hp E t')) (.of_forall fun i => (p i).vol_prod D E (t.1 i) (t'.1 i))
  vol_diagonal D E := by
    rw [Lin.Sub.ker, ← Λ.lim_bot, ← Λ.lim_comap _ (Families.bot _)]
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_volume Λ hp _ (by (repeat' with_reducible (first | assumption | exact Families.top _ | exact Families.bot _ | apply Families.inf | apply Families.sup | apply Families.map | apply Families.comap | apply Families.prod | apply Families.reindex | apply Families.left | apply Families.right | apply Families.pow | apply Families.tens | (apply Families.pi; intro) | (apply Families.sigma; intro) | (apply Families.inter; intro) | (apply Families.finsetInf; intro _ _) | (apply Families.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))) tendsto_const_nhds
      ((hp _).mono fun i e => ((p i).vol_diagonal D E).trans e)
  exact hf h := by obtain ⟨a, k, m⟩ := (HtLe.least h).exact hp hf; linarith [k.le, m.le]

end InfiniteSiteLimit
end GaussianFoundations.Cube
end
end

-- Cube/InfinitelyManySites/DefinableSubspaces.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Matrix Lin.Sub

variable {R J P : Type} [Ring R] [Fintype P] {ι κ : Type} [Fintype ι] [Fintype κ]
  {L : Lin} [Module R L.M] [Acts R L] {c : J → L.Sub Unit} {X Y : L.Sub ι}

theorem IsDefinableSubspace.map (d : IsDefinableSubspace R c X) (f : Mat ι κ) : IsDefinableSubspace R c (X.map f) := by simpa using d.image (ofMat R f)
theorem IsDefinableSubspace.ker' (d : IsDefinableSubspace R c X) (f : Mat ι κ) : IsDefinableSubspace R c (X ⊓ .ker f) := by
  simpa [kernel] using d.ker (ofMat R f)
theorem IsDefinableSubspace.inf (d : IsDefinableSubspace R c X) (d' : IsDefinableSubspace R c Y) : IsDefinableSubspace R c (X ⊓ Y) := by
  rw [inf_eq_ker]; exact ((d.prod d').ker' _).map _

variable [Ranked L]

theorem IsLength.lipschitz {O ℓ} (h : IsLength O (ranks R c) ℓ) {a : ι → ℝ} {e : ℝ} (he : 0 ≤ e)
    (l : ∀ i, a i ≤ e ∧ -a i ≤ e) (d : IsDefinableSubspace R c X) (d' : IsDefinableSubspace R c Y) :
    dist (delta ℓ c a X) (delta ℓ c a Y) ≤ e * dist X Y := by
  have key {X Y : L.Sub ι} (d : IsDefinableSubspace R c X) (d' : IsDefinableSubspace R c Y) (le : X ≤ Y) :
      dist (delta ℓ c a X) (delta ℓ c a Y) ≤ e * (rk Y - rk X) := by
    have mono {a a'} (l : a ≤ a') : delta ℓ c a' X - delta ℓ c a X ≤ delta ℓ c a' Y - delta ℓ c a Y := by
      rw [h.delta_sub d l, h.delta_sub d' l]; exact ENNReal.toReal_mono (h.ne_top d' (dom_one_dg _)) (gauge_mono le _ _)
    have const {X : L.Sub ι} (d : IsDefinableSubspace R c X) e : delta ℓ c (fun _ => e) X = e * rk X := by
      simpa [delta] using h.delta_add d 0 e
    have h1 := mono (a := a) (a' := fun _ => e) fun i => (l i).1
    have h2 := mono (a := fun _ => -e) (a' := a) fun i => neg_le.1 (l i).2
    rw [const d, const d'] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (dist_triangle_left _ _ _).trans ((add_le_add (key (d.inf d') d inf_le_left)
    (key (d.inf d') d' inf_le_right)).trans_eq ?_)
  rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y, mul_add]

theorem Lengths.exists_pre {O : Option P → Subring (RealShiftAlgebra R)} (Λ : Lengths O (ranks R c)) (top : ⊤ ∈ Set.range c)
    {𝒟 : Divisors} (t : P → 𝒟.group →ₗ[ℝ] ℝ) (ht : ∀ p D E, t p (D ⊓ E) = min (t p D) (t p E)) :
    ∃ p : PreDegrees 𝒟 L, (∀ D, p.degree D = ∑ q, t q D) ∧ (∀ j, p.Def (c j) ∧ p.ht (c j) = 0) ∧
      ∀ r : R, ∃ G : L.Sub (Unit ⊕ Unit), (∀ x, x ∈ G ↔ r • x (.inl ()) = x (.inr ())) ∧ p.Def G ∧
        ∀ D, (∀ q, AddMonoidAlgebra.single (t q D) r ∈ O (some q)) →
          p.ht G ≤ p.vol (Sum.elim (fun _ => 0) fun _ => D) G := by
  classical
  obtain ⟨H, pos, zero, exact⟩ := Λ.exists_height
  obtain ⟨h, eh⟩ : ∃ h : ∀ (ι : Type) [Finite ι], L.Sub ι → ℝ,
      ∀ {ι : Type} [Fintype ι] {X : L.Sub ι} (d : IsDefinableSubspace R c X), h ι X = H d.cls :=
    ⟨fun ι _ X => let _ := Fintype.ofFinite ι; if d : IsDefinableSubspace R c X then H d.cls else 0, fun {ι} i X d => by
      have (j : Fintype ι) : (if d : IsDefinableSubspace R c X then H d.cls else 0) = H (@IsDefinableSubspace.cls _ _ _ _ i _ _ _ _ _ d) := by
        obtain rfl := Subsingleton.elim i j; exact dite_eq_left d
      exact this _⟩
  obtain ⟨V, eV⟩ : ∃ V : ∀ (ι : Type) [Finite ι], (ι → 𝒟.group) → L.Sub ι → ℝ,
      ∀ {ι : Type} [Fintype ι] D (X : L.Sub ι), V ι D X = Λ.vol (fun p i => t p (D i)) X :=
    ⟨fun ι _ D X => let _ := Fintype.ofFinite ι; Λ.vol (fun p i => t p (D i)) X, fun _ _ => by dsimp only; congr!⟩
  have top (ι : Type) [Fintype ι] : IsDefinableSubspace R c (⊤ : L.Sub ι) ∧ h ι ⊤ = 0 := by
    obtain ⟨j, e⟩ := top
    rw [show (⊤ : L.Sub ι) = const fun _ => c j by apply GaussianFoundations.Lin.Sub.ext; intro; simp [e]]
    exact ⟨.const _, (eh (.const _)).trans (zero ..)⟩
  have mono p {D E} (l : D ≤ E) : t p D ≤ t p E := by rw [← inf_eq_left.2 l, ht]; exact min_le_right ..
  have pos {ι : Type} [Fintype ι] {X : L.Sub ι} (d : IsDefinableSubspace R c X) : 0 ≤ h ι X := eh d ▸ pos _
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] {X : L.Sub ι} (d : IsDefinableSubspace R c X) (f : Matrix κ ι R) D E hf :=
    exact ι κ X d f D E hf
  simp only [← eh] at exact
  have exact' {ι κ : Type} [Fintype ι] [Fintype κ] {X : L.Sub ι} (d : IsDefinableSubspace R c X) (f : Mat ι κ)
      (D : P → ι → ℝ) (E : P → κ → ℝ) (hf : ∀ p, f.Integral (D p) (E p)) := exact d (ofMat R f) D E fun p k i => by
    by_cases l : D p i ≤ E p k
    · simpa [ofMat, sh, AddMonoidAlgebra.intCast_def] using
        mul_mem ((Λ.isLength (some p)).sh_mem _ (sub_nonneg.2 l)) (intCast_mem _ (f.row k i))
    have := hf p k (Pi.single i 1) fun j hj => Pi.single_eq_of_ne (by grind) _
    rw [← act_ofMat (R := ℤ)] at this
    simp [ofMat, show f.row k i = 0 by simpa [act_apply, Pi.single_apply, ofMat] using this]
  simp only [kernel, image_ofMat, preimage_ofMat] at exact'
  have bot (ι : Type) [Fintype ι] : IsDefinableSubspace R c (⊥ : L.Sub ι) := by simpa [Lin.Sub.ker] using (top ι).1.ker' (1 : Mat ι ι)
  have vbot {ι : Type} [Fintype ι] D : Λ.vol D (⊥ : L.Sub ι) = 0 := Finset.sum_eq_zero fun p _ => by
    have := (Λ.isLength (some p)).isOrder
    have z (m n : Rows R ι) (d : Dom 1 n) : ell (Λ.ℓ (some p)) c ⊥ m n = 0 := by
      obtain ⟨e, l, he⟩ := ((((dom_one m).trans d).eventually (O (some p))).and (Filter.eventually_ge_atTop 0)).exists
      have := ((Λ.isLength (some p)).isGauge ⊥).mono l (RowsInSpan.rfl (m := n))
      rw [(Λ.isLength _).rank_full (bot ι) d he] at this
      simp only [rk_bot, mul_zero, ENNReal.ofReal_zero, le_zero_iff] at this; simp [ell, this]
    simp [delta, z, dom_one_dg]
  have vtop (a : P → ℝ) : Λ.vol (fun p _ => a p) (⊤ : L.Sub Unit) = ∑ p, a p := Finset.sum_congr rfl fun p _ => by
    simpa [delta] using (Λ.isLength (some p)).delta_add (top Unit).1 0 (a p)
  refine ⟨{
    degree D := ∑ q, t q D
    Def := ⟨fun {ι} _ X => let _ := Fintype.ofFinite ι; IsDefinableSubspace R c X, fun {ι} _ => (@top ι (.ofFinite ι)).1,
      fun {ι} _ _ _ d d' => let _ := Fintype.ofFinite ι; IsDefinableSubspace.inf d d',
      fun {ι κ} _ _ f _ d => let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ; IsDefinableSubspace.map d f,
      fun {ι κ} _ _ f _ d => let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
        by rw [comap_eq_ker]; exact (((top ι).1.prod d).ker' _).map _⟩
    ht := h _
    vol := V _
    ht_nonneg {ι} _ _ d := let _ := Fintype.ofFinite ι; pos d
    ht_top {ι} _ := (@top ι (.ofFinite ι)).2
    ht_prod {ι κ} _ _ X Y d d' := ?_
    lipschitz {ι} _ D E X Y l hE d d' := ?_
    vol_bot {ι} _ D := let _ := Fintype.ofFinite ι; (eV ..).trans (vbot _)
    vol_zero {ι} _ X := let _ := Fintype.ofFinite ι; (eV ..).trans (by simp [vol, delta, ← Pi.zero_def])
    vol_add {ι} _ D E X d := ?_
    vol_prod {ι κ} _ _ D E X Y d d' := ?_
    vol_diagonal D E := ?_
    exact {ι κ} _ _ f D E X hf d := ?_ }, fun _ => rfl, fun j => ?_, fun r => ?_⟩
  all_goals try let _ := Fintype.ofFinite ι
  all_goals try let _ := Fintype.ofFinite κ
  · rw [eh (IsDefinableSubspace.prod d d'), eh d, eh d']; exact map_add H (IsDefinableSubspace.cls d) (IsDefinableSubspace.cls d')
  · rw [eV, eV, Finset.sum_mul]
    exact dist_sum_sum_le_of_le _ fun p _ => (Λ.isLength _).lipschitz (by simpa using mono p hE)
      (fun i => ⟨mono p (l i).1, by simpa using mono p (l i).2⟩) d d'
  · rw [eV, eV]; simp [vol, (Λ.isLength _).delta_add d, Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
  · rw [eV, eV, eV, vol, vol, vol, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [← (Λ.isLength _).delta_prod d d']; congr 1; ext (i | i) <;> rfl
  · have d : IsDefinableSubspace R c (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) := by simpa using (top _).1.ker' _
    have e : (⊤ : L.Sub Unit).map (.pair 1 1 : Mat Unit (Unit ⊕ Unit)) = ker (.fst - .snd) := by
      apply GaussianFoundations.Lin.Sub.ext; intro x; exact ⟨by rintro ⟨y, -, rfl⟩; simp, fun h =>
        ⟨fun _ => x (.inl ()), trivial, by simpa [funext_iff, sub_eq_zero] using h⟩⟩
    have low (a b : P → ℝ) := exact' (top Unit).1 (.pair 1 1 : Mat Unit (Unit ⊕ Unit)) (fun p _ => min (a p) (b p))
      (fun p => Sum.elim (fun _ => a p) fun _ => b p) (by simp +contextual [Mat.Integral])
    rw [e, show ⊤ ⊓ ker (.pair 1 1 : Mat Unit (Unit ⊕ Unit)) = (⊥ : L.Sub Unit) by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff]] at low
    simp only [vbot, vtop, (top _).2] at low
    have z := low 0 0
    simp [vol, delta, ← Pi.zero_def] at z
    have up p (a : Unit ⊕ Unit → ℝ) i : delta (Λ.ℓ (some p)) c a (ker (.fst - .snd)) ≤ a i := by
      have := exact' d (.pull fun _ : Unit => i) (fun q => if q = p then a else 0) (fun q _ => if q = p then a i else 0)
        fun q k x h => by simpa using h i (by split <;> simp)
      rw [show ker (.fst - .snd) ⊓ ker _ = (⊥ : L.Sub (Unit ⊕ Unit)) by
          apply GaussianFoundations.Lin.Sub.ext; intro; cases i <;> simp [funext_iff, sub_eq_zero] <;> grind,
        show (ker (.fst - .snd)).map _ = (⊤ : L.Sub Unit) from
          top_unique fun x _ => ⟨fun _ => x (), by simp, by simp⟩, vbot, vtop, (top _).2, vol,
        Finset.sum_eq_single p (by simp +contextual [delta]) (by simp)] at this
      simp at this; linarith [pos (bot Unit), pos (bot (Unit ⊕ Unit))]
    rw [eV]; simp only [ht]
    refine le_antisymm (Finset.sum_le_sum fun p _ => le_min (up p _ (.inl ())) (up p _ (.inr ()))) ?_
    rw [show (fun p i => t p (Sum.elim (fun _ => D) (fun _ => E) i)) =
      fun p => Sum.elim (fun _ : Unit => t p D) fun _ : Unit => t p E by ext p (i | i) <;> rfl]
    linarith [low (t · D) (t · E), pos d, pos (bot Unit)]
  · simpa only [eV] using exact' d f (fun p i => t p (D i)) (fun p k => t p (E k))
      fun p k x h => hf k x fun i l => h i (mono p l)
  · change IsDefinableSubspace R c (c j) ∧ h _ _ = 0
    rw [show c j = const fun _ => c j by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Unique.forall_iff]]
    exact ⟨.const _, (eh (.const _)).trans (zero ..)⟩
  · let f : Matrix (Unit ⊕ Unit) Unit R := .of fun i _ => Sum.elim (fun _ => 1) (fun _ => r) i
    refine ⟨image f ⊤, fun x => ⟨by rintro ⟨y, -, rfl⟩; simp [f, act_apply], fun h =>
      ⟨fun _ => x (.inl ()), trivial, by simp [funext_iff, act_apply, f, h]⟩⟩, (top _).1.image f, fun D hD => ?_⟩
    have := exact (top _).1 f (fun _ _ => 0) (fun p i => t p (Sum.elim (fun _ => 0) (fun _ => D) i))
      (by simp [f, hD, ← AddMonoidAlgebra.one_def])
    rw [show ⊤ ⊓ kernel f = (⊥ : L.Sub Unit) by apply GaussianFoundations.Lin.Sub.ext; intro; simp +contextual [funext_iff, act_apply, f, Unique.forall_iff],
      vbot, vtop, (top _).2, ← eV] at this
    simp only [Finset.sum_const_zero] at this ⊢; linarith [pos (bot Unit)]

end GaussianFoundations.Cube
end
end

-- Integers/Minimality/RationalLayer.lean
section
namespace GaussianFoundations.Integers.Minimal
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set Graphs Curve

theorem exc_inf_inf_sup_eq {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {K E : α} (l : K ≤ E) (A B : α) :
    exc (B ⊓ E) (A ⊓ E ⊔ K) = exc (A ⊓ E) (K ⊔ B) + (rk (B ⊓ E) - rk (B ⊓ K)) - (exc A K - exc A E) := by
  have := RankLattice.isModular (α := α)
  have e : exc (A ⊓ E) (K ⊔ B) = exc (A ⊓ E) (B ⊓ E ⊔ K) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sup_comm _ K, ← sup_inf_assoc_of_le _ l]; congr 2; order
  have r (A : α) := rk_sup_add_inf (A ⊓ E) K
  simp only [inf_assoc, inf_eq_right.2 l] at r
  rw [e, excess_eq_rank_sub_rank_inf₂ A, excess_eq_rank_sub_rank_inf₂ A, exc, exc, sup_left_comm]; linarith [r A, r B]

variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c]
  {P : Class L} [sub : c.IsSubfield P] {J J' : c.Point → L.Place → ℝ} {X X' S : L.Sub Unit} {m M : ℝ}

theorem exists_kernel (h : c.MovingDivIn P J) (k) : ∃ K, P K ∧ ∀ᶠ y : c.Point in c.generic, y K = c.σ.van k (J y) := by
  set D : c.Div := .of J
  have e : ∀ᶠ y : c.Point in c.generic, y (D.K k) = c.σ.van k (J y) := by
    filter_upwards [D.good, h.coe_of] with y g e using (g.apply_K k).trans (c.σ.vanLaws.congr e k)
  obtain ⟨I, i, t⟩ := h
  obtain ⟨T, n, l⟩ := MovingIn.exists_lies_family i
  obtain ⟨g, d⟩ := Site.exists_disjoint n c.σ.countable
  have off : ∀ᶠ y in c.generic, ∀ n, Lies c.σ.sitesᶜ (move g (I n y)) := l.mono fun y l n => Lies.mono (Lies.image (l n) g) d.subset_compl_left
  choose K p v using fun n => ((i n).move g).exists_kernel c.σ (off.mono fun _ h => h n) k
  obtain ⟨y, e', t, off, good, all⟩ := (e.and <| t.and <| off.and <| D.good.and <|
    eventually_countable_forall.2 fun n => (v n).and <| (c.eventually_dom (sub.alg (p n))).and ((i n).move g).auxiliaryTransform).exists
  have : Tendsto K atTop (𝓝 ((D.K k).left Unit)) := (y.emb.tendsto_iff (.of_forall fun n => (all n).2.1) (y.Dom.left (good.dom k))).1 <| by
    simpa only [fun n => (all n).1, PHom.map_left _ (good.dom k), e'] using c.σ.vanLaws.tendsto (fun n => ⟨(all n).2.2, off n⟩) (t.copy g) k
  refine ⟨_, ?_, e⟩
  convert P.comap (f := .pull Prod.fst) (sub.copious.closed.of_tendsto this (.of_forall p)); apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem sort_generic {κ : Type} [Finite κ] [Nonempty κ] {V : L.Sub κ} (v : P V) (x : c.Alg X') (s : c.Alg S) (ox : On c.σ.sitesᶜ X')
    (os : On c.σ.sitesᶜ S) (hM : 0 ≤ M) (h : ∀ U, P U → m ≤ exc U S + M * exc X' U) :
    ∀ᶠ y : c.Point in c.generic, ∀ K E, On c.σ.sites K → On c.σ.sites E → K ≤ E →
      m * (rk E - rk K) ≤ exc (y V) ((y S).pow κ ⊔ K) + M * exc ((y X').pow κ ⊓ E) (y V) := by
  obtain ⟨R, d, n, o⟩ := On.exists_countable_family (X := fun b => cond b X' S) (S := c.σ.sitesᶜ) (by simp [ox, os])
  obtain ⟨A, a, ov⟩ := exists_on V
  obtain ⟨Φ, p, φ, off⟩ := c.C.ample.exists_packing κ ((a.union c.σ.countable).union n)
  obtain ⟨T, t, n', oφ⟩ := On.exists_countable off
  obtain ⟨g, cp, -⟩ := exists_copies ℕ n (n'.union c.σ.countable) countable_empty
    (.union_right (subset_compl_iff_disjoint_left.1 t |>.mono_left subset_union_right) (subset_compl_iff_disjoint_right.1 d))
  have pv : P (pack Φ V) := P.pack (sub.const φ) v
  have pg i := sub.copious.perm (g i) pv
  filter_upwards [c.eventually_dom x, c.eventually_dom s, c.eventually_dom (sub.alg v), c.eventually_dom (c.alg_of_const φ),
    eventually_countable_forall.2 fun i => c.eventually_dom (sub.alg (pg i))] with y dx ds dv dφ dg K E k e l
  have e' : y (pack Φ V) = pack Φ (y V) := by simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [pack, y.map_const φ]
  have ss : c.σ.sites ⊆ (T ∪ c.σ.sites) ∩ (A ∪ c.σ.sites ∪ R) := fun _ m => by simp [m]
  refine sort_layer (X := y X') (S := y S) cp p (On.inl oφ) off (y.on (o true)) (y.on (o false)) (On.mono k ss) (On.mono e ss)
    (On.inl (On.inl (y.on ov))) l hM fun n j => ?_
  obtain ⟨d, e⟩ := sorted_rel (X := fun i => perm (g i) (pack Φ V)) (Y := fun i => perm (g i) (pack Φ (y V))) (j := n)
    (fun a b => y.Dom a ∧ y a = b) (by simp) (by simp) (fun a b => ⟨y.Dom.sup a.1 b.1, by rw [PHom.map_sup _ a.1 b.1, a.2, b.2]⟩)
    (fun a b => ⟨y.Dom.inf a.1 b.1, by rw [PHom.map_inf _ a.1 b.1, a.2, b.2]⟩) (fun i _ => ⟨dg i, by rw [y.map_perm, e']⟩) j
  rw [← e, y.emb.exc_apply_apply d ds, y.emb.exc_apply_apply dx d]; exact h _ (P.sorted fun i _ => pg i)

theorem layer (j' : c.MovingDivIn P J') (j : c.MovingDivIn P J) (x : c.Expr X) (x' : c.Alg X') (s : c.Alg S) (ox : On c.σ.sitesᶜ X)
    (ox' : On c.σ.sitesᶜ X') (os : On c.σ.sitesᶜ S) (r : rk X' = rk X) (hM : 0 ≤ M) (h : ∀ U, P U → m ≤ exc U S + M * exc X' U) :
    ∀ᶠ y : c.Point in c.generic, ∀ G, c.Regular G → J' y ≤ᵐ[volume] G → G ≤ᵐ[volume] J y →
      m * ∫ v, (J y - G) v ≤ excMod (J y - J' y) X (y S) + M * excMod (J y - G) X (y X') := by
  choose K p e using exists_kernel j
  choose K' p' e' using exists_kernel j'
  have γ k := sub.const (c.σ.const_Γ k (sheaf X))
  have dom {ι : ℕ → Type} [∀ k, Finite (ι k)] {K : ∀ k, L.Sub (ι k)} (p : ∀ k, P (K k)) :=
    eventually_countable_forall.2 fun k => c.eventually_dom (sub.alg (p k))
  have b := c.isBundle_of_expr x
  have d := c.σ.dom_sheaf (c.C.regular_of_expr x) ox
  have laws := c.σ.vanLaws
  filter_upwards [eventually_countable_forall.2 fun k => sort_generic (V := c.σ.Γ (k + 1) (sheaf X) ⊓ (K' _).left Unit ⊔ (K _).left Unit)
    (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) x' s ox' os hM h, eventually_countable_forall.2 e, eventually_countable_forall.2 e', dom p, dom p', dom γ, j.regular, j'.regular,
    c.eventually_dom x'] with y key e e' dp dp' dγ j j' dx G g l' l
  have lay {G Y} (g : c.Regular G) (l : G ≤ᵐ[volume] J y) (o : On c.σ.sitesᶜ Y) k :=
    (laws.layer d (y.const Y) (y.on o) g j l k).trans_eq (excMod_eq (j.integrable.sub g.integrable) (l.mono fun _ => sub_nonneg.2) b (y.isBundle_point_apply Y)).symm
  have lim : Tendsto (fun k : ℕ => H1 ⊥ (sheaf X) (k - ∫ v, J y v)) atTop (𝓝 0) :=
    (tendsto_H1 bot_le).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ge_of_tendsto (by simpa using ((lim.const_add (excMod (J y - G) X (y X'))).const_mul M).const_add (excMod (J y - J' y) X (y S))) ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ v, J y v)] with k pos big
  obtain ⟨n, hn⟩ := Nat.exists_add_one_eq.2 pos
  replace key := key n; rw [hn] at key
  have le {G G'} (g : c.Regular G) (g' : c.Regular G') (l : G ≤ᵐ[volume] G') : (c.σ.van k G').left Unit ≤ (c.σ.van k G).left Unit := by
    exact left_mono (c.σ.van_anti g g' l k)
  have on G : On c.σ.sites ((c.σ.van k G).left Unit) := Class.left _ (laws.on k G)
  have pw (Y : L.Sub Unit) : Y.right (Fin k) = Y.pow _ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_right, Lin.Sub.mem_pow, Prod.forall, Unique.forall_iff]
  have rv : rk ((c.σ.van k G).left Unit) - rk ((c.σ.van k (J y)).left Unit) = ∫ v, (J y - G) v := by
    simp [laws.rk_eq g, laws.rk_eq j, big, (integral_mono_ae g.integrable j.integrable l).trans big, integral_sub j.integrable g.integrable]
  replace key := key _ _ (on _) (on _) (le g j l)
  simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [PHom.map_sup, PHom.map_inf, PHom.map_left, e, e', y.map_const (c.σ.const_Γ ..), rv, ← pw] at key
  refine key.trans (add_le_add (((excess_sup_le₂ ..).trans ?_).trans (lay j' (l'.trans l) os k)) (mul_le_mul_of_nonneg_left ?_ hM))
  · rw [excess_eq_zero₂.2 le_sup_right, add_zero, sup_comm]
  have rx G : rk ((y X').right (Fin k) ⊓ (c.σ.van k G).left Unit) = rk ((c.σ.van k G).left Unit) * rk X := by
    rw [pw, inf_comm, rk_inf_pow (On.indep_compl (on G) (y.on ox')), y.emb.rk_eq dx, r]
  refine (excess_mono₃ le_rfl (sup_le_sup_right (inf_le_inf_left _ (le j' g l')) _)).trans ?_
  rw [exc_inf_inf_sup_eq (le g j l), rx, rx, ← sub_mul, rv, integral_sub' j.integrable g.integrable]
  linarith [lay g l ox' k, laws.excess_le_lenMod d g k, laws.lenMod_le d j k, lenMod_sheaf g.nonneg b, lenMod_sheaf j.nonneg b]

end GaussianFoundations.Integers.Minimal
end

-- Cube/Centre/Layer.lean
section
noncomputable section
namespace GaussianFoundations.Cube
open Lin.Sub Filter Topology
variable {R : Type} [Ring R] {ι κ : Type}

theorem exists_action {L L' : Lin} [Module R L.M] [Acts R L] (φ : Hom L L') : ∃ (_ : Module R L'.M) (_ : Acts R L'),
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (X : L.Sub κ), φ (image f X) = image f (φ X) := by
  choose G hG using Acts.graph (R := R) (L := L)
  have ex r : ∃ e : L'.M →+ L'.M, ∀ x, x ∈ φ (G r) ↔ e (x (.inl ())) = x (.inr ()) := by
    have h1 : ⊤ ≤ (φ (G r)).map .fst := by
      simpa using φ.mono (show ⊤ ≤ (G r).map .fst from fun x _ => ⟨Sum.elim x (r • x), by simp [hG]⟩)
    have h2 : φ (G r) ⊓ ker .fst ≤ ker .snd := by
      simpa using φ.mono (show G r ⊓ ker .fst ≤ ker .snd from fun x => by simp +contextual [hG, funext_iff, Unique.forall_iff, eq_comm (a := r • _)])
    have t x : ∃ y ∈ φ (G r), y (.inl ()) = x := by simpa [funext_iff, Unique.forall_iff] using @h1 (fun _ => x) trivial
    choose y hy e using t
    have u x (h : x ∈ φ (G r)) : y (x (.inl ())) (.inr ()) = x (.inr ()) := by
      simpa [funext_iff, Unique.forall_iff, sub_eq_zero] using h2 (mem_inf.2 ⟨sub_mem (hy (x (.inl ()))) h, by simp [funext_iff, Unique.forall_iff, e]⟩)
    refine ⟨.mk' (fun x => y x (.inr ())) fun a b => by simpa [e] using u _ (add_mem (hy a) (hy b)), fun x => ⟨u x, fun h => ?_⟩⟩
    convert hy (x (.inl ())); ext (_ | _); exacts [(e _).symm, h.symm]
  choose e he using ex
  let π (k : Fin 3) : Mat (Fin 3) Unit := .pull fun _ => k
  have law (a b c : R) (f g h : Mat (Fin 3) (Unit ⊕ Unit)) (l : (G a).comap f ⊓ (G b).comap g ≤ (G c).comap h) x :
      f.app x ∈ φ (G a) → g.app x ∈ φ (G b) → h.app x ∈ φ (G c) := by have := φ.mono l; simpa using @this x
  let _ : SMul R L'.M := ⟨fun r => e r⟩
  have sm (r : R) (x : L'.M) : r • x = e r x := rfl
  let m : Module R L'.M := .ofMinimalAxioms (fun r => map_add (e r))
    (fun a b x => by
      simpa [he, π, sm] using law a b (a + b) (.pair (π 0) (π 1)) (.pair (π 0) (π 2)) (.pair (π 0) (π 1 + π 2))
        (fun x => by simp +contextual [hG, add_smul]) ![x, e a x, e b x])
    (fun a b x => by
      simpa [he, π, sm] using law a b (a * b) (.pair (π 1) (π 2)) (.pair (π 0) (π 1)) (.pair (π 0) (π 2))
        (fun x => by simp +contextual [hG, mul_smul]) ![x, e b x, e a (e b x)])
    fun x => by simpa [he, π, sm] using law 1 1 1 0 0 (.pair (π 0) (π 0)) (fun x => by simp [hG]) ![x, x, x]
  have a : Acts R L' := ⟨fun r => ⟨_, he r⟩⟩
  refine ⟨m, a, fun {ι κ} _ _ f X => ?_⟩
  let S : Mat (κ ⊕ ι × κ) ι := .of fun x i => ∑ k, x (.inr (i, k))
  have key {L : Lin} [Module R L.M] [Acts R L] (G : R → L.Sub (Unit ⊕ Unit)) (hG : ∀ r x, x ∈ G r ↔ r • x (.inl ()) = x (.inr ())) (X : L.Sub κ) :
      image f X = (X.comap .fst ⊓ inter fun p : ι × κ => (G (f p.1 p.2)).comap (.pull (Sum.elim (fun _ => .inl p.2) fun _ => .inr p))).map S := by
    apply GaussianFoundations.Lin.Sub.ext; intro y; rw [mem_image, Lin.Sub.mem_map]; constructor
    · rintro ⟨x, h, rfl⟩; exact ⟨Sum.elim x fun p => f p.1 p.2 • x p.2, by simpa [hG] using h, by ext; simp [S, act_apply]⟩
    · rintro ⟨x, h, rfl⟩; simp [hG] at h; exact ⟨_, h.1, by ext; simp [S, act_apply, h.2]⟩
  rw [key G hG, key (fun r => φ (G r)) he]; simp

theorem exists_limit {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (L : I → Lin) [∀ i, Module R (L i).M] [∀ i, Acts R (L i)]
    (r : ∀ i, Prerank (L i)) : ∃ (K : Lin) (_ : Ranked K) (_ : Complete K) (_ : Module R K.M) (_ : Acts R K)
      (lim : (∀ i, (L i).Sub Unit) → K.Sub Unit), lim (fun _ => ⊤) = ⊤ ∧ (∀ X Y, lim (fun i => X i ⊔ Y i) = lim X ⊔ lim Y) ∧
      (∀ X, Tendsto (fun i => (r i).rank (X i)) 𝒰 (𝓝 (rk (lim X)))) ∧
      (∀ (a : R) X Y, (∀ i, ∀ x ∈ X i, a • x ∈ Y i) → ∀ x ∈ lim X, a • x ∈ lim Y) ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (X : κ → ∀ i, (L i).Sub Unit),
        Tendsto (fun i => (r i).rank (image f (const fun k => X k i))) 𝒰 (𝓝 (rk (image f (const fun k => lim (X k))))) := by
  let _ : Module R (Lin.product L).M := Pi.module I (fun i => (L i).M) R
  have : Acts R (.product L) := ⟨fun a => by
    choose G h using fun i => Acts.graph (L := L i) a
    exact ⟨family G, fun x => by simp only [mem_family, h]; exact (funext_iff (f := a • x (.inl ()))).symm⟩⟩
  let Λ := ultra 𝒰 fun i => (r i).Quot
  let φ := Λ.limHom (fun i => (r i).proj.comp (term i)) fun _ => trivial
  obtain ⟨m, a, h⟩ := exists_action (R := R) φ
  have t {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι) : Tendsto (fun i => (r i).rank (X i)) 𝒰 (𝓝 (rk (φ (family X)))) := by
    simpa [φ] using Λ.tendsto_rk fun i => (r i).proj (X i)
  have im {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ R) (X : ∀ i, (L i).Sub κ) : image f (family X) = family fun i => image f (X i) := by
    have e (x : κ → (Lin.product L).M) i j : act f x j i = act f (fun k => x k i) j := Finset.sum_apply (M := fun i => (L i).M) ..
    apply GaussianFoundations.Lin.Sub.ext; intro y; simp only [mem_image, mem_family]; constructor
    · rintro ⟨x, h, rfl⟩ i; exact ⟨_, h i, by simp [e]⟩
    · intro h; choose x h g using h
      exact ⟨fun k i => x i k, h, funext fun j => funext fun i => (e ..).trans (congrFun (g i) j)⟩
  refine ⟨_, inferInstance, inferInstance, m, a, fun X => φ (family X), by simp [φ], by simp [φ], t, fun a X Y l x hx => ?_, fun f X => ?_⟩
  · have := φ.mono (X := image (.of fun _ _ : Unit => a) (family X)) (Y := family Y) <| by
      rw [im, family_le_iff]; rintro i _ ⟨x, hx, rfl⟩; convert l i x hx; ext; simp [act_apply]
    rw [h] at this; exact this ⟨x, hx, by ext; simp [act_apply]⟩
  · convert t fun i => image f (const fun k => X k i) using 3
    rw [← im, h, show (family fun i => const fun k => X k i) = const fun k => family (X k) by
      apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_const, mem_family]; exact forall_comm]
    simp only [const, Hom.map_inter, Hom.map_comap]

structure Layer (R V : Type) [Ring R] [AddCommGroup V] [Module R V] where
  M : Submodule R V
  N : Submodule R V
  le : N ≤ M

namespace Layer
variable {V : Type} [AddCommGroup V] [Module R V] (l : Layer R V)

def W : Type := l.M ⧸ l.N.comap l.M.subtype
instance : AddCommGroup l.W := Submodule.Quotient.addCommGroup _
instance : Module R l.W := Submodule.Quotient.module _

def q : l.M →ₗ[R] l.W := Submodule.mkQ _
theorem q_eq_zero {x} : l.q x = 0 ↔ x.1 ∈ l.N := Submodule.Quotient.mk_eq_zero _
theorem q_surjective (w : ι → l.W) : ∃ y : ι → l.M, (fun i => l.q (y i)) = w := (Submodule.mkQ_surjective _).comp_left w

def lift (X : AddSubgroup (ι → l.W)) : AddSubgroup (ι → V) :=
  (X.comap (l.q.toAddMonoidHom.compLeft ι)).map (l.M.subtype.toAddMonoidHom.compLeft ι)

def down (X : AddSubgroup (ι → V)) : AddSubgroup (ι → l.W) :=
  (X.comap (l.M.subtype.toAddMonoidHom.compLeft ι)).map (l.q.toAddMonoidHom.compLeft ι)

variable {l} {X Y : AddSubgroup (ι → l.W)}

theorem mem_lift {x} : x ∈ l.lift X ↔ ∃ y : ι → l.M, (fun i => l.q (y i)) ∈ X ∧ (fun i => (y i).1) = x := .rfl
theorem mem_down {X : AddSubgroup (ι → V)} {x} : x ∈ l.down X ↔ ∃ y : ι → l.M, (fun i => (y i).1) ∈ X ∧ (fun i => l.q (y i)) = x := .rfl

theorem mem_lift' {x} : x ∈ l.lift X ↔ ∃ h : ∀ i, x i ∈ l.M, (fun i => l.q ⟨x i, h i⟩) ∈ X :=
  mem_lift.trans ⟨by rintro ⟨y, h, rfl⟩; exact ⟨fun i => (y i).2, h⟩, fun ⟨_, h⟩ => ⟨_, h, rfl⟩⟩

@[simp] theorem mem_lift_top {x : ι → V} : x ∈ l.lift ⊤ ↔ ∀ i, x i ∈ l.M := by simp [mem_lift']
@[simp] theorem mem_lift_bot {x : ι → V} : x ∈ l.lift ⊥ ↔ ∀ i, x i ∈ l.N := by
  simpa [mem_lift', funext_iff, q_eq_zero] using fun (h : ∀ i, x i ∈ l.N) i => l.le (h i)

theorem lift_mono (h : X ≤ Y) : l.lift X ≤ l.lift Y := AddSubgroup.map_mono (AddSubgroup.comap_mono h)
theorem lift_inf : l.lift (X ⊓ Y) = l.lift X ⊓ l.lift Y := by
  ext; simp only [mem_lift', AddSubgroup.mem_inf]; exact ⟨fun ⟨h, a, b⟩ => ⟨⟨h, a⟩, h, b⟩, fun ⟨⟨h, a⟩, _, b⟩ => ⟨h, a, b⟩⟩

theorem lift_down (X : AddSubgroup (ι → V)) : l.lift (l.down X) = X ⊓ l.lift ⊤ ⊔ l.lift ⊥ := by
  simp only [lift, down, AddSubgroup.comap_map_eq, AddSubgroup.map_sup, AddSubgroup.map_comap_eq, AddSubgroup.comap_top,
    AddMonoidHom.comap_bot, AddMonoidHom.range_eq_map, inf_comm]

theorem down_lift (X : AddSubgroup (ι → l.W)) : l.down (l.lift X) = X := by
  rw [down, lift, AddSubgroup.comap_map_eq_self_of_injective, AddSubgroup.map_comap_eq_self_of_surjective]
  exacts [l.q_surjective, Subtype.val_injective.comp_left]

variable [Fintype ι] [Fintype κ]

theorem lift_comap (f : Matrix ι κ R) : l.lift (X.comap (act f)) = l.lift ⊤ ⊓ (l.lift X).comap (act f) := by
  ext x; rw [AddSubgroup.mem_inf, mem_lift_top, mem_lift', ← exists_prop]
  refine exists_congr fun h => ?_
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_comap, mem_lift', exists_prop_of_true fun i => show act f x i ∈ l.M from sum_mem fun k _ => l.M.smul_mem _ (h k)]
  congr! with i
  simp only [act_apply, ← map_smul, ← map_sum]; congr 1; ext; simp

theorem lift_map (f : Matrix κ ι R) : l.lift (X.map (act f)) = (l.lift X).map (act f) ⊔ l.lift ⊥ := by
  have k : (l.lift X).map (act f) ≤ l.lift (X.map (act f)) := by
    have := lift_mono (X.le_comap_map (act f))
    rw [lift_comap, le_inf_iff] at this; exact AddSubgroup.map_le_iff_le_comap.2 this.2
  refine le_antisymm ?_ (sup_le k (lift_mono bot_le))
  suffices h : X.map (act f) ≤ l.down ((l.lift X).map (act f)) by
    have := lift_mono h
    rw [lift_down] at this; exact le_trans this (sup_le_sup_right inf_le_left _)
  rintro _ ⟨w, h, rfl⟩; obtain ⟨y, rfl⟩ := l.q_surjective w
  exact mem_down.2 ⟨act f y, ⟨_, mem_lift.2 ⟨y, h, rfl⟩, by ext; simp [act_apply]⟩, by ext; simp [act_apply]⟩

end Layer
end GaussianFoundations.Cube
end
end

