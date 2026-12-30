import Conjectures.Bsd.PortErStripZeroFree.L005
import Conjectures.Bsd.PortErStripZeroFree.L007

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CurveSquare/Smoothing/SupermodularMaxima.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Set
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]

structure Super (α : Type*) [Lattice α] [BoundedOrder α] [RankLattice α] where
  P : α → Prop
  d : α → ℝ
  nonempty : ∃ x, P x
  sup {x y} : P x → P y → P (x ⊔ y)
  inf {x y} : P x → P y → P (x ⊓ y)
  super {x y} : P x → P y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)
  bounded : ∃ C, ∀ x, P x → d x ≤ C
  closed (c) : IsClosed {x | P x ∧ c ≤ d x}

namespace Super
variable (S : Super α) {x y : α} {v w c C : ℝ}

def H (w : ℝ) : ℝ := sSup ((fun x => S.d x + w * rk x) '' {x | S.P x})

theorem mul_rk_le (w : ℝ) (x : α) : w * rk x ≤ |w| * rk (⊤ : α) :=
  mul_le_mul (le_abs_self w) (rk_mono le_top) (rk_nonneg x) (abs_nonneg w)

theorem le_H (h : S.P x) (w : ℝ) : S.d x + w * rk x ≤ S.H w := by
  obtain ⟨C, hC⟩ := S.bounded
  exact le_csSup ⟨_, forall_mem_image.2 fun x h => add_le_add (hC x h) (mul_rk_le w x)⟩ ⟨x, h, rfl⟩

theorem H_le (h : ∀ x, S.P x → S.d x + w * rk x ≤ C) : S.H w ≤ C := csSup_le (.image _ S.nonempty) (forall_mem_image.2 h)

theorem H_mono : Monotone S.H := fun v w l => S.H_le fun x h => le_trans (by gcongr; simp) (S.le_H h w)

theorem H_le_add (v w : ℝ) : S.H w ≤ S.H v + |w - v| * rk (⊤ : α) :=
  S.H_le fun x h => by linarith [S.le_H h v, mul_rk_le (w - v) x]

theorem continuous_H : Continuous S.H :=
  (LipschitzWith.of_le_add_mul' (rk (⊤ : α)) fun w v => by rw [mul_comm]; exact S.H_le_add v w).continuous

def gap (w : ℝ) (x : α) : ℝ := S.H w - (S.d x + w * rk x)

theorem gap_nonneg (h : S.P x) (w : ℝ) : 0 ≤ S.gap w x := sub_nonneg.2 (S.le_H h w)

theorem gap_inf_add_sup (hx : S.P x) (hy : S.P y) (v w : ℝ) :
    S.gap v (x ⊓ y) + S.gap w (x ⊔ y) + (w - v) * exc x y ≤ S.gap v x + S.gap w y := by
  have := congrArg (v * ·) (rk_sup_add_inf x y)
  simp only [gap, exc] at *; linarith [S.super hx hy]

theorem mul_excess_le_gap_add_gap (hx : S.P x) (hy : S.P y) (v w : ℝ) : (w - v) * exc x y ≤ S.gap v x + S.gap w y := by
  linarith [S.gap_inf_add_sup hx hy v w, S.gap_nonneg (S.inf hx hy) v, S.gap_nonneg (S.sup hx hy) w]

theorem gap_sup_le (hx : S.P x) (hy : S.P y) (w : ℝ) : S.gap w (x ⊔ y) ≤ S.gap w x + S.gap w y := by
  linarith [S.gap_inf_add_sup hx hy w w, S.gap_nonneg (S.inf hx hy) w]

theorem of_tendsto {β : Type*} {l : Filter β} {z : β → α} {a : β → ℝ} (hz : Tendsto z l (𝓝 x)) (ha : Tendsto a l (𝓝 c))
    (h : ∃ᶠ n in l, S.P (z n) ∧ a n ≤ S.d (z n)) : S.P x ∧ c ≤ S.d x := by
  have k e (l : e < c) : S.P x ∧ e ≤ S.d x := (S.closed e).mem_of_frequently_of_tendsto
    ((h.and_eventually (ha.eventually_const_le l)).mono fun n h => ⟨h.1.1, h.2.trans h.1.2⟩) hz
  exact ⟨(k _ (sub_one_lt c)).1, le_of_forall_lt_imp_le_of_dense fun e l => (k e l).2⟩

theorem gap_of_tendsto {β : Type*} {l : Filter β} {z : β → α} {a u : β → ℝ} (hz : Tendsto z l (𝓝 x)) (hu : Tendsto u l (𝓝 w))
    (ha : Tendsto a l (𝓝 c)) (h : ∃ᶠ n in l, S.P (z n) ∧ S.gap (u n) (z n) ≤ a n) : S.P x ∧ S.gap w x ≤ c :=
  (S.of_tendsto hz ((((S.continuous_H.tendsto _).comp hu).sub (hu.mul ((continuous_rk.tendsto _).comp hz))).sub ha)
    (h.mono fun n h => h.imp_right fun h => by simp only [gap, Function.comp] at *; linarith)).imp_right fun h => by unfold gap; linarith

theorem isClosed_gap (w c : ℝ) : IsClosed {x | S.P x ∧ S.gap w x ≤ c} :=
  isClosed_iff_frequently.2 fun _ h => S.gap_of_tendsto tendsto_id tendsto_const_nhds tendsto_const_nhds h

theorem dist_of_total (h : x ≤ y ∨ y ≤ x) : dist x y = dist (rk x) (rk y) := by
  refine le_antisymm ?_ (abs_rk_sub_le x y)
  obtain h | h := h
  · rw [dist_of_le h, dist_comm]; exact le_abs_self _
  · rw [dist_comm, dist_of_le h]; exact le_abs_self _

def subContinuous (p : α → ℝ) (hp : Continuous p) (h0 : ∀ x, 0 ≤ p x)
    (h : ∀ {x y}, S.P x → S.P y → S.d x - p x + (S.d y - p y) ≤ S.d (x ⊔ y) - p (x ⊔ y) + (S.d (x ⊓ y) - p (x ⊓ y))) : Super α :=
  { S with
    d x := S.d x - p x
    super := h
    bounded := S.bounded.imp fun _ h x hx => by linarith [h x hx, h0 x]
    closed c := isClosed_iff_frequently.2 fun x h => by
      simp only [mem_ofPred_eq, le_sub_iff_add_le] at h ⊢; exact S.of_tendsto tendsto_id ((hp.tendsto x).const_add c) h }

theorem excess_submodular₃ (x y a : α) : exc (x ⊔ y) a + exc (x ⊓ y) a ≤ exc x a + exc y a := by
  have h := rk_sup_add_inf (x ⊔ a) (y ⊔ a)
  rw [← sup_sup_distrib_right] at h
  unfold exc; linarith [rk_mono (show x ⊓ y ⊔ a ≤ (x ⊔ a) ⊓ (y ⊔ a) by order)]

def price (a : α) (b : ℝ) : Super α :=
  S.subContinuous (fun x => |b| * exc x a) (by (have fRule := @continuous_excess₃; fun_prop)) (fun _ => mul_nonneg (abs_nonneg b) (exc_nonneg ..)) fun {x y} hx hy => by
    nlinarith [S.super hx hy, excess_submodular₃ x y a, abs_nonneg b]

variable [CompleteSpace α]

theorem exists_tendsto {f : ℕ → α} (h : Monotone f ∨ Antitone f) : ∃ x, Tendsto f atTop (𝓝 x) := by
  have e m n : dist (f m) (f n) = dist (rk (f m)) (rk (f n)) :=
    dist_of_total (h.elim (fun h => (le_total m n).imp (h ·) (h ·)) fun h => (le_total n m).imp (h ·) (h ·))
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 ?_)
  simp only [e]; refine Metric.cauchySeq_iff.1 ?_
  obtain h | h := h
  · exact (tendsto_atTop_ciSup (fun _ _ l => rk_mono (h l)) ⟨_, forall_mem_range.2 fun _ => rk_mono le_top⟩).cauchySeq
  · exact (tendsto_atTop_ciInf (fun _ _ l => rk_mono (h l)) ⟨_, forall_mem_range.2 fun _ => rk_nonneg _⟩).cauchySeq

theorem exists_limsup {z : ℕ → α} (h : ∀ n, S.P (z n) ∧ S.gap w (z n) ≤ 2⁻¹ ^ n) :
    ∃ x, (S.P x ∧ S.gap w x ≤ 0) ∧ Tendsto (fun n => exc (z n) x) atTop (𝓝 0) := by
  let y (n : ℕ) := partialSups fun m => z (n + m)
  have k n m : S.P (y n m) ∧ S.gap w (y n m) ≤ 2 * 2⁻¹ ^ n - 2⁻¹ ^ (n + m) := by
    induction m with
    | zero => simpa [y, two_mul] using h n
    | succ m i =>
      simp only [y, partialSups_add_one, ← add_assoc] at i ⊢
      exact ⟨S.sup i.1 (h _).1, by linarith [S.gap_sup_le i.1 (h (n + m + 1)).1 w, (h (n + m + 1)).2, i.2, pow_succ (2⁻¹ : ℝ) (n + m)]⟩
  choose u hu using fun n => exists_tendsto (.inl (y n).monotone)
  have le n m : z (n + m) ≤ u n := (le_partialSups (fun m => z (n + m)) m).trans ((y n).monotone.ge_of_tendsto (hu n) m)
  obtain ⟨x, hx⟩ := exists_tendsto (f := u) <| .inr <| antitone_nat_of_succ_le fun n =>
    le_of_tendsto' (hu _) fun m => partialSups_le _ _ _ fun j _ => by rw [add_assoc]; exact le ..
  refine ⟨x, S.gap_of_tendsto hx tendsto_const_nhds (a := fun n => 2 * 2⁻¹ ^ n) ?_ (.of_forall fun n => ?_),
    squeeze_zero (fun _ => exc_nonneg ..) (fun n => (excess_mono₃ (le n 0) le_rfl).trans (excess_le_dist₂ ..)) (tendsto_iff_dist_tendsto_zero.1 hx)⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  · exact (S.isClosed_gap w _).mem_of_tendsto (hu n) (.of_forall fun m => ⟨(k n m).1, (k n m).2.trans (sub_le_self _ (by positivity))⟩)

theorem exists_best (w : ℝ) : ∃ x, IsGreatest {x | S.P x ∧ S.gap w x ≤ 0} x := by
  have ne : {x | S.P x ∧ S.gap w x ≤ 0}.Nonempty := by
    have (n : ℕ) : ∃ x, S.P x ∧ S.gap w x ≤ 2⁻¹ ^ n := by
      by_contra! h
      linarith [S.H_le (w := w) (C := S.H w - 2⁻¹ ^ n) fun x hx => by have := h x hx; unfold gap at this; linarith,
        show (0 : ℝ) < 2⁻¹ ^ n by positivity]
    choose z hz using this
    exact (S.exists_limsup hz).imp fun _ h => h.1
  have bd : BddAbove (rk '' {x | S.P x ∧ S.gap w x ≤ 0}) := ⟨_, forall_mem_image.2 fun _ _ => rk_mono le_top⟩
  obtain ⟨r, -, t, hr⟩ := exists_seq_tendsto_sSup (ne.image rk) bd
  choose z hz e using hr
  obtain ⟨x, hx, t'⟩ := S.exists_limsup fun n => ⟨(hz n).1, (hz n).2.trans (by positivity)⟩
  have l := le_of_tendsto_of_tendsto' t (t'.const_add (rk x)) fun n => e n ▸ rk_le_rk_add_excess ..
  refine ⟨x, hx, fun y hy => sup_eq_left.1 (eq_of_le_of_rk_le le_sup_left ?_).symm⟩
  linarith [le_csSup bd ⟨x ⊔ y, ⟨S.sup hx.1 hy.1, by linarith [S.gap_sup_le hx.1 hy.1 w, hx.2, hy.2]⟩, rfl⟩]

def best (w : ℝ) : α := (S.exists_best w).choose

theorem best_mem (w : ℝ) : S.P (S.best w) := (S.exists_best w).choose_spec.1.1
@[simp] theorem gap_best (w : ℝ) : S.gap w (S.best w) = 0 := (S.exists_best w).choose_spec.1.2.antisymm (S.gap_nonneg (S.best_mem w) w)
theorem H_eq (w : ℝ) : S.H w = S.d (S.best w) + w * rk (S.best w) := sub_eq_zero.1 (S.gap_best w)
theorem le_best (h : S.P x) (g : S.gap w x ≤ 0) : x ≤ S.best w := (S.exists_best w).choose_spec.2 ⟨h, g⟩

theorem best_mono : Monotone S.best := monotone_iff_forall_lt.2 fun v w l => by
  have := S.mul_excess_le_gap_add_gap (S.best_mem v) (S.best_mem w) v w
  simp only [gap_best] at this
  exact excess_eq_zero₂.1 (le_antisymm (by nlinarith) (exc_nonneg ..))

theorem tendsto_best (w : ℝ) : Tendsto S.best (𝓝[≥] w) (𝓝 (S.best w)) := by
  have t : Tendsto (fun n : ℕ => w + 1 / (n + 1)) atTop (𝓝 w) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add w
  have p (n : ℕ) : w < w + 1 / (n + 1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨x, hx⟩ := exists_tendsto (f := fun n => S.best (w + 1 / (n + 1))) (.inr fun m n l => S.best_mono (by gcongr))
  have g := S.gap_of_tendsto hx t (tendsto_const_nhds (x := 0)) (.of_forall fun n => ⟨S.best_mem _, by simp⟩)
  obtain rfl : x = S.best w := (S.le_best g.1 g.2).antisymm (ge_of_tendsto' hx fun n => S.best_mono (p n).le)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hx ε hε).exists
  filter_upwards [Icc_mem_nhdsGE (p n)] with v hv
  rw [dist_comm, dist_of_le (S.best_mono (p n).le)] at hn
  rw [dist_comm, dist_of_le (S.best_mono hv.1)]; linarith [rk_mono (S.best_mono hv.2)]

theorem exists_dist_best (w : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v > w, ∃ η > 0, ∀ x, S.P x → S.gap v x ≤ η → dist x (S.best w) < ε := by
  obtain ⟨u, hu, (l : w < u)⟩ := (((Metric.tendsto_nhds.1 (S.tendsto_best w) _ (half_pos hε)).filter_mono
    (nhdsWithin_mono w Ioi_subset_Ici_self)).and self_mem_nhdsWithin).exists
  refine ⟨(w + u) / 2, by linarith, (u - w) * ε / 8, by nlinarith, fun x hx g => ?_⟩
  have h1 := S.mul_excess_le_gap_add_gap (S.best_mem w) hx w ((w + u) / 2)
  have h2 := S.mul_excess_le_gap_add_gap hx (S.best_mem u) ((w + u) / 2) u
  rw [gap_best] at h1 h2
  have : exc (S.best w) x + exc x (S.best u) ≤ ε / 2 := by nlinarith
  linarith [dist_eq_excess_add_excess x (S.best w), excess_triangle₄ x (S.best u) (S.best w), excess_le_dist₂ (S.best u) (S.best w)]

theorem width_step_le_average {β : Type*} {l : Filter β} {g : β → α → ℝ} {η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (lip : ∀ i x y, g i x ≤ g i y + c * dist x y) (t : ∀ x, S.P x → Tendsto (g · x) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ w x, S.P x → S.d x + g i x + w * rk x ≤ (S.H (w + 2 * c) + S.H (w - 2 * c)) / 2 + η := by
  have tb : TotallyBounded (range fun w => rk (S.best w)) :=
    (totallyBounded_Icc 0 (rk (⊤ : α))).subset (range_subset_iff.2 fun _ => mem_Icc.2 ⟨rk_nonneg _, rk_mono le_top⟩)
  obtain ⟨s, hs, fin, cov⟩ := Metric.finite_approx_of_totallyBounded tb (η / 2 / c) (by positivity)
  choose! u hu using fun r (h : r ∈ s) => mem_range.1 (hs h)
  filter_upwards [fin.eventually_all.2 fun r _ => (t _ (S.best_mem (u r))).eventually_le_const (half_pos hη)] with i hi w x hx
  obtain ⟨r, hr, d⟩ := mem_iUnion₂.1 (cov ⟨w, rfl⟩)
  rw [Metric.mem_ball, ← hu r hr, ← dist_of_total ((le_total ..).imp (S.best_mono ·) (S.best_mono ·)), lt_div_iff₀ hc] at d
  have hy := S.best_mem w
  have h := lip i x (S.best w)
  rw [dist_eq_rk] at h
  have := congrArg (w * ·) (rk_sup_add_inf x (S.best w))
  linarith [lip i (S.best w) (S.best (u r)), hi r hr, S.le_H (S.sup hx hy) (w + 2 * c), S.le_H (S.inf hx hy) (w - 2 * c), S.super hx hy,
    S.le_H hx w, S.H_eq w]

theorem width_steps_sum_le (a : α) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ ∀ p : ℕ → α → ℝ,
    (∀ i x, 0 ≤ p i x) → (∀ i x y, p i x ≤ p i y + b / n * exc x y) →
    (∀ x, S.P x → Tendsto (p · x) atTop (𝓝 (b / n * exc x a))) →
    (∀ (s : Finset ℕ) x y, S.P x → S.P y →
      ∑ i ∈ s, (p i (x ⊔ y) + p i (x ⊓ y) - p i x - p i y) ≤ S.d (x ⊔ y) + S.d (x ⊓ y) - S.d x - S.d y) →
    ∃ s : Finset ℕ, s.card = n ∧ ∀ w x, S.P x → S.d x - ∑ i ∈ s, p i x + w * rk x ≤ (S.price a b).H w + ε := by
  set M := rk (⊤ : α) ^ 2 / ε with hM
  obtain ⟨n, big, hn⟩ := (((tendsto_const_div_atTop_nhds_zero_nat ((4 * M + 1) * b ^ 2)).eventually_le_const (half_pos hε)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨n, hn, fun p p0 lip t sub => ?_⟩
  have hc : 0 < b / n := by positivity
  have nc : n * (b / n) = b := by field_simp
  replace big : n * ((4 * M + 1) * (b / n) ^ 2) ≤ ε / 2 := le_trans (le_of_eq (by field_simp)) big
  generalize b / n = c at *
  suffices ∀ k ≤ n, ∃ s : Finset ℕ, s.card = k ∧ ∀ v w x, S.P x → S.d x - (∑ i ∈ s, p i x + (b - k * c) * exc x a) + w * rk x ≤
      (S.price a b).H v + ε / 2 + M * (w - v) ^ 2 + k * ((4 * M + 1) * c ^ 2) from
    (this n le_rfl).imp fun s h => ⟨h.1, fun w x hx => by have := h.2 w w x hx; rw [nc] at this; linarith⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨∅, rfl, fun v w x hx => ?_⟩
    have h : S.d x - |b| * exc x a + _ ≤ _ := ((S.price a b).le_H hx w).trans ((S.price a b).H_le_add v w)
    have : |w - v| * rk (⊤ : α) ≤ ε / 2 + M * |w - v| ^ 2 := by
      rw [hM]; field_simp; nlinarith [sq_nonneg (|w - v| * rk (⊤ : α) - ε), sq_nonneg (|w - v| * rk (⊤ : α))]
    rw [abs_of_pos hb] at h; rw [sq_abs] at this
    simp only [Finset.sum_empty, Nat.cast_zero]; linarith
  | succ k ih =>
    obtain ⟨s, rfl, hs⟩ := ih (by omega)
    have left : 0 ≤ b - s.card * c := by rw [← nc, sub_nonneg]; gcongr; omega
    have cont i : Continuous (p i) := (LipschitzWith.of_le_add_mul' c fun x y => (lip i x y).trans (by grw [excess_le_dist₂])).continuous
    let T := S.subContinuous (fun x => ∑ i ∈ s, p i x + (b - s.card * c) * exc x a) (by (have fRule := @continuous_excess₃; fun_prop))
      (fun x => add_nonneg (Finset.sum_nonneg fun i _ => p0 i x) (mul_nonneg left (exc_nonneg ..))) fun {x y} hx hy => by
        have := sub s x y hx hy
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
        nlinarith [excess_submodular₃ x y a]
    obtain ⟨i, hi, new⟩ := ((T.width_step_le_average (g := fun i x => c * exc x a - p i x) (l := atTop) hc (pow_pos hc 2)
      (fun i x y => by nlinarith [lip i y x, excess_triangle₄ x y a, dist_eq_excess_add_excess x y])
      fun x hx => by simpa using (t x hx).const_sub (c * exc x a)).and (Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem)).exists
    refine ⟨insert i s, by simp [new], fun v w x hx => ?_⟩
    have h : S.d x - _ + _ + _ ≤ _ := hi w x hx
    have h1 := T.H_le (hs v (w + 2 * c))
    have h2 := T.H_le (hs v (w - 2 * c))
    rw [Finset.sum_insert new]; push_cast; linarith

end Super
end GaussianFoundations
end
end

-- CurveSquare/Smoothing/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Filter Topology
variable {L : Lin} [World L] {ι : Type} [Finite ι] {A A' X Y Y' : L.Sub ι} {b c v w ε : ℝ}

theorem le_h0' (hX : Bdl X) (l : Y ≤ X) (l' : X ≤ A) (w : ℝ) : ht Y - ht X + w * (rk X - rk Y) ≤ h0 Y A w := by
  refine le_csSup ⟨ht Y + |w| * rk (⊤ : L.Sub ι) - w * rk Y, Set.forall_mem_image.2 fun X h => ?_⟩ ⟨X, ⟨hX, l, l'⟩, by simp; ring⟩
  simp only [deg_zero]; linarith [Super.mul_rk_le w X, ht_nonneg h.1]

theorem h0_le' (hY : Bdl Y) (l : Y ≤ A) (h : ∀ X, Bdl X → Y ≤ X → X ≤ A → ht Y - ht X + w * (rk X - rk Y) ≤ c) : h0 Y A w ≤ c :=
  csSup_le ⟨_, Y, ⟨hY, le_rfl, l⟩, rfl⟩ <| Set.forall_mem_image.2 fun X k => by simp only [deg_zero]; linarith [h X k.1 k.2.1 k.2.2]

theorem le_h0_bot (hX : Bdl X) (l : X ≤ A) (w : ℝ) : -ht X + w * rk X ≤ h0 ⊥ A w := by simpa using le_h0' hX bot_le l w

theorem h0_bot_le_of (h : ∀ X, Bdl X → X ≤ A → -ht X + w * rk X ≤ c) : h0 ⊥ A w ≤ c := h0_le' (by simp) bot_le (by simpa using h)

@[simp] theorem h0_bot_nonneg (A : L.Sub ι) (w : ℝ) : 0 ≤ h0 ⊥ A w := by simpa using le_h0_bot Bdl.bot (bot_le (a := A)) w

theorem h0_mono' (hY : Bdl Y) (l : Y ≤ A) (l' : A ≤ A') (h : v ≤ w) : h0 Y A v ≤ h0 Y A' w :=
  h0_le' hY l fun X hX k k' => le_trans (by have := sub_nonneg.2 (rk_mono k); gcongr) (le_h0' hX k (k'.trans l') w)

theorem h0_bot_mono (l : A ≤ A') (h : v ≤ w) : h0 ⊥ A v ≤ h0 ⊥ A' w := h0_mono' (by simp) bot_le l h

theorem h0_le_add' (A : L.Sub ι) (l : v ≤ w) : h0 ⊥ A w ≤ h0 ⊥ A v + (w - v) * rk A :=
  h0_bot_le_of fun X hX k => by nlinarith [le_h0_bot hX k v, rk_mono k]

theorem h0_of_nonpos (A : L.Sub ι) (l : w ≤ 0) : h0 ⊥ A w = 0 :=
  (h0_bot_le_of fun X hX _ => by nlinarith [ht_nonneg hX, rk_nonneg X]).antisymm (by simp)

theorem h0_bot_le' (A : L.Sub ι) (l : 0 ≤ w) : h0 ⊥ A w ≤ w * rk A := by simpa [h0_of_nonpos] using h0_le_add' A l

theorem h0_subadd' (h : IsSubbundlePair Y' Y) (l : Y' ≤ A) (w : ℝ) : h0 Y' A w ≤ h0 Y' (A ⊓ Y) w + h0 Y (A ⊔ Y) w :=
  h0_le' h.1 l fun X hX k k' => by
    linarith [le_h0' (Bdl.inf hX h.2) (le_inf k h.3) (inf_le_inf_right Y k') w, le_h0' (Bdl.sup hX h.2) le_sup_right (sup_le_sup_right k' Y) w,
      ht_sup_add_inf hX h.2, congrArg (w * ·) (rk_sup_add_inf X Y)]

theorem h0_perm' (g) (A : L.Sub ι) (w : ℝ) : h0 ⊥ (perm g A) w = h0 ⊥ A w := by
  have k g (A : L.Sub ι) : h0 ⊥ A w ≤ h0 ⊥ (perm g A) w := h0_bot_le_of fun X hX l => by
    simpa [ht_perm g hX] using le_h0_bot ((subbundle_perm_iff g).2 hX) ((perm g).le_iff.2 l) w
  exact le_antisymm (by simpa using k g⁻¹ (perm g A)) (k g A)

def inside (A : L.Sub ι) : Super (L.Sub ι) where
  P X := Bdl X ∧ X ≤ A
  d X := -ht X
  nonempty := ⟨⊥, by simp⟩
  sup h k := ⟨Bdl.sup h.1 k.1, sup_le h.2 k.2⟩
  inf h k := ⟨Bdl.inf h.1 k.1, inf_le_of_left_le h.2⟩
  super h k := by linarith [ht_sup_add_inf h.1 k.1]
  bounded := ⟨0, fun _ h => neg_nonpos.2 (ht_nonneg h.1)⟩
  closed c := by
    convert (Degrees.closed (L := L) (ι := ι) (-c)).inter (isClosed_Iic (a := A)) using 1
    ext; simp [le_neg (a := c), and_right_comm]

@[simp] theorem inside_H (A : L.Sub ι) : (inside A).H = h0 ⊥ A :=
  funext fun w => le_antisymm (Super.H_le _ fun _ h => le_h0_bot h.1 h.2 w) (h0_bot_le_of fun _ h l => (inside A).le_H ⟨h, l⟩ w)

theorem continuous_h0' (A : L.Sub ι) : Continuous (h0 ⊥ A) := inside_H A ▸ Super.continuous_H _

def peak (A : L.Sub ι) : ℝ → L.Sub ι := (inside A).best

theorem subbundle_peak (A : L.Sub ι) (w : ℝ) : Bdl (peak A w) := ((inside A).best_mem w).1
theorem peak_le (A : L.Sub ι) (w : ℝ) : peak A w ≤ A := ((inside A).best_mem w).2
theorem peak_mono (A : L.Sub ι) : Monotone (peak A) := (inside A).best_mono
theorem h0_eq_peak (A : L.Sub ι) (w : ℝ) : h0 ⊥ A w = -ht (peak A w) + w * rk (peak A w) := inside_H A ▸ (inside A).H_eq w

theorem le_peak (hX : Bdl X) (l : X ≤ A) (h : h0 ⊥ A w ≤ -ht X + w * rk X) : X ≤ peak A w :=
  (inside A).le_best ⟨hX, l⟩ (by rw [Super.gap, inside_H]; exact sub_nonpos.2 h)

theorem h0_peak (A : L.Sub ι) (l : v ≤ w) : h0 ⊥ (peak A w) v = h0 ⊥ A v :=
  (h0_bot_mono (peak_le ..) le_rfl).antisymm ((h0_eq_peak ..).trans_le (le_h0_bot (subbundle_peak ..) (peak_mono A l) v))

theorem subbundle_of_h0_bound (h : ∀ᶠ w in atTop, w * rk A - c ≤ h0 ⊥ A w) : Bdl A ∧ ht A ≤ c :=
  bdl_and_height_le_of_approximation fun ε hε => by
    obtain ⟨w, h, p, l⟩ := (h.and ((eventually_gt_atTop 0).and (eventually_ge_atTop (c / ε)))).exists
    rw [h0_eq_peak] at h; rw [div_le_iff₀ hε] at l
    refine ⟨peak A w, subbundle_peak .., ?_, by nlinarith [rk_mono (peak_le A w)]⟩
    rw [dist_of_le (peak_le ..)]; nlinarith [ht_nonneg (subbundle_peak A w)]

theorem tendsto_sub_h0 (h : Bdl A) : Tendsto (fun w => w * rk A - h0 ⊥ A w) atTop (𝓝 (ht A)) := by
  convert (tendsto_h1 (isSubbundlePair_bot h)).const_sub (ht A) using 2 with w
  · have := h0_sub_h1 ⊥ A w; simp only [ht_bot, rk_bot] at this; linarith
  · simp

theorem ht_of_h0 {κ : Type} [Finite κ] {B : L.Sub κ} (h : Bdl A) (r : rk B = c * rk A) (e : ∀ w, h0 ⊥ B w = c * h0 ⊥ A w) :
    Bdl B ∧ ht B = c * ht A := by
  have t : Tendsto (fun w => w * rk B - h0 ⊥ B w) atTop (𝓝 (c * ht A)) := ((tendsto_sub_h0 h).const_mul c).congr fun w => by rw [r, e]; ring
  have k := (subbundle_of_h0_bound (A := B) ((t.eventually_le_const (lt_add_one _)).mono fun _ => sub_le_comm.1)).1
  exact ⟨k, tendsto_nhds_unique (tendsto_sub_h0 k) t⟩

def hp (b : ℝ) (A : L.Sub ι) : ℝ → ℝ := ((inside ⊤).price A b).H

def smoothing (b : ℝ) (A : L.Sub ι) : ℝ → L.Sub ι := ((inside ⊤).price A b).best

theorem le_hp (h : Bdl X) (b : ℝ) (A : L.Sub ι) (w : ℝ) : -ht X - |b| * exc X A + w * rk X ≤ hp b A w :=
  ((inside ⊤).price A b).le_H ⟨h, le_top⟩ w

theorem hp_le (h : ∀ X, Bdl X → -ht X - |b| * exc X A + w * rk X ≤ c) : hp b A w ≤ c := Super.H_le _ fun X k => h X k.1
theorem subbundle_smoothing (b : ℝ) (A : L.Sub ι) (w : ℝ) : Bdl (smoothing b A w) := (((inside ⊤).price A b).best_mem w).1

theorem hp_eq (b : ℝ) (A : L.Sub ι) (w : ℝ) :
    hp b A w = -ht (smoothing b A w) - |b| * exc (smoothing b A w) A + w * rk (smoothing b A w) := Super.H_eq ..

theorem le_smoothing (hX : Bdl X) (h : hp b A w ≤ -ht X - |b| * exc X A + w * rk X) : X ≤ smoothing b A w :=
  ((inside ⊤).price A b).le_best ⟨hX, le_top⟩ (sub_nonpos.2 h)

theorem smoothing_mono (b : ℝ) (A : L.Sub ι) : Monotone (smoothing b A) := Super.best_mono _
theorem tendsto_smoothing_right (b : ℝ) (A : L.Sub ι) (w : ℝ) : Tendsto (smoothing b A) (𝓝[≥] w) (𝓝 (smoothing b A w)) := Super.tendsto_best ..

theorem hp_le_hp_add_mul_exc (b : ℝ) (A A' : L.Sub ι) (w : ℝ) : hp b A w ≤ hp b A' w + |b| * exc A A' :=
  hp_le fun X h => by nlinarith [le_hp h b A' w, excess_triangle₄ X A A', abs_nonneg b]

theorem h0_le_hp (b : ℝ) (A : L.Sub ι) (w : ℝ) : h0 ⊥ A w ≤ hp b A w :=
  h0_bot_le_of fun X h l => by simpa [excess_eq_zero₂.2 l] using le_hp h b A w

theorem smoothing_anti (A : L.Sub ι) (w : ℝ) (l : |b| ≤ |c|) : smoothing c A w ≤ smoothing b A w := by
  have hX := subbundle_smoothing c A w; have hY := subbundle_smoothing b A w; have e := hp_eq b A w; have e' := hp_eq c A w
  refine le_sup_left.trans (le_smoothing (Bdl.sup hX hY) ?_)
  generalize smoothing c A w = X, smoothing b A w = Y at *
  linarith [le_hp (Bdl.inf hX hY) c A w, ht_sup_add_inf hX hY, congrArg (w * ·) (rk_sup_add_inf X Y),
    mul_le_mul_of_nonneg_left (Super.excess_submodular₃ X Y A) (abs_nonneg b),
    mul_le_mul_of_nonneg_left (excess_mono₃ (inf_le_left : X ⊓ Y ≤ X) (le_refl A)) (sub_nonneg.2 l)]

private theorem limit (A : L.Sub ι) (w : ℝ) : ∃ X, Tendsto (fun n : ℕ => smoothing n A w) atTop (𝓝 X) ∧ X ≤ A ∧
    ∀ c, (∀ n : ℕ, c ≤ hp n A w) → Bdl X ∧ ht X ≤ w * rk X - c := by
  obtain ⟨X, t⟩ := Super.exists_tendsto (f := fun n : ℕ => smoothing n A w) (.inr fun m n l => smoothing_anti A w (by simpa))
  refine ⟨X, t, excess_eq_zero₂.1 (le_antisymm ?_ (by simp)), fun c h => bdl_and_height_le_of_tendsto t ((((continuous_rk.tendsto _).comp t).const_mul w).sub_const c)
    (.of_forall fun n => ⟨subbundle_smoothing .., ?_⟩)⟩
  · refine le_of_tendsto_of_tendsto (((continuous_excess₃ continuous_id (continuous_const (y := A))).tendsto X).comp t)
      (tendsto_const_div_atTop_nhds_zero_nat (|w| * rk (⊤ : L.Sub ι))) ((eventually_gt_atTop 0).mono fun n p => ?_)
    have := h0_le_hp n A w
    rw [hp_eq, Nat.abs_cast] at this
    dsimp only [Function.comp, id]; rw [le_div_iff₀ (by simpa)]
    linarith [h0_bot_nonneg A w, ht_nonneg (subbundle_smoothing n A w), Super.mul_rk_le w (smoothing n A w)]
  · dsimp only [Function.comp]; linarith [h n, hp_eq n A w, mul_nonneg (abs_nonneg (n : ℝ)) (exc_nonneg (smoothing n A w) A)]

theorem exists_hp_le (A : L.Sub ι) (w : ℝ) (hε : 0 < ε) : ∃ b, hp b A w ≤ h0 ⊥ A w + ε := by
  by_contra! h
  obtain ⟨X, -, l, k⟩ := limit A w
  replace k := k _ fun n => (h n).le
  linarith [le_h0_bot k.1 l w, k.2]

theorem peak_le_smoothing (b : ℝ) (A : L.Sub ι) (w : ℝ) : peak A w ≤ smoothing b A w := by
  have hX := subbundle_peak A w; have hY := subbundle_smoothing b A w; have e := hp_eq b A w; have e' := h0_eq_peak A w; have l := peak_le A w
  refine le_sup_left.trans (le_smoothing (Bdl.sup hX hY) ?_)
  generalize peak A w = X, smoothing b A w = Y at *
  linarith [le_h0_bot (Bdl.inf hX hY) (inf_le_of_left_le l) w, ht_sup_add_inf hX hY, congrArg (w * ·) (rk_sup_add_inf X Y),
    mul_le_mul_of_nonneg_left (excess_eq_zero₂.2 l ▸ excess_sup_le₂ X Y A) (abs_nonneg b)]

theorem tendsto_smoothing (A : L.Sub ι) (w : ℝ) : Tendsto (fun n : ℕ => smoothing n A w) atTop (𝓝 (peak A w)) := by
  obtain ⟨X, t, l, k⟩ := limit A w
  replace k := k _ fun n => h0_le_hp n A w
  rwa [(le_peak k.1 l (w := w) (by linarith [k.2])).antisymm (ge_of_tendsto' t fun n => peak_le_smoothing ..)] at t

theorem hp_perm (g) (b : ℝ) (A : L.Sub ι) (w : ℝ) : hp b (perm g A) w = hp b A w := by
  have k g (A : L.Sub ι) : hp b A w ≤ hp b (perm g A) w := hp_le fun X hX => by simpa [ht_perm g hX] using le_hp ((subbundle_perm_iff g).2 hX) b (perm g A) w
  exact le_antisymm (by simpa using k g⁻¹ (perm g A)) (k g A)

theorem perm_smoothing (g) (b : ℝ) (A : L.Sub ι) (w : ℝ) : perm g (smoothing b A w) = smoothing b (perm g A) w := by
  have k g (A : L.Sub ι) : perm g (smoothing b A w) ≤ smoothing b (perm g A) w :=
    le_smoothing ((subbundle_perm_iff g).2 (subbundle_smoothing ..)) (by rw [hp_perm, hp_eq]; simp [ht_perm g (subbundle_smoothing ..)])
  exact (k g A).antisymm (by simpa using (perm g).le_iff.2 (k g⁻¹ (perm g A)))

theorem on_smoothing {S} (h : On S A) (b w : ℝ) : On S (smoothing b A w) :=
  Exists.imp (fun _ k => ⟨k.1, k.2.1, fun g hg => by rw [perm_smoothing, k.2.2 g hg]⟩) h

theorem on_peak {S} (h : On S A) (w : ℝ) : On S (peak A w) := On.of_tendsto (tendsto_smoothing A w) (.of_forall fun _ => on_smoothing h ..)

def SmoothingHypothesisPrice (L : Lin) [World L] : Prop := ∀ {Y' Y A X : L.Sub Unit}, IsSubbundlePair Y' Y → Indep Y' A → Indep Y A → Y' ≤ X → X ≤ Y → ∀ b v w,
  h0 Y' X (v + w) ≤ h0 Y' Y v + (rk Y - rk Y') * hp b A w + |b| * exc X (Y' ⊔ A)

theorem SmoothingHypothesisPrice.near (p : SmoothingHypothesisPrice L) (A : L.Sub Unit) (w : ℝ) (hε : 0 < ε) : ∃ b > 0, ∀ {Y' Y X : L.Sub Unit}, IsSubbundlePair Y' Y → Indep Y' A →
    Indep Y A → Y' ≤ X → X ≤ Y → ∀ v, h0 Y' X (v + w) ≤ h0 Y' Y v + (rk Y - rk Y') * (h0 ⊥ A w + ε) + b * exc X (Y' ⊔ A) := by
  obtain ⟨b, hb⟩ := exists_hp_le A w hε
  refine ⟨|b| + 1, by positivity, fun {Y' Y X} h i' i l' l v => ?_⟩
  nlinarith [p h i' i l' l b v w, rk_mono h.3, exc_nonneg X (Y' ⊔ A)]

theorem SmoothingHypothesisPrice.h0_le (p : SmoothingHypothesisPrice L) {Y' Y A X : L.Sub Unit} (h : IsSubbundlePair Y' Y) (i' : Indep Y' A) (i : Indep Y A) (l' : Y' ≤ X) (l : X ≤ Y)
    (k : X ≤ Y' ⊔ A) (v w : ℝ) : h0 Y' X (v + w) ≤ h0 Y' Y v + (rk Y - rk Y') * h0 ⊥ A w :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨b, -, hb⟩ := p.near A w hε
    have := hb h i' i l' l v
    rw [excess_eq_zero₂.2 k] at this; nlinarith [rk_le_one Y, rk_nonneg Y']

end GaussianFoundations.Rules
end
end

-- Limit/Defs.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι : Type} [Finite ι]

def Tame {L : I → Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] (𝒰 : Ultrafilter I) (c : I → ℝ) (X : ∀ n, (L n).Sub ι) : Prop :=
  ∀ ε > 0, ∃ C, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z / c n ≤ C

structure Limit (𝒰 : Ultrafilter I) (L : I → Lin) (c : I → ℝ) (L' : Lin)
    [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L'] where
  pos (n) : 0 < c n
  To {ι : Type} [Finite ι] (X : ∀ n, (L n).Sub ι) (Y : L'.Sub ι) : Prop
  to_top {ι : Type} [Finite ι] : To (ι := ι) (fun _ => ⊤) ⊤
  to_inf {ι : Type} [Finite ι] {X X' Y Y'} : To (ι := ι) X Y → To X' Y' → To (fun n => X n ⊓ X' n) (Y ⊓ Y')
  to_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} : To X Y → To (fun n => (X n).map f) (Y.map f)
  to_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} : To X Y → To (fun n => (X n).comap f) (Y.comap f)
  to_congr {ι : Type} [Finite ι] {X X' Y} : To (ι := ι) X Y → Tendsto (fun n => dist (X' n) (X n)) 𝒰 (𝓝 0) → To X' Y
  exists_to {ι : Type} [Finite ι] (Y : L'.Sub ι) : ∃ X, To X Y
  tendsto_rk {ι : Type} [Finite ι] {X Y} : To (ι := ι) X Y → Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y))
  ht_le_iff {ι : Type} [Finite ι] {X Y} {C : ℝ} : To (ι := ι) X Y →
    (Bdl Y ∧ ht Y ≤ C ↔ ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z / c n ≤ C + ε)
  term (n) : L'.Div →ₗ[ℝ] (L n).Div
  term_sup (n D E) : term n (D ⊔ E) = term n D ⊔ term n E
  div_ext {D E} : (∀ n, term n D = term n E) → D = E
  exists_div (D : ∀ n, (L n).Div) {C : ℝ} : (∀ᶠ n in 𝒰, ddeg |D n| / c n ≤ C) → ∃ D', ∀ n, term n D' = D n
  tendsto_divisorDegree (D) : Tendsto (fun n => ddeg (term n D) / c n) 𝒰 (𝓝 (ddeg D))
  tendsto_vol {ι : Type} [Finite ι] (D : ι → L'.Div) {X Y} : To X Y →
    Tendsto (fun n => vol (fun i => term n (D i)) (X n) / c n) 𝒰 (𝓝 (vol D Y))

structure Limit.Best {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)]
    [Ranked L'] [Degrees L'] (Λ : Limit 𝒰 L c L') (X : ∀ n, (L n).Sub ι) (Y : L'.Sub ι) : Prop where
  lim : Λ.To X Y
  bdl (n) : Bdl (X n)
  tendsto_ht : Tendsto (fun n => ht (X n) / c n) 𝒰 (𝓝 (ht Y))

structure EquivariantLimit (𝒰 : Ultrafilter I) (L : I → Lin) (c : I → ℝ) (L' : Lin)
    [∀ n, Sited (L n)] [∀ n, Degrees (L n)] [Sited L'] [Degrees L'] extends Limit 𝒰 L c L' where
  to_perm {ι : Type} [Finite ι] (g) {X Y} : To (ι := ι) X Y → To (fun n => perm g (X n)) (perm g Y)
  exists_to_on {ι : Type} [Finite ι] (Y : L'.Sub ι) : ∃ X, ∃ S : Set Site, To X Y ∧ S.Countable ∧ ∀ n, On S (X n)
  exists_lim_of_on {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι} {S : Set Site} : S.Countable → (∀ n, On S (X n)) → Tame 𝒰 c X → ∃ Y, To X Y

structure ModelUltralimit (𝒰 : Ultrafilter ℕ) (L : ℕ → Lin) (c : ℕ → ℝ) (L' : Lin) [∀ n, World (L n)] [World L']
    extends EquivariantLimit 𝒰 L c L' where
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop

structure Ext (L L' : Lin) [Sited L] [Degrees L] [Sited L'] [Degrees L'] extends Emb L L' where
  bdl_iff {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl (toFun X) ↔ Bdl X
  ht_eq {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → ht (toFun X) = ht X
  div : L.Div →ₗ[ℝ] L'.Div
  div_sup (D E) : div (D ⊔ E) = div D ⊔ div E
  divisorDegree_div (D) : ddeg (div D) = ddeg D
  vol_eq {ι : Type} [Finite ι] (D : ι → L.Div) (X : L.Sub ι) : vol (fun i => div (D i)) (toFun X) = vol D X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

instance {L L' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L'] :
    CoeFun (Ext L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

def Limit.Bound {L : Lin} [Ranked L] [Degrees L] (D : ι → L.Div) (w a : ℝ) (R' R : L.Sub ι) (m : ℝ) : Prop :=
  ∀ X, Bdl X → deg D X + w * rk X ≤ m + a * (exc X R + exc R' X)

section
variable {L L' : Lin} [Sited L] [Degrees L] [Sited L'] [Degrees L']

def Ext.Keeps (φ : Ext L L') : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w a m⦄ ⦃R' R : L.Sub ι⦄, 0 ≤ a →
  Limit.Bound D w a R' R m → Limit.Bound (fun i => φ.div (D i)) w a (φ R') (φ R) m

structure Emb.IsConstant (ψ : Emb L L') : Prop where
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : ψ (perm g X) = perm g (ψ X)
  neutral {ι : Type} [Finite ι] (X : L.Sub ι) : Bdl (ψ X) ∧ ht (ψ X) = 0

def Ext.Natural (φ : Ext L L') : Prop := ∀ (K : Lin) [World K] (ψ : Emb L K), ψ.IsConstant →
  ∃ (K' : Lin) (_ : World K') (χ : Ext K K') (ψ' : Emb L' K'), χ.Keeps ∧ ((Neutral : Class K).HasSwaps → (Neutral : Class K').HasSwaps) ∧
    ψ'.IsConstant ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ψ' (φ X) = χ (ψ X)

structure Ext.Conservative (φ : Ext L L') : Prop where
  slopes {ι : Type} [Finite ι] {D : ι → L.Div} {Y' Y : L.Sub ι} {w m : ℝ} : Bdl Y' → Bdl Y → Y' ≤ Y →
    (∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X + w * rk X ≤ m) →
      ∀ X, Bdl X → φ Y' ≤ X → X ≤ φ Y → deg (fun i => φ.div (D i)) X + w * rk X ≤ m
  hull {ι : Type} [Finite ι] {R : L.Sub ι} {a m : ℝ} : 0 ≤ a → (∀ X, Bdl X ∧ ht X = 0 → rk X - a * exc X R ≤ m) →
    ∀ X, Bdl X ∧ ht X = 0 → rk X - a * exc X (φ R) ≤ m
  keeps : φ.Keeps
  natural : φ.Natural

end

structure Factor {L : Lin} [Sited L] [Degrees L] (S : Set Site) (E' E : L.Sub Unit) where
  down : Lax L L
  down_induced {ι : Type} [Finite ι] (X : L.Sub ι) : down (X ⊓ E.pow ι ⊔ E'.pow ι) = down X
  down_inf {ι : Type} [Finite ι] {X : L.Sub ι} (Y) : E'.pow ι ≤ X → down (X ⊓ Y) = down X ⊓ down Y
  down_sup {ι : Type} [Finite ι] {X : L.Sub ι} (Y) : X ≤ E.pow ι → down (X ⊔ Y) = down X ⊔ down Y
  down_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : X ≤ E.pow ι → down (X.map f) = (down X).map f
  down_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : E'.pow κ ≤ X → down (X.comap f) = (down X).comap f
  rk_down {ι : Type} [Finite ι] (X : L.Sub ι) : rk (down X) = exc (X ⊓ E.pow ι) (E'.pow ι) / (rk E - rk E')
  ht_down {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (down X) ∧ ht (down X) ≤ ht X / (rk E - rk E')
  le_ht_down {ι : Type} [Finite ι] {X : L.Sub ι} : E'.pow ι ≤ X → X ≤ E.pow ι → Bdl (down X) →
    Bdl X ∧ ht X / (rk E - rk E') ≤ ht (down X)
  down_off {ι : Type} [Finite ι] {Y : L.Sub ι} : On Sᶜ Y → down Y = Y
  down_perm {ι : Type} [Finite ι] {g : Equiv.Perm Site} (X : L.Sub ι) : (∀ s ∈ S, g s = s) → down (perm g X) = perm g (down X)

class HasLimits : Prop where
  out (𝒰 : Ultrafilter ℕ) (L : ℕ → Lin) [∀ n, World (L n)] (c : ℕ → ℝ) : (𝒰 : Filter ℕ) ≤ atTop → (∀ n, 0 < c n) →
    ∃ (L' : Lin) (_ : World L'), Nonempty (ModelUltralimit 𝒰 L c L')

class HasFactors : Prop where
  out {L : Lin} [World L] {E' E : L.Sub Unit} : E' < E → Bdl E' ∧ ht E' = 0 → Bdl E ∧ ht E = 0 →
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (S : Set Site),
      φ.Conservative ∧ S.Countable ∧ On S (φ E') ∧ On S (φ E) ∧ Nonempty (Factor S (φ E') (φ E))

end GaussianFoundations
end
end

-- Limit/Basic.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin} {C : ℝ}
  {X X' : ∀ n, (L n).Sub ι} {Y Y' : L'.Sub ι}

section
variable [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L'] {Λ : Limit 𝒰 L c L'}

theorem Tame.of_ht_le (h : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) / c n ≤ C) : Tame 𝒰 c X :=
  fun _ e => ⟨C, h.mono fun n h => ⟨X n, h.1, by simpa using e.le, h.2⟩⟩

theorem Tame.of_near (h : ∀ ε > 0, ∃ X' : ∀ n, (L n).Sub ι, Tame 𝒰 c X' ∧ ∀ᶠ n in 𝒰, dist (X' n) (X n) ≤ ε) : Tame 𝒰 c X := fun ε e => by
  obtain ⟨X', t, d⟩ := h _ (half_pos e)
  obtain ⟨C, h⟩ := t _ (half_pos e)
  refine ⟨C, ?_⟩
  filter_upwards [d, h] with n d ⟨Z, b, d', h⟩
  exact ⟨Z, b, by linarith [dist_triangle Z (X' n) (X n)], h⟩

namespace Limit

theorem to_bot (Λ : Limit 𝒰 L c L') : Λ.To (ι := ι) (fun _ => ⊥) ⊥ := by
  have e (L : Lin) : map (0 : Mat ι ι) (⊤ : L.Sub ι) = ⊥ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [eq_comm]
  simpa only [e] using Λ.to_map (0 : Mat ι ι) Λ.to_top

namespace To

protected theorem inf (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => X n ⊓ X' n) (Y ⊓ Y') := Λ.to_inf h h'
protected theorem map (h : Λ.To X Y) (f : Mat ι κ) : Λ.To (fun n => (X n).map f) (Y.map f) := Λ.to_map f h
protected theorem comap (h : Λ.To X Y) (f : Mat κ ι) : Λ.To (fun n => (X n).comap f) (Y.comap f) := Λ.to_comap f h
protected theorem prod {X'} {Y' : L'.Sub κ} (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => (X n).prod (X' n)) (Y.prod Y') :=
  (h.comap _).inf (h'.comap _)
protected theorem sup (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => X n ⊔ X' n) (Y ⊔ Y') := by
  simp only [Lin.Sub.sup_eq_map]; exact (h.prod h').map _

protected theorem finsetInf {β : Type*} {s : Finset β} {X : β → ∀ n, (L n).Sub ι} {Y} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n => s.inf (X · n)) (s.inf Y) := by
  induction s using Finset.cons_induction with
  | empty => exact Λ.to_top
  | cons a s _ ih => simp only [Finset.inf_cons]; exact (h a (by simp)).inf (ih fun a m => h a (by simp [m]))

protected theorem finsetSup {β : Type*} {s : Finset β} {X : β → ∀ n, (L n).Sub ι} {Y} (h : ∀ a ∈ s, Λ.To (X a) (Y a)) :
    Λ.To (fun n => s.sup (X · n)) (s.sup Y) := by
  induction s using Finset.cons_induction with
  | empty => exact Λ.to_bot
  | cons a s _ ih => simp only [Finset.sup_cons]; exact (h a (by simp)).sup (ih fun a m => h a (by simp [m]))

protected theorem inter {X : α → ∀ n, (L n).Sub ι} {Y} (h : ∀ a, Λ.To (X a) (Y a)) : Λ.To (fun n => inter (X · n)) (inter Y) :=
  To.finsetInf fun a _ => h a
protected theorem pi {X : α → ∀ n, (L n).Sub ι} {Y} (h : ∀ a, Λ.To (X a) (Y a)) : Λ.To (fun n => Lin.Sub.pi (X · n)) (Lin.Sub.pi Y) :=
  To.inter fun a => (h a).comap _
protected theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a n, (L n).Sub (ι a)} {Y : ∀ a, L'.Sub (ι a)} (h : ∀ a, Λ.To (X a) (Y a)) :
    Λ.To (fun n => sigma (X · n)) (sigma Y) := To.inter fun a => (h a).comap _
protected theorem reindex (h : Λ.To X Y) (e : ι ≃ κ) : Λ.To (fun n => (X n).reindex e) (Y.reindex e) := h.comap _
protected theorem left (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).left κ) (Y.left κ) := To.inter fun _ => h.comap _
protected theorem right (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).right κ) (Y.right κ) := To.inter fun _ => h.comap _
protected theorem pow {X} {Y : L'.Sub Unit} (h : Λ.To X Y) (κ : Type) [Finite κ] : Λ.To (fun n => (X n).pow κ) (Y.pow κ) :=
  To.inter fun _ => h.comap _
protected theorem tens {X'} {Y' : L'.Sub κ} (h : Λ.To X Y) (h' : Λ.To X' Y') : Λ.To (fun n => (X n).tens (X' n)) (Y.tens Y') :=
  (h.left _).inf (h'.right _)

theorem congr_dist (h : Λ.To X Y) (e : Tendsto (fun n => dist (X' n) (X n)) 𝒰 (𝓝 0)) : Λ.To X' Y := Λ.to_congr h e
theorem congr (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, X n = X' n) : Λ.To X' Y :=
  h.congr_dist (tendsto_const_nhds.congr' (e.mono fun n e => by simp [e]))

theorem tendsto_rk (h : Λ.To X Y) : Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y)) := Λ.tendsto_rk h
theorem tendsto_excess₂ (h : Λ.To X Y) (h' : Λ.To X' Y') : Tendsto (fun n => exc (X n) (X' n)) 𝒰 (𝓝 (exc Y Y')) :=
  (h.sup h').tendsto_rk.sub h'.tendsto_rk
theorem tendsto_dist (h : Λ.To X Y) (h' : Λ.To X' Y') : Tendsto (fun n => dist (X n) (X' n)) 𝒰 (𝓝 (dist Y Y')) :=
  (h.tendsto_excess₂ h').add (h'.tendsto_excess₂ h)
theorem dist_zero (h : Λ.To X Y) (h' : Λ.To X' Y) : Tendsto (fun n => dist (X n) (X' n)) 𝒰 (𝓝 0) := by simpa using h.tendsto_dist h'

theorem le_iff (h : Λ.To X Y) (h' : Λ.To X' Y') : Y ≤ Y' ↔ Tendsto (fun n => exc (X n) (X' n)) 𝒰 (𝓝 0) := by
  rw [← excess_eq_zero₂]; exact ⟨fun e => e ▸ h.tendsto_excess₂ h', tendsto_nhds_unique (h.tendsto_excess₂ h')⟩
theorem le' (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ᶠ n in 𝒰, X n ≤ X' n) : Y ≤ Y' :=
  (h.le_iff h').2 (tendsto_const_nhds.congr' (e.mono fun _ e => (excess_eq_zero₂.2 e).symm))
theorem le (h : Λ.To X Y) (h' : Λ.To X' Y') (e : ∀ n, X n ≤ X' n) : Y ≤ Y' := h.le' h' (.of_forall e)
theorem unique (h : Λ.To X Y) (h' : Λ.To X Y') : Y = Y' := (h.le h' fun _ => le_rfl).antisymm (h'.le h fun _ => le_rfl)

theorem ht_le_of_tendsto {a : I → ℝ} (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) / c n ≤ a n) (t : Tendsto a 𝒰 (𝓝 C)) :
    Bdl Y ∧ ht Y ≤ C := (Λ.ht_le_iff h).2 fun ε p => by
  filter_upwards [e, t.eventually_le_const (lt_add_of_pos_right C p)] with n e t
  exact ⟨X n, e.1, by simpa using p.le, e.2.trans t⟩

theorem ht_le (h : Λ.To X Y) (e : ∀ᶠ n in 𝒰, Bdl (X n) ∧ ht (X n) / c n ≤ C) : Bdl Y ∧ ht Y ≤ C := h.ht_le_of_tendsto e tendsto_const_nhds

theorem tame (h : Λ.To X Y) : Tame 𝒰 c X := .of_near fun ε e => by
  obtain ⟨Y', b, d⟩ := (Degrees.dense (L := L')).exists_dist_lt Y e
  obtain ⟨X', h'⟩ := Λ.exists_to Y'
  exact ⟨X', fun ε e => ⟨_, (Λ.ht_le_iff h').1 ⟨b, le_rfl⟩ ε e⟩, (h'.tendsto_dist h).eventually_le_const (by rwa [dist_comm])⟩

theorem tendsto_vol (h : Λ.To X Y) (D : ι → L'.Div) : Tendsto (fun n => vol (fun i => Λ.term n (D i)) (X n) / c n) 𝒰 (𝓝 (vol D Y)) :=
  Λ.tendsto_vol D h

theorem tendsto_lenAt (h : Λ.To X Y) (V : L'.Div) (f : Mat ι κ) :
    Tendsto (fun n => lenAt (Λ.term n V) f (X n) / c n) 𝒰 (𝓝 (lenAt V f Y)) := by
  refine ((h.map (.pair 1 f)).tendsto_vol _).neg.congr fun n => ?_
  rw [lenAt, neg_div]; congr 3; ext1 (_ | _) <;> simp

theorem tendsto_distAt (h : Λ.To X Y) (h' : Λ.To X' Y') {V : L'.Div} (p : ddeg V ≠ 0) :
    Tendsto (fun n => distAt (Λ.term n V) (X n) (X' n)) 𝒰 (𝓝 (distAt V Y Y')) := by
  refine .sub (.sub (((((h.prod h').tendsto_lenAt V _).const_mul 2).div (Λ.tendsto_divisorDegree V) p).congr fun n => ?_) h.tendsto_rk) h'.tendsto_rk
  rw [Pi.div_apply, ← mul_div_assoc, div_div_div_cancel_right₀ (Λ.pos n).ne']

end To

variable (Λ) {D E : L'.Div}

def lim (X : ∀ n, (L n).Sub ι) : L'.Sub ι := Classical.epsilon (Λ.To X)

variable {Λ} in
theorem To.lim_eq (h : Λ.To X Y) : Λ.lim X = Y := (Classical.epsilon_spec (p := Λ.To X) ⟨Y, h⟩).unique h

def cls (P : ∀ n, Class (L n)) : Class L' where
  Mem Y := ∃ X, Λ.To X Y ∧ ∀ n, P n (X n)
  top := ⟨_, Λ.to_top, fun n => (P n).top⟩
  inf := fun ⟨_, h, p⟩ ⟨_, h', p'⟩ => ⟨_, h.inf h', fun n => (P n).inf (p n) (p' n)⟩
  map := fun ⟨_, h, p⟩ => ⟨_, h.map _, fun n => (P n).map (p n)⟩
  comap := fun ⟨_, h, p⟩ => ⟨_, h.comap _, fun n => (P n).comap (p n)⟩

@[simp] alias fgx242_1 := term_sup
@[simp] theorem term_inf (n) (D E : L'.Div) : Λ.term n (D ⊓ E) = Λ.term n D ⊓ Λ.term n E := by
  rw [← neg_inj, ← map_neg, neg_inf, neg_inf, term_sup, map_neg, map_neg]
@[simp] theorem term_abs (n) (D : L'.Div) : Λ.term n |D| = |Λ.term n D| := by simp [abs]
theorem div_le_iff : D ≤ E ↔ ∀ n, Λ.term n D ≤ Λ.term n E := by
  simp only [← sup_eq_right, ← term_sup]; exact ⟨fun h _ => by rw [h], Λ.div_ext⟩
theorem div_nonneg_iff : 0 ≤ D ↔ ∀ n, 0 ≤ Λ.term n D := by simpa using Λ.div_le_iff (D := 0) (E := D)

theorem exists_div_of_tendsto {V : ∀ n, (L n).Div} (p : ∀ n, 0 ≤ V n) (t : Tendsto (fun n => ddeg (V n) / c n) 𝒰 (𝓝 C)) :
    ∃ V', (∀ n, Λ.term n V' = V n) ∧ 0 ≤ V' ∧ ddeg V' = C := by
  obtain ⟨V', h⟩ := Λ.exists_div V (C := C + 1) (by simpa only [abs_of_nonneg (p _)] using t.eventually_le_const (lt_add_one C))
  exact ⟨V', h, by simpa [Λ.div_nonneg_iff, h], tendsto_nhds_unique (Λ.tendsto_divisorDegree V') (by simpa only [h])⟩

variable {Λ}

theorem Best.finiteHeight_of_best (h : Λ.Best X Y) : Bdl Y := (h.lim.ht_le_of_tendsto (.of_forall fun n => ⟨h.bdl n, le_rfl⟩) h.tendsto_ht).1

theorem Best.tendsto_deg (h : Λ.Best X Y) (D : ι → L'.Div) :
    Tendsto (fun n => deg (fun i => Λ.term n (D i)) (X n) / c n) 𝒰 (𝓝 (deg D Y)) := by
  simpa only [deg, sub_div] using (h.lim.tendsto_vol D).sub h.tendsto_ht

end Limit
end

namespace ModelUltralimit
variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} {c : ℕ → ℝ} [∀ n, World (L n)] [World L'] (Λ : ModelUltralimit 𝒰 L c L') {X : ∀ n, (L n).Sub ι}

theorem exists_lim (h : Tame 𝒰 c X) : ∃ Y, Λ.To X Y := by
  choose S s e using fun n => Sited.exists_fixed (X n)
  exact Λ.exists_lim_of_on (Set.countable_iUnion s) (fun n => ⟨S n, Set.subset_iUnion S n, s n, e n⟩) h

theorem to_lim (h : Tame 𝒰 c X) : Λ.To X (Λ.lim X) := Classical.epsilon_spec (Λ.exists_lim h)

end ModelUltralimit
end GaussianFoundations
end
end

-- Limit/IncompleteModels.lean
section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι : Type} [Finite ι]

def SlopesNear [Ranked L] [Degrees L] (D : ι → L.Div) (Y' Y : L.Sub ι) (a m : ℝ) : Prop :=
  ∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X - deg D Y' ≤ a * (rk X - rk Y') + m

class PreModel₂ (L : Lin) [Tensor L] [Degrees L] [Invariant L] : Prop where
  exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0
  deg_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} :
    On S X → On Sᶜ Y → Bdl X → Bdl Y → deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  slopes_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → Bdl X' → Bdl X → Bdl Y' → Bdl Y → X' ≤ X → Y' ≤ Y →
      let F (p : ι × κ) := D p.1 + E p.2
      deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y') ∧
        ∀ a b m m', SlopesNear D X' X a m → SlopesNear E Y' Y b m' →
          SlopesNear F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b) ((rk Y - rk Y') * m + (rk X - rk X') * m')

class HasCompletions : Prop where
  out (L : Lin) [Tensor L] [Degrees L] [Invariant L] [PreModel₂ L] : ∃ (L' : Lin) (_ : World L'), Nonempty (Ext L L')

end GaussianFoundations
end

-- Limit/Divisors.lean
section
noncomputable section
namespace GaussianFoundations.Limit
open Filter Topology
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] {c : I → ℝ}

theorem tendsto_of_bounded {f : I → ℝ} {C : ℝ} (h : ∀ᶠ n in 𝒰, |f n| ≤ C) : Tendsto f 𝒰 (𝓝 (limUnder 𝒰 f)) :=
  let ⟨a, _, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f) (h.mono fun _ => abs_le.1)
  tendsto_nhds_limUnder ⟨a, t⟩

variable (𝒰 L) (pos : ∀ n, 0 < c n)

def bounded : Submodule ℝ (∀ n, (L n).Div) :=
  { carrier := {D | ∃ C, ∀ᶠ n in 𝒰, ddeg |D n| ≤ C * c n}
    zero_mem' := ⟨0, by simp⟩, add_mem' {D E} := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by
      filter_upwards [h, k] with n h k
      exact (divisor_degree_mono (abs_add_le (D n) (E n))).trans (by rw [map_add]; linarith)⟩
    smul_mem' r D := fun ⟨a, h⟩ => ⟨|r| * a, h.mono fun n h => by
      rw [show |(r • D) n| = |r| • |D n| by ext; simp, map_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg r)⟩ }

include pos in
theorem exists_divisors : ∃ (𝒟 : Divisors) (t : ∀ n, 𝒟.group →ₗ[ℝ] (L n).Div), (∀ n D E, t n (D ⊔ E) = t n D ⊔ t n E) ∧
    (∀ n D E, t n (D ⊓ E) = t n D ⊓ t n E) ∧ (∀ D E, (∀ n, t n D = t n E) → D = E) ∧
    (∀ (D : ∀ n, (L n).Div) {C : ℝ}, (∀ᶠ n in 𝒰, ddeg |D n| / c n ≤ C) → ∃ D', ∀ n, t n D' = D n) ∧
    ∀ D, Tendsto (fun n => ddeg (t n D) / c n) 𝒰 (𝓝 (𝒟.degree D)) := by
  let u : (∀ n, (L n).Div) →ₗ[ℝ] (Σ n, (Degrees.divisors (L n)).P) → ℝ := ⟨⟨fun D p => (D p.1).1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let G := (bounded 𝒰 L (c := c)).map u
  let t n : G →ₗ[ℝ] (L n).Div :=
    ⟨⟨fun D => ⟨fun p => D.1 ⟨n, p⟩, by obtain ⟨_, E, -, rfl⟩ := D; exact (E n).2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have lim (D : G) : ∃ a, Tendsto (fun n => ddeg (t n D) / c n) 𝒰 (𝓝 a) := by
    obtain ⟨_, D, ⟨C, h⟩, rfl⟩ := D
    refine ⟨_, tendsto_of_bounded (C := C) (h.mono fun n h => ?_)⟩
    rw [abs_div, abs_of_pos (pos n), div_le_iff₀ (pos n)]
    exact (abs_le'.2 ⟨divisor_degree_mono (le_abs_self (D n)), map_neg ddeg (D n) ▸ divisor_degree_mono (neg_le_abs (D n))⟩).trans h
  choose d lim using lim
  refine ⟨⟨_, G, ?_, ⟨⟨d, fun D E => ?_⟩, fun r D => ?_⟩, fun D h => ?_⟩, t, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun D E h => Subtype.ext (funext fun p => congrArg (·.1 p.2) (h p.1)),
    fun D C h => ⟨⟨_, D, ⟨C, h.mono fun n => (div_le_iff₀ (pos n)).1⟩, rfl⟩, fun _ => rfl⟩, lim⟩
  · rintro _ _ ⟨D, ⟨a, h⟩, rfl⟩ ⟨E, ⟨b, k⟩, rfl⟩
    refine ⟨D ⊔ E, ⟨a + b, ?_⟩, rfl⟩
    filter_upwards [h, k] with n h k
    exact (divisor_degree_mono (V := |D n| + |E n|) (Lin.Div.le_def.2 fun p => by simp; grind)).trans (by rw [map_add]; linarith)
  · exact tendsto_nhds_unique (lim _) (by simpa only [map_add, add_div] using (lim D).add (lim E))
  · exact tendsto_nhds_unique (lim _) (by simpa [mul_div_assoc] using (lim D).const_mul r)
  · exact ge_of_tendsto' (lim D) fun n => div_nonneg (divisor_degree_nonneg fun p => h ⟨n, p⟩) (pos n).le

end GaussianFoundations.Limit
end
end

-- LargeExtensions/Defs.lean
section
noncomputable section
namespace GaussianFoundations
variable {L L' : Lin}

def Ext.KeepsSlopes [Sited L] [Degrees L] [Sited L'] [Degrees L'] (φ : Ext L L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w m⦄ ⦃Y' Y : L.Sub ι⦄, Bdl Y' → Bdl Y → Y' ≤ Y → (∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X + w * rk X ≤ m) →
    ∀ X, Bdl X → φ Y' ≤ X → X ≤ φ Y → deg (fun i => φ.div (D i)) X + w * rk X ≤ m

variable [World L] [World L']

class Integers.Large (L : Lin) [World L] : Prop where
  swaps : (Neutral : Class L).HasSwaps
  copy {L' : Lin} [World L'] (φ : Ext L L') : φ.KeepsSlopes → (Neutral : Class L').HasSwaps →
    ∀ {σ : ℕ → Type} [∀ n, Finite (σ n)] (X : ∀ n, L.Sub (σ n)) (V : ℕ → L.Div) (Y : ∀ n, L'.Sub (σ n)),
      ∃ (P : Lin) (_ : World P) (i : Ext P L') (j : Ext P L), (Neutral : Class P).HasSwaps ∧ i.KeepsSlopes ∧ j.KeepsSlopes ∧
        ∀ n, (∃ Z, i Z = Y n) ∧ (∃ Z, i Z = φ (X n) ∧ j Z = X n) ∧ ∃ U, i.div U = φ.div (V n) ∧ j.div U = V n

structure Copy (L' L : Lin) [World L'] [World L] where
  dom : Class L'
  closed : dom.Closed
  dom_perm {ι : Type} [Finite ι] (g) {Y : L'.Sub ι} : dom Y → dom (perm g Y)
  emb : PartialRankEmbedding dom L
  map_perm {ι : Type} [Finite ι] (g) {Y : L'.Sub ι} : dom Y → emb (perm g Y) = perm g (emb Y)
  ht_le {ι : Type} [Finite ι] {Y : L'.Sub ι} : dom Y → Bdl Y → Bdl (emb Y) ∧ ht (emb Y) ≤ ht Y

class HasCopies (L : Lin) [World L] : Prop where
  swaps : (Neutral : Class L).HasSwaps
  copy {L' : Lin} [World L'] (φ : Ext L L') : φ.Keeps → (Neutral : Class L').HasSwaps →
    ∀ {σ : ℕ → Type} [∀ n, Finite (σ n)] (X : ∀ n, L.Sub (σ n)) (V : ℕ → L.Div) (Y : ∀ n, L'.Sub (σ n)), ∃ c : Copy L' L,
      (∀ n, c.dom (Y n) ∧ c.dom (φ (X n)) ∧ c.emb (φ (X n)) = X n) ∧
      ∀ {ι : Type} [Finite ι] (e : ι → ℕ) {Z : L'.Sub ι}, c.dom Z → vol (fun i => V (e i)) (c.emb Z) = vol (fun i => φ.div (V (e i))) Z

structure WeakExt (L L' : Lin) [World L] [World L'] extends Emb L L' where
  ht_le {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → Bdl (toFun X) ∧ ht (toFun X) ≤ ht X
  div : L.Div →ₗ[ℝ] L'.Div
  div_sup (D E) : div (D ⊔ E) = div D ⊔ div E
  divisorDegree_div (D) : ddeg (div D) = ddeg D
  vol_eq {ι : Type} [Finite ι] (D : ι → L.Div) (X : L.Sub ι) : vol (fun i => div (D i)) (toFun X) = vol D X
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : toFun (perm g X) = perm g (toFun X)

instance : CoeFun (WeakExt L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

def Ext.weak (φ : Ext L L') : WeakExt L L' := { φ with ht_le := fun h => ⟨φ.bdl_iff.2 h, (φ.ht_eq h).le⟩ }

@[simp] theorem Ext.weak_apply (φ : Ext L L') {ι : Type} [Finite ι] (X : L.Sub ι) : φ.weak X = φ X := rfl
@[simp] theorem Ext.weak_div (φ : Ext L L') : φ.weak.div = φ.div := rfl

end GaussianFoundations
end
end

-- Ultralimits/Subquotient.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ α : Type} [Finite α]

structure Subquot (L : Lin) (α : Type) where
  bot : L.Sub α
  top : L.Sub α
  lt : bot < top

namespace Subquot
variable (S : Subquot L α)

variable (α) in
def mat (f : Mat ι κ) : Mat (ι × α) (κ × α) := .of (fun x p => f.app (fun i => x (i, p.2)) p.1) fun _ _ _ => f.app_natural ..

@[simp] theorem mat_app {M : Type} [AddCommGroup M] (f : Mat ι κ) (x : ι × α → M) :
    (mat α f).app x = fun p => f.app (fun i => x (i, p.2)) p.1 := Mat.of_app ..

def Elem : Type := S.top.group ⧸ S.bot.group.addSubgroupOf S.top.group deriving AddCommGroup

def flat : (ι → S.top) →+ (ι × α → L.M) := .mk' (fun t p => (t p.1).1 p.2) fun _ _ => rfl

private def proj : (ι → S.top) →+ (ι → S.Elem) := (QuotientAddGroup.mk' _ : S.top →+ S.Elem).compLeft ι

theorem flat_injective : Function.Injective (S.flat (ι := ι)) := fun _ _ h => funext fun i => Subtype.ext (funext fun a => congrFun h (i, a))

theorem flat_app (f : Mat ι κ) (t) : S.flat (f.app t) = (mat α f).app (S.flat t) := by
  rw [mat_app]; exact funext fun p => (f.app_natural (.mk' (fun x : S.top => x.1 p.2) fun _ _ => rfl) t p.1).symm

private theorem proj_app (f : Mat ι κ) (t) : S.proj (f.app t) = f.app (S.proj t) :=
  funext fun k => (f.app_natural (QuotientAddGroup.mk' _ : S.top →+ S.Elem) t k).symm

private theorem proj_surjective : Function.Surjective (S.proj (ι := ι)) := (QuotientAddGroup.mk'_surjective _).comp_left

private def up (A : AddSubgroup (ι → S.Elem)) : AddSubgroup (ι × α → L.M) := (A.comap S.proj).map S.flat

variable [Finite ι] [Finite κ]

theorem mem_top_right {x} : x ∈ S.top.right ι ↔ ∃ t, S.flat t = x :=
  mem_right.trans ⟨fun h => ⟨fun i => ⟨_, h i⟩, rfl⟩, by rintro ⟨t, rfl⟩ i; exact (t i).2⟩

theorem flat_mem (t) : S.flat t ∈ S.top.right ι := S.mem_top_right.2 ⟨t, rfl⟩

theorem bot_le_top : S.bot.right ι ≤ S.top.right ι := fun _ h => mem_right.2 fun i => S.lt.le (mem_right.1 h i)

private theorem proj_eq_zero {t} : S.proj t = 0 ↔ S.flat t ∈ S.bot.right ι := by
  rw [mem_right, funext_iff]; exact forall_congr' fun i => QuotientAddGroup.eq_zero_iff (G := S.top.group) _

private theorem up_top : S.up ⊤ = (S.top.right ι).group := by ext; rw [mem_group, mem_top_right]; simp [up]

private theorem up_map (f : Mat ι κ) (A) : S.up (A.map f.app) = (S.up A).map (mat α f).app ⊔ (S.bot.right κ).group := by
  refine le_antisymm ?_ (sup_le ?_ fun x h => ?_)
  · rintro _ ⟨t, ⟨y, h, e⟩, rfl⟩
    obtain ⟨u, rfl⟩ := S.proj_surjective y
    exact AddSubgroup.mem_sup.2 ⟨_, ⟨_, ⟨u, h, rfl⟩, rfl⟩, _, (S.proj_eq_zero (t := t - f.app u)).1 (by simp [proj_app, e]), by simp [flat_app]⟩
  · rintro _ ⟨_, ⟨t, h, rfl⟩, rfl⟩; exact ⟨f.app t, ⟨_, h, (proj_app ..).symm⟩, flat_app ..⟩
  · obtain ⟨t, rfl⟩ := S.mem_top_right.1 (S.bot_le_top h)
    exact ⟨t, ⟨0, zero_mem A, by simp [S.proj_eq_zero.2 h]⟩, rfl⟩

private theorem up_comap (f : Mat ι κ) (A) : S.up (A.comap f.app) = (S.up A).comap (mat α f).app ⊓ (S.top.right ι).group := by
  refine le_antisymm ?_ fun x ⟨⟨u, h, e⟩, m⟩ => ?_
  · rintro _ ⟨t, h, rfl⟩; exact ⟨⟨f.app t, by simpa [proj_app] using h, flat_app ..⟩, S.flat_mem t⟩
  · obtain ⟨t, rfl⟩ := S.mem_top_right.1 m
    obtain rfl := S.flat_injective (e.trans (flat_app ..).symm)
    exact ⟨t, by simpa [proj_app] using h, rfl⟩

def lin : Lin where
  M := S.Elem
  IsSub A := L.IsSub (S.up A)
  top {ι} _ := S.up_top (ι := ι) ▸ (S.top.right ι).isSub
  inf h h' := (congrArg L.IsSub (AddSubgroup.map_inf _ _ _ S.flat_injective)).mpr (L.inf h h')
  map f A h := S.up_map f A ▸ (map (mat α f) ⟨_, h⟩ ⊔ S.bot.right _).isSub
  comap f A h := S.up_comap f A ▸ (comap (mat α f) ⟨_, h⟩ ⊓ S.top.right _).isSub

def cls : (ι → S.top) →+ (ι → S.lin.M) := S.proj

theorem cls_surjective : Function.Surjective (S.cls (ι := ι)) := S.proj_surjective
theorem cls_app (f : Mat ι κ) (t) : S.cls (f.app t) = f.app (S.cls t) := S.proj_app f t
theorem cls_eq_zero {t} : S.cls t = 0 ↔ S.flat t ∈ S.bot.right ι := S.proj_eq_zero

def lift {ι : Type} (Y : S.lin.Sub ι) : L.Sub (ι × α) := ⟨S.up Y.group, Y.isSub⟩

variable (Y Z : S.lin.Sub ι)

theorem mem_lift {x} : x ∈ S.lift Y ↔ ∃ t, S.cls t ∈ Y ∧ S.flat t = x := .rfl
@[simp] theorem flat_mem_lift {t} : S.flat t ∈ S.lift Y ↔ S.cls t ∈ Y := by simp [mem_lift, S.flat_injective.eq_iff]

@[simp] theorem lift_le_iff {Y Z : S.lin.Sub ι} : S.lift Y ≤ S.lift Z ↔ Y ≤ Z :=
  (AddSubgroup.map_le_map_iff_of_injective S.flat_injective).trans (AddSubgroup.comap_le_comap_of_surjective S.proj_surjective)

@[simp] theorem lift_inj {Y Z : S.lin.Sub ι} : S.lift Y = S.lift Z ↔ Y = Z := by simp only [le_antisymm_iff, lift_le_iff]
@[simp] theorem lift_top : S.lift ⊤ = S.top.right ι := ext (AddSubgroup.ext_iff.1 S.up_top)

@[simp] theorem lift_bot : S.lift ⊥ = S.bot.right ι := by
  refine le_antisymm (by rintro _ ⟨t, h, rfl⟩; exact S.cls_eq_zero.1 h) fun x h => ?_
  obtain ⟨t, rfl⟩ := S.mem_top_right.1 (S.bot_le_top h)
  exact ⟨t, S.cls_eq_zero.2 h, rfl⟩

@[simp] theorem lift_inf : S.lift (Y ⊓ Z) = S.lift Y ⊓ S.lift Z :=
  ext (AddSubgroup.ext_iff.1 (AddSubgroup.map_inf (Y.group.comap S.cls) (Z.group.comap S.cls) _ S.flat_injective))

@[simp] theorem lift_sup : S.lift (Y ⊔ Z) = S.lift Y ⊔ S.lift Z := by
  have := AddSubgroup.map_sup (Y.group.comap S.cls) (Z.group.comap S.cls) S.flat
  rw [AddSubgroup.comap_sup_eq _ _ _ S.cls_surjective] at this; exact ext (AddSubgroup.ext_iff.1 this)

theorem lift_map (f : Mat ι κ) : S.lift (Y.map f) = (S.lift Y).map (mat α f) ⊔ S.bot.right κ :=
  ext (AddSubgroup.ext_iff.1 (S.up_map f Y.group))

theorem lift_comap (f : Mat κ ι) : S.lift (Y.comap f) = (S.lift Y).comap (mat α f) ⊓ S.top.right κ :=
  ext (AddSubgroup.ext_iff.1 (S.up_comap f Y.group))

@[simp] theorem lift_le : S.lift Y ≤ S.top.right ι := S.lift_top (ι := ι) ▸ S.lift_le_iff.2 le_top
@[simp] theorem le_lift : S.bot.right ι ≤ S.lift Y := S.lift_bot (ι := ι) ▸ S.lift_le_iff.2 bot_le

private theorem up_induce (X : L.Sub (ι × α)) : S.up ((X.group.comap S.flat).map S.proj) = (X ⊓ S.top.right ι ⊔ S.bot.right ι).group := by
  rw [up, AddSubgroup.comap_map_eq, AddSubgroup.map_sup, AddSubgroup.map_comap_eq, inf_comm, ← S.lift_bot, ← S.lift_top,
    AddMonoidHom.range_eq_map]; rfl

def induce (X : L.Sub (ι × α)) : S.lin.Sub ι :=
  ⟨(X.group.comap S.flat).map S.cls, (congrArg L.IsSub (S.up_induce X)).mpr (Lin.Sub.isSub _)⟩

variable {X X' : L.Sub (ι × α)}

theorem mem_induce {y} : y ∈ S.induce X ↔ ∃ t, S.flat t ∈ X ∧ S.cls t = y := .rfl

theorem lift_induce (X : L.Sub (ι × α)) : S.lift (S.induce X) = X ⊓ S.top.right ι ⊔ S.bot.right ι :=
  ext (AddSubgroup.ext_iff.1 (S.up_induce X))

theorem lift_induce' (X : L.Sub (ι × α)) : S.lift (S.induce X) = (X ⊔ S.bot.right ι) ⊓ S.top.right ι := by
  rw [lift_induce, sup_comm, sup_comm X, sup_inf_assoc_of_le _ S.bot_le_top]

theorem lift_induce_of_le (h : S.bot.right ι ≤ X) (h' : X ≤ S.top.right ι) : S.lift (S.induce X) = X := by simp [lift_induce, h, h']
@[simp] theorem induce_lift : S.induce (S.lift Y) = Y := S.lift_inj.1 (S.lift_induce_of_le (by simp) (by simp))

def orderIso (ι : Type) [Finite ι] : S.lin.Sub ι ≃o Set.Icc (S.bot.right ι) (S.top.right ι) where
  toFun Y := ⟨S.lift Y, by simp⟩
  invFun X := S.induce X.1
  left_inv := S.induce_lift
  right_inv X := Subtype.ext (S.lift_induce_of_le X.2.1 X.2.2)
  map_rel_iff' := S.lift_le_iff

theorem induce_le_iff {Y} : S.induce X ≤ Y ↔ X ⊓ S.top.right ι ≤ S.lift Y := by rw [← S.lift_le_iff, lift_induce]; simp
theorem le_induce_iff {Y} : Y ≤ S.induce X ↔ S.lift Y ≤ X ⊔ S.bot.right ι := by rw [← S.lift_le_iff, lift_induce']; simp
theorem induce_mono (h : X ≤ X') : S.induce X ≤ S.induce X' := fun _ ⟨t, m, e⟩ => ⟨t, h m, e⟩
@[simp] theorem induce_top : S.induce (⊤ : L.Sub (ι × α)) = ⊤ := top_unique (S.le_induce_iff.2 (by simp))
@[simp] theorem induce_bot : S.induce (⊥ : L.Sub (ι × α)) = ⊥ := bot_unique (S.induce_le_iff.2 (by simp))

theorem cls_mem_induce {t} : S.cls t ∈ S.induce X ↔ S.flat t ∈ X ⊔ S.bot.right ι := by
  rw [← flat_mem_lift, lift_induce', mem_inf, and_iff_left (S.flat_mem t)]

theorem induce_sup (h : X ≤ S.top.right ι) (X') : S.induce (X ⊔ X') = S.induce X ⊔ S.induce X' := by
  rw [← S.lift_inj]; simp only [lift_sup, lift_induce, sup_inf_assoc_of_le _ h, inf_eq_left.2 h]; order

theorem induce_inf (h : S.bot.right ι ≤ X) (X') : S.induce (X ⊓ X') = S.induce X ⊓ S.induce X' := by
  rw [← S.lift_inj]; simp only [lift_inf, lift_induce', inf_sup_assoc_of_le _ h, sup_eq_left.2 h]; order

theorem induce_le_comap {f : Mat ι κ} {X' : L.Sub (κ × α)} (h : X ≤ X'.comap (mat α f)) : S.induce X ≤ (S.induce X').comap f := by
  rintro _ ⟨t, m, rfl⟩; exact S.mem_induce.2 ⟨f.app t, S.flat_app f t ▸ h m, S.cls_app f t⟩

theorem induce_map (f : Mat ι κ) (h : X ≤ S.top.right ι) : S.induce (X.map (mat α f)) = (S.induce X).map f := by
  refine le_antisymm ?_ (map_le_iff.2 (S.induce_le_comap (map_le_iff.1 le_rfl)))
  rintro _ ⟨u, ⟨x, m, e⟩, rfl⟩
  obtain ⟨t, rfl⟩ := S.mem_top_right.1 (h m)
  exact ⟨_, ⟨t, m, rfl⟩, by rw [← cls_app, S.flat_injective ((flat_app ..).trans e)]⟩

theorem induce_comap (f : Mat κ ι) (h : S.bot.right ι ≤ X) : S.induce (X.comap (mat α f)) = (S.induce X).comap f := by
  refine le_antisymm (S.induce_le_comap le_rfl) fun y m => ?_
  obtain ⟨t, rfl⟩ := S.cls_surjective y
  rw [mem_comap, ← cls_app, cls_mem_induce, sup_eq_left.2 h, flat_app] at m
  exact ⟨t, m, rfl⟩

def lax : Lax L S.lin where
  toFun X := S.induce (X.left α)
  map_top := by intros; rw [← S.induce_top]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp
  map_bot := by intros; rw [← S.induce_bot]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simpa [funext_iff] using forall_comm
  le_comap h := S.induce_le_comap fun x m => by simpa using fun a => mem_comap.1 (h (mem_left.1 m a))

theorem lax_apply (X : L.Sub ι) : S.lax X = S.induce (X.left α) := rfl

end Subquot
end GaussianFoundations
end
end

-- Ultralimits/SubquotientRank.lean
section
noncomputable section
namespace GaussianFoundations.Subquot
open Lin.Sub
variable {L : Lin} {ι κ α : Type} [Finite α] [Finite ι] [Finite κ]

section
variable [Ranked L] (S : Subquot L α) (Y Z : S.lin.Sub ι) (X X' : L.Sub (ι × α))

def size : ℝ := rk S.top - rk S.bot

theorem size_pos : 0 < S.size := sub_pos.2 (rk_strictMono S.lt)

private theorem exact_aux (f : Mat ι κ) : rk (S.lift (Y ⊓ ker f)) + rk (S.lift (Y.map f)) = rk (S.lift Y) + Nat.card κ * rk S.bot := by
  have h := rk_exact (mat α f) (S.lift Y ⊓ (S.bot.right κ).comap (mat α f))
  rw [map_inf_comap, inf_assoc, ← comap_inf, inf_bot_eq] at h
  rw [lift_inf, lift_comap, lift_bot, lift_map, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans (S.lift_le Y)), ← rk_right]
  linarith [rk_exact (mat α f) (S.lift Y), rk_sup_add_inf ((S.lift Y).map (mat α f)) (S.bot.right κ)]

instance : Ranked S.lin :=
  .of (fun {ι} _ Y => (rk (S.lift Y) - Nat.card ι * rk S.bot) / S.size) (by simpa [size] using div_self S.size_pos.ne')
    (fun f Y => by linear_combination S.exact_aux Y f / S.size)
    (by
      intro ι _ Y Z h
      exact div_lt_div_of_pos_right (sub_lt_sub_right (rk_strictMono (Subtype.coe_lt_coe.2 ((S.orderIso ι).strictMono h))) _) S.size_pos)

theorem rk_eq : rk Y = (rk (S.lift Y) - Nat.card ι * rk S.bot) / S.size := dite_eq_left ‹Finite ι›

theorem rk_lift : rk (S.lift Y) = S.size * rk Y + Nat.card ι * rk S.bot := by rw [S.rk_eq, mul_div_cancel₀ _ S.size_pos.ne']; ring
theorem excess_subquotient_lift : exc (S.lift Y) (S.lift Z) = S.size * exc Y Z := by simp only [exc, ← lift_sup, rk_lift]; ring
theorem dist_lift : dist (S.lift Y) (S.lift Z) = S.size * dist Y Z := by simp only [dist_eq_excess_add_excess, excess_subquotient_lift]; ring

theorem rk_induce : S.size * rk (S.induce X) = rk (X ⊓ S.top.right ι) - rk (X ⊓ S.bot.right ι) := by
  have h := rk_sup_add_inf (X ⊓ S.top.right ι) (S.bot.right ι)
  rw [← lift_induce, rk_lift, inf_assoc, inf_eq_right.2 (S.bot_le_top (ι := ι)), rk_right] at h; linarith

theorem size_mul_excess_induce_le : S.size * exc (S.induce X) (S.induce X') ≤ exc X X' := by
  rw [← excess_subquotient_lift, lift_induce, lift_induce]; exact (excess_sup_right_le ..).trans (excess_inf_right_le ..)

theorem dist_induce_le : S.size * dist (S.induce X) (S.induce X') ≤ dist X X' := by
  simp only [dist_eq_excess_add_excess]; linarith [S.size_mul_excess_induce_le X X', S.size_mul_excess_induce_le X' X]

theorem lipschitz_lift : LipschitzWith S.size.toNNReal (S.lift (ι := ι)) := .of_dist_le' fun Y Z => (S.dist_lift Y Z).le

theorem lipschitz_induce : LipschitzWith S.size⁻¹.toNNReal (S.induce (ι := ι)) :=
  .of_dist_le' fun X X' => (le_inv_mul_iff₀ S.size_pos).2 (S.dist_induce_le X X')

theorem continuous_lift : Continuous (S.lift (ι := ι)) := S.lipschitz_lift.continuous
theorem continuous_induce : Continuous (S.induce (ι := ι)) := S.lipschitz_induce.continuous

instance [Complete L] : Complete S.lin := ⟨Metric.complete_of_cauchySeq_tendsto fun Y h =>
  let ⟨X, t⟩ := cauchySeq_tendsto_of_complete (S.lipschitz_lift.uniformContinuous.comp_cauchySeq h)
  ⟨S.induce X, by simpa [Function.comp_def] using (S.continuous_induce.tendsto X).comp t⟩⟩

end

variable (S : Subquot L Unit) (Y Z : S.lin.Sub ι) (X X' : L.Sub ι)

private def drop : L.Sub (ι × Unit) ≃o L.Sub ι where
  toFun := reindex (.prodPUnit ι)
  invFun := left Unit
  left_inv X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [Unique.forall_iff]
  right_inv X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
  map_rel_iff' := ⟨fun h x m => by simpa using @h (fun i => x (i, ())) (by simpa using m), comap_mono _⟩

private theorem drop_left : drop (X.left Unit) = X := drop.apply_symm_apply X
private theorem drop_right (Q : L.Sub Unit) : drop (Q.right ι) = Q.pow ι := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [drop]

def raise : L.Sub ι := drop (S.lift Y)

@[simp] theorem left_raise : (S.raise Y).left Unit = S.lift Y := drop.symm_apply_apply _
@[simp] theorem lax_raise : S.lax (S.raise Y) = Y := by simp [lax_apply]
@[simp] theorem raise_le_iff {Y Z : S.lin.Sub ι} : S.raise Y ≤ S.raise Z ↔ Y ≤ Z := by simp [raise]
@[simp] theorem raise_inj {Y Z : S.lin.Sub ι} : S.raise Y = S.raise Z ↔ Y = Z := by simp [raise]
@[simp] theorem raise_top : S.raise ⊤ = S.top.pow ι := by simp [raise, drop_right]
@[simp] theorem raise_bot : S.raise ⊥ = S.bot.pow ι := by simp [raise, drop_right]
@[simp] theorem raise_inf : S.raise (Y ⊓ Z) = S.raise Y ⊓ S.raise Z := by simp [raise]
@[simp] theorem raise_sup : S.raise (Y ⊔ Z) = S.raise Y ⊔ S.raise Z := by simp [raise]
@[simp] theorem raise_le : S.raise Y ≤ S.top.pow ι := by simp [raise, ← drop_right]
@[simp] theorem le_raise : S.bot.pow ι ≤ S.raise Y := by simp [raise, ← drop_right]
theorem raise_lax : S.raise (S.lax X) = X ⊓ S.top.pow ι ⊔ S.bot.pow ι := by simp [raise, lax_apply, lift_induce, drop_left, drop_right]
theorem raise_lax' : S.raise (S.lax X) = (X ⊔ S.bot.pow ι) ⊓ S.top.pow ι := by simp [raise, lax_apply, lift_induce', drop_left, drop_right]
theorem lax_surjective : S.lax.Surjective := fun Y => ⟨_, S.lax_raise Y⟩

theorem raise_map (f : Mat ι κ) : S.raise (Y.map f) = (S.raise Y).map f ⊔ S.bot.pow κ := by
  rw [raise, lift_map, OrderIso.map_sup, drop_right]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [raise, drop, reindex_eq_map]

theorem raise_comap (f : Mat κ ι) : S.raise (Y.comap f) = (S.raise Y).comap f ⊓ S.top.pow κ := by
  rw [raise, lift_comap, OrderIso.map_inf, drop_right]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [raise, drop]

variable [Ranked L]

theorem rk_raise : rk (S.raise Y) = S.size * rk Y + Nat.card ι * rk S.bot := (rk_reindex ..).trans (S.rk_lift Y)
theorem excess_raise : exc (S.raise Y) (S.raise Z) = S.size * exc Y Z := by simp only [exc, ← raise_sup, rk_raise]; ring
theorem dist_raise : dist (S.raise Y) (S.raise Z) = S.size * dist Y Z := by simp only [dist_eq_excess_add_excess, excess_raise]; ring

theorem rk_lax : S.size * rk (S.lax X) = rk (X ⊓ S.top.pow ι) - rk (X ⊓ S.bot.pow ι) := by
  have h := rk_sup_add_inf (X ⊓ S.top.pow ι) (S.bot.pow ι)
  rw [← raise_lax, rk_raise, inf_assoc, inf_eq_right.2 ((S.le_raise (ι := ι) ⊤).trans (S.raise_le ⊤)), rk_pow] at h; linarith

theorem size_mul_excess_lax_le : S.size * exc (S.lax X) (S.lax X') ≤ exc X X' := by
  rw [← excess_raise, raise_lax, raise_lax]; exact (excess_sup_right_le ..).trans (excess_inf_right_le ..)

theorem dist_lax_le : S.size * dist (S.lax X) (S.lax X') ≤ dist X X' := by
  simp only [dist_eq_excess_add_excess]; linarith [S.size_mul_excess_lax_le X X', S.size_mul_excess_lax_le X' X]

end GaussianFoundations.Subquot
end
end

-- Limit/SubquotientEmbeddings.lean
section
noncomputable section
namespace GaussianFoundations.Limit
open Lin.Sub
variable {L L' K : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {B T : L.Sub Unit} {X Y : L.Sub ι}

def ind (B T : L.Sub Unit) (X : L.Sub ι) : L.Sub ι := B.pow ι ⊔ X ⊓ T.pow ι

theorem le_ind : B.pow ι ≤ ind B T X := le_sup_left
theorem ind_le (l : B ≤ T) : ind B T X ≤ T.pow ι := sup_le (pow_mono l) inf_le_right
theorem ind_eq (b : B.pow ι ≤ X) (t : X ≤ T.pow ι) : ind B T X = X := by simp [ind, b, t]
theorem ind_mono (l : X ≤ Y) : ind B T X ≤ ind B T Y := by unfold ind; gcongr
theorem mem_ind {P : Class L} (b : P B) (t : P T) (x : P X) : P (ind B T X) := P.sup (P.pow b) (P.inf x (P.pow t))

variable [Ranked L] [Ranked L'] [Ranked K]

theorem continuous_ind : Continuous (ind B T : L.Sub ι → _) := by unfold ind; fun_prop

theorem dist_ind_le (X Y : L.Sub ι) : dist (ind B T X) (ind B T Y) ≤ dist X Y :=
  (dist_sup_sup ..).trans (by simpa using dist_inf_inf X (T.pow ι) Y (T.pow ι))

structure Induces (P : Class L) (B T : L.Sub Unit) (π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι) : Prop where
  bot : P B
  top : P T
  lt : B < T
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X Y} : P X → P Y → X ≤ Y.comap f → π X ≤ (π Y).comap f
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → (rk T - rk B) * rk (π X) = rk (X ⊓ T.pow ι) - rk (X ⊓ B.pow ι)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X} : P X → X ≤ T.pow ι → π (X.map f) = (π X).map f

theorem induces_lax (Q : Subquot L Unit) {P : Class L} (b : P Q.bot) (t : P Q.top) : Induces P Q.bot Q.top Q.lax.toFun :=
  ⟨b, t, Q.lt, fun _ _ => Q.lax.le_comap, fun _ => Q.rk_lax _, fun f X _ l => by
    rw [← Q.raise_inj, Q.raise_map, Q.raise_lax, Q.raise_lax, inf_eq_left.2 l, inf_eq_left.2 (map_le_iff.2 (l.trans (pow_le_comap _ f))),
      Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]⟩

namespace Induces
variable {P : Class L} {π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (h : Induces P B T π)
include h

theorem pos : 0 < rk T - rk B := sub_pos.2 (rk_strictMono h.lt)
theorem pow_le : B.pow ι ≤ T.pow ι := pow_mono h.lt.le
theorem mem (x : P X) : P (ind B T X) := mem_ind h.bot h.top x
theorem mono (x : P X) (y : P Y) (l : X ≤ Y) : π X ≤ π Y := by simpa using h.le_comap (f := 1) x y (by simpa)

theorem rk_of_le (x : P X) (b : B.pow ι ≤ X) (t : X ≤ T.pow ι) : (rk T - rk B) * rk (π X) = rk X - rk (B.pow ι) := by
  rw [h.rk_eq x, inf_eq_left.2 t, inf_eq_right.2 b]

theorem inf_top (x : P X) : π (X ⊓ T.pow ι) = π X := by
  have y := P.inf x (P.pow h.top)
  refine eq_of_le_of_rk_le (h.mono y x inf_le_left) (mul_left_cancel₀ h.pos.ne' ?_).le
  rw [h.rk_eq x, h.rk_eq y, inf_right_idem, inf_assoc, inf_eq_right.2 (h.pow_le (ι := ι))]

theorem induced (x : P X) : π (ind B T X) = π X := by
  have y := P.inf x (P.pow h.top)
  rw [← h.inf_top x]
  refine (eq_of_le_of_rk_le (h.mono y (h.mem x) le_sup_right) (mul_left_cancel₀ h.pos.ne' ?_).le).symm
  rw [h.rk_of_le (h.mem x) le_ind (ind_le h.lt.le), h.rk_eq y, inf_right_idem, ← excess_eq_rank_sub_rank_inf₂, exc, ind, sup_comm]

theorem eq_top (x : P X) (l : T.pow ι ≤ X) : π X = ⊤ := eq_of_le_of_rk_le le_top <| le_of_eq <| mul_left_cancel₀ h.pos.ne' <| by
  rw [h.rk_eq x, inf_eq_right.2 l, inf_eq_right.2 (h.pow_le.trans l)]; simp; ring

theorem eq_bot (x : P X) (l : X ≤ B.pow ι) : π X = ⊥ := by simpa [l, l.trans h.pow_le, h.pos.ne'] using h.rk_eq x

theorem sup (x : P X) (y : P Y) (l : X ≤ T.pow ι) : π (X ⊔ Y) = π X ⊔ π Y := by
  have z := P.prod x (P.inf y (P.pow h.top))
  refine le_antisymm ?_ (sup_le (h.mono x (P.sup x y) le_sup_left) (h.mono y (P.sup x y) le_sup_right))
  rw [← h.inf_top (P.sup x y), sup_inf_assoc_of_le _ l, Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, h.map _ z (by simp [Lin.Sub.pow_sum, l])]
  exact map_mono _ (le_inf (h.le_comap z x inf_le_left) (h.le_comap z y fun _ m => m.2.1))

theorem fibre (f : Mat ι κ) {Z : L.Sub κ} (x : P X) (z : P Z) (l : B.pow κ ≤ Z) : π (X ⊓ Z.comap f) = π X ⊓ (π Z).comap f := by
  have key {X Z} (x : P X) (z : P Z) (b : B.pow ι ≤ X) (t : X ≤ T.pow ι) (l : B.pow κ ≤ Z) (u : Z ≤ T.pow κ) :
      π (X ⊓ Z.comap f) = π X ⊓ (π Z).comap f := by
    have y := P.inf x (P.comap (f := f) z)
    have m := map_le_iff.2 (t.trans (pow_le_comap _ f))
    refine eq_of_le_of_rk_le (le_inf (h.mono y x inf_le_left) (h.le_comap y z inf_le_right)) (mul_left_cancel₀ h.pos.ne' ?_).le
    have := h.rk_of_le (P.sup (P.map x) z) (l.trans le_sup_right) (sup_le m u)
    rw [h.sup (P.map x) z m, h.map f x t] at this
    have k := h.rk_of_le y (le_inf b ((pow_le_comap _ f).trans (comap_mono f l))) (inf_le_left.trans t)
    linear_combination (rk T - rk B) * rk_fibre f (π X) (π Z) - rk_fibre f X Z - this - k + h.rk_of_le x b t + h.rk_of_le z l u
  have b := le_inf l h.pow_le
  rw [← h.induced x, ← h.inf_top z, ← key (h.mem x) (P.inf z (P.pow h.top)) le_ind (ind_le h.lt.le) b inf_le_right,
    ← h.induced (P.inf x (P.comap z)), ind, ind, sup_inf_assoc_of_le _ ((pow_le_comap _ f).trans (comap_mono f b)), comap_inf]
  have := pow_le_comap T f
  congr 2; order

theorem inf (x : P X) (y : P Y) (l : B.pow ι ≤ X) : π (X ⊓ Y) = π X ⊓ π Y := by simpa [inf_comm] using h.fibre 1 y x l

theorem comap (f : Mat κ ι) (x : P X) (l : B.pow ι ≤ X) : π (X.comap f) = (π X).comap f := by
  simpa [h.eq_top P.top le_top] using h.fibre f P.top x l

theorem inter {X : α → L.Sub ι} (x : ∀ a, P (X a)) (l : ∀ a, B.pow ι ≤ X a) : π (inter X) = inter fun a => π (X a) := by
  unfold Lin.Sub.inter
  induction @Finset.univ α (.ofFinite α) using Finset.cons_induction with
  | empty => exact h.eq_top P.top le_top
  | cons a s _ ih => rw [Finset.inf_cons, Finset.inf_cons, h.inf (x a) (P.finsetInf fun a _ => x a) (l a), ih]

theorem bot_sup (x : P X) : π (B.pow ι ⊔ X) = π X := by rw [h.sup (P.pow h.bot) x h.pow_le, h.eq_bot (P.pow h.bot) le_rfl, bot_sup_eq]

theorem rk_sub_mul_exc_eq_exc_ind (x : P X) (y : P Y) : (rk T - rk B) * exc (π X) (π Y) = exc (ind B T X) (ind B T Y) := by
  have l {X : L.Sub ι} := ind_le (X := X) h.lt.le
  rw [← h.induced x, ← h.induced y, exc, ← h.sup (h.mem x) (h.mem y) l, mul_sub, h.rk_of_le (h.mem y) le_ind l,
    h.rk_of_le (P.sup (h.mem x) (h.mem y)) (le_ind.trans le_sup_left) (sup_le l l), exc]; ring

theorem dist_le (x : P X) (y : P Y) : dist (π X) (π Y) ≤ dist X Y / (rk T - rk B) := by
  rw [le_div_iff₀' h.pos, dist_eq_excess_add_excess, mul_add, h.rk_sub_mul_exc_eq_exc_ind x y, h.rk_sub_mul_exc_eq_exc_ind y x]; exact dist_ind_le X Y

theorem le_iff (x : P X) (y : P Y) : π X ≤ π Y ↔ ind B T X ≤ ind B T Y := by
  rw [← excess_eq_zero₂ (a := ind ..), ← h.rk_sub_mul_exc_eq_exc_ind x y]; simp [h.pos.ne']

theorem eq_iff (x : P X) (y : P Y) : π X = π Y ↔ ind B T X = ind B T Y := by simp only [le_antisymm_iff, h.le_iff, x, y]

omit h in
theorem comp {P' : Class L'} {B T : L'.Sub Unit} (φ : Emb L' L) (h : Induces P (φ B) (φ T) π) (b : P' B) (t : P' T)
    (m : ∀ {ι : Type} [Finite ι] {X : L'.Sub ι}, P' X → P (φ X)) : Induces P' B T fun X => π (φ X) :=
  ⟨b, t, by simpa [lt_iff_le_not_ge] using h.lt, fun x y l => h.le_comap (m x) (m y) (φ.le_comap l),
    fun x => by simpa only [← φ.map_pow, ← φ.map_inf, φ.rk_eq] using h.rk_eq (m x),
    fun f X x l => by rw [φ.map_map, h.map f (m x) (by simpa using φ.mono l)]⟩

end Induces
end GaussianFoundations.Limit
end
end

-- Limit/OptimalRepresentatives.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin}
  {X X' : ∀ n, (L n).Sub ι} {Y Y' : L'.Sub ι} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L']

def Limit.Stable (a m : ℝ) (X : L'.Sub ι) : Prop := ∀ Z, Bdl Z → ht X ≤ ht Z + a * dist Z X + m

namespace Limit
variable (Λ : Limit 𝒰 L c L')

class Diagonal (Λ : Limit 𝒰 L c L') : Prop where
  unbounded : Unbounded (𝒰 : Filter I)

class Full : Prop extends Λ.Diagonal where
  exists_lim {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι} : Tame 𝒰 c X → ∃ Y, Λ.To X Y

instance {𝒰 L c L'} [∀ n, World (L n)] [World L'] (Λ : ModelUltralimit 𝒰 L c L') : Λ.Full where
  unbounded := .of_le_atTop Λ.le_atTop
  exists_lim := Λ.exists_lim

theorem diagonal [h𝒰 : Λ.Diagonal] {T : I → Type*} {q : ∀ n, T n → Prop} {p : ℝ → ∀ n, T n → Prop} (x₀ : ∀ n, ∃ x, q n x)
    (h : ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ x, q n x ∧ p ε n x) :
    ∃ (x : ∀ n, T n) (e : I → ℝ), (∀ n, q n (x n)) ∧ Tendsto e 𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝒰, p (e n) n (x n) := by
  have := h𝒰.unbounded
  obtain ⟨e, -, t, h⟩ := exists_slow_pos h
  have key n : ∃ x, q n x ∧ ((∃ x, q n x ∧ p (e n) n x) → p (e n) n x) := by have := x₀ n; grind
  choose x hq hp using key
  exact ⟨x, e, hq, t, h.mono hp⟩

theorem closed_cls [Λ.Diagonal] (P : ∀ n, Class (L n)) : (Λ.cls P).Closed := fun ι _ => isClosed_of_closure_subset fun Y h => by
  obtain ⟨X, t⟩ := Λ.exists_to Y
  obtain ⟨Z, e, hZ, he, d⟩ := Λ.diagonal (p := fun ε n Z => dist Z (X n) ≤ ε) (q := fun n Z => P n Z) (fun n => ⟨_, (P n).top⟩) fun ε p => by
    obtain ⟨Y', ⟨X', t', m⟩, d⟩ := Metric.mem_closure_iff.1 h ε p
    exact ((t'.tendsto_dist t).eventually_le_const (by rwa [dist_comm])).mono fun n d => ⟨_, m n, d⟩
  exact ⟨Z, t.congr_dist (squeeze_zero' (by simp) d he), hZ⟩

theorem exists_small [Λ.Diagonal] (Y : L'.Sub ι) {s : I → ℝ} (hs : Tendsto s 𝒰 atTop) :
    ∃ X, Λ.To X Y ∧ (∀ n, Bdl (X n)) ∧ Tendsto (fun n => ht (X n) / c n / s n) 𝒰 (𝓝 0) := by
  obtain ⟨X, t⟩ := Λ.exists_to Y
  obtain ⟨Z, e, b, he, d⟩ := Λ.diagonal (p := fun ε n Z => dist Z (X n) ≤ ε ∧ ‖ht Z / c n / s n‖ ≤ ε) (q := fun _ Z => Bdl Z)
    (fun n => ⟨_, Bdl.top⟩) fun ε p => by
      obtain ⟨C, h⟩ := t.tame ε p
      filter_upwards [h, hs.eventually_gt_atTop 0, (hs.const_div_atTop C).eventually_le_const p] with n ⟨Z, b, d, h⟩ s e
      have := Λ.pos n; have := ht_nonneg b
      exact ⟨Z, b, d, by rw [Real.norm_of_nonneg (by positivity)]; exact le_trans (by gcongr) e⟩
  exact ⟨Z, t.congr_dist (squeeze_zero' (by simp) (d.mono fun _ => And.left) he), b, squeeze_zero_norm' (d.mono fun _ => And.right) he⟩

variable {Λ} {C : ℝ}

theorem To.eventually_lt (h : Λ.To X Y) (b : ∀ n, Bdl (X n)) (l : C < ht Y) : ∀ᶠ n in 𝒰, C < ht (X n) / c n := by
  by_contra e
  exact (h.ht_le ((Ultrafilter.eventually_not.2 e).mono fun n e => ⟨b n, not_lt.1 e⟩)).2.not_gt l

theorem To.best {a : I → ℝ} (h : Λ.To X Y) (b : ∀ n, Bdl (X n)) (t : Tendsto a 𝒰 (𝓝 C)) (l : C ≤ ht Y)
    (e : ∀ᶠ n in 𝒰, ht (X n) / c n ≤ a n) : Λ.Best X Y :=
  ⟨h, b, tendsto_order.2 ⟨fun _ => h.eventually_lt b, fun _ k => (t.eventually_lt_const (l.trans_lt k)).mp (e.mono fun _ => lt_of_le_of_lt)⟩⟩

variable (Λ) in
theorem exists_best [Λ.Diagonal] (h : Bdl Y) : ∃ X, Λ.Best X Y := by
  obtain ⟨X, t⟩ := Λ.exists_to Y
  obtain ⟨Z, e, b, he, d⟩ := Λ.diagonal (fun n => ⟨_, Bdl.top⟩) ((Λ.ht_le_iff t).1 ⟨h, le_rfl⟩)
  exact ⟨Z, (t.congr_dist (squeeze_zero' (by simp) (d.mono fun _ => And.left) he)).best b (he.const_add _) (by simp) (d.mono fun _ => And.right)⟩

theorem To.neutral (h : Λ.To X Y) (b : ∀ n, Neutral (X n)) : Neutral Y :=
  neutral_iff_le.2 (h.ht_le (.of_forall fun n => ⟨(b n).1, by simp [(b n).2]⟩))

theorem To.best_of_neutral (h : Λ.To X Y) (b : ∀ n, Neutral (X n)) : Λ.Best X Y :=
  ⟨h, fun n => (b n).1, by simp [(b _).2, (h.neutral b).2]⟩

variable (Λ) in theorem best_top : Λ.Best (ι := ι) (fun _ => ⊤) ⊤ := To.best_of_neutral Λ.to_top (by simp)
variable (Λ) in theorem best_bot : Λ.Best (ι := ι) (fun _ => ⊥) ⊥ := Λ.to_bot.best_of_neutral (by simp)

private theorem best_aux {Z Z'} (h : Λ.Best X Y) (h' : Λ.Best X' Y') (t : Λ.To Z Y) (t' : Λ.To Z' Y') (b : ∀ n, Bdl (Z n))
    (b' : ∀ n, Bdl (Z' n)) (e : ∀ n, ht (Z n) + ht (Z' n) ≤ ht (X n) + ht (X' n)) : Λ.Best Z Y := by
  refine ⟨t, b, tendsto_order.2 ⟨fun _ => t.eventually_lt b, fun C l => ?_⟩⟩
  filter_upwards [(h.tendsto_ht.add h'.tendsto_ht).eventually_lt_const (u := (ht Y + C) / 2 + ht Y') (by linarith),
    t'.eventually_lt b' (C := ht Y' - (C - ht Y) / 2) (by linarith)] with n _ _
  have := div_le_div_of_nonneg_right (e n) (Λ.pos n).le
  rw [add_div, add_div] at this; linarith

theorem Best.sup (h : Λ.Best X Y) (h' : Λ.Best X' Y') (l : Y' ≤ Y) : Λ.Best (fun n => X n ⊔ X' n) Y :=
  best_aux h h' (by simpa [l] using h.lim.sup h'.lim) (by simpa [l] using h.lim.inf h'.lim) (fun n => Bdl.sup (h.bdl n) (h'.bdl n))
    (fun n => Bdl.inf (h.bdl n) (h'.bdl n)) fun n => ht_sup_add_inf (h.bdl n) (h'.bdl n)

theorem Best.inf (h : Λ.Best X Y) (h' : Λ.Best X' Y') (l : Y ≤ Y') : Λ.Best (fun n => X n ⊓ X' n) Y :=
  best_aux h h' (by simpa [l] using h.lim.inf h'.lim) (by simpa [l] using h.lim.sup h'.lim) (fun n => Bdl.inf (h.bdl n) (h'.bdl n))
    (fun n => Bdl.sup (h.bdl n) (h'.bdl n)) fun n => (add_comm ..).trans_le (ht_sup_add_inf (h.bdl n) (h'.bdl n))

theorem Best.chain {α : Type*} [Preorder α] [LocallyFiniteOrderBot α] {X : α → ∀ n, (L n).Sub ι} {Y} (h : ∀ a, Λ.Best (X a) (Y a))
    (m : Monotone Y) (a) : Λ.Best (fun n => (Finset.Iic a).sup (X · n)) (Y a) := by
  have (s : Finset α) (l : ∀ b ∈ s, b ≤ a) : Λ.Best (fun n => X a n ⊔ s.sup (X · n)) (Y a) := by
    induction s using Finset.cons_induction with
    | empty => simpa using h a
    | cons b s _ ih => convert (ih fun b m => l b (by simp [m])).sup (h b) (m (l b (by simp))) using 2; rw [Finset.sup_cons]; order
  convert this (.Iic a) (by simp) using 2 with n
  exact (sup_eq_right.2 (Finset.le_sup (f := (X · n)) (by simp))).symm

theorem Best.stable (h : Λ.Best X Y) {ε : ℝ} (p : 0 < ε) : ∀ᶠ a in atTop, ∀ᶠ n in 𝒰, Stable (c n * a) (c n * ε) (X n) := by
  have := (Λ.ht_le_iff h.lim (C := ht Y - ε / 2)).not.1 fun h => by linarith [h.2]
  push Not at this
  obtain ⟨δ, d, e⟩ := this
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (ht Y / δ)] with a a0 a1
  filter_upwards [e, h.tendsto_ht.eventually_le_const (lt_add_of_pos_right _ (half_pos p))] with n e t Z b
  have q := Λ.pos n
  suffices ht (X n) / c n ≤ ht Z / c n + a * dist Z (X n) + ε by field_simp at this; linarith
  obtain l | l := le_total (dist Z (X n)) δ
  · linarith [e Z b l, mul_nonneg a0 (dist_nonneg (x := Z) (y := X n))]
  · linarith [(div_le_iff₀ d).1 a1, mul_le_mul_of_nonneg_left l a0, div_nonneg (ht_nonneg b) q.le]

theorem To.best_of_stable (h : Λ.To X Y) (b : ∀ n, Bdl (X n)) (s : ∀ ε > 0, ∃ a ≥ 0, ∀ᶠ n in 𝒰, Stable (c n * a) (c n * ε) (X n)) :
    Λ.Best X Y := by
  have key {n a ε δ Z} (s : Stable (c n * a) (c n * ε) (X n)) (p : 0 ≤ a) (b : Bdl Z) (d : dist Z (X n) ≤ δ) :
      ht (X n) / c n ≤ ht Z / c n + a * δ + ε := by
    have := Λ.pos n
    field_simp; exact (s Z b).trans (by gcongr)
  have bY : Bdl Y := by
    obtain ⟨a, p, s⟩ := s 1 one_pos
    exact (h.ht_le (C := a * Nat.card ι + 1) (s.mono fun n s => ⟨b n, by
      simpa using key s p Bdl.bot (δ := Nat.card ι) (by simpa [dist_of_le] using rk_le_card _)⟩)).1
  refine ⟨h, b, tendsto_order.2 ⟨fun _ => h.eventually_lt b, fun C l => ?_⟩⟩
  obtain ⟨ε, e, l⟩ := exists_pos_mul_lt (sub_pos.2 l) 2
  obtain ⟨a, p, s⟩ := s ε e
  obtain ⟨δ, d, _⟩ := exists_pos_mul_lt e (a + 1)
  filter_upwards [s, (Λ.ht_le_iff h).1 ⟨bY, le_rfl⟩ δ d] with n s ⟨Z, b, d, _⟩
  linarith [key s p b d]

end Limit
end GaussianFoundations
end
end

-- Limit/StrictConstants.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Equiv
variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin} {S T A F : Set Site}
  {X X' : ∀ n, (L n).Sub ι} {Y Y' : L'.Sub ι} [∀ n, Sited (L n)]

namespace Limit

theorem exists_into (hT : T.Countable) (hA : A.Countable) (hF : (F \ T).Infinite) :
    ∃ g : Perm Site, (∀ s ∈ T, g s = s) ∧ g '' A ⊆ A ∩ T ∪ F := by
  classical
  obtain ⟨k, hk⟩ := Set.countable_iff_exists_injOn.1 hA
  obtain ⟨u, i, m⟩ : ∃ u : ℕ → Site, u.Injective ∧ ∀ n, u n ∈ F ∧ u n ∉ T :=
    ⟨fun n => hF.natEmbedding _ n, Subtype.val_injective.comp (hF.natEmbedding _).injective, fun n => (hF.natEmbedding _ n).2⟩
  obtain ⟨g, h⟩ := Site.exists_extend (hT.union hA) (f := fun s => if s ∈ T then s else u (k s)) fun s hs t ht e => by
    have := @hk s; have := m (k s); have := m (k t); grind
  exact ⟨g, by grind, by rintro _ ⟨s, a, rfl⟩; have := m (k s); grind⟩

theorem exists_infinite (hT : T.Countable) : ∃ F : Set Site, F.Countable ∧ F.Infinite ∧ Disjoint F T :=
  let ⟨u, i, h⟩ := Site.exists_new ℕ hT
  ⟨_, Set.countable_range u, Set.infinite_range_of_injective i, by simpa [Set.disjoint_left] using h⟩

theorem exists_gather (hT : T.Countable) (h : ∀ n, On S (X n)) : ∃ (g : I → Perm Site) (F : Set Site),
    (∀ n, ∀ s ∈ T, g n s = s) ∧ F.Countable ∧ F ∩ T ⊆ S ∧ ∀ n, On F (perm (g n) (X n)) := by
  obtain ⟨F, f, i, d⟩ := exists_infinite hT
  choose A s a o using fun n => On.exists_countable (h n)
  choose g e m using fun n => exists_into hT (a n) (F := F) (by rwa [d.sdiff_eq_left])
  exact ⟨g, S ∩ T ∪ F, e, (hT.mono Set.inter_subset_right).union f, by grind,
    fun n => On.mono (On.image (o n) _) ((m n).trans (by gcongr; exact s n))⟩

end Limit

variable [∀ n, Degrees (L n)] [Sited L'] [Degrees L'] (Λ : EquivariantLimit 𝒰 L c L')

protected theorem Tame.perm [∀ n, Invariant (L n)] (h : Tame 𝒰 c X) (g : I → Perm Site) : Tame 𝒰 c fun n => perm (g n) (X n) :=
  fun ε e => (h ε e).imp fun _ h => h.mono fun n ⟨Z, b, h⟩ => ⟨perm (g n) Z, by simpa [ht_perm, b] using h⟩

namespace EquivariantLimit

theorem eventually_perm (Y : L'.Sub ι) :
    ∀ᶠ T in Site.large, ∀ {X} {g : I → Perm Site}, Λ.To X Y → (∀ n, ∀ s ∈ T, g n s = s) → Λ.To (fun n => perm (g n) (X n)) Y := by
  obtain ⟨Z, S, t, s, o⟩ := Λ.exists_to_on Y
  filter_upwards [Site.eventually_subset s] with T l X g h f
  exact t.congr_dist ((h.dist_zero t).congr fun n => by rw [← (perm (g n)).dist_eq, On.fixed (o n) fun s m => f n s (l m)])

theorem on_of_to (h : Λ.To X Y) (o : ∀ n, On S (X n)) : On S Y := by
  obtain ⟨T, t, e, y⟩ := Site.exists_large ((Λ.eventually_perm Y).and (eventually_on Y))
  obtain ⟨g, F, f, k, l, o⟩ := Limit.exists_gather t o
  exact On.mono (On.inter ((on_iff k).2 fun p q => (Λ.to_perm p (e h f)).unique (by simpa only [On.fixed (o _) q] using e h f)) y) l

theorem exists_move (h : Λ.To X Y) (o : On S Y) (l : S ⊆ F) (i : (F \ S).Infinite) :
    ∃ g : I → Perm Site, Λ.To (fun n => perm (g n) (X n)) Y ∧ ∀ n, On F (perm (g n) (X n)) := by
  obtain ⟨S', m, s, o⟩ := On.exists_countable o
  obtain ⟨T, t, e⟩ := Site.exists_large (Λ.eventually_perm Y)
  obtain ⟨g, A, f, a, -, x⟩ := Limit.exists_gather t fun n => on_univ (X n)
  obtain ⟨k, q, r⟩ := Limit.exists_into s a (i.mono (Set.sdiff_subset_sdiff_right m))
  refine ⟨fun n => k * g n, by simpa only [perm_mul, On.fixed o q] using Λ.to_perm k (e h f), fun n => ?_⟩
  rw [perm_mul]; exact On.mono (On.image (x n) k) (r.trans (by grind))

def Strict : Class L' := Λ.cls fun _ => Neutral

theorem strict_iff : Λ.Strict Y ↔ ∃ X, Λ.To X Y ∧ ∀ n, Neutral (X n) := .rfl
theorem strict_le : Λ.Strict ≤ Neutral := fun _ _ _ ⟨_, t, h⟩ => t.neutral h
theorem closed_strict [Λ.Diagonal] : Λ.Strict.Closed := Λ.closed_cls _

variable [∀ n, Invariant (L n)]

theorem strict_perm (g) : Λ.Strict Y → Λ.Strict (perm g Y) := fun ⟨_, t, h⟩ => ⟨_, Λ.to_perm g t, by simpa using h⟩

theorem exists_lim_perm (h : Tame 𝒰 c X) (t : T.Countable) :
    ∃ (g : I → Perm Site) (Y : L'.Sub ι), (∀ n, ∀ s ∈ T, g n s = s) ∧ Λ.To (fun n => perm (g n) (X n)) Y :=
  let ⟨g, _, f, a, _, x⟩ := Limit.exists_gather t fun n => on_univ (X n)
  ⟨g, (Λ.exists_lim_of_on a x (h.perm g)).imp fun _ => .intro f⟩

theorem exists_neutral_on (h : Λ.Strict Y) (o : On S Y) (l : S ⊆ F) (i : (F \ S).Infinite) :
    ∃ X, Λ.To X Y ∧ ∀ n, Neutral (X n) ∧ On F (X n) := by
  obtain ⟨X, t, h⟩ := h
  obtain ⟨g, t, o⟩ := Λ.exists_move t o l i
  exact ⟨_, t, by simp [h, o]⟩

theorem exists_best_on [Λ.Diagonal] (h : Bdl Y) (o : On S Y) (l : S ⊆ F) (i : (F \ S).Infinite) : ∃ X, Λ.Best X Y ∧ ∀ n, On F (X n) := by
  obtain ⟨X, t, b, h⟩ := Λ.exists_best h
  obtain ⟨g, t, o⟩ := Λ.exists_move t o l i
  exact ⟨_, ⟨t, by simp [b], by simpa [ht_perm, b] using h⟩, o⟩

theorem exists_recovering [Λ.Diagonal] (h' : Bdl Y') (h : Bdl Y) (le : Y' ≤ Y) (o' : On S Y') (o : On S Y) (l : S ⊆ F) (i : (F \ S).Infinite) :
    ∃ X' X, Λ.Best X' Y' ∧ Λ.Best X Y ∧ (∀ n, X' n ≤ X n) ∧ (∀ n, On F (X' n)) ∧ ∀ n, On F (X n) :=
  let ⟨X', b', o'⟩ := Λ.exists_best_on h' o' l i
  let ⟨_, b, o⟩ := Λ.exists_best_on h o l i
  ⟨X', _, b', b.sup b' le, fun _ => le_sup_right, o', fun n => (On F).sup (o n) (o' n)⟩

theorem strict_packing (h : ∀ n, ∃ Φ : (L n).Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ) : ∃ Φ : L'.Sub (ι ⊕ Unit), IsPacking Φ ∧ Λ.Strict Φ := by
  choose X p b using h
  obtain ⟨g, Φ, -, t⟩ := Λ.exists_lim_perm (X := X) (.of_ht_le (C := 0) (.of_forall fun n => ⟨(b n).1, by simp [(b n).2]⟩)) Set.countable_empty
  replace p n := (p n).perm (g n)
  refine ⟨Φ, ⟨?_, (t.map _).unique (by simpa only [(p _).target] using Λ.to_top),
    (t.inf (Λ.to_bot.comap _)).unique (Λ.to_bot.congr (.of_forall fun n => (p n).functional.symm)),
    (t.inf (Λ.to_bot.comap _)).unique (Λ.to_bot.congr (.of_forall fun n => (p n).injective.symm))⟩, _, t, by simpa using b⟩
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨⊤, by apply GaussianFoundations.Lin.Sub.ext; intro x; rw [Subsingleton.elim x 0]; simp only [zero_mem]⟩
  refine ⟨_, (t.map _).unique ((((t.map .fst).comap (.pull fun _ => ())).pow ι).congr (.of_forall fun n => ?_))⟩
  obtain ⟨Q, e⟩ := (p n).source
  have : Nonempty ι := ⟨i⟩
  rw [e]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

include Λ in
theorem invariant : Invariant L' := by
  have key {ι : Type} [Finite ι] g {Y : L'.Sub ι} (h : Bdl Y) : Bdl (perm g Y) ∧ ht (perm g Y) ≤ ht Y := by
    obtain ⟨X, t⟩ := Λ.exists_to Y
    exact (Λ.ht_le_iff (Λ.to_perm g t)).2 fun ε e =>
      ((Λ.ht_le_iff t).1 ⟨h, le_rfl⟩ ε e).mono fun n ⟨Z, b, h⟩ => ⟨perm g Z, by simpa [ht_perm, b] using h⟩
  refine ⟨fun g _ h => (key g h).1, fun g _ h => (key g h).2.antisymm (by simpa using (key g⁻¹ (key g h).1).2), fun g D Y => ?_⟩
  obtain ⟨X, t⟩ := Λ.exists_to Y
  exact tendsto_nhds_unique ((Λ.to_perm g t).tendsto_vol D) (by simpa only [vol_perm] using t.tendsto_vol D)

theorem eventually_slopesNear {D a m m'} (h' : Λ.Best X' Y') (h : Λ.To X Y) (s : SlopesNear D Y' Y a m) (l : m < m') :
    ∀ᶠ n in 𝒰, SlopesNear (fun i => Λ.term n (D i)) (X' n) (X n) (c n * a) (c n * m') := by
  unfold SlopesNear; by_contra! e
  obtain ⟨Z, e⟩ := Filter.skolem.1 e
  have k : ∀ᶠ n in 𝒰, Bdl (Z n) ∧ ht (Z n) / c n ≤ vol (fun i => Λ.term n (D i)) (Z n) / c n - a * rk (Z n) +
      (a * rk (X' n) - deg (fun i => Λ.term n (D i)) (X' n) / c n - m') := e.mono fun n ⟨b, _, _, e⟩ => ⟨b, by
    have := Λ.pos n; rw [deg] at e; field_simp; linarith⟩
  have t := ((h'.lim.tendsto_rk.const_mul a).sub (h'.tendsto_deg D)).sub_const m'
  obtain ⟨V, p, v⟩ := exists_abs_le D
  have tame : Tame 𝒰 c Z := by
    obtain ⟨C, hC⟩ := ((((Λ.tendsto_divisorDegree V).sub_const a).abs.mul_const (Nat.card ι : ℝ)).add t).isBoundedUnder_le
    refine .of_ht_le (C := C) ?_
    filter_upwards [k, eventually_map.1 hC] with n k hC
    have := div_le_div_of_nonneg_right (le_of_abs_le (abs_vol_sub_vol_le (D := 0) (D' := fun i => Λ.term n (D i))
      (fun i => by simpa using Λ.div_le_iff.1 (v i) n) (Z n))) (Λ.pos n).le
    rw [vol_zero'] at this
    have m := mul_le_mul (le_abs_self (ddeg (Λ.term n V) / c n - a)) (rk_le_card (Z n)) (rk_nonneg _) (abs_nonneg _)
    exact ⟨k.1, by linear_combination k.2 + hC + this + m⟩
  obtain ⟨T, hT, y', y⟩ := Site.exists_large ((Λ.eventually_perm Y').and (Λ.eventually_perm Y))
  obtain ⟨g, W, f, w⟩ := Λ.exists_lim_perm tame hT
  have b := w.ht_le_of_tendsto (k.mono fun n k => by simpa [ht_perm, vol_perm, k.1] using k.2) (((w.tendsto_vol D).sub (w.tendsto_rk.const_mul a)).add t)
  have := s W b.1 ((y' h'.lim f).le' w (e.mono fun n e => by simp [e.2.1])) (w.le' (y h f) (e.mono fun n e => by simp [e.2.2.1]))
  rw [deg] at this; linarith [b.2]

end EquivariantLimit

theorem Limit.Best.slopesNear {L : I → Lin} {L' : Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L']
    {Λ : Limit 𝒰 L c L'} [Λ.Diagonal] {X' X} {Y' Y : L'.Sub ι} {D a m} {b : I → ℝ} (h' : Λ.Best X' Y') (h : Λ.Best X Y) (l : ∀ n, X' n ≤ X n)
    (t : Tendsto b 𝒰 (𝓝 m)) (s : ∀ᶠ n in 𝒰, SlopesNear (fun i => Λ.term n (D i)) (X' n) (X n) (c n * a) (c n * b n)) :
    SlopesNear D Y' Y a m := fun W w l' l'' => by
  obtain ⟨Z, z⟩ := Λ.exists_best w
  replace z := (z.inf h l'').sup h' l'
  refine le_of_tendsto_of_tendsto ((z.tendsto_deg D).sub (h'.tendsto_deg D)) (((z.lim.tendsto_rk.sub h'.lim.tendsto_rk).const_mul a).add t)
    (s.mono fun n s => ?_)
  have := Λ.pos n
  dsimp only; field_simp; linarith [s _ (z.bdl n) le_sup_right (sup_le inf_le_right (l n))]

theorem EquivariantLimit.ample_strict {L : I → Lin} {L' : Lin} [∀ n, World (L n)] [World L'] (Λ : EquivariantLimit 𝒰 L c L') [Λ.Diagonal] : Λ.Strict.Ample :=
  ⟨⟨Λ.closed_strict, (Λ.strict_perm ·)⟩, fun ι _ _ => Λ.strict_packing fun _ => World.exists_packing ι⟩

end GaussianFoundations
end
end

-- Limit/Swaps.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Equiv
variable {ι : Type} [Finite ι] {K : Lin} {G : K.Sub (Unit ⊕ Unit)} {X Y : K.Sub ι}

namespace Limit

def each (ι : Type) [Finite ι] (G : K.Sub (Unit ⊕ Unit)) : K.Sub (ι ⊕ ι) := inter fun i => G.comap (.pull (Sum.map (fun _ => i) fun _ => i))

structure Carries (G : K.Sub (Unit ⊕ Unit)) (X Y : K.Sub ι) : Prop where
  source : G.map .fst = ⊤
  target : G.map .snd = ⊤
  functional : G ⊓ ker .fst = ⊥
  injective : G ⊓ ker .snd = ⊥
  takes : each ι G ⊓ X.comap .fst = each ι G ⊓ Y.comap .snd

theorem carries_iff : Carries G X Y ↔
    ∃ θ : K.M ≃+ K.M, (∀ x, x ∈ G ↔ x (.inr ()) = θ (x (.inl ()))) ∧ ∀ x, x ∈ X ↔ (fun i => θ (x i)) ∈ Y := by
  refine ⟨fun h => ?_, fun ⟨θ, g, e⟩ => ⟨top_unique fun x _ => ⟨Sum.elim x (θ ∘ x), (g _).2 rfl, by simp⟩,
    top_unique fun x _ => ⟨Sum.elim (θ.symm ∘ x) x, (g _).2 (by simp), by simp⟩, ?_, ?_, ?_⟩⟩
  · have key a : ∃ x ∈ G, x (.inl ()) = a := by simpa [funext_iff, Unique.forall_iff] using h.source.ge (mem_top (x := fun _ => a))
    choose f m e using key
    have u {x y} (a : x ∈ G) (b : y ∈ G) (e : x (.inl ()) = y (.inl ())) : x = y :=
      sub_eq_zero.1 (h.functional.le ⟨sub_mem (H := G) a b, by simp [funext_iff, Unique.forall_iff, e]⟩)
    have v {x y} (a : x ∈ G) (b : y ∈ G) (e : x (.inr ()) = y (.inr ())) : x = y :=
      sub_eq_zero.1 (h.injective.le ⟨sub_mem (H := G) a b, by simp [funext_iff, Unique.forall_iff, e]⟩)
    have g x : x ∈ G ↔ x (.inr ()) = f (x (.inl ())) (.inr ()) :=
      ⟨fun a => congrFun (u a (m _) (e _).symm) _, fun a => by convert m (x (.inl ())); ext (_ | _) <;> simp [a, e]⟩
    refine ⟨.mk' (.ofBijective (f · (.inr ())) ⟨fun a b k => by rw [← e a, v (m a) (m b) k, e], fun a => ?_⟩)
      fun a b => congrFun (u (m (a + b)) (add_mem (m a) (m b)) (by simp [e])) _, g, fun x => ?_⟩
    · obtain ⟨x, k, rfl⟩ : ∃ x ∈ G, x (.inr ()) = a := by simpa [funext_iff, Unique.forall_iff] using h.target.ge (mem_top (x := fun _ => a))
      exact ⟨_, ((g x).1 k).symm⟩
    · change _ ↔ (fun i => f (x i) (.inr ())) ∈ Y
      simpa [each, g] using SetLike.ext_iff.1 h.takes (Sum.elim x fun i => f (x i) (.inr ()))
  · apply GaussianFoundations.Lin.Sub.ext; intro x; simp +contextual [g, funext_iff, Unique.forall_iff, iff_def]
  · apply GaussianFoundations.Lin.Sub.ext; intro x; simp +contextual [g, funext_iff, Unique.forall_iff, iff_def]
  · apply GaussianFoundations.Lin.Sub.ext; intro x; simp +contextual [each, g, e]

end Limit
open Limit

def Class.ExactSwaps [Sited K] (P : Class K) : Prop := ∀ (g : Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) →
  ∀ {ι : Type} [Finite ι] (X : K.Sub ι), ∃ G, P G ∧ On Rᶜ G ∧ Carries G X (perm g X)

theorem Class.ExactSwaps.mono [Sited K] {P Q : Class K} (h : P.ExactSwaps) (l : P ≤ Q) : Q.ExactSwaps :=
  fun g R r f _ _ X => (h g R r f X).imp fun _ h => ⟨l h.1, h.2⟩

theorem Class.ExactSwaps.hasSwaps [Sited K] {P : Class K} (h : P.ExactSwaps) : P.HasSwaps := fun g R r f _ _ X ε e =>
  let ⟨G, p, o, h⟩ := h g R r f X
  let ⟨θ, a, b⟩ := carries_iff.1 h
  ⟨θ, G, _, p, o, a, b, by simpa⟩

namespace EquivariantLimit
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} [∀ n, Sited (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)]
  [Sited K] [Degrees K] (Λ : EquivariantLimit 𝒰 L c K) [Λ.Diagonal] (h : ∀ n, (Neutral : Class (L n)).HasSwaps)
include h

theorem exactSwaps : Λ.Strict.ExactSwaps := fun g R r f ι _ A => by
  obtain ⟨X, x⟩ := Λ.exists_to A
  have := Diagonal.unbounded Λ.toLimit
  obtain ⟨ε, p, e, -⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
  choose θ G Y b o u v d using fun n => h n g R r f (X n) _ (p n)
  have y : Λ.To Y (perm g A) := (Λ.to_perm g x).congr_dist (squeeze_zero (by simp) (fun n => (d n).le) e)
  obtain ⟨T, t, l, x', y'⟩ := Site.exists_large ((Site.eventually_subset r).and <| (Λ.eventually_perm A).and (Λ.eventually_perm (perm g A)))
  obtain ⟨k, H, q, t⟩ := Λ.exists_lim_perm (X := G) (.of_ht_le (C := 0) (.of_forall fun n => ⟨(b n).1, by simp [(b n).2]⟩)) t
  have s n := carries_iff.2 ⟨θ n, u n, v n⟩
  have eq {ι : Type} [Finite ι] {X Y} {A B : K.Sub ι} (x : Λ.To X A) (y : Λ.To Y B) (e : ∀ n, X n = Y n) := (x.congr (.of_forall e)).unique y
  refine ⟨H, ⟨_, t, by simpa using b⟩, Λ.on_of_to t fun n => on_perm.2 (On.mono (o n) fun s m e => m ?_),
    eq (t.map _) Λ.to_top fun n => by simpa using congrArg (perm (k n) ·) (s n).source,
    eq (t.map _) Λ.to_top fun n => by simpa using congrArg (perm (k n) ·) (s n).target,
    eq (t.inf (Λ.to_bot.comap _)) Λ.to_bot fun n => by simpa using congrArg (perm (k n) ·) (s n).functional,
    eq (t.inf (Λ.to_bot.comap _)) Λ.to_bot fun n => by simpa using congrArg (perm (k n) ·) (s n).injective,
    eq (.inf (.inter fun _ => t.comap _) ((x' x q).comap _)) (.inf (.inter fun _ => t.comap _) ((y' y q).comap _)) fun n => by
      simpa [each] using congrArg (perm (k n) ·) (s n).takes⟩
  rwa [← (k n).injective (q n _ (l e))]

theorem hasSwaps_strict : Λ.Strict.HasSwaps := (Λ.exactSwaps h).hasSwaps

include Λ in
theorem hasSwaps_neutral : (Neutral : Class K).HasSwaps := ((Λ.exactSwaps h).mono Λ.strict_le).hasSwaps

end EquivariantLimit
end GaussianFoundations
end
end

-- Limit/TameProducts.lean
section
namespace GaussianFoundations.Limit
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {a m m' : ℝ}

section
variable [Ranked L] [Degrees L]

def Low (a m : ℝ) (X : L.Sub ι) : Prop := Bdl X ∧ ∀ Z, Bdl Z → ht (Z ⊔ X) ≤ ht Z + a * (rk (Z ⊔ X) - rk Z) + m
def High (a m : ℝ) (X : L.Sub ι) : Prop := Bdl X ∧ ∀ Z, Bdl Z → ht (Z ⊓ X) ≤ ht Z + a * (rk Z - rk (Z ⊓ X)) + m

theorem Stable.low (h : Stable a m X) (b : Bdl X) : Low a m X := ⟨b, fun Z z => by
  have := h _ (Bdl.inf z b)
  rw [dist_of_le inf_le_right] at this
  linear_combination this + ht_sup_add_inf z b - a * rk_sup_add_inf Z X⟩

theorem Stable.high (h : Stable a m X) (b : Bdl X) : High a m X := ⟨b, fun Z z => by
  have := h _ (Bdl.sup z b)
  rw [dist_comm, dist_of_le le_sup_right] at this
  linear_combination this + ht_sup_add_inf z b + a * rk_sup_add_inf Z X⟩

theorem Low.stable {t} (h : Low a m X) (h' : High a m' X) (l : m + m' ≤ t) : Stable a t X := fun Z z => by
  have := h'.2 _ (Bdl.sup z h.1)
  rw [inf_eq_right.2 le_sup_right] at this
  rw [dist_eq_rk]; linear_combination this + h.2 Z z + l + a * rk_sup_add_inf Z X

theorem Low.sup (h : Low a m X) (h' : Low a m' X') : Low a (m + m') (X ⊔ X') :=
  ⟨Bdl.sup h.1 h'.1, fun Z z => by rw [← sup_assoc]; linarith [h.2 Z z, h'.2 _ (Bdl.sup z h.1)]⟩

theorem High.slopesNear (h : High a m X') : SlopesNear (fun _ => 0) X' X a m := fun Z z l _ => by
  have := h.2 Z z
  rw [inf_eq_right.2 l] at this; simp only [deg, vol_zero]; linarith

theorem Low.slopesNear (h : Low a m X) : SlopesNear (fun _ => 0) ⊥ X (-a) (m - ht X + a * rk X) := fun Z z _ l => by
  have := h.2 Z z
  rw [sup_eq_right.2 l] at this; simp only [deg, vol_zero, ht_bot, rk_bot]; linarith

end

variable [Tensor L] [Degrees L] [Invariant L] [PreModel₂ L] {S : Set Site}

theorem Low.tens (h : Low a m X) (k : Low a m Y) (x : On S X) (y : On Sᶜ Y) : Low (2 * a) ((Nat.card ι + Nat.card κ) * m) (X.tens Y) := by
  have b := Bdl.tens h.1 k.1
  have p : 0 ≤ m := by simpa using h.2 ⊤
  refine ⟨b, fun Z z => ?_⟩
  have s := (PreModel₂.slopes_tens _ _ (On S).bot x (On _).bot y Bdl.bot h.1 Bdl.bot k.1 bot_le bot_le).2 _ _ _ _ h.slopesNear k.slopesNear
    _ (Bdl.inf z b) (by simp) inf_le_right
  have d := PreModel₂.deg_tens (fun _ => 0) (fun _ => 0) x y h.1 k.1
  simp only [deg, add_zero, vol_zero, bot_tens, tens_bot, sup_idem, ht_bot, rk_bot] at s d
  linear_combination s - d + ht_sup_add_inf z b - 2 * a * (rk_sup_add_inf Z (X.tens Y) + Tensor.rk_tens x y) + m * (rk_le_card X + rk_le_card Y)

theorem High.span (t : High (2 * a) m' (X.tens Y)) (h : High a m X') (k : High a m Y') (x' : On S X') (x : On S X) (y' : On Sᶜ Y')
    (y : On Sᶜ Y) (bX : Bdl X) (bY : Bdl Y) (lX : X' ≤ X) (lY : Y' ≤ Y) :
    High (2 * a) (m' + (Nat.card ι + Nat.card κ) * m) (X'.tens Y ⊔ X.tens Y') := by
  have b := Bdl.sup (Bdl.tens h.1 bY) (Bdl.tens bX k.1)
  have l : X'.tens Y ⊔ X.tens Y' ≤ X.tens Y := sup_le (tens_mono lX le_rfl) (tens_mono le_rfl lY)
  have p : 0 ≤ m := by simpa using h.2 ⊥
  refine ⟨b, fun Z z => ?_⟩
  have z' := Bdl.inf z t.1
  have s := (PreModel₂.slopes_tens _ _ x' x y' y h.1 bX k.1 bY lX lY).2 _ _ _ _ h.slopesNear k.slopesNear
    _ (Bdl.sup z' b) le_sup_right (sup_le inf_le_right l)
  simp only [deg, add_zero, vol_zero] at s
  have e := ht_sup_add_inf z' b
  have r := rk_sup_add_inf (Z ⊓ X.tens Y) (X'.tens Y ⊔ X.tens Y')
  rw [inf_assoc, inf_eq_right.2 l] at e r
  linear_combination s + e + 2 * a * r + t.2 Z z + m * (rk_le_card X + rk_le_card Y + rk_nonneg X' + rk_nonneg Y')

theorem High.tens (h : High a m X) (k : High a m Y) (x : On S X) (y : On Sᶜ Y) (q : 0 ≤ a) :
    High (2 * a) (2 * ((Nat.card ι + Nat.card κ) * m)) (X.tens Y) := by
  have p : 0 ≤ m := by simpa using h.2 ⊥
  have bot {ι : Type} [Finite ι] : High a m (⊥ : L.Sub ι) := ⟨Bdl.bot, fun Z z => by have := ht_nonneg z; have := rk_nonneg Z; simp; positivity⟩
  have t := High.span (X := ⊤) (Y := ⊤) (m' := 0) (by simp [High]) (bot (ι := ι)) k (On S).bot (On _).top y (On _).top Bdl.top Bdl.top le_top le_top
  rw [bot_tens, bot_sup_eq] at t
  simpa [← two_mul] using t.span h bot x (On _).top (On _).bot y Bdl.top k.1 le_top bot_le

theorem Stable.span (h' : Stable a m X') (h : Stable a m X) (k' : Stable a m Y') (k : Stable a m Y) (q : 0 ≤ a) (x' : On S X') (x : On S X)
    (y' : On Sᶜ Y') (y : On Sᶜ Y) (bX' : Bdl X') (bX : Bdl X) (bY' : Bdl Y') (bY : Bdl Y) (lX : X' ≤ X) (lY : Y' ≤ Y) :
    Stable (2 * a) (5 * (Nat.card ι + Nat.card κ) * m) (X'.tens Y ⊔ X.tens Y') :=
  (((h'.low bX').tens (k.low bY) x' y).sup ((h.low bX).tens (k'.low bY') x y')).stable
    (((h.high bX).tens (k.high bY) x y q).span (h'.high bX') (k'.high bY') x' x y' y bX bY lX lY) (by linarith)

open Filter in
theorem Best.span {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} {c L'} [∀ n, Tensor (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)]
    [∀ n, PreModel₂ (L n)] [Ranked L'] [Degrees L'] {Λ : Limit 𝒰 L c L'} {X' X Y' Y} {A' A : L'.Sub ι} {B' B : L'.Sub κ}
    (h' : Λ.Best X' A') (h : Λ.Best X A) (k' : Λ.Best Y' B') (k : Λ.Best Y B) (x' : ∀ n, On S (X' n)) (x : ∀ n, On S (X n))
    (y' : ∀ n, On Sᶜ (Y' n)) (y : ∀ n, On Sᶜ (Y n)) (lX : ∀ n, X' n ≤ X n) (lY : ∀ n, Y' n ≤ Y n) :
    Λ.Best (fun n => (X' n).tens (Y n) ⊔ (X n).tens (Y' n)) (A'.tens B ⊔ A.tens B') := by
  refine ((h'.lim.tens k.lim).sup (h.lim.tens k'.lim)).best_of_stable
    (fun n => Bdl.sup (Bdl.tens (h'.bdl n) (k.bdl n)) (Bdl.tens (h.bdl n) (k'.bdl n))) fun ε e => ?_
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (5 * (Nat.card ι + Nat.card κ))
  obtain ⟨a, q, s⟩ := ((eventually_ge_atTop 0).and <| (h'.stable d).and <| (h.stable d).and <| (k'.stable d).and (k.stable d)).exists
  refine ⟨2 * a, by positivity, ?_⟩
  filter_upwards [s.1, s.2.1, s.2.2.1, s.2.2.2] with n s' s t' t Z z
  have := Λ.pos n
  linear_combination s'.span s t' t (by positivity) (x' n) (x n) (y' n) (y n) (h'.bdl n) (h.bdl n) (k'.bdl n) (k.bdl n) (lX n) (lY n) Z z + c n * l

end GaussianFoundations.Limit
end

-- LargeExtensions/Roots/ConstantSummands.lean
section
noncomputable section
namespace GaussianFoundations.Roots
open Lin.Sub Topology Limit
open Filter (Tendsto atTop atBot)
variable {L : Lin} {ι : Type} [Finite ι] {X X' Y Z : L.Sub ι} {a m s : ℝ}

section
variable [Ranked L] [Degrees L] {D : ι → L.Div}

theorem le_of_layers [Complete L] {P : L.Sub ι → Prop} (f : L.Sub ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (b : Bdl X) (p : P X)
    (q : ∀ t, P ((hn D).step ⊥ X t))
    (H : ∀ Y' Y s, P Y' → P Y → IsSubbundlePair Y' Y → SlopesLe D Y' Y s → f Y - f Y' ≤ c * (s * (rk Y - rk Y'))) : f X - f ⊥ ≤ c * deg D X := by
  have h := isSubbundlePair_bot b
  obtain ⟨V, -, v⟩ := exists_abs_le D
  have top : SlopesLe D ⊥ X (ddeg V) := .of_neutral (by simp) (fun i => (le_abs_self _).trans (v i)) X
  have k t : f X - f ⊥ ≤ c * (deg D X + (hn D).h1 ⊥ X (-t)) := by
    have k := HarderNarasimhanLattice.le_of_increments (f := fun s => c * deg D ((hn D).step ⊥ X (-s)) * -1 + f ((hn D).step ⊥ X (-s)))
      (m := fun s => c * rk ((hn D).step ⊥ X (-s))) (min_le_left (-t) (-ddeg V - 1)) fun t s _ l _ => by
        have r := (hn D).pair_steps h (neg_le_neg l)
        have := H _ _ (-t) (q _) (q _) r (((hn D).le_quot_step h _).sub ((hn D).step_le h _))
        have := mul_le_mul_of_nonneg_left ((hn D).ge_step h (-s) _ r.left bot_le r.le) hc
        linarith
    rw [(hn D).step_eq_left h top (t := -min _ _) (by linarith [min_le_right (-t) (-ddeg V - 1)]), neg_neg, deg_bot] at k
    rw [(hn D).h1_step h]
    linarith [H _ _ t (q t) p ((hn D).step_pair h t) ((hn D).le_quot_step h t)]
  simpa only [add_zero] using ge_of_tendsto' ((((hn D).tendsto_h1 h).const_add (deg D X)).const_mul c) fun t => by simpa only [neg_neg] using k (-t)

structure Cut (L : Lin) [Ranked L] [Degrees L] where
  (E E' : L.Sub Unit)
  isCompl : IsCompl E E'
  neutral : Neutral E
  neutral' : Neutral E'

namespace Cut
variable (c : Cut L)

def symm : Cut L := ⟨c.E', c.E, c.isCompl.symm, c.neutral', c.neutral⟩
def part (X : L.Sub ι) : L.Sub ι := X ⊓ c.E.pow ι

@[simp] theorem symm_symm : c.symm.symm = c := rfl
theorem rk_symm : rk c.symm.E = 1 - rk c.E := by
  have := rk_sup_add_inf c.E c.E'; simp [c.isCompl.sup_eq_top, c.isCompl.inf_eq_bot] at this; exact eq_sub_of_add_eq' this.symm
theorem pow_inf : c.E.pow ι ⊓ c.symm.E.pow ι = ⊥ := by simp [← Lin.Sub.pow_inf, symm, c.isCompl.inf_eq_bot]
theorem pow_sup : c.E.pow ι ⊔ c.symm.E.pow ι = ⊤ := by simp [← Lin.Sub.pow_sup, symm, c.isCompl.sup_eq_top]
theorem neutral_pow : Neutral (c.E.pow ι) := Neutral.pow c.neutral
theorem bundle_part (h : Bdl X) : Bdl (c.part X) := Bdl.inf h c.neutral_pow.1
theorem mono (h : X ≤ Y) : c.part X ≤ c.part Y := inf_le_inf_right _ h
theorem isSubbundlePair_part (h : IsSubbundlePair X' X) : IsSubbundlePair (c.part X') (c.part X) := ⟨c.bundle_part h.left, c.bundle_part h.right, c.mono h.le⟩
theorem rk_le : rk (c.part X) ≤ Nat.card ι * rk c.E := (rk_mono inf_le_right).trans (rk_pow _).le
@[simp] theorem part_bot : c.part (⊥ : L.Sub ι) = ⊥ := bot_inf_eq _
theorem part_inf : c.part (X ⊓ Y) = c.part X ⊓ c.part Y := inf_inf_distrib_right ..
theorem part_inf_symm : c.part X ⊓ c.symm.part Y = ⊥ := by simp [part, inf_inf_inf_comm X, c.pow_inf]
theorem rk_sup : rk (c.part X ⊔ c.symm.part Y) = rk (c.part X) + rk (c.symm.part Y) := by simp [← rk_sup_add_inf, part_inf_symm]

theorem slopesLe (H : SlopesLe D X' X s) (h : IsSubbundlePair X' X) : SlopesLe D (c.part X') (c.part X) s :=
  H.inf (.self _ _ _) h (.refl c.neutral_pow.1)

def Splits (X : L.Sub ι) : Prop := X ≤ c.part X ⊔ c.symm.part X

theorem part_sup_part : c.part (c.part X ⊔ c.symm.part Y) = c.part X := by
  rw [part, sup_inf_assoc_of_le _ (show c.part X ≤ _ from inf_le_right), part.eq_1 c.symm, inf_assoc, inf_comm _ (c.E.pow ι), pow_inf]; simp

theorem part_sup_le (h : c.Splits X) : c.part (X ⊔ c.symm.E.pow ι) ≤ c.part X :=
  (c.mono (sup_le (h.trans (sup_le_sup_left (mono _ le_top) _)) (le_sup_of_le_right (le_inf le_top le_rfl)))).trans (c.part_sup_part (Y := ⊤)).le

theorem splits_sup_part : c.Splits (c.part X ⊔ c.symm.part Y) :=
  sup_le_sup (le_inf le_sup_left inf_le_right) (le_inf le_sup_right inf_le_right)

theorem deg_le_graded (D) (b : Bdl X) : deg D X ≤ deg D (c.part X) + deg D (c.symm.part (X ⊔ c.E.pow ι)) := by
  have := Fintype.ofFinite ι
  have h := deg_sup_add_inf D b c.neutral_pow.1
  have k := deg_sup_add_inf D (Bdl.sup b c.neutral_pow.1) c.symm.neutral_pow.1
  have e (c : Cut L) : deg D (c.E.pow ι) = rk c.E * ∑ i, ddeg (D i) := by rw [deg, c.neutral_pow.2, vol_pow, sub_zero]
  rw [sup_assoc, pow_sup, sup_top_eq, deg_top, e, rk_symm] at k; rw [e] at h
  unfold part; linarith

theorem le_deg_sup (D) (b : Bdl X) (b' : Bdl Y) : deg D (c.part X) + deg D (c.symm.part Y) ≤ deg D (c.part X ⊔ c.symm.part Y) := by
  simpa [part_inf_symm] using deg_sup_add_inf D (c.bundle_part b) (c.symm.bundle_part b')

namespace Splits
variable {c} (h : c.Splits X) (k : c.Splits Y)

theorem bot : c.Splits (⊥ : L.Sub ι) := bot_le

include h
theorem symm : c.symm.Splits X := h.trans (sup_comm ..).le
theorem eq : c.part X ⊔ c.symm.part X = X := (sup_le inf_le_left inf_le_left).antisymm h
theorem rk_eq : rk X = rk (c.part X) + rk (c.symm.part X) := by rw [← rk_sup, h.eq]

theorem deg_eq (D) (b : Bdl X) : deg D X = deg D (c.part X) + deg D (c.symm.part X) := by
  refine le_antisymm ?_ (by simpa [h.eq] using c.le_deg_sup D b b)
  rw [← (c.symm.part_sup_le h.symm).antisymm (mono _ le_sup_left)]
  exact c.deg_le_graded D b

include k
theorem sup : c.Splits (X ⊔ Y) := sup_le (h.trans (sup_le_sup (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_left le_rfl))) (k.trans (sup_le_sup (inf_le_inf le_sup_right le_rfl) (inf_le_inf le_sup_right le_rfl)))

theorem part_sup : c.part (X ⊔ Y) = c.part X ⊔ c.part Y := by
  refine le_antisymm (le_trans ?_ ((c.part_sup_part (X := c.part X ⊔ c.part Y) (Y := ⊤)).le.trans inf_le_left))
    (sup_le (c.mono le_sup_left) (c.mono le_sup_right))
  exact c.mono (sup_le (h.trans (sup_le_sup (le_inf le_sup_left inf_le_right) (mono _ le_top)))
    (k.trans (sup_le_sup (le_inf le_sup_right inf_le_right) (mono _ le_top))))

theorem inf : c.Splits (X ⊓ Y) := by
  refine (eq_of_le_of_rk_le (sup_le inf_le_left inf_le_left) (le_of_le_of_eq ?_ c.rk_sup.symm)).ge
  have := (h.sup k).rk_eq
  rw [h.part_sup k, h.symm.part_sup k.symm] at this
  rw [part_inf, part_inf]
  linarith [h.rk_eq, k.rk_eq, rk_sup_add_inf X Y, rk_sup_add_inf (c.part X) (c.part Y), rk_sup_add_inf (c.symm.part X) (c.symm.part Y)]

theorem deg_sup (x : Bdl X) (y : Bdl Y) (e : deg D (X ⊔ Y) = deg D X + deg D Y - deg D (X ⊓ Y)) :
    deg D (c.part (X ⊔ Y)) = deg D (c.part X) + deg D (c.part Y) - deg D (c.part (X ⊓ Y)) := by
  have p := deg_sup_add_inf D (c.bundle_part x) (c.bundle_part y)
  have q := deg_sup_add_inf D (c.symm.bundle_part x) (c.symm.bundle_part y)
  rw [← h.part_sup k, ← part_inf] at p; rw [← h.symm.part_sup k.symm, ← part_inf] at q
  linarith [h.deg_eq D x, k.deg_eq D y, (h.sup k).deg_eq D (Bdl.sup x y), (h.inf k).deg_eq D (Bdl.inf x y)]

theorem step [Complete L] (p : IsSubbundlePair X Y) (t : ℝ) : c.Splits ((hn D).step X Y t) := by
  have b := (hn D).step_mem p t
  have l := (hn D).le_step p t; have l' := (hn D).step_le p t; have e := (hn D).h0_step p t
  have M {x} := (hn D).le_step_of_max (x := x) (t := t) p
  generalize (hn D).step X Y t = Z at *
  have b' := Bdl.sup b c.neutral_pow.1
  have r : rk (c.part Z ⊔ c.symm.part (Z ⊔ c.E.pow ι)) = rk Z := by
    have h := rk_sup_add_inf Z (c.E.pow ι); have k := rk_sup_add_inf (Z ⊔ c.E.pow ι) (c.symm.E.pow ι)
    rw [sup_assoc, pow_sup, sup_top_eq, rk_top, rk_pow, rk_symm] at k; rw [rk_pow] at h
    rw [rk_sup]; unfold part; linarith
  rw [← eq_of_le_of_rk_le (M (Bdl.sup (c.bundle_part b) (c.symm.bundle_part b')) (h.trans (sup_le_sup (mono _ l) (mono _ (le_sup_of_le_left l)))) ?_ ?_) r.ge]
  · exact c.splits_sup_part
  · exact sup_le (inf_le_of_left_le l') ((mono _ (sup_le_sup_right l' _)).trans ((c.symm.part_sup_le k.symm).trans inf_le_left))
  · rw [e, r]; linarith [c.deg_le_graded D b, c.le_deg_sup D b b']

omit k in
theorem stable (b : Bdl X) (p : 0 ≤ a) (H : Stable a 0 X) : Stable a 0 (c.part X) := fun Z z => by
  have e := h.deg_eq 0 b
  have d : dist (c.part Z ⊔ c.symm.part X) X ≤ dist Z (c.part X) := by
    have p := dist_sup_sup (c.part Z) (c.symm.part X) (c.part X) (c.symm.part X)
    rw [h.eq, dist_self, add_zero] at p
    exact p.trans (by simpa [part] using dist_inf_inf Z (c.E.pow ι) (c.part X) (c.E.pow ι))
  simp only [deg_zero] at e
  linarith [H _ (Bdl.sup (c.bundle_part z) (c.symm.bundle_part b)), ht_sup_le (c.bundle_part z) (c.symm.bundle_part b), mul_le_mul_of_nonneg_left d p,
    show ht (c.part Z) ≤ _ from ht_inf_neutral z c.neutral_pow]

end Splits

structure Even (X : L.Sub ι) : Prop where
  splits : c.Splits X
  rk_eq : rk (c.part X) = rk c.E * rk X

variable {c}

theorem Even.symm (h : c.Even X) : c.symm.Even X := ⟨h.splits.symm, by rw [rk_symm]; linarith [h.rk_eq, h.splits.rk_eq]⟩

theorem Even.dist_eq (h : c.Even X) (k : c.Even Y) (i : c.Even (X ⊓ Y)) : dist (c.part X) (c.part Y) = rk c.E * dist X Y := by
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← part_inf, h.rk_eq, k.rk_eq, i.rk_eq]; ring

theorem Even.deg_eq [Complete L] (h : c.Even X) (b : Bdl X) (q : ∀ t, c.Even ((hn D).step ⊥ X t)) :
    deg D (c.part X) = rk c.E * deg D X := by
  have k (c : Cut L) (h : c.Even X) (q : ∀ t, c.Even ((hn D).step ⊥ X t)) : deg D (c.part X) ≤ rk c.E * deg D X := by
    simpa using le_of_layers (P := c.Even) (fun Y => deg D (c.part Y)) (rk_nonneg c.E) b h q fun Y' Y s y' y p H => by
      have := (c.slopesLe H p).deg_le (c.isSubbundlePair_part p)
      rw [y.rk_eq, y'.rk_eq] at this; linarith
  have := k c.symm h.symm fun t => (q t).symm
  rw [rk_symm] at this
  linarith [k c h q, h.splits.deg_eq D b]

end Cut
end

theorem Cut.even_of_indep [Tensor L] [Degrees L] (c : Cut L) (h : Indep X c.E) (h' : Indep X c.E') : c.Even X :=
  ⟨le_of_le_of_eq (by simp [symm, c.isCompl.sup_eq_top]) (inf_pow_sup h h'), (rk_inf_pow h).trans (mul_comm ..)⟩

end GaussianFoundations.Roots
end
end

-- Limit/Slopes.lean
section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι : Type} [Finite ι] {K : Lin} {Y' Y : K.Sub ι}

theorem slopesNear_iff [Ranked K] [Degrees K] {D a m} (h : IsSubbundlePair Y' Y) : SlopesNear D Y' Y a m ↔ (hn D).h0 Y' Y (-a) ≤ m :=
  ⟨fun s => (hn D).h0_le h fun X b l l' => by linarith [s X b l l'], fun s X b l l' => by linarith [(hn D).le_h0 h b l l' (-a)]⟩

instance [World K] : PreModel₂ K where
  exists_packing := World.exists_packing
  deg_tens := World.deg_tens
  slopes_tens D E S X' X Y' Y x' x y' y a' a b' b l k := ⟨(World.slopes_tens D E x' x y' y a' a b' b l k).1, fun s t m m' p q => by
    have h := twisted_slopes_add_of_indep D E ⟨a', a, l⟩ ⟨b', b, k⟩
    rw [slopesNear_iff h.left] at p; rw [slopesNear_iff h.right] at q; rw [slopesNear_iff h.pair]
    have := h.h0_le_add s (-(s + t))
    rw [neg_add, add_neg_cancel_left, ← neg_add] at this
    nlinarith [rk_mono l, rk_mono k]⟩

namespace EquivariantLimit
variable {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} [∀ n, Sited (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)] [Sited K] [Degrees K]
  (Λ : EquivariantLimit 𝒰 L c K) [Λ.Diagonal] {X' X : ∀ n, (L n).Sub ι} (h' : Λ.Best X' Y') (h : Λ.Best X Y) (l : ∀ n, X' n ≤ X n)
  {v : I → ℝ} {w : ℝ} (t : Tendsto v 𝒰 (𝓝 w))
include h' h l t

theorem tendsto_harderNarasimhan_h0 (D : ι → K.Div) :
    Tendsto (fun n => (hn fun i => Λ.term n (D i)).h0 (X' n) (X n) (c n * v n) / c n) 𝒰 (𝓝 ((hn D).h0 Y' Y w)) := by
  have y : IsSubbundlePair Y' Y := ⟨h'.finiteHeight_of_best, h.finiteHeight_of_best, h'.lim.le h.lim l⟩
  have x n : IsSubbundlePair (X' n) (X n) := ⟨h'.bdl n, h.bdl n, l n⟩
  refine .congr_dist (f₁ := fun n => (hn fun i => Λ.term n (D i)).h0 (X' n) (X n) (c n * w) / c n) (tendsto_order.2 ⟨fun m k => ?_, fun m k => ?_⟩) ?_
  · by_contra! e
    have := h'.slopesNear h l (D := D) (a := -w) (tendsto_const_nhds (x := m)) (e.mono fun n e => by
      simpa [slopesNear_iff (x n)] using (div_le_iff₀' (Λ.pos n)).1 e)
    rw [slopesNear_iff y, neg_neg] at this; linarith
  · obtain ⟨m', k, k'⟩ := exists_between k
    filter_upwards [Λ.eventually_slopesNear h' h.lim (D := D) (a := -w) (by simp [slopesNear_iff y]) k] with n e
    exact lt_of_le_of_lt ((div_le_iff₀' (Λ.pos n)).2 (by simpa [slopesNear_iff (x n)] using e)) k'
  refine squeeze_zero (g := fun n => |w - v n| * (rk (X n) - rk (X' n))) (by simp) (fun n => ?_)
    (by simpa using (t.const_sub w).abs.mul (h.lim.tendsto_rk.sub h'.lim.tendsto_rk))
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (Λ.pos n), div_le_iff₀ (Λ.pos n)]
  refine (HarderNarasimhanLattice.abs_h0_sub_le _ (x n) ..).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_pos (Λ.pos n)]; ring

theorem tendsto_h0 : Tendsto (fun n => h0 (X' n) (X n) (c n * v n) / c n) 𝒰 (𝓝 (h0 Y' Y w)) := by
  simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero] using Λ.tendsto_harderNarasimhan_h0 h' h l t 0

theorem tendsto_h1 : Tendsto (fun n => h1 (X' n) (X n) (c n * v n) / c n) 𝒰 (𝓝 (h1 Y' Y w)) := by
  simp only [h1, HarderNarasimhanLattice.h1, hn_zero_h0_eq_h0, deg_zero]
  refine ((Λ.tendsto_h0 h' h l t).sub ((h.tendsto_ht.neg.sub h'.tendsto_ht.neg).add (t.mul (h.lim.tendsto_rk.sub h'.lim.tendsto_rk)))).congr fun n => ?_
  have := Λ.pos n; field_simp

end EquivariantLimit
end GaussianFoundations
end

-- LargeExtensions/Roots/Defs.lean
section
namespace GaussianFoundations
open Galois

class HasRoots : Prop where
  out {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {K N : SubField Ω} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] (E : GalExt K N G) (σ : PartialFieldEmb K L) :
    (Neutral : Class L).HasSwaps → K.Rich → (∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → Neutral (σ X)) →
      ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (τ : PartialFieldEmb N L'), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
        (∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, N X → Neutral (τ X)) ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, K X → τ X = φ (σ X)

end GaussianFoundations
end

-- PlanarCrossing/Defs.lean
section
namespace GaussianFoundations.Seed

variable {ι : Type*}

def ofInt (K : Type*) [IntCast K] (Z : ι → ℤ) : ι → K := fun i => Z i

@[simp] lemma ofInt_apply (K : Type*) [IntCast K] (Z : ι → ℤ) (i : ι) : ofInt K Z i = Z i := rfl

def Near (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set (ι → ℤ))), ∀ i, |v i - u i| ≤ ε

def nearSpan (K : Type*) [Field K] (ε : ℝ) (𝓕 : Finset (ι → ℤ)) : Submodule K (ι → K) :=
  Submodule.span K (ofInt K '' {Z | Near ε 𝓕 (ofInt ℝ Z)})

def Rounds (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∀ μ : ℝ, ∃ Z : ι → ℤ, Near ε 𝓕 (μ • v - ofInt ℝ Z)

def crossing (N : ℕ) (x : Fin 4 → Fin N) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def IsSquare {N : ℕ} (ab bc cd da ac bd : ℕ) (F : (Fin 4 → Fin N) → ℤ) : Prop :=
  ∃ (A : Fin N → Fin da → Fin ab → Fin ac → Bool) (B : Fin N → Fin ab → Fin bc → Fin bd → Bool)
    (C : Fin N → Fin bc → Fin cd → Fin ac → Bool) (D : Fin N → Fin cd → Fin da → Fin bd → Bool),
    ∀ x, F x = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      if A (x 0) l i p ∧ B (x 1) i j q ∧ C (x 2) j k p ∧ D (x 3) k l q then 1 else 0

def IsThin (δ : ℝ) (k : ℕ) (F : (Fin 4 → Fin (2 ^ k)) → ℤ) : Prop :=
  ∃ (θ : ℝ) (ab bc cd da ac bd : ℕ), 0 ≤ θ ∧ θ ≤ 1 ∧ IsSquare ab bc cd da ac bd F ∧
    (ab : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧ (cd : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧
    (bc : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧ (da : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧
    (ac : ℝ) ≤ 2 ^ (δ * k) ∧ (bd : ℝ) ≤ 2 ^ (δ * k)

def CrossingBuilt : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
    (𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ 𝓕, IsThin δ k F) ∧
    ofInt ℚ (crossing (2 ^ k)) ∈ nearSpan ℚ (2 ^ (-(C * k))) 𝓕

def Claim : Prop := ¬ CrossingBuilt

end GaussianFoundations.Seed
end

-- Motives/EllipticExample/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Polynomial WeierstrassCurve Affine Matrix

def tateModule (ℓ : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup (ℕ → A) :=
  { carrier := {P | P 0 = 0 ∧ ∀ n, ℓ • P (n + 1) = P n}
    zero_mem' := by simp, add_mem' h h' := by simp [h.1, h.2, h'.1, h'.2]
    neg_mem' h := by simp [h.1, h.2] }

def frobeniusTrace (W : Affine ℤ) (p : ℕ) : ℤ := p + 1 - Nat.card (W⁄(ZMod p)).Point

open Classical in
structure GaloisData.IsTate {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData ℓ 2) (W : Affine ℤ) : Prop where
  β : S.β = 1 / 2
  χ (p : ℕ) : S.χ p = X ^ 2 - C (frobeniusTrace W p) * X + C (p : ℤ)
  ρ : ∃ e : (Fin 2 → ℤ_[ℓ]) ≃+ tateModule ℓ (W⁄Qbar).Point, ∀ σ : GalQ, ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ], S.ρ σ = M.map (↑) ∧
    ∀ v n, Point.map (W' := W) σ.toAlgHom ((e v).1 n) = (e (M *ᵥ v)).1 n

end GaussianFoundations.Motives
end
end

