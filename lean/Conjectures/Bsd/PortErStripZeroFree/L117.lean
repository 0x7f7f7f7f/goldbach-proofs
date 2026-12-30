import Conjectures.Bsd.PortErStripZeroFree.L115
import Conjectures.Bsd.PortErStripZeroFree.L116

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/Recurrence/Limit.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
end GaussianFoundations.SlidingFunctions.RecurrentFamily
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Real Polynomial Set
open GaussianFoundations.Integers (PrimePlace placesOver log_prime_pos primesIn mem_primesIn window_apply)
open Arms (HasPositiveWindowDensity lowOrder Line)
variable {L : Lin} [World L] {ℓ r j : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]}

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.heavy_of_placesOver_le_half (S : M.RecurrenceHypothesis r β Q) (T : Frobenius D Z) (j) (e : 0 < ε) {P : PrimePlace L → Prop} (k : ∀ p : Nat.Primes, M.Good p →
    (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) → (∀ z ∈ (Q p).aroots ℂ, dist (z / ((p : ℝ) ^ β : ℝ)) 1 < ε) →
      placesOver D p {v | ¬P (p, v)} ≤ 2⁻¹) : HasPositiveWindowDensity D P := fun ι i => by
  obtain ⟨_, -, tame⟩ := M.tame_level
  obtain ⟨E, _, -, fix, -⟩ := tame (j + 1) j.succ_pos _ le_rfl
  obtain ⟨c, q, h⟩ := S.near E inferInstance ε e ι i
  refine ⟨.ofReal c * 2⁻¹, by simpa, h.mono fun ξ l => ?_⟩
  classical
  let val : Nat.Primes ↪ ℕ := ⟨_, Nat.Primes.coe_nat_injective⟩
  have sub : {p : ℕ | M.Good p ∧ log p ∈ Ioo ξ (ξ + ι) ∧ (∀ σ, IsFrobenius p σ → σ ∈ E.fixingSubgroup) ∧
      ∀ z ∈ (Q p).aroots ℂ, dist (z / (((p : ℝ) ^ β : ℝ) : ℂ)) 1 < ε} ⊆ ((primesIn ι ξ).map val : Finset ℕ) :=
    fun p m => Finset.mem_map.2 ⟨⟨p, m.1.prime⟩, mem_primesIn.2 (Ioo_subset_Ico_self m.2.1), rfl⟩
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset (s := (primesIn ι ξ).map val) _ (support_indicator_subset.trans sub), Finset.sum_map] at l
  grw [l, Finset.le_sum_of_subadditive ENNReal.ofReal (by simp) (fun _ _ => ENNReal.ofReal_add_le), Finset.sum_mul, window_apply]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [indicator_apply]; split_ifs with m
  swap; · simp
  refine mul_le_mul_right (ENNReal.le_of_add_le_add_right (a := 2⁻¹) (by simp) ?_) _
  rw [ENNReal.inv_two_add_inv_two, ← measure_univ (μ := placesOver D p)]
  exact (measure_univ_le_add_compl _).trans (add_le_add le_rfl (k p m.1 ((T.isFrobenius p).mono fun v ⟨σ, f, i⟩ => mul_inv_cancel_left σ (T.galois _) ▸
    mul_mem (M.antitone_level j.le_succ (fix.le (m.2.2.1 σ f))) (m.1.inertia_le_level j i)) m.2.2.2))

namespace GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
end GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.RecurrentFamily GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
variable (F : Family T c M) (Λ : SubspaceLimitRule (hyperfilter ℕ) L L)

def GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.limit (β : ℝ) (j : ℕ) (ξ : ℝ) : L.SubspaceFlag := Λ.flag fun t => F.A β j t (Z.real (t + ξ))

structure GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.AveragesConverge (β : ℝ) : Prop where
  tends {j : ℕ} : F.N + M.slack ≤ j → ∀ ξ, Λ.Tends (fun t => F.A β j t (Z.real (t + ξ))) (F.limit Λ β j ξ)
  low (j : ℕ) : Λ.Tends (fun _ => R.low M.s j (2 * j)) (R.low M.s j (2 * j))
  prime (p) : Λ.Over (D.div p) (D.div p) (placesOver D p) (placesOver D p)

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.tendsto_add_hyperfilter_atTop (ξ : ℝ) : Tendsto (fun t : ℕ => t + ξ) (hyperfilter ℕ) atTop :=
  (tendsto_atTop_add_const_right _ ξ tendsto_natCast_atTop_atTop).mono_left Nat.hyperfilter_le_atTop

variable [Averaging L]

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.height_le (l : F.N + M.slack ≤ j) (t ξ) : (F.A β j t (Z.real (t + ξ))).height ≤ .ofReal (16 * F.B.top ^ 2 * exp ξ) :=
  (T.height_box_le c F.B F.pos l (F.real ..) ..).trans_eq (by congr 1; simp; ring)

variable (S : M.RecurrenceHypothesis r β Q)
include S

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.exists_settles [HasCopies L] (Fr : Frobenii D) : ∃ Λ, F.AveragesConverge Λ β := by
  have tame {j} (l : F.N + M.slack ≤ j) (ξ : ℝ) : SubspaceLimitRule.IsTameFlag (hyperfilter ℕ) fun t => F.A β j t (Z.real (t + ξ)) := by
    refine .of_height_le (.of_fourth (C := (8 * F.B.top) ^ 4 * gauss4) (.of_forall fun t => ?_)) (.of_forall fun t => F.height_le l t ξ)
    have m : (F.A β j t (Z.real (t + ξ))).MomentLE _ := T.momentLE_box c F.B F.pos l (F.real ..) ..
    have p : 0 ≤ᵐ[(F.A β j t (Z.real (t + ξ))).law] (· ^ 4) := .of_forall fun x => by simp only [Pi.zero_apply]; positivity
    exact ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal p).2 (m.trans_lt (by simp))⟩, (integral_eq_lintegral_of_nonneg_ae p (by fun_prop)).trans_le
      (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) gauss4_nonneg) m)⟩
  obtain ⟨Λ, ⟨k, low⟩, h⟩ := (((SubspaceLimitRule.eventually_keeps _ Fr).and (eventually_countable_forall.2 fun j =>
    SubspaceLimitRule.eventually_tends_const _ (R.low M.s j (2 * j)))).and (eventually_countable_forall.2 fun j : {j // F.N + M.slack ≤ j} =>
    SubspaceLimitRule.eventually_forall_tends (tame j.2) fun ξ ε e => by
      obtain ⟨δ, d, ξ₀, h⟩ := F.continuous_A S e
      filter_upwards [Metric.ball_mem_nhds ξ d] with ξ' m
      filter_upwards [(tendsto_add_hyperfilter_atTop ξ').eventually_ge_atTop ξ₀, (tendsto_add_hyperfilter_atTop ξ).eventually_ge_atTop ξ₀] with t a b
      exact (SubspaceLimitRule.dist_le_d2 _ _).trans (h j j.2 t _ a _ b (by simpa using m)))).exists
  exact ⟨Λ, fun l => h ⟨_, l⟩, low, k.prime⟩

variable {F Λ} (s : F.AveragesConverge Λ β)
include s

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.AveragesConverge.tends_of_tendsto (l : F.N + M.slack ≤ j) {z : ℕ → ℝ} {ξ} (h : Tendsto (fun t => z t - t) (hyperfilter ℕ) (𝓝 ξ)) :
    Λ.Tends (fun t => F.A β j t (Z.real (z t))) (F.limit Λ β j ξ) := by
  refine (s.tends l ξ).congr_d2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_)
  obtain ⟨δ, d, ξ₀, k⟩ := F.continuous_A S e
  filter_upwards [(tendsto_add_hyperfilter_atTop ξ).eventually_ge_atTop ξ₀, (h.add_atTop (tendsto_add_hyperfilter_atTop 0)).eventually_ge_atTop ξ₀, h (Metric.ball_mem_nhds ξ d)] with t a b m
  simpa [abs_of_nonneg (d2_nonneg ..)] using k j l t _ a (z t) (by simpa using b) (by simpa [dist_comm, add_comm] using m)

variable [Ladder T c M]

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.AveragesConverge.congruent (e : 0 < ε) {a : ℝ} (q : 0 < a) : ∃ h > 0, ∃ δ > 0, ∀ᶠ j in atTop, ∀ p : Nat.Primes, M.Good p →
    (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) → (∀ z ∈ (Q p).aroots ℂ, dist (z / ((p : ℝ) ^ β : ℝ)) 1 < δ) →
      ∀ ξ, placesOver D p {v | ε < rampDist v (D.thick h ξ (p, v)) (F.limit Λ β j ξ) (F.limit Λ β j (ξ + log p))} ≤ .ofReal a := by
  obtain ⟨h, h₀, δ, d, ret⟩ := F.exists_near_recurrence S (mul_pos e q)
  refine ⟨h, h₀, δ, d, ?_⟩
  filter_upwards [ret, eventually_ge_atTop (F.N + M.slack), eventually_ge_atTop F.B.a] with j ret l l' p g split near ξ
  have := log_prime_pos p
  refine (ofReal_measureReal (by finiteness)).ge.trans (ENNReal.ofReal_le_ofReal (not_lt.1 fun lt => ?_))
  obtain ⟨t, lt, w⟩ := ((((s.prime p).law_rampDist (Δ := h * log p * exp ξ) (s.tends l ξ) (s.tends l (ξ + log p)) (by positivity)).eventually_lt
    (isOpen_Ioi (a := ε)) lt).and ((tendsto_add_hyperfilter_atTop ξ).eventually (ret p g near))).exists
  refine lt.not_ge (ENNReal.toReal_le_of_le_ofReal q.le ?_)
  simp only [mem_Ioi, ← not_le]
  refine (w t _ (Z.pos_real _)).fails e (split.mono fun v m η k => ?_)
  rw [F.A_mul l' m, T.pos_θ, add_sub_cancel_left, add_assoc] at k
  exact ⟨(rampDist_nonneg ..).trans k, fun h => k.trans h.le⟩

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.AveragesConverge.limit_rampDist_shift_le (Ξ : Finset ℝ) (e : 0 < ε) : ∀ᶠ j in atTop, ∃ h > 0,
    HasPositiveWindowDensity D fun ω => ∀ ξ ∈ Ξ, rampDist ω.2 (lowOrder D h ω) (F.limit Λ β j ξ) (F.limit Λ β j (ξ - log ω.1)) ≤ ε := by
  obtain ⟨C, le⟩ := Ξ.bddBelow
  obtain ⟨a, q, small⟩ := exists_pos_mul_lt (a := (2⁻¹ : ℝ)) (by simp) Ξ.card
  obtain ⟨h, h₀, δ, d, ret⟩ := s.congruent S e q
  refine ret.mono fun j ret => ⟨h * exp C, by positivity, heavy_of_placesOver_le_half S T.toFrobenius j d fun p g split near => ?_⟩
  refine (measure_mono_ae ?_).trans ((measure_biUnion_finset_le Ξ _).trans ((Finset.sum_le_sum fun ξ m => ret p g split near (ξ - log p)).trans ?_))
  · filter_upwards [ae_ord_pos D p] with v o (n : ¬_)
    obtain ⟨ξ, k, n⟩ := not_forall₂.1 n
    have := log_prime_pos p; have pp := GaussianFoundations.Integers.prime_pos p
    refine mem_iUnion₂.2 ⟨ξ, k, (not_le.1 n).trans_le ?_⟩
    rw [sub_add_cancel, rampDist_comm]
    refine rampDist_mono _ _ _ (by positivity) ?_
    grw [lowOrder, PrimeDivisors.thick, exp_sub, exp_log pp, le k]; apply le_of_eq; ring
  · simpa [ENNReal.ofReal_inv_of_pos] using ENNReal.ofReal_le_ofReal small.le

variable [HasCopies L]

omit S in
theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.AveragesConverge.graded : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∃ G, IsGrading G ∧ ∀ ξ, d2 (G (F.limit Λ β (2 * j) ξ)) (F.limit Λ β j ξ) ≤ ε j := by
  obtain ⟨κ, -, ε, tiny, h⟩ := Ladder.lower (T := T) (c := c) (M := M) F.B.top
  obtain ⟨η, tiny', k⟩ := exists_tiny (P := fun _ _ => True) (by simp)
  refine ⟨_, tiny.add tiny', ?_⟩
  filter_upwards [h, k, eventually_ge_atTop (F.N + M.slack), eventually_gt_atTop (10 * F.N)] with j h k l l'
  obtain ⟨G, g, near⟩ := exists_grading (R := κ • R.low M.s j (2 * j)) (S := R.site '' (block 0 M.s 0 j ∪ .inr '' univ)) ((to_countable _).image _)
    ((R.neutral_q _).smul (isLat_class _) κ) (.smul (fun t => On.compl (R.on_q _ t) ((disjoint_image_iff R.site.injective).2 (by
      refine Disjoint.mono_right (Finset.coe_subset.2 (Finsupp.support_indicator_subset (block 0 M.s j (2 * j)) _)) (disjoint_left.2 ?_)
      rintro (⟨_, _, _⟩ | _) <;> simp; omega))) (isLat_class _) κ) k.1
  refine ⟨G, g, fun ξ => (near _ _ ((s.tends l ξ).on (.of_forall fun t => F.on_box l (F.real ..) _ _ fun _ => dependsOn_univ _))).trans (add_le_add_left ?_ _)⟩
  refine le_of_tendsto (((s.tends (by omega) ξ).add ((s.low j).smul κ)).d2 ((s.tends l ξ).add ((s.low j).smul κ))) ?_
  filter_upwards [(tendsto_add_hyperfilter_atTop ξ).eventually_ge_atTop ((2 * j : ℕ) ^ (1 / 4 : ℝ))] with t high
  simpa only [Tower.narrow, T.marks_shifted] using h F.N F.pos l'.le (2 * j) ⟨by omega, le_rfl⟩ _
    (F.B.fits_shifted T.galois (F.real (exp (β * Z.pos (Z.real (t + ξ)))) (Z.real (t + ξ))) (by omega)) t (Z.real (t + ξ)) (by rwa [Z.pos_real])

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.AveragesConverge.levels (p : 0 < ε) : ∀ᶠ j in atTop, ∃ e, Levels D (fun a => F.limit Λ β (2 ^ a * j)) e ∧ e 0 ≤ ε := by
  obtain ⟨η, tiny, h⟩ := s.graded
  obtain ⟨e, tiny, k⟩ := tiny.exists_tail
  filter_upwards [eventually_forall_ge_atTop.2 (h.and k), tiny.eventually_le p, eventually_ge_atTop (F.N + M.slack), eventually_gt_atTop 0] with j h small l pos
  have le a : j ≤ 2 ^ a * j := Nat.le_mul_of_pos_left _ (by simp)
  have top : Tendsto (2 ^ · * j) atTop atTop := tendsto_atTop_mono (fun a : ℕ => a.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ pos)) tendsto_id
  refine ⟨fun a => e (2 ^ a * j), ⟨⟨_, by positivity, fun a ξ => (s.tends (l.trans (le a)) ξ).height_le (.of_forall fun t => F.height_le (l.trans (le a)) t ξ)⟩,
    fun a => Metric.uniformity_basis_dist.uniformContinuous_iff Metric.uniformity_basis_dist_le |>.2 fun ε p => ?_, tiny.tendsto.comp top,
    fun a => (h _ (le a)).1.imp fun G g => ⟨g.1, fun ξ => ?_⟩, fun Ξ ε p => top.eventually (s.limit_rampDist_shift_le S Ξ p)⟩, by simpa⟩
  · obtain ⟨δ, d, ξ₀, k⟩ := F.continuous_A S p
    refine ⟨δ, d, fun ξ ξ' m => le_of_tendsto ((s.tends (l.trans (le a)) ξ).d2 (s.tends (l.trans (le a)) ξ')) ?_⟩
    filter_upwards [(tendsto_add_hyperfilter_atTop ξ).eventually_ge_atTop ξ₀, (tendsto_add_hyperfilter_atTop ξ').eventually_ge_atTop ξ₀] with t x y using k _ (l.trans (le a)) t _ x _ y (by simpa using m)
  · grw [pow_succ', mul_assoc, g.2, ← (h _ (le a)).2.2, ← le_abs_self]

omit s S [HasCopies L] in
set_option maxHeartbeats 460000 in
private theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.dense_hyperfilter {p : Nat.Primes} {G : ℕ} {k : ℕ → ℕ}
    (P : 0 < log p) (m : ∀ t : ℕ, k t ∈ Icc ⌈t / log p⌉₊ (⌈t / log p⌉₊ + G)) :
    ∃ ξ : ℝ, Tendsto (fun t : ℕ => k t * log p - 1 - t) (hyperfilter ℕ) (𝓝 ξ) ∧
      Tendsto (fun t : ℕ => k t * log p - 1 + log p - t) (hyperfilter ℕ) (𝓝 (ξ + log p)) ∧
      Tendsto k (hyperfilter ℕ) atTop := by
  obtain ⟨ξ, -, lim⟩ := (isCompact_Icc (a := -1) (b := (G + 1) * log p)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun t => k t * log p - 1 - t) (by
    refine Eventually.of_forall (f := (hyperfilter ℕ : Filter ℕ)) fun t => ⟨?_, ?_⟩
    · linarith [(div_le_iff₀ P).1 (Nat.ceil_le.1 (m t).1)]
    · dsimp only; grw [(m t).2, Nat.cast_add, Nat.ceil_lt_add_one (by positivity)]; field_simp; linarith)
  replace lim : Tendsto (fun t : ℕ => k t * log p - 1 - t) (hyperfilter ℕ) (𝓝 ξ) := lim
  have ht : Tendsto (fun t : ℕ => (t : ℝ) / log p) (hyperfilter ℕ) atTop := by
    simpa only [add_zero] using (tendsto_add_hyperfilter_atTop 0).atTop_div_const P
  refine ⟨ξ, lim, (lim.add_const (log p)).congr fun t => ?_, ?_⟩
  · ring
  · exact tendsto_atTop_mono (fun t => (m t).1) (tendsto_nat_ceil_atTop.comp ht)

omit s S [HasCopies L] in
private theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.consecutive_angles {f : ℕ → ℝ} {i : ℕ}
    (h : |f (i + 1) - f i| < ε) (hn : ∀ j, |f (i+j) - f j| ≤ ε)
    (z : f 0 = r) : (r : ℝ) - 3 * ε ≤ f 1 := by
  have a := abs_le.1 (hn 0)
  rw [add_zero, z] at a
  have b := abs_lt.1 h
  have d := abs_le.1 (hn 1)
  linarith only [a.1, b.1, d.2]

omit [HasCopies L] in
set_option maxHeartbeats 330000 in
private theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.AveragesConverge.visible_often {p : Nat.Primes} {k : ℕ → ℕ} {ξ : ℝ} (l : F.N + M.slack ≤ j)
    (lim : Tendsto (fun t : ℕ => k t * log p - 1 - t) (hyperfilter ℕ) (𝓝 ξ))
    (lim' : Tendsto (fun t : ℕ => k t * log p - 1 + log p - t) (hyperfilter ℕ) (𝓝 (ξ + log p)))
    (close : 2⁻¹ < (placesOver D p).real {v | rampDist v (exp ξ * D.ord p v) (F.limit Λ β j ξ) (F.limit Λ β j (ξ + log p)) < 1 / 8}) :
    ∀ᶠ t : ℕ in (hyperfilter ℕ : Filter ℕ), 2⁻¹ < (placesOver D p).real {v | rampDist v (exp ξ * D.ord p v)
      (F.A β j t (Z.real (k t * log p - 1))) (F.A β j t (Z.real (k t * log p - 1 + log p))) < 1 / 8} := by
  have t₁ := s.tends_of_tendsto S l (z := fun t : ℕ => k t * log p - 1) (ξ := ξ) lim
  have t₂ := s.tends_of_tendsto S l (z := fun t : ℕ => k t * log p - 1 + log p) (ξ := ξ + log p) lim'
  have law := (s.prime p).law_rampDist t₁ t₂ (exp_pos ξ)
  have h := law.eventually_lt (S := Set.Iio (1 / 8 : ℝ)) (c := 2⁻¹) isOpen_Iio
  simp only [Set.mem_Iio] at h
  exact h close

omit [HasCopies L] in
set_option maxHeartbeats 330000 in
theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.AveragesConverge.visible (e : 0 < ε) (sees : F.Sees (exp β * ε) (exp β * (r + r))) : ∀ᶠ j in atTop, ∀ᶠ p : Nat.Primes in cofinite,
    (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) →
      (∀ ξ, 2⁻¹ < (placesOver D p).real {v | rampDist v (exp ξ * D.ord p v) (F.limit Λ β j ξ) (F.limit Λ β j (ξ + log p)) < 1 / 8}) →
        r - 3 * ε ≤ angleSum β Q p 1 := by
  filter_upwards [F.visible S sees, eventually_ge_atTop (F.N + M.slack)] with j h l
  filter_upwards [h, eventually_good M] with p h g split close
  have P := log_prime_pos p
  obtain ⟨G, dense⟩ := exists_dense S g e
  obtain ⟨k, km⟩ := Classical.axiomOfChoice (fun t : ℕ => dense ⌈t / log p⌉₊)
  obtain ⟨ξ, lim, lim', top⟩ := dense_hyperfilter (p := p) (k := k) (G := G) P (fun t => (km t).1)
  have he := s.visible_often S (p := p) (k := k) (ξ := ξ) l lim lim' (close ξ)
  have hd := (lim.rexp.mul_const 2⁻¹).eventually_le_const (u := exp ξ) (by linarith only [exp_pos ξ])
  obtain ⟨t, often, hk, deep⟩ := (he.and ((top.eventually (h split)).and hd)).exists
  exact consecutive_angles (f := angleSum β Q p) (i := k t) (hk t (exp ξ) deep often) (km t).2 (angleSum_zero S g)

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.AveragesConverge.exists_recurrent (e : 0 < ε) (sees : F.Sees (exp β * ε) (exp β * (r + r))) : ∃ (C : ℝ → L.SubspaceFlag) (X : ℝ → L.Sub Unit) (j : ℕ), Recurrent D X ∧
    (∀ {Z : Flow} {N : Galois.SubField L} {ρ : GaussianFoundations.Integers.Acts Z N}, LiesAlong ρ X → ∃ l : Line Z, l.Holds ρ C) ∧
    ∀ᶠ p : Nat.Primes in cofinite, (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) →
      (∀ ξ, placesOver D p {v | ¬rampDist v (exp ξ * D.ord p v) (C ξ) (C (ξ + log p)) ≤ 1 / 32} ≤ .ofReal 4⁻¹) → r - 3 * ε ≤ angleSum β Q p 1 := by
  obtain ⟨j, ⟨η, f, small⟩, h⟩ := ((s.levels S (ε := 1 / 32) (by simp)).and (s.visible S e sees)).exists
  obtain ⟨C, X, near, recur, holds⟩ := f.exists_recurrent
  simp only [pow_zero, one_mul] at near
  refine ⟨C, X, j, recur, holds, h.mono fun p h split close => h split fun ξ => ?_⟩
  have := (measureReal_mono (μ := placesOver D p) (s₁ := univ) fun v _ => ?_).trans ((measureReal_union_le
    {v | rampDist v (exp ξ * D.ord p v) (F.limit Λ β j ξ) (F.limit Λ β j (ξ + log p)) < 1 / 8} _).trans
      (add_le_add_right (ENNReal.toReal_le_of_le_ofReal (by simp) (close ξ)) _))
  · rw [probReal_univ] at this; linarith
  have := abs_le.1 ((Arms.abs_rampDist_sub_le v (exp ξ * D.ord p v) ..).trans (add_le_add (near ξ) (near (ξ + log p))))
  simp only [mem_union, mem_ofPred_eq]; by_contra! k; linarith

end
end
end
end

-- SlidingFunctions/Recurrence/Crossing.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open Lin.Sub Filter Topology Set Galois Rules MeasureTheory GaussianFoundations.Integers GaussianFoundations.Motives
open Arms (probably probably_iff probably_of_ae move)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]
  (D : PrimeDivisors L Nat.Primes) {ε h : ℝ}

variable (Z) in
def large : Filter ((Nat.Primes × Z) × L.Place) := probably (cofinite.comap Prod.fst) (placesOver D ·.1)

abbrev deep (h : ℝ) (x : (Nat.Primes × Z) × L.Place) : ℝ := h * Real.log x.1.1 * Z.exp x.1.2 * D.ord x.1.1 x.2

theorem large_liesOver : ∀ᶠ x in large Z D, LiesOver D x.1.1 x.2 := probably_of_ae (.of_forall fun i => ae_liesOver D i.1)

theorem deep_mono (x : (Nat.Primes × Z) × L.Place) : Monotone (deep D · x) := fun _ _ _ => by
  have := Places.order_nonneg (D.div x.1.1) x.2; have := Z.exp_pos x.1.2
  simp only [deep]; gcongr

variable {D} in
theorem deep_pos {x : (Nat.Primes × Z) × L.Place} (p : 0 < h) (o : LiesOver D x.1.1 x.2) : 0 < deep D h x :=
  mul_pos (mul_pos (mul_pos p (log_prime_pos _)) (Z.exp_pos _)) o.pos

variable {Θ : GaussianFoundations.Integers.Theta L} (N : Cover Θ Z) (θ : PrimePlace L → Z)

def Agrees (X : L.Sub ι) : Prop :=
  ∀ ε > 0, ∃ h > 0, ∀ᶠ x in large Z D, locDist x.2 (deep D h x) (N.act x.1.2 X) (N.act (x.1.2 * θ (x.1.1, x.2)) X) ≤ ε

variable [HasCopies L]

theorem large_sup {X Y : L.Sub ι} (x : N.field X) (y : N.field Y) (e : 0 < ε) (p : 0 < h) : ∀ᶠ x in large Z D,
    rk (N.act x.1.2 X ⊔ N.act x.1.2 Y) - rk (redAt x.2 (deep D h x) (N.act x.1.2 X) ⊔ redAt x.2 (deep D h x) (N.act x.1.2 Y)) ≤ ε := by
  replace e : 0 < ε / 5 := by positivity
  obtain ⟨A, a, dA, C, hA⟩ := Twist.exists_finiteHeight N x e
  obtain ⟨B, b, dB, C', hB⟩ := Twist.exists_finiteHeight N y e
  refine probably_iff.2 fun c q => ((((tendsto_log_prime.const_mul_atTop p).const_div_atTop ((C + C') / (ε / 5))).eventually_le_const q).comap _).mono
    fun ⟨r, z⟩ l => ?_
  have := Z.exp_pos z; have := log_prime_pos r
  have k := ((cost_lengthBound_sup (hA z).1 (hB z).1).le (K := (C + C') * Z.exp z) (by
    linarith [(hA z).2, (hB z).2, ht_nonneg (Bdl.inf (hA z).1 (hB z).1), ht_nonneg (Bdl.sup (hA z).1 (hB z).1)])).measure_le D e r
      (Δ := h * Real.log r * Z.exp z) (by positivity)
  refine (ofReal_measureReal (by finiteness)).ge.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ ((k.trans_eq (by field_simp)).trans l)))
  refine measureReal_mono fun v (m : ¬_) => ⟨_, le_rfl, ?_⟩
  let d := h * Real.log r * Z.exp z * D.ord r v
  have u := (abs_rk_sub_le _ _).trans (dist_sup_sup (N.act z X) (N.act z Y) (N.act z A) (N.act z B))
  have w := (abs_rk_sub_le _ _).trans ((dist_sup_sup ..).trans
    (add_le_add ((redAt v d).dist_le (N.act z X) (N.act z A)) ((redAt v d).dist_le (N.act z Y) (N.act z B))))
  rw [PartialRankEmbedding.dist_eq _ x a, PartialRankEmbedding.dist_eq _ y b, abs_le] at u w
  dsimp only [deep, d] at m w; linarith!

variable {D N θ} in
theorem Agrees.step {X Y : L.Sub ι} {U V : L.Sub κ} {B : L.Sub μ} (x : Agrees D N θ X) (y : Agrees D N θ Y) (u : N.field U) (w : N.field V)
    (H : ∀ z v, RegularPlace v → ∀ a > 0, ∀ u, locDist v a (N.act z B) (N.act u B) ≤ 2 * (locDist v a (N.act z X) (N.act u X) +
      locDist v a (N.act z Y) (N.act u Y) + (rk (N.act z U ⊔ N.act z V) - rk (redAt v a (N.act z U) ⊔ redAt v a (N.act z V))))) :
    Agrees D N θ B := fun ε e => by
  replace e : 0 < ε / 6 := by positivity
  obtain ⟨h, p, x⟩ := x _ e
  obtain ⟨k, q, y⟩ := y _ e
  refine ⟨min h k, lt_min p q, ?_⟩
  filter_upwards [x, y, large_sup D N u w e (lt_min p q), large_liesOver D] with ω a b c o
  replace a := (monotone_locDist _ _ _ (deep_mono D ω (min_le_left h k))).trans a
  replace b := (monotone_locDist _ _ _ (deep_mono D ω (min_le_right h k))).trans b
  exact (H _ _ o.regular _ (deep_pos (lt_min p q) o) _).trans (by linarith)

def agreeing : SubField L where
  Mem X := N.field X ∧ Agrees D N θ X
  top := ⟨by simp, fun ε e => ⟨1, one_pos, .of_forall fun x => (locDist_le ..).trans (by simp [e.le])⟩⟩
  inf {_ _ X Y} x y := ⟨N.field.inf x.1 y.1, x.2.step y.2 x.1 y.1 fun z v reg a p u => by
    have r : rk (redAt v a (N.act z (X ⊓ Y))) = rk (redAt v a (N.act u (X ⊓ Y))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (N.field.inf x.1 y.1)]
    simp only [reg.locDist_eq p]
    rw [dist_comm, dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_inf _ x.1 y.1, PHom.map_inf _ x.1 y.1]
    grw [excess_mono₃ ((redAt v a).inf_le (N.act u X) (N.act u Y)) le_rfl, excess_le_dist₂, dist_triangle_left _ _ (redAt v a (N.act z X) ⊓ redAt v a (N.act z Y)), dist_inf_inf, dist_inf_redAt]
    simp⟩
  map {_ _ _ _ f X} x := ⟨N.field.map x.1, x.2.step x.2 x.1 (V := ker f) (N.field.comap N.field.bot) fun z v reg a p u => by
    have r : rk (redAt v a (N.act z (X.map f))) = rk (redAt v a (N.act u (X.map f))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (N.field.map x.1)]
    simp only [reg.locDist_eq p]
    rw [dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_map _ f x.1, PHom.map_map _ f x.1]
    grw [excess_mono₃ le_rfl ((redAt v a).map_le (N.act u X) f), excess_le_dist₂, dist_triangle_left _ _ ((redAt v a (N.act z X)).map f), dist_map_le]
    rw [N.act.const (X := ker f) z (Neutral.comap Neutral.bot), ← rk_map_sub_eq, dist_of_le ((redAt v a).map_le (N.act z X) f), Spec.rk_eq]
    linarith [dist_nonneg (x := redAt v a (N.act z X)) (y := redAt v a (N.act u X))]⟩
  comap {_ _ _ _ f X} x := ⟨N.field.comap x.1, x.2.step x.2 (U := .map f ⊤) (N.field.map N.field.top) x.1 fun z v reg a p u => by
    have r : rk (redAt v a (N.act z (X.comap f))) = rk (redAt v a (N.act u (X.comap f))) := by simp only [Spec.rk_eq, PartialRankEmbedding.rk_eq _ (N.field.comap x.1)]
    simp only [reg.locDist_eq p]
    rw [dist_comm, dist_eq_two_mul_excess, r, add_sub_cancel_right, PHom.map_comap _ f x.1, PHom.map_comap _ f x.1]
    grw [excess_mono₃ ((redAt v a).comap_le (N.act u X) f) le_rfl, excess_le_dist₂, dist_triangle_left _ _ ((redAt v a (N.act z X)).comap f), dist_comap_le]
    rw [dist_comm (Lin.Sub.comap ..), dist_of_le ((redAt v a).comap_le (N.act z X) f), N.act.const (X := .map f ⊤) z (Neutral.map Neutral.top),
      redAt_map (v := v) (a := a) f Neutral.top]
    simp only [Spec.rk_eq, rk_comap, exc, Lax.map_top]
    linarith [dist_nonneg (x := redAt v a (N.act z X)) (y := redAt v a (N.act u X))]⟩
  closed ι _ := isClosed_of_closure_subset fun X m => by
    have x : N.field X := closure_minimal (s := {X : L.Sub ι | N.field X ∧ Agrees D N θ X}) (fun _ h => h.1) (N.field.closed ι) m
    refine ⟨x, fun ε e => ?_⟩
    replace e : 0 < ε / 3 := by positivity
    obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m _ e
    refine (y.2 _ e).imp fun h k => ⟨k.1, k.2.mono fun ω l => (locDist_le_add _ _ _ _ _ _).trans ((add_le_add l le_rfl).trans ?_)⟩
    simp only [PartialRankEmbedding.dist_eq _ x y.1]; linarith
  perm_mem g X x := ⟨N.field.perm_mem g x.1, by simpa only [Agrees, PartialFieldEmb.map_perm _ g x.1, locDist_perm] using x.2⟩

variable {D N} {F : Frobenii D} (T : Motives.Tower F N.act)

theorem agreeing_K (q : Onto Z Z') (lie) {α} {w : ℕ} (o : IsOpenProfile α) (k : ∀ z, 0 < α z → -1 ≤ Z'.pos z ∧ α z = 1) (m : mass α < w) :
    agreeing D N T.frob ((T.curve q lie).K w α) := by
  have i : GaloisCurveConstruction.Inside N.act q (T.curve q lie) := ⟨T.mem_K q lie, T.act_K q lie⟩
  have e := T.frob_curve q lie
  generalize T.curve q lie = C at *
  refine ⟨i.mem .., fun ε p => ?_⟩
  obtain ⟨δ, l, d, d'⟩ := ((nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun δ => (1 + δ) * mass α) (g := fun _ => (w : ℝ)) (by fun_prop) (by fun_prop)
    (by simpa)) |> Eventually.and) (Ioo_mem_nhdsGT (half_pos p))).exists
  refine ⟨δ * Real.exp (-1), by positivity, probably_of_ae ((C.eventually_good.comap _).mono fun ⟨p, z⟩ g => (C.crossing_all p g).mono fun v h => ?_)⟩
  have z0 := Z.exp_pos z; have p0 := prime_pos p
  rw [locDist_comm, i.act _ o m, i.act _ o m]
  refine (GaloisCurveConstruction.locDist_shift_le o d.le l ?_).trans (by linarith)
  convert h w _ _ ((o.shift (q z)).smul (t := 1 + δ) (by linarith)) (o.shift (q (z * T.frob (p, v)))) (by simpa)
    (δ * (Real.exp (-1) * Z.exp z * Real.exp (Real.log p))) (by positivity) fun y n => ?_ using 1
  · simp only [deep, Real.exp_log p0]; field_simp
  obtain ⟨a, b⟩ := k _ n
  simp only [Z'.pos_mul, Z'.pos_inv, q.pos_hom, Z.pos_mul, T.pos_frob] at a
  simp only [map_mul, mul_inv_rev] at b
  simp [Flow.shift, e, mul_assoc, b, Flow.exp, ← Real.exp_add, div_le_iff₀ (Real.exp_pos _), d]; linarith

theorem agrees {X : L.Sub ι} (x : N.field X) : Agrees D N T.frob X := by
  suffices agreeing D N T.frob X from this.2
  refine N.facts.intermediate ?_ (fun _ _ _ h => h.1) x fun g fix => ?_
  · have i : GaloisCurveConstruction.Inside N.act _ (T.curve (.ofHom Z.toLine) Flow.line.lie) := ⟨T.mem_K _ _, T.act_K _ _⟩
    refine i.le_fieldOf.trans (fieldOf_le.2 ⟨fun _ _ X n => ⟨N.act.constants_le n, fun ε e =>
      ⟨1, one_pos, .of_forall fun x => (locDist_le ..).trans (by simp [N.act.const _ n, e.le])⟩⟩, fun u => ⟨N.act.mem u (i.mem ..), fun ε p => ?_⟩⟩)
    obtain ⟨t, t0, k⟩ := (agreeing_K T (.ofHom Z.toLine) Flow.line.lie (w := 4) GaloisCurveConstruction.isOpenProfile_band₃
      (fun _ h => (GaloisCurveConstruction.pos_and_eq_one_of_halfBandIndicator_pos h).imp_left (by grind)) (by simp)).2 ε p
    refine ⟨t * Z.exp u, mul_pos t0 (Z.exp_pos u), probably_iff.2 fun c q => eventually_comap.2 ((eventually_comap.1 (probably_iff.1 k c q)).mono fun p h z e => ?_)⟩
    simpa [i.mem, deep, mul_assoc, mul_left_comm (Z.exp u)] using h (z.1, u * z.2) e
  suffices g = 1 from this ▸ N.act.one_apply x
  by_contra n
  obtain ⟨Z', f, lie, ker⟩ := exists_lie_hom (compl_singleton_mem_nhds (x := g.1) (y := 1) fun e => n (Subtype.ext e.symm))
  let C := T.curve (.ofHom f) lie
  obtain ⟨p, good⟩ := C.eventually_good.exists
  obtain ⟨v, s⟩ := (C.apart_all p good).exists
  refine ker g (GaloisCurveConstruction.Separates.eq_one_of_le s C.rk_K (by simpa [Z.mem_ker.1 g.2] using log_prime_pos p) one_pos fun α o k w m => ?_) rfl
  rw [one_mul] at m
  rw [one_smul, ← fix _ _ (agreeing_K T (.ofHom f) lie o k m)]; exact (congrArg (Places.val v ·) (T.act_K (.ofHom f) lie g o m)).ge

open GaussianFoundations.Flag

theorem large_rampDist {y : L.SubspaceFlag} (h : y.In (N.field ·)) (e : 0 < ε) : ∀ᶠ x in large Z D,
    rampDist x.2 (Z.exp x.1.2 * D.ord x.1.1 x.2) (move N.act x.1.2 y) (move N.act (x.1.2 * T.frob (x.1.1, x.2)) y) ≤ 3 * ε := by
  obtain ⟨z, n, f, d, b, p, s, -⟩ := Arms.exists_steps N.act h e
  have step : ∀ X ∈ range z, ∀ᶠ x in large Z D,
      locDist x.2 (4 * b * Z.exp x.1.2 * D.ord x.1.1 x.2) (N.act x.1.2 X) (N.act (x.1.2 * T.frob (x.1.1, x.2)) X) ≤ ε ^ 2 / (8 * b ^ 2) :=
    forall_mem_range.2 fun t => by
      obtain ⟨h, q, k⟩ := agrees T (n t) (ε ^ 2 / (8 * b ^ 2)) (by positivity)
      filter_upwards [k, Arms.probably_of (((tendsto_log_prime.const_mul_atTop q).eventually_ge_atTop (4 * b)).comap _)] with x k l
      have := Places.order_nonneg (D.div x.1.1) x.2; have := Z.exp_pos x.1.2
      exact (monotone_locDist _ _ _ (by grw [l])).trans k
  filter_upwards [f.eventually_all.2 step, large_liesOver D] with x l o
  have := o.pos; have := Z.exp_pos x.1.2
  generalize x.1.2 * T.frob (x.1.1, x.2) = u at *
  have s' u := Arms.lawSupportedIn_move (ρ := N.act) (u := u) n s
  have : rampDist x.2 (Z.exp x.1.2 * D.ord x.1.1 x.2) (move N.act x.1.2 z) (move N.act u z) ≤ ε := by
    refine le_of_sq_le_sq ((rampDist_sq_le _ _ (s' _) (s' _)).trans ?_) e.le
    grw [sub_neg_eq_add, rampDist₁_le_reduced (b := 4 * b * Z.exp x.1.2 * D.ord x.1.1 x.2) o.regular (s' _) (s' _) (by positivity) (by positivity) (le_of_eq (by ring)),
      integral_mono (integrable_locDist_step ..) ((continuous_const (y := ε ^ 2 / (8 * b ^ 2))).integrableOn_Icc (a := -b) (b := b)
        |>.integrable_indicator measurableSet_Icc) fun t => ?_]
    · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; apply le_of_eq; field_simp; ring
    simp only [Arms.move_apply n, indicator_apply, mem_Icc]
    split_ifs with m
    · exact l _ ⟨t, rfl⟩
    refine (locDist_le ..).trans ?_
    obtain k | k := not_and_or.1 m
    · simp [top_le_iff.1 ((lawSupportedIn_Icc_iff.1 s).1.ge.trans (z.antitone (not_le.1 k).le))]
    · simp [(lawSupportedIn_Icc_iff.1 s).2 t (not_le.1 k)]
  have m := Arms.abs_rampDist_sub_le x.2 (Z.exp x.1.2 * D.ord x.1.1 x.2) (move N.act x.1.2 z) (move N.act u z) (move N.act x.1.2 y) (move N.act u y)
  rw [Arms.d2_move n h, Arms.d2_move n h, abs_le] at m
  linarith

theorem placesOver_not_rampDist_le {l : Arms.Line Z} {C : ℝ → L.SubspaceFlag} (h : l.Holds N.act C) (e : 0 < ε) {c : ℝ} (q : 0 < c) : ∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite,
    (∀ᵐ v ∂placesOver D p, dist (T.frob (p, v)) (l.toFun (Real.log p)) < δ) →
      ∀ ξ, placesOver D p {v | ¬rampDist v (Real.exp ξ * D.ord p v) (C ξ) (C (ξ + Real.log p)) ≤ ε} ≤ .ofReal c := by
  replace e : 0 < ε / 4 := by positivity
  obtain ⟨δ, d, near⟩ := Metric.continuous_iff.1 (Arms.continuous_move (ρ := N.act) h.1) 1 _ e
  refine ⟨δ, d, (eventually_comap.1 (probably_iff.1 (large_rampDist T h.1 e) c q)).mono fun p k a ξ =>
    le_trans (measure_mono_ae (a.mono fun v a => mt fun r => ?_)) (k (p, l.toFun ξ) rfl)⟩
  simp only [Flow.exp, l.pos, h.2] at r
  have := near (l.toFun ξ * T.frob (p, v) * (l.toFun (ξ + Real.log p))⁻¹) (by
    rwa [← dist_mul_right _ _ (l.toFun (ξ + Real.log p)), inv_mul_cancel_right, one_mul, l.add, dist_mul_left])
  rw [Sq.dist_eq, ← Arms.d2_move (ρ := N.act) (u := l.toFun (ξ + Real.log p)) (Arms.move_in h.1) (Arms.move_in h.1), Arms.move_move h.1, Arms.move_move h.1,
    inv_mul_cancel_right, one_mul, h.2] at this
  exact (rampDist_triangle ..).trans ((add_le_add r ((rampDist_le_l2Dist ..).trans this.le)).trans (by linarith))

end GaussianFoundations.SlidingFunctions.RecurrentFamily
end
end

-- SlidingFunctions/Recurrence/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Real Polynomial Set RecurrentFamily
open GaussianFoundations.Integers (Cover)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {Z : Flow} {M : Coefs ℓ} {β : ℝ} {Q : ℕ → ℤ[X]}

theorem RecurrentFamily.exists_family {D : PrimeDivisors L Nat.Primes} (T : Tower D Z) (c : Lead R) (B : Frame M) [Values T] [Ladder T c M] [Maximum T c B]
    {a₀ : ℝ} (p : 0 < a₀) (a₁ : ℝ) : ∃ F : Family T c M, F.Sees a₀ a₁ := by
  obtain ⟨N, pos, max, hides⟩ := ((eventually_gt_atTop 0).and ((Maximum.out (T := T) (c := c) (B := B)).and
    (Scrambling.hides_mul (c := c) (8 * B.top) a₁ a₀ p (1 / 4) (by simp)))).exists
  obtain ⟨K, e⟩ := Control.exists_digits (ℓ := ℓ) (Finset.range (2 * N))
  let F : Family T c M := ⟨B, N, pos, (K.u · / K.U), K.reads_u.finitary.map fun a : ℕ => a / K.U, fun x => by
    rw [abs_div, Nat.abs_cast, abs_of_pos K.U_pos, div_le_one K.U_pos, Control.U]; exact mod_cast (K.u_lt x).le, fun _ => T.fixed_box c B pos⟩
  exact ⟨F, eventually_atTop.2 ⟨_, max⟩, fun n l t z v d σ a => hides K a (BesselInequality.isPairing_response v d (T.norm_box_le c B pos l .zero t z))
    (BesselInequality.ignores_of_on v d (F.on_box (S := ∅) l .zero t z fun _ _ _ _ => rfl) (by simp [disjoint_right])) ((M.ample pos l 0 σ).variesOn le_rfl fun _ _ _ => rfl) (by simp [e])⟩

theorem Ground.recurrence_theorem {Θ : GaussianFoundations.Integers.Theta L} {F : Frobenii Θ.primes} (G : Ground Θ F) (E₁ : Extension Θ F Z) (c : Lead R) (B : Frame M)
    [Values (G.tower E₁)] [Ladder (G.tower E₁) c M] [Maximum (G.tower E₁) c B] (S : M.RecurrenceHypothesis r β Q) :
    ∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ (Z : Flow) (E : Extension Θ F Z), M₀.field ≤ E.field → E.RecurrenceConclusion M r β := by
  have := G.large
  choose C X j recur holds h using fun n : ℕ =>
    have p : (0 : ℝ) < 1 / (n + 1) := by positivity
    have k := (exists_family (G.tower E₁) c B (mul_pos (exp_pos β) p) (exp β * (r + r))).choose_spec
    (Family.exists_settles _ S F).choose_spec.exists_recurrent S p k
  choose Y N _ along using fun n => G.appendix.recurrence (recur n)
  obtain ⟨Z₀, M₀, -, le⟩ := G.appendix.composita Y N
  refine ⟨Z₀, M₀, fun Z E sub ε e => ?_⟩
  obtain ⟨n, small⟩ := exists_nat_one_div_lt (div_pos e three_pos)
  obtain ⟨mem, z, -, -, eq⟩ := along n
  obtain ⟨l, holds⟩ := holds n ((recur n).liesAlong E.toCover fun ξ => sub (le n ((eq ξ).2 ▸ (N n).act.mem _ mem)))
  obtain ⟨δ, d, ret⟩ := placesOver_not_rampDist_le (G.old E) holds (ε := 1 / 32) (c := 4⁻¹) (by simp) (by simp)
  obtain ⟨δ', d', ball⟩ := Metric.isOpen_iff.1 ((M.isOpen_level (j n)).preimage (map_continuous E.galois)) 1 (by simp)
  refine ⟨l.toFun, l.continuous, l.add, l.pos, min δ δ', lt_min d d', ?_⟩
  filter_upwards [ret, h n, eventually_good M] with p ret h g near σ f
  have one : E.galois (l.toFun (log p)) = 1 := (TotallyDisconnectedSpace.eq_of_continuous _ ((map_continuous E.galois).comp l.continuous) _ 0).trans
    (by simp [show l.toFun 0 = 1 by simpa using l.add 0 0])
  have tr := (trace_pow S g f 1).2
  rw [pow_one, Nat.cast_one, one_mul, mul_comm β, ← rpow_def_of_pos (GaussianFoundations.Integers.prime_pos p), mul_comm] at tr
  refine tr ▸ mul_le_mul_of_nonneg_right (le_trans (by linarith) (h ?_ (ret (near.mono fun v k => k.trans_le (min_le_left ..))))) (by positivity)
  filter_upwards [near, E.galois_θ p, E₁.galois_θ p] with v k a b
  simpa [one, a, b] using @ball (E.θ (p, v) * (l.toFun (log p))⁻¹) (by
    rw [Metric.mem_ball, ← dist_mul_right _ _ (l.toFun (log p))]; simpa using k.trans_le (min_le_right ..))

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Consequences/LargeExtension.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Set hiding unit
open Filter Topology MeasureTheory Matrix Systems
open Zeros (URep toKer haar)
open Integers (placesOver PrimePlace)
open scoped Classical
variable {Z : Flow}

theorem exists_unitaryRep_char_eq [Calculus] {φ : Z.ker → ℂ} (h : IsChar ⊤ φ) (c : Continuous φ) : ∃ σ : URep Z, σ.char = φ ∘ toKer Z := by
  rw [← h.sum_pieces]
  refine Multiset.sum_induction (fun φ : Z.ker → ℂ => ∃ σ : URep Z, σ.char = φ ∘ toKer Z) _ (fun φ ψ ⟨σ, s⟩ ⟨ρ, r⟩ => ⟨σ.sum ρ, by rw [URep.sum_char, s, r]; rfl⟩)
    ⟨⟨Empty, 1, continuous_const, by simp, by simp⟩, by ext; simp [URep.char]⟩ fun u m => ?_
  have cont := continuous_of_mem_translates (h.mem_translates m) c
  obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem m
  obtain ⟨σ, -, e, -⟩ := Zeros.exists_unitaryRep_trace_det_eq ⟨ρ.comp (Subgroup.topEquiv (G := Z.ker)).symm.toMonoidHom, continuous_matrix fun a b =>
    let ⟨_, m, e⟩ := entry_mem (isSemisimple_of_irreducible i) a b; (continuous_of_mem_translates m cont).congr fun g => e ⟨g, trivial⟩⟩
  exact ⟨σ, funext fun z => (e z).trans (char_of_mem ρ trivial).symm⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z)

def lift : Lift Z.ker where
  galois := T.galois.comp ⟨Z.ker.subtype, continuous_subtype_val⟩
  surjective := T.surjective.forall.2 fun z => ⟨toKer Z z, Packets.galois_phase T z⟩
  frob p := toKer Z (if h : p.Prime then T.cls ⟨p, h⟩ else 1)
  isFrobenius {p} h := by
    change Motives.IsFrobMod p (T.galois (Z.phase _))
    simpa [h] using Packets.isFrobMod_of_inClass (T := T) (p := ⟨p, h⟩) (z := T.cls ⟨p, h⟩) ⟨1, by simp⟩

theorem lift_galois (g) : (lift T).galois g = T.galois g := rfl

theorem lift_frob (p : Nat.Primes) : (lift T).frob p = toKer Z (T.cls p) := congrArg (toKer Z) (dite_eq_left p.2)

theorem exists_near {P : PrimePlace L → Prop} (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, P (p, v)) {z : Z} {V} (n : V ∈ 𝓝 z) :
    ∀ᶠ t in atTop, ∃ ω, P ω ∧ Z.real (-t) * T.θ ω ∈ V := by
  obtain ⟨f, one, zero, k, mem⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := z))
    (isOpen_interior (s := V ∩ {y | Z.pos z - 1 < Z.pos y})).isClosed_compl (disjoint_singleton_left.2 (not_not.2 (mem_interior_iff_mem_nhds.2
      (inter_mem n ((Z.continuous_pos.tendsto z).eventually_const_lt (sub_one_lt _))))))
  have supp {y} (n : f y ≠ 0) := interior_subset (not_not.1 (mt (@zero y) n))
  filter_upwards [(T.equidistributed f f.2 k).eventually_ne (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z) k (fun y => (mem y).1)
    (by simp [one rfl])).ne', (eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_ge_atTop (Real.log p - Z.pos z + 1)] with t ne far
  contrapose! ne
  refine (tsum_congr fun p => mul_eq_zero_of_right _ (integral_eq_zero_of_ae ?_)).trans tsum_zero
  by_cases good : ∀ᵐ v ∂placesOver D p, P (p, v)
  · exact good.mono fun v h => by_contra fun n => ne _ h (supp n).1
  · exact .of_forall fun v => by_contra fun n => by have := (supp n).2; simp [T.pos_θ] at this; linarith [far p good]

instance : (lift T).IsDense := ⟨fun N g => Metric.mem_closure_iff.2 fun ε pos => by
  obtain ⟨t, ⟨p, v⟩, ⟨l, small, x, i⟩, near⟩ := (exists_near T
    (P := fun ω => N ≤ ω.1 ∧ ↑(T.inertia ω.1) ⊆ Metric.ball (1 : Z) (ε / 2) ∧ T.InClass ω.1 (T.θ ω)) (by
      filter_upwards [Motives.eventually_primes_iff.2 ((eventually_ge_atTop N).mono fun _ h _ => h),
        Packets.inertia_small T (Metric.ball_mem_nhds 1 (half_pos pos))] with p a b using (Packets.ae_inClass T p).mono fun _ c => ⟨a, b, c⟩)
    ((Zeros.continuous_toKer Z).tendsto' g g (by simp) (Metric.ball_mem_nhds g (half_pos pos)))).exists
  refine ⟨toKer Z (x * T.cls p * x⁻¹), ⟨p, l, p.2, lift_frob T p ▸ (toKer Z).map_isConj (isConj_iff.2 ⟨x, rfl⟩)⟩, ?_⟩
  refine (dist_triangle_left _ _ (toKer Z (T.θ (p, v)))).trans_lt ((add_lt_add (by simpa using near) ?_).trans_eq (add_halves ε))
  change dist (Z.phase _) (Z.phase _) < _
  rw [← dist_mul_left (Z.phase (x * T.cls p * x⁻¹))⁻¹, inv_mul_cancel, ← map_inv, ← map_mul, Z.phase_apply, T.pos_inertia p _ i]
  simpa using small i⟩

variable [Calculus] [Weights] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ}

variable {T} in
theorem matches_of_realises {U : Motive S ι} {w π} (h : T.Realises U w π) : ∃ ρ : (lift T).above k →ₜ* unitaryGroup (Fin U.d) ℂ,
    (lift T).Matches U.ρ ρ ∧ IsIrreducible (matrices ρ) ∧ ∀ g, ρ g = π ⟨g.1, g.1.2, g.2⟩ := by
  let e : (lift T).above k →ₜ* T.above k := ⟨.mk' (fun g => ⟨g.1, g.1.2, g.2⟩) fun _ _ => rfl, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨π.comp e, Motives.eventually_primes_iff.1 ?_,
    (isIrreducible_comp (e := e) (ρ := fun g => (π g).1) fun g => ⟨⟨⟨g, g.2.1⟩, g.2.2⟩, rfl⟩).2 h.irreducible, fun _ => rfl⟩
  obtain ⟨W, n, lie⟩ := Motives.Local.noSmall_unitary (ι := Fin U.d)
  obtain ⟨V, n, sub⟩ := (mem_nhds_subtype _ _ _).1 (π.continuous.tendsto' 1 1 (map_one π) n)
  filter_upwards [h.roots, Packets.inertia_small T n, Motives.eventually_primes_iff.2 (Links.eventually_good (S := S))] with p roots small good j g c
  have gal (z) : (lift T).galois (toKer Z z) = T.galois z := Packets.galois_phase T z
  obtain ⟨z, cls, eq⟩ : ∃ z, T.InClass p z ∧ toKer Z (z ^ j) = g :=
    (isConj_iff.1 c).elim fun x e => ⟨x * T.cls p * x.1⁻¹, ⟨x, by simp only [inv_mul_cancel, one_mem]⟩, by simp [← e, lift_frob]⟩
  obtain ⟨v, ⟨x, m, i⟩, roots⟩ := ((Packets.frequently_orbit cls k.fixingSubgroup_isOpen).and_eventually roots).exists
  have := T.normal p
  obtain ⟨u, i, pow⟩ : ∃ u ∈ T.inertia p, T.θ (p, v) ^ j = x * z ^ j * x⁻¹ * u :=
    ⟨_, QuotientGroup.eq.1 (by rw [← conj_pow, QuotientGroup.mk_pow, QuotientGroup.eq.2 i, QuotientGroup.mk_pow]), (mul_inv_cancel_left ..).symm⟩
  have up := good.inertia_le (T.galois_inertia p u i)
  have a : π ⟨u, T.pos_inertia p u i, up⟩ = 1 := (lie (((T.inertia p).subgroupOf _).map π.toMonoidHom) (image_subset_iff.2 fun _ m => sub (small m))).le ⟨_, i, rfl⟩
  have b : U.ρ ⟨_, up⟩ = 1 := (mem_kernel_char (isSemisimple_of_irreducible U.irreducible)).1
    (((good.isGood ι).of_mem (S.isChar ι) U.char_mem).le (T.galois_inertia p u i))
  have conj {G : Type} [Group G] (ρ : G →* Matrix (Fin U.d) (Fin U.d) ℂ) (x g) {u} (h : ρ u = 1) : (ρ (x * g * x⁻¹ * u)).charpoly = (ρ g).charpoly := by
    rw [map_mul, h, mul_one, map_mul, charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]
  have down : (lift T).galois g = T.galois z ^ j := by rw [← eq, gal, map_pow]
  refine (congrArg _ (conj (matrices π) ⟨Z.phase x, Z.pos_phase x, by simpa using m⟩ (e g) (congrArg Subtype.val a)).symm).trans ?_
  rw [matrices_apply, roots j _ (⟨T.galois x, m⟩ * ⟨_, g.2⟩ * (⟨T.galois x, m⟩ : k.fixingSubgroup)⁻¹ * ⟨_, up⟩), conj _ _ _ b]
  · refine Multiset.map_congr rfl fun y m => ?_
    rw [PureSystem.norm_eigen (j := j) U.char_mem (PureSystem.hasWeight_iff.1 h.weight) good (Packets.isFrobMod_of_inClass cls) (down ▸ g.2) y
      (by rw [← down]; rwa [← eigen_char] at m), radius, Real.rpow_pow_comm (Nat.cast_nonneg _)]
  · change Z.phase x * g.1.1 * (Z.phase x)⁻¹ * u = _
    rw [pow, ← eq, Zeros.coe_toKer]; simp [Z.phase_apply u, T.pos_inertia p u i]
  · change T.galois x * (lift T).galois g * (T.galois x)⁻¹ * T.galois u = _
    rw [pow, down]; simp

instance [h : HasPackets T] : (lift T).Carries ι := ⟨fun {k _ S} U => by
  choose w π real using fun U : Motive S ι => h.theorems.one U
  obtain ⟨ρ, m, irr, e⟩ := matches_of_realises (real U)
  obtain ⟨N, -, le, c⟩ := h.connected real
  refine ⟨ρ, m, irr, N, le, ?_⟩
  convert c.image (fun A => (A U).1.trace) (Continuous.continuousOn (by fun_prop))
  have val (g : (lift T).above k) : char (matrices ρ) g = (π U ⟨g.1, g.1.2, g.2⟩).1.trace := by rw [char_coe, matrices_apply, e]
  rw [image_image]
  exact subset_antisymm (image_subset_iff.2 fun g m => ⟨_, by exact m, (val ⟨g, le m⟩).symm⟩)
    (image_subset_iff.2 fun g m => ⟨⟨g, g.2.1⟩, m, val ⟨⟨g, g.2.1⟩, g.2.2⟩⟩)⟩

instance {Θ : Integers.Theta L} {F} (G : Ground Θ F) (E : Extension Θ F Z) : (lift (G.tower E)).Analytic := ⟨fun φ h => by
  choose σ e using fun i => exists_unitaryRep_char_eq (h i).1 (h i).2
  have mean (i) := integral_char (haar Z) (h i).1 (h i).2
  obtain ⟨z, formula, max⟩ := haveFormulas G E σ
  simp only [HasFormula, e, Function.comp, map_one, map_pow, Zeros.toKer_coe, mean] at formula max
  exact ⟨z, formula, fun f B s c k le => max f B s c k fun _ => le _ _⟩⟩

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Consequences/FieldOfMotives.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology MeasureTheory Matrix Systems Function
open Zeros (toKer)
open Integers (placesOver Cover)
open Motives (Onto Frobenii)
open Motives.GaloisCurveConstruction (Restricts)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {F : Frobenii Θ.primes} {Z Z₀ Z₁ : Flow} {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : ℚ_[ℓ] →+* ℂ} {K : Type} [Group K] [TopologicalSpace K]

theorem forall_of_places [IsTopologicalGroup K] [CompactSpace K] (T : Tower Θ.primes Z) (f : Z →ₜ* K) {C : Set K} (c : IsClosed C)
    (h : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, f (T.θ (p, v)) ∈ C) (z) : f z ∈ C := c.closure_subset <| mem_closure_iff_nhds.2 fun V n => by
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (1, f z) _ (one_mul _) n)
  obtain ⟨j, i, ω, m, near⟩ := (((mapClusterPt_one_atTop_pow (f (Z.real 1))).frequently a).and_eventually
    (tendsto_natCast_atTop_atTop.eventually (exists_near T (P := fun ω => f (T.θ ω) ∈ C) h (f.continuous.tendsto z b)))).exists
  exact ⟨_, by simpa [← map_pow, ← Z.real_nat_mul, Z.real_neg] using sub (Set.mk_mem_prod i near), m⟩

def colour (T : Frobenius Θ.primes Z) : Z →ₜ* T.above ⊥ := ⟨Z.phase.codRestrict _ fun z => ⟨Z.pos_phase z, mem_rational _⟩, Z.continuous_phase.subtype_mk _⟩

theorem colour_coe {T : Frobenius Θ.primes Z} (g : T.above ⊥) : colour T g = g := Subtype.ext (congrArg Subtype.val (Zeros.toKer_coe Z ⟨g, g.2.1⟩) :)

open scoped ComplexOrder in
theorem eq_one_of_trace {n} {A : unitaryGroup (Fin n) ℂ} (h : A.1.trace = n) : A = 1 :=
  Subtype.ext <| sub_eq_zero.1 <| trace_conjTranspose_mul_self_eq_zero_iff.1 <| by simp [mul_sub, sub_mul, show A.1ᴴ * A.1 = 1 from A.2.1, h]

variable (G : Ground Θ F) {E : Extension Θ F Z} {E₀ : Extension Θ F Z₀} {E₁ : Extension Θ F Z₁} {r : Onto Z₁ Z} {r₀ : Onto Z₁ Z₀}
include G

theorem restrict_θ [T1Space K] (h : Restricts E₁.toCover E.toCover r) (f : Z →ₜ* K) (lie : Galois.NoSmallSubgroups K) :
    ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, f (r (E₁.θ (p, v))) = f (E.θ (p, v)) := by
  have := G.large
  obtain ⟨Z', q, f', lie, e, -⟩ := Onto.exists_lie f lie
  obtain ⟨N, b, res⟩ := G.belongsTo E q lie
  filter_upwards [eventually_period G E b] with p k
  filter_upwards [k, E₁.period p] with v k m
  rw [← e, ← e, k _ (Restricts.period ⟨(res _ _).1, (res _ _).2⟩ (h.period m)) (by simp [E₁.pos_θ])]

theorem restrict_galois (h : Restricts E₁.toCover E.toCover r) (z) : E.galois (r z) = E₁.galois z := by_contra fun ne => by
  obtain ⟨k, _, _, sub⟩ := Motives.GalQ.exists_field (compl_singleton_mem_nhds (Ne.symm (mt inv_mul_eq_one.1 ne)))
  have : k.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois k).2 ‹_›
  have := QuotientGroup.discreteTopology k.fixingSubgroup_isOpen
  let f : GalQ →ₜ* GalQ ⧸ k.fixingSubgroup := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  refine sub (QuotientGroup.eq.1 (forall_of_places (G.tower E₁) (((f.comp E.galois).comp r.hom).prod (f.comp E₁.galois)) isClosed_diagonal ?_ z)) rfl
  filter_upwards [restrict_θ G h (f.comp E.galois) Motives.Local.noSmall_discrete] with p k
  filter_upwards [k, E.galois_θ p, E₁.galois_θ p] with v k a b using k.trans (congrArg f (a.trans b.symm))

variable [Calculus] [Weights] {S : GaloisData ⊥ ℓ} {U : Motive S ι}

theorem restrict_trace (h : Restricts E₁.toCover E.toCover r) (h₀ : Restricts E₁.toCover E₀.toCover r₀) {w w₀ π π₀} (a : E.Realises U w π)
    (b : E₀.Realises U w₀ π₀) (z) : (π (colour _ (r z))).1.trace = (π₀ (colour _ (r₀ z))).1.trace := by
  obtain rfl := (PureSystem.hasWeight_iff.1 a.weight).unique (PureSystem.hasWeight_iff.1 b.weight) U.isMotive.isIrr
  have : CompactSpace (unitaryGroup (Fin U.d) ℂ) := isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset
    isClosed_unitary fun _ m i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary m i j)
  refine forall_of_places (G.tower E₁) (((π.comp (colour _)).comp r.hom).prod ((π₀.comp (colour _)).comp r₀.hom))
    (C := {A | A.1.1.trace = A.2.1.trace}) (isClosed_eq (by fun_prop) (by fun_prop)) ?_ z
  have val {Z} {E : Extension Θ F Z} {r π} (h : Restricts E₁.toCover E.toCover r) (a : E.Realises U w π) : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver Θ.primes p,
      (π (colour _ (r (E₁.θ (p, v))))).1.trace = ((U.ρ ⟨F (p, v), mem_rational _⟩).charpoly.roots.map (· / ((((p : ℝ) ^ 1) ^ ((w : ℝ) / 2) : ℝ) : ℂ))).sum := by
    filter_upwards [restrict_θ G h (π.comp (colour _)) Motives.Local.noSmall_unitary, a.roots] with p k a
    filter_upwards [k, a, E.galois_θ p] with v (k : π (colour _ _) = π (colour _ _)) a e
    rw [k, trace_eq_sum_roots_charpoly, a 1 _ ⟨F (p, v), mem_rational _⟩ (by rw [pow_one]; rfl) (by rw [pow_one, e])]
  filter_upwards [val h a, val h₀ b] with p a b
  filter_upwards [a, b] with v a b using a.trans b.symm

variable (E₀) in
theorem hasFieldsOfMotives [P : HasPackets (G.tower E₀)] : HasFieldsOfMotives Θ F := fun ℓ _ ι => by
  have := G.large
  let 𝒢 := lift (G.tower E₀)
  obtain ⟨Z', Q, ker⟩ : ∃ (Z' : Flow) (Q : Z₀.Hom Z'), ∀ z, Q z = 1 ↔ Z₀.pos z = 0 ∧ toKer Z₀ z ∈ 𝒢.null ι :=
    ⟨_, Z₀.toQuotient (Z₀.ker ⊓ (𝒢.null ι).comap (toKer Z₀)) (Z₀.isCompact_ker.isClosed.inter (𝒢.isClosed_null.preimage (Zeros.continuous_toKer Z₀))) inf_le_left,
      fun _ => Flow.toQuotient_eq_one⟩
  let q₀ : Onto Z₀ Z' := ⟨Q.1, Q.surjective, Q.pos_map⟩
  obtain ⟨N, res⟩ := Motives.GaloisCurveConstruction.exists_quotient E₀.toCover q₀
  obtain ⟨f, val⟩ : ∃ f : Z₀.ker →ₜ* Z'.ker, ∀ g, f g = Q g :=
    ⟨⟨.mk' (fun g => ⟨Q g, by simp⟩) (by simp), ((map_continuous Q).comp continuous_subtype_val).subtype_mk (by simp)⟩, fun _ => rfl⟩
  have up {z} {g : Z'.ker} (e : Q z = g) : f (toKer Z₀ z) = g := Subtype.ext (by simp [val, Zeros.coe_toKer, Z₀.phase_apply, ← Q.pos_map z, e])
  obtain ⟨𝒢', one, galois, frob, real⟩ := 𝒢.exists_oneGroup (ι := ι) f (fun g => (Q.surjective g).elim fun _ e => ⟨_, up e⟩) (by simp [Subtype.ext_iff, val, ker])
  refine ⟨Z', N, 𝒢', one, fun {Y} q lie => ?_, fun {Z} E all => ?_⟩
  · let s : Onto Z₀ Y := ⟨q.hom.comp Q.1, q.surjective.comp Q.surjective, fun z => (q.pos_hom _).trans (Q.pos_map z)⟩
    obtain ⟨M, b, m⟩ := G.belongsTo E₀ s lie
    filter_upwards [eventually_period G E₀ b, eventually_isConj G E₀ s lie] with p a c
    filter_upwards [a, c, E₀.period p] with v a c i
    refine ⟨⟨_, res.period i, (Q.pos_map _).trans (E₀.pos_θ _)⟩, fun u i e => ?_⟩
    obtain ⟨u, j, rfl⟩ := res.lift i
    rw [frob, val, lift_frob, ← (G.tower E₀).pos_cls, ← Q.map_real, ← map_mul, Zeros.coe_toKer, Z₀.real_mul_phase]
    exact (a _ (Restricts.period ⟨(m _ _).1, (m _ _).2⟩ j) ((q.pos_hom _).trans e) ▸ c.symm :)
  obtain ⟨Z₁, E₁, le⟩ := G.exists_extension (fun n => n.casesOn Z fun _ => Z₀) fun n => n.casesOn E.toCover fun _ => E₀.toCover
  obtain ⟨r, h⟩ := Motives.GaloisCurveConstruction.exists_restricts E₁.toCover E.toCover (le 0)
  obtain ⟨r₀, h₀⟩ := Motives.GaloisCurveConstruction.exists_restricts E₁.toCover E₀.toCover (le 1)
  have trace {S : GaloisData ⊥ ℓ} {U : Motive S ι} {w π} (a : E.Realises U w π) (z) : 𝒢.real ⊤ U.char (toKer Z₀ (r₀ z)) = (π (colour _ (r z))).1.trace := by
    obtain ⟨w₀, π₀, b⟩ := P.theorems.one U
    obtain ⟨ρ, m, -, e⟩ := matches_of_realises b
    rw [restrict_trace G h h₀ a b, ← IntermediateField.fixingSubgroup_bot, m.real_eq, char_of_mem (matrices ρ) (mem_rational _), matrices_apply, e]; rfl
  have key {S : GaloisData ⊥ ℓ} {U : Motive S ι} {w π} (a : E.Realises U w π) (z) : toKer Z₀ (r₀ z) ∈ kernel (𝒢.real ⊤ U.char) ↔ π (colour _ (r z)) = 1 := by
    refine ⟨fun k => eq_one_of_trace (by simpa [trace a] using (k 1).trans (by simpa using trace a 1)), fun e g => ?_⟩
    obtain ⟨x, k⟩ := r₀.surjective g
    rw [← Zeros.toKer_coe Z₀ g, ← k, ← map_mul, ← map_mul, trace a, trace a]; simp [e]
  have common (z) : Q (r₀ z) = 1 ↔ r z ∈ commonKernel E.toFrobenius ι := by
    rw [ker, r₀.pos_hom, ← r.pos_hom, 𝒢.mem_null]
    refine ⟨fun ⟨p, k⟩ => ⟨⟨r z, p, mem_rational _⟩, rfl, fun S U w π a => (congrArg π (colour_coe _)).symm.trans ((key a z).1 (k _ (by simpa using U.isMotive)))⟩,
      fun ⟨g, e, k⟩ => ⟨e ▸ g.2.1, fun u ⟨f, s, m⟩ => ?_⟩⟩
    obtain ⟨S, rfl⟩ := s.exists_rational
    obtain ⟨U, rfl⟩ := (Links.mem_pieces (S := S) (ι := ι) (u := u)).1 (by simpa using m)
    obtain ⟨w, π, a⟩ := all S U
    rw [key a, ← e, colour_coe, k S U w π a]
  obtain ⟨q, e⟩ := r.exists_comp ⟨Q.1.comp r₀.hom, Q.surjective.comp r₀.surjective, fun z => (Q.pos_map _).trans (r₀.pos_hom z)⟩
    fun z e => (common z).2 ⟨1, e.symm, by simp⟩
  replace e (z) : q (r z) = Q (r₀ z) := e z
  refine ⟨q, fun _ _ X => ?_, r.surjective.forall.2 fun z => e z ▸ common z, r.surjective.forall.2 fun z g k => ?_, fun a m g g' k => ?_⟩
  · have through {Z Y} {M : Cover Θ Z} {r} (h : Restricts E₁.toCover M r) (q : Onto Z Y) :
        (M.field X ∧ ∀ u, q u = 1 → M.act u X = X) ↔ E₁.field X ∧ ∀ u, q (r u) = 1 → E₁.act u X = X :=
      ⟨fun ⟨m, k⟩ => ⟨(h.mem.1 m).1, fun u e => h.act m u ▸ k _ e⟩, fun ⟨m, k⟩ =>
        have m := h.mem.2 ⟨m, fun u e => k u (by simp [e])⟩; ⟨m, r.surjective.forall.2 fun u e => (h.act m u).trans (k u e)⟩⟩
    have iff := (res.mem.trans (through h₀ q₀)).trans (by simpa only [e] using! (through h q).symm : _ ↔ E.field X ∧ ∀ u, q u = 1 → E.act u X = X)
    exact ⟨iff, fun m => r.surjective.forall.2 fun u => by rw [e, h.act (iff.1 m).1, ← h₀.act (res.mem.1 m).1]; exact res.act m _⟩
  · rw [← up ((e z).symm.trans k), galois, restrict_galois G h, ← restrict_galois G h₀]; exact Packets.galois_phase (G.tower E₀) _
  · obtain ⟨z, i⟩ := r.surjective g
    have : 𝒢'.IsDense := ⟨one.dense⟩
    rw [← matrices_apply, ← char_coe, ← m.real_eq, ← up (g := g') ((e z).symm.trans (i ▸ k)), real _ _ (Motive.isMotive _), ← colour_coe g, ← i, ← trace a]
    simp only [IntermediateField.fixingSubgroup_bot]

omit G [Calculus] [Weights] in
theorem HasFieldsOfMotives.oneGroup (h : HasFieldsOfMotives Θ F) : OneGroup := fun ℓ _ ι =>
  let ⟨_, _, 𝒢, h⟩ := h ℓ ι; ⟨_, _, _, 𝒢, inferInstance, inferInstance, h.group⟩

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Values/Invariance/FormulaRank.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Alike
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Marks (Term Kind Light shares)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h s d e P ξ : ℝ} {z : Z}
  {ω : PrimePlace L} {I : Type*}

theorem nearly_of_remote (C : Motives.Curve D Z) {Q : Z → Prop} (c : IsClosed {z | Q z})
    (h : ∃ᶠ P in atTop, Nearly (window D 1 P) e fun ω => Q (Z.real (ξ - P) * C.frob ω)) : Nearly (onBand Z ξ) e Q := by
  have o := c.isOpen_compl.inter ((isOpen_Ioo (a := ξ) (b := ξ + 1)).preimage Z.continuous_pos)
  have p := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one o fun _ k => Ioo_subset_Icc_self k.2
  have : (onBand Z ξ).real {z | ¬Q z} = Rules.mass (constIndicatorProfile 1 ({z | Q z}ᶜ ∩ Z.pos ⁻¹' Ioo ξ (ξ + 1))) := by
    rw [measureReal_restrict_apply' (band_measurableSet Z ξ)]
    exact (measureReal_congr (ae_eq_set_inter .rfl (Z.measurePreserving_pos.quasiMeasurePreserving.preimage_ae_eq Ioo_ae_eq_Ico.symm))).trans
      (integral_indicator_one o.measurableSet).symm
  refine this.trans_le (le_of_forall_pos_le_add fun η n => ?_)
  obtain ⟨φ, w, l, -⟩ := p.exists_within n
  have zero {z} (k : ¬(¬Q z ∧ Z.pos z ∈ Ioo ξ (ξ + 1))) : φ z = 0 := ((w.le p z).trans_eq (indicator_of_notMem (a := z) k _)).antisymm (w.isOpen.nonneg z)
  have one (z) : φ z ≤ 1 := (w.le p z).trans (indicator_le_self' (by simp) z)
  suffices Rules.mass φ ≤ e by linarith
  refine le_of_tendsto_of_frequently ((C.equidistributed φ w.continuous w.isOpen.compact).comp (tendsto_atTop_add_const_right _ (-ξ) tendsto_id))
    (h.mono fun P k => ?_)
  have i : Integrable (fun ω => φ (Z.real (ξ - P) * C.frob ω)) (window D 1 P) :=
    BddReal.integrable ⟨w.continuous.measurable.comp (C.measurable_frob.const_mul _), 1, fun _ => (abs_of_nonneg (w.isOpen.nonneg _)).trans_le (one _)⟩
  have := (k.imp fun _ q => (zero (·.1 q)).le).integral_le le_rfl zero_le_one fun _ => one _
  simp only [Function.comp, id, ← sub_eq_add_neg, neg_sub]
  rw [tsum_eq_sum (s := Integers.primesIn 1 P), ← Marks.integral_window i]; linarith
  refine fun p n => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => zero fun m => n (Integers.mem_primesIn.2 ?_)))
  simp [C.pos_frob] at m; constructor <;> linarith

theorem remote {x : Z → I → L.Sub Unit} {N : Z → L.Sub Unit} (cx : ∀ i, Continuous (x · i)) (cN : Continuous N) (l : ∀ z, ∃ H, ∀ i, Light H (N z) (x z i))
    (E : Term I) (p : 0 < d) (q : 0 < e) (r : 0 < s) (ξ η) : ∀ᶠ P in atTop, Nearly (window D 1 P) e fun ω => ∀ z ∈ unitBand Z ξ,
      letI r := redAt ω.2 (D.thick d (η - P) ω); dist (E.eval fun i => r (x z i) ⊔ r (N z)) (r (E.eval fun i => x z i ⊔ N z)) ≤ s := by
  have c (z) : Continuous fun y => E.sum fun i => dist (x y i) (x z i) + dist (N y) (N z) := by
    induction E with
    | leaf i => simp only [Term.sum]; fun_prop
    | sup s t a b | inf s t a b => exact a.add b
  obtain ⟨J, cover⟩ := (Z.isCompact_setOf_pos_mem_Icc ξ (ξ + 1)).elim_finite_subcover _ (fun z => isOpen_lt (c z) (continuous_const (y := s / 3))) fun z _ =>
    mem_iUnion.2 ⟨z, (E.sum_le (c := 0) (by simp)).trans_lt (show _ * (0:ℝ) < s / 3 by rw [mul_zero]; positivity)⟩
  choose H l using l
  filter_upwards [Marks.mean_remote (D := D) (HasTotalLengthLeCost.sum (s := J) fun z _ => (Light.tracks (l z) E).hasTotalLengthLeCost_dist_of_tracks) p η 1 (ε := s / 3 * e) (by positivity)] with P k
  refine (Nearly.of_meanLE k (fun _ => by positivity) (by positivity) le_rfl).imp fun ω k y m => ?_
  obtain ⟨z, j, near⟩ := mem_iUnion₂.1 (cover ⟨m.1, m.2.le⟩)
  change (E.sum fun i => dist (x y i) (x z i) + dist (N y) (N z)) < s / 3 at near
  replace k := (Finset.single_le_sum (fun _ _ => dist_nonneg) j).trans k
  generalize D.thick d (η - P) ω = a at *
  have le (X Y : L.Sub Unit) : dist (redAt ω.2 a X) (redAt ω.2 a Y) ≤ dist X Y := add_le_add (excess_redAt_le ..) (excess_redAt_le ..)
  refine (dist_triangle4 ..).trans ((add_le_add (add_le_add ((E.dist_le _ _).trans ((E.sum_mono fun i => ?_).trans near.le)) k)
    ((le ..).trans ((E.dist_le _ _).trans ((E.sum_mono fun i => ?_).trans near.le)))).trans (show s / 3 + s / 3 + s / 3 ≤ s by linarith))
  · grw [dist_sup_sup, le, le]
  · grw [dist_comm, dist_sup_sup]

theorem dist_sup_red {v : L.Place} {a S} {U V : (Loc v a).Sub Unit} {X : L.Sub Unit} (u : On S U) (w : On S V) (x : On Sᶜ X) :
    dist (U ⊔ redAt v a X) (V ⊔ redAt v a X) = dist U V * (1 - rk X) := by
  have e {U : (Loc v a).Sub Unit} (o : On S U) := rk_inf_redAt o x ▸ rk_sup_add_inf U (redAt v a X)
  rw [dist_eq_rk, dist_eq_rk, ← sup_sup_distrib_right, ← inf_sup_redAt u w x]; linarith [e ((On S).sup u w), e ((On S).inf u w)]

theorem near_cell (o : A.At ω) (m : h ∈ Icc A.R⁻¹ A.R) (k : s ∈ Icc 0 h) (z) :
    dist (A.red (A.R ^ 2)⁻¹ z ω (A.K s (z * A.C.frob ω))) (A.red _ z ω (A.K s z)) ≤ 4 * A.ε * (h * A.μ) := by
  have := A.R_pos; have := A.μ'_pos; have := A.μ_pos; have := A.ε_pos; have l := k.2.trans m.2; have := k.1.trans k.2
  have p : 0 < (A.R ^ 2)⁻¹ := by positivity
  have e : (A.R ^ 2)⁻¹ ≤ A.ε * h := by grw [← m.1, ← A.inv_le]; field_simp; rfl
  obtain ⟨V, a, b, r⟩ : ∃ V, A.red (A.R ^ 2)⁻¹ z ω (A.K s (z * A.C.frob ω)) ≤ V ∧ A.red _ z ω (A.K s z) ≤ V ∧ rk V ≤ 1 - s * A.μ + 2 * (A.ε * h * A.μ) := by
    obtain c | c := le_total s (A.R ^ 2)⁻¹
    · exact ⟨⊤, le_top, le_top, by grw [c, e]; simp; linarith [show 0 ≤ A.ε * h * A.μ by positivity]⟩
    refine ⟨_, (redAt _ _).mono (A.K_le_K' (sub_nonneg.2 c) (by linarith) l _),
      by simpa only [pow_one] using (o.crosses (sub_nonneg.2 c) p (by simp) l z 1).le o.regular (Marks.thick_pos o.1 p _), ?_⟩
    rw [Spec.rk_eq, A.rk_K' (sub_nonneg.2 c) (by linarith)]
    linarith [mul_le_mul_of_nonneg_left A.μ_le k.1, show (A.R ^ 2)⁻¹ * A.μ' ≤ A.ε * h * A.μ by grw [e, A.μ'_le],
      show A.ε * s * A.μ' ≤ A.ε * h * A.μ by grw [k.2, A.μ'_le]]
  grw [dist_triangle_right _ _ V, dist_of_le a, dist_of_le b]; simp only [Spec.rk_eq, A.rk_K k.1 l]; linarith

theorem near_average {τ r X} (l : A.Level τ r X) (f : A.R ^ 7 ≤ exp ξ) :
    Nearly (onBand Z ξ) (2 * A.ε) fun z => dist (X ⊔ A.K A.R⁻¹ z) (A.Y z τ ⊔ A.K A.R⁻¹ z) ≤ 6 * A.ε * (A.R⁻¹ * A.μ) := by
  have p := inv_pos.2 A.R_pos; have := A.μ_pos; have := A.R_pos; have := A.ε_pos
  have u : A.R⁻¹ ≤ A.R := by linarith [A.inv_le, A.small, A.big]
  refine (((l.under le_rfl (by grw [← f]; field_simp; rfl) (one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans f))).and (l.rk_eq f)).and
    (l.le_share ξ ⟨le_rfl, u⟩)).mono_ae (by nlinarith [A.small]) (ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun z m ⟨⟨a, b⟩, c⟩ => ?_)
  specialize c (A.mem_free (by grw [← m.1, ← f]; exact A.le_pow 7))
  have y := A.share_on (z := z) p u (A.on_Y z τ)
  rw [share, A.rk_K p.le u, sub_sub_cancel, exc] at c y
  rw [le_div_iff₀ (by positivity)] at c; rw [div_eq_iff (by positivity)] at y
  have t := (excess_triangle₄ ..).trans (add_le_add a (excess_sup_right_le _ (A.K A.R⁻¹ z) _))
  rw [excess_of_ge₂ (A.K_le_K' p.le le_rfl u z), A.rk_K p.le u, A.rk_K' p.le u, sup_comm] at t
  grw [dist_eq_two_mul_excess, excess_sup_le₂, excess_eq_zero₂.2 le_sup_right]
  linear_combination 2 * t + c + y + A.R⁻¹ * A.μ * le_of_abs_le b + 2 * A.R⁻¹ * A.μ_le + 4 * A.ε * A.R⁻¹ * A.μ'_le

variable (A) in
structure Square where
  h : ℝ
  thick : h ∈ Icc A.R⁻¹ A.R
  (τ r s : ℕ → ℝ)
  (X y : ℕ → L.Sub Unit)
  level (k) : A.Level (τ k) (r k) (X k)
  neutral (k) : Neutral (y k)
  lies (k) : On A.S (y k)
  mem (k) : s k ∈ Icc 0 h

namespace Square
variable (B : Square A)

theorem exists_copy (A : Stage D Z) : ∃ ϖ : Equiv.Perm Site, (∀ s ∈ A.S, ϖ s = s) ∧ Disjoint (A.C.sites ∪ A.S) (ϖ '' A.C.sites) :=
  GaussianFoundations.exists_copy A.countable A.C.countable (A.C.countable.union A.countable) A.disjoint

def second (A : Stage D Z) : Emb L L := perm (exists_copy A).choose

theorem second_eq {y : L.Sub Unit} (o : On A.S y) : second A y = y := On.fixed o (exists_copy A).choose_spec.1

theorem on_second (h z) : On (A.C.sites ∪ A.S)ᶜ (second A (A.K h z)) :=
  On.mono (On.image (A.C.on_K ..) _) (exists_copy A).choose_spec.2.subset_compl_left

theorem on_second' {X : L.Sub Unit} (o : On (A.C.sites ∪ A.S) X) : On A.C.sitesᶜ (second A X) := On.mono (On.image o _) <| by
  rintro _ ⟨s, m | m, rfl⟩ k
  · exact disjoint_left.1 (exists_copy A).choose_spec.2 (.inl k) ⟨s, m, rfl⟩
  · exact disjoint_left.1 A.disjoint m ((exists_copy A).choose_spec.1 s m ▸ k)

theorem on_K (h z) : On (A.C.sites ∪ A.S) (A.K h z) := On.mono (A.C.on_K ..) subset_union_left
theorem indep (h s z z') : Indep (A.K h z) (second A (A.K s z')) := ⟨_, on_K .., on_second ..⟩

variable (A) in
def N (h : ℝ) (z : Z) : L.Sub Unit := A.K h z ⊔ second A (A.K A.R⁻¹ z)

theorem thin : A.R⁻¹ ∈ Icc 0 A.R := ⟨(inv_pos.2 A.R_pos).le, by linarith [A.inv_le, A.small, A.big]⟩

theorem rk_N (p : 0 ≤ h) (l : h ≤ A.R) (z) : 1 - rk (N A h z) = h * A.μ * (A.R⁻¹ * A.μ) := by
  have := rk_sup_add_inf (A.K h z) (second A (A.K A.R⁻¹ z))
  rw [(indep ..).rk_inf, Emb.rk_eq, A.rk_K p l, A.rk_K thin.1 thin.2] at this; rw [N]; linarith

theorem ht_N (p : 0 ≤ h) (l : h ≤ A.R) (z) : Bdl (N A h z) ∧ ht (N A h z) ≤ 2 * A.R ^ 3 * exp (Z.pos z - A.t) * (1 - rk (N A h z)) := by
  obtain ⟨a, a'⟩ := A.ht_K p l z; obtain ⟨b, b'⟩ := A.ht_K (thin (A := A)).1 thin.2 z
  have c : Bdl (second A (A.K A.R⁻¹ z)) := by simpa [second]
  have k := (cost_lengthBound_sup a c).nonneg; have := A.μ_pos; have := A.R_pos
  rw [(indep ..).ht_inf a c, Emb.rk_eq, show ht (second A (A.K A.R⁻¹ z)) = _ from ht_perm _ b, A.rk_K p l, A.rk_K thin.1 thin.2] at k
  exact ⟨Bdl.sup a c, by rw [rk_N p l, N]; linear_combination k + A.R⁻¹ * A.μ * a' + h * A.μ * b'⟩

theorem near_N (o : A.At ω) (m : h ∈ Icc A.R⁻¹ A.R) (k : s ∈ Icc 0 h) (z) :
    dist (A.red (A.R ^ 2)⁻¹ z ω (N A s (z * A.C.frob ω))) (A.red _ z ω (N A s z)) ≤ 8 * A.ε * (h * A.μ * (A.R⁻¹ * A.μ)) := by
  have := A.μ_pos; have := A.R_pos; have := A.ε_pos
  have a := near_cell o m k z; have b := near_cell o ⟨le_rfl, thin.2⟩ ⟨thin.1, le_rfl⟩ z
  rw [← (perm (exists_copy A).choose).isometry.dist_eq, perm_redAt, perm_redAt] at b
  simp only [Stage.red, N, redAt_sup_indep (indep ..)] at a ⊢
  refine (dist_triangle _ (redAt _ _ (A.K s z) ⊔ redAt _ _ (second A (A.K A.R⁻¹ (z * A.C.frob ω)))) _).trans ?_
  rw [dist_sup_red (on_redAt (on_K ..)) (on_redAt (on_K ..)) (on_second ..), sup_comm, sup_comm (redAt _ _ (A.K s z)),
    dist_sup_red (on_redAt (on_second ..)) (on_redAt (on_second ..)) (by rw [compl_compl]; exact on_K ..), Emb.rk_eq, A.rk_K k.1 (k.2.trans m.2),
    A.rk_K thin.1 thin.2, sub_sub_cancel, sub_sub_cancel, second]
  have := k.1.trans k.2
  grw [a, k.2, b]; linarith

theorem pos : 0 < B.h := (inv_pos.2 A.R_pos).trans_le B.thick.1

def onCell (z : Z) : Kind × ℕ → L.Sub Unit := inputs (fun k => A.Y z (B.τ k)) B.X B.y fun k => A.K (B.s k) z

def leaves (z : Z) : Kind × ℕ → L.Sub Unit := inputs (fun k => second A (B.X k)) B.X B.y fun k => A.K (B.s k) z

def rank (E : Term (Kind × ℕ)) (z : Z) : ℝ := shares (N A B.h z) (B.leaves z) E

theorem remove (f : A.R ^ 7 ≤ exp ξ) (E : Term _) :
    Nearly (onBand Z ξ) (E.size * (2 * A.ε)) fun z => |B.rank E z - shares (A.K B.h z) (B.onCell z) E| ≤ E.size * (6 * A.ε) := by
  have := A.μ_pos; have := A.R_pos; have := A.ε_pos; have p := B.pos
  have lies {y : L.Sub Unit} (o : On A.S y) : On (A.C.sites ∪ A.S) y := On.mono o subset_union_right
  refine (nearly_all (Q := fun i z => dist (B.leaves z i ⊔ N A B.h z) (B.onCell z i ⊔ N A B.h z) ≤ 6 * A.ε * (A.R⁻¹ * A.μ) * (B.h * A.μ)) ?_ E).imp fun z k => ?_
  · rintro ⟨_ | _ | _ | _, k⟩
    · refine (near_average (B.level k) f).imp fun z n => ?_
      have i {X : L.Sub Unit} (o : On (A.C.sites ∪ A.S) X) : Indep (second A (X ⊔ A.K A.R⁻¹ z)) (A.K B.h z) :=
        Indep.symm ⟨_, A.C.on_K .., on_second' ((On _).sup o (on_K ..))⟩
      have e := Marks.dist_sup_indep (i (B.level k).on) (i (lies (A.on_Y z (B.τ k))))
      rw [(second A).isometry.dist_eq, A.rk_K p.le B.thick.2, sub_sub_cancel] at e
      grw [← n, ← e]; simp [leaves, onCell, N, second_eq (A.on_Y ..), sup_assoc, sup_comm (A.K B.h z)]
    all_goals exact .of_forall (fun _ => (dist_self _).trans_le (by positivity)) (by positivity)
  rw [← Marks.shares_sup (x := B.onCell z) (by rintro ⟨_ | _ | _ | _, k⟩; exacts [lies (A.on_Y ..), (B.level k).on, lies (B.lies k), on_K ..]) (on_K ..)
    (on_second A.R⁻¹ z) (by rw [Emb.rk_eq, A.rk_K thin.1 thin.2]; exact sub_lt_self _ (by positivity)), ← N, rank, shares, shares, ← sub_div,
    sub_sub_sub_cancel_right, rk_N p.le B.thick.2, abs_div, abs_of_pos (a := _ * _) (by positivity)]
  grw [abs_rk_sub_le, E.dist_le, k.sum_le]; field_simp; rfl

theorem light (z i) : Light (A.R ^ 4 * exp (-A.t) + 2 * A.R ^ 3 * exp (Z.pos z - A.t)) (N A B.h z) (B.leaves z i) := by
  have := A.R_pos; have := A.μ_pos
  obtain ⟨b, t⟩ := ht_N B.pos.le B.thick.2 z
  obtain ⟨_ | _ | _ | _, k⟩ := i
  · have x := (B.level k).trimmed
    refine .of_trimmed ⟨by simpa [leaves, second] using x.1, fun {Y} y l => ?_⟩ (by positivity) b t
    simpa [leaves, second, ht_perm _ y, ht_perm _ x.1] using x.2 (Y := perm (exists_copy A).choose⁻¹ Y) (by simpa)
      (by simpa [leaves, second] using (perm (exists_copy A).choose⁻¹).mono l)
  · exact .of_trimmed (B.level k).trimmed (by positivity) b t
  · exact .of_indep ⟨_, B.lies k, (On _).sup (A.on_K ..) (On.mono (on_second ..) (by simp))⟩ (B.neutral k).1 b ((B.neutral k).2.trans_le (by positivity)) t
  · obtain ⟨c, u⟩ := ht_N (B.mem k).1 ((B.mem k).2.trans B.thick.2) z
    have l := A.K_anti (B.mem k).1 (B.mem k).2 B.thick.2 z
    have : Light (A.R ^ 4 * exp (-A.t) + 2 * A.R ^ 3 * exp (Z.pos z - A.t)) (N A B.h z) (N A (B.s k) z) :=
      (Light.of_le (sup_le_sup_right l _) c (u.trans (by unfold N; gcongr; exact rk_mono (sup_le_sup_right l _)))).mono (le_add_of_nonneg_left (by positivity))
    simpa only [Light, leaves, inputs, N, redAt_sup_indep (indep ..), sup_assoc, sup_left_comm _ (A.K B.h z), sup_left_comm _ (redAt _ _ (A.K B.h z)),
      sup_idem] using this

theorem near_leaves (o : A.At ω) (z i) : letI r := A.red (A.R ^ 2)⁻¹ z ω
    dist (r (B.leaves (z * A.C.frob ω) i) ⊔ r (N A B.h (z * A.C.frob ω))) (r (B.leaves z i) ⊔ r (N A B.h z)) ≤ 8 * A.ε * (B.h * A.μ * (A.R⁻¹ * A.μ)) := by
  obtain ⟨_ | _ | _ | _, k⟩ := i
  iterate 3 exact (dist_sup_sup ..).trans (by simpa only [leaves, inputs, dist_self, zero_add] using near_N o B.thick ⟨B.pos.le, le_rfl⟩ z)
  simpa only [Stage.red, leaves, inputs, N, redAt_sup_indep (indep ..), ← sup_assoc,
    sup_of_le_left ((redAt _ _).mono (A.K_anti (B.mem k).1 (B.mem k).2 B.thick.2 _))] using near_N o B.thick (B.mem k) z

theorem continuous_N : Continuous (N A B.h) :=
  (A.uniformContinuous_K B.pos.le B.thick.2).continuous.sup ((second A).isometry.continuous.comp (A.uniformContinuous_K thin.1 thin.2).continuous)

theorem continuous_leaves (i) : Continuous (B.leaves · i) := by
  obtain ⟨_ | _ | _ | _, k⟩ := i
  iterate 3 (simp only [leaves, inputs]; exact continuous_const)
  exact (A.uniformContinuous_K (B.mem k).1 ((B.mem k).2.trans B.thick.2)).continuous

theorem continuous_rank (E) : Continuous (B.rank E) := by
  have := B.continuous_N
  have : Continuous fun z => E.eval (B.leaves z · ⊔ N A B.h z) := by
    induction E with
    | leaf i => exact (B.continuous_leaves i).sup this
    | sup s t a b => exact a.sup b
    | inf s t a b => exact a.inf b
  unfold rank shares; simp only [rk_N B.pos.le B.thick.2]
  exact ((continuous_rk.comp this).sub (continuous_rk.comp B.continuous_N)).div_const _

theorem compare (f : A.R ^ 10 ≤ exp ξ) (E : Term _) : ∀ᶠ P in atTop, Nearly (window D 1 P) (2 * A.ε) fun ω =>
    |B.rank E (Z.real (ξ - P) * A.C.frob ω) - B.rank E (Z.real (ξ - P))| ≤ E.size * (10 * A.ε) := by
  have := A.μ_pos; have := A.R_pos; have := A.ε_pos; have p := B.pos; have := E.size_pos
  have d : 0 < (A.R ^ 2)⁻¹ := by positivity
  have q : 0 < E.size * A.ε * (B.h * A.μ * (A.R⁻¹ * A.μ)) := by positivity
  filter_upwards [remote (D := D) B.continuous_leaves B.continuous_N (fun z => ⟨_, B.light z⟩) E d A.ε_pos q ξ (ξ - A.t), eventually_ge_atTop ξ,
    tendsto_exp_atTop.eventually_ge_atTop A.R] with P high l far
  rw [show ξ - A.t - P = Z.pos (Z.real (ξ - P)) - A.t by simp [sub_right_comm]] at high
  have low := Nearly.of_meanLE (ε := A.ε) (Marks.mean_thick (D := D) (Light.tracks (B.light (Z.real (ξ - P))) E).hasTotalLengthLeCost_dist_of_tracks d (Z.pos (Z.real (ξ - P)) - A.t) 1 P)
    (fun _ => dist_nonneg) q (by
      have : exp (ξ - P - A.t) ≤ exp (-A.t) := by gcongr; linarith
      rw [rk_N p.le B.thick.2, Z.pos_real, mul_assoc _ _ (exp P), ← exp_add, show ξ - P - A.t + P = ξ + -A.t by ring, exp_add]
      grw [this, ← f]; field_simp; grw [← A.inv_le]; field_simp; linarith [A.gap 1 3, A.big])
  refine (high.and low).mono_ae (by linarith) ?_
  filter_upwards [A.ae_window far, Marks.ae_window (Q := fun ω => log ω.1 ∈ Ico P (P + 1)) fun _ m => .of_forall fun _ => m] with ω o m ⟨a, b⟩
  specialize a (Z.real (ξ - P) * A.C.frob ω) (by simp [unitBand, A.C.pos_frob]; constructor <;> linarith [m.1, m.2])
  have k := (Marks.abs_rk_sub_le_of (redAt _ _) ((E.dist_le _ _).trans (E.sum_le (B.near_leaves o (Z.real (ξ - P)))))).trans (add_le_add (add_le_add a b) le_rfl)
  have r (z) := (sub_sub_cancel 1 (rk (N A B.h z))).symm.trans (congrArg _ (rk_N p.le B.thick.2 z))
  simp only [rank, shares, r, sub_sub_cancel]
  grw [← sub_div, sub_sub_sub_cancel_right, abs_div, k, abs_of_pos (by positivity)]; field_simp; norm_num

theorem exists_share (E : Term _) : ∃ a, ∀ ξ, A.R ^ 10 ≤ exp ξ →
    Nearly (onBand Z ξ) (E.size * (4 * A.ε)) fun z => |shares (A.K B.h z) (B.onCell z) E - a| ≤ E.size * (17 * A.ε) := by
  obtain ⟨a, -, c⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_mapClusterPt (f := atBot) (u := fun t => B.rank E (Z.real t))
    (tendsto_principal.2 (.of_forall fun t => by rw [rank, shares_eq]; exact ⟨share_nonneg .., share_le_one ..⟩))
  have one := mul_le_mul_of_nonneg_right E.one_le_size A.ε_pos.le
  refine ⟨a, fun ξ f => ?_⟩
  have near : ∃ᶠ P in atTop, |B.rank E (Z.real (ξ - P)) - a| ≤ A.ε := frequently_atTop.2 fun P =>
    let ⟨t, l, k⟩ := frequently_atBot.1 (c.frequently (Metric.closedBall_mem_nhds a A.ε_pos)) (ξ - P); ⟨ξ - t, by linarith, by rw [sub_sub_cancel]; exact k⟩
  have := B.continuous_rank E
  refine ((nearly_of_remote (ξ := ξ) (Q := fun z => |B.rank E z - a| ≤ E.size * (11 * A.ε)) A.C.toCurve (isClosed_le ((B.continuous_rank E).sub (continuous_const (y := a))).abs continuous_const)
    ((near.and_eventually (B.compare f E)).mono fun P k => k.2.imp fun ω l => (abs_sub_le ..).trans ((add_le_add l k.1).trans (by linarith)))).and
    (B.remove ((A.pow_le 7 10).trans f) E)).mono (by linarith) fun z k => ?_
  rw [abs_le]; constructor <;> linarith [abs_le.1 k.1, abs_le.1 k.2]

end GaussianFoundations.SlidingFunctions.Cells.Alike.Square
end
end

-- SlidingFunctions/Values/Invariance/Pairs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Alike
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Marks (Term Kind midTerm shares)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {M h P ξ : ℝ} {N : ℕ} {y : L.SubspaceFlag}

structure Tests (A : Stage D Z) (M : ℝ) (N : ℕ) (y : L.SubspaceFlag) : Prop extends Sizes M N where
  levels : A.HasLevels
  b_le : A.b ≤ M
  small : A.ε ≤ ((N : ℝ) ^ 34)⁻¹
  neutral : y.In (Neutral ·)
  lies : y.In (On A.S ·)
  mean_eq : y.mean = 0
  testLawSupportedInIcc : y.LawSupportedIn (Icc (-M) M)

theorem twist (a : A.Allows h ξ P) (N τ z) : A.Matches h z P (A.K (part N τ * h) z) fun ω => twistAt _ _ (part N τ * D.thick h (Z.pos z - A.t) ω) := by
  convert a.twist (part_mem N τ a.pos.le) z using 3; simp [PrimeDivisors.thick, mul_assoc]

namespace Tests
variable (s : Tests A M N y)
include s

theorem le_R (n : ℕ) (l : n < 34 := by norm_num) : 288 * (N : ℝ) ^ n ≤ A.R :=
  (s.gap n 34 l).trans ((inv_le_inv₀ A.R_pos (pow_pos s.pos' _)).1 (A.inv_le.trans s.small))

theorem low : A.R⁻¹ ≤ M⁻¹ := inv_anti₀ s.pos (by linarith [s.le_R 1, s.le', s.pos])

theorem thick (m : h ∈ Icc M⁻¹ M) : 2 * N * h ∈ Icc A.R⁻¹ (A.R / 2) :=
  ⟨by nlinarith [s.low, m.1, inv_pos.2 s.pos, s.big], by grw [m.2, s.le']; linarith [s.le_R 2, s.gap 0 2]⟩

theorem size {i} (m : i ∈ pairs N) : letI n := (midTerm i).size
    n ≤ A.R ∧ 0 ≤ n * A.ε ∧ n * A.ε ≤ n ^ 2 * A.ε ∧ 288 * (n ^ 2 * A.ε) ≤ ((N : ℝ) ^ 11)⁻¹ := by
  have := s.pos'; have := A.ε_pos; have := (midTerm i).one_le_size
  exact ⟨by linarith [s.size_le m, s.le_R 11], by positivity, by gcongr; exact le_self_pow₀ this two_ne_zero,
    by grw [s.size_le m, s.small]; field_simp; exact s.big⟩

theorem lawSupportedIn_Y (z) : (A.Y z).LawSupportedIn (Icc (-M) M) := (A.cellLawSupportedInIcc z).mono (Icc_subset_Icc (neg_le_neg s.b_le) s.b_le)

theorem grid : ∃ (τ r : ℕ → ℝ) (X : ℕ → L.Sub Unit), IsGrid N τ ∧ ∀ k, A.Level (τ k) (r k) (X k) :=
  s.levels.grid (s.small.trans (inv_anti₀ (pow_pos s.pos' _) (by linarith [s.gap 3 34, s.gap 0 3]))) _

theorem pairing : ∃ a, ∀ ξ, A.R ^ 20 ≤ exp ξ → Nearly (onBand Z ξ) M⁻¹ fun z => |pair (A.Y z) y - a| ≤ 2 * M⁻¹ := by
  obtain ⟨τ, r, X, g, x⟩ := s.grid
  let B : Square A := ⟨A.R, ⟨Square.thin.2, le_rfl⟩, τ, r, 0, X, fun k => y (τ k), x, fun _ => s.neutral _, fun _ => s.lies _, fun _ => ⟨le_rfl, A.R_pos.le⟩⟩
  choose a k using fun i : ℕ × ℕ => B.exists_share (.inf (.leaf (.lower, i.1)) (.leaf (.test, i.2)))
  have e : 288 * A.ε ≤ ((N : ℝ) ^ 11)⁻¹ := by have := s.pos'; grw [s.small]; field_simp; linarith [s.gap 0 23]
  have := A.ε_pos
  refine ⟨total N a - 4 * N ^ 2, fun ξ f => (s.all fun i _ => (k i ξ ((A.pow_le 10 20).trans f)).le (by simp; linarith)).imp fun z l => ?_⟩
  have u := s.total_sub (a := fun i => rk (A.Y z (τ i.1) ⊓ y (τ i.2))) (b := a) fun i m => by
    specialize l i m
    simp only [shares_eq, Term.eval, Term.size, Square.onCell, inputs, B] at l
    rw [← Marks.inf_sup_indep ⟨_, A.on_Y .., A.on_K ..⟩ ⟨_, s.lies _, A.on_K ..⟩, share_sup_self,
      A.share_on A.R_pos le_rfl ((On _).inf (A.on_Y ..) (s.lies _))] at l
    linarith
  have v := s.read_pair g (s.lawSupportedIn_Y z) (A.mean_Y z) s.testLawSupportedInIcc s.mean_eq
  rw [abs_le] at u v ⊢; constructor <;> linarith

theorem combine_le {x : ℝ} {a b : ℕ × ℕ → ℝ} (u : |x - combine N a| ≤ 2 * M⁻¹) (k : ∀ i ∈ pairs N, |a i - b i| ≤ ((N : ℝ) ^ 11)⁻¹) :
    |x - combine N b| ≤ 3 * M⁻¹ := by
  have v := s.total_sub k; unfold combine at *; rw [abs_le] at u v ⊢; constructor <;> linarith

theorem midpoint (m : h ∈ Icc M⁻¹ M) : ∃ a, ∀ ξ P, A.R ^ 20 ≤ exp ξ → A.R ^ 20 ≤ exp P → Nearly (onBand Z ξ) M⁻¹ fun z => Nearly (window D 1 P) M⁻¹ fun ω =>
    |midRampPairing ω.2 (D.thick h (Z.pos z - A.t) ω) (A.Y z) (A.Y (z * A.C.frob ω)) y - a| ≤ 3 * M⁻¹ := by
  obtain ⟨τ, r, X, g, x⟩ := s.grid
  have p := (inv_pos.2 s.pos).trans_le m.1; have t := s.thick m
  let B : Square A := ⟨2 * N * h, ⟨t.1, by linarith [t.2, A.big]⟩, τ, r, _, X, fun k => y (τ k), x, fun _ => s.neutral _, fun _ => s.lies _,
    fun k => part_mem N (τ k) (by positivity)⟩
  choose a k using fun i => B.exists_share (midTerm i)
  refine ⟨combine N a, fun ξ P f f' => ?_⟩
  have w : A.Allows (2 * N * h) ξ P := ⟨t, Square.thin.2.trans ((A.le_pow 20).trans f), f'⟩
  let U (z ω) : _ → A.Red (2 * N * h) z ω := inputs (fun k => redAt _ _ (A.Y z (τ k))) (fun k => redAt _ _ (A.Y (z * A.C.frob ω) (τ k)))
    (fun k => redAt _ _ (y (τ k))) fun k => twistAt _ _ (part N (τ k) * D.thick (2 * N * h) (Z.pos z - A.t) ω)
  have rows (i) : Nearly (onBand Z ξ) (5 * A.ε) fun z => A.Matches (2 * N * h) z P (B.onCell z i) (U z · i) := by
    have e : 0 ≤ 5 * A.ε := by linarith [A.ε_pos]
    obtain ⟨_ | _ | _ | _, k⟩ := i
    · exact .of_forall (w.average · _) e
    · exact ((x k).matches w).mono_ae le_rfl (ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun z m l => by
        simpa [U, B, Square.onCell] using l (A.mem_free (by grw [← m.1, ← f]; exact A.le_pow 20)) 1 (one_mem _))
    · exact .of_forall (w.constant (s.lies _) (s.neutral _)) e
    · exact .of_forall (twist w _ _) e
  refine (s.all (Q := fun i z => Nearly (window D 1 P) ((N : ℝ) ^ 11)⁻¹ fun ω => |rk ((midTerm i).eval (U z ω)) - a i| ≤ ((N : ℝ) ^ 11)⁻¹) fun i m => ?_).imp
    fun z l => (s.all l).mono_ae le_rfl (Marks.ae_lies.mono fun ω o => s.combine_le (s.read_mid g (s.lawSupportedIn_Y _) (A.mean_Y _) (s.lawSupportedIn_Y _) (A.mean_Y _)
      s.testLawSupportedInIcc s.mean_eq _ (Marks.thick_pos o p _) (by simp [PrimeDivisors.thick, mul_assoc])))
  obtain ⟨n, _, _, _⟩ := s.size m
  exact ((k i ξ ((A.pow_le 10 20).trans f)).and (nearly_all rows (midTerm i))).mono_ae (by linarith) (w.ae.mono fun z w l =>
    (same w l.2 n).mono (by linarith) fun ω u => (abs_sub_le ..).trans ((add_le_add ((abs_sub_comm ..).trans_le u) l.1).trans (by linarith)))

theorem responds (m : h ∈ Icc M⁻¹ M) (low : M⁻¹ ≤ exp ξ) : ∃ a : Z → ℝ, ∀ P, A.R ^ 20 ≤ exp P → Nearly (onBand Z ξ) M⁻¹ fun z => Z.pos z ∈ A.free →
    Nearly (window D 1 P) M⁻¹ fun ω => |midRampPairing ω.2 (D.thick h (Z.pos z - A.t) ω) y y (A.Y (z * A.C.frob ω)) - a z| ≤ 3 * M⁻¹ := by
  obtain ⟨τ, r, X, g, x⟩ := s.grid
  have p := (inv_pos.2 s.pos).trans_le m.1
  let V (z) := inputs (fun k => y (τ k)) (fun k => y (τ k)) X fun k => A.K (part N (τ k) * (2 * N * h)) z
  refine ⟨fun z => combine N fun i => shares (A.K (2 * N * h) z) (V z) (midTerm i), fun P f => ?_⟩
  have w : A.Allows (2 * N * h) ξ P := ⟨s.thick m, s.low.trans low, f⟩
  let U (z ω) : _ → A.Red (2 * N * h) z ω := inputs (fun k => redAt _ _ (y (τ k))) (fun k => redAt _ _ (y (τ k)))
    (fun k => redAt _ _ (A.Y (z * A.C.frob ω) (τ k))) fun k => twistAt _ _ (part N (τ k) * D.thick (2 * N * h) (Z.pos z - A.t) ω)
  have rows (i) : Nearly (onBand Z ξ) (5 * A.ε) fun z => Z.pos z ∈ A.free → A.Matches (2 * N * h) z P (V z i) (U z · i) := by
    have e : 0 ≤ 5 * A.ε := by linarith [A.ε_pos]
    obtain ⟨_ | _ | _ | _, k⟩ := i
    iterate 2 exact .of_forall (fun z _ => w.constant (s.lies _) (s.neutral _) z) e
    · exact ((x k).matches w).imp fun z l m => by simpa [U, V] using l m 1 (one_mem _)
    · exact .of_forall (fun z _ => twist w _ _ z) e
  refine (s.all fun i m => (nearly_all rows (midTerm i)).le (by linarith [s.size m])).mono_ae le_rfl (w.ae.mono fun z w l free => ?_)
  exact (s.all fun i m => (same w ((l i m).imp fun _ k => k free) (s.size m).1).le (by linarith [s.size m])).mono_ae le_rfl (Marks.ae_lies.mono fun ω o k =>
    s.combine_le (s.read_mid (b := D.thick (2 * N * h) (Z.pos z - A.t) ω) g s.testLawSupportedInIcc s.mean_eq s.testLawSupportedInIcc s.mean_eq (s.lawSupportedIn_Y _) (A.mean_Y _) _
      (Marks.thick_pos o p _) (by simp [PrimeDivisors.thick, mul_assoc])) fun i m => (abs_sub_comm ..).trans_le ((k i m).trans (by linarith [s.size m])))

end Tests

theorem exists_clamp (a : ℝ) {B : ℝ} (p : 0 ≤ B) : ∃ c, |c| ≤ B ∧ ∀ x, |x| ≤ B → |x - c| ≤ |x - a| ∧ |x - c| ≤ 2 * B := ⟨max (-B) (min a B), by grind⟩

variable (T : Tower D Z) [Averaging L]

theorem near_translates {Z' m t S} {e : ℝ} {q : Onto Z Z'} {A} (h : Models T m t (e ^ 3) S q A) (k : Marked m) (p : 0 < e) (f : A.R ≤ exp P) (ξ) :
    Nearly (onBand Z ξ) (2 * e) fun z => Nearly (window D 1 P) e fun ω => d2 (A.Y (q z * A.C.frob ω)) (T.avg m t (z * T.θ ω)) ≤ e := by
  simpa only [h.frob, map_mul] using Nearly.translates (ξ := ξ) (η := 2 * e) (μ := window D 1 P) (ε := e ^ 2) (fun p : Nat.Primes => log p) T.measurable_θ
    measurable_fst T.pos_θ (.of_forall fun _ => h.nearly k p (by linarith) _) p (by grw [A.window_le f]; linarith)

variable [HasModels T]

theorem setup (k : ℕ) : ∀ᶠ j : ℕ in atTop, (100 : ℝ) ≤ j ∧ ∃ e ∈ Ioc (0 : ℝ) 1, 100 * j ^ 4 * e ≤ ((j : ℝ) ^ k)⁻¹ ∧ ∀ H m, T.Fine j H m →
    ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j → (∀ z, ‖T.avg m t z‖ ≤ j ^ 3) ∧
      ∃ (Z' : Flow) (q : Onto Z Z') (A M N y' S : _), Models T m t (e ^ 3) S q A ∧ Tests A M N y' ∧ j ≤ M ∧ M⁻¹ ≤ e ∧ d2 y' y ≤ e ∧
        ∀ ξ ≥ log j ^ 2, A.R ^ 20 ≤ exp ξ := by
  obtain ⟨b, h⟩ := HasModels.fine (T := T) ((k + 5) * 3)
  obtain ⟨K, h⟩ := h (b + 1) (by simp) ((b + (k + 5) * 3) * 5 * 34) (by omega)
  filter_upwards [h, eventually_cast_ge 288, eventually_log_ge (K * 20)] with j h big far
  have one : (1 : ℝ) ≤ j := by linarith
  have le (n) (l : n ≠ 0) := le_self_pow₀ one l
  refine ⟨by linarith, ((j : ℝ) ^ (k + 5))⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ one)⟩, by rw [pow_add]; field_simp; linarith,
    fun H m f t y n z mo => ⟨fun z => ?_, ?_⟩⟩
  · grw [T.norm_avg_le f.marked, T.total_le (B := j) (fun ζ => (abs_of_nonneg (by simp)).trans_le ((f.moment ζ).norm_le one)) (log_natCast_nonneg j) fun ζ k => f.support (by simpa using k),
      log_le_self j.cast_nonneg]
    field_simp; nlinarith
  obtain ⟨φ, s, -, bound, mean, near⟩ := Marks.exists_truncation (M := j ^ (k + 5)) (by simp) (by linarith [le (k + 5) (by simp)]) z (mo.mono (le _ (by simp)))
  obtain ⟨S, c, o⟩ := exists_sites (y.comp φ s)
  obtain ⟨Z', q, A, a, eb, -, eε, eR, -⟩ := h H m f t S c
  have l := le (b + (k + 5) * 3) (by omega)
  refine ⟨Z', q, A, j ^ (b + (k + 5) * 3), (j ^ (b + (k + 5) * 3)) ^ 5, _, S, by rwa [inv_pow, ← pow_mul], ⟨⟨one.trans l, ?_⟩, a.levels,
    eb.trans_le (pow_le_pow_right₀ one (by omega)), by simp [eε, pow_mul], n.comp (isLat_class _) s, fun τ => On.mono (o τ) a.subset, mean,
    (lawSupportedIn_comp _ s measurableSet_Icc bound).mono ?_⟩, l, inv_anti₀ (by positivity) (pow_le_pow_right₀ one (by omega)), near, fun ξ k => ?_⟩
  · push_cast; field_simp; linarith
  · rw [← pow_mul]; gcongr <;> omega
  · rw [eR, ← pow_mul, ← log_le_iff_le_exp (by positivity), log_pow]; push_cast; nlinarith [log_natCast_nonneg j]

theorem pairing : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.avg m t z) y - a| ≤ ε j := by
  refine (exists_tiny (P := fun j ε => ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∃ a, ∀ ξ ≥ log j ^ 2, ∫ z in unitBand Z ξ, |pair (T.avg m t z) y - a| ≤ ε) fun k => ?_).imp fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  filter_upwards [setup T k] with j ⟨big, e, ⟨p, one⟩, small, h⟩ H m f t y n z mo
  obtain ⟨norm, Z', q, A, M, N, y', S, o, s, -, l, near, far⟩ := h H m f t y n z mo
  obtain ⟨a, h⟩ := s.pairing
  obtain ⟨c, -, clamp⟩ := exists_clamp a (B := j ^ 4) (by positivity)
  have ny := mo.norm_le (by linarith)
  replace clamp (z) := clamp (pair (T.avg m t z) y) (by grw [abs_pair_le, ny, norm, ← pow_succ]; simp)
  refine ⟨c, fun ξ k => (Nearly.integral_le (c := 4 * j ^ 4 * e) ((((h ξ (far ξ k)).onto q).and
    (o.nearly (e := e) f.marked p (by field_simp; exact one) ξ)).imp fun z ⟨u, v⟩ => (clamp z).1.trans ?_) (by positivity) (by positivity) fun z => (clamp z).2).trans ?_⟩
  · have x := abs_pair_sub_le (A.Y (q z)) (T.avg m t z) y'; have w := abs_pair_sub_le y' y (T.avg m t z)
    have : ‖y'‖ ≤ j ^ 4 := by nlinarith [le_of_abs_le (abs_norm_sub_le y' y), pow_le_pow_right₀ (a := (j : ℝ)) (by linarith) (show 2 ≤ 4 by simp)]
    have j4 : (j : ℝ) ^ 3 ≤ j ^ 4 := pow_le_pow_right₀ (by linarith) (by simp)
    replace x := x.trans (mul_le_mul v this (by simp) p.le); replace w := w.trans (mul_le_mul near ((norm z).trans j4) (by simp) p.le)
    have := le_mul_of_one_le_right p.le (one_le_pow₀ (a := (j : ℝ)) (n := 4) (by linarith))
    rw [Flag.pair_comm y, Flag.pair_comm y'] at w; rw [abs_le] at u x w ⊢; constructor <;> linarith
  · grw [l, probReal_univ]; linarith [show 0 ≤ j ^ 4 * e by positivity]

theorem midpoint : ∃ ε, Tiny ε ∧ ∀ᶠ j in atTop, ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ε j := by
  refine (exists_tiny (P := fun j ε => ∀ H m, T.Fine j H m → ∀ (t) (y : L.SubspaceFlag), y.In (Neutral ·) → y.mean = 0 → y.MomentLE j →
    ∀ h ∈ Icc (j : ℝ)⁻¹ j, ∃ a, ∀ ξ ≥ log j ^ 2, ∀ P ≥ log j ^ 2, ∫ z in unitBand Z ξ,
      |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - a| ≤ ε) fun k => ?_).imp
    fun _ h => ⟨h.1, h.2.mono fun _ => And.right⟩
  filter_upwards [setup T k] with j ⟨big, e, ⟨p, one⟩, small, all⟩ H m f t y n z mo h thick
  obtain ⟨norm, Z', q, A, M, N, y', S, o, s, jM, l, near, far⟩ := all H m f t y n z mo
  obtain ⟨a, all⟩ := s.midpoint (h := h) ⟨le_trans (by gcongr) thick.1, thick.2.trans jM⟩
  have ny := mo.norm_le (by linarith); have marked := f.marked; have pos : 0 ≤ j ^ 4 * e := by positivity
  obtain ⟨c, size, clamp⟩ := exists_clamp a (B := j ^ 4) (by positivity)
  replace clamp (v a z z') := clamp (midRampPairing v a (T.avg m t z) (T.avg m t z') y)
    ((abs_midRampPairing_le ..).trans ((mul_le_mul (b := (j : ℝ) ^ 3) (by linarith [norm z, norm z']) ny (by simp) (by positivity)).trans_eq (by ring)))
  refine ⟨c, fun ξ k P k' => ?_⟩
  have F := (A.le_pow 20).trans (far P k')
  have mean (z) : |(∫ ω, midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y ∂window D 1 P) - c| ≤
      (∫ ω, |midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y - c| ∂window D 1 P) + e * j ^ 4 := by
    have w := (A.weight F).trans (s.small.trans ((inv_anti₀ s.pos (by linarith [s.gap 1 34, s.le', s.pos])).trans l))
    have b : BddReal fun ω : PrimePlace L => midRampPairing ω.2 (D.thick h (Z.pos z - t) ω) (T.avg m t z) (T.avg m t (z * T.θ ω)) y :=
      (BddFlags.const (T.avg m t z)).midRampPairing (T.bddFlags_avg marked (measurable_const (a := t)) (T.measurable_θ.const_mul z)) measurable_snd
        (measurable_thick_comp (D := D) (measurable_const (a := h)) (measurable_const (a := Z.pos z - t)) measurable_id') (.const y)
    grw [← abs_integral_le_integral_abs, integral_sub b.integrable (integrable_const _), ← size, ← w, ← abs_mul, ← abs_add_le]
    simp [sub_mul]
  refine (Nearly.integral_le (c := 20 * j ^ 4 * e) (B := 5 * j ^ 4) (((((all ξ P (far ξ k) (far P k')).onto q).and
    (o.nearly (e := e) marked p (by field_simp; exact one) ξ)).and (near_translates T o marked p F ξ)).imp fun z ⟨⟨u, v⟩, w⟩ => ?_)
    (by positivity) (by positivity) fun z => ?_).trans (by grw [l, probReal_univ]; linarith)
  · have j4 : (j : ℝ) ^ 3 ≤ j ^ 4 := pow_le_pow_right₀ (by linarith) (by simp)
    have ny' : ‖y'‖ ≤ j ^ 4 := by nlinarith [le_of_abs_le (abs_norm_sub_le y' y), pow_le_pow_right₀ (a := (j : ℝ)) (by linarith) (show 2 ≤ 4 by simp)]
    refine (mean z).trans ((add_le_add (Nearly.integral_le (c := 5 * j ^ 4 * e) ((u.and w).imp fun ω ⟨u, w⟩ => (clamp ..).1.trans ?_) (by positivity)
      (by positivity) fun _ => (clamp ..).2) le_rfl).trans (by grw [l, A.window_le F]; linarith))
    rw [q.pos_hom, o.t_eq] at u
    generalize D.thick h _ ω = d at u ⊢
    have x := (abs_midRampPairing_sub_left ω.2 d (A.Y (q z)) (A.Y (q z * A.C.frob ω)) (T.avg m t z) (T.avg m t (z * T.θ ω)) y').trans
      (mul_le_mul (by grw [rampDist_le_l2Dist, rampDist_le_l2Dist]; linarith) ny' (by simp) p.le)
    have w := (abs_midRampPairing_sub_right ω.2 d (T.avg m t z) (T.avg m t (z * T.θ ω)) y' y).trans
      (mul_le_mul (b := (j : ℝ) ^ 4) (by linarith [norm z, norm (z * T.θ ω)]) near (by simp) (by positivity))
    have := le_mul_of_one_le_right p.le (one_le_pow₀ (a := (j : ℝ)) (n := 4) (by linarith))
    rw [abs_le] at u x w ⊢; constructor <;> linarith
  · grw [mean, integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const _) (.of_forall fun _ => (clamp ..).2), integral_const, smul_eq_mul,
      A.window_le F, one]
    linarith

end GaussianFoundations.SlidingFunctions.Cells.Alike
end
end

-- SlidingFunctions/Values/Invariance/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Alike
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {y : L.SubspaceFlag}

theorem exists_small (K : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ e ∈ Ioc (0 : ℝ) (1 / 10), 2 * e ≤ ε ∧ K * e < ε :=
  have t (K : ℝ) : ∀ᶠ e in 𝓝[>] 0, K * e < ε := (((continuous_const_mul K).tendsto' 0 0 (by simp)).eventually_lt_const p).filter_mono nhdsWithin_le_nhds
  (Eventually.and (Ioc_mem_nhdsGT (by norm_num)) (((t 2).mono fun _ => le_of_lt).and (t K))).exists

theorem exists_bounded (n : y.In (Neutral ·)) {e : ℝ} (p : 0 < e) :
    ∃ (x : L.SubspaceFlag) (c : ℝ), x.In (Neutral ·) ∧ x.mean = 0 ∧ d2 (x.shift c) y ≤ e ∧ ∀ᶠ M in atTop, x.LawSupportedIn (Icc (-M) M) := by
  obtain ⟨φ, s, f, d⟩ := Flag.exists_finite y p
  refine ⟨(y.comp φ s).shift (-(y.comp φ s).mean), (y.comp φ s).mean, (n.comp (isLat_class _) s).shift _, by simp, by simpa, ?_⟩
  filter_upwards [f.eventually_all.2 fun x _ => eventually_ge_atTop |x + -(y.comp φ s).mean|] with M k
  exact (lawSupportedIn_comp y s f.measurableSet mem_range_self).comp _ measurableSet_Icc fun x m => abs_le.1 (k x m)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {f : PrimePlace L → ℝ} {m : Z → L.SubspaceFlag} {B ξ h e : ℝ}

theorem tendsto_error (C c : ℝ) : Tendsto (fun P => C * exp (-(P + c) / 4)) atTop (𝓝 0) := by
  simpa using (tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ c tendsto_id)).atBot_div_const four_pos)).const_mul C

theorem heavy (D : PrimeDivisors L Nat.Primes) : ∀ᶠ P in atTop, 1 / 2 < (window D 1 P).real univ := by
  obtain ⟨C, -, k⟩ := weights_interval D
  filter_upwards [(tendsto_error C 0).eventually_lt_const one_half_pos] with P l
  rw [add_zero] at l; rw [window_eq_restrict, measureReal_restrict_apply_univ]
  linarith [(abs_le.1 (k P (P + 1) _ (by simp) Ioo_subset_Ico_self Ico_subset_Icc_self)).1]

theorem long_windows {Q : PrimePlace L → Prop} (k : ∀ ε > 0, ∀ᶠ P in atTop, Nearly (window D 1 P) ε Q) (n : ℕ) :
    ∀ ε > 0, ∀ᶠ P in atTop, Nearly (window D n P) ε Q := by
  induction n with
  | zero => exact fun ε p => by simp [Nearly, window_eq_restrict, p.le]
  | succ n ih =>
    intro ε p
    filter_upwards [ih _ (half_pos p), (tendsto_atTop_add_const_right _ (n : ℝ) tendsto_id).eventually (k _ (half_pos p))] with P a b
    have : window D ↑(n + 1) P = window D n P + window D 1 (P + n) := by
      simp only [window_eq_restrict]
      rw [← Measure.restrict_union (disjoint_left.2 fun ω (a : log ω.1 ∈ Ico P (P + n)) (b : log ω.1 ∈ Ico (P + n) (P + n + 1)) => a.2.not_ge b.1) (measurableSet_prime fun p => log p ∈ Ico _ _)]
      congr 1; ext; have := n.cast_nonneg (α := ℝ); simp; grind
    rw [Nearly, this, measureReal_add_apply]; exact (add_le_add a b).trans (by simp)

theorem exists_limit (K : ℝ) (k : ∀ e ∈ Ioc (0 : ℝ) (1 / 10), ∀ᶠ P₀ in atTop, ∀ᶠ P in atTop, ∃ a,
    Nearly (window D 1 P₀) (2 * e) (|f · - a| ≤ K * e) ∧ Nearly (window D 1 P) (2 * e) (|f · - a| ≤ K * e)) :
    ∃ r, ∀ c > 0, ∀ ε > 0, ∀ᶠ P in atTop, Nearly (window D 1 P) ε (|f · - r| ≤ c) := by
  have one (e : Ioc (0 : ℝ) (1 / 10)) : ∃ a, ∀ᶠ P in atTop, Nearly (window D 1 P) (2 * e) (|f · - a| ≤ 3 * K * e) := by
    obtain ⟨P₀, k, w⟩ := ((k e e.2).and (heavy D)).exists
    obtain ⟨_, a, u, -⟩ := k.exists
    refine ⟨a, k.mono fun P ⟨b, x, y⟩ => y.imp fun ω l => ?_⟩
    obtain ⟨_, i, j⟩ := (u.and x).existsModel (by linarith [e.2.2])
    rw [abs_le] at i j l ⊢; constructor <;> linarith
  choose a k using one
  have le (e e') : a e - 3 * K * e ≤ a e' + 3 * K * e' := by
    obtain ⟨P, ⟨u, v⟩, w⟩ := (((k e).and (k e')).and (heavy D)).exists
    obtain ⟨_, i, j⟩ := (u.and v).existsModel (by linarith [e.2.2, e'.2.2])
    rw [abs_le] at i j; linarith
  refine ⟨⨆ e, a e - 3 * K * e, fun c p ε q => ?_⟩
  obtain ⟨e, m, x, y⟩ := exists_small (6 * K) (lt_min p q)
  have : Nonempty (Ioc (0 : ℝ) (1 / 10)) := ⟨e, m⟩
  have u := ciSup_le (le · ⟨e, m⟩); have v := le_ciSup ⟨_, forall_mem_range.2 (le · ⟨e, m⟩)⟩ ⟨e, m⟩
  refine (k ⟨e, m⟩).mono fun P n => n.mono (x.trans (by simp)) fun ω l => ?_
  rw [abs_le] at l ⊢; constructor <;> linarith [min_le_left c ε]

variable [Averaging L] (T : Tower D Z)

theorem abs_response_mul_sub_le (v : L.Place) {a c : ℝ} (p : 0 < a) (q : 0 < c) (y z : L.SubspaceFlag) :
    |response v (c * a) y z - response v a y z| ≤ 2 * |c - 1| * (‖y‖ * ‖z‖) := by
  have u := (abs_rampPairing_sub_left v a (c • y) ((1 : ℝ) • y) z).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp))
  rw [d2_smul_smul _ q.le zero_le_one, Flag.one_smul, rampPairing_smul_left _ _ _ p q.le] at u
  have w := mul_le_mul_of_nonneg_left (abs_rampPairing_le v (c * a) y z) (abs_nonneg (c - 1))
  rw [← abs_mul] at w; rw [abs_le] at u w ⊢; constructor <;> linarith

def seen (m : Z → L.SubspaceFlag) (y : L.SubspaceFlag) (h : ℝ) (x : Z) (ω : PrimePlace L) : ℝ := response ω.2 (D.thick h (Z.pos x) ω) y (T.avg m 0 (x * T.θ ω))

theorem exists_hole (k : IsMarking B ξ m) (s : ℝ) (p : 0 < e) : ∃ l > 0, ∃ m', IsMarking (max B 0) ξ m' ∧ (∀ ζ, -Z.pos ζ ∈ Icc (s - l) (s + l) → m' ζ = 0) ∧
    ∃ F, ∀ z, F ≤ Z.pos z → d2 (T.avg m' 0 z) (T.avg m 0 z) ≤ e := by
  obtain ⟨b, bound⟩ := k.marked.bounded
  have pb := (Flag.norm_nonneg _).trans (bound 1)
  obtain ⟨l, ⟨q, -⟩, -, small⟩ := exists_small (3 * b) p
  obtain ⟨C, -, w⟩ := weights_interval D
  obtain ⟨F, f⟩ := eventually_atTop.1 ((tendsto_error C (-s - l)).eventually_lt_const q)
  have k' : IsMarking (max B 0) ξ fun ζ => if -Z.pos ζ ∈ Icc (s - l) (s + l) then 0 else m ζ := by
    refine ⟨SqMeasurable.ite (Z.measurable_pos.neg measurableSet_Icc) (.const 0) k.measurable, fun ζ => ?_, fun ζ => ?_, fun ζ => ?_, fun n => k.support ?_⟩
    · split_ifs; exacts [(isLat_class _).zero, k.neutral ζ]
    · split_ifs <;> simp [k.mean_eq]
    · split_ifs
      · by_contra n; exact n (by simpa [not_not.1 (mt (k.support (ζ := Z.real (|ξ| + 1))) (by simp; grind))] using (k.moment (Z.real (|ξ| + 1))).mono (le_max_left B 0))
      · exact (k.moment ζ).mono (by simp)
    · exact fun z => n (by simp [z])
  refine ⟨l, q, _, k', fun _ => (ite_eq_left ·), F, fun z high => (T.d2_avg_le k'.marked k.marked 0 z).trans ?_⟩
  grw [T.total_le_weights (B := b) (a := -s - l) (b := -s + l) (fun ζ => by split_ifs <;> simp [d2_comm (0 : L.SubspaceFlag), abs_of_nonneg, bound, pb])
    (fun ζ => by split_ifs with i; exacts [fun _ => ⟨by linarith [i.2], by linarith [i.1]⟩, by simp]), ← small, mul_comm 3, mul_assoc]
  gcongr; linarith [f _ high, le_of_abs_le (w (Z.pos z + (-s - l)) (Z.pos z + (-s + l)) _ (by linarith) Ioo_subset_Icc_self le_rfl)]

section
variable (k : IsMarking B ξ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (p : 0 < h)
include k c p

theorem equicontinuous (y x) (q : 0 < e) : ∃ U ∈ 𝓝 x, ∀ᶠ P in atTop, ∀ ι, ∀ᵐ ω ∂window D ι P, ∀ z ∈ U, |seen T m y h z ω - seen T m y h x ω| ≤ e := by
  obtain ⟨b, bound⟩ : ∃ b, ∀ z, ‖T.avg m 0 z‖ ≤ b := (T.bddFlags_avg k.marked measurable_const measurable_id).bounded
  obtain ⟨d, ⟨pd, -⟩, -, small⟩ := exists_small (‖y‖ + 1) q
  obtain ⟨δ, pδ, u⟩ := T.continuous_avg k.marked c d pd
  obtain ⟨F, u⟩ := eventually_atTop.1 (eventually_comap.1 u)
  have : ∀ᶠ z in 𝓝 x, 2 * |exp (Z.pos z - Z.pos x) - 1| * (‖y‖ * b) < d := ContinuousAt.eventually_lt (by have := Z.continuous_pos; fun_prop) (by fun_prop) (by simpa)
  refine ⟨_, inter_mem this (Metric.closedBall_mem_nhds x pδ), (eventually_ge_atTop (F - Z.pos x)).mono fun P l ι =>
    Marks.ae_window fun r i => (ae_liesOver D r).mono fun v o z ⟨s, t⟩ => ?_⟩
  have a := u _ (by simp [T.pos_θ]; linarith [i.1]) (x * T.θ (r, v)) rfl 0 (z * T.θ (r, v)) (by simpa [dist_comm] using t)
  have e : D.thick h (Z.pos z) (r, v) = exp (Z.pos z - Z.pos x) * D.thick h (Z.pos x) (r, v) := by rw [exp_sub]; unfold PrimeDivisors.thick; field_simp
  refine (abs_sub_le _ (response v (D.thick h (Z.pos z) (r, v)) y (T.avg m 0 (x * T.θ (r, v)))) _).trans ?_
  have := y.norm_nonneg
  grw [seen, abs_rampPairing_sub_right, d2_comm, a, e, seen, abs_response_mul_sub_le _ (Marks.thick_pos (ω := (r, v)) o p _) (exp_pos _), bound]
  linarith [s.out]

variable [HasModels T] (n : y.In (Neutral ·))
include n

theorem settles (x) : ∃ r, ∀ c > 0, ∀ ε > 0, ∀ᶠ P in atTop, Nearly (window D 1 P) ε (|seen T m y h x · - r| ≤ c) := by
  obtain ⟨b, bound⟩ : ∃ b, ∀ z, ‖T.avg m 0 z‖ ≤ b := (T.bddFlags_avg k.marked measurable_const measurable_id).bounded
  refine exists_limit (5 + 2 * ‖y‖ + b) fun e ⟨pe, le⟩ => ?_
  obtain ⟨U, nU, equi⟩ := equicontinuous T k c p y x pe
  obtain ⟨l, pl, m', k', hole, F, moved⟩ := exists_hole T k (Z.pos x) pe
  obtain ⟨y', s, n', mean, near, scores⟩ := exists_bounded n pe
  obtain ⟨S, cS, lies⟩ := exists_sites y'
  set V := U ∩ Z.pos ⁻¹' Icc (Z.pos x - l) (Z.pos x + l)
  have vol : 0 < (onBand Z (Z.pos x - 1 / 2)).real V := ENNReal.toReal_pos (by
    rw [Measure.restrict_apply' (band_measurableSet ..)]
    exact (Measure.measure_pos_of_mem_nhds _ (inter_mem (inter_mem nU (Z.continuous_pos.tendsto x (Icc_mem_nhds (by linarith) (by linarith))))
      (Z.continuous_pos.tendsto x (Ico_mem_nhds (by linarith) (by linarith))))).ne') (by finiteness)
  obtain ⟨d, ⟨pd, -⟩, -, small⟩ := exists_small 6 (lt_min pe vol)
  rw [lt_min_iff] at small
  obtain ⟨b', stage⟩ := HasModels.fixed (T := T) k' hole (d ^ 3) (by positivity)
  obtain ⟨M, scores, big⟩ := (scores.and (eventually_ge_atTop (1 ⊔ b' ⊔ h ⊔ h⁻¹ ⊔ d⁻¹ ⊔ (exp (Z.pos x - 1 / 2))⁻¹))).exists
  simp only [sup_le_iff] at big
  obtain ⟨⟨⟨⟨⟨one, bM⟩, hM⟩, hM'⟩, dM⟩, low⟩ := big
  replace dM := inv_le_of_inv_le₀ pd dM
  have sizes : Sizes M ⌈288 * M ^ 4⌉₊ := ⟨one, Nat.le_ceil _⟩
  obtain ⟨Z', q, A, o, eb, eε, free⟩ := stage (min ((⌈288 * M ^ 4⌉₊ : ℝ) ^ 34)⁻¹ (1 / 10000)) ⟨by positivity, min_le_right ..⟩ 0 S cS
  obtain ⟨a, key⟩ := Tests.responds (A := A) (h := h) ⟨sizes, o.levels, eb.trans_le bM, eε.trans_le (min_le_left ..), n', fun τ => On.mono (lies τ) o.subset,
    mean, scores⟩ ⟨inv_le_of_inv_le₀ p hM', hM⟩ (inv_le_of_inv_le₀ (exp_pos _) low)
  have main : ∀ᶠ P in atTop, Nearly (onBand Z (Z.pos x - 1 / 2)) (3 * d) fun z => z ∈ V →
      Nearly (window D 1 P) (2 * e) (|seen T m y h x · - a (q z)| ≤ (5 + 2 * ‖y‖ + b) * e) := by
    filter_upwards [equi, tendsto_exp_atTop.eventually_ge_atTop (A.R ^ 20), eventually_ge_atTop (F - Z.pos x + l)] with P equi far high
    refine (((key P far).onto q).and (near_translates T o k'.marked pd ((A.le_pow 20).trans far) _)).mono (by linarith) fun z ⟨u, v⟩ i =>
      ((u (free (q.pos_hom z ▸ i.2))).and v).mono_ae (by linarith) ?_
    filter_upwards [equi 1, Marks.ae_window (Q := fun ω => P ≤ log ω.1) fun _ m => .of_forall fun _ => m.1] with ω equi up ⟨u, v⟩
    replace v := (d2_triangle ..).trans (add_le_add (v.trans (by linarith : d ≤ e)) (moved _ (by simp [T.pos_θ]; linarith [i.2.1])))
    rw [q.pos_hom, o.t_eq, sub_zero, midRampPairing_self] at u
    have r := (abs_rampPairing_sub_right ω.2 (D.thick h (Z.pos z) ω) y ..).trans (mul_le_mul_of_nonneg_left v (by simp))
    have t := (abs_rampPairing_sub_left ω.2 (D.thick h (Z.pos z) ω) (y'.shift s) y (A.Y (q z * A.C.frob ω))).trans
      (mul_le_mul (d := b + 1) ((rampDist_le_l2Dist ..).trans near) (by linarith [(le_of_abs_le (abs_norm_sub_le ..)).trans v, bound (z * T.θ ω)]) (by simp) pe.le)
    rw [rampPairing_shift_left, A.mean_Y] at t
    specialize equi z i.1; rw [seen] at equi
    rw [abs_le] at equi u r t ⊢; constructor <;> linarith
  refine main.mono fun P₀ u => main.mono fun P v => by_contra fun no => ?_
  have := (u.and v).imp (Q := (· ∉ V)) fun z w i => no ⟨_, w.1 i, w.2 i⟩
  simp only [Nearly, not_not, ofPred_mem_eq] at this; linarith

end

theorem responses [HasModels T] {B ξ₀ m} {y : L.SubspaceFlag} {h : ℝ} (k : IsMarking B ξ₀ m) (c : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m ζ)) ζ) (n : y.In (Neutral ·))
    (p : 0 < h) : ∃ r : C(Z, ℝ), ∀ C, Tendsto (fun z => ∫ ω in {ω | |log ω.1 - Z.pos z| ≤ C},
      |response ω.2 (D.thick h (Z.pos z - log ω.1) ω) y (T.avg m 0 z) - r (T.θ ω * z⁻¹)| ∂weights D) (comap Z.pos atTop) (𝓝 0) := by
  choose r lim using settles T k c p n
  have cont : Continuous r := continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 fun ε q => by
    have q4 : 0 < ε / 4 := by positivity
    obtain ⟨U, nU, equi⟩ := equicontinuous T k c p y x q4
    filter_upwards [nU] with z i
    obtain ⟨P, equi, u, v, w⟩ := (equi.and ((lim x _ q4 (1 / 4) (by simp)).and ((lim z _ q4 (1 / 4) (by simp)).and (heavy D)))).exists
    obtain ⟨ω, ⟨u, v⟩, w⟩ := ((u.and v).and (.of_ae (equi 1) le_rfl)).existsModel (by linarith)
    specialize w z i; rw [abs_le] at u v w; exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨⟨fun ζ => r ζ⁻¹, by fun_prop⟩, fun C => tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (by positivity), fun ε q => ?_⟩⟩
  obtain ⟨b, bound⟩ : ∃ b, ∀ z, ‖T.avg m 0 z‖ ≤ b := (T.bddFlags_avg k.marked measurable_const measurable_id).bounded
  obtain ⟨b', bound'⟩ := (Z.isCompact_setOf_pos_mem_Icc (-C) C).exists_bound_of_continuousOn cont.continuousOn
  obtain ⟨N, long⟩ := exists_nat_gt (2 * C)
  obtain ⟨e, ⟨pe, -⟩, -, small⟩ := exists_small ((4 * N + 4) * 3 + |‖y‖ * b + b'|) q
  choose U nU equi using fun x => equicontinuous T k c p y x pe
  obtain ⟨J, -, cover⟩ := (Z.isCompact_setOf_pos_mem_Icc (-C) C).elim_nhds_subcover _ fun x _ => inter_mem (nU x) (cont.tendsto x (Metric.closedBall_mem_nhds _ pe))
  filter_upwards [(tendsto_atTop_add_const_right _ (-C) tendsto_comap).eventually
    (J.eventually_all.2 fun x _ => (equi x).and (long_windows (lim x e pe) N (e / (J.card + 1)) (by positivity)))] with z all
  set μ := (weights D).restrict {ω | |log ω.1 - Z.pos z| ≤ C}
  have le : μ ≤ window D N (Z.pos z + -C) := window_eq_restrict D .. ▸
    Measure.restrict_mono (fun ω i => by have := abs_le.1 i.out; constructor <;> linarith) le_rfl
  have mass : μ.real univ ≤ 4 * N + 4 := ENNReal.toReal_le_of_le_ofReal (by positivity) <| (le univ).trans <| by
    rw [window_eq_restrict, Measure.restrict_apply_univ]
    refine le_trans ?_ ((weights_Icc_le (D := D) (Z.pos z + -C) (Z.pos z + -C + N)).trans (by simp))
    exact measure_mono fun _ i => ⟨i.1, i.2.le⟩
  have slab : ∀ᵐ ω ∂μ, -C ≤ Z.pos (z * (T.θ ω)⁻¹) ∧ Z.pos (z * (T.θ ω)⁻¹) ≤ C :=
    ae_restrict_of_forall_mem (measurableSet_prime fun p => |log p - Z.pos z| ≤ C) fun ω i => by
      have := abs_le.1 i.out; simp only [Z.pos_mul, Z.pos_inv, T.pos_θ]; constructor <;> linarith
  have near : Nearly μ e fun ω => min |seen T m y h (z * (T.θ ω)⁻¹) ω - r (z * (T.θ ω)⁻¹)| |‖y‖ * b + b'| ≤ 3 * e := by
    refine Nearly.mono_ae ((ENNReal.toReal_mono (by finiteness) (le _)).trans (Nearly.all J fun x i => (all x i).2.and (.of_ae ((all x i).1 N) le_rfl)))
      (by field_simp; linarith) (slab.mono fun ω i u => (min_le_left ..).trans ?_)
    obtain ⟨x, j, v, w : |_| ≤ e⟩ := mem_iUnion₂.1 (cover i)
    replace v := (u x j).2 _ v; replace u := (u x j).1
    rw [abs_le] at u v w ⊢; constructor <;> linarith
  refine (integral_congr_ae (slab.mono fun ω i => ?_)).trans_lt ((near.integral_le (by positivity) (abs_nonneg _) fun _ => min_le_right ..).trans_lt
    (by grw [mass]; linarith))
  have := y.norm_nonneg
  refine .trans (by simp [seen, T.pos_θ, sub_eq_add_neg]) (min_eq_left ?_).symm
  grw [abs_sub, seen, abs_rampPairing_le, bound, show |r _| ≤ b' from bound' _ i, ← le_abs_self]

end GaussianFoundations.SlidingFunctions.Cells.Alike
end
end

-- SlidingFunctions/Consequences/Main.lean
section
namespace GaussianFoundations.SlidingFunctions.Consequences
variable [Weights] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : GaussianFoundations.Integers.Theta L} {F : Motives.Frobenii Θ.primes} {Z : Flow}
  (G : Ground Θ F) (E : Extension Θ F Z) [P : HasPackets (G.tower E)]
include P

theorem theorems (int : IntegerTraces) : Theorems :=
  letI 𝒢 := lift (G.tower E)
  ⟨choices, riemannForMotives 𝒢, riemannForSystems 𝒢, squareRootCancellation 𝒢 int, independenceOfL 𝒢, conductorOfProduct 𝒢, (hasFieldsOfMotives G E).oneGroup⟩

theorem fieldOfMotives : FieldOfMotives := ⟨L, ‹_›, ‹_›, ‹_›, Θ, F, G.large, G.appendix, ⟨Z, E, P.theorems⟩, hasFieldsOfMotives G E⟩

theorem hasLFunctions : LFunctions := lFunctions (lift (G.tower E))

end GaussianFoundations.SlidingFunctions.Consequences
end

-- SlidingFunctions/Values/Main.lean
section
namespace GaussianFoundations.SlidingFunctions.Cells
variable {L : Lin} [World L] [Sheaves L] [Places L] [Averaging L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) [HasCurves T]

instance hasValues : Values T where
  norm := norm_eq T
  limit := norm_limit T
  responses := Alike.responses T
  crossing := Crossing.crossing T
  thin := Crossing.thin T
  pairing := Alike.pairing T
  midpoint := Alike.midpoint T

instance hasThick : Thick T := ⟨Crossing.thin_steady T, Value.thick T⟩

end GaussianFoundations.SlidingFunctions.Cells
end

-- SlidingFunctions/Box/FarBands.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (placesOver)
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {a ε h : ℝ}

theorem near_levels (k : ℕ) (p : 0 < a) (C K : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N → C * log n ^ k ≤ N ^ a := by
  filter_upwards [levels (eventually_log_pow k (half_pos p) C), eventually_cast_ge K] with N h big n ten l
  grw [h n ten, l.trans (mul_le_mul_of_nonneg_right big N.cast_nonneg), ← sq, ← rpow_two, ← rpow_mul N.cast_nonneg, mul_div_cancel₀ _ two_ne_zero]

variable [Averaging L] [Values T]

theorem thin_contains (p : 0 < ε) : ∃ K, ∃ e > 0, ∀ᶠ n in atTop, ∀ {N δ}, 10 * N ≤ n → Tight T c B N n δ K e → IsPlain n δ → ∀ i t, ∀ ξ ≥ log n ^ 3,
    ξ + 1 ≤ (N : ℝ) ^ (1 / 20 : ℝ) → ∫ z in unitBand Z ξ, max (1 - pair (T.box c B N n δ t z) (T.natural c M N n δ i z⁻¹)) 0 ≤ ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨K, e, e0, contains⟩ := contains_of_tight T c B one_pos p
  obtain ⟨C, thin⟩ := Values.thin (T := T) 1
  obtain ⟨d, d0, small⟩ := exists_pos_mul_lt p ((8 * B.top) ^ 2 / 2)
  refine ⟨K, e, e0, ?_⟩
  filter_upwards [cube (thin.and ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const p)), T.fine_main c B, far_cube, eventually_gt_atTop 0]
    with n ⟨thin, big⟩ fine cube n0 N δ ten h plain i t ξ far near
  have m := T.marked_main c B h.pos h.slack h.shift.real
  have h0 : 0 < min d (((n ^ 3 : ℕ) : ℝ) ^ C)⁻¹ := by positivity
  have Y := T.bddFlags_avg m (measurable_const (a := t)) measurable_id'
  have ξ0 : 0 ≤ ξ := le_trans (by positivity) far
  refine ((contains h i t ξ (fun k => k.2.not_ge ξ0) (by rwa [abs_of_nonneg ξ0])).pair (η := ε / 3) m (T.bddFlags_natural c h.pos h.slack h.shift.real i)
    (T.norm_natural_le c N n δ i) (T.neutral_natural c N n δ i) h0 (T.norm_box_le c B h.pos h.slack h.shift.real t) ((eventually_good M).mono fun q g => ?_)).trans ?_
  · simpa using (mean_rampDist_le T Y Y (η := 0) (t := t) (by simp) h0 (mul_le_mul_of_nonneg_right (min_le_right ..) (exp_pos _).le) q 1).trans
      (add_le_add ((thin _ _ (fine N h.pos ten δ h.shift.real plain _ le_rfl) t ξ (cube.trans far) q (g.inertia_le_level n) 1).trans (by rwa [pow_one])) le_rfl :
        _ ≤ ε / 3 + _)
  · grw [min_le_left]; linarith

private theorem integral_add_bound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → β → ℝ) (g : α → ℝ) (r : α → β → ℝ) (c : ℝ)
    (bf : BddReal fun x : α × β => f x.1 x.2) (bg : BddReal g)
    (br : BddReal fun x : α × β => r x.1 x.2)
    (p : ∀ z, ∀ᵐ v ∂ν, f z v ≤ g z + r z v + c) :
    (∫ z, ∫ v, f z v ∂ν ∂μ) ≤ (∫ z, g z ∂μ) + (∫ z, ∫ v, r z v ∂ν ∂μ) + c := by
  have bi : BddReal fun z => ∫ v, r z v ∂ν := BddReal.integral (f := r) br
  have eq : (∫ z, g z + (∫ v, r z v ∂ν) + c ∂μ) = (∫ z, g z ∂μ) + (∫ z, ∫ v, r z v ∂ν ∂μ) + c := by
    rw [mean_add (bg.add bi) (.const _), mean_add bg bi, integral_const, probReal_univ, one_smul]
  rw [← eq]
  refine mean_mono (.of_forall fun z => ?_) (BddReal.integral (f := f) bf) ((bg.add bi).add (.const c))
  have hr : BddReal (r z) := bdd_at_left br z
  have h := mean_mono (p z) (bdd_at_left bf z) (((BddReal.const (g z)).add hr).add (.const c))
  rwa [mean_add ((BddReal.const _).add hr) (.const _), mean_add (.const _) hr, integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at h

omit [Values T] in
theorem bdd_response {m y : Z → L.SubspaceFlag} (M : Marked m) (Y : BddFlags y) (h : ℝ) (p : Nat.Primes) (k : ℕ) :
    BddReal fun x : Z × L.Place => max (1 - response x.2 (h * Z.exp x.1 * D.ord p x.2)
      (y (T.θ (p, x.2) ^ k * x.1⁻¹)) (T.avg m 0 x.1)) 0 :=
  ((BddReal.const 1).sub ((Y.comp (((T.measurable_θ.comp ((measurable_prodMk_left (x := p)).comp measurable_snd)).pow_const k).mul measurable_fst.inv)).response
    (T.bddFlags_avg M (measurable_const (a := (0:ℝ))) measurable_fst) measurable_snd
    (((Z.continuous_exp.measurable.comp measurable_fst).const_mul h).mul
      (measurable_ord_comp (D := D) (measurable_const (a := p)) measurable_snd)))).max (.const 0)

set_option maxHeartbeats 800000 in
omit [Values T] in
theorem mean_response_box_bound {m y : Z → L.SubspaceFlag} (M : Marked m) (Y : BddFlags y) (n : ∀ ζ, ‖y ζ‖ ≤ 1) (h0 : 0 < h) (e : 0 < ε) (p : Nat.Primes) (k : ℕ) (ξ) :
    ∫ z in unitBand Z (ξ + k * log p), ∫ v, max (1 - response v (h * Z.exp z * D.ord p v) (y (T.θ (p, v) ^ k * z⁻¹)) (T.avg m 0 z)) 0 ∂placesOver D p ≤
      (∫ z in unitBand Z ξ, max (1 - pair (T.avg m 0 z) (y z⁻¹)) 0) +
        (∫ z in unitBand Z ξ, ∫ v, gap T m (h * exp (k * log p) / (ε * log p)) 0 k z (p, v) ∂placesOver D p) + ε / 2 := by
  have := Integers.log_prime_pos p
  have tr (v) (f : Z → ℝ) := mean_translate f (T.θ (p, v) ^ k) ξ
  simp only [Z.pos_pow, T.pos_θ] at tr
  have bf := bdd_response T M Y h p k
  rw [mean_swap (f := fun z v => max (1 - response v (h * Z.exp z * D.ord p v) (y (T.θ (p, v) ^ k * z⁻¹)) (T.avg m 0 z)) 0) bf]
  conv_lhs => enter [2, v]; rw [← tr v]
  have trm : Measurable fun x : Z × L.Place => (x.1 * T.θ (p, x.2) ^ k, x.2) :=
    (measurable_fst.mul ((T.measurable_θ.comp ((measurable_prodMk_left (x := p)).comp measurable_snd)).pow_const k)).prodMk measurable_snd
  have bh : BddReal fun x : Z × L.Place => max (1 - response x.2 (h * Z.exp (x.1 * T.θ (p,x.2) ^ k) * D.ord p x.2)
      (y x.1⁻¹) (T.avg m 0 (x.1 * T.θ (p,x.2) ^ k))) 0 := by
    simpa only [mul_inv_rev, mul_inv_cancel_left] using bf.comp trm
  simp only [mul_inv_rev, mul_inv_cancel_left]
  rw [← mean_swap (f := fun z v => max (1 - response v (h * Z.exp (z * T.θ (p,v) ^ k) * D.ord p v)
      (y z⁻¹) (T.avg m 0 (z * T.θ (p,v) ^ k))) 0) bh]
  refine integral_add_bound (μ := volume.restrict (unitBand Z ξ)) (ν := placesOver D p)
    (fun z v => max (1 - response v (h * Z.exp (z * T.θ (p,v) ^ k) * D.ord p v) (y z⁻¹) (T.avg m 0 (z * T.θ (p,v) ^ k))) 0)
    (fun z => max (1 - pair (T.avg m 0 z) (y z⁻¹)) 0)
    (fun z v => gap T m (h * exp (k * log p) / (ε * log p)) 0 k z (p,v)) (ε / 2) bh
    (((BddReal.const 1).sub ((T.bddFlags_avg M (measurable_const (a := (0:ℝ))) measurable_id').pair (Y.comp measurable_inv))).max (.const 0))
    (bdd_gap_at T M _ 0 k p) (fun z => (ae_ord_pos D p).mono fun v o => ?_)
  have a0 := thick_pos (ω := (p, v)) o (show 0 < h * exp (k * log p) / (ε * log p) by positivity) (Z.pos z - 0)
  rw [gap, show h * Z.exp (z * T.θ (p, v) ^ k) * D.ord p v = ε * D.thick (h * exp (k * log p) / (ε * log p)) (Z.pos z - 0) (p, v) by
    simp only [Flow.exp, PrimeDivisors.thick, Z.pos_mul, Z.pos_pow, T.pos_θ, exp_add, sub_zero]; field_simp]
  generalize D.thick _ _ (p, v) = a at a0 ⊢; generalize T.avg m 0 (z * _) = Y'
  have x := rampPairing_exchange v Y' (y z⁻¹) a0 e
  have b := le_of_abs_le ((abs_rampPairing_sub_left v a (T.avg m 0 z) Y' (y z⁻¹)).trans (mul_le_of_le_one_right (rampDist_nonneg ..) (n _)))
  have := Flag.norm_nonneg (y z⁻¹); have := rampDist_nonneg v a (T.avg m 0 z) Y'
  grw [n] at x
  exact max_le (by linarith [le_max_left (1 - pair (T.avg m 0 z) (y z⁻¹)) 0, pair_le_rampPairing v a (T.avg m 0 z) (y z⁻¹)]) (by positivity)

variable [Ladder T c M]

set_option maxHeartbeats 850000 in
theorem far_box : ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, ∀ δ, T.IsShift c M δ → IsPlain n δ → ∀ ξ ≥ log n ^ 3, ∀ t,
    ∫ z in unitBand Z ξ, |‖T.box c B N n δ t z‖ ^ 2 - M.s| ≤ C / √N ∧ ∫ z in unitBand Z ξ, (T.box c B N n δ t z).height.toReal / exp (Z.pos z - t) ≤ C / √√N := by
  obtain ⟨C, tight⟩ := tight T c B B.top
  obtain ⟨W, W0, weight⟩ := total_slice T
  have t0 := B.top_pos
  refine ⟨3 * (|C| + 1) + (B.top * (1 + W)) ^ 2, by positivity, ?_⟩
  filter_upwards [tight, levels ((T.fine_cut c B).and <| (T.fine_main c B).and <| (cube (far_energy T)).and <| far_cube.and (eventually_log_ge 4))]
    with N tight big n ten δ s plain ξ far t
  obtain ⟨cut, fine, norm, cube, big⟩ := big n ten
  replace tight := (tight n ten δ s).mono (ε := |C| / √N) (by grw [← le_abs_self])
  have p := tight.pos
  have m := T.marked_main c B p tight.slack s.real
  have N1 : 1 ≤ √N := one_le_sqrt.2 (mod_cast p)
  have Nn : √N ≤ n := sqrt_le_iff.2 ⟨by simp, by norm_cast; nlinarith⟩
  replace norm {m} (f) := (norm (M.level n) m f t ξ (cube.trans far)).trans
    (show _ ≤ 1 / √N by grw [one_div, Nn, ← Nat.le_self_pow (by simp) n]; exact_mod_cast (by omega))
  have Y : BddReal fun z => ‖T.box c B N n δ t z‖ ^ 2 := (T.bddFlags_avg m (measurable_const (a := t)) measurable_id').norm.pow 2
  have one : ∫ z in unitBand Z ξ, |‖T.box c B N n δ t z‖ ^ 2 - M.s| ≤ (|C| + 1) / √N := by
    refine (mean_mono (.of_forall fun z => abs_sub_le (‖T.box c B N n δ t z‖ ^ 2) (energy T (T.main c B N n δ)) M.s)
      (Y.sub (.const (M.s : ℝ))).abs (((Y.sub (.const (energy T (T.main c B N n δ)))).abs).add (.const _))).trans ?_
    rw [mean_add (Y.sub (.const _)).abs (.const _)]
    (simp (disch := fun_prop) only [Box.mean_add, Box.mean_sub, integral_const_mul, integral_mul_const, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul]); grw [norm (fine N p ten δ s.real plain _ le_rfl), tight.abs_le, add_div, add_comm]
  refine ⟨one.trans (by gcongr ?_ / _; linarith [abs_nonneg C, sq_nonneg (B.top * (1 + W))]), ?_⟩
  have x1 := one_le_sqrt.2 N1
  have xx := sq_sqrt (sqrt_nonneg N)
  generalize √√(N : ℝ) = x at x1 xx ⊢
  have k0 : 0 < ⌈x⌉₊ := by positivity
  have m' (i) := m.indicator (measurableSet_slice Z ⌈x⌉₊ i).compl
  have cutb (i) : BddReal fun z => ‖T.avg ((slice Z ⌈x⌉₊ i)ᶜ.indicator (T.main c B N n δ)) t z‖ ^ 2 :=
    (T.bddFlags_avg (m' i) (measurable_const (a := t)) measurable_id').norm.pow 2
  have near {f : Z → ℝ} {a e} (l : ∫ z in unitBand Z ξ, |f z - a| ≤ e) (b : BddReal f) : |(∫ z in unitBand Z ξ, f z) - a| ≤ e := by simpa using (abs_mean_sub b a).trans l
  replace one := abs_le.1 (near one Y)
  have unit {ζ} (h : Z.pos ζ ∈ Ioo 0 (1 / 2)) : Z.pos ζ ∈ Ico 0 1 := ⟨h.1.le, by linarith [h.2]⟩
  have I := (B.confined T.galois).integrable_volume
  have I' (i) := I.indicator (measurableSet_slice Z ⌈x⌉₊ i).compl
  have sum := (integral_congr_ae (.of_forall fun ζ => sum_slice k0 (ζ := ζ) (f := B.strength T.galois) (unit ∘ B.pos_mem))).trans (B.integral_strength T.surjective)
  rw [integral_finsetSum _ fun i _ => I.sub' (I' i)] at sum
  have each (i) : ∫ z in unitBand Z ξ, ‖T.box c B N n δ t z‖ ^ 2 - ‖T.avg ((slice Z ⌈x⌉₊ i)ᶜ.indicator (T.main c B N n δ)) t z‖ ^ 2 + (B.top * (1 + W) / x) ^ 2 ≤
      2 * (∫ ζ, B.strength T.galois ζ - (slice Z ⌈x⌉₊ i)ᶜ.indicator (B.strength T.galois) ζ) + (2 * ((|C| + 1) / √N) + (B.top * (1 + W) / x) ^ 2) := by
    have := m' i
    have a := neg_le_of_abs_le (near (norm (cut N p ten δ s.real plain _ le_rfl (i / ⌈x⌉₊) ((i + 1) / ⌈x⌉₊))) (cutb i))
    have b := tight.lower _ ((B.fits_shifted T.galois s.real p).restrict _ (measurableSet_slice Z ⌈x⌉₊ i).compl) fun _ _ => zero_add _
    rw [Style.marks_restrict, T.marks_shifted, Style.restrict_strength, show (B.shifted T.galois s.real).strength = B.strength T.galois from rfl] at b
    rw [integral_sub I (I' i), B.integral_strength T.surjective, mean_add (Y.sub (cutb i)) (.const _), mean_sub Y (cutb i)]; (simp (disch := fun_prop) only [Box.mean_add, Box.mean_sub, integral_const_mul, integral_mul_const, integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul]); linarith [one.2, add_div |C| 1 √N]
  have H := T.bddReal_height_avg m t
  have J (i) : BddReal fun z => ‖T.box c B N n δ t z‖ ^ 2 - ‖T.avg ((slice Z ⌈x⌉₊ i)ᶜ.indicator (T.main c B N n δ)) t z‖ ^ 2 + (B.top * (1 + W) / x) ^ 2 := by
    exact (Y.sub (cutb i)).add (.const _)
  have := setIntegral_mono_on (μ := volume) (s := unitBand Z ξ) ((Y.add H).integrable.const_mul 2) (integrable_finsetSum (.range ⌈x⌉₊) fun i _ => (J i).integrable)
    (band_measurableSet ..) fun z o => height_le_cuts T m k0 (fun _ h => unit (of_not_not (mt Tower.main_eq_zero h))) t z fun i => by
      have : exp (-Z.pos z / 4) ≤ x⁻¹ := by
        rw [← le_log_iff_exp_le (by positivity), log_inv]
        have : log x ≤ log n := by gcongr; nlinarith
        nlinarith [o.1, mul_self_nonneg (log n), pow_le_pow_right₀ (show 1 ≤ log n by linarith) (show 2 ≤ 3 by simp)]
      grw [weight fun ζ => (T.norm_main_le c B N n δ ζ).trans (B.strength_le ..), this, ← Nat.le_ceil x]; exact le_of_eq (by ring)
  rw [integral_const_mul, mean_add Y H, integral_finsetSum _ fun i _ => (J i).integrable] at this
  replace := this.trans (Finset.sum_le_sum fun i _ => each i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  grw [Nat.ceil_le_two_mul (show 2⁻¹ ≤ x by linarith)] at this
  refine le_trans (b := (|C| + 1) / √N + x * (2 * ((|C| + 1) / √N) + (B.top * (1 + W) / x) ^ 2)) (by linarith [one.1]) ?_
  rw [← xx]; field_simp; linarith [mul_le_mul_of_nonneg_left x1 (show 0 ≤ |C| + 1 by positivity)]

theorem far_gap (K : ℝ) (h0 : 0 < h) (e : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n ≥ 10 * N, n ≤ K * N → ∀ δ, T.IsShift c M δ → IsPlain n δ → ∀ t, ∀ ξ ≥ log n ^ 3,
    ∀ p : Nat.Primes, M.Good p → ∀ k, ∫ z in unitBand Z ξ, ∫ v, gap T (T.main c B N n δ) h t k z (p, v) ∂placesOver D p ≤ ε := by
  obtain ⟨C, C0, box⟩ := far_box T c B
  obtain ⟨A, thin⟩ := Values.thin (T := T) 1
  have two := log_pos one_lt_two
  let b := (3 * A + 1) / log 2 + 1
  filter_upwards [box, eventually_gt_atTop 0, near_levels 2 (a := 1 / 2 * (1 / 2)) (by simp) (C * (12 * b / ε) ^ 2) K, levels <| (cube (thin.and
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (half_pos e)))).and <| (T.fine_main c B).and <| far_cube.and <|
    (eventually_log_ge 1).and (eventually_cast_ge h)] with N box N0 near big n ten l δ s plain t ξ far p g k
  obtain ⟨⟨thin, small⟩, fine, cube, big, hn⟩ := big n ten
  replace fine := fine N N0 ten δ s.real plain _ le_rfl
  have m := fine.1.marked
  have n0 : 0 < n := by omega
  let q := ⌈(3 * A + 1) / log 2 * log n⌉₊
  have x : C / √√N ≤ (ε / (12 * b * log n)) ^ 2 := by
    have := near n ten l
    rw [rpow_mul N.cast_nonneg, ← sqrt_eq_rpow, ← sqrt_eq_rpow] at this
    have b0 : 0 < b := by positivity
    grw [div_le_iff₀ (by positivity), ← this]; exact le_of_eq (by field_simp)
  refine (mean_rampDist_le T (Y := T.box c B N n δ t) (Y' := T.box c B N n δ (t - q * log 2)) (T.bddFlags_avg m (measurable_const (a := t)) measurable_id') (T.bddFlags_avg m (measurable_const (a := t - q * log 2)) measurable_id') (η := ε / 4) (fun ξ' o => ?_) h0
    (h' := (((n ^ 3 : ℕ) : ℝ) ^ A)⁻¹) (t' := t - q * log 2) ?_ p k).trans ?_
  · replace box := box n ten δ s plain ξ' (far.le.trans o)
    refine (mean_unit_le T m (by positivity) (fun t => (box t).1.trans (le_trans ?_ x)) (fun t => (box t).2.trans x) t q).trans ?_
    · gcongr; exact sqrt_le_iff.2 ⟨by simp, by norm_cast; nlinarith⟩
    · have : q ≤ b * log n := (Nat.ceil_lt_add_one (by positivity)).le.trans (by simp only [b]; linarith)
      have b0 : 0 < b := by positivity
      grw [this]; field_simp; norm_num
  · have : (n : ℝ) ^ (3 * A + 1) ≤ exp (q * log 2) := by
      rw [← log_le_iff_le_exp (by positivity), log_pow, ← div_le_iff₀ two]; exact le_trans (by simp [div_mul_eq_mul_div]) (Nat.le_ceil _)
    grw [neg_sub, sub_eq_add_neg, exp_add, ← this, hn, Nat.cast_pow, ← pow_mul, pow_succ]; field_simp; rfl
  · grw [thin _ _ fine _ ξ (cube.trans far) p (g.inertia_le_level n) k, pow_one, small]; linarith

end GaussianFoundations.SlidingFunctions.Box
end
end

