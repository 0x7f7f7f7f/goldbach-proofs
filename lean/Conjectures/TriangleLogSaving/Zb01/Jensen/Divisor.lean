import Conjectures.TriangleLogSaving.Zb01.Jensen.Window

noncomputable section
open Real Metric MeromorphicOn
open scoped Classical ENat

namespace ZeroWindow.Jensen

private def term (F : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℝ :=
  (divisor F (closedBall (1 / 2) T) z : ℝ) * log (T / ‖1 / 2 - z‖)

private lemma term_nonneg {F : ℂ → ℂ} {T : ℝ}
    (ha : AnalyticOnNhd ℂ F (closedBall (1 / 2) T)) (z : ℂ) :
    0 ≤ term F T z := by
  unfold term
  by_cases hz : z ∈ closedBall (1 / 2 : ℂ) T
  · have hd : 0 ≤ divisor F (closedBall (1 / 2) T) z := ha.divisor_nonneg z
    apply mul_nonneg (by exact_mod_cast hd)
    by_cases he : (1 / 2 : ℂ) = z
    · simp [he]
    rw [mem_closedBall, dist_eq_norm'] at hz
    exact log_nonneg ((one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr he))).mpr hz)
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz, Int.cast_zero, zero_mul]

/-- Discard any zeros outside the prescribed finite collection. Boundary
zeros have weight zero, so no change of the radius is needed. -/
private lemma finite_jensen {F : ℂ → ℂ} {T : ℝ} (ht : 0 < T)
    (ha : AnalyticOnNhd ℂ F (closedBall (1 / 2) T)) (hF : F (1 / 2) = 1) (V : Finset ℂ) :
    (∑ z ∈ V, term F T z) ≤ circleAverage (fun z => log ‖F z‖) (1 / 2) T := by
  have ha' : AnalyticOnNhd ℂ F (closedBall (1 / 2) |T|) := by rwa [abs_of_pos ht]
  have hj := ha'.circleAverage_log_norm (by rw [hF]; exact one_ne_zero)
  rw [abs_of_pos ht, hF, norm_one, log_one, add_zero] at hj
  have hs := (divisor F (closedBall (1 / 2) T)).finiteSupport (isCompact_closedBall ..)
  let U := V ∪ hs.toFinset
  have hsub : Function.support (term F T) ⊆ U := by
    intro z hz
    apply Finset.mem_union_right
    apply hs.mem_toFinset.mpr
    intro he
    exact hz (by simp [term, he])
  calc
    _ ≤ ∑ z ∈ U, term F T z :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun z _ _ => term_nonneg ha z)
    _ = ∑ᶠ z, term F T z := (finsum_eq_sum_of_support_subset _ hsub).symm
    _ = _ := by simpa only [term, div_eq_mul_inv] using hj.symm

private lemma ordinate_le {F : ℂ → ℂ} {T y : ℝ} {z : ℂ} (ht : 0 < T)
    (ha : AnalyticOnNhd ℂ F (closedBall (1 / 2) T)) (hF : F (1 / 2) = 1)
    (hy : 0 < y) (hyT : y ≤ T) (hz : ‖1 / 2 - z‖ = y)
    (ho : (mu y : ℕ∞) ≤ analyticOrderAt F z) :
    (mu y : ℝ) * log (T / y) ≤ term F T z := by
  have hmem : z ∈ closedBall (1 / 2 : ℂ) T := by rwa [mem_closedBall, dist_eq_norm', hz]
  have hc : (1 / 2 : ℂ) ∈ closedBall (1 / 2) T := mem_closedBall_self ht.le
  have htop : analyticOrderAt F z ≠ ⊤ := by
    apply ha.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall _ _).isPreconnected hc hmem
    rw [(ha _ hc).analyticOrderAt_eq_zero.mpr (by rw [hF]; exact one_ne_zero)]
    simp
  have hd : divisor F (closedBall (1 / 2) T) z = (analyticOrderNatAt F z : ℤ) := by
    rw [ha.divisor_apply hmem, ← Nat.cast_analyticOrderNatAt htop]
    simp
  rw [← Nat.cast_analyticOrderNatAt htop] at ho
  have hm : mu y ≤ analyticOrderNatAt F z := by exact_mod_cast ho
  rw [term, hz, hd]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (log_nonneg ((one_le_div hy).mpr hyT))

private lemma rho_distance (y : ℝ) : ‖1 / 2 - rho y‖ = |y| := by
  rw [rho, norm_sub_rev, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

private lemma rho_injective : Function.Injective rho := by
  intro y t h
  simpa [rho] using congrArg Complex.im h

/-- Each positive ordinate contributes once on each side of the center. -/
theorem mean_lower {f : ℝ → ℝ} {S : Finset ℝ} {A T w : ℝ} (hd : Data S A T)
    (ht : 0 < T) (hf : win f w) (hk : ∀ y ∈ S, kill f y) :
    2 * (∑ y ∈ S, (mu y : ℝ) * log (T / y)) ≤
      circleAverage (fun z => log ‖ZetaWindow.trans f z‖) (1 / 2) T := by
  let F := ZetaWindow.trans f
  have ha : AnalyticOnNhd ℂ F (closedBall (1 / 2) T) := fun z _ => (entire hf).analyticAt z
  have hF : F (1 / 2) = 1 := mass_one hf
  let negRho (y : ℝ) := rho (-y)
  have hinj : Function.Injective negRho := fun _ _ h => neg_injective (rho_injective h)
  have hdis : Disjoint (S.image rho) (S.image negRho) := by
    rw [Finset.disjoint_left]
    intro z hz hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨t, ht', he⟩ := Finset.mem_image.mp hu
    have he' : -t = y := rho_injective he
    linarith [((hd.spec y).mp hy).1.1, ((hd.spec t).mp ht').1.1]
  refine le_trans ?_ (finite_jensen ht ha hF (S.image rho ∪ S.image negRho))
  rw [two_mul, Finset.sum_union hdis, Finset.sum_image rho_injective.injOn,
    Finset.sum_image hinj.injOn]
  apply add_le_add
  · refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hh, hyT⟩ := (hd.spec y).mp hy
    exact ordinate_le ht ha hF hh.1 hyT (by rw [rho_distance, abs_of_pos hh.1])
      (two_orders hf (hk y hy)).1
  · refine Finset.sum_le_sum fun y hy => ?_
    obtain ⟨hh, hyT⟩ := (hd.spec y).mp hy
    have hdist : ‖1 / 2 - rho (-y)‖ = y := by
      rw [rho_distance, abs_neg, abs_of_pos hh.1]
    exact ordinate_le ht ha hF hh.1 hyT hdist (two_orders hf (hk y hy)).2

end ZeroWindow.Jensen
