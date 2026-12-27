import Conjectures.Cuts.Refute00d052e310529964f4462881.Signs.Carrier
import Conjectures.Cuts.Refute00d052e310529964f4462881.Wave

noncomputable section
open MeasureTheory Set HalfLog
open scoped Real ENNReal
namespace Mesh
namespace Signs

/- In the flat part, sample at displacements ±1/X^4. -/
private lemma move {X t : ℝ} (hx : 0 < X) (ht : |t| ≤ X^2) :
    |Real.sqrt (X^2+t) - X| ≤ |t|/X := by
  have hsq := Real.sq_sqrt (show 0 ≤ X^2+t by linarith [neg_le_abs t])
  rw [le_div_iff₀ hx]
  calc
    _ ≤ |Real.sqrt (X^2+t) - X| * (Real.sqrt (X^2+t) + X) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (X^2+t)]) (abs_nonneg _)
    _ = _ := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (X^2+t) + X),
        ← abs_mul, show (Real.sqrt (X^2+t)-X)*(Real.sqrt (X^2+t)+X) = t by linarith]

private lemma near_error {X s : ℝ} (hx : 1000000000 ≤ X)
    (hs : 2*(1/X^4) ≤ s) :
    1/X^12 + 13*((1/X^4)/X)*s < (1/(1000000 * X^4))*s := by
  have hp : 0 < X := by linarith
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h₁ : 1/X^12 < (1/(2000000 * X^4))*s := by
    have hpow : 1000000 < X^4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) (by linarith : 100 ≤ X) 4
      linarith
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ 1/(2000000 * X^4)))
    field_simp
    linarith
  have h₂ : 13*((1/X^4)/X) < 1/(2000000 * X^4) := by
    field_simp
    linarith
  have he : (1/(1000000 * X^4))*s = 2*((1/(2000000 * X^4))*s) := by ring
  rw [he]
  linarith only [h₁, mul_lt_mul_of_pos_right h₂ hsp]

lemma near_changes {κ ε X : ℝ} {R : ℝ → ℝ}
    (hk : 1/100 ≤ κ) (hu : κ ≤ 1/50) (he : ε < 1/16)
    (hx : 1000000000 ≤ X) (hq : 1/X^4 ≤ ε)
    (hsep : 1/(1000000 * X^4) ≤ |carrier κ X|) (hg : nearGrid κ ε X R) :
    changes ε R := by
  let q := 1/X^4
  have hp : 0 < X := by linarith
  have hqp : 0 < q := by unfold q; positivity
  have hs : 2*q ≤ Real.sin (π*q) := sine_gap hqp.le (by unfold q; linarith)
  have hsp : 0 < Real.sin (π*q) := by linarith
  have htest (t : ℝ) (ht : |t| = q) (hsin : |Real.sin (π*t)| = Real.sin (π*q)) :
      |R t - carrier κ X * Real.sin (π*t)| < |carrier κ X * Real.sin (π*q)| := by
    have hmove := move hp (show |t| ≤ X^2 by rw [ht]; unfold q; nlinarith)
    rw [ht] at hmove
    have hc := (carrier_diff hk hu (Real.sqrt (X^2+t)) X).trans
      (mul_le_mul_of_nonneg_left hmove (by norm_num))
    let z := carrier κ (Real.sqrt (X^2+t))
    calc
      _ ≤ |R t - z * Real.sin (π*t)| +
          |z * Real.sin (π*t) - carrier κ X * Real.sin (π*t)| :=
        abs_sub_le _ _ _
      _ ≤ 1/X^12 + 13*(q/X)*Real.sin (π*q) := by
        apply add_le_add (hg t (ht.le.trans hq))
        rw [← sub_mul, abs_mul, hsin]
        exact mul_le_mul_of_nonneg_right hc hsp.le
      _ < 1/(1000000 * X^4)*Real.sin (π*q) := near_error hx hs
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos hsp]
        exact mul_le_mul_of_nonneg_right hsep hsp.le
  apply opposite hqp hq (htest q (abs_of_pos hqp) (abs_of_pos hsp))
  have hm := htest (-q) (by rw [abs_neg, abs_of_pos hqp])
    (by rw [mul_neg, Real.sin_neg, abs_neg, abs_of_pos hsp])
  rwa [mul_neg, Real.sin_neg, mul_neg] at hm

end Signs
end Mesh

end

noncomputable section
open MeasureTheory Set HalfLog
open scoped Real ENNReal
namespace Mesh
namespace Signs

/- At the two endpoints the affine term contributes the same signed bias.
   In the small-carrier case their sum detects its sign. -/
private lemma outer {ε s X Y J : ℝ} (he : 0 < ε) (hu : ε < 1/16)
    (hs : 2*ε ≤ s) (hx : 0 < X) (hJ : |J| ≤ 13) (hY : 100/X ≤ |Y|) :
    ε^2/1000 * (|Y| + 1/X) + |J*ε/(2*X)*s| < |Y*s| := by
  have hp : 0 < s := by linarith
  have hYp : 0 < |Y| := lt_of_lt_of_le (by positivity) hY
  have hd : ε^2/1000 ≤ s/8 := by nlinarith
  have h₁ : ε^2/1000 * (|Y| + 1/X) ≤ s/8 * (2*|Y|) := by
    have h : 1/X ≤ 100/X := by gcongr; norm_num
    exact mul_le_mul hd (by linarith) (by positivity) (by positivity)
  have h₂ : |J*ε/(2*X)| ≤ |Y|/4 := by
    rw [abs_div, abs_mul, abs_of_pos he, abs_of_pos (by positivity : 0 < 2*X)]
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hx] at hY
    nlinarith [mul_le_mul_of_nonneg_right hJ he.le]
  rw [abs_mul, abs_mul Y, abs_of_pos hp]
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hp.le, mul_pos hYp hp]

private lemma inner {ε s X Y J : ℝ} (he : 0 < ε) (hs : 2*ε ≤ s)
    (hx : 0 < X) (hJ : 4 ≤ |J|) (hY : |Y| ≤ 100/X) :
    ε^2/1000 * (|Y| + 1/X) < |J*ε/(2*X)*s| := by
  have hp : 0 < s := by linarith
  rw [abs_mul, abs_div, abs_mul, abs_of_pos he, abs_of_pos hp,
    abs_of_pos (by positivity : 0 < 2*X)]
  calc
    _ ≤ ε^2/1000 * (100/X + 1/X) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hY _) (by positivity)
    _ < 4*ε/(2*X)*(2*ε) := by field_simp; norm_num
    _ ≤ _ := by gcongr

private lemma outer_changes {ε E y z : ℝ} {R : ℝ → ℝ} (he : 0 < ε)
    (hp : |R ε - (y+z)| ≤ E) (hm : |R (-ε) - (-y+z)| ≤ E)
    (h : E + |z| < |y|) : changes ε R := by
  apply opposite he le_rfl (y := y)
  · have hb := abs_le.mp hp
    exact abs_lt.mpr (by constructor <;> linarith [le_abs_self z, neg_le_abs z])
  · have hb := abs_le.mp hm
    exact abs_lt.mpr (by constructor <;> linarith [le_abs_self z, neg_le_abs z])

private lemma inner_changes {ε E y z J : ℝ} {R : ℝ → ℝ} (he : 0 < ε)
    (hp : |R ε - (y+z)| ≤ E) (hm : |R (-ε) - (-y+z)| ≤ E)
    (h : E < |z|) (hz : 0 < z * J) (h₀ : R 0 * J < 0) : changes ε R := by
  apply middle he h₀
  have h₁ := abs_le.mp hp
  have h₂ := abs_le.mp hm
  rcases mul_pos_iff.mp hz with ⟨hz', hj⟩ | ⟨hz', hj⟩
  · rw [abs_of_pos hz'] at h
    exact mul_pos (by linarith) hj
  · rw [abs_of_neg hz'] at h
    exact mul_pos_of_neg_of_neg (by linarith) hj

lemma tail_changes {κ ε X : ℝ} {R : ℝ → ℝ}
    (hk : 1/100 ≤ κ) (hu : κ ≤ 1/50) (he : 0 < ε) (he' : ε < 1/16)
    (hx : 1000000000 ≤ X) (hg : tailGrid κ ε X (ε^2/1000) R) :
    changes ε R := by
  obtain ⟨h, hh, ht, h₀⟩ := hg
  let Y := carrier κ X + h
  let J := slopeH κ X
  let s := Real.sin (π*ε)
  let E := ε^2/1000 * (|Y| + 1/X)
  have hx' : 0 < X := by linarith
  have hs : 2*ε ≤ s := sine_gap he.le (by linarith)
  have hsp : 0 < s := by linarith
  have hp : |R ε - (Y*s + J*ε/(2*X)*s)| ≤ E := by
    rw [← add_mul]
    exact ht ε (abs_of_pos he)
  have hm : |R (-ε) - (-(Y*s) + J*ε/(2*X)*s)| ≤ E := by
    have hm := ht (-ε) (by rw [abs_neg, abs_of_pos he])
    rw [mul_neg π, Real.sin_neg] at hm
    rwa [show -(Y*s) + J*ε/(2*X)*s = (Y + J*(-ε)/(2*X)) * -s by ring]
  rcases le_total (100/X) |Y| with hY | hY
  · exact outer_changes he hp hm (outer he he' hs hx' (slope_upper hk hu X) hY)
  · have hsmall : |carrier κ X| ≤ 1/2 := by
      have hu' : 100/X ≤ 1/4 := (div_le_iff₀ hx').mpr (by linarith)
      unfold Y at hY
      refine abs_le.mpr ?_
      constructor <;> nlinarith [abs_le.mp hY, abs_le.mp hh]
    have hJ : 4 ≤ |J| := slope_lower hk hu hsmall
    have hz : 0 < J*ε/(2*X)*s*J := by
      have hj : J ≠ 0 := abs_pos.mp (by linarith)
      rw [show J*ε/(2*X)*s*J = J^2*ε/(2*X)*s by ring]
      positivity
    exact inner_changes he hp hm (inner he hs hx' hJ hY) hz (h₀ hY)

end Signs
end Mesh

end

noncomputable section
open MeasureTheory Set HalfLog
open scoped Real ENNReal
namespace Mesh
namespace Signs

/- Use continuity only for the numerator of the reading. -/
private lemma zero_between {F : ℝ → ℝ} {ε s t : ℝ}
    (hc : ContinuousOn F (Icc (-ε) ε))
    (hs : |s| ≤ ε) (ht : |t| ≤ ε) (hm : F s * F t < 0) :
    ∃ v : ℝ, |v| ≤ ε ∧ F v = 0 := by
  have hs' : s ∈ Icc (-ε) ε := abs_le.mp hs
  have ht' : t ∈ Icc (-ε) ε := abs_le.mp ht
  have hit {x y : ℝ} (hx : x ∈ Icc (-ε) ε) (hy : y ∈ Icc (-ε) ε)
      (hx' : F x < 0) (hy' : 0 < F y) :
      ∃ v : ℝ, |v| ≤ ε ∧ F v = 0 := by
    rcases le_total x y with hxy | hyx
    · have hsub := Icc_subset_Icc hx.1 hy.2
      obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hxy (hc.mono hsub)
        (show (0:ℝ) ∈ Icc (F x) (F y) from ⟨hx'.le, hy'.le⟩)
      exact ⟨v, abs_le.mpr (hsub hv), hv'⟩
    · have hsub := Icc_subset_Icc hy.1 hx.2
      obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc' hyx (hc.mono hsub)
        (show (0:ℝ) ∈ Icc (F x) (F y) from ⟨hx'.le, hy'.le⟩)
      exact ⟨v, abs_le.mpr (hsub hv), hv'⟩
  rcases mul_neg_iff.mp hm with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact hit ht' hs' hn hp
  · exact hit hs' ht' hn hp

lemma reading_zero {f A : ℝ → ℝ} {ε : ℝ} {n : ℕ}
    (hf : ker f) (ha : ∀ x, 0 < A x) (hn : 1 ≤ n) (he : ε < 1/16)
    (h : changes ε (reading f A n)) :
    f ≠ 0 ∧ ∃ t : ℝ, |t| ≤ ε ∧ f (Real.log (n+t)/2) = 0 := by
  obtain ⟨s, t, hs, ht, hst⟩ := h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let F (v : ℝ) := f (Real.log (n+v)/2)
  let d (v : ℝ) := Real.exp ((Real.log (n+v)/2)/2) * A (Real.sqrt (n+v))
  have hd (v : ℝ) : 0 < d v := mul_pos (Real.exp_pos _) (ha _)
  have hmul : ((-1:ℝ)^n)^2 * (F s * F t) < 0 := by
    have hm : ((-1:ℝ)^n * F s / d s) * ((-1:ℝ)^n * F t / d t) < 0 := hst
    rw [div_mul_div_comm, div_lt_iff₀ (mul_pos (hd s) (hd t)), zero_mul] at hm
    rwa [show ((-1:ℝ)^n)^2 * (F s * F t) =
      ((-1:ℝ)^n * F s) * ((-1:ℝ)^n * F t) by ring]
  have hneg : F s * F t < 0 :=
    lt_of_not_ge (fun h' => (mul_nonneg (sq_nonneg _) h').not_gt hmul)
  have hc : ContinuousOn F (Icc (-ε) ε) := by
    have hc' : Continuous f := (hf.2.1.1 0).continuous
    apply hc'.comp_continuousOn
    apply ContinuousOn.div_const
    apply ContinuousOn.log (by fun_prop)
    intro v hv
    linarith [hv.1]
  refine ⟨?_, zero_between hc hs ht hneg⟩
  intro hzero
  simp [F, hzero] at hneg

end Signs
end Mesh

end

noncomputable section
open MeasureTheory Set HalfLog
open scoped Real ENNReal
namespace Mesh
namespace Signs

/- A uniform absolute error in the squared coordinate gives the required
   relative error in half-logarithmic spacing, including at the first gap. -/
private lemma log_upper {x y z η : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hη : 0 < η) (hs : z ≤ 4*x) (hd : y-x ≤ η/4) :
    Real.log y - Real.log x ≤ η/z := by
  rw [← Real.log_div hy.ne' hx.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans ?_
  rw [show y/x-1 = (y-x)/x by field_simp]
  rw [div_le_div_iff₀ hx hz]
  linarith only [mul_le_mul_of_nonneg_right hd hz.le,
    mul_le_mul_of_nonneg_left hs hη.le]

private lemma log_lower {x : ℝ} (hx : 0 < x) :
    1/(x+1) ≤ Real.log (x+1) - Real.log x := by
  have hp : 0 < x+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at h
  have he : x/(x+1)-1 = -(1/(x+1)) := by field_simp; ring
  linarith

lemma node_dist {η : ℝ} (hp : 0 < η) (hu : η < 1/4)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ η/4) :
    |Real.log (n+t)/2 - node n| ≤ η * (node (n+1) - node n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := abs_le.mp ht
  have h₁ : 0 < (n:ℝ) := by linarith
  have h₂ : 0 < (n:ℝ)+t := by linarith
  have h₃ : 0 < (n:ℝ)+1 := by linarith
  have hplus := log_upper h₁ h₂ h₃ hp (by linarith) (by linarith)
  have hminus := log_upper h₂ h₁ h₃ hp (by linarith) (by linarith)
  have hl := mul_le_mul_of_nonneg_left (log_lower h₁) hp.le
  rw [mul_one_div] at hl
  unfold node
  rw [Nat.cast_add, Nat.cast_one]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma threshold {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ n : ℕ, L < n →
      1000000000 ≤ Real.sqrt n ∧ 1/(Real.sqrt n)^4 ≤ ε := by
  let M := 1000000000 + 1/ε
  obtain ⟨L, hL⟩ := exists_nat_gt (M^2)
  have hp : 0 < M := by unfold M; positivity
  have hL' : 0 < L := by exact_mod_cast (show 0 < (L:ℝ) by linarith [sq_nonneg M])
  refine ⟨L, hL', ?_⟩
  intro n hn
  have hn' : (L:ℝ) < n := by exact_mod_cast hn
  have hs : M ≤ Real.sqrt n := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)), Real.sqrt_nonneg (n:ℝ)]
  unfold M at hs
  have hmin : 1000000000 ≤ Real.sqrt n := by linarith [one_div_pos.mpr he]
  have hpow : Real.sqrt n ≤ (Real.sqrt n)^4 := by
    exact le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨hmin, ?_⟩
  have hr : 0 < Real.sqrt n := by linarith
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ he).mp (by linarith)

end Signs
end Mesh

end

noncomputable section
open MeasureTheory Set HalfLog
open scoped Real ENNReal
namespace Mesh
namespace Signs

private lemma grid_choice {κ ε : ℝ} {N : ℕ} {f A : ℝ → ℝ}
    (hk : 1/100 ≤ κ) (hu : κ ≤ 1/50)
    (hb : ∀ n : ℕ, 1 ≤ n → 1/(1000000 * (n:ℝ)^2) ≤ |carrier κ (Real.sqrt n)|)
    (he : 0 < ε) (he' : ε < 1/16)
    (hN : ∀ n : ℕ, N < n → 1000000000 ≤ Real.sqrt n ∧ 1/(Real.sqrt n)^4 ≤ ε)
    (hf : ker f) (hg : Grids κ ε (ε^2/1000) N f A) :
    ∀ n : ℕ, N < n → f ≠ 0 ∧ ∃ t : ℝ, |t| ≤ ε ∧ f (Real.log (n+t)/2) = 0 := by
  intro n hn
  have hn' : 1 ≤ n := by omega
  obtain ⟨hx, hq⟩ := hN n hn
  apply reading_zero (A := A) hf hg.1 hn' he'
  rcases hg.2.2 n hn with hnear | htail
  · have heq : (Real.sqrt n)^4 = (n:ℝ)^2 := by
      rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    refine near_changes hk hu he' hx hq ?_ hnear
    rw [heq]
    exact hb n hn'
  · exact tail_changes hk hu he he' hx htail

lemma sequence_of_survival {κ : ℝ} (hk : 1/100 ≤ κ) (hu : κ ≤ 1/50)
    (hb : ∀ n : ℕ, 1 ≤ n → 1/(1000000 * (n:ℝ)^2) ≤ |carrier κ (Real.sqrt n)|)
    (hs : survives κ) : perturbed := by
  intro η hη hη'
  have he : 0 < η/4 := by positivity
  have he' : η/4 < 1/16 := by linarith
  obtain ⟨L, hL, hlarge⟩ := threshold he
  obtain ⟨N, f, A, hN, hf, hg⟩ := hs (η/4) he he' ((η/4)^2/1000) (by positivity) L
  have hr := grid_choice hk hu hb he he' (fun n hn => hlarge n (hN.trans_lt hn)) hf hg
  have hnz := (hr (N+1) (Nat.lt_succ_self N)).1
  have choice : ∀ n : ℕ, ∃ x : ℝ, (n = 1 → x = 0) ∧
      (2 ≤ n → |x - node n| ≤ η*(node (n+1) - node n)) ∧
      (1 ≤ n → f x = 0) := by
    intro n
    by_cases hn : N < n
    · obtain ⟨t, ht, hz⟩ := (hr n hn).2
      exact ⟨Real.log (n+t)/2, fun h => False.elim (by omega),
        fun _ => node_dist hη hη' (show 1 ≤ n by omega) ht, fun _ => hz⟩
    · refine ⟨node n, ?_, ?_, fun hn' => hg.2.1 n hn' (le_of_not_gt hn)⟩
      · rintro rfl
        simp [node]
      · intro hn'
        have h := node_dist hη hη' (show 1 ≤ n by omega) (t := 0) (by simpa using he.le)
        simpa only [add_zero, node] using h
  choose u h₁ h₂ h₃ using choice
  exact ⟨u, f, h₁ 1 rfl, h₂, hf, h₃, hnz⟩

end Signs

theorem signs (h : ∀ κ : ℝ, 1/100 ≤ κ → κ ≤ 1/50 → survives κ) : perturbed := by
  obtain ⟨κ, hk, hu, hb⟩ := Signs.parameter
  exact Signs.sequence_of_survival hk hu hb (h κ hk hu)

end Mesh

end
