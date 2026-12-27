import Conjectures.Cuts.Refute00d052e310529964f4462881.Wave

noncomputable section
open MeasureTheory Set HalfLog
open scoped Real ENNReal
namespace Mesh
namespace Signs

/- Distance from a half-integer. The nearest half-integer is obtained
   from the integer part, and its square misses every integer by at least 1/4. -/
private lemma square_gap {x : ℝ} {m : ℕ} (hx : x^2 = (m:ℝ)) (k : ℕ) :
    (1:ℝ)/4 ≤ |x^2 - ((k:ℝ)+1/2)^2| := by
  rw [hx]
  rcases le_or_gt m (k^2+k) with h | h
  · have hm : (m:ℝ) ≤ (k:ℝ)^2+k := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs ((m:ℝ) - ((k:ℝ)+1/2)^2))
  · have hm : (k:ℝ)^2+k+1 ≤ m := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact le_trans (by linarith) (le_abs_self ((m:ℝ) - ((k:ℝ)+1/2)^2))

lemma sine_gap {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    2*t ≤ Real.sin (π*t) := by
  have hp := Real.pi_pos
  have h := Real.mul_le_sin (by positivity : 0 ≤ π*t)
    (by nlinarith [mul_le_mul_of_nonneg_left hu hp.le])
  rwa [show 2/π*(π*t) = 2*t by field_simp] at h

private lemma cosine_gap {x : ℝ} (hx : 0 ≤ x) :
    2*|x - ((⌊x⌋₊:ℝ)+1/2)| ≤ |Real.cos (π*x)| := by
  let k := ⌊x⌋₊
  let y := x - ((k:ℝ)+1/2)
  have h₁ : (k:ℝ) ≤ x := Nat.floor_le hx
  have h₂ : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have hy : |y| ≤ 1/2 := by
    unfold y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : π*x = π*y + π/2 + (k:ℝ)*π := by unfold y; ring
  rw [he, Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, one_mul, abs_neg]
  change 2*|y| ≤ |Real.sin (π*y)|
  refine (sine_gap (abs_nonneg y) hy).trans ?_
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    exact le_abs_self _
  · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]
    exact neg_le_abs _

lemma second_frequency {n : ℕ} (hn : 1 ≤ n) :
    1/(32 * Real.sqrt n) ≤ |Real.cos (2*π*b*Real.sqrt n)| := by
  let x := Real.sqrt 13 * Real.sqrt n
  let s := (⌊x⌋₊:ℝ)+1/2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ x := by unfold x; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hr : 1 ≤ Real.sqrt n := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)), Real.sqrt_nonneg (n:ℝ)]
  have h₁ : x ≤ 4 * Real.sqrt n := by
    have h : Real.sqrt 13 ≤ 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
    exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  have h₂ : x+s ≤ 16 * Real.sqrt n := by
    unfold s
    linarith [Nat.floor_le hx]
  have h₃ : x^2 = ((13*n:ℕ):ℝ) := by
    unfold x
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have h₄ : (1:ℝ)/4 ≤ |x-s| * (16 * Real.sqrt n) := by
    calc
      _ ≤ |x^2 - s^2| := square_gap h₃ _
      _ = |x-s| * (x+s) := by
        rw [show x^2 - s^2 = (x-s)*(x+s) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hs)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
  rw [show 2*π*b*Real.sqrt n = π*x by unfold x b; ring]
  refine le_trans ?_ (cosine_gap hx)
  change 1/(32 * Real.sqrt n) ≤ 2*|x-s|
  rw [div_le_iff₀ (by positivity)]
  linarith

end Signs
end Mesh

end

noncomputable section
open MeasureTheory Set HalfLog
open scoped Real ENNReal
namespace Mesh
namespace Signs

/- Exclude one short parameter interval per positive integer.
   The radii telescope, so no evaluation of a zeta value is needed. -/
private def budget (i : ℕ) : ℝ := 1 / Real.sqrt ((i:ℝ)+1) / 1000

private def radius (i : ℕ) : ℝ := budget i - budget (i+1)

private lemma budget_nonneg (i : ℕ) : 0 ≤ budget i := by unfold budget; positivity

private lemma radius_nonneg (i : ℕ) : 0 ≤ radius i := by
  unfold radius budget
  apply sub_nonneg.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (by push_cast; linarith))

private lemma radius_sum (N : ℕ) :
    ∑ i ∈ Finset.range N, 2 * radius i = 2 * (budget 0 - budget N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, radius]
    ring

private lemma outside (c : ℕ → ℝ) :
    ∃ κ : ℝ, 1/100 ≤ κ ∧ κ ≤ 1/50 ∧ ∀ i : ℕ, radius i ≤ |κ-c i| := by
  let U (i : ℕ) := Ioo (c i - radius i) (c i + radius i)
  have hU (i : ℕ) : volume (U i) = ENNReal.ofReal (2 * radius i) := by
    unfold U
    rw [Real.volume_Ioo, show c i + radius i - (c i - radius i) = 2 * radius i by ring]
  have hvol : volume (⋃ i : ℕ, U i) ≤ ENNReal.ofReal (2 * budget 0) := by
    refine (measure_iUnion_le U).trans ?_
    simp_rw [hU]
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (radius_nonneg i)), radius_sum]
    exact ENNReal.ofReal_le_ofReal (by linarith [budget_nonneg N])
  have hnot : ¬ Icc (1/100:ℝ) (1/50) ⊆ ⋃ i : ℕ, U i := by
    intro h
    have hle := (measure_mono h).trans hvol
    rw [Real.volume_Icc] at hle
    exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1/50-1/100)).mpr
      (by norm_num [budget] : 2 * budget 0 < 1/50-1/100)).not_ge hle
  obtain ⟨κ, hκ, hκ'⟩ := Set.not_subset.mp hnot
  refine ⟨κ, hκ.1, hκ.2, fun i => le_of_not_gt fun h => hκ' ?_⟩
  apply mem_iUnion.mpr
  have h' := abs_lt.mp h
  exact ⟨i, by change c i - radius i < κ ∧ κ < c i + radius i; constructor <;> linarith⟩

private lemma reciprocal_gap {u v : ℝ} (hu : 1 ≤ u) (hv : 0 < v)
    (hs : v^2 = u^2 + 1) :
    1 / (1000000 * (u^2)^2) ≤ (1/u/1000 - 1/v/1000) * (1/(32*u)) := by
  have hp : 0 < u := by linarith
  have hle : v ≤ 2*u := by nlinarith
  have he : 1/u/1000 - 1/v/1000 = 1/(1000*u*v*(v+u)) := by
    field_simp
    nlinarith
  rw [he, one_div_mul_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 1000*u*(2*u)*(2*u+u)*(32*u) := by gcongr
    _ = 192000 * (u^2)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

private lemma radius_bound (i : ℕ) :
    1 / (1000000 * ((i+1:ℕ):ℝ)^2) ≤
      radius i * (1 / (32 * Real.sqrt ((i+1:ℕ):ℝ))) := by
  have hu : 1 ≤ Real.sqrt ((i:ℝ)+1) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (i:ℝ)+1), Real.sqrt_nonneg ((i:ℝ)+1)]
  have hs : Real.sqrt (((i+1:ℕ):ℝ)+1)^2 = Real.sqrt ((i:ℝ)+1)^2 + 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have h := reciprocal_gap hu (by positivity) hs
  rw [Real.sq_sqrt (by positivity)] at h
  simpa only [radius, budget, Nat.cast_add, Nat.cast_one] using h

theorem parameter :
    ∃ κ : ℝ, 1/100 ≤ κ ∧ κ ≤ 1/50 ∧ ∀ n : ℕ, 1 ≤ n →
      1 / (1000000 * (n:ℝ)^2) ≤ |carrier κ (Real.sqrt n)| := by
  let A (i : ℕ) := Real.cos (2*π*a*Real.sqrt ((i+1:ℕ):ℝ))
  let B (i : ℕ) := Real.cos (2*π*b*Real.sqrt ((i+1:ℕ):ℝ))
  obtain ⟨κ, hlo, hhi, hk⟩ := outside (fun i => -A i / B i)
  refine ⟨κ, hlo, hhi, ?_⟩
  rintro (_ | i) hn
  · omega
  · have hb : 1/(32 * Real.sqrt ((i+1:ℕ):ℝ)) ≤ |B i| := second_frequency hn
    have hne : B i ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hb)
    change _ ≤ |A i + κ * B i|
    rw [show A i + κ*B i = (κ - -A i / B i)*B i by field_simp; ring, abs_mul]
    exact (radius_bound i).trans
      (mul_le_mul (hk i) hb (by positivity) (abs_nonneg _))

end Signs
end Mesh

end

noncomputable section
open MeasureTheory Set HalfLog
open scoped Real ENNReal
namespace Mesh
namespace Signs

/- Quantitative transversality of the two-frequency carrier. -/
private lemma first_range : 6 ≤ 2*π*a ∧ 2*π*a ≤ 12 := by
  have h : 2 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 3 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),
      Real.sqrt_nonneg 5]
  rw [show 2*π*a = π*Real.sqrt 5 by unfold a; ring]
  constructor
  · nlinarith [Real.pi_gt_three]
  · nlinarith [Real.pi_lt_four]

private lemma secondary {κ : ℝ} (hk : 1/100 ≤ κ) (hu : κ ≤ 1/50) (x : ℝ) :
    |2*π*b*κ*Real.sin (2*π*b*x)| ≤ 1/2 := by
  have hp : 0 ≤ κ := by linarith
  have hb : b ≤ 2 := by
    unfold b
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  have hb' : 0 ≤ b := by unfold b; positivity
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*π*b*κ)]
  calc
    _ ≤ 2*4*2*(1/50:ℝ)*1 := by
      gcongr
      · exact Real.pi_lt_four.le
      · exact Real.abs_sin_le_one _
    _ ≤ _ := by norm_num

lemma slope_upper {κ : ℝ} (hk : 1/100 ≤ κ) (hu : κ ≤ 1/50) (x : ℝ) :
    |slopeH κ x| ≤ 13 := by
  have h := first_range
  have hmain : |-2*π*a*Real.sin (2*π*a*x)| ≤ 12 := by
    rw [show -2*π*a = -(2*π*a) by ring, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2*π*a)]
    exact (mul_le_of_le_one_right (by linarith) (Real.abs_sin_le_one _)).trans h.2
  unfold slopeH
  exact (abs_sub _ _).trans (by linarith [secondary hk hu x])

lemma slope_lower {κ x : ℝ} (hk : 1/100 ≤ κ) (hu : κ ≤ 1/50)
    (hx : |carrier κ x| ≤ 1/2) : 4 ≤ |slopeH κ x| := by
  have hp : 0 ≤ κ := by linarith
  have hc : |κ*Real.cos (2*π*b*x)| ≤ 1/50 := by
    rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_of_le_one_right hp (Real.abs_cos_le_one _)).trans hu
  have hv : |Real.cos (2*π*a*x)| ≤ 3/5 := by
    unfold carrier at hx
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hx, abs_le.mp hc])
  have hs : 4/5 ≤ |Real.sin (2*π*a*x)| := by
    have he := Real.sin_sq_add_cos_sq (2*π*a*x)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at hsq
    nlinarith [sq_abs (Real.sin (2*π*a*x)), abs_nonneg (Real.sin (2*π*a*x))]
  have hm : 6*(4/5:ℝ) ≤ |-2*π*a*Real.sin (2*π*a*x)| := by
    rw [show -2*π*a = -(2*π*a) by ring, abs_mul, abs_neg,
      abs_of_nonneg (by linarith [first_range.1] : 0 ≤ 2*π*a)]
    exact mul_le_mul first_range.1 hs (by norm_num) (by linarith [first_range.1])
  have he : -2*π*a*Real.sin (2*π*a*x) =
      slopeH κ x + 2*π*b*κ*Real.sin (2*π*b*x) := by unfold slopeH; ring
  rw [he] at hm
  linarith [hm.trans (abs_add_le _ _), secondary hk hu x]

private lemma carrier_deriv (κ x : ℝ) :
    HasDerivAt (carrier κ) (slopeH κ x) x := by
  have h (c : ℝ) := ((hasDerivAt_id' x).const_mul (2*π*c)).cos
  convert (h a).add ((h b).const_mul κ) using 1
  · rfl
  · unfold slopeH
    ring

lemma carrier_diff {κ : ℝ} (hk : 1/100 ≤ κ) (hu : κ ≤ 1/50) (x y : ℝ) :
    |carrier κ x - carrier κ y| ≤ 13 * |x-y| := by
  have hd : ∀ t ∈ (univ : Set ℝ), DifferentiableAt ℝ (carrier κ) t :=
    fun t _ => (carrier_deriv κ t).differentiableAt
  have hb : ∀ t ∈ (univ : Set ℝ), ‖deriv (carrier κ) t‖ ≤ 13 := by
    intro t _
    rw [(carrier_deriv κ t).deriv, Real.norm_eq_abs]
    exact slope_upper hk hu t
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    hd hb convex_univ (mem_univ y) (mem_univ x)

end Signs
end Mesh

end

noncomputable section
open MeasureTheory Set HalfLog
open scoped Real ENNReal
namespace Mesh
namespace Signs

/- Only strict signs are needed from the normalized samples.
   The positive normalizing function need not be continuous. -/
def changes (ε : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ s t : ℝ, |s| ≤ ε ∧ |t| ≤ ε ∧ R s * R t < 0

lemma opposite {ε q y : ℝ} {R : ℝ → ℝ} (hq : 0 < q) (he : q ≤ ε)
    (hp : |R q - y| < |y|) (hm : |R (-q) - -y| < |y|) : changes ε R := by
  refine ⟨q, -q, by rwa [abs_of_pos hq], by rwa [abs_neg, abs_of_pos hq], ?_⟩
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hp hm
    exact mul_neg_of_pos_of_neg (by linarith [abs_lt.mp hp]) (by linarith [abs_lt.mp hm])
  · rw [abs_of_nonpos h] at hp hm
    exact mul_neg_of_neg_of_pos (by linarith [abs_lt.mp hp]) (by linarith [abs_lt.mp hm])

lemma middle {ε J : ℝ} {R : ℝ → ℝ} (he : 0 < ε)
    (h₀ : R 0 * J < 0) (hs : 0 < (R ε + R (-ε)) * J) :
    changes ε R := by
  have hh : ∃ t : ℝ, |t| ≤ ε ∧ 0 < R t * J := by
    by_cases h : 0 < R ε * J
    · exact ⟨ε, (abs_of_pos he).le, h⟩
    · exact ⟨-ε, by rw [abs_neg, abs_of_pos he], by linarith⟩
  obtain ⟨t, ht, hp⟩ := hh
  refine ⟨0, t, by simpa using he.le, ht, ?_⟩
  have h := mul_neg_of_neg_of_pos h₀ hp
  rw [show R 0 * J * (R t * J) = R 0 * R t * J^2 by ring] at h
  exact lt_of_not_ge (fun h' => (mul_nonneg h' (sq_nonneg J)).not_gt h)

end Signs
end Mesh

end
