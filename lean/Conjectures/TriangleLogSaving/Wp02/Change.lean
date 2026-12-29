import Conjectures.TriangleLogSaving.Wp02.Weak

/- Uses the finite zero expansion of D02aV2 and D02dV2 (kamyururi and community). -/
noncomputable section
namespace WLo
open Real Finset
open scoped Classical

theorem log_y (m : ℕ) : Real.log (Y m) = (m:ℝ) * Real.log 2 := by
  exact log_pow _ _

theorem y16 {m : ℕ} (hm : 4 ≤ m) : 16 ≤ Y m := by
  exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_right₀ (by norm_num) hm)

theorem one_log {X : ℝ} (hx : 16 ≤ X) : 1 ≤ Real.log X := by
  have h := log_le_log (by norm_num : (0:ℝ) < 16) hx
  rw [show (16:ℝ) = 2^4 by norm_num, log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

theorem cut_mem {X : ℝ} (hx : 16 ≤ X) (j : ℕ) : j ∈ J X ↔ cut X j := by
  have hX := one_log hx
  refine ⟨fun hj => (mem_filter.mp hj).2, fun hj => ?_⟩
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hj⟩
  change (j:ℝ) ≤ log X / log 2
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hj.2.le

theorem mem_lt {X : ℝ} (hx : 16 ≤ X) {j : ℕ} (hj : j ∈ J X) : Y j < X := by
  rw [← log_lt_log_iff (ypos j) (by linarith : 0 < X), log_y]
  exact ((cut_mem hx j).mp hj).2

private theorem ch_card {X : ℝ} (hx : 16 ≤ X) : ((J X).card:ℝ) ≤ 3 * log X := by
  have hL := one_log hx
  have h0 : 0 < log 2 := log_pos (by norm_num)
  have h1 : 0 < log X := by linarith
  have hf : (⌊logb 2 X⌋₊:ℝ) ≤ log X / log 2 :=
    Nat.floor_le (div_nonneg h1.le h0.le)
  have hh : log X / log 2 ≤ 2 * log X := by
    rw [div_le_iff₀ h0]
    nlinarith [log_two_gt_d9]
  have h := card_le_card (filter_subset (cut X) (range (⌊logb 2 X⌋₊ + 1)))
  rw [card_range] at h
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast
  linarith

private theorem ch_small {X t : ℝ} (hx : 16 ≤ X) (ht : 0 < t) (ht' : t ≤ log X)
    (f : ℕ → ℝ) : count (J X) f t ≤ 3 * D (log X) t := by
  have hp : 0 < log X := ht.trans_le ht'
  have hh : log X ≤ log X ^ 3 / t ^ 2 := by
    rw [le_div_iff₀ (by positivity), pow_succ (log X) 2, mul_comm (log X)]
    gcongr
  have hd : log X ≤ D (log X) t := hh.trans (le_add_of_nonneg_right (by positivity))
  exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    ((ch_card hx).trans (by gcongr))

theorem logWeak : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 16 ≤ X → Wk (Real.log X) (J X) (fun _ => Real.log X) C := by
  refine ⟨3, by norm_num, ?_⟩
  intro X hx t ht
  by_cases h : t < log X
  · exact ch_small hx ht h.le _
  · simp only [count, h, filter_false, card_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Dnn (by linarith [one_log hx]) ht)

private theorem ch_DB {X u : ℝ} (hx : 16 ≤ X) (hu : 1 ≤ u) :
    D (log X) (u*log X) = B X u := by
  have hL : 0 < log X := by linarith [one_log hx]
  have hu' : 0 < u := by linarith
  unfold D B
  rw [sqrt_mul hu'.le, sqrt_div hL.le]
  congr 1
  · field_simp
  · have h := sq_sqrt hL.le
    field_simp
    nlinarith

private theorem ch_large {X C : ℝ} (hx : 16 ≤ X) (f : ℕ → ℝ)
    (h : ∀ u : ℝ, 1 ≤ u → count (J X) f (u*log X) ≤ C * B X u) :
    Wk (log X) (J X) f (max 3 C) := by
  intro t ht
  have hL : 0 < log X := by linarith [one_log hx]
  have hd := Dnn hL.le ht
  rcases le_total t (log X) with h'|h'
  · exact (ch_small hx ht h' f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
  · have hu := (one_le_div hL).mpr h'
    have hh := h _ hu
    rw [← ch_DB hx hu, div_mul_cancel₀ _ hL.ne'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)

private theorem ch_full (X : ℝ) (Γ : Finset ℝ) :
    complete Γ X ↔ ZUpper.full (Set.Ioc 0 X) Γ := by
  simp only [complete, ZUpper.full, Set.mem_Ioc, and_assoc]
  rfl

private theorem ch_P {X : ℝ} {Γ : Finset ℝ} (hx : 16 ≤ X) (hc : complete Γ X)
    {j : ℕ} (hj : j ∈ J X) :
    P X j = F (Γ.filter fun y => y ≤ (2:ℝ)^j) (log X) / (2:ℝ)^j := by
  have hf : ZUpper.full (Set.Ioc 0 (Y j)) (Γ.filter fun y => y ≤ (2:ℝ)^j) := by
    intro y
    change y ∈ Γ.filter (fun y => y ≤ Y j) ↔ _
    rw [mem_filter, (ch_full X Γ).mp hc y, Set.mem_Ioc, Set.mem_Ioc]
    exact ⟨fun ⟨⟨⟨h1,_⟩,h2⟩,h3⟩ => ⟨⟨h1,h3⟩,h2⟩,
      fun ⟨⟨h1,h3⟩,h2⟩ => ⟨⟨⟨h1,h3.trans (mem_lt hx hj).le⟩,h2⟩,h3⟩⟩
  unfold P F
  rw [ZUpper.F_eq _ _ _ hf]
  apply congrArg (fun v : ℝ => v / Y j)
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  change (↑(mult y * mult z) : ℝ) * 4 / (4 + (y-z)^2) * cos ((y-z) * log X) = _
  rw [Nat.cast_mul, mul_comm (y-z) (log X), mul_div_assoc]

private theorem ch_Z {X : ℝ} {Γ : Finset ℝ} (hx : 16 ≤ X) (hc : complete Γ X)
    (u : ℝ) : count (J X) (P X) (u*log X) =
      (((J X).filter fun j : ℕ => u*log X <
        F (Γ.filter fun y => y ≤ (2:ℝ)^j) (log X) / (2:ℝ)^j).card:ℝ) := by
  unfold count
  congr 2
  apply filter_congr
  intro j hj
  rw [ch_P hx hc hj]

theorem toZ : ZBound ↔ ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 16 ≤ X → Wk (Real.log X) (J X) (P X) C := by
  constructor
  · rintro ⟨C,_,h⟩
    refine ⟨max 3 C, le_max_of_le_left (by norm_num), ?_⟩
    intro X hx
    obtain ⟨Γ,hc,hb⟩ := h X hx
    apply ch_large hx
    intro u hu
    rw [ch_Z hx hc]
    exact hb u hu
  · rintro ⟨C,hC,h⟩
    refine ⟨C,by linarith,?_⟩
    intro X hx
    obtain ⟨Γ,hf⟩ := ZUpper.full_exists X
    have hc := (ch_full X Γ).mpr hf
    refine ⟨Γ,hc,?_⟩
    intro u hu
    rw [← ch_Z hx hc, ← ch_DB hx hu]
    exact h X hx _ (mul_pos (by linarith) (by linarith [one_log hx]))

private theorem ch_A {m : ℕ} (hm : 4 ≤ m) (u : ℝ) :
    count (J (Y m)) (A m) (u*log (Y m)) =
      (((range m).filter fun j : ℕ => cut (Y m) j ∧ u*log (Y m) < A m j).card:ℝ) := by
  unfold count
  congr 2
  ext j
  simp only [mem_filter, mem_range, cut_mem (y16 hm)]
  refine ⟨fun h => ⟨?_,h⟩, fun h => h.2⟩
  have he := h.1.2
  rw [log_y] at he
  exact_mod_cast (lt_of_mul_lt_mul_right he (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))

theorem toA : ABound ↔ ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 4 ≤ m → Wk (Real.log (Y m)) (J (Y m)) (A m) C := by
  constructor
  · rintro ⟨C,_,h⟩
    refine ⟨max 3 C, le_max_of_le_left (by norm_num), ?_⟩
    intro m hm
    apply ch_large (y16 hm)
    intro u hu
    rw [ch_A hm]
    exact h m hm u hu
  · rintro ⟨C,hC,h⟩
    refine ⟨C,by linarith,?_⟩
    intro m hm u hu
    have hL := one_log (y16 hm)
    have hh := h m hm (u*log (Y m)) (mul_pos (by linarith) (by linarith))
    rw [ch_A hm, ch_DB (y16 hm) hu] at hh
    exact hh

end WLo
