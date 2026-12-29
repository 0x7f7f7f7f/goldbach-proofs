import Conjectures.TriangleLogSaving.Wp02.Clip
import Conjectures.TriangleLogSaving.Wp02.Crude
noncomputable section
namespace WLo
open Real MeasureTheory
open scoped Classical

def stack (m j : ℕ) : ℝ :=
   1 + ∑ l ∈ Finset.range (m+4-min j m),
     (3/4:ℝ)^l * A (m+4) (min j m+l+1)

theorem stack_nn (m j : ℕ) : 0 ≤ stack m j := by
  apply add_nonneg zero_le_one
  refine Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) ?_)
  unfold A
  dsimp
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private theorem stack_step (hrh : RiemannHypothesis)
    (hw : ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, 4 ≤ m →
      Wk (log (Y m)) (J (Y m)) (A m) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (m i l : ℕ),
      16 ≤ X → 1 ≤ log X → |log (Y (m+4))-log X| ≤ (i:ℝ)+5 →
      (∀ j ∈ J X, j ≤ m+i) →
      Wk (log X) ((J X).filter fun j => l ∈ Finset.range (m+4-min j m))
        (fun j => A (m+4) (min j m+l+1)) (C*((i:ℝ)+1)^4*((l:ℝ)+1)^4) := by
  obtain ⟨K,hK,hf⟩ := hw
  obtain ⟨B,hB,hb⟩ := aCrude hrh
  obtain ⟨C,hC,hc⟩ := clipped
  let T := max B K
  have hT : 1 ≤ T := hB.trans (le_max_left _ _)
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  refine ⟨C * T * 5^4,by positivity,?_⟩
  intro X m i l hx hL he hj
  let a := 5*((i:ℝ)+1)*((l:ℝ)+1)
  have ha : i+5 ≤ a := by
    unfold a
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) l)]
  have hal : (l:ℝ)+1 ≤ a := by
    unfold a
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) l)]
  have hx' := ypos1 (m+4)
  have hw' := (hf (m+4) (by omega)).enlarge (log_nonneg hx') (show K ≤ T from le_max_right _ _)
  rw [show C*T*5^4*((i:ℝ)+1)^4*((l:ℝ)+1)^4 = C*T*a^4 by unfold a; ring]
  apply hc _ _ _ _ _ _ m i l hx hL hx' (by linarith) hT (he.trans ha) hal
    (by linarith) (fun j h => hj j (Finset.mem_filter.mp h).1) (Finset.filter_subset _ _) _ hw'
  intro j h
  have hl := Finset.mem_range.mp (Finset.mem_filter.mp h).2
  refine (hb (m+4) (by omega) (min j m+l+1) (by omega)).trans ?_
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (log_nonneg hx')
    (by linarith [(abs_le.mp he).2]) _) (sq_nonneg _) ht.le

theorem stackBound (hrh : RiemannHypothesis)
    (hw : ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, 4 ≤ m →
      Wk (log (Y m)) (J (Y m)) (A m) K)
    (hb : ∃ K : ℝ, 1 ≤ K ∧ ∀ X : ℝ, 16 ≤ X → Wk (log X) (J X) (fun _ => log X) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (m i : ℕ),
      16 ≤ X → 1 ≤ log X → |log (Y (m+4))-log X| ≤ (i:ℝ)+5 →
      (∀ j ∈ J X, j ≤ m+i) →
      Wk (log X) (J X) (stack m) (C*((i:ℝ)+1)^4) := by
  obtain ⟨K,hK,h1⟩ := hb
  obtain ⟨C,hC,hc⟩ := stack_step hrh hw
  have hD : 0 < geoC 4 := zero_lt_one.trans_le (geo_one 4)
  have hk : 0 < K := by linarith
  refine ⟨4*(K + geoC 4 * C),by positivity,?_⟩
  intro X m i hx hL he hj
  have hL' := zero_le_one.trans hL
  have h := mix 4 hL' (show 0 ≤ C*((i:ℝ)+1)^4 by positivity)
    (fun j => Finset.range (m+4-min j m)) (fun l j => A (m+4) (min j m+l+1))
    (fun l => hc X m i l hx hL he hj)
  have hw1 := (h1 X hx).mono (g:=fun _ => (1:ℝ)) (fun _ _ => hL)
  refine (hw1.add h hL' (by positivity)).enlarge hL' ?_
  have hh := one_le_pow₀ (n := 4) (show 1 ≤ (i:ℝ)+1 by simp)
  linarith [mul_le_mul_of_nonneg_left hh hk.le]

end WLo
