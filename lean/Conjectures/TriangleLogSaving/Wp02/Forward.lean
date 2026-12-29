import Conjectures.TriangleLogSaving.Wp02.ZRow
import Conjectures.TriangleLogSaving.Wp02.Change
import Conjectures.TriangleLogSaving.Wp02.Single
import Conjectures.TriangleLogSaving.Wp02.Grid
import Conjectures.TriangleLogSaving.Wp02.Geo

noncomputable section
namespace WLo
open Real Finset

private theorem rowDistance (m r : ℕ) :
    |log (Y (m-r)) - log (Y m)| ≤ (r:ℝ)+1 ∧
    |log (2*Y (m-r)) - log (Y m)| ≤ (r:ℝ)+1 := by
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h1 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ha : ((m-r:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m r
  have hb : (m:ℝ) ≤ ((m-r:ℕ):ℝ) + r := by exact_mod_cast (by omega : m ≤ m-r+r)
  rw [Real.log_mul (by norm_num) (ypos _).ne']
  simp only [Y, Real.log_pow, abs_le]
  have hc := mul_le_mul_of_nonneg_right ha h2
  have hd := mul_le_mul_of_nonneg_right hb h2
  have he := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r)
  constructor <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r]

private theorem rowMix {C : ℝ} (hC : 1 ≤ C)
    (hw : ∀ (X x : ℝ) (r : ℕ) (v : ℕ → ℕ),
      16 ≤ X → 1 ≤ x → |log x - log X| ≤ (r:ℝ)+1 →
      Wk (log X) ((J X).filter fun j => r ≤ j)
        (fun j => ZUpper.budget x (Y (j-r)) (v j)) (C*((r:ℝ)+1)^4))
    (m : ℕ) (hm : 16 ≤ Y m) :
    Wk (log (Y m)) (J (Y m))
      (fun j => ∑ r ∈ range (j+1), (1/2:ℝ)^r * bd m j r) (geoC 4 * (8*C)) := by
  have hL := log_nonneg (by linarith : 1 ≤ Y m)
  have hC0 : 0 < C := by linarith
  have hh (r : ℕ) :
      Wk (log (Y m)) ((J (Y m)).filter fun j => r ∈ range (j+1))
        (fun j => bd m j r) (8*C*((r:ℝ)+1)^4) := by
    let v (j : ℕ) := 2*(m-r)-(j-r)
    have h1 := hw (Y m) (Y (m-r)) r v hm (ypos1 _) (rowDistance m r).1
    have h2 := hw (Y m) (2*Y (m-r)) r v hm
      (by linarith [ypos1 (m-r)]) (rowDistance m r).2
    have hs := h1.add h2 hL (by positivity)
    rw [show 4*(C*((r:ℝ)+1)^4 + C*((r:ℝ)+1)^4) = 8*C*((r:ℝ)+1)^4 by ring] at hs
    simp only [mem_range, Nat.lt_succ_iff]
    exact hs
  have ha := mix (s:=J (Y m)) (K:=8*C) 4 hL (by positivity)
    (fun j => range (j+1)) (fun r j => bd m j r) hh
  refine ha.mono ?_
  intro j _
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1/2:ℝ) ≤ 3/4) r) ?_
  have hx := ypos (m-r)
  exact add_nonneg (ZUpper.budget_pos hx (ypos (j-r)) _)
    (ZUpper.budget_pos (by positivity) (ypos (j-r)) _)

theorem forward (hrh : RiemannHypothesis) (h : ZBound) : ABound := by
  obtain ⟨C,hC,hw⟩ := zrow hrh (toZ.mp h)
  obtain ⟨G,hG,hg⟩ := gridBound hrh
  obtain ⟨S,hS,hs⟩ := singleDecay
  obtain ⟨B,hB,hb⟩ := logWeak
  let K := 4*(4*(B+S)+geoC 4*(8*C))
  have hk : 0 ≤ K := by
    have : 0 ≤ geoC 4 := zero_le_one.trans (geo_one _)
    have : 0 ≤ C := zero_le_one.trans hC
    have : 0 ≤ B+S := by linarith
    unfold K
    positivity
  refine toA.mpr ⟨max 1 ((max 1 G)^2*K),le_max_left _ _,?_⟩
  intro m hm
  have hX := y16 hm
  have hL := one_log hX
  have h0 : 0 ≤ log (Y m) := zero_le_one.trans hL
  have hw1 := (hb _ hX).add (hs _ hX) h0 (by linarith)
  have hw2 := hw1.add (rowMix hC hw m hX) h0 (show 0 ≤ 4*(B+S)+geoC 4*(8*C) by
    unfold K at hk
    linarith)
  have hw3 := hw2.scale h0 hk (le_max_left 1 G)
  refine (hw3.enlarge h0 (le_max_right 1 _)).mono ?_
  intro j hj
  have hjm : j ≤ m := ((pow_lt_pow_iff_right₀
    (by norm_num : (1:ℝ) < 2)).mp (mem_lt hX hj)).le
  refine (hg m hm j hjm).trans ?_
  have hn : 0 ≤ ∑ r ∈ range (j+1), (1/2:ℝ)^r * bd m j r := by
    apply sum_nonneg
    intro r _
    have hx := ypos (m-r)
    exact mul_nonneg (by positivity) (add_nonneg (ZUpper.budget_pos hx (ypos (j-r)) _)
      (ZUpper.budget_pos (by positivity) (ypos (j-r)) _))
  have := ypos j
  exact mul_le_mul (le_max_right _ _) (add_le_add (add_le_add hL le_rfl) le_rfl)
    (by positivity) (zero_le_one.trans (le_max_left _ _))

end WLo
