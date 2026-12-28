import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchSharesScore5
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesEngine6

section FileSharesTails

/-! Rational majorants for residual simplices with two, three or four
ordered coordinates. The first integral is logarithmic. -/
namespace AdjacentPair.Shares.Projection
open Finset Filter MeasureTheory
open AdjacentPair.Shares.Cone
open scoped Classical Topology
noncomputable section

def quot (x : ℝ) := (1 + 8/(x+2) + 1/(x+1))/6

def gap (x : ℝ) := x * quot x - Real.log (x+1)

theorem gap_deriv (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt gap (x^4 / (6 * (x+1)^2 * (x+2)^2)) x := by
  have h₁ : x + 1 ≠ 0 := by positivity
  have h₂ : x + 2 ≠ 0 := by positivity
  have a := hasDerivAt_id' x
  have b := a.add_const 1
  have c := a.add_const 2
  have d := ((hasDerivAt_const x (1:ℝ)).add
    ((hasDerivAt_const x (8:ℝ)).div c h₂)).add ((hasDerivAt_const x (1:ℝ)).div b h₁)
  convert (a.mul (d.div_const 6)).sub (b.log h₁) using 1
  <;> first | rfl | simp only [Pi.add_apply,Pi.div_apply]; field_simp; ring

theorem log_bound (x : ℝ) (hx : 0 ≤ x) : Real.log (x+1) ≤ x * quot x := by
  have hm : MonotoneOn gap (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t ht => (gap_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (gap_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h : 0 ≤ t := interior_subset ht
      rw [(gap_deriv t h).deriv]
      positivity
  have h : gap 0 ≤ gap x := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa [gap] using h

theorem tails_one (r : ℝ) (y : Fin 1 → ℝ) :
    y ∈ tails 1 r ↔ y 0 ∈ Set.Ioo (1/9) (r/2) := by
  have h₀ : finish r y 0 = y 0 := rfl
  have h₁ : finish r y 1 = r-y 0 := by
    change finish r y (Fin.last 1) = _
    simp only [finish,Fin.snoc_last,Fin.sum_univ_one]
  constructor
  · rintro ⟨hs,h⟩
    have h' := hs (show (0:Fin 2) < 1 by decide)
    rw [h₀,h₁] at h'
    exact ⟨h 0,by linarith⟩
  · rintro ⟨hx,hy⟩
    have hs : StrictMono (finish r y) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      rw [h₀,h₁]
      linarith
    exact ⟨hs,fun i => hx.trans_le (h₀.ge.trans (hs.monotone (Fin.zero_le i)))⟩

theorem tail_one {r : ℝ} (hr : 2/9 < r) :
    r * tailWeight 1 r = Real.log (9*r-1) := by
  have h : 1/9 < r/2 := by linarith
  let f (x : ℝ) := x⁻¹ + (r-x)⁻¹
  have h₁ : r * tailWeight 1 r = ∫ x in Set.Ioo (1/9) (r/2), f x := by
    rw [tailWeight,← integral_indicator (tails_meas _ _),← integral_const_mul,
      ← integral_indicator measurableSet_Ioo,← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp']
    apply integral_congr_ae
    filter_upwards with y
    change _ = (Set.Ioo (1/9) (r/2)).indicator f (y 0)
    by_cases hy : y 0 ∈ Set.Ioo (1/9) (r/2)
    · rw [Set.indicator_of_mem ((tails_one r y).mpr hy),Set.indicator_of_mem hy]
      have hp : 0 < y 0 := by linarith [hy.1]
      have hq : 0 < r - y 0 := by linarith [hy.2]
      have he : finish r y 1 = r-y 0 := by
        change finish r y (Fin.last 1) = _
        simp only [finish,Fin.snoc_last,Fin.sum_univ_one]
      rw [Fin.prod_univ_two,he,show finish r y 0 = y 0 by rfl]
      unfold f
      field_simp
      ring
    · rw [Set.indicator_of_notMem (mt (tails_one r y).mp hy),Set.indicator_of_notMem hy,mul_zero]
  rw [h₁,setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le h.le]
  have h₂ : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (1/9) (r/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h.le]
    exact continuousOn_id.inv₀ (fun t ht => ne_of_gt (by change 0 < t;linarith [ht.1]))
  have h₃ : IntervalIntegrable (fun t : ℝ => (r-t)⁻¹) volume (1/9) (r/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h.le]
    exact (continuousOn_const.sub continuousOn_id).inv₀
      (fun t ht => ne_of_gt (by change 0 < r-t;linarith [ht.2]))
  have hr' : 0 < r := by linarith
  unfold f
  rw [intervalIntegral.integral_add h₂ h₃,intervalIntegral.integral_comp_sub_left (fun t => t⁻¹) r,
    integral_inv_of_pos (by norm_num) (by positivity),integral_inv_of_pos (by linarith) (by linarith),
    ← Real.log_mul (by positivity) (div_ne_zero (by linarith) (by linarith))]
  congr 1
  field_simp
  ring

variable {n : ℕ} {r : ℝ}

theorem tail_min {y : Fin n → ℝ} (hy : y ∈ tails n r) : ((n:ℝ)+1)/9 < r := by
  have h := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => hy.2 i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_finish] at h
  push_cast at h
  linarith

theorem tail_null (h : r ≤ ((n:ℝ)+1)/9) : tailWeight n r = 0 := by
  have ha : tails n r = ∅ := Set.eq_empty_of_forall_notMem fun _ hy =>
    (not_lt.mpr h) (tail_min hy)
  simp [tailWeight,ha]

theorem prod_denom (y : Fin (n+1) → ℝ) (hy : ∀ i, 1/9 < y i) :
    (1/9:ℝ)^n * ((∑ i, y i) - n/9) ≤ ∏ i, y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (y ∘ Fin.castSucc) (fun i => hy _)
    have hs := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
      (fun i _ => hy (Fin.castSucc i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    push_cast at hs
    rw [Fin.sum_univ_castSucc,Fin.prod_univ_castSucc,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by linarith [hy (Fin.last (n+1))]))
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr (hy (Fin.last (n+1))))]

theorem all_small {y : Fin n → ℝ} (hy : y ∈ tails n r) (i : Fin n) :
    y i ∈ Set.Icc 0 r := by
  have hm (i) : 0 ≤ finish r y i := (by norm_num : (0:ℝ) ≤ 1/9).trans (hy.2 _).le
  have h := single_le_sum (s := univ) (f := finish r y) (fun i _ => hm i) (mem_univ i.castSucc)
  rw [sum_finish,finish,Fin.snoc_castSucc] at h
  exact ⟨by simpa only [finish,Fin.snoc_castSucc] using hm i.castSucc,h⟩

theorem finite_tails (n r) : volume (tails n r) ≠ ⊤ := by
  have h : tails n r ⊆ Set.Icc 0 (fun _ => r) :=
    fun _ hy => ⟨fun i => (all_small hy i).1,fun i => (all_small hy i).2⟩
  exact ne_of_lt ((measure_mono h).trans_lt isCompact_Icc.measure_lt_top)

theorem weight_volume (h : ((n:ℝ)+1)/9 < r) :
    tailWeight n r ≤ (∫ _ in tails n r, (1:ℝ)) / ((1/9)^n * (r-n/9)) := by
  have hp : 0 < (1/9:ℝ)^n * (r-n/9) := mul_pos (by positivity) (by linarith)
  by_cases hf : IntegrableOn (fun y => (1:ℝ) / ∏ i, finish r y i) (tails n r)
  swap
  · rw [tailWeight,integral_undef hf]
    exact div_nonneg (integral_nonneg fun _ => by norm_num) hp.le
  rw [← integral_div]
  refine setIntegral_mono_on hf (integrableOn_const (finite_tails _ _)) (tails_meas _ _) ?_
  intro y hy
  have he := prod_denom (finish r y) hy.2
  rw [sum_finish] at he
  exact div_le_div_of_nonneg_left zero_le_one hp he

theorem tails_two (r : ℝ) (y : Fin 2 → ℝ) :
    y ∈ tails 2 r ↔ y 0 ∈ Set.Ioo (1/9) (r/3) ∧ y 1 ∈ Set.Ioo (y 0) ((r-y 0)/2) := by
  have h₀ : finish r y 0 = y 0 := rfl
  have h₁ : finish r y 1 = y 1 := rfl
  have h₂ : finish r y 2 = r-(y 0+y 1) := by
    change finish r y (Fin.last 2) = _
    simp only [finish,Fin.snoc_last,Fin.sum_univ_two]
  constructor
  · rintro ⟨hs,h⟩
    have h' := hs (show (0:Fin 3) < 1 by decide)
    have h'' := hs (show (1:Fin 3) < 2 by decide)
    rw [h₀,h₁] at h'
    rw [h₁,h₂] at h''
    exact ⟨⟨h 0,by linarith⟩,h',by linarith⟩
  · rintro ⟨⟨hx,hy⟩,hu,hv⟩
    have hs : StrictMono (finish r y) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [h₀,h₁,h₂] at hij ⊢ <;> linarith
    exact ⟨hs,fun i => hx.trans_le (h₀.ge.trans (hs.monotone (Fin.zero_le i)))⟩

theorem volume_two (hr : 3/9 < r) :
    (∫ _ in tails 2 r, (1:ℝ)) = (r-3/9)^2 / 12 := by
  let f := (tails 2 r).indicator fun _ => (1:ℝ)
  let g := f ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
  have hf : Integrable f := (integrable_indicator_iff (tails_meas _ _)).mpr
    (integrableOn_const (finite_tails _ _))
  have hp := (volume_preserving_finTwoArrow ℝ).symm _
  have hg : Integrable g := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he : (∫ _ in tails 2 r, (1:ℝ)) = ∫ p, g p := by
    rw [← integral_indicator (tails_meas _ _)]
    exact (hp.integral_comp' f).symm
  rw [Measure.volume_eq_prod] at hg he
  rw [he,integral_prod g hg]
  have h (x : ℝ) : (∫ y, g (x,y)) =
      (Set.Ioo (1/9) (r/3)).indicator (fun u => (r-u)/2-u) x := by
    by_cases hx : x ∈ Set.Ioo (1/9) (r/3)
    · rw [Set.indicator_of_mem hx]
      have he (y) : g (x,y) = (Set.Ioo x ((r-x)/2)).indicator (fun _ => (1:ℝ)) y := by
        have hi : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (x,y) ∈ tails 2 r ↔
            y ∈ Set.Ioo x ((r-x)/2) := (tails_two _ _).trans (and_iff_right hx)
        simp only [g,Function.comp_apply,f,Set.indicator,hi]
      simp_rw [he]
      rw [integral_indicator measurableSet_Ioo,setIntegral_const,
        Real.volume_real_Ioo_of_le (by linarith [hx.2]),smul_eq_mul,mul_one]
    · rw [Set.indicator_of_notMem hx]
      have he (y) : g (x,y) = 0 :=
        Set.indicator_of_notMem (show (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (x,y) ∉ tails 2 r from
          fun h => hx ((tails_two _ _).mp h).1) (fun _ => (1:ℝ))
      simp [he]
  have h₀ : 1/9 ≤ r/3 := by linarith
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioo,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le h₀]
  have hc : IntervalIntegrable (fun _ => r) volume (1/9) (r/3) := intervalIntegrable_const
  have hi : IntervalIntegrable (fun x : ℝ => x) volume (1/9) (r/3) :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((hc.sub hi).div_const 2) hi,intervalIntegral.integral_div,
    intervalIntegral.integral_sub hc hi,intervalIntegral.integral_const,integral_id,smul_eq_mul]
  ring

theorem volume_three (hr : 4/9 < r) :
    (∫ _ in tails 3 r, (1:ℝ)) ≤ (r-4/9)^3 / 24 := by
  let a : Fin 3 → ℝ := fun _ => 1/9
  let b : Fin 3 → ℝ := ![r/4,(r-1/9)/3,(r-2/9)/2]
  have h : a ≤ b := by intro i;fin_cases i <;> simp [a,b] <;> linarith
  let U := Set.pi Set.univ fun i => Set.Ioo (a i) (b i)
  have hU : tails 3 r ⊆ U := by
    intro y hy i _
    have h₀ : 1/9 < y 0 := hy.2 0
    have h₁ : y 0 < y 1 := hy.1 (show (0:Fin 4) < 1 by decide)
    have h₂ : y 1 < y 2 := hy.1 (show (1:Fin 4) < 2 by decide)
    have h₃ : y 2 < r - (y 0 + y 1 + y 2) := by
      have ht := hy.1 (Fin.castSucc_lt_last (2:Fin 3))
      simpa only [finish,Fin.snoc_castSucc,Fin.snoc_last,Fin.sum_univ_three] using ht
    fin_cases i <;> simp [a,b] <;> constructor <;> linarith
  have hv : volume U ≠ ⊤ := by
    unfold U
    rw [Real.volume_pi_Ioo,Fin.prod_univ_three]
    finiteness
  rw [setIntegral_const,smul_eq_mul,mul_one]
  refine (measureReal_mono hU hv).trans ?_
  unfold U
  rw [Measure.real,Real.volume_pi_Ioo_toReal h]
  simp [Fin.prod_univ_three,a,b]
  exact le_of_eq (by ring)

def g3 (y : ℝ) := if 3 < y then y*(y-3)^2 / (12*(y-2)) else 0
def g4 (y : ℝ) := if 4 < y then (y-4)^3 / 6 else 0

theorem g3_nonneg (y : ℝ) : 0 ≤ g3 y := by
  unfold g3
  split
  · next hy =>
    have : 0 < y-2 := by linarith
    have : 0 < y := by linarith
    positivity
  · exact le_rfl

theorem g4_nonneg (y : ℝ) : 0 ≤ g4 y := by
  unfold g4
  split
  · next hy =>
    have : 0 < y-4 := by linarith
    positivity
  · exact le_rfl

theorem g3_mono : Monotone g3 := by
  intro x y hxy
  by_cases h : 3 < x
  swap
  · rw [g3,ite_eq_right h]
    exact g3_nonneg _
  have hy : 3 < y := h.trans_le hxy
  rw [g3,ite_eq_left h,g3,ite_eq_left hy]
  have h₁ : 0 < x-2 := by linarith
  have h₂ : 0 < y-2 := by linarith
  have h₃ : (x-3)/(x-2) ≤ (y-3)/(y-2) := by
    rw [div_le_div_iff₀ h₁ h₂]
    nlinarith
  have h₄ : 0 < x-3 := by linarith
  have h₅ : 0 < x := by linarith
  have h₆ : 0 < y := by linarith
  have h₇ : 0 < y-3 := by linarith
  calc
    _ = x*(x-3)*((x-3)/(x-2))/12 := by field_simp
    _ ≤ y*(y-3)*((y-3)/(y-2))/12 := by gcongr
    _ = _ := by field_simp

theorem g4_mono : Monotone g4 := by
  intro x y hxy
  by_cases h : 4 < x
  swap
  · rw [g4,ite_eq_right h]
    exact g4_nonneg _
  rw [g4,ite_eq_left h,g4,ite_eq_left (h.trans_le hxy)]
  have h₁ : 0 < x-4 := by linarith
  gcongr

theorem tail_two (r : ℝ) : r * tailWeight 2 r ≤ g3 (9*r) := by
  by_cases hr : 3/9 < r
  swap
  · rw [tail_null (by norm_num;linarith),mul_zero]
    exact g3_nonneg _
  have h := weight_volume (n := 2) (r := r) (by norm_num;linarith)
  rw [volume_two hr] at h
  refine (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ r)).trans_eq ?_
  rw [g3,ite_eq_left (by linarith : 3 < 9*r)]
  push_cast
  have h₁ : 0 < r - 2/9 := by linarith
  have h₂ : 0 < 9*r - 2 := by linarith
  field_simp

theorem tail_three (r : ℝ) : r * tailWeight 3 r ≤ g4 (9*r) := by
  by_cases hr : 4/9 < r
  swap
  · rw [tail_null (by norm_num;linarith),mul_zero]
    exact g4_nonneg _
  have h := weight_volume (n := 3) (r := r) (by norm_num;linarith)
  have h₁ : 0 < r-3/9 := by linarith
  push_cast at h
  have h' := h.trans (div_le_div_of_nonneg_right (volume_three hr) (by positivity))
  refine (mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ r)).trans ?_
  rw [g4,ite_eq_left (by linarith : 4 < 9*r)]
  have h₂ : 0 ≤ 9*r - 4 := by linarith
  have h₃ := mul_nonneg (by linarith : 0 ≤ 4*(r-3/9)-r) (pow_nonneg h₂ 3)
  have h₄ : 0 < r*9-3 := by linarith
  field_simp
  linarith

def g2 (y : ℝ) := (y-2) * quot (y-2)

def limit (z : Fin 4 → ℝ) (k : ℕ) (g : ℝ → ℝ) :=
  |signed k z| * (g (9*residual z) / ∏ i, complete z i)

theorem limit_piece (n : ℕ) (g : ℝ → ℝ) {z : Fin 4 → ℝ} (hz : z ∈ window)
    (h : residual z * tailWeight n (residual z) ≤ g (9*residual z)) :
    piece n z ≤ limit z (4+(n+1)) g := by
  have hr : 0 < residual z := lt_trans (by norm_num) hz.2.2
  have hp : 0 < ∏ i, z i := prod_pos fun i _ => lt_trans (by norm_num) (hz.2.1 i)
  have he : (∏ i, complete z i) = (∏ i, z i) * residual z := by
    rw [Fin.prod_univ_castSucc]
    simp only [complete,Fin.snoc_castSucc,Fin.snoc_last,residual]
  rw [piece_eq _ hz,limit,he]
  calc
    _ = |signed (4+(n+1)) z| * ((residual z * tailWeight n (residual z)) /
        ((∏ i, z i) * residual z)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h (mul_nonneg hp.le hr.le)) (abs_nonneg _)

theorem high_le {z : Fin 4 → ℝ} (hz : z ∈ window) :
    high z ≤ limit z 6 g2 + limit z 7 g3 + limit z 8 g4 := by
  refine add_le_add (add_le_add (limit_piece 1 g2 hz ?_) (limit_piece 2 g3 hz (tail_two _)))
    (limit_piece 3 g4 hz (tail_three _))
  rw [tail_one hz.2.2,g2]
  have h : 0 ≤ 9*residual z-2 := by linarith [hz.2.2]
  simpa only [show 9*residual z-2+1 = 9*residual z-1 by ring] using log_bound _ h

end
end AdjacentPair.Shares.Projection

end FileSharesTails

section FileSharesSemantics6

/-! The five signed components of the projected charge. -/
namespace AdjacentPair.Shares.Cone.Six
open Finset Filter MeasureTheory
open AdjacentPair.Shares.Cone.Expr
open AdjacentPair.Shares.Projection
open scoped Classical Topology
noncomputable section

variable {z : Fin 4 → ℝ} {x : Fin 5 → ℝ}

theorem head_zero (i : Fin 5) (hi : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem head_lower (hz : z ∈ window) (i : Fin 5) (hi : i < 4) : 1/9 < complete z i := by
  rcases head_zero i hi with rfl | rfl | rfl | rfl
  · exact hz.2.1 0
  · exact hz.2.1 1
  · exact hz.2.1 2
  · exact hz.2.1 3

theorem head_lt (hz : z ∈ window) (i j : Fin 5) (hi : i < j) (hj : j < 4) :
    complete z i < complete z j := by
  let a : Fin 4 := ⟨i.val,by omega⟩
  let b : Fin 4 := ⟨j.val,by omega⟩
  change complete z a.castSucc < complete z b.castSucc
  rw [complete,Fin.snoc_castSucc,Fin.snoc_castSucc]
  exact hz.1 (show a < b from hi)

theorem last_residual (z : Fin 4 → ℝ) : complete z 4 = residual z := by
  change complete z (Fin.last 4) = _
  rw [complete,Fin.snoc_last];rfl

theorem ev₁ (hf : Fresh (complete z)) (hz : z ∈ window) :
    e₁.eval (complete z) = 800 * oneMark 4 z := by
  rw [Four.single_eq (by decide) hz.2.1, Fin.sum_univ_four]
  simp only [e₁,Five.ev_add,Five.ev_single hf (sum_complete z),mul_add]
  rfl

theorem ev₂ (hf : Fresh (complete z)) (hz : z ∈ window) :
    e₂.eval (complete z) = 800 * lift two 4 z := by
  have hw (i j : Fin 4) (hi : i < j) : z i + z j ≠ 5/9 := by
    have h := Five.wall_pair hf (sum_complete z) i.castSucc j.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hi)
    simpa [complete] using h
  rw [two,Five.lift_two (by decide) z hz.1 hz.2.1 hw]
  simp (disch := decide) only [e₂,Five.ev_add,Five.ev_double hf (sum_complete z)]
  norm_num [Fin.sum_univ_four,mul_add,add_assoc]
  rfl

theorem ev₃ (hf : Fresh (complete z)) (hz : z ∈ window) :
    e₃.eval (complete z) = 800 * lift three 4 z := by
  have h (i j l : Fin 5) (hi : i < j) (hj : j < l) (hl : l < 4) :=
    Five.ev_triple hf (sum_complete z) i j l hi hj
      (head_lower hz i ((hi.trans hj).trans hl)) (head_lt hz i j hi (hj.trans hl))
      (head_lt hz j l hj hl)
  rw [three,Five.lift_three (by decide)]
  simp (disch := decide) only [e₃,Five.ev_add,h]
  norm_num [Fin.sum_univ_four,mul_add,add_assoc]
  rfl

theorem ev₄ (hf : Fresh (complete z)) (hz : z ∈ window) :
    e₄.eval (complete z) = -(800 * four z) := by
  rw [e₄,eval,sub_linear,limb_linear,limb_linear]
  simp only [sub_pos]
  split
  · next hr =>
    have hd : z ∈ domain (1/9) 4 := by
      have h : StrictMono (complete z) := by
        intro i j hij
        by_cases hj : j < 4
        · exact head_lt hz i j hij hj
        have h' : j = 4 := le_antisymm (Fin.le_last j) (le_of_not_gt hj)
        subst j
        rcases lt_or_eq_of_le (show i ≤ 3 by change i.val ≤ 3; change i.val < 4 at hij;omega) with hi | hi
        · exact (head_lt hz i 3 hi (by decide)).trans hr
        · exact hi ▸ hr
      exact ⟨h,fun i => (show 1/9 < complete z 0 from hz.2.1 0).trans_le
        (h.monotone (Fin.zero_le i))⟩
    rw [Five.ev_select hd hf,Five.ev_hidden hf (sum_complete z) hd.1 hd.2,
      Five.ev_basic (sum_complete z),four,subtractLower]
    by_cases h : z ∈ region 4
    · rw [ite_eq_left h,Set.indicator_of_mem (show z ∈ available 4 from ⟨hd,h⟩)]
      ring
    · simp [h,Set.indicator_of_notMem (show z ∉ available 4 from fun h' => h h'.2)]
  · next hr =>
    have h : z ∉ available 4 := fun h => hr (h.1.1 (by decide))
    simp [Five.ev_basic (sum_complete z),four,subtractLower,Set.indicator_of_notMem h]

theorem kick_eval (hs : ∑ i, x i = 1) (f : Form 5) (j : ℤ) :
    (kick f j).eval x = 800 * j * jump (linear f x) := by
  simp only [kick,Five.ev_add,eval,Five.lin_factor _ _ _ hs,Five.ev_basic hs,jump]
  push_cast
  split_ifs <;> first | ring1 | exfalso; linarith

theorem jump_sum (z : Fin 4 → ℝ) :
    (∑ a : Fin 2 ↪o Fin 4, jump (z (a 0)+z (a 1))) =
    ∑ i, ∑ j, if i < j then jump (z i+z j) else 0 := by
  let f (p : Fin 4 × Fin 4) := jump (z p.1+z p.2)
  rw [← Fintype.sum_prod_type' (fun i j => if i < j then jump (z i+z j) else 0)]
  change _ = ∑ p : Fin 4 × Fin 4, if p.1 < p.2 then f p else 0
  rw [← sum_filter,sum_subtype (p := fun p : Fin 4 × Fin 4 => p.1 < p.2) _
    (fun _ => by simp) f]
  exact Fintype.sum_equiv (Four.indexPair 4) _ _ (fun _ => rfl)

theorem ev₅ (z : Fin 4 → ℝ) : e₅.eval (complete z) = 800 * fix z := by
  simp only [e₅,Five.ev_add,eval,Five.lin_factor _ _ _ (sum_complete z),
    kick_eval (sum_complete z),linear_add,LinearMap.add_apply,limb_linear,
    last_residual,fix,jump_sum]
  norm_num [Fin.sum_univ_four]
  simp only [show complete z 0 = z 0 by rfl,show complete z 1 = z 1 by rfl,
    show complete z 2 = z 2 by rfl,show complete z 3 = z 3 by rfl,Projection.residual,Fin.sum_univ_four]
  ring

open Packed

def Agrees (c : Chart) (p : Codes) : Prop :=
  (p.a.agrees c.T e₁ = true ∧ p.a.weight ≤ 4096) ∧
  (p.b.agrees c.T e₂ = true ∧ p.b.weight ≤ 4096) ∧
  (p.c.agrees c.T e₃ = true ∧ p.c.weight ≤ 4096) ∧
  (p.d.agrees c.T e₄ = true ∧ p.d.weight ≤ 4096) ∧
  (p.e.agrees c.T e₅ = true ∧ p.e.weight ≤ 4096)

structure Link (z : Fin 4 → ℝ) (q : Basis) : Prop where
  a : linear q.a (complete z) = 800 * oneMark 4 z
  b : linear q.b (complete z) = 800 * lift two 4 z
  c : linear q.c (complete z) = 800 * lift three 4 z
  d : linear q.d (complete z) = -(800 * four z)
  e : linear q.e (complete z) = 800 * fix z

theorem linked {c : Chart} (hc : c.Sound) {p : Codes} (hp : Agrees c p)
    {v : List ℕ} {q : Basis} (ht : test c p v q = true)
    (hf : Fresh (complete z)) (hz : z ∈ window)
    {u : Fin 5 → ℕ} (hu : ∀ i, u i ∈ v) {w : Fin 5 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (he : complete z = ∑ i, w i • c.grid.vertex (u i)) : Link z q := by
  obtain ⟨ha,hb,hg,hd,he'⟩ := hp
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨ta,tb⟩,tg⟩,td⟩,te⟩ := ht
  exact ⟨(accepted hc.1 hc.2.1 ha.1 ha.2 ta hf hu hw he).symm.trans (ev₁ hf hz),
    (accepted hc.1 hc.2.1 hb.1 hb.2 tb hf hu hw he).symm.trans (ev₂ hf hz),
    (accepted hc.1 hc.2.1 hg.1 hg.2 tg hf hu hw he).symm.trans (ev₃ hf hz),
    (accepted hc.1 hc.2.1 hd.1 hd.2 td hf hu hw he).symm.trans (ev₄ hf hz),
    (accepted hc.1 hc.2.1 he'.1 he'.2 te hf hu hw he).symm.trans (ev₅ z)⟩

variable {q : Basis}

theorem Link.six (h : Link z q) :
    linear (weight6 q) (complete z) = 420 * 800 * signed 6 z := by
  have ha : linear (weight6 q) (complete z) = 22400 + 42*linear q.a (complete z)
      + 70*linear q.b (complete z) + 140*linear q.c (complete z)
      - 420*linear q.d (complete z) + 28*linear q.e (complete z) := by
    simp [linear,weight6,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
      ← Finset.mul_sum,sum_complete]
  rw [ha,h.a,h.b,h.c,h.d,h.e]
  norm_num [signed,Nat.choose]
  ring

theorem Link.seven (h : Link z q) :
    linear (weight7 q) (complete z) = 420 * 800 * signed 7 z := by
  have ha : linear (weight7 q) (complete z) = 9600 + 21*linear q.a (complete z)
      + 42*linear q.b (complete z) + 105*linear q.c (complete z)
      - 420*linear q.d (complete z) := by
    simp [linear,weight7,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
      ← Finset.mul_sum,sum_complete]
  rw [ha,h.a,h.b,h.c,h.d]
  norm_num [signed,Nat.choose]
  ring

theorem Link.eight (h : Link z q) :
    linear (weight8 q) (complete z) = 420 * 800 * signed 8 z := by
  have ha : linear (weight8 q) (complete z) = 4800 + 12*linear q.a (complete z)
      + 28*linear q.b (complete z) + 84*linear q.c (complete z)
      - 420*linear q.d (complete z) := by
    simp [linear,weight8,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
      ← Finset.mul_sum,sum_complete]
  rw [ha,h.a,h.b,h.c,h.d]
  norm_num [signed,Nat.choose]
  ring

end
end AdjacentPair.Shares.Cone.Six

end FileSharesSemantics6

section FileSharesWeighted

/-! A quadratic envelope allows the two factors to be bounded
independently by their affine interpolants. -/
namespace AdjacentPair.Shares.Cone.Six
open Finset Filter MeasureTheory Packed
open AdjacentPair.Shares.Cone.Expr
open AdjacentPair.Shares.Projection
open scoped Classical Topology
noncomputable section

def unit : ℕ := 420*scale^2

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit,scale]
theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem cap_majorant (T : Simplex 5) (a b w z : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw' : ∑ i, w i = 1) (hz : ∀ j, z j = ∑ i, w i * T.v j i) {F : ℝ}
    (hF : F ≤ (∑ i, w i * a i) * ∑ i, w i * b i)
    {r : ℝ} (hr : 0 < r) :
    kernel 2 r * F ≤ T.cap a b (r • z) := by
  have he : z = T.v.toLin' w := by
    funext j
    rw [hz, Matrix.toLin'_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have ht : T.q.toLin' (r • z) = r • w := by
    rw [map_smul, he, Matrix.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, T.inv, Matrix.one_mulVec]
  have hn : 0 ≤ kernel 2 r := by simp [kernel,hr.le]; positivity
  refine (mul_le_mul_of_nonneg_left hF hn).trans ?_
  rw [Simplex.cap,ht,quad_eval (t := r • w) (fun i => mul_nonneg hr.le (hw i))]
  simp only [kernel,hr.le,ite_true,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hw',mul_one]
  exact le_of_eq (by ring)

variable (c : Chart)

def amount (a : Form 5) (i : ℕ) := c.grid.amp (fun p => (Five.dot a (c.pt p)).natAbs) i

def amp (a : Form 5) (i : ℕ) : ℝ := (amount c a i:ℝ) / (420*scale)

def value (b : ℕ → ℕ) (i : ℕ) : ℝ := (b i:ℝ) / scale

theorem amp_pos (a : Form 5) (i) : 0 ≤ amp c a i := by unfold amp; positivity
theorem value_pos (b : ℕ → ℕ) (i) : 0 ≤ value b i := by unfold value; positivity

theorem charge_upper (a : Form 5) (b : ℕ → ℕ) (u : Fin 5 → ℕ) :
    |(c.grid.mat u).det| * (∑ i, amp c a (u i) *
      ((∑ j, value b (u j)) + value b (u i))) ≤
      (charge c a (List.ofFn u) b:ℝ) / unit := by
  let D := c.grid.det (List.ofFn u)
  let den := ∏ i, c.grid.den (u i)
  let S := ∑ i, b (u i)
  let m := ∑ i, amount c a (u i) * (S + b (u i))
  have hp : 0 < den := prod_pos fun i _ => c.grid.hpos _
  have he : charge c a (List.ofFn u) b = D*m/den + 1 := by
    simp only [charge,List.map_ofFn,List.sum_ofFn,List.prod_ofFn,Function.comp_def,D,den,m,S,amount]
  have hd : |(c.grid.mat u).det| = (D:ℝ) / den := by
    dsimp only [den]
    rw [Nat.cast_prod]
    exact c.grid.det_eq _
  have hm : (∑ i, amp c a (u i) *
      ((∑ j, value b (u j)) + value b (u i))) = (m:ℝ) / unit := by
    simp only [m,amp,value,S,unit,Nat.cast_sum,Finset.sum_div,
      Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    apply sum_congr rfl
    intro i _
    rw [← Finset.sum_div]
    field_simp
  rw [he,hd,hm]
  have h := div_le_div_of_nonneg_right (Grid.ceil_div (D*m) den hp) unit_pos.le
  rw [Nat.cast_mul] at h
  exact (le_of_eq (by ring)).trans h

theorem amplitude (a : Form 5) {u : Fin 5 → ℕ} {w x : Fin 5 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (he : x = ∑ i, w i • c.grid.vertex (u i)) {s : ℝ}
    (ha : linear a x = 420 * 800 * s) :
    |s| ≤ ∑ i, w i * amp c a (u i) := by
  have hs : s = linear a x / (420*800) := by rw [ha];ring
  rw [hs,he,map_sum,Finset.sum_div]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i _
  have h₁ : linear a (c.grid.vertex (u i)) =
      (Five.dot a (c.pt (u i)):ℝ)/c.grid.den (u i) := Five.dot_eq _ _
  rw [map_smul,smul_eq_mul,h₁,abs_div,abs_mul,abs_of_nonneg (hw i),abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ c.grid.den (u i)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 420*800)]
  have hh := c.grid.amp_bound (fun p => (Five.dot a (c.pt p)).natAbs) (u i)
  simp only [Nat.cast_natAbs,Int.cast_abs] at hh
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 420))
    (hw i)
  unfold amp amount
  convert h using 1 <;> ring

def ok (x : Fin 5 → ℝ) : Prop := ∃ z ∈ window, Fresh (complete z) ∧ x = complete z

def goal (k : ℕ) (g : ℝ → ℝ) (x : Fin 5 → ℝ) :=
  limit (fun i : Fin 4 => x i.castSucc) k g

theorem goal_eq (k : ℕ) (g : ℝ → ℝ) (z : Fin 4 → ℝ) :
    goal k g (complete z) = limit z k g := by simp [goal,complete]

def Weighted (g : ℝ → ℝ) (t : List ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ z ∈ window, ∀ u : Fin 5 → ℕ, List.ofFn u = t →
    ∀ w : Fin 5 → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      complete z = ∑ i, w i • c.grid.vertex (u i) →
        g (9*Projection.residual z) / (∏ i, complete z i) ≤
          ∑ i, w i * value b (u i)

theorem weighted_bill {v : List ℕ} {p : Codes} {q : Basis} {t : List ℕ}
    {k : ℕ} {g : ℝ → ℝ} {a : Form 5} {b : ℕ → ℕ}
    (hc : c.Sound) (hp : Agrees c p) (ht : test c p v q = true)
    (hv : ∀ i ∈ t, i ∈ v) (hd : c.grid.good t = true)
    (ha : ∀ z, Link z q → linear a (complete z) = 420*800*signed k z)
    (hb : Weighted c g t b) :
    RatioBound (fun x => ok x ∧ Fan.span c.grid.vertex t x)
      (goal k g) unit (charge c a t b) := by
  obtain ⟨hlen,hdet⟩ := of_decide_eq_true hd
  let u (i : Fin 5) := t.get (i.cast hlen.symm)
  have he : List.ofFn u = t := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      rw [List.getElem_ofFn]
      rfl
  have hdet' : 0 < c.grid.det (List.ofFn u) := he.symm ▸ hdet
  let T := (c.grid.patch u (fun _ => 0) hdet').shape
  let A := fun i => amp c a (u i)
  let B := fun i => value b (u i)
  refine ⟨T.cap A B,T.cap_integrable A B,
    fun _ => quad_nonneg (fun i => amp_pos _ _ (u i)) (fun i => value_pos _ (u i)) _,
    (T.cap_integral A B).le.trans ?_,?_⟩
  · rw [← he]
    exact charge_upper c a b u
  rintro _ ⟨⟨z,hz,hf,rfl⟩,w,hw,he'⟩ r hr
  let w' (i : Fin 5) := w (i.cast hlen.symm)
  have hn (i) : 0 ≤ w' i := hw _
  have hx : complete z = ∑ i, w' i • c.grid.vertex (u i) := by
    refine he'.trans (Fintype.sum_equiv (finCongr hlen) _ _ ?_)
    intro i
    simp [w',u]
  have hx' (j) : complete z j = ∑ i, w' i * T.v j i := by
    rw [hx,Finset.sum_apply]
    rfl
  have h1 : ∑ i, w' i = 1 := by
    have hs' := sum_complete z
    simp_rw [hx',Finset.sum_comm (s := univ) (t := univ) (f := fun j i => w' i * T.v j i),
      ← Finset.mul_sum,T.sums,mul_one] at hs'
    exact hs'
  have hu (i) : u i ∈ v := hv _ (by rw [← he];exact List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hl := linked hc hp ht hf hz hu hn hx
  refine cap_majorant T A B w' _ hn h1 hx' ?_ hr
  rw [goal_eq,limit]
  refine (mul_le_mul_of_nonneg_left (hb z hz u he w' hn h1 hx) (abs_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_right (amplitude c a hn hx (ha z hl))
    (sum_nonneg fun i _ => mul_nonneg (hn i) (value_pos _ _))

theorem add_ratio {F G : (Fin 5 → ℝ) → ℝ} {B : (Fin 5 → ℝ) → Prop} {a b : ℕ}
    (hf : RatioBound B F unit a) (hg : RatioBound B G unit b) :
    RatioBound B (F+G) unit (a+b) := by
  obtain ⟨f,hf,hfn,hfp,hf'⟩ := hf
  obtain ⟨g,hg,hgn,hgp,hg'⟩ := hg
  refine ⟨f+g,hf.add hg,fun x => add_nonneg (hfn x) (hgn x),?_,?_⟩
  · rw [integral_add' hf hg]
    simpa [add_div] using add_le_add hfp hgp
  · intro z hz r hr
    rw [Pi.add_apply,mul_add,Pi.add_apply]
    exact add_le_add (hf' z hz r hr) (hg' z hz r hr)

/-- A reciprocal of an extra positive affine coordinate can be included
in the same geometric-mean argument as the ordinary five coordinates. -/
theorem reciprocal {u : Fin 5 → ℕ} {w z : Fin 5 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (he : z = ∑ i, w i • c.grid.vertex (u i)) (a : Fin 5 → ℝ) (ha : ∀ i, 0 < a i) :
    (1 / (∑ i, w i * a i)) / (∏ j, z j) ≤
      ∑ i, w i * (1 / a i / ∏ j, c.grid.vertex (u i) j) := by
  let x := fun j i => c.grid.vertex (u i) j
  have hx (j i) : 0 < x j i := c.grid.vertex_pos _ _
  have hz (j) : z j = ∑ i, w i * x j i := by rw [he,Finset.sum_apply];rfl
  have h₁ : 0 < ∏ i, (a i)^w i := prod_pos fun i _ => Real.rpow_pos_of_pos (ha i) _
  have h₂ : 0 < ∏ j, ∏ i, (x j i)^w i :=
    prod_pos fun j _ => prod_pos fun i _ => Real.rpow_pos_of_pos (hx j i) _
  have h₃ : ∏ i, (a i)^w i ≤ ∑ i, w i * a i :=
    Real.geom_mean_le_arith_mean_weighted _ w a (fun i _ => hw i) hw' (fun i _ => (ha i).le)
  have h₄ : (∏ j, ∏ i, (x j i)^w i) ≤ ∏ j, z j := by
    simp_rw [hz]
    exact prod_le_prod₀
      (fun j _ => (prod_pos fun i _ => Real.rpow_pos_of_pos (hx j i) (w i)).le)
      fun j _ => Real.geom_mean_le_arith_mean_weighted _ w (x j)
        (fun i _ => hw i) hw' (fun i _ => (hx j i).le)
  rw [div_div,one_div]
  refine (inv_anti₀ (mul_pos h₁ h₂) (mul_le_mul h₃ h₄ h₂.le (h₁.trans_le h₃).le)).trans ?_
  rw [Finset.prod_comm,← prod_mul_distrib,← prod_inv_distrib]
  let f (i) := (a i * ∏ j, x j i)⁻¹
  have hx' (i) : 0 < ∏ j, x j i := prod_pos fun j _ => hx j i
  have h := Real.geom_mean_le_arith_mean_weighted univ w f (fun i _ => hw i) hw'
    (fun i _ => (inv_pos.mpr (mul_pos (ha i) (hx' i))).le)
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · apply prod_congr rfl
    intro i _
    unfold f
    rw [Real.inv_rpow (mul_pos (ha i) (hx' i)).le,Real.mul_rpow (ha i).le (hx' i).le,
      Real.finsetProd_rpow _ _ (fun j _ => (hx j i).le)]
  · apply sum_congr rfl
    intro i _
    rw [div_div,one_div]

theorem plain {u : Fin 5 → ℕ} {w z : Fin 5 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (he : z = ∑ i, w i • c.grid.vertex (u i)) :
    1 / (∏ j, z j) ≤ ∑ i, w i * (1 / ∏ j, c.grid.vertex (u i) j) := by
  simpa only [mul_one,hw',div_one] using
    reciprocal c hw hw' he (fun _ => 1) (fun _ => by norm_num)

theorem quotient {u : Fin 5 → ℕ} {w z : Fin 5 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (he : z = ∑ i, w i • c.grid.vertex (u i)) (a : Fin 5 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    quot (∑ i, w i * a i) / (∏ j, z j) ≤
      ∑ i, w i * (quot (a i) / ∏ j, c.grid.vertex (u i) j) := by
  have h₁ := reciprocal c hw hw' he (fun i => a i + 1) (fun i => by linarith [ha i])
  have h₂ := reciprocal c hw hw' he (fun i => a i + 2) (fun i => by linarith [ha i])
  simp only [mul_add,mul_one,sum_add_distrib,← sum_mul,hw',one_mul] at h₁ h₂
  have h := add_le_add (add_le_add (plain c hw hw' he)
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 8))) h₁
  have h' := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 6)
  rw [Finset.mul_sum,← sum_add_distrib,← sum_add_distrib,Finset.sum_div] at h'
  refine le_trans (le_of_eq ?_) (h'.trans_eq ?_)
  · unfold quot;ring
  · refine sum_congr rfl fun i _ => ?_
    unfold quot
    ring

theorem square_bound (w f : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1) :
    (∑ i, w i * f i)^2 ≤ ∑ i, w i * (f i)^2 := by
  let a := ∑ i, w i * f i
  have h : 0 ≤ ∑ i, w i * (f i - a)^2 := sum_nonneg fun i _ =>
    mul_nonneg (hw _) (sq_nonneg _)
  have he (i) : w i * (f i - a)^2 = w i * f i^2 - w i * f i * (2*a) + w i * a^2 := by ring
  simp_rw [he,sum_add_distrib,sum_sub_distrib,← sum_mul,hw'] at h
  unfold a at h
  linarith

theorem young_bound (w B C : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    (∑ i, w i * B i) * (∑ i, w i * C i) ≤
    ∑ i, w i * ((B i*d+C i*b)^2/(4*b*d)) := by
  have h := square_bound w (fun i => B i*d+C i*b) hw hw'
  rw [show (∑ i, w i * (B i*d+C i*b)) =
      (∑ i, w i * B i)*d + (∑ i, w i * C i)*b by
    simp only [mul_add,← mul_assoc,sum_add_distrib,Finset.sum_mul]] at h
  simp only [← mul_div_assoc,← Finset.sum_div]
  rw [le_div_iff₀ (by positivity : 0 < 4*b*d)]
  refine le_trans ?_ h
  nlinarith [sq_nonneg ((∑ i, w i * B i)*d - (∑ i, w i * C i)*b)]

end
end AdjacentPair.Shares.Cone.Six

end FileSharesWeighted

section FileSharesDensities

/-! Verify each integer density against its real counterpart.
The same ceiling rule is used on every ray. -/
namespace AdjacentPair.Shares.Cone.Six
open Finset Filter MeasureTheory Packed
open AdjacentPair.Shares.Cone.Expr
open AdjacentPair.Shares.Projection
open scoped Classical Topology
noncomputable section

theorem rounded (x y : ℕ) (hy : 0 < y) :
    (x:ℝ) / y ≤ ((scale*x/y+1:ℕ):ℝ)/scale := by
  rw [le_div_iff₀ scale_pos,mul_comm,← mul_div_assoc]
  simpa only [Nat.cast_mul] using Grid.ceil_div (scale*x) y hy

theorem round_radius (p : Five.Point) :
    (y p:ℝ) / Five.den p ≤ (radius p:ℝ) / scale :=
  rounded _ _ (Five.grid.hpos _)

theorem round_B {p : Five.Point} (h : 2*Five.den p ≤ y p) :
    (y p:ℝ) / Five.den p - 2 ≤ (rawB p:ℝ) / scale := by
  have hd : (0:ℝ) < Five.den p := by exact_mod_cast Five.grid.hpos p
  refine le_trans (le_of_eq ?_) (rounded (y p - 2*Five.den p) _ (Five.grid.hpos p))
  rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem round_C {p : Five.Point} (h : 2*Five.den p ≤ y p) :
    quot ((y p:ℝ) / Five.den p-2) / (∏ i, Five.grid.vertex p i) ≤
      (rawC p:ℝ) / scale := by
  have h₀ : 0 < Five.den p := Five.grid.hpos _
  have h₁ : 0 < Five.prod p := by
    change 0 < Five.grid.prod p
    rw [Five.grid.hprod]
    exact prod_pos fun i _ => Five.grid.hcoord _ _
  have h₂ : 0 < y p-Five.den p := by omega
  have h₃ : 0 < y p := by omega
  have h₄ : Five.den p ≤ y p := by omega
  have hd : (0:ℝ) < Five.den p := by exact_mod_cast h₀
  have ht : (0:ℝ) < y p := by exact_mod_cast h₃
  have hu : 0 < (y p:ℝ)-Five.den p := sub_pos.mpr (by exact_mod_cast (show Five.den p < y p by omega))
  have hp : (0:ℝ) < Five.prod p := by exact_mod_cast h₁
  have he : (∏ i, Five.grid.vertex p i) = (Five.prod p:ℝ) / (Five.den p:ℝ)^5 := by
    simp only [Grid.vertex,prod_div_distrib,← Nat.cast_prod,← Five.grid.hprod,
      prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
    rfl
  dsimp only [rawC]
  rw [he,mul_assoc scale]
  refine (le_of_eq ?_).trans (rounded _ _ (by positivity))
  rw [quot,show (y p:ℝ)/Five.den p-2+2 = (y p:ℝ)/Five.den p by ring,
    show (y p:ℝ)/Five.den p-2+1 = ((y p:ℝ)-Five.den p) / Five.den p by field_simp; ring]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub h₄]
  field_simp

theorem round_3 (R : ℕ) : g3 ((R:ℝ)/scale) ≤ (r3 R:ℝ)/scale := by
  unfold g3
  split
  swap
  · positivity
  next h =>
    have hs := scale_pos
    have h₀ : 3 * scale < R := by exact_mod_cast (lt_div_iff₀ hs).mp h
    have h₁ : 0 < R-2*scale := by omega
    have h₂ : 0 < (R:ℝ)-2*scale := sub_pos.mpr (by exact_mod_cast (show 2*scale < R by omega))
    unfold r3
    rw [max_eq_right h₁]
    have h₃ : 0 < 12*scale*(R-2*scale) := by
      have : 0 < scale := by decide
      positivity
    refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right
      (Grid.ceil_div _ _ h₃) hs.le)
    rw [show (R:ℝ)/scale-2 = ((R:ℝ)-2*scale)/scale by field_simp]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_sub h₀.le,Nat.cast_sub (show 2*scale ≤ R by omega)]
    field_simp

theorem round_4 (R : ℕ) : g4 ((R:ℝ)/scale) ≤ (r4 R:ℝ)/scale := by
  unfold g4
  split
  swap
  · positivity
  next h =>
    have hs := scale_pos
    have h₀ : 4 * scale < R := by exact_mod_cast (lt_div_iff₀ hs).mp h
    have h₁ : 0 < 6*scale^2 := by decide
    refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right
      (Grid.ceil_div ((R-4*scale)^3) _ h₁) hs.le)
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub h₀.le]
    field_simp

variable (c : Chart)

theorem radial (i : ℕ) :
    9 * c.grid.vertex i 4 = (y (c.pt i):ℝ) / Five.den (c.pt i) := by
  change 9 * ((Five.coord (c.pt i) 4:ℝ) / Five.den (c.pt i)) = _
  rw [← mul_div_assoc]
  simp [y,Five.coord]


theorem le_fold (f : ℕ → ℕ) (t : List ℕ) {i : ℕ} (hi : i ∈ t) :
    f i ≤ (t.map f).foldr max 0 := by
  induction t with
  | nil => simp at hi
  | cons p t ih =>
    simp only [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem mem_upper (t : List ℕ) {i : ℕ} (hi : i ∈ t) :
    radius (c.pt i) ≤ upper c t := le_fold (fun j => radius (c.pt j)) t hi

theorem radius_sum {z : Fin 4 → ℝ} {u : Fin 5 → ℕ}
    {w : Fin 5 → ℝ} (he : complete z = ∑ i, w i • c.grid.vertex (u i)) :
    9 * Projection.residual z =
      ∑ i, w i * ((y (c.pt (u i)):ℝ) / Five.den (c.pt (u i))) := by
  rw [← last_residual,he]
  change 9 * (∑ i, w i • c.grid.vertex (u i)) (4:Fin 5) = _
  rw [Finset.sum_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,← radial]
  ring

theorem monotone_weight (t : List ℕ) (g : ℝ → ℝ) (hg : Monotone g) (_hn : ∀ x, 0 ≤ g x)
    (r : ℕ → ℕ) (hr : ∀ R : ℕ, g ((R:ℝ)/scale) ≤ (r R:ℝ)/scale) :
    Weighted c g t (fun i => c.grid.density i * r (upper c t) / scale + 1) := by
  intro z hz u hu w hw hw' he
  have hs := scale_pos
  have hb : 9 * Projection.residual z ≤ (upper c t:ℝ) / scale := by
    rw [radius_sum c he]
    calc
      _ ≤ ∑ i, w i * ((upper c t:ℝ)/scale) := by
        apply sum_le_sum
        intro i _
        refine mul_le_mul_of_nonneg_left ((round_radius _).trans ?_) (hw i)
        refine div_le_div_of_nonneg_right ?_ hs.le
        exact_mod_cast mem_upper c t (show u i ∈ t by rw [← hu];exact List.mem_ofFn.mpr ⟨i,rfl⟩)
      _ = _ := by rw [← Finset.sum_mul,hw',one_mul]
  have hp : 0 < ∏ j, complete z j := by
    rw [Fin.prod_univ_castSucc]
    refine mul_pos (prod_pos fun j _ => ?_) ?_
    · rw [complete,Fin.snoc_castSucc]
      exact lt_trans (by norm_num) (hz.2.1 _)
    · change 0 < complete z 4
      rw [last_residual]
      exact lt_trans (by norm_num) hz.2.2
  rw [div_eq_mul_one_div]
  refine (mul_le_mul ((hg hb).trans (hr _)) (plain c hw hw' he)
    (by positivity) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  have h' := c.grid.density_bound (u i)
  rw [one_div]
  refine (mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤
    (r (upper c t):ℝ)/scale)).trans ?_
  have h := div_le_div_of_nonneg_right
    (Grid.ceil_div (c.grid.density (u i) * r (upper c t)) scale (by decide)) hs.le
  rw [Nat.cast_mul] at h
  exact le_trans (le_of_eq (by ring)) h

theorem cap_seven (t : List ℕ) : Weighted c g3 t (cap7 c t) :=
  monotone_weight c t g3 g3_mono g3_nonneg r3 round_3

theorem cap_eight (t : List ℕ) : Weighted c g4 t (cap8 c t) :=
  monotone_weight c t g4 g4_mono g4_nonneg r4 round_4

def radiusPart (i : ℕ) : ℝ := (y (c.pt i):ℝ) / Five.den (c.pt i) - 2

theorem radius_nonneg {i : ℕ} (h : 2*Five.den (c.pt i) ≤ y (c.pt i)) :
    0 ≤ radiusPart c i := by
  have hd : (0:ℝ) < Five.den (c.pt i) := by exact_mod_cast Five.grid.hpos _
  exact sub_nonneg.mpr ((le_div_iff₀ hd).mpr (by exact_mod_cast h))

theorem sum_radiusPart {z : Fin 4 → ℝ} {u : Fin 5 → ℕ} {w : Fin 5 → ℝ}
    (hw' : ∑ i, w i = 1) (he : complete z = ∑ i, w i • c.grid.vertex (u i)) :
    ∑ i, w i * radiusPart c (u i) = 9 * Projection.residual z - 2 := by
  simp only [radiusPart,mul_sub,sum_sub_distrib,← Finset.sum_mul,hw',one_mul,radius_sum c he]

theorem prod_pos_window {z : Fin 4 → ℝ} (hz : z ∈ window) :
    0 < ∏ j, complete z j := by
  rw [Fin.prod_univ_castSucc]
  refine mul_pos (prod_pos fun j _ => ?_) ?_
  · rw [complete,Fin.snoc_castSucc]
    exact lt_trans (by norm_num) (hz.2.1 _)
  · change 0 < complete z 4
    rw [last_residual]
    exact lt_trans (by norm_num) hz.2.2

theorem positive_total (u : Fin 5 → ℕ) (f : ℕ → ℕ) (hf : ∀ j, 0 < f j) :
    0 < ((List.ofFn u).map f).sum := by
  rw [List.map_ofFn,List.sum_ofFn]
  exact sum_pos (fun _ _ => hf _) univ_nonempty

theorem round_young (B C b d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    ((B:ℝ)/scale*d+(C:ℝ)/scale*b)^2 / (4*b*d) ≤
      (((B*d+C*b)^2/(4*scale*b*d)+1:ℕ):ℝ) / scale := by
  have hs := scale_pos
  have hs' : 0 < scale := by decide
  have h := div_le_div_of_nonneg_right
    (Grid.ceil_div ((B*d+C*b)^2) (4*scale*b*d) (by positivity)) hs.le
  refine (le_of_eq ?_).trans h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  field_simp

theorem cap_six (hr : ∀ i, 2*Five.den (c.pt i) ≤ y (c.pt i)) (t : List ℕ) :
    Weighted c g2 t (cap6 c t) := by
  intro z hz u hu w hw hw' he
  let B := fun i => rawB (c.pt i)
  let C := fun i => rawC (c.pt i)
  let b := (t.map B).sum
  let d := (t.map C).sum
  have hb : 0 < b := by
    unfold b
    rw [← hu]
    exact positive_total _ _ (fun i => Nat.succ_pos _)
  have hd : 0 < d := by
    unfold d
    rw [← hu]
    exact positive_total _ _ (fun i => Nat.succ_pos _)
  have hp := prod_pos_window hz
  have hm (i) := radius_nonneg c (hr (u i))
  have h₁ : 9*Projection.residual z - 2 ≤ ∑ i, w i * value B (u i) := by
    rw [← sum_radiusPart c hw' he]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (round_B (hr _)) (hw i)
  have h₂ : quot (9*Projection.residual z - 2) / (∏ j, complete z j) ≤
      ∑ i, w i * value C (u i) := by
    rw [← sum_radiusPart c hw' he]
    refine (quotient c hw hw' he (fun i => radiusPart c (u i)) hm).trans ?_
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (round_C (hr _)) (hw i)
  have hn : 0 ≤ 9*Projection.residual z - 2 := by linarith [hz.2.2]
  rw [g2,mul_div_assoc]
  refine (mul_le_mul h₁ h₂ (by unfold quot;positivity) (hn.trans h₁)).trans ?_
  have h₃ : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₄ : 0 < (d:ℝ) := by exact_mod_cast hd
  refine (young_bound w (fun i => value B (u i)) (fun i => value C (u i))
    hw hw' h₃ h₄).trans ?_
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (round_young _ _ _ _ hb hd) (hw i)

end
end AdjacentPair.Shares.Cone.Six

end FileSharesDensities
