import Mathlib

open MeasureTheory Filter

/-- The tail beyond twice the parameter is bounded by half the finite sum,
by comparing its first moment with the sum shifted by one index. -/
private lemma zy50_exp {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) (hxm : x ≤ m) :
    Real.exp x ≤ 2 * ∑ i ∈ Finset.range (2*m+1), x^i / (i.factorial : ℝ) := by
  let a (i : ℕ) : ℝ := x^i / (i.factorial : ℝ)
  have ha (i : ℕ) : 0 ≤ a i := by unfold a; positivity
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have lim : HasSum a (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  apply le_of_tendsto lim.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (2*m+1)] with n hn
  have h1 : (∑ i ∈ Finset.range (n+1), (i:ℝ) * a i) ≤ m * (∑ i ∈ Finset.range n, a i) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    calc
      _ = x * ∑ i ∈ Finset.range n, a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        unfold a
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hp : 0 < (↑(i+1) : ℝ) := by positivity
        field_simp
      _ ≤ _ := mul_le_mul hxm le_rfl
        (Finset.sum_nonneg fun i _ => ha i) hm'.le
  have h2 : 2 * (m:ℝ) * (∑ i ∈ Finset.Ico (2*m+1) n, a i) ≤ m * (∑ i ∈ Finset.range n, a i) := by
    rw [Finset.mul_sum]
    apply le_trans _ h1
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (s := Finset.Ico (2*m+1) n)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
      (fun i _ _ => mul_nonneg (Nat.cast_nonneg i) (ha i)))
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (ha i)
    have := Finset.mem_Ico.mp hi
    exact_mod_cast (show 2*m ≤ i by omega)
  have h3 : (∑ i ∈ Finset.Ico (2*m+1) n, a i) ≤ (∑ i ∈ Finset.range n, a i) / 2 := by
    apply le_of_mul_le_mul_left _ hm'
    linarith
  change (∑ i ∈ Finset.range n, a i) ≤ 2 * ∑ i ∈ Finset.range (2*m+1), a i
  linarith [Finset.sum_range_add_sum_Ico a hn]

/-- Integrating a pointwise comparison against a nonnegative density. -/
private lemma zy50_compare {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : IsCompact B) {f u v : (Fin d → ℝ) → ℝ} {c : ℝ}
    (hf : IntegrableOn f B) (hf0 : ∀ x ∈ B, 0 ≤ f x)
    (hu : ContinuousOn u B) (hv : ContinuousOn v B)
    (h : ∀ x ∈ B, u x ≤ c * v x) :
    (∫ x in B, f x * u x) ≤ c * ∫ x in B, f x * v x := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hf.mul_continuousOn hu hB)
    ((hf.mul_continuousOn hv hB).const_mul c) hB.measurableSet ?_
  intro x hx
  change f x * u x ≤ c * (f x * v x)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h x hx) (hf0 x hx)

theorem Conjectures.TriangleLogSaving.Zy05 : (∀ (d : ℕ) (b : ℝ) (m : ℕ), 0 < b → 1 ≤ m →
let B := Set.Icc (0:(Fin d → ℝ)) 1
∀ Φ f g : (Fin d → ℝ) → ℝ, ContinuousOn Φ B →
(∀ x ∈ B, 0 ≤ Φ x ∧ Φ x ≤ (m:ℝ)*b) →
MeasureTheory.IntegrableOn f B → MeasureTheory.IntegrableOn g B →
(∀ x ∈ B, 0 ≤ f x ∧ 0 ≤ g x) →
let P := fun (m q : ℕ) (x : Fin d → ℝ) =>
  ∑ r ∈ Finset.range (2*m+1), (((q:ℝ)*Φ x/((m:ℝ)*b))^r)/(Nat.factorial r:ℝ)
let T := fun (s : ℝ) (V : (Fin d → ℝ) → ℝ) => ∫ x in B, V x * Real.exp (s*Φ x)
let M := fun (q : ℕ) (V : (Fin d → ℝ) → ℝ) => ∫ x in B, V x * P m q x
let full := fun c : ℝ => ∀ s : ℝ, 0 ≤ s → s ≤ 1/b → T s f ≤ c*T s g
let grid := fun c : ℝ => ∀ q : ℕ, q ≤ m → M q f ≤ c*M q g
∀ c : ℝ, 0 ≤ c →
  (full c → grid (2*c)) ∧ (grid c → full (2*Real.exp 1*c))) := by
  intro d b m hb hm B Φ f g hΦ hΦb hf hg hfg P T M full grid c hc
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hb' : 0 < (m:ℝ)*b := mul_pos hm' hb
  have hB : IsCompact B := isCompact_Icc
  have cp (q : ℕ) : ContinuousOn (P m q) B := by
    refine continuousOn_finsetSum _ ?_
    intro i _
    exact (((continuousOn_const.mul hΦ).div_const _).pow i).div_const _
  have ct (s : ℝ) : ContinuousOn (fun x => Real.exp (s * Φ x)) B :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hΦ)
  let a (q : ℕ) := (q:ℝ) / (m*b)
  have hq0 (q : ℕ) : 0 ≤ a q := div_nonneg (Nat.cast_nonneg _) hb'.le
  have hq1 (q : ℕ) (hq : q ≤ m) : a q ≤ 1/b := by
    apply (div_le_div_iff₀ hb' hb).mpr
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hb.le
  have low (q : ℕ) (x) (hx : x ∈ B) : P m q x ≤ Real.exp (a q * Φ x) := by
    unfold a
    rw [div_mul_eq_mul_div]
    exact Real.sum_le_exp_of_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hΦb x hx).1) hb'.le) _
  have high (q : ℕ) (hq : q ≤ m) (x) (hx : x ∈ B) :
      Real.exp (a q * Φ x) ≤ 2 * P m q x := by
    have hu : a q * Φ x ≤ m := calc
      _ ≤ a q * (m*b) := mul_le_mul_of_nonneg_left (hΦb x hx).2 (hq0 q)
      _ = q := div_mul_cancel₀ _ hb'.ne'
      _ ≤ (m:ℝ) := by exact_mod_cast hq
    have h := zy50_exp hm (mul_nonneg (hq0 q) (hΦb x hx).1) hu
    unfold a at h
    rw [div_mul_eq_mul_div] at h
    unfold a
    rw [div_mul_eq_mul_div]
    exact h
  constructor
  · intro H q hq
    have l : M q f ≤ 1 * T (a q) f :=
      zy50_compare hB hf (fun x h => (hfg x h).1) (cp q) (ct (a q))
        (by intro x hx; rw [one_mul]; exact low q x hx)
    have u : T (a q) g ≤ 2 * M q g :=
      zy50_compare hB hg (fun x h => (hfg x h).2) (ct (a q)) (cp q) (high q hq)
    rw [one_mul] at l
    exact l.trans ((H _ (hq0 q) (hq1 q hq)).trans
      ((mul_le_mul_of_nonneg_left u hc).trans_eq (by ring)))
  · intro H s hs hsb
    -- Rounding down costs at most one in the exponent throughout the box.
    let q : ℕ := ⌊s * (m*b)⌋₊
    have hq : q ≤ m := Nat.floor_le_of_le (by
      calc
        _ ≤ 1 / b * (m*b) := mul_le_mul_of_nonneg_right hsb hb'.le
        _ = (m:ℝ) := by field_simp)
    have hle : a q ≤ s := (div_le_iff₀ hb').mpr (Nat.floor_le (mul_nonneg hs hb'.le))
    have l : T s f ≤ 2 * Real.exp 1 * M q f := by
      refine zy50_compare hB hf (fun x h => (hfg x h).1) (ct s) (cp q) ?_
      intro x hx
      have hs1 : (s - a q) * Φ x ≤ 1 := by
        apply le_trans (mul_le_mul_of_nonneg_left (hΦb x hx).2 (sub_nonneg.mpr hle))
        rw [sub_mul, show a q * (m*b) = (q:ℝ) from div_mul_cancel₀ _ hb'.ne']
        have h : s * (m*b) < (q:ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
      calc
        _ ≤ Real.exp (1 + a q * Φ x) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 * Real.exp (a q * Φ x) := Real.exp_add _ _
        _ ≤ Real.exp 1 * (2 * P m q x) :=
          mul_le_mul_of_nonneg_left (high q hq x hx) (Real.exp_pos _).le
        _ = _ := by ring
    have u : M q g ≤ 1 * T s g := by
      refine zy50_compare hB hg (fun x h => (hfg x h).2) (cp q) (ct s) ?_
      intro x hx
      rw [one_mul]
      exact (low q x hx).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hle (hΦb x hx).1))
    rw [one_mul] at u
    rw [mul_assoc]
    exact l.trans (mul_le_mul_of_nonneg_left
      ((H q hq).trans (mul_le_mul_of_nonneg_left u hc)) (by positivity))
