import Conjectures.TriangleLogSaving.Zk02.Upper
import Conjectures.TriangleLogSaving.Zk02.Moment

/- The lower bound for cost adapts our ZK01 Lift argument (allezgavin). -/
noncomputable section
open MeasureTheory Filter ZE
open scoped Real
namespace StableZ

private lemma levels_below (T : ℝ) : BddBelow (levels T) := by
  refine ⟨0, ?_⟩
  rintro y ⟨f,hf,rfl⟩
  have hp := hf.2.1
  have hc : 1 ≤ cost f := by
    refine hp.2.2.symm.le.trans (integral_mono hp.2.1 (nCostInt hf.1) ?_)
    intro x
    exact le_mul_of_one_le_left (hp.1 x) (Real.one_le_cosh _)
  exact mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hc)

private lemma coarse {f : ℝ → ℝ} (hp : prob f) (u t : ℝ) (ht : |t| ≤ 1) :
    |cf f u - G t| ≤ 4 := by
  have hc : |cf f u| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono (cfInt hp u).abs hp.2.1 ?_).trans_eq hp.2.2)
    intro x
    change |Real.cos (u*x)*f x| ≤ f x
    rw [abs_mul, abs_of_nonneg (hp.1 x)]
    exact mul_le_of_le_one_left (hp.1 _) (Real.abs_cos_le_one _)
  have ha : |(1-|t|)*Real.cos (π*t)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr ht) (Real.abs_cos_le_one _)).trans
      (sub_le_self _ (abs_nonneg _))
  have hb : |Real.sin (π*|t|)/π| ≤ 1 := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    linarith [Real.abs_sin_le_one (π*|t|), Real.pi_gt_three]
  refine (abs_sub _ _).trans ?_
  unfold G
  linarith [abs_add_le ((1-|t|)*Real.cos (π*t)) (Real.sin (π*|t|)/π)]

private lemma sample_scale {L E C : ℝ} (hL : 1 ≤ L) (hE : 0 < E) (hC : 0 < C)
    (he : 1 < (L+1)*E) :
    C / Real.sqrt L ≤ (2*C+20) * Real.sqrt E := by
  have hl : 0 < L := by linarith
  have hle : 1 ≤ 4*(E*L) := by nlinarith
  have hs : 1 ≤ 2*Real.sqrt E*Real.sqrt L := by
    have hsq : 1 ≤ (2*Real.sqrt E*Real.sqrt L)^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt hl.le]
      linarith
    nlinarith [show 0 ≤ 2*Real.sqrt E*Real.sqrt L by positivity]
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hs hC.le,
    show 0 ≤ Real.sqrt E*Real.sqrt L by positivity]

theorem limit (hg : ∀ B : ℝ, 1 ≤ B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ L : ℕ, 6 ≤ L → (L:ℝ) ≤ Real.log T →
    ∀ f : ℝ → ℝ, Tail T f → Y T f ≤ π^2/8+B/(L:ℝ) → ∀ t : ℝ, |t| ≤ 1 →
    |cf f (t*T) - G t| ≤ C / Real.sqrt (L:ℝ)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
    ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    ∃ b : ℝ, (levels T).Nonempty ∧ IsGLB (levels T) b ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ f, Tail T f → Y T f ≤ b + ε →
    ∀ t : ℝ, |t| ≤ 1 → |cf f (t*T) - G t| ≤ C*(ε+1/Real.log T)^α := by
  obtain ⟨A,hA,hu⟩ := upper
  obtain ⟨C,hC,hs⟩ := hg (A+1) (by linarith)
  obtain ⟨T₀,h₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2:ℝ)).and (hu.and hs))
  refine ⟨2*C+20, 1/2, by positivity, by norm_num, T₀, (h₀ T₀ le_rfl).1, ?_⟩
  intro T hT
  obtain ⟨ht,⟨y,hy,hy'⟩,hsT⟩ := h₀ T hT
  have hl : 0 < Real.log T := Real.log_pos (by linarith)
  have hn : (levels T).Nonempty := ⟨y,hy⟩
  have hb : sInf (levels T) ≤ π^2/8 + A/Real.log T :=
    (csInf_le (levels_below T) hy).trans hy'
  refine ⟨sInf (levels T),hn,isGLB_csInf hn (levels_below T),?_⟩
  intro ε hε _ f hf hY t ht'
  let E := ε+1/Real.log T
  have hE : 0 < E := by unfold E; positivity
  let L := ⌊1/E⌋₊
  have hL : (L:ℝ) ≤ 1/E := Nat.floor_le (by positivity)
  have hL' : 1/E < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have he := (div_lt_iff₀ hE).mp hL'
  rw [← Real.sqrt_eq_rpow]
  by_cases h6 : 6 ≤ L
  · have h1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hpos : 0 < (L:ℝ) := by linarith
    have heL : E ≤ 1/(L:ℝ) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact (le_div_iff₀ hE).mp hL
    have hlog : (L:ℝ) ≤ Real.log T := by
      have h' : 1/Real.log T ≤ 1/(L:ℝ) := (le_add_of_nonneg_left hε.le).trans heL
      rw [div_le_div_iff₀ hl hpos, one_mul, one_mul] at h'
      exact h'
    have hY' : Y T f ≤ π^2/8+(A+1)/(L:ℝ) := by
      have ha : A/Real.log T ≤ A/(L:ℝ) := by gcongr
      have hε' : ε ≤ 1/(L:ℝ) := (le_add_of_nonneg_right (by positivity : 0 ≤ 1/Real.log T)).trans heL
      rw [add_div]
      linarith
    exact (hsT L h6 hlog f hf hY' t ht').trans (sample_scale h1 hE hC he)
  · have h5 : (L:ℝ) ≤ 5 := by exact_mod_cast (show L ≤ 5 by omega)
    have h6E : 1 ≤ 6*E := by nlinarith
    have hsqrt : 1/5 ≤ Real.sqrt E := by
      nlinarith [Real.sq_sqrt hE.le, Real.sqrt_nonneg E]
    refine (coarse hf.2.1 _ _ ht').trans ?_
    change 4 ≤ (2*C+20) * Real.sqrt E
    linarith [mul_nonneg hC.le (Real.sqrt_nonneg E)]

end StableZ
