import Conjectures.TriangleLogSaving.Zn06.Early

/- Convolution powers of a compact trial density provide exponential suppression
   beyond the frequency threshold. A fixed smooth last factor controls higher moments. -/
noncomputable section
open MeasureTheory Filter ZE
open scoped Real ContDiff
namespace OneSide

def rise (δ r : ℝ) := (1+δ)*((1+δ)*r/(1-3*δ)+δ)

structure Shape (δ r T u a : ℝ) (g w : ℝ → ℝ) : Prop where
  law : Law w (1/a)
  cost : T * charge w ≤ rise δ r * Real.log T
  full : ∀ y : ℝ, ‖lap w (point 0 y)‖ ≤ ‖lap g (point 0 (y/T))‖
  high : ∀ y : ℝ, (1-3*δ)*T ≤ |y| →
    ‖lap w (point 0 y)‖ ≤ 1/(T^2*u^8) * ‖lap g (point 0 (y/T))‖

variable {δ r T u a R S M : ℝ} {n : ℕ} {f g : ℝ → ℝ}

lemma law_powers (hf : Law f R) (hg : Law g S) (j : ℕ) :
    ∃ w, Law w (j*R+S) ∧ mean w = j*mean f + mean g ∧
      ∀ z, lap w z = lap f z ^ j * lap g z := by
  induction j with
  | zero => exact ⟨g,by simpa using hg, by simp,fun _ => by simp⟩
  | succ j ih =>
    obtain ⟨w,hw,hm,hz⟩ := ih
    refine ⟨_,?_,mean_conv hf hw |>.trans ?_,fun z => ?_⟩
    · rw [Nat.cast_succ,show ((j:ℝ)+1)*R+S = R+(j*R+S) by ring]
      exact hf.conv hw
    · rw [hm,Nat.cast_succ]; ring
    rw [lap_conv (hf.toBox.lap_int _) (hw.toBox.lap_int _),hz,pow_succ]
    ring

lemma Law.short_pay (h : Law f (1/a)) (ha : 1 ≤ a) (hd : 1/a ≤ δ) :
    charge f ≤ (1+δ)/2 * mean f := by
  have ha' : 0 < a := by linarith
  have hi := paid_int (h.toBox.fast 2) h.pp
  rw [charge,← h.pp.2.2,← integral_sub hi h.int,h.pp.2.2,mean,← integral_const_mul]
  refine integral_mono (hi.sub h.int) (h.toBox.moment.int.const_mul _) (fun x => ?_)
  dsimp only [paid]
  rcases lt_or_ge x 0 with hx|hx
  · simp [h.pos _ hx]
  rcases lt_or_ge (1/a) |x| with hy|hy
  · simp [h.supp _ hy]
  rw [abs_of_nonneg hx] at hy
  have h1 : x/2 ≤ 1 := by linarith [(div_le_one ha').mpr ha]
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |x/2| ≤ 1 by rw [abs_of_nonneg (by positivity)]; exact h1))).2
  have hp : Real.exp (x/2)-1 ≤ (1+δ)/2*x := by
    nlinarith [mul_le_mul_of_nonneg_left (hy.trans hd) hx]
  rw [← sub_one_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (h.pp.1 _)

private lemma power_est (h : Size δ T u a n) {j : ℕ}
    (hj : (2+2*δ)*Real.log T ≤ j*M) :
    Real.exp (-M)^j ≤ 1/(T^2*u^8) := by
  have hu := h.up
  have ht := h.tp
  rw [← Real.exp_nat_mul,one_div,← Real.exp_log (by positivity : 0 < T^2*u^8),← Real.exp_neg,
    Real.exp_le_exp,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith [h.log]

private lemma powers_at (h : Size δ T u a n) (hd : 0 < δ) (hd' : δ ≤ 1/8)
    (hf : Law f R) (hg : Law g 2)
    (hy : ∀ y : ℝ, 1 ≤ |y| → ‖lap f (point 0 y)‖ ≤ Real.exp (-M))
    {j : ℕ} (hj : (2+2*δ)*Real.log T ≤ j*M)
    (hs : (j:ℝ)*R/(1-3*δ)+2 ≤ u)
    (hm : (j:ℝ)*mean f/(1-3*δ)+2 ≤ 2*((1+δ)*r/(1-3*δ)+δ)*Real.log T)
    (hδ : 1/a ≤ δ) :
    ∃ w, Shape δ r T u a g w := by
  let b := (1-3*δ)*T
  have ht := h.tp
  have ha := h.ap
  have he : 0 < 1-3*δ := by linarith
  have hb : 0 < b := mul_pos he ht
  have h₁ := hf.scale hb
  have h₂ := hg.scale ht
  obtain ⟨w,hw,hm',hh⟩ := law_powers h₁ h₂ j
  have hw' : Law w (1/a) := by
    refine ⟨⟨hw.cont,fun x hx => hw.supp x (lt_of_le_of_lt ?_ hx)⟩,hw.pos,hw.pp⟩
    calc
      _ = ((j:ℝ)*R/(1-3*δ)+2)/T := by unfold b; field_simp
      _ ≤ u/T := div_le_div_of_nonneg_right hs ht.le
      _ = 1/a := by rw [← h.rel]; have := h.up; field_simp
  have hz (y : ℝ) :
      ‖lap w (point 0 y)‖ =
        ‖lap f (point 0 (y/b))‖^j * ‖lap g (point 0 (y/T))‖ := by
    rw [hh,lap_dil hb,lap_dil ht,point_div,point_div,norm_mul,norm_pow]
  refine ⟨w,hw',?_,fun y => ?_,fun y hq => ?_⟩
  · apply (mul_le_mul_of_nonneg_left (hw'.short_pay (by linarith [h.le,h.big]) hδ) ht.le).trans
    rw [hm',mean_dil hb,mean_dil ht]
    calc
      _ ≤ (1+δ)/2 * (j*mean f/(1-3*δ)+2) := by
        apply le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (div_le_div_of_nonneg_right hg.mean_le ht.le)) (by positivity)) ht.le)
        exact le_of_eq (by unfold b; field_simp)
      _ ≤ (1+δ)/2 * (2*((1+δ)*r/(1-3*δ)+δ)*Real.log T) := by gcongr
      _ = _ := by unfold rise; ring
  · rw [hz]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (hf.cap _ (point_re _ _)))
  rw [hz]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans _ (power_est h hj)
  exact pow_le_pow_left₀ (norm_nonneg _) (hy _ (by rw [abs_div,abs_of_pos hb,le_div_iff₀ hb,one_mul]; exact hq)) _

theorem shapes (hd : 0 < δ) (hd' : δ ≤ 1/8) (hr : r ∈ rates)
    (hg : Law g 2) (hn : 2 ≤ n) :
    ∀ᶠ u : ℝ in atTop, ∀ T a, Size δ T u a n → ∃ w, Shape δ r T u a g w := by
  obtain ⟨f,R,M,hf,hM,hm,hq⟩ := hr
  have he : 0 < 1-3*δ := by linarith
  have hR : 0 ≤ R := hf.mean_nonneg.trans hf.mean_le
  let D := 5*R/M/(1-3*δ)+2
  have ht := tendsto_pow_atTop (α := ℝ) (by omega : n ≠ 0)
  have hl := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_logs n 1 D,hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop M),hl.eventually (eventually_ge_atTop ((R/(1-3*δ)+2)/δ)),
    eventually_ge_atTop (1/δ)] with u hu hl hM' hv hd'' T a h
  change 1 ≤ Real.log (u^n) at hl
  change M ≤ Real.log (u^n) at hM'
  change _ ≤ Real.log (u^n) at hv
  rw [← h.pow] at hu hl hM' hv
  rw [pow_one] at hu
  have hl' := h.tl
  let j := ⌈(2+2*δ)*Real.log T/M⌉₊
  have hj : (2+2*δ)*Real.log T/M ≤ j := Nat.le_ceil _
  have hj' : (j:ℝ) < (2+2*δ)*Real.log T/M + 1 := Nat.ceil_lt_add_one (by positivity)
  refine powers_at h hd hd' hf hg hq ((div_le_iff₀ hM).mp hj) ?_ ?_ ?_
  · have hh : (j:ℝ) ≤ 5*Real.log T/M := by
      apply hj'.le.trans
      field_simp
      nlinarith
    apply le_trans _ hu
    calc
      _ ≤ 5*Real.log T/M *R/(1-3*δ)+2*Real.log T := by
        exact add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh hR) he.le) (by linarith)
      _ = _ := by unfold D; ring
  · have hh : (j:ℝ)*mean f ≤ (2+2*δ)*Real.log T*r + R := by
      calc
        _ ≤ ((2+2*δ)*Real.log T/M+1)*mean f :=
          mul_le_mul_of_nonneg_right hj'.le hf.mean_nonneg
        _ ≤ (2+2*δ)*Real.log T/M*(r*M)+R := by
          rw [add_mul,one_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) hf.mean_le
        _ = _ := by field_simp
    apply (add_le_add (div_le_div_of_nonneg_right hh he.le) (le_refl 2)).trans
    rw [add_div]
    have h' := (div_le_iff₀ hd).mp hv
    rw [show 2*((1+δ)*r/(1-3*δ)+δ)*Real.log T =
      (2+2*δ)*Real.log T*r/(1-3*δ) + 2*Real.log T*δ by ring]
    linarith [mul_pos hl' hd]
  · exact (div_le_comm₀ h.ap hd).mpr (hd''.trans h.le)

end OneSide
