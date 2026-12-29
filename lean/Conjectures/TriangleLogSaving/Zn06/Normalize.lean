import Conjectures.TriangleLogSaving.Zn06.Reserve

noncomputable section
open MeasureTheory Filter ZE
namespace OneSide

variable {T R u δ a C : ℝ} {n m : ℕ} {w f p r : ℝ → ℝ} {B : ℂ → ℂ}

lemma normalize (hw : Law w R) (hf : fast 2 f) (hp : Causal.posSupp f)
    (hn : ∀ x, 0 ≤ f x) (hv : Van T (fun x => w x + f x)) :
    ∃ v ∈ Causal.values T, v ≤ charge w + (∫ x, paid f x) := by
  let F x := w x + f x
  let M := ∫ x, F x
  have hh : fast 2 F := fast_add (hw.toBox.fast 2) hf
  have hl (x : ℝ) : 0 ≤ F x := add_nonneg (hw.pp.1 x) (hn x)
  have hM : 1 ≤ M := by
    unfold M F
    rw [integral_add hw.int (fast_int hf),hw.pp.2.2]
    exact le_add_of_nonneg_right (integral_nonneg hn)
  have hM' : 0 < M := by linarith
  let g x := M⁻¹ * F x
  have hg : fast 2 g := fast_scale hh (inv_pos.mpr hM')
  have h : Proper T g := by
    refine ⟨hg,⟨fun x => mul_nonneg (inv_pos.mpr hM').le (hl x),fast_int hg,?_⟩,
      fun x hx => ?_,(hv.scale M⁻¹).kill hg⟩
    · unfold g
      rw [integral_const_mul]
      exact inv_mul_cancel₀ hM'.ne'
    simp [g,F,hw.pos x hx,hp x hx]
  refine ⟨_,h.mem,?_⟩
  have he (x : ℝ) : paid g x = M⁻¹ * paid F x := by unfold g paid; ring
  have hq : (∫ x, paid g x) ≤ (∫ x, paid F x) := by
    simp_rw [he,integral_const_mul]
    exact mul_le_of_le_one_left (integral_nonneg
      (fun y => mul_nonneg (Real.exp_pos _).le (hl _))) (inv_le_one_of_one_le₀ hM)
  have hh' (x : ℝ) : paid F x = paid w x + paid f x := mul_add _ _ _
  simp_rw [hh',integral_add (fast_paid (hw.toBox.fast 2)) (fast_paid hf)] at hq
  unfold charge
  linarith

def toll := 12*Real.exp 11+Real.exp 1

def dose (T u : ℝ) := 2*toll/(T*u^5)

lemma toll_pos : 0 < toll := by unfold toll; positivity
lemma dose_pos (ht : 0 < T) (hu : 0 < u) : 0 < dose T u := by
  have := toll_pos
  unfold dose
  positivity

lemma reserve_bound (h : Size δ T u a n) (hr : Reserve T r)
    (hp : Patch T B (mask δ T a) w p)
    (hv : Ripple T a (amp T u) f) (x : ℝ) :
    |echo f x+p x| ≤ dose T u * r x := by
  have hu := h.up
  have ht := h.tp
  have ha := h.ap
  have hd := dose_pos ht hu
  rcases lt_or_ge x (1/4) with hx|hx
  · rw [echo_zero hv.box (by linarith [h.big,h.le]) hx,hp.left _ hx,add_zero,abs_zero]
    exact mul_nonneg hd.le (hr.nn _)
  have he : 1/T^4 ≤ 1/(T*u^5) := by
    have hh : u^2 ≤ T := by rw [← h.rel,sq]; exact mul_le_mul_of_nonneg_right h.le hu.le
    have hl : u^5 ≤ T^3 :=
      (pow_le_pow_right₀ (by linarith [h.big] : 1 ≤ u) (by decide : 5 ≤ 6)).trans
        (by rw [show u^6 = (u^2)^3 by ring]; gcongr)
    apply one_div_le_one_div_of_le (by positivity)
    rw [show T^4 = T*T^3 by ring]
    gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_left (hr.lower x hx) hd.le)
  apply (abs_add_le _ _).trans
  have hA : 0 ≤ amp T u := by unfold amp; positivity
  apply (add_le_add (echo_bound h hv hA _) (hp.small x)).trans
  have hl := (cover_pos ht x).le
  rw [← add_mul,show dose T u * (cover T x / 2) = dose T u/2 * cover T x by ring]
  apply mul_le_mul_of_nonneg_right _ hl
  have hm : Real.exp 1/T^4 ≤ Real.exp 1/(T*u^5) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he (Real.exp_pos 1).le
  apply (add_le_add le_rfl hm).trans_eq
  unfold dose toll amp
  field_simp

lemma reserve_cost (h : Size δ T u a n) (hd : 0 < δ) (hu : 32*toll/δ ≤ u) :
    T * (2*dose T u * (8*Real.log T)) ≤ δ*Real.log T := by
  have ht := h.tp
  have hp := h.up
  have hl := h.tl
  have he : 32*toll ≤ u^5*δ := (div_le_iff₀ hd).mp
    (hu.trans (le_self_pow₀ (by linarith [h.big]) (by decide)))
  unfold dose
  field_simp
  linarith

end OneSide
