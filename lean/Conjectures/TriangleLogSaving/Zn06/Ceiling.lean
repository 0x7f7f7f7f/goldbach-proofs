import Conjectures.TriangleLogSaving.Zn06.Normalize
import Conjectures.TriangleLogSaving.Zn06.Floor

noncomputable section
open MeasureTheory Filter ZE
namespace OneSide

variable {T u δ a C r : ℝ} {n m : ℕ} {g w p b : ℝ → ℝ} {B : ℂ → ℂ}

private lemma adjust (h : Size δ T u a n) (hd : 0 < δ) (hu : 32*toll/δ ≤ u)
    (hr : Reserve T b) (hw : Shape δ r T u a g w) (hb : Barrier δ T C m B)
    (hp : Patch T B (mask δ T a) w p)
    (hv : Ripple T a (amp T u) (residual w (mask δ T a))) :
    ∃ v ∈ Causal.values T, ratio T v ≤ rise δ r + δ := by
  let f := residual w (mask δ T a)
  let s := fun x => echo f x + p x + dose T u * b x
  have he := echo_fast h hv
  have hd' := dose_pos h.tp h.up
  have h₁ : fast 2 s := fast_add (fast_add he hp.fast) (fast_scale hr.fast hd')
  have h₂ : Causal.posSupp s := by
    intro x hx
    have hz : x < 1/4 := by linarith
    simp only [s,f,hp.left x hz,echo_zero hv.box (by linarith [h.big,h.le]) hz,
      hr.pos x hx,mul_zero,add_zero]
  have h₃ : ∀ x, 0 ≤ s x := by
    intro x
    have hx := (abs_le.mp (reserve_bound h hr hp hv x)).1
    exact neg_le_iff_add_nonneg.mp hx
  have h₄ : Van T (fun x => w x + s x) := by
    have hh := glued h.tp h.ap hw.law (k := mask δ T a) (window_box h.ap _) hb hp he
    have hi := hh.add (hr.zero.scale (dose T u))
      (fast_add (hw.law.toBox.fast 2) (fast_add he hp.fast)) (fast_scale hr.fast hd')
    simpa only [s,f,add_assoc] using hi
  have h₅ : (∫ x, paid s x) ≤ 2*dose T u * (8*Real.log T) := by
    have hl (x : ℝ) : paid s x ≤ 2*dose T u * paid b x := by
      have hx := (abs_le.mp (reserve_bound h hr hp hv x)).2
      unfold paid s f
      rw [mul_left_comm (2*dose T u)]
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    apply (integral_mono (fast_paid h₁) ((fast_paid hr.fast).const_mul _) hl).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hr.cost (by positivity)
  obtain ⟨v,hv',hx⟩ := normalize hw.law h₁ h₂ h₃ h₄
  refine ⟨v,hv',?_⟩
  rw [ratio,div_le_iff₀ h.tl,add_mul]
  apply (mul_le_mul_of_nonneg_left hx h.tp.le).trans
  rw [mul_add]
  exact add_le_add hw.cost ((mul_le_mul_of_nonneg_left h₅ h.tp.le).trans (reserve_cost h hd hu))

theorem rate_upper (hr : r ∈ rates) (hd : 0 < δ) (hd' : δ ≤ 1/8) :
    ∀ᶠ T : ℝ in atTop, ∃ v ∈ Causal.values T, ratio T v ≤ rise δ r + δ := by
  obtain ⟨C,hC,m,hb⟩ := barriers hd
  obtain ⟨n,hn,hN⟩ := choose_power hd
  obtain ⟨g,hg,hs⟩ := smooth_law
  apply eventually_size hn hN
  have ht := tendsto_pow_atTop (α := ℝ) (by omega : n ≠ 0)
  filter_upwards [ht.eventually hb,ht.eventually reserves,shapes hd hd' hr hg hn,
    ripple (r := r) hd hd' hg hs n,stopband hd hd' n (m+1),eventually_ge_atTop (32*toll/δ),
    eventually_ge_atTop (gain C * (16*Real.exp 5))] with u hB hR hW hv hh hu he T a h
  rw [← h.pow] at hB hR
  obtain ⟨B,hb⟩ := hB
  obtain ⟨b,hr'⟩ := hR
  obtain ⟨w,hw⟩ := hW T a h
  have hs' := seam_bound h hC hd hd' hb hw.law he (hh T a h)
  obtain ⟨p,hp⟩ := patch_exists (by linarith [h.ut,h.big]) h.ap hb hw.law hs'
  exact adjust h hd hu hr' hw hb hp (hv T a h w hw)

end OneSide
