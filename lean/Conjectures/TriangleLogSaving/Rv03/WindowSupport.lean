import Conjectures.TriangleLogSaving.Rv03.WindowMeas

open Filter Metric MeasureTheory Set Mesh12.Jensen
open scoped Topology Classical
noncomputable section
namespace TriangleRv03.Window

variable {K j : ℕ} {t E L : ℝ} {z : ℂ}

private theorem cut_nn (x : ℝ) : 0 ≤ cut x := by
  unfold cut
  split_ifs <;> positivity

private theorem cut_le (x : ℝ) : cut x ≤ 1 := by
  unfold cut
  split_ifs
  · exact le_rfl
  · exact Real.cos_sq_le_one _
  · exact zero_le_one

private theorem cut_supp {x : ℝ} (hx : cut x ≠ 0) : |x| ≤ 2 := by
  unfold cut at hx
  split_ifs at hx with h h'
  · exact h.trans (by norm_num)
  · exact h'.le
  · contradiction

private def bump (x : ℝ) : ℝ :=
  if |x| < 1 then Real.cos (Real.pi*x/2)^2 else 0

private theorem bump_nn (x : ℝ) : 0 ≤ bump x := by
  unfold bump
  split <;> positivity

private theorem bump_le (x : ℝ) : bump x ≤ 1 := by
  unfold bump
  split
  · exact Real.cos_sq_le_one _
  · exact zero_le_one

private def center (K : ℕ) (t E : ℝ) (j : ℕ) := t + ((j:ℝ)+1/2)*(E/K)

private theorem wt_supp (hl : 0 < E/K) (hz : wt K t E L j z ≠ 0) :
    |z.re - center K t E j| ≤ E/K ∧ |L*z.im| ≤ 2 := by
  let x := (z.re - center K t E j) / (E/K)
  change ((bump x * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z) ≠ 0 at hz
  have h : |x| < 1 := by
    by_contra hn
    rw [bump,ite_eq_right hn,zero_mul,Complex.ofReal_zero,zero_mul] at hz
    contradiction
  refine ⟨?_, cut_supp (fun he => hz (by rw [he,mul_zero,Complex.ofReal_zero,zero_mul]))⟩
  dsimp [x] at h
  rw [abs_div,abs_of_pos hl,div_lt_iff₀ hl,one_mul] at h
  exact h.le

theorem wtSq_support (hz : wtSq K t E L j z ≠ 0) : wt K t E L j z ≠ 0 :=
  fun he => hz (by simp [wtSq,he])

private theorem protected_sheet (hL : 100 ≤ L) (hl : 4 ≤ E/K) {u : ℂ → ℂ}
    (hu : ∀ z : ℂ, u z ≠ 0 → |z.re-center K t E j| ≤ 2*(E/K) ∧ |L*z.im| ≤ 4) :
    Buffered (sheet K t E L j) u := by
  have hL' : 0 < L := by linarith
  refine ⟨1/L, by positivity, ?_⟩
  intro z hz y hy
  obtain ⟨hx,hi⟩ := hu z hz
  have hd : ‖y-z‖ ≤ 1/L := mem_closedBall_iff_norm.mp hy
  have ha : |y.re-z.re| ≤ 1/L := (Complex.abs_re_le_norm (y-z)).trans hd
  have hb : |y.im-z.im| ≤ 1/L := (Complex.abs_im_le_norm (y-z)).trans hd
  change |y.re-center K t E j| ≤ 3*(E/K) ∧ |L*y.im| ≤ 5
  constructor
  · have h₁ : 1/L ≤ 1 := (div_le_iff₀ hL').mpr (by linarith)
    calc
      |y.re-center K t E j| = |(y.re-z.re)+(z.re-center K t E j)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  · have hd' : |L*(y.im-z.im)| ≤ 1 := by
      rw [abs_mul,abs_of_pos hL',mul_comm]
      exact (le_div_iff₀ hL').mp hb
    calc
      |L*y.im| = |L*(y.im-z.im)+L*z.im| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem buffered_all (hL : 100 ≤ L) (hl : 4 ≤ E/K) :
    Buffered (sheet K t E L j) (wt K t E L j) ∧
    Buffered (sheet K t E L j) (wtSq K t E L j) ∧
    Buffered (sheet K t E L j) (dome K t E L j) := by
  have hl' : 0 < E/K := by linarith
  have hw := fun (z : ℂ) (hz : wt K t E L j z ≠ 0) => wt_supp hl' hz
  have h : Buffered (sheet K t E L j) (wt K t E L j) := by
    refine protected_sheet hL hl fun z hz => ?_
    obtain ⟨ha,hb⟩ := hw z hz
    exact ⟨by linarith,by linarith⟩
  refine ⟨h,?_,?_⟩
  · obtain ⟨ρ,hρ,h⟩ := h
    exact ⟨ρ,hρ,fun z hz => h z (wtSq_support hz)⟩
  · refine protected_sheet hL hl fun z hz => ?_
    change ((cut ((z.re - center K t E j)/(E/K)) * cut (L*z.im/2) : ℝ) : ℂ) ≠ 0 at hz
    have ha := cut_supp (x := (z.re - center K t E j)/(E/K))
      (fun he => hz (by rw [he,zero_mul,Complex.ofReal_zero]))
    have hb := cut_supp (x := L*z.im/2) (fun he => hz (by rw [he,mul_zero,Complex.ofReal_zero]))
    rw [abs_div,abs_of_pos hl',div_le_iff₀ hl'] at ha
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
    exact ⟨ha,by linarith⟩

theorem interior_trim (hl : 0 < E/K) (hj : 1 ≤ j) (hj' : j+1 < K)
    {u : ℂ → ℂ} (hu : ∀ z, u z ≠ 0 → wt K t E L j z ≠ 0) : trim t E u = u := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have he : (K:ℝ)*(E/K) = E := mul_div_cancel₀ _ hk.ne'
  funext z
  by_cases hz : u z = 0
  · simp [trim,hz]
  obtain ⟨ha,hb⟩ := abs_le.mp (wt_supp hl (hu z hz)).1
  unfold center at ha hb
  apply ite_eq_left
  constructor
  · linarith only [ha,hl,mul_le_mul_of_nonneg_right hjr hl.le]
  · have hjk : (j:ℝ)+2 ≤ K := by exact_mod_cast (show j+2 ≤ K by omega)
    linarith only [hb,hl,he,mul_le_mul_of_nonneg_right hjk hl.le]

theorem trace_trim (hl : 0 < E/K) (hb : Buffered (sheet K t E L j) (wt K t E L j))
    {u : ℂ → ℂ} (hu : ∀ z, u z ≠ 0 → wt K t E L j z ≠ 0) (f : ℂ → ℂ) :
    (∑ᶠ z ∈ strip t E L f, (analyticOrderNatAt f z : ℂ) * u z) =
      trace (sheet K t E L j) (trim t E u) f := by
  unfold trace
  rw [finsum_mem_def]
  congr 1
  funext z
  by_cases hz : u z = 0
  · simp [indicator,trim,hz]
  have hs := hb.support (Function.mem_support.mpr (hu z hz))
  have hi := (wt_supp hl (hu z hz)).2
  by_cases hf : f z = 0
  · by_cases hp : t < z.re ∧ z.re < t+E
    · have hstrip : z ∈ strip t E L f := ⟨hp.1,hp.2,hi,hf⟩
      simp [trim,hp,hstrip,hs]
    · have hstrip : z ∉ strip t E L f := fun h => hp ⟨h.1,h.2.1⟩
      simp [trim,hp,hstrip,hs]
  · have h0 : analyticOrderNatAt f z = 0 :=
      Classical.byContradiction fun hn => hf (apply_eq_zero_of_analyticOrderNatAt_ne_zero hn)
    simp [indicator,h0]

theorem W_eq (hl : 0 < E/K) (hb : Buffered (sheet K t E L j) (wt K t E L j))
    (f : ℂ → ℂ) :
    W K t E L j f = trace (sheet K t E L j) (trim t E (wt K t E L j)) f :=
  trace_trim hl hb (fun _ h => h) f

theorem D_eq (hl : 0 < E/K) (hb : Buffered (sheet K t E L j) (wt K t E L j))
    (f : ℂ → ℂ) (hf : (strip t E L f).Finite) :
    (D K t E L j f : ℂ) = trace (sheet K t E L j) (trim t E (wtSq K t E L j)) f := by
  rw [← trace_trim hl hb (fun _ h => wtSq_support h) f,D,
    finsum_mem_eq_finite_toFinset_sum _ hf,finsum_mem_eq_finite_toFinset_sum _ hf]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,wtSq]

def price := Real.exp 2 + (Real.exp 2)^2

theorem price_pos : 0 < price := by unfold price; positivity

private theorem wt_norm (hl : 0 < E/K) (hz : wt K t E L j z ≠ 0) :
    ‖wt K t E L j z‖ ≤ Real.exp 2 := by
  have hi := (wt_supp hl hz).2
  let x := (z.re - center K t E j) / (E/K)
  change ‖((bump x * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)‖ ≤ _
  have hp := mul_nonneg (bump_nn x) (cut_nn (L*z.im))
  have h1 := mul_le_mul (bump_le x) (cut_le (L*z.im)) (cut_nn _) zero_le_one
  rw [one_mul] at h1
  have he : (Complex.I * (L:ℂ) * z).re = -(L*z.im) := by simp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,Complex.norm_exp,he]
  exact (mul_le_of_le_one_left (by positivity) h1).trans
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans hi))

private theorem dominate (hl : 0 < E/K) (z : ℂ) :
    ‖trim t E (wt K t E L j) z‖ + ‖trim t E (wtSq K t E L j) z‖ ≤
      price * (dome K t E L j z).re := by
  have hd : 0 ≤ (dome K t E L j z).re := mul_nonneg (cut_nn _) (cut_nn _)
  by_cases hz : wt K t E L j z = 0
  · simpa [trim,wtSq,hz] using mul_nonneg price_pos.le hd
  obtain ⟨ha,hb⟩ := wt_supp hl hz
  have hx : |(z.re-center K t E j)/(E/K)| ≤ 1 := by
    rw [abs_div,abs_of_pos hl,div_le_iff₀ hl,one_mul]
    exact ha
  have hy : |L*z.im/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hd' : (dome K t E L j z).re = 1 := by
    change cut ((z.re-center K t E j)/(E/K)) * cut (L*z.im/2) = 1
    rw [cut,ite_eq_left hx,cut,ite_eq_left hy,one_mul]
  rw [hd',mul_one]
  by_cases hp : t < z.re ∧ z.re < t+E
  · simp only [trim,ite_eq_left hp,wtSq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sq_nonneg ‖wt K t E L j z‖)]
    have h := wt_norm hl hz
    exact add_le_add h (pow_le_pow_left₀ (norm_nonneg _) h 2)
  · simpa [trim,hp] using price_pos.le

theorem endpoint_bound (hl : 0 < E/K) {f : ℂ → ℂ}
    (hs : IsCompact (sheet K t E L j)) (hf : good (sheet K t E L j) f) :
    ‖trace (sheet K t E L j) (trim t E (wt K t E L j)) f‖ +
      ‖trace (sheet K t E L j) (trim t E (wtSq K t E L j)) f‖ ≤
        price * ‖trace (sheet K t E L j) (dome K t E L j) f‖ := by
  obtain ⟨s,he⟩ := roots hs hf
  simp only [trace_sum he]
  refine (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) price_pos.le)
  rw [← Finset.sum_add_distrib,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  simp only [norm_mul,Complex.norm_natCast,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,← mul_add]
  rw [mul_left_comm price]
  exact mul_le_mul_of_nonneg_left (dominate hl z) (Nat.cast_nonneg _)

end TriangleRv03.Window
