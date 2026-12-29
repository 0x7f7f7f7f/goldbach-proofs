import Conjectures.TriangleLogSaving.Zn06.Dual

noncomputable section
open MeasureTheory ZE Filter Finset
open scoped Topology
namespace OneSide

def paid (f : ℝ → ℝ) (x : ℝ) := Real.exp (x/2)*f x

lemma paid_int {f : ℝ → ℝ} (hf : fast 2 f) (hp : prob f) : Integrable (paid f) := by
  refine (lap_int (z := 1/2) hf (by norm_num)).norm.congr (ae_of_all _ fun x => ?_)
  simp [paid, Complex.norm_exp, abs_of_nonneg (hp.1 x)]
  ring_nf
  simp

lemma weighted_norm {f : ℝ → ℝ} (hp : prob f) (x : ℝ) :
    ‖weighted f x‖ = paid f x := by
  exact Complex.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hp.1 x))

lemma packet_cont {U : ℝ → ℂ} {A B : ℝ} (hu : Probe U A B) :
    Continuous (packet U) := by
  have hc := hu.cont
  apply continuous_of_dominated _ _ (hu.base.norm.const_mul 8)
  · exact ae_of_all _ fun x => by unfold term diffWave wave; fun_prop
  · exact fun w => (term_int hu.cont hu.base w).aestronglyMeasurable
  · intro w
    exact ae_of_all _ fun t => by
      dsimp only [term]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (diffWave_bound _) (norm_nonneg _)

lemma piece_int {U : ℝ → ℂ} {A B : ℝ} {f : ℝ → ℝ} (hu : Probe U A B)
    (hf : fast 2 f) (hp : prob f) (n : ℕ) :
    Integrable (fun x => paid f x * piece U x n) := by
  have hc : Continuous (fun x => paid f x * piece U x n) := by
    have hh := packet_cont hu
    have hh' := hf.1
    unfold paid piece
    fun_prop
  refine ((paid_int hf hp).mul_const (8*A)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hx : 0 ≤ paid f x := mul_nonneg (Real.exp_pos _).le (hp.1 x)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (by unfold piece; positivity))]
  exact mul_le_mul_of_nonneg_left
    ((div_le_self (norm_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) n] :
      1 ≤ (n:ℝ)+1)).trans (packet_bound hu _)) hx

lemma sample_le {U : ℝ → ℂ} {A B : ℝ} {f : ℝ → ℝ} (hu : Probe U A B)
    (hf : fast 2 f) (hp : prob f) (n : ℕ) :
    ‖coeff n / ((n:ℂ)+1) * avg f (packet U) (-ell n)‖ ≤
      ∫ x, paid f x * piece U x n := by
  rw [avg, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (piece_int hu hf hp n) (ae_of_all _ fun x => ?_)
  dsimp only [ell,piece]
  rw [norm_mul,norm_div,norm_mul,weighted_norm hp, ← sub_eq_add_neg,
    show ((n:ℂ)+1) = (((n:ℝ)+1:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  have hx : 0 ≤ paid f x := mul_nonneg (Real.exp_pos _).le (hp.1 x)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (coeff_le n)
    (by positivity : 0 ≤ (n:ℝ)+1)) (show 0 ≤ paid f x * ‖packet U (x - Real.log ((n:ℝ)+1))‖ by positivity)).trans
  exact le_of_eq (by ring)

lemma range_bound {U : ℝ → ℂ} {A B L : ℝ} {f : ℝ → ℝ} (hu : Probe U A B)
    (ha : 0 < A) (ha' : A ≤ 1) (hl : 2 ≤ L) (hb : B ≤ A*L)
    (hf : fast 2 f) (hp : prob f) (hs : ∀ x, x < 0 → f x = 0) (N : ℕ) :
    ‖∑ n ∈ range N, coeff n / ((n:ℂ)+1) * avg f (packet U) (-ell n)‖ ≤
      1800*A^2 + 720*A*Real.log L * ((∫ x, paid f x)-1) := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := range N) (fun n _ => sample_le hu hf hp n)).trans
  have hi (n : ℕ) (_ : n ∈ range N) := piece_int hu hf hp n
  rw [← integral_finsetSum _ hi]
  have h₁ := hp.2.1.const_mul (1800*A^2)
  have h₂ := ((paid_int hf hp).sub hp.2.1).const_mul (720*A*Real.log L)
  refine (integral_mono (integrable_finsetSum _ hi) (h₁.add h₂) ?_).trans_eq ?_
  · intro x
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [← mul_sum]
    rcases lt_or_ge x 0 with hx|hx
    · simp [paid,hs _ hx]
    · have h := mul_le_mul_of_nonneg_right (weighted_sum hu ha ha' hl hb x hx N) (hp.1 x)
      unfold paid
      linarith only [h]
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
    simp only [Pi.sub_apply]
    rw [integral_sub (paid_int hf hp) hp.2.1,hp.2.2,mul_one]

lemma left_bound {F : ℂ → ℂ} {U : ℝ → ℂ} {A B L : ℝ} {f : ℝ → ℝ} (hu : Probe U A B)
    (ha : 0 < A) (ha' : A ≤ 1) (hl : 2 ≤ L) (hb : B ≤ A*L)
    (hf : fast 2 f) (hp : prob f) (hs : ∀ x, x < 0 → f x = 0)
    (p : Pair (-1/4) F U) :
    ‖∫ t : ℝ, freq f F (point (-1/4) t)‖ ≤
      1800*A^2 + 720*A*Real.log L * ((∫ x, paid f x)-1) :=
  le_of_tendsto (left_sum hf p hu.cont hu.base).tendsto_sum_nat.norm
    (Eventually.of_forall (range_bound hu ha ha' hl hb hf hp hs))

end OneSide
