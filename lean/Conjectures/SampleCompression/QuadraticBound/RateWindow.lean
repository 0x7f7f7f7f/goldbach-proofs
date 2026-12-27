import Conjectures.SampleCompression.QuadraticBound.WalkReset

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.RateWindow

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.SegmentBudget SampleCompression.FrozenBudget
  SampleCompression.StepTails SampleCompression.LeafAncestry SampleCompression.ExitCapital
  SampleCompression.StoppedCost SampleCompression.EntryGuard SampleCompression.GuardedWalk

variable {n m lag k : ℕ} {ε L A b t x w a : ℝ}

def duration (n m : ℕ) (ε : ℝ) := (m:ℝ)*ε^2/n

def speedBound (ε L : ℝ) := 2*ε*L

def squareBound (ε : ℝ) := 18*ε^2

structure Small (ε L t : ℝ) : Prop where
  eps : 0 < ε
  speed : 0 < L
  tilt : 0 < t
  grid : 200*ε*L ≤ 1
  jump : 48*t*ε*L ≤ 1

theorem Small.params (h : Small ε L t) : Params (12*speedBound ε L) t := by
  unfold speedBound
  have hε := h.eps
  have hL := h.speed
  exact ⟨by positivity,by linarith only [h.grid],h.tilt,by linarith only [h.jump]⟩

theorem Small.motion (h : Small ε L t) (ha : 0 < a) (hx : 0 < x) (hx' : x ≤ 1)
    (hr : x ≤ (11/10)*a) (hw : |w| ≤ ε * (x * (4 + log (1/x))))
    (hl : 4 + log (1/x) ≤ L) :
    w^2 ≤ squareBound ε * a ∧ |w| ≤ speedBound ε L * a ∧ |w| ≤ a/100 := by
  obtain ⟨hs,hu⟩ := grid_bounds ha hx hx' hr h.eps.le hw hl
  exact ⟨hs,hu,by linarith only [hu,mul_le_mul_of_nonneg_right h.grid ha.le]⟩

theorem growth_time (hn : 0 < n) :
    (m:ℝ) * growth n b (speedBound ε L) t =
      duration n m ε * L^2 * (2304*n + 46080*t^2*(b + log 2)) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold growth activeCost speedBound duration
  field_simp
  ring

def variance (n m : ℕ) (ε L b t : ℝ) :=
  duration n m ε * L^2 * (2304*n + 46080*t^2*(b + log 2))

theorem tail_bound (hn : 0 < n) (h : Small ε L t) (hv : variance n m ε L b t ≤ t/4) :
    Exceptional.tail n m b (speedBound ε L) t ≤ 2 * exp (-(t/4)) :=
  tail_exponential h.tilt (by rw [growth_time hn]; exact hv)

def amount (n m k lag : ℕ) (ε L A b u : ℝ) :=
  duration n m ε * (73728*k + L^2 * (36864 * (b + log 2) + 128*n*(A/b + u))) +
    128 * n * L^2 * duration n lag ε

theorem cost_time (hn : 0 < n) :
    budget n m k lag A b (speedBound ε L) (squareBound ε) t =
      amount n m k lag ε L A b (Exceptional.tail n m b (speedBound ε L) t) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold budget costBound rate activeCost amount duration
  generalize Exceptional.tail n m b (speedBound ε L) t = u
  unfold speedBound squareBound
  field_simp
  ring

theorem cost_upper (hn : 0 < n) (h : Small ε L t) (hv : variance n m ε L b t ≤ t/4) :
    budget n m k lag A b (speedBound ε L) (squareBound ε) t ≤
      amount n m k lag ε L A b (2*exp (-(t/4))) := by
  rw [cost_time hn]
  unfold amount
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by unfold duration; positivity)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_right (tail_bound hn h hv) _

end SampleCompression.RateWindow
