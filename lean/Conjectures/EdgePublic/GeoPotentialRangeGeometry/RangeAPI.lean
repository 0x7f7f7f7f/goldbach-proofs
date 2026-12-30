import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Core

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d N : ℕ}

abbrev Flat (d : ℕ) := EuclideanSpace ℝ (Fin d)
def bias (h : ℝ) (z : Flat d) := Real.sqrt (1 + h^2 * ‖z‖^2/4)

structure Stereo (d : ℕ) (h : ℝ) (o : Point d) where
  act : Flat d → Point d
  center : act 0 = o
  unit : ∀ z, sphere (act z)
  scaled : ∀ z w, chord (act z) (act w)/h = ‖z-w‖ / (bias h z * bias h w)
  lift : ∀ x, sphere x → chord o x < 2 → ∃ z, act z = x
  pole : ∀ x, sphere x → chord o x = 2 → ∀ z, chord (act z) x / h = 2/(h*bias h z)
  continuous : Continuous act

def amplitude (s h a : ℝ) (N : ℕ) : ℝ :=
  if s = 0 then 1 else if s < 0 then -a / ((N:ℝ)*h^s) else a / ((N:ℝ)*h^s)

def AnchorSize (d : ℕ) (s : ℝ) : Prop :=
  ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (x : Fin N → Point d) (h a : ℝ) (o : Point d),
      best s x → 0 < h → sphere o → Anchor s h x o a →
      lo ≤ amplitude s h a N ∧ amplitude s h a N ≤ hi

structure Scene (d : ℕ) (s l u : ℝ) where
  N : ℕ
  x : Fin N → Point d
  h : ℝ
  o : Point d
  a : ℝ
  hn : 2 ≤ N
  hb : best s x
  hc : Coarse x l u h
  hh : h ≤ 1
  ho : sphere o
  ha : Anchor s h x o a
  chart : Stereo d h o
  z : Fin N → Flat d
  lift : ∀ i, chord o (x i) < 2 → chart.act (z i) = x i

namespace Scene
variable {s l u : ℝ} (P : Scene d s l u)

def K : ℝ := (P.N:ℝ)*P.h^d
def m (i : Fin P.N) : ℝ := if chord P.o (P.x i) < 2 then bias P.h (P.z i)^s / P.K else 0
def F (y : Point d) : ℝ := (total s P.h P.x y - P.a)/P.K
def W (v : Flat d) : ℝ := bias P.h v ^(-s) * P.F (P.chart.act v)
def clip (M : ℝ) (v : Flat d) : ℝ := max 0 (min M (P.W v))
def avg (f : Flat d → ℝ) (v : Flat d) : ℝ := ∑ i, P.m i * f (v - P.z i)
def lam : ℝ := amplitude s P.h P.a P.N

end Scene

def Crash {s l u : ℝ} (P : ℕ → Scene d s l u) : Prop :=
  Tendsto (fun n => (P n).h) atTop (𝓝 0) ∧ Tendsto (fun n => (P n).K) atTop atTop

def frWeight (s : ℝ) (v : Flat d) : ℝ := (1+‖v‖)^(-2*(d:ℝ)+s)
def frEnv (j : ℕ) (v : Flat d) : ℝ := ((2:ℝ)^j)^d / (1+(2:ℝ)^j * ‖v‖)^(4*d+10)
def frBall (d : ℕ) (R : ℝ) := Metric.closedBall (0 : Flat d) R

def ClipLimit (d : ℕ) (s l u : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ P : ℕ → Scene d s l u, Crash P →
    (∀ᶠ n in atTop, Integrable (fun z => frWeight s z * |(P n).W z - (P n).clip M z|)) ∧
    Tendsto (fun n => ∫ z, frWeight s z * |(P n).W z - (P n).clip M z|) atTop (𝓝 0)

def MeanContact (d : ℕ) (s l u : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ P : ℕ → Scene d s l u, Crash P →
    ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, ∀ J : ℕ, ∀ᶠ n in atTop,
      (∑ j ∈ range J, ∫ z in frBall d R, (P n).clip M z * (P n).avg (frEnv j) z) ≤ C

def Macro (d : ℕ) (s : ℝ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ,
    ∀ N : ℕ, 2 ≤ N → T < (N:ℝ) → ∀ x : Fin N → Point d, best s x →
      ∀ r : ℝ, δ ≤ r → r ≤ 2 → densityAt x l u r

open scoped FourierTransform ContDiff

structure Window (d : ℕ) where
  f : Flat d → ℝ
  smooth : ContDiff ℝ ∞ f
  nonneg : ∀ z, 0 ≤ f z
  bound : ∀ z, f z ≤ 1
  even : ∀ z, f (-z) = f z
  inner : ∀ z, ‖z‖ ≤ 1 → f z = 1
  outer : ∀ z, 2 ≤ ‖z‖ → f z = 0

def frConv (a f : Flat d → ℝ) (v : Flat d) : ℝ := ∫ z, a (v-z) * f z
def frForm (a f : Flat d → ℝ) : ℝ := ∫ z, f z * frConv a f z
def frKernel (s : ℝ) (z : Flat d) : ℝ := kernel s ‖z‖
def frBack (s h : ℝ) (z : Flat d) : ℝ := kernel s (bias h z)
def frRho (s h : ℝ) (z : Flat d) : ℝ := bias h z ^(s-2*(d:ℝ))

namespace Window
variable (χ : Window d)
def cut (R : ℝ) (z : Flat d) : ℝ := χ.f (R⁻¹ • z)
def low (j : ℕ) (ξ : Flat d) : ℝ := (χ.cut ((2:ℝ)^j) ξ)^(d+4)
def symbol (s : ℝ) (j : ℕ) (ξ : Flat d) : ℝ := ‖ξ‖^((d:ℝ)-s) * χ.low j ξ
def J (j : ℕ) (z : Flat d) : ℝ := (𝓕⁻ (fun ξ : Flat d => (χ.low j ξ : ℂ)) z).re
def A (s : ℝ) (j : ℕ) (z : Flat d) : ℝ := (𝓕⁻ (fun ξ : Flat d => (χ.symbol s j ξ : ℂ)) z).re
end Window

structure Decay (s : ℝ) (χ : Window d) : Prop where
  contJ : ∀ j, Continuous (χ.J j)
  contA : ∀ j, Continuous (χ.A s j)
  intJ : ∀ j, Integrable (χ.J j)
  intA : ∀ j, Integrable (χ.A s j)
  massJ : ∀ j, (∫ z, χ.J j z) = 1
  massA : ∀ j, (∫ z, χ.A s j z) = 0
  boundJ : ∃ C : ℝ, 0 < C ∧ ∀ j z, |χ.J j z| ≤ C * frEnv j z
  boundA : ∀ j, ∃ C : ℝ, 0 < C ∧ ∀ z, |χ.A s j z| ≤ C * frWeight s z
  tailA : ∃ C : ℝ, 0 < C ∧ ∀ j z, 1 ≤ ‖z‖ → |χ.A s j z| ≤ C * frWeight s z

def Response (s : ℝ) (χ : Window d) : Prop :=
  ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ (j : ℕ) (v : Flat d),
    Integrable (fun z => χ.A s j (v-z) * frKernel s z) ∧
    frConv (χ.A s j) (frKernel s) v = c * χ.J j v ∧
    ∀ h : ℝ, 0 < h →
      Integrable (fun z => χ.A s j (v-z) * frBack s h z) ∧
      frConv (χ.A s j) (frBack s h) v =
        b * h ^ ((d:ℝ)-s) * frConv (χ.J j) (frRho s h) v

def FrTest (v : Flat d → ℝ) : Prop :=
  Measurable v ∧ HasCompactSupport v ∧ ∃ M : ℝ, ∀ z, |v z| ≤ M

def Localization (s : ℝ) (χ : Window d) : Prop :=
  (∀ j v, FrTest v → 0 ≤ frForm (χ.A s j) v) ∧
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (R : ℝ), 1 ≤ R →
    ∀ v, FrTest v →
      (1/2) * frForm (χ.A s j) (fun z => χ.cut R z * v z) ≤
      (∫ z, χ.cut R z ^ 2 * v z * frConv (χ.A s j) v z) +
        δ * frForm (χ.A s j) v + C * R^(s-(d:ℝ)) * (∫ z, (v z)^2)

end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ}

theorem bias_one_le (h : ℝ) (z : Flat d) : 1 ≤ bias h z := by
  have hp : 0 ≤ h^2 * ‖z‖^2 / 4 := by positivity
  simpa only [Real.sqrt_one, bias] using Real.sqrt_le_sqrt (le_add_of_nonneg_right hp (a := 1))

theorem bias_positive (h : ℝ) (z : Flat d) : 0 < bias h z :=
  lt_of_lt_of_le zero_lt_one (bias_one_le h z)

theorem bias_square (h : ℝ) (z : Flat d) :
    (bias h z)^2 = 1 + h^2 * ‖z‖^2/4 :=
  Real.sq_sqrt (by positivity)

variable {h : ℝ} {o : Point d}

theorem Stereo.act_injective (T : Stereo d h o) : Function.Injective T.act := by
  intro z w he
  have hs := T.scaled z w
  rw [he, chord_self, zero_div] at hs
  have hn := (div_eq_zero_iff.mp hs.symm).resolve_right
    (mul_pos (bias_positive h z) (bias_positive h w)).ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem Stereo.center_scaled (T : Stereo d h o) (z : Flat d) :
    chord o (T.act z) / h = ‖z‖ / bias h z := by
  have he := T.scaled 0 z
  rw [T.center, zero_sub, norm_neg, show bias h (0 : Flat d) = 1 by simp [bias], one_mul] at he
  exact he

theorem Stereo.bias_balance (T : Stereo d h o) (hh : 0 < h) (z : Flat d) :
    (4 - (chord o (T.act z))^2) * (bias h z)^2 = 4 := by
  have he := (div_eq_div_iff hh.ne' (bias_positive h z).ne').mp (T.center_scaled z)
  rw [sub_mul, ← mul_pow, he, mul_pow, bias_square]
  ring

namespace Scene
variable {s l u : ℝ} (P : Scene d s l u)

theorem chord_site (i : Fin P.N) (hi : chord P.o (P.x i) < 2) :
    chord P.o (P.x i) / P.h = ‖P.z i‖ / bias P.h (P.z i) := by
  simpa only [P.lift i hi] using P.chart.center_scaled (P.z i)

theorem site_close (i : Fin P.N) (hi : chord P.o (P.x i) ≤ 1) :
    bias P.h (P.z i) ≤ 2 ∧ ‖P.z i‖ ≤ 2 * (chord P.o (P.x i) / P.h) := by
  have hlt : chord P.o (P.x i) < 2 := hi.trans_lt (by norm_num)
  have he := P.chart.bias_balance P.hc.1 (P.z i)
  rw [P.lift i hlt] at he
  have hle : (chord P.o (P.x i))^2 ≤ 1 := by
    nlinarith only [chord_nn P.o (P.x i), hi]
  have hb : bias P.h (P.z i) ≤ 2 := by
    nlinarith only [he, mul_le_mul_of_nonneg_right hle (sq_nonneg (bias P.h (P.z i)))]
  refine ⟨hb, ?_⟩
  rw [P.chord_site i hlt, ← mul_div_assoc, le_div_iff₀ (bias_positive _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem bias_upper (z : Flat d) : bias P.h z ≤ 1 + P.h * ‖z‖ := by
  have hn := mul_nonneg P.hc.1.le (norm_nonneg z)
  nlinarith only [bias_square P.h z, hn, sq_nonneg (P.h * ‖z‖)]

theorem ae_avoid (hd : 2 ≤ d) : ∀ᵐ z ∂volume, ∀ i, P.chart.act z ≠ P.x i := by
  let _ : NeZero d := ⟨by omega⟩
  refine ae_all_iff.mpr fun i => ae_iff.mpr ?_
  apply Set.Subsingleton.measure_zero
  intro z hz w hw
  exact P.chart.act_injective ((not_not.mp hz).trans (not_not.mp hw).symm)

theorem measurableW : Measurable P.W := by
  have hc := P.chart.continuous
  have hk (i : Fin P.N) : Measurable (fun z => kernel s (chord (P.chart.act z) (P.x i) / P.h)) := by
    have hr : Measurable (fun z => chord (P.chart.act z) (P.x i) / P.h) := by
      unfold chord
      fun_prop
    unfold kernel
    split_ifs <;> fun_prop
  have hb : Continuous (bias P.h : Flat d → ℝ) := by
    unfold bias
    fun_prop
  unfold W F total
  fun_prop

end Scene
end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ} {s l u : ℝ}

def MassBounds (P : ℕ → Scene d s l u) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
    (∀ R : ℝ, 1 ≤ R →
      (∑ i, if ‖(P n).z i‖ ≤ R then (P n).m i else 0) ≤ D * R^(2*d)) ∧
    (∑ i, (P n).m i / (1+‖(P n).z i‖)^(4*d+10)) ≤ D

def Balanced (P : ℕ → Scene d s l u) (χ : Window d) (c b : ℝ) : Prop :=
  ∀ j : ℕ, ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ frBall d R,
    |c * (P n).avg (χ.J j) z - b * (P n).lam| ≤ ε

def Spatial (s : ℝ) (χ : Window d) : Prop :=
  ∀ c b lo hi : ℝ, 0 < c → 0 < b → 0 < lo → 0 < hi →
  ∃ l₀ u₀ : ℝ, 0 < l₀ ∧ 0 < u₀ ∧
    ∀ l u : ℝ, 0 < l → 0 < u → ∀ P : ℕ → Scene d s l u,
      Crash P → MassBounds P → Balanced P χ c b →
      (∀ᶠ n in atTop, lo ≤ (P n).lam ∧ (P n).lam ≤ hi) →
      ∀ᶠ n in atTop, ∀ r : ℝ, (P n).h/2 < r → r ≤ (P n).h →
        l₀*((↑(P n).N:ℝ)*r^d) ≤ population (P n).x (P n).o r ∧
        population (P n).x (P n).o r ≤ u₀*((↑(P n).N:ℝ)*r^d)

end PotentialRange
end

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ} {s l u : ℝ}

def FrApprox (P : ℕ → Scene d s l u) (χ : Window d) (c b M : ℝ) : Prop :=
  ∀ j : ℕ, ∀ R : ℝ, 1 ≤ R → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ frBall d R,
    |frConv (χ.A s j) ((P n).clip M) z - c * (P n).avg (χ.J j) z + b * (P n).lam| ≤ ε

def FrVanishing (P : ℕ → Scene d s l u) (M : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → Tendsto (fun n => ∫ z in frBall d R, (P n).clip M z) atTop (𝓝 0)

def CompactSteps (s : ℝ) (χ : Window d) : Prop :=
  ∃ c b : ℝ, 0 < c ∧ 0 < b ∧
    ∀ {l u : ℝ} (P : ℕ → Scene d s l u) (M : ℝ), 0 < M → Crash P →
    (∃ hi : ℝ, ∀ᶠ n in atTop, |(P n).lam| ≤ hi) →
    (∀ᶠ n in atTop, Integrable (fun z => frWeight s z * |(P n).W z - (P n).clip M z|)) →
    Tendsto (fun n => ∫ z, frWeight s z * |(P n).W z - (P n).clip M z|) atTop (𝓝 0) →
    FrApprox P χ c b M ∧ (FrVanishing P M → Balanced P χ c b)

end PotentialRange
end
