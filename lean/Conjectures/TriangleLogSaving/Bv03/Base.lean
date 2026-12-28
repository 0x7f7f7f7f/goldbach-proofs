import Mathlib

open Finset MeasureTheory
noncomputable section
namespace BG3

def a (n : ℕ) : ℝ := 2*Real.pi*((n:ℝ)+Real.sqrt 2 * (n:ℝ)^2)
def osc (u : ℝ) (n : ℕ) : ℂ := Complex.exp (Complex.I * (u*a n : ℝ))
def cls {d : ℕ} (hd : 0 < d) (n : ℕ) : Fin d := ⟨(n-1) % d, Nat.mod_lt _ hd⟩
def avg (d M : ℕ) (f : ℕ → ℂ) : ℂ := (∑ n ∈ Icc 1 (d*M), f n) / ((d:ℂ)*M)
def T (v : ℝ) : ℝ := 2 + |v|
def rate (M : ℕ) (v δ : ℝ) : ℝ :=
  (T v / M)^((1:ℝ)/4) + 1 / ((M:ℝ)*Real.sqrt δ)
def loss (v u : ℝ) : ℝ := 1 + |u| / T v
def tail (u : ℝ) : ℝ := 1 / (1 + |u|)^3
def shape (v u : ℝ) : ℝ := tail u + tail (u-v) + tail (u+v)
def theta (k : ℝ → ℝ) (w : ℝ) : ℝ := ∫ t : ℝ, k t * Real.cos (w*t)
def win (k : ℝ → ℝ) (v u : ℝ) : ℝ := theta k u + (theta k (u-v) + theta k (u+v))/2

def mass {r : ℕ} (l : Fin r → ℕ) (m : Fin r → ℝ → ℕ) (A : ℝ) : Prop :=
  ∀ x : ℝ, ∀ U : Finset ℝ, (∀ u ∈ U, |u-x| ≤ 1) →
    (∑ i, ∑ u ∈ U, (l i:ℝ)*m i u) ≤ A*Real.log (2+|x|)

def chars {d r : ℕ} [Group (Fin d)] (l : Fin r → ℕ) (χ : Fin r → Fin d → ℂ) : Prop :=
  ∀ i, 0 < l i ∧
   (∃ ρ : Fin d →* Matrix (Fin (l i)) (Fin (l i)) ℂ, ∀ h, χ i h = (ρ h).trace) ∧
   (∑ h, ‖χ i h‖^2) = (d:ℝ)

theorem one_loss (v u : ℝ) : 1 ≤ loss v u := by
  unfold loss T
  exact le_add_of_nonneg_right (by positivity)

theorem osc_norm (u : ℝ) (n : ℕ) : ‖osc u n‖ = 1 := by
  simp [osc, Complex.norm_exp]

theorem rate_pos {M : ℕ} (hM : 1 ≤ M) (v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < rate M v δ := by
  have h : 0 < M := hM
  unfold rate T
  positivity

end BG3
