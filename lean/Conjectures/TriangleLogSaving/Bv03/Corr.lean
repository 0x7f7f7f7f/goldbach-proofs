import Conjectures.TriangleLogSaving.Bv03.Base

open Finset Filter Topology
noncomputable section
namespace BG3

def corr (d M : ℕ) (f g : ℕ → ℂ) :=
  avg d M (fun n => f n * g n) - avg d M f * avg d M g

variable {d M : ℕ}

theorem avg_le (hd : 0 < d) (hM : 1 ≤ M) (f : ℕ → ℂ) {C : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ C) : ‖avg d M f‖ ≤ C := by
  have hm : 0 < M := hM
  rw [avg, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    div_le_iff₀ (by positivity)]
  refine (norm_sum_le_of_le _ (fun i _ => hf i)).trans ?_
  simp [sum_const, Nat.card_Icc, mul_comm]

theorem avg_add (f g : ℕ → ℂ) :
    avg d M (fun n => f n + g n) = avg d M f + avg d M g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_mul_left (z : ℂ) (f : ℕ → ℂ) :
    avg d M (fun n => z * f n) = z * avg d M f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

private theorem avg_const (hd : 0 < d) (hM : 1 ≤ M) (z : ℂ) :
    avg d M (fun _ => z) = z := by
  have hm : 0 < M := hM
  simp only [avg, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]
  exact mul_div_cancel_left₀ z (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (Nat.cast_ne_zero.mpr hm.ne'))

theorem corr_add (f g b : ℕ → ℂ) :
    corr d M (fun n => f n + g n) b = corr d M f b + corr d M g b := by
  simp only [corr, add_mul, avg_add]
  ring

theorem corr_mul (z : ℂ) (f g : ℕ → ℂ) :
    corr d M (fun n => z * f n) g = z * corr d M f g := by
  simp only [corr, mul_assoc, avg_mul_left]
  ring

theorem corr_const (hd : 0 < d) (hM : 1 ≤ M) (z : ℂ) (g : ℕ → ℂ) :
    corr d M (fun _ => z) g = 0 := by
  rw [corr, avg_mul_left, avg_const hd hM, sub_self]

theorem corr_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℂ) (g : ℕ → ℂ) :
    corr d M (fun n => ∑ i ∈ s, f i n) g = ∑ i ∈ s, corr d M (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [corr,avg]
  | @insert i s hi ih =>
    simp only [sum_insert hi, corr_add, ih]

theorem corr_le (hd : 0 < d) (hM : 1 ≤ M) (f g : ℕ → ℂ) {η : ℝ}
    (hη : 0 ≤ η) (he : ∀ n, ‖f n‖ ≤ η) (hg : ∀ n, ‖g n‖ ≤ (d:ℝ)) :
    ‖corr d M f g‖ ≤ 2 * d * η := by
  unfold corr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hp : ∀ n, ‖f n * g n‖ ≤ η * d := fun n => by
    rw [norm_mul]
    exact mul_le_mul (he n) (hg n) (norm_nonneg _) hη
  exact (add_le_add (avg_le hd hM _ hp)
    (mul_le_mul (avg_le hd hM f he) (avg_le hd hM g hg) (norm_nonneg _) hη)).trans
      (by ring_nf; exact le_rfl)

theorem corr_form (f g : ℕ → ℂ) :
    avg d M (fun n => (f n - avg d M f) * g n) = corr d M f g := by
  simp only [sub_mul, corr, avg, sum_sub_distrib, sub_div, ← mul_sum, mul_div_assoc]

theorem corr_limit {ι : Type} {l : Filter ι} {F : ι → ℕ → ℂ} {f : ℕ → ℂ}
    (h : ∀ n, Tendsto (fun U => F U n) l (𝓝 (f n))) (g : ℕ → ℂ) :
    Tendsto (fun U => corr d M (F U) g) l (𝓝 (corr d M f g)) := by
  exact ((tendsto_finsetSum _ (fun n _ => (h n).mul_const (g n))).div_const _).sub
    (((tendsto_finsetSum _ (fun n _ => h n)).div_const _).mul_const _)

def atom {r : ℕ} (hd : 0 < d) (χ : Fin r → Fin d → ℂ) (i : Fin r) (u : ℝ) (n : ℕ) :=
  osc u n * star (χ i (cls hd n))

def probe {r : ℕ} (hd : 0 < d) (χ : Fin r → Fin d → ℂ) (π : Fin r) (v : ℝ) (n : ℕ) :=
  osc (-v) n * χ π (cls hd n)

theorem chi_le {r : ℕ} (hd : 0 < d) [Group (Fin d)] {l : Fin r → ℕ}
    {χ : Fin r → Fin d → ℂ} (hc : chars l χ) (i : Fin r) (g : Fin d) :
    ‖χ i g‖ ≤ (d:ℝ) := by
  have h := single_le_sum (f := fun h => ‖χ i h‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ g)
  rw [(hc i).2.2] at h
  have ht : (1:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem atom_le {r : ℕ} (hd : 0 < d) [Group (Fin d)] {l : Fin r → ℕ}
    {χ : Fin r → Fin d → ℂ} (hc : chars l χ) (i : Fin r) (u : ℝ) (n : ℕ) :
    ‖atom hd χ i u n‖ ≤ (d:ℝ) := by
  simpa only [atom, norm_mul,osc_norm, one_mul,norm_star] using chi_le hd hc i (cls hd n)

theorem probe_le {r : ℕ} (hd : 0 < d) [Group (Fin d)] {l : Fin r → ℕ}
    {χ : Fin r → Fin d → ℂ} (hc : chars l χ) (π : Fin r) (v : ℝ) (n : ℕ) :
    ‖probe hd χ π v n‖ ≤ (d:ℝ) := by
  simpa only [probe, norm_mul,osc_norm, one_mul] using chi_le hd hc π (cls hd n)

end BG3
