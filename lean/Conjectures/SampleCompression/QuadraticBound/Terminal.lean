import Conjectures.SampleCompression.QuadraticBound.ActionMarket
import Conjectures.SampleCompression.QuadraticBound.Paired
import Conjectures.SampleCompression.QuadraticBound.ConditionalTarget

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Terminal

open SampleCompression.Compactness SampleCompression.Potential SampleCompression.MenuSeed
open SampleCompression.Paired SampleCompression.Separation SampleCompression.ActionMarket
open scoped Classical

def ζ : ℝ := 1 / 2097152
def θ : ℝ := 1 / 1048576 / (2 * 32768)

def Witness {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    (P : Finset ↥S) (q : Law ↥H) (D : ℕ) : Prop :=
  ∃ (V : Finset ↥S) (K : Kernel ↥H ↥H),
    V.card ≤ ⌈(4 / θ) * D * Real.log D⌉₊ ∧ Retains q K (trace P) ∧
    (∀ x : ↥S, movement q K x ≤ 1 / (D : ℝ)) ∧
    θ ^ 2 / 160 * Real.log D ≤ ∑ h, q.prob h * entropy (marginal V (K h))

def SelectedWitness : Prop :=
  ∀ {X : Type} [Finite X] {H : Set (X → Bool)} [Fintype ↥H]
    {S : Sample X} {rank : (X → Bool) → ℕ} {inj : Set.InjOn rank H}
    {P : Finset ↥S} {q : Law ↥H} {n D : ℕ},
    20 ≤ Real.log D →
    4 ≤ θ ^ 2 * (⌊Real.log (D : ℝ) / 10⌋₊ : ℝ) →
    ∀ (m : ActionMarket.Data inj P q n (D : ℝ) ζ) (z : m.Solution),
      m.Selected z → Witness P q D

theorem theta_pos : 0 < θ := by norm_num [θ]
theorem theta_le : θ ≤ 1 := by norm_num [θ]
theorem zeta_pos : 0 < ζ := by norm_num [ζ]
theorem zeta_small : ζ ≤ 1 / 32768 := by norm_num [ζ]

def C : ℝ := 4 / (ζ * Real.log 2)

def A : ℝ := max (5 * (C + 1) / Real.log 2) (max (2 * (C + 1)) (4 / θ))

def gain : ℝ := θ ^ 2 / 160

def threshold : ℕ :=
  ⌈max (2 * (C + 1)) (Real.exp (max 20 (10 * (4 / θ ^ 2 + 1))))⌉₊

theorem C_pos : 0 < C :=
  div_pos (by norm_num) (mul_pos zeta_pos (Real.log_pos (by norm_num)))

theorem gain_pos : 0 < gain :=
  div_pos (pow_pos theta_pos _) (by norm_num)

theorem gain_le : gain ≤ 1 := by
  have h := pow_le_pow_left₀ theta_pos.le theta_le 2
  unfold gain
  linarith only [h]

theorem large_parameters {D : ℕ} (h : threshold ≤ D) :
    2 ≤ (D : ℝ) ∧ 2 * (C + 1) ≤ (D : ℝ) ∧ 20 ≤ Real.log D ∧
      4 ≤ θ ^ 2 * (⌊Real.log (D : ℝ) / 10⌋₊ : ℝ) := by
  have upper : max (2 * (C + 1)) (Real.exp (max 20 (10 * (4 / θ ^ 2 + 1)))) ≤
      (D : ℝ) := Nat.ceil_le.mp h
  have hbig := (max_le_iff.mp upper).1
  have hexp := (max_le_iff.mp upper).2
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlog
  obtain ⟨h20, hscale⟩ := max_le_iff.mp hlog
  refine ⟨by linarith only [hbig, C_pos], hbig, h20, ?_⟩
  rw [mul_comm, ← div_le_iff₀ (pow_pos theta_pos 2)]
  linarith only [hscale, Nat.lt_floor_add_one (Real.log (D : ℝ) / 10)]

theorem length_fit {D : ℕ} (hd : 2 ≤ (D : ℝ)) (hbig : 2 * (C + 1) ≤ (D : ℝ)) :
    blockSize C D * stages (blockSize C D) ≤ ⌈A * D * Real.log D ^ 2⌉₊ ∧
    2 * blockSize C D ≤ ⌈A * D * Real.log D⌉₊ ∧
    ⌈(4 / θ) * D * Real.log D⌉₊ ≤ ⌈A * D * Real.log D⌉₊ := by
  have hL := Real.log_nonneg (by linarith only [hd] : (1 : ℝ) ≤ D)
  have ha : 5 * (C + 1) / Real.log 2 ≤ A := le_max_left _ _
  have hb : 2 * (C + 1) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hc : 4 / θ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have bound {r : ℝ} (hr : r ≤ A) : r * D ≤ A * D :=
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
  obtain ⟨htest, hmenu⟩ := paired_lengths C_pos.le hd hbig
  refine ⟨?_, ?_, Nat.ceil_mono (mul_le_mul_of_nonneg_right (bound hc) hL)⟩
  · rw [← Nat.cast_le (α := ℝ)]
    exact hmenu.trans ((mul_le_mul_of_nonneg_right (bound ha) (sq_nonneg _)).trans
      (Nat.le_ceil _))
  · rw [← Nat.cast_le (α := ℝ)]
    exact htest.trans ((mul_le_mul_of_nonneg_right (bound hb) hL).trans (Nat.le_ceil _))

theorem row_alternative (last : SelectedWitness)
    {X : Type} [Finite X] {H : Set (X → Bool)} [Fintype ↥H]
    {S : Sample X} {rank : (X → Bool) → ℕ} (inj : Set.InjOn rank H)
    (hn : S.Nonempty) {D : ℕ} (h : threshold ≤ D) :
    RowAlternative H S rank ⌈A * D * Real.log D ^ 2⌉₊ ⌈A * D * Real.log D⌉₊
      (1 / (D : ℝ)) (gain * Real.log D) := by
  obtain ⟨hd, hbig, hlog, hlarge⟩ := large_parameters h
  obtain ⟨hmenu, hpair, hscore⟩ := length_fit hd hbig
  have hp : 0 < (D : ℝ) := by linarith only [hd]
  have he : gain * Real.log D ≤ Real.log D :=
    mul_le_of_le_one_left (by linarith only [hlog]) gain_le
  intro P q acc
  apply or_iff_not_imp_right.mpr
  intro noWitness
  have no : NoTest q P (2 * blockSize C D) (D : ℝ) (Real.log D) :=
    noTest_of_no_witness hpair he noWitness
  have w := paired_weighted inj zeta_pos (zeta_small.trans (by norm_num))
    (show 4 / (ζ * Real.log 2) ≤ C from le_rfl) hd no
  rcases weighted_to_selected hn hp zeta_small acc w with ⟨V, size, good⟩ | ⟨m, z, sel, _⟩
  · exact ⟨V, size.trans hmenu, good⟩
  · obtain ⟨V, K, len, keep, move, high⟩ := last hlog hlarge m z sel
    exact (noWitness ⟨V, K, len.trans hscore, keep, move, high⟩).elim

theorem terminal_estimate (last : SelectedWitness) : Conditional.TerminalEstimate := by
  refine ⟨A, gain, threshold, gain_pos, ?_⟩
  intro X _ H _ _ rank inj S _ hn D h
  exact row_alternative last inj hn h

end SampleCompression.Terminal
