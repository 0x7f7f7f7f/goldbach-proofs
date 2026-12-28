import Conjectures.TriangleLogSaving.Rl05.Core

/- The cutoff width and the phase frequency may differ. This adapts
   Br01.Z38Piece and Br01.Z39Weigh to the smaller of the two strips. -/
noncomputable section
namespace Twist.RL
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
open scoped Classical ComplexConjugate

variable {K : ℕ} {S : Many.Spec K} {b : Base} {T l L : ℝ}

def flatWaveAt (S : Many.Spec K) (T l L : ℝ) (k : ℤ) :=
  S.reader k (flatWave k T l L)
def flatDiagAt (S : Many.Spec K) (T l L : ℝ) (k : ℤ) :=
  S.reader k (flatDiag k T l L)
def flatRowAt (S : Many.Spec K) (T l L : ℝ) (k : ℤ) (x : X K) :=
  ((∑ i ∈ indices T, flatWaveAt S T l L k x * conj (flatWaveAt S T l L i x)) -
    flatDiagAt S T l L k x).re
def flatFullAt (S : Many.Spec K) (T l L : ℝ) (x : X K) :=
  ∑ k ∈ indices T, flatRowAt S T l L k x

lemma narrow_strip (hl : 1 ≤ l) (ha : l ≤ L) : band L ⊆ band l := by
  intro z hz
  change |l*z.im| ≤ 2
  change |L*z.im| ≤ 2 at hz
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hl)]
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le (hl.trans ha))] at hz
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans hz

lemma narrow_bright {f : ℂ → ℂ} {A : ℝ}
    (hf : Bright l f A) (hl : 1 ≤ l) (ha : l ≤ L) : Bright L f A :=
  ⟨hf.nn,hf.sm,fun z hz => hf.val z (narrow_strip hl ha hz),fun z hz =>
    (hf.slope z (narrow_strip hl ha hz)).trans (mul_le_mul_of_nonneg_left ha hf.nn)⟩

lemma flatWave_sup (j T l L : ℝ) : tsupport (flatWave j T l L) ⊆ tsupport (flat j T L) := by
  apply closure_mono
  intro z hz
  exact fun h => hz (by unfold flatWave; rw [h,zero_mul])

lemma flatDiag_eq (j T l L : ℝ) :
    flatDiag j T l L = fun z => flatD j T L z*tone l z*conj (tone l z) := by
  ext1 z
  unfold flatDiag localBell wideBell taper flatD flat
  ring

lemma flatDiag_sup (j T l L : ℝ) : tsupport (flatDiag j T l L) ⊆ tsupport (flat j T L) := by
  rw [flatDiag_eq]
  apply closure_mono
  intro z hz
  exact fun h => hz (by simp [flatD,h])

lemma flatWave_mild (j : ℝ) (ht : 1 ≤ T) (hl : 1 ≤ l) (ha : l ≤ L) :
    Mild (flatWave j T l L) (smoothBudget L) := by
  have hn := hl.trans ha
  have hx := (flat_mild j ht hn).tone hl
    ((flat_supp j T L).trans (Set.inter_subset_right.trans (narrow_strip hl ha)))
  apply hx.weak
  apply le_trans _ (smoothBudget_pw hn 3 (by decide) 7200000 (by norm_num))
  have := zero_lt_one.trans_le hn
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 9))
    (by positivity)).trans_eq (by ring)

lemma flatDiag_mild (j : ℝ) (ht : 1 ≤ T) (hl : 1 ≤ l) (ha : l ≤ L) :
    Mild (flatDiag j T l L) (smoothBudget L) := by
  have hn := hl.trans ha
  have hs : tsupport (flatD j T L) ⊆ band l := by
    refine Set.Subset.trans ?_ ((flat_supp j T L).trans
      (Set.inter_subset_right.trans (narrow_strip hl ha)))
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    exact subset_tsupport _ (show flat j T L z ≠ 0 from
      fun h => hz (by simp [flatD,h]))
  have h₀ := (flatD_mild j ht hn).tone hl hs
  have h₁ := h₀.dual hl (by
    apply closure_minimal _ (band_closed l)
    intro z hz
    exact hs (subset_tsupport _ (show flatD j T L z ≠ 0 from
      fun h => hz (by simp [h]))))
  rw [flatDiag_eq]
  apply h₁.weak
  apply le_trans _ (smoothBudget_pw hn 7 (by decide) 7776000000000 (by norm_num))
  have hp := zero_lt_one.trans_le hl
  have hq := hp.trans_le ha
  calc
    _ = 7776000000000*L^4*l^3 := by ring
    _ ≤ 7776000000000*L^4*L^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha _) (by positivity)
    _ = _ := by ring

lemma weigh_wave (j : ℝ) (ht : 1 ≤ T) (hw : 2 ≤ l) (ha : l ≤ L) :
    Weigh j L (flatWave j T l L) := by
  have hl := one_le_two.trans hw
  have hn := hl.trans ha
  have hs := (flatWave_sup j T l L).trans
    (Set.subset_inter (tile_of_flat (hw.trans ha)) ((flat_supp j T L).trans Set.inter_subset_right))
  refine ⟨hw.trans ha,(flatWave_mild j ht hl ha).test (tile_comp _ _)
    (hs.trans (Set.inter_subset_left.trans (tile_inner (by norm_num)))) (smoothBudget_one hn),hs,?_⟩
  exact ((((Bright.of_mild hn (localBell_mild j)).mul
    (Bright.of_mild hn (wideBell_mild ht))).mul (bright_taper hn)).mul
    (narrow_bright (bright_tone hl) hl ha)).weaken (by linarith) (by norm_num)

lemma weigh_diag (j : ℝ) (ht : 1 ≤ T) (hw : 2 ≤ l) (ha : l ≤ L) :
    Weigh j L (flatDiag j T l L) := by
  have hl := one_le_two.trans hw
  have hn := hl.trans ha
  have hs := (flatDiag_sup j T l L).trans
    (Set.subset_inter (tile_of_flat (hw.trans ha)) ((flat_supp j T L).trans Set.inter_subset_right))
  refine ⟨hw.trans ha,(flatDiag_mild j ht hl ha).test (tile_comp _ _)
    (hs.trans (Set.inter_subset_left.trans (tile_inner (by norm_num)))) (smoothBudget_one hn),hs,?_⟩
  have hb := (Bright.of_mild hn (wideBell_mild ht)).mul (bright_taper hn)
  have he : flatDiag j T l L = fun z => localBell j z *
      (wideBell T z*taper L z*(wideBell T z*taper L z)) * tone l z * conj (tone l z) := by
    ext1 z;rw [flatDiag,pow_two]
  rw [he]
  exact ((((Bright.of_mild hn (localBell_mild j)).mul (hb.mul hb)).mul
    (narrow_bright (bright_tone hl) hl ha)).mul
    (narrow_bright (bright_dual hl) hl ha)).weaken (by linarith) (by norm_num)

end Twist.RL
end
