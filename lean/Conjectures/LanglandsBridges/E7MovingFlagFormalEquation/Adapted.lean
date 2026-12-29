import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Moving
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Inverse

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

variable {K : Type} [Field K]

section

variable {σ : Type} [Fintype σ]

def directional (v : σ → K) : MvPowerSeries σ K →ₗ[K] K where
  toFun f := ∑ i, coeff (Finsupp.single i 1) f * v i
  map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

theorem directional_apply (v : σ → K) (f : MvPowerSeries σ K) :
    directional v f = ∑ i, coeff (Finsupp.single i 1) f * v i := rfl

theorem directional_X (v : σ → K) (i : σ) : directional v (X i) = v i := by
  simp [directional_apply, coeff_X, Finsupp.single_eq_single_iff, ite_mul]

omit [Fintype σ] in
private theorem coeff_first_product (i : σ) (f g : MvPowerSeries σ K) :
    coeff (Finsupp.single i 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single i 1) g +
      coeff (Finsupp.single i 1) f * constantCoeff g := by
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, h]
  simp

theorem directional_mul (v : σ → K) (f g : MvPowerSeries σ K) :
    directional v (f * g) = constantCoeff f * directional v g + directional v f * constantCoeff g := by
  simp only [directional_apply, coeff_first_product, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem directional_X_mul (v : σ → K) (i : σ) (f : MvPowerSeries σ K) :
    directional v (X i * f) = v i * constantCoeff f := by
  rw [directional_mul, constantCoeff_X, zero_mul, zero_add, directional_X]

end

namespace Adapted

private def readX (z : T → O K) : J → O K :=
  ![z 1, z 2, -z 4, -z 5 - z 6, -z 6, -z 7, -z 7 - z 8, -z 10, -z 10 - z 9,
    -z 11, -z 11 - z 12, -z 13, z 14, z 15, z 16, z 0]

private theorem readX_slice (x : J → O K) : readX (sliceX x) = x := by
  funext i
  fin_cases i <;> simp [readX, sliceX]

private theorem recoverX (x : J → O K) (v w : P → K)
    (h : ∀ i, directional v (sliceX x i) = directional w (sliceX x i)) :
    ∀ i, directional v (x i) = directional w (x i) := by
  rw [← readX_slice x]
  intro i
  fin_cases i <;> simp [readX, h]

private theorem recoverY (y : J → O K) (v w : P → K)
    (h : ∀ i, directional v (sliceY y i) = directional w (sliceY y i)) :
    ∀ i, directional v (y i) = directional w (y i) := by
  let slot : J → T := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16]
  have he (i : J) : sliceY y (slot i) = y i := by
    fin_cases i <;> rfl
  intro i
  rw [← he i, h]

private theorem line_agree (v w : P → K) (hs : v 33 = w 33) (i : T) :
    directional v (lineX leg i) = directional w (lineX leg i) := by
  have hsq (u : P → K) : directional u (leg ^ 2) = 0 := by
    rw [pow_two, directional_X_mul, constantCoeff_X, mul_zero]
  have hc (u : P → K) : directional u (leg ^ 3) = 0 := by
    rw [pow_succ', directional_X_mul, map_pow, constantCoeff_X, zero_pow (by decide), mul_zero]
  have hleg : directional v leg = directional w leg := by
    rw [directional_X, directional_X, hs]
  fin_cases i <;> simp [lineX, hsq, hc, hleg]

private theorem dxpart (a : T → O K) (v : P → K) (i : T) :
    directional v (xpart a i) = directional v (lineX leg i) +
      directional v (sliceX (left uvar) i) + v 32 * constantCoeff (a i) := by
  rw [xpart, map_add, map_add, directional_X_mul]

private theorem dypart (b : T → O K) (v : P → K) (i : T) :
    directional v (ypart b i) = v 32 * constantCoeff (lineN leg i) +
      directional v (sliceY (right uvar) i) := by
  rw [ypart, map_add, map_add, pow_two, mul_assoc chi chi, directional_X_mul,
    directional_X_mul, map_mul, constantCoeff_X, zero_mul, mul_zero, add_zero]

private theorem recover (a b : T → O K) (v w : P → K)
    (hx : ∀ i, directional v (xpart a i) = directional w (xpart a i))
    (hy : ∀ i, directional v (ypart b i) = directional w (ypart b i)) : v = w := by
  have hz : v 32 = w 32 := by
    have h := hy 11
    rw [dypart, dypart] at h
    change v 32 * constantCoeff (1 : O K) + directional v 0 =
      w 32 * constantCoeff (1 : O K) + directional w 0 at h
    simpa using h
  have hs : v 33 = w 33 := by
    have h := hx 3
    rw [dxpart, dxpart, hz, add_right_cancel_iff] at h
    change directional v (X 33) + directional v 0 = directional w (X 33) + directional w 0 at h
    simpa only [map_zero, add_zero, directional_X] using h
  have hleft : ∀ i, directional v (left uvar i) = directional w (left uvar i) := by
    apply recoverX
    intro i
    have h := hx i
    rw [dxpart, dxpart, hz, line_agree v w hs, add_right_cancel_iff, add_left_cancel_iff] at h
    exact h
  have hright : ∀ i, directional v (right uvar i) = directional w (right uvar i) := by
    apply recoverY
    intro i
    have h := hy i
    rw [dypart, dypart, hz, add_left_cancel_iff] at h
    exact h
  funext i
  rcases coverP i with ⟨i, rfl⟩ | rfl | rfl
  · cases i with
    | inl i => simpa only [left, uvar, directional_X] using hleft i
    | inr i => simpa only [right, uvar, directional_X] using hright i
  · exact hz
  · exact hs

end Adapted

theorem cc_xpart (a : T → O K) (i : T) : constantCoeff (xpart a i) = 0 := by
  fin_cases i <;> simp [xpart, lineX, sliceX, leg, chi, left, uvar]

theorem cc_ypart (b : T → O K) (i : T) : constantCoeff (ypart b i) = 0 := by
  fin_cases i <;> simp [ypart, sliceY, chi, right, uvar]

theorem adapted (p : Equiv.Perm J) (a b : T → O K) :
    ∃ φ : O K ≃ₐ[K] O K,
      (∀ i : J, φ (X (j i)) = xpart a (p i).castSucc) ∧
      (∀ i : J, φ (X (j i + 16)) = ypart b (p i).castSucc) ∧
      φ chi = ypart b 16 ∧ φ leg = xpart a 16 := by
  let f : P → O K :=
    pack (Sum.elim (fun i => xpart a (p i).castSucc) (fun i => ypart b (p i).castSucc))
      (ypart b 16) (xpart a 16)
  have hx (i : J) : f (uid (.inl i)) = xpart a (p i).castSucc := pack_uid _ _ _ _
  have hy (i : J) : f (uid (.inr i)) = ypart b (p i).castSucc := pack_uid _ _ _ _
  have hz : f 32 = ypart b 16 := pack_chi _ _ _
  have hs : f 33 = xpart a 16 := pack_leg _ _ _
  have h0 (i : P) : constantCoeff (f i) = 0 := by
    rcases coverP i with ⟨i, rfl⟩ | rfl | rfl
    · cases i with
      | inl i => rw [hx, cc_xpart]
      | inr i => rw [hy, cc_ypart]
    · rw [hz, cc_ypart]
    · rw [hs, cc_xpart]
  have hinj : Function.Injective (fun v : P → K => fun i => directional v (f i)) := by
    intro v w he
    have h (i : P) : directional v (f i) = directional w (f i) := congrFun he i
    apply Adapted.recover a b
    · intro i
      induction i using Fin.lastCases with
      | last => rw [show Fin.last 16 = (16 : T) by rfl, ← hs, h]
      | cast i =>
        obtain ⟨i, rfl⟩ := p.surjective i
        simpa only [hx] using h (uid (.inl i))
    · intro i
      induction i using Fin.lastCases with
      | last => rw [show Fin.last 16 = (16 : T) by rfl, ← hz, h]
      | cast i =>
        obtain ⟨i, rfl⟩ := p.surjective i
        simpa only [hy] using h (uid (.inr i))
  obtain ⟨φ, hφ⟩ := inverse_coords f h0 hinj
  exact ⟨φ, fun i => (hφ (uid (.inl i))).trans (hx i),
    fun i => (hφ (uid (.inr i))).trans (hy i), (hφ 32).trans hz, (hφ 33).trans hs⟩

end EMF
