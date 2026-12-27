import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Words

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

variable {I : Type} [Fintype I]

theorem polynomial_shell (ho : Odd (Fintype.card K)) {Q : K[X]} (hQ : Q.Monic)
    (B : I → Arr K[X]) (z : I → ℂ) {b : K[X]} (hb : b.Monic)
    (hd : ∀ i, (B i).det = b) (hz : ∑ i, z i = 0) (k : ℕ) :
    gram Q (fun a : I × (Fin k → K) => rational (B a.1 * word k a.2)) (fun a => z a.1) ≤
      q K^k * (loss K * ((k:ℝ)+1)^10) * gram Q (fun i => rational (B i)) z := by
  letI := Plane.fin hQ.ne_zero
  let ρ := AdjoinRoot.mk Q
  have hp : ResolventBound ρ := level_bound ho hQ
  choose f hf using fun i => frame_exists (A := B i) (by rw [hd]; exact hb)
  obtain ⟨g,hg,hp'⟩ := iterate_packet ρ k f z
  let L := b.natDegree+1
  let M := L+k
  have hdf (i : I) : (f i).mat.det = b := by rw [hf,hd]
  have hdg (a : I × (Fin k → K)) : (g a).mat.det = b * X^k := by
    rw [hg,family,Arr.det_mul,hdf,word_det]
  have hmf (i : I) : depth (f i).pos < L := by
    apply lt_of_le_of_lt (f i).depth_le
    rw [hdf]; exact Nat.lt_succ_self _
  have hmg (a : I × (Fin k → K)) : depth (g a).pos < M := by
    apply lt_of_le_of_lt (g a).depth_le
    rw [hdg,natDegree_mul hb.ne_zero (pow_ne_zero _ X_ne_zero),natDegree_X_pow]
    dsimp [M,L]; omega
  have hh := energy_bound ρ hp (packet_good ρ f z) (packet_within ρ f z hmf)
    (packet_balanced ρ f z hdf hmf hz) (M:=M) (k:=k) le_rfl
  have h₁ := packet_energy Q M f z (fun i j => (hdf i).trans (hdf j).symm)
    (fun i => lt_of_lt_of_le (hmf i) (Nat.le_add_right _ _))
  have h₂ := packet_energy Q M g (fun a => z a.1)
    (fun i j => (hdg i).trans (hdg j).symm) hmg
  simp only [hf] at h₁
  simp only [hg,family,hf] at h₂
  rw [hp',E_scale] at h₂
  rw [h₁] at hh
  apply le_of_mul_le_mul_left _ (copies_pos (AdjoinRoot Q))
  rw [← h₂]
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg (q_pos K).le k)).trans ?_
  exact le_of_eq (by ring)

theorem polynomial_bound (ho : Odd (Fintype.card K)) {Q : K[X]} (hQ : Q.Monic)
    (B : I → Arr K[X]) (z : I → ℂ) {b : K[X]} (hb : b.Monic)
    (hd : ∀ i, (B i).det = b) (hz : ∑ i, z i = 0) (d k : ℕ) {C ε : ℝ}
    (hc : loss K * ((k:ℝ)+1)^10 ≤ C * q K^(ε*d)) :
    gram Q (fun a : I × (Fin k → K) => rational (B a.1 * word k a.2)) (fun a => z a.1) ≤
      C * q K^((k:ℝ)+ε*d) * gram Q (fun i => rational (B i)) z := by
  refine (polynomial_shell ho hQ B z hb hd hz k).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Real.rpow_add (q_pos K),Real.rpow_natCast,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hc (pow_nonneg (q_pos K).le k)

end Shell
