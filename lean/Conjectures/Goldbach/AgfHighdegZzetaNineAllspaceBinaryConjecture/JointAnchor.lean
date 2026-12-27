import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TollCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from EndpointLoss in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! The box indicator as the constant term on the residue class. -/
open Finset Filter
open scoped Classical BigOperators ComplexConjugate Topology
noncomputable section
namespace NineCM.Extreme
open Fejer Edge Supply Orders

variable {a τ t η : ℝ} {z : Triple} {M E T N : ℕ} [NeZero N]

open Beam
variable [NeZero E] [DecidableEq (Residue.Ring M)]

omit [DecidableEq (Residue.Ring M)] in
theorem joint_top [NeZero M] (r : Root t) (hη : regular η) (z : Triple) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (he : 2 ∣ E) (hM : ∀ a : Expo, residueUnit (modulus M) (a ^ E) = 1) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N →
      ∀ (x : Residue.Ring M) (j : Ticket E) (W : Finset (Freq N)),
      (∀ ξ : Freq N, Near t η τ z E T j ξ → ξ ∈ W) →
      (𝔼 ξ : Freq N, if ξ ∈ W then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤
        τ^2 * rate M T ^ 2 * share M T := by
  have hu : 0 < τ/3 := by positivity
  have hv : τ/3 ≤ 1 := by linarith only [hτ']
  filter_upwards [eventually_all.mpr fun i => outside_top r hη (orient z i) hu hv he hM]
    with T h N _ hn x j W hw
  let J := Edge.wave (N:=N) (bulk M T x)
  let S := fun i => univ.filter (fun ξ : Freq N =>
    1-τ^2 ≤ ‖value t η (orient z i) E T ξ (j i)‖ ∧
      1/2 ≤ Cell.rms (value t η (orient z i) E T ξ))
  let f (i : Fin 3) (ξ : Freq N) : ℝ := if ξ ∈ S i then 0 else ‖J ξ‖^2
  have hi (i : Fin 3) : (𝔼 ξ, f i ξ) ≤ (τ/3)^2*rate M T^2*share M T := by
    refine h i N hn x (j i) (S i) ?_
    intro ξ hx hy
    exact mem_filter.mpr ⟨mem_univ _, (by linarith only [sq_nonneg τ] :
      1-τ^2 ≤ 1-(τ/3)^2).trans hx,hy⟩
  calc
    _ ≤ 𝔼 ξ, ∑ i, f i ξ := by
      refine expect_le_expect fun ξ _ => ?_
      have hh (i) : 0 ≤ f i ξ := by unfold f; split <;> positivity
      split
      · exact sum_nonneg fun i _ => hh i
      rename_i hξ
      have hn' : ∃ i, ξ ∉ S i := by
        by_contra! h'
        exact hξ (hw ξ fun i => (mem_filter.mp (h' i)).2)
      obtain ⟨i,hne⟩ := hn'
      refine le_trans ?_ (single_le_sum (f:=fun i => f i ξ) (fun i _ => hh i) (mem_univ i))
      simp only [f,ite_eq_right hne,J,le_refl]
    _ ≤ _ := by
      rw [expect_sum_comm,Fin.sum_univ_three]
      have hs := share_pos (NeZero.pos M) T
      linarith only [hi 0,hi 1,hi 2,show 0 ≤ τ^2*rate M T^2*share M T by positivity]

structure Anchor (t η a τ : ℝ) (z : Triple) (M E T N : ℕ) [NeZero E] [NeZero N]
    [DecidableEq (Residue.Ring M)] : Prop where
  size : 1 < T
  rare : rate M T ≤ 1/10
  prime : ∀ x : Residue.Ring M, IsUnit x →
    (1-τ/2)*share M T*rate M T ≤ (𝔼 ξ, Cubic81.Fejer.wave (Packet.single N M T x) ξ *
      conj (Edge.wave (bulk M T x) ξ)).re
  energy : ∀ x : Residue.Ring M, IsUnit x →
    (𝔼 ξ, ‖Cubic81.Fejer.wave (Packet.single N M T x) ξ‖^2) ≤ (1+a)*share M T*rate M T
  mass : ∀ x : Residue.Ring M, (𝔼 ξ : Freq N, ‖Edge.wave (bulk M T x) ξ‖^2) ≤
    (1+τ)*share M T
  outside : ∀ (x : Residue.Ring M) (j : Ticket E) (Z : Finset (Freq N)),
    (∀ ξ, Near t η τ z E T j ξ → ξ ∈ Z) →
    (𝔼 ξ, if ξ ∈ Z then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤
      τ^2 * rate M T ^ 2 * share M T

theorem anchor_late [NeZero M] (ht : Tiny a τ) (r : Root t) (hη : regular η) (z : Triple)
    (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N →
      Anchor t η a τ z M E T N := by
  have hM := NeZero.pos M
  filter_upwards [bulk_late (M := M) ht.pos,prime_lower ht.pos hM,
    Packet.single_bounds ht.apos hM,joint_top r hη z ht.pos ht.le_one he hm,
    (rate_zero M).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10)),
    eventually_gt_atTop (1:ℕ)] with T hb hp hs ho hr hT N _ hN
  refine ⟨hT,hr.le,?_,?_,?_,ho N hN⟩
  · intro x hx
    rw [prime_inner hN]
    exact hp x hx
  · intro x hx
    rw [wave_mass]
    exact (hs N hN x hx).1
  · intro x
    rw [bulkSignal_mass hN]
    exact hb x

variable {ι : Type} [Fintype ι] {α : ι → ℝ} {φ : ι → Freq N → ℝ}

lemma Anchor.mix (h : Anchor t η a τ z M E T N) (ht : Tiny a τ) (hm : 0 < M)
    {x : Residue.Ring M} (hx : IsUnit x) (j : Ticket E)
    (hg : Gate α φ)
    (hw : ∀ ξ : Freq N,
      Near t η τ z E T j ξ →
      1-2*τ ≤ mask τ α φ ξ)
    (hu : amount (Packet.single N M T x) τ α φ ≤ (2+a)*budget M T) :
    (1-6*τ)*share M T ≤ (𝔼 ξ, Cubic81.Fejer.wave (signal (Packet.single N M T x)
        (rate M T) τ α φ) ξ * conj (Edge.wave (bulk M T x) ξ)).re := by
  let Z : Finset (Freq N) := univ.filter fun ξ => 1-2*τ ≤ mask τ α φ ξ
  have ho := h.outside x j Z (fun ξ ha => mem_filter.mpr ⟨mem_univ _,hw ξ ha⟩)
  rw [amount_eq] at hu
  simp_rw [signal_wave]
  refine mixed_average ht (rate_pos hm h.size) h.rare (share_pos hm T) Z _ _
    (fun ξ => (1-τ)*mask τ α φ ξ) (hg.scalar_range ht) ?_
    (h.prime x hx) (h.energy x hx) (h.mass x) hu ho
  intro ξ hξ
  have hl := mul_le_mul_of_nonneg_left (mem_filter.mp hξ).2 (sub_nonneg.mpr ht.le_one)
  linarith only [hl,sq_nonneg τ]

end NineCM.Extreme

end
end
