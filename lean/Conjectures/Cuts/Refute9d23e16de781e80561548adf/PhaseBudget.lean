import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedDecay
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseEnvelope

open Real ComplexConjugate

namespace P61.Base
noncomputable section

theorem SeedDecay.initial_beta {B : Base} {H C β τ : ℝ} {i : ℕ × ℤ} {X : ℝ}
    (hH : 0 < H) (hC : 0 ≤ C) (hτ : τ ≤ (√H)⁻¹ / 2)
    (hB : 3 * SeedDecay.constant C H 2 ≤ β * B.α) (hi : i.2 ≠ 0)
    (h : SeedDecay.Moments B H C 2 i X) :
    X * SeedDecay.weight B τ i ≤ β * B.α⁻¹ / 3 := by
  have hc := mul_nonneg (SeedDecay.constant_nonneg hC hH 2) (sq_nonneg B.α⁻¹)
  refine (SeedDecay.weighted hc hτ (SeedDecay.decay hH hC hi h)).trans ?_
  have hu := mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ B.alpha_pos).mpr hB) B.r_pos.le
  linarith only [hu]

namespace PhaseBudget

structure Params where
  H : ℝ
  C : ℝ
  τ : ℝ
  β : ℝ
  D : ℝ
  Hpos : 0 < H
  Cnonneg : 0 ≤ C
  τpos : 0 < τ
  rate : τ ≤ (√H)⁻¹ / 2
  βpos : 0 < β
  Dnonneg : 0 ≤ D

namespace Params

variable (P : Params) {B : Base} {i : ℕ × ℤ} {L : ℕ} {E : Finset (ℕ × ℤ)}
    {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {δ κ : ℝ}

def cutoff : ℝ := max (3 * SeedDecay.constant P.C P.H 2 / P.β) ((3 * P.D) ^ 2)

def radius (B : Base) : ℝ := P.β * B.α⁻¹

def weight (B : Base) := SeedDecay.weight B P.τ

def target (B : Base) (i : ℕ × ℤ) : ℝ := P.radius B / P.weight B i

theorem radius_pos (B : Base) : 0 < P.radius B := mul_pos P.βpos B.r_pos

theorem weight_ge (B : Base) (i : ℕ × ℤ) : 1 ≤ P.weight B i :=
  SeedDecay.one_le_weight B P.τpos.le i

theorem weight_bar (B : Base) (i : ℕ × ℤ) : P.weight B (barFreq i) = P.weight B i := by
  simp [weight, SeedDecay.weight, B.mass_eq, barFreq]

theorem target_pos (B : Base) (i : ℕ × ℤ) : 0 < P.target B i :=
  div_pos (P.radius_pos B) (zero_lt_one.trans_le (P.weight_ge B i))

theorem exists_large (A₀ : ℝ) :
    ∃ B : Base, A₀ ≤ B.α ∧ P.cutoff ≤ B.α := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max A₀ P.cutoff)
  obtain ⟨B, hB⟩ := P61.exists_base N
  have ha : (N : ℝ) ≤ B.a := by exact_mod_cast hB
  have hal : (B.a : ℝ) ≤ B.α := by rw [B.hα]; exact le_add_of_nonneg_right B.q_pos.le
  exact ⟨B, max_le_iff.mp (hN.le.trans (ha.trans hal))⟩

theorem initial (hB : P.cutoff ≤ B.α) (hi : B.Valid i)
    (h : SeedDecay.Moments B P.H P.C 2 i ‖B.blockCoeff v p 0 L i‖) :
    ‖B.blockCoeff v p 0 L i‖ * P.weight B i ≤ P.radius B / 3 := by
  have hb := (div_le_iff₀ P.βpos).mp (max_le_iff.mp hB).1
  rw [mul_comm B.α] at hb
  exact SeedDecay.initial_beta P.Hpos P.Cnonneg P.rate hb hi.1 h

theorem error_le (hB : P.cutoff ≤ B.α) :
    P.D * √(B.α⁻¹) * P.radius B ≤ P.radius B / 3 := by
  have hb : (3 * P.D) ^ 2 ≤ B.α := (max_le_iff.mp hB).2
  have hs : (3 * P.D * √(B.α⁻¹)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt B.r_pos.le, mul_inv_le_iff₀ B.alpha_pos, one_mul]
    exact hb
  have hd : P.D * √(B.α⁻¹) ≤ 1 / 3 := by nlinarith only [hs]
  exact (mul_le_mul_of_nonneg_right hd (P.radius_pos B).le).trans_eq (by ring)

def ResponseAt (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ)
    (E : Finset (ℕ × ℤ)) (L : ℕ) : Prop :=
  ∀ s : ℕ × ℤ → ℂ, (∀ i ∈ E, FourPhase.Axis (s i)) →
    (∀ i ∈ E, s (barFreq i) = conj (s i)) →
    ∃ G A, SmallBlocks G δ κ A ∧ ∀ i ∈ E,
      ‖B.blockCoeff v p G L i - B.blockCoeff v p 0 L i - P.target B i • s i‖ *
        P.weight B i ≤ P.D * √(B.α⁻¹) * P.radius B

def Moments (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ i, B.Valid i →
    SeedDecay.Moments B P.H P.C 2 i ‖B.blockCoeff v p 0 L i‖

def Responses (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (δ κ : ℝ) : Prop :=
  ∀ E : Finset (ℕ × ℤ), E.Nonempty → (∀ i ∈ E, B.Valid i) →
    (∀ i ∈ E, barFreq i ∈ E) →
    ∀ L₀ : ℕ, ∃ L ≥ max L₀ 2, P.ResponseAt B v p δ κ E L

theorem estimate (hB : P.cutoff ≤ B.α) (hv : ∀ i ∈ E, B.Valid i)
    (hm : ∀ i ∈ E, SeedDecay.Moments B P.H P.C 2 i ‖B.blockCoeff v p 0 L i‖)
    (hr : P.ResponseAt B v p δ κ E L) :
    B.PhaseBlockEstimate v p δ κ E (P.weight B) (P.radius B) L := by
  refine ⟨P.radius_pos B, fun i _ => P.weight_ge B i, fun i _ => P.weight_bar B i,
    fun i hi => P.initial hB (hv i hi) (hm i hi), ?_⟩
  intro s ha hc
  obtain ⟨G, A, hg, he⟩ := hr s ha hc
  exact ⟨G, A, hg, fun i hi => (he i hi).trans (P.error_le hB)⟩

theorem envelope (h : B.PhaseBlockEstimate v p δ κ E (P.weight B) (P.radius B) L) :
    B.PhaseEnvelope v p δ κ E (P.target B) L := by
  have unscale (i) {X : ℝ} (hx : X * P.weight B i ≤ P.radius B / 3) :
      X ≤ P.target B i / 3 := by
    unfold target
    rw [div_right_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le (P.weight_ge B i))).mpr hx
  refine ⟨fun i _ => P.target_pos B i, fun i _ => by simp only [target, P.weight_bar],
    fun i hi => unscale i (h.initial i hi), ?_⟩
  intro s ha hc
  obtain ⟨G, A, hg, he⟩ := h.remainder s ha hc
  exact ⟨G, A, hg, fun i hi => unscale i (he i hi)⟩

theorem at_length (hB : P.cutoff ≤ B.α) (hm : P.Moments B v p)
    (hr : P.Responses B v p δ κ) (hE : E.Nonempty) (hv : ∀ i ∈ E, B.Valid i)
    (hb : ∀ i ∈ E, barFreq i ∈ E) (L₀ : ℕ) :
    ∃ L ≥ max L₀ 2, B.PhaseBlockEstimate v p δ κ E (P.weight B) (P.radius B) L ∧
      B.PhaseEnvelope v p δ κ E (P.target B) L := by
  obtain ⟨L, hL, he⟩ := hr E hE hv hb L₀
  have hx := P.estimate hB hv (fun i hi => hm L ((le_max_right _ _).trans hL) i (hv i hi)) he
  exact ⟨L, hL, hx, P.envelope hx⟩

theorem envelopes (hB : P.cutoff ≤ B.α) (hm : P.Moments B v p)
    (hr : P.Responses B v p δ κ) : B.PhaseEnvelopes v p δ κ := by
  intro E hE hv hb L₀
  obtain ⟨L, hL, _, he⟩ := P.at_length hB hm hr hE hv hb L₀
  exact ⟨L, (le_max_left _ _).trans hL, P.target B, he⟩

theorem densityLaws (hB : P.cutoff ≤ B.α) (h₀ : B.Initial v p δ κ)
    (hm : P.Moments B v p) (hr : P.Responses B v p δ κ) : B.DensityLaws :=
  (P.envelopes hB hm hr).densityLaws h₀

end Params
end PhaseBudget
end
end P61.Base
