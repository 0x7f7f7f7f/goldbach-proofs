import Conjectures.TriangleLogSaving.Ec03.MixCS
import Conjectures.TriangleLogSaving.Ec03.MixScale
import Conjectures.TriangleLogSaving.Ec03.FreqPurity

/-!
For functions of positive but decaying mean, a common slope is selected by
the fourth moments of the two centered errors. The length of the progression
outgrows the inverse square of the product of the four means.
-/

open Finset Filter
open scoped BigOperators

noncomputable section
namespace EC03

open Transfer

private theorem center_square {P : ℕ} [Fact P.Prime] {H : ZMod P → ℝ}
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (x : ZMod P) :
    (centered H x)^2 ≤ H x + (𝔼 t, H t)^2 := by
  have hm := (mean_unit hH).1
  obtain ⟨hn,hu⟩ := hH x
  unfold centered
  nlinarith [mul_nonneg hn hm]

private theorem moment {P : ℕ} [Fact P.Prime] {Z : ℕ}
    {F G H K : ZMod P → ℝ} {S : Finset ℕ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 4*kernel Z x)
    (A B : ZMod P → ℝ)
    (hb : (∑ z ∈ S, box (kernel Z) (form A B z)) ≤ 256*(𝔼 x, H x)^2*(𝔼 x, K x)^2) :
    (∑ z ∈ S, count4 F G (form A B z)^4) ≤ 4096 * (Transfer.main F G H K)^2 := by
  have h := sum_le_sum (s := S) fun z _ => weighted_corner (form A B z) hF hG
  rw [← Finset.mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  unfold Transfer.main
  ring

private theorem mix_at_scale {Z P : ℕ} [Fact P.Prime] {c η : ℝ} (S : Finset ℕ)
    (hZ : 1 ≤ Z) (hc : 0 < c) (hη : 0 ≤ η) (hη' : η ≤ c^4)
    (ht : 35290*(Z : ℝ)^7*η ≤ 1)
    (hS : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z ∧ z % 4 = 1) (hs : (S.card : ℝ) ≤ 2*(Z : ℝ))
    (hsize : 3000000 < (S.card : ℝ)*c^8) (hP : 40*Z^2 < P) (F G H K : ZMod P → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 4*kernel Z x)
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (hK : ∀ x, 0 ≤ K x ∧ K x ≤ 1)
    (hf : c ≤ 𝔼 x, F x) (hg : c ≤ 𝔼 x, G x) (hh : c ≤ 𝔼 x, H x) (hk : c ≤ 𝔼 x, K x)
    (hηH : ∀ i, ‖coeff (centered H) i‖ ≤ η)
    (hηK : ∀ i, ‖coeff (centered K) i‖ ≤ η) :
    ∃ z : ℕ, Z ≤ z ∧ z ≤ 2*Z ∧ z % 4 = 1 ∧ c^4/2 ≤ count4 F G (form H K z) := by
  have hs' : ∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z :=
    fun z hz => ⟨(hS z hz).1,(hS z hz).2.1⟩
  have hb := bound_exception (Nat.cast_nonneg _) hs (by exact_mod_cast hZ)
    hc hη hη' ht hh hk
  have hleft := purity_sum_le Z S hZ hP hs' H K (centered H) K hH hK
    (center_square hH)
    (fun x => by have := hK x; nlinarith [sq_nonneg (𝔼 t, K t)]) (center_unit hH)
    (fun x => (abs_of_nonneg (hK x).1).trans_le (hK x).2) η hηH hηK (Or.inl hηH)
  have hright := purity_sum_le Z S hZ hP hs' H K (fun _ => 𝔼 t, H t) (centered K)
    hH hK (fun x => le_add_of_nonneg_left (hH x).1) (center_square hK)
    (fun _ => (abs_of_nonneg (mean_unit hH).1).trans_le (mean_unit hH).2)
    (center_unit hK) η hηH hηK (Or.inr hηK)
  obtain ⟨z,hz,he⟩ := select_count F G H K hc hf hg hh hk S hsize
    (moment hF hG (centered H) K (hleft.trans hb))
    (moment hF hG (fun _ => 𝔼 t, H t) (centered K) (hright.trans hb))
  exact ⟨z,(hS z hz).1,(hS z hz).2.1,(hS z hz).2.2,he⟩

private theorem mix_of_ample (Z : ℕ) (c η : ℝ)
    (hu : 1 ≤ Z ∧ 0 < c ∧ 0 ≤ η ∧ η ≤ c^4 ∧ 35290*(Z : ℝ)^7*η ≤ 1 ∧
      ∃ S : Finset ℕ, (∀ z ∈ S, Z ≤ z ∧ z ≤ 2*Z ∧ z % 4 = 1) ∧
        (S.card : ℝ) ≤ 2*(Z : ℝ) ∧ 3000000 < (S.card : ℝ)*c^8) :
    ∀ (P : ℕ) [Fact P.Prime], 40*Z^2 < P →
    ∀ (F G H K : ZMod P → ℝ),
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      (∀ x, 0 ≤ G x ∧ G x ≤ 4*kernel Z x) →
      (∀ x, 0 ≤ H x ∧ H x ≤ 1) →
      (∀ x, 0 ≤ K x ∧ K x ≤ 1) →
      c ≤ (𝔼 x, F x) → c ≤ (𝔼 x, G x) →
      c ≤ (𝔼 x, H x) → c ≤ (𝔼 x, K x) →
      (∀ i, ‖coeff (fun x => H x - (𝔼 t, H t)) i‖ ≤ η) →
      (∀ i, ‖coeff (fun x => K x - (𝔼 t, K t)) i‖ ≤ η) →
      ∃ z : ℕ, Z ≤ z ∧ z ≤ 2*Z ∧ z % 4 = 1 ∧ (c)^4/2 ≤ count4 F G (form H K z) := by
  obtain ⟨hZ,hc,hη,hη',ht,S,hS,hs,hsize⟩ := hu
  intro P inst hP
  exact mix_at_scale S hZ hc hη hη' ht hS hs hsize hP

theorem mixing : ∀ᶠ U : ℕ in atTop,
    let Z := U^800
    ∀ (P : ℕ) [Fact P.Prime], 40*Z^2 < P →
    ∀ (F G H K : ZMod P → ℝ),
      (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
      (∀ x, 0 ≤ G x ∧ G x ≤ 4*kernel Z x) →
      (∀ x, 0 ≤ H x ∧ H x ≤ 1) →
      (∀ x, 0 ≤ K x ∧ K x ≤ 1) →
      1/(U : ℝ)^99 ≤ (𝔼 x, F x) → 1/(U : ℝ)^99 ≤ (𝔼 x, G x) →
      1/(U : ℝ)^99 ≤ (𝔼 x, H x) → 1/(U : ℝ)^99 ≤ (𝔼 x, K x) →
      (∀ i, ‖coeff (fun x => H x - (𝔼 t, H t)) i‖ ≤ 1/(U : ℝ)^10000) →
      (∀ i, ‖coeff (fun x => K x - (𝔼 t, K t)) i‖ ≤ 1/(U : ℝ)^10000) →
      ∃ z : ℕ, Z ≤ z ∧ z ≤ 2*Z ∧ z % 4 = 1 ∧ (1/(U : ℝ)^99)^4/2 ≤ count4 F G (form H K z) :=
  ample.mono fun U hu => mix_of_ample (U^800) (1/(U : ℝ)^99) (1/(U : ℝ)^10000) hu

end EC03
