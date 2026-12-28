import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

section
namespace DigitSieve
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

def tiltMass (f : ι → ℝ) : ℝ := ∑ i, f i ^ 2
def tiltEnergy (w f : ι → ℝ) : ℝ := ∑ i, w i * f i ^ 2

theorem tilt_second (w f : ι → ℝ) (K : ℝ) (hk : 0 < K)
    (hw : ∀ i, 0 ≤ w i)
    (h : tiltEnergy w f ≤ K*tiltMass f)
    (h' : tiltEnergy w (fun i => w i*f i) ≤ K*tiltMass (fun i => w i*f i)) :
    tiltMass (fun i => w i*f i) ≤ K^2*tiltMass f := by
  have aux : 0 ≤ tiltEnergy w (fun i => w i*f i) -
      2*K*tiltMass (fun i => w i*f i) + K^2*tiltEnergy w f := by
    unfold tiltEnergy tiltMass
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_nonneg
    intro i _
    nlinarith only [mul_nonneg (hw i) (sq_nonneg (w i*f i-K*f i))]
  apply le_of_mul_le_mul_left _ hk
  linear_combination h' + K^2*h + aux

theorem tilt_moments (w f : ι → ℝ) (K : ℝ) (hk : 0 < K)
    (hw : ∀ i, 0 ≤ w i) (m : ℕ)
    (he : ∀ j ≤ m, tiltEnergy w (fun i => w i ^ j * f i) ≤
        K*tiltMass (fun i => w i ^ j * f i)) :
    tiltMass (fun i => w i ^ m * f i) ≤ (K^m)^2*tiltMass f := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hl := he (m+1) le_rfl
    simp only [pow_succ', mul_assoc] at hl
    have ht := tilt_second w (fun i => w i ^ m * f i) K hk hw
      (he m (Nat.le_succ m)) hl
    rw [show (fun i => w i ^ (m+1)*f i) = (fun i => w i*(w i ^ m * f i)) by
      funext i; rw [pow_succ', mul_assoc]]
    refine ht.trans ?_
    rw [pow_succ' K m, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih fun j h => he j (h.trans (Nat.le_succ m))) (sq_nonneg _)

theorem tilt_cut (w f : ι → ℝ) (m : ℕ) (D : ℝ) (hd : 0 ≤ D)
    (s : Finset ι) (h : ∀ i ∈ s, D ≤ w i) :
    (D^m)^2 * ∑ i ∈ s, f i ^ 2 ≤ tiltMass (fun i => w i ^ m * f i) := by
  unfold tiltMass
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; positivity))
  apply sum_le_sum
  intro i hi
  rw [mul_pow]
  have hw := h i hi
  gcongr

theorem tilt_replace (g p h : ι → ℝ) (B : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ i, g i ≤ B) :
    tiltEnergy g p ≤ 2*tiltEnergy g h + 2*B*tiltMass (fun i => h i-p i) := by
  unfold tiltEnergy tiltMass
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith only [mul_nonneg (hg i) (sq_nonneg (2*h i-p i)),
    mul_nonneg (sub_nonneg.mpr (hb i)) (sq_nonneg (h i-p i))]

theorem tilt_compare (g p h : ι → ℝ) (B a c : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hb : ∀ i, g i ≤ B)
    (hl : a*tiltMass p ≤ tiltEnergy g p)
    (hu : tiltEnergy g p ≤ c*tiltMass p) (hc : 0 ≤ c)
    (ho : tiltMass p + tiltMass (fun i => h i-p i) = tiltMass h) :
    a/2*tiltMass h - (a/2+B)*tiltMass (fun i => h i-p i) ≤ tiltEnergy g h ∧
    tiltEnergy g h ≤ 2*c*tiltMass h + 2*B*tiltMass (fun i => h i-p i) := by
  have h₁ := tilt_replace g p h B hg hb
  have h₂ := tilt_replace g h p B hg hb
  have he : tiltMass (fun i => p i-h i) = tiltMass (fun i => h i-p i) := by
    unfold tiltMass
    exact sum_congr rfl (fun i _ => by ring)
  rw [he] at h₂
  have hp : tiltMass p ≤ tiltMass h := by
    rw [← ho]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · linear_combination hl/2 + h₁/2 - a/2*ho
  · linarith only [h₂, hu, mul_le_mul_of_nonneg_left hp hc]

theorem tilt_pair (u v : ℝ) :
    (u-v)^2/2 = (u^2+v^2)/2-u*v := by ring

end
end DigitSieve
end

theorem Conjectures.Goldbach.SpectralCutComparison :
  (by
  classical
  exact ∀ (I X : Type) [Fintype I] [Fintype X] (U : (I → ℝ) →ₗ[ℝ] (X → ℝ))
    (w f : I → ℝ) (g : X → ℝ) (S : Finset I) (m : ℕ) (K D a c B : ℝ),
    (∀ z, ∑ x, (U z x)^2 = ∑ i, (z i)^2) →
    0 < K → 0 ≤ D → 0 ≤ a → 0 ≤ c → 0 ≤ B →
    (∀ i, 0 ≤ w i) → (∀ i ∈ S, D ≤ w i) → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ B) →
    (∀ j ≤ m, ∑ i, w i * (w i ^ j * f i)^2 ≤ K * ∑ i, (w i ^ j * f i)^2) →
    let p := U (fun i => if i ∈ S then 0 else f i)
    let h := U f
    let M := fun z : X → ℝ => ∑ x, (z x)^2
    let E := fun z : X → ℝ => ∑ x, g x * (z x)^2
    a*M p ≤ E p → E p ≤ c*M p →
    (D^m)^2 * (a/2*M h - E h) ≤ (a/2+B)*(K^m)^2*M h ∧
    (D^m)^2 * (E h - 2*c*M h) ≤ 2*B*(K^m)^2*M h) := by
  classical
  intro I X _ _ U w f g S m K D a c B iso hk hd ha hc hb hw hs hg hub hj p h M E hl hu
  let z := fun i => if i ∈ S then (0:ℝ) else f i
  have tail : M (h-p) = ∑ i ∈ S, (f i)^2 := by
    change (∑ x, ((U f-U z) x)^2) = _
    rw [← map_sub,iso]
    rw [show S = Finset.univ.filter (fun i => i ∈ S) by ext; simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi,z]
  have orth : M p + M (h-p) = M h := by
    rw [tail]
    change (∑ x, (U z x)^2) + _ = ∑ x, (U f x)^2
    rw [iso,iso,show S = Finset.univ.filter (fun i => i ∈ S) by ext; simp,Finset.sum_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi,z]
  have mass : M h = DigitSieve.tiltMass f := iso f
  have cut : (D^m)^2 * M (h-p) ≤ (K^m)^2 * M h := by
    rw [tail,mass]
    exact (DigitSieve.tilt_cut w f m D hd S hs).trans
      (DigitSieve.tilt_moments w f K hk hw m hj)
  have cmp := DigitSieve.tilt_compare g p h B a c hg hub hl hu hc orth
  change a/2*M h - (a/2+B)*M (h-p) ≤ E h ∧ E h ≤ 2*c*M h + 2*B*M (h-p) at cmp
  constructor
  · have l := mul_le_mul_of_nonneg_left (sub_le_comm.mp cmp.1) (sq_nonneg (D^m))
    exact l.trans (by
      rw [mul_left_comm, mul_assoc (a/2+B)]
      exact mul_le_mul_of_nonneg_left cut (by positivity))
  · have u := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr cmp.2) (sq_nonneg (D^m))
    exact u.trans (by
      rw [mul_left_comm, mul_assoc (2*B)]
      exact mul_le_mul_of_nonneg_left cut (by positivity))
