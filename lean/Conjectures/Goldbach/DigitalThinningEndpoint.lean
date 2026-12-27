import Mathlib
open Finset
namespace DigitalEndpoint
noncomputable section
variable {n : ℕ}
private def mass (s : (Finset (Fin n))) (p : Fin n → ℝ) (x : (Finset (Fin n))) :=
  ∏ i ∈ s, if i ∈ x then p i else 1 - p i
private def avg (s : (Finset (Fin n))) (p : Fin n → ℝ) (f : (Finset (Fin n)) → ℝ) :=
  ∑ x ∈ s.powerset, mass s p x * f x

private theorem split {i : Fin n} {s : (Finset (Fin n))} (hi : i ∉ s)
    (p : Fin n → ℝ) (f : (Finset (Fin n)) → ℝ) :
    avg (insert i s) p f =
      (1 - p i) * avg s p f + p i * avg s p (fun x => f (insert i x)) := by
  unfold avg
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl (fun x hx => ?_)
    have h : i ∉ x := fun t => hi (mem_powerset.mp hx t)
    simp [mass, prod_insert hi, h, mul_assoc]
  · refine sum_congr rfl (fun x _ => ?_)
    have h : mass s p (insert i x) = mass s p x := by
      refine prod_congr rfl (fun j hj => ?_)
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      simp [hji]
    rw [show mass (insert i s) p (insert i x) = p i * mass s p (insert i x) by
          simp [mass, prod_insert hi], h, mul_assoc]

private theorem restrict (s : (Finset (Fin n))) (p q : Fin n → ℝ) (h : ∀ i ∈ s, p i = q i)
    (f : (Finset (Fin n)) → ℝ) : avg s p f = avg s q f := by
  refine sum_congr rfl (fun x _ => congrArg (· * f x) ?_)
  exact prod_congr rfl fun i hi => by rw [h i hi]

/-- 两次独立取子集，交集恰好对应逐位参数之积。 -/
private theorem thin (s : (Finset (Fin n))) (q t : Fin n → ℝ) (f : (Finset (Fin n)) → ℝ) :
    avg s t (fun z => avg s q (fun x => f (x ∩ z))) =
      avg s (fun i => q i * t i) f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [avg, mass]
  | @insert i s hi ih =>
    have branch (a : ℝ) (g k : (Finset (Fin n)) → ℝ) :
        avg s t (fun z => (1-a)*g z+a*k z) = (1-a)*avg s t g+a*avg s t k := by
      simp only [avg, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have first (z : (Finset (Fin n))) (hz : z ∈ s.powerset) :
        avg (insert i s) q (fun x => f (x ∩ z)) = avg s q (fun x => f (x ∩ z)) := by
      have hn : i ∉ z := fun h => hi (mem_powerset.mp hz h)
      rw [split hi]
      simp only [insert_inter_of_notMem hn]
      ring
    have second (z : (Finset (Fin n))) :
        avg (insert i s) q (fun x => f (x ∩ insert i z)) =
        (1 - q i) * avg s q (fun x => f (x ∩ z)) +
          q i * avg s q (fun x => f (insert i (x ∩ z))) := by
      rw [split hi]
      congr 2
      · refine sum_congr rfl fun x hx => ?_
        have hn : i ∉ x := fun h => hi (mem_powerset.mp hx h)
        simp only [inter_insert_of_notMem hn]
      · refine sum_congr rfl fun x _ => ?_
        simp only [show insert i x ∩ insert i z = insert i (x ∩ z) by
              ext j; simp; tauto]
    have aux : avg s t (fun z => avg (insert i s) q (fun x => f (x ∩ z))) =
        avg s t (fun z => avg s q (fun x => f (x ∩ z))) :=
      sum_congr rfl fun z hz => congrArg (mass s t z * ·) (first z hz)
    rw [split hi, split hi (fun j => q j * t j), aux]
    simp only [second]
    rw [branch, ih, ih (fun x => f (insert i x))]
    ring

private theorem nonneg (s : (Finset (Fin n))) (p : Fin n → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (x : (Finset (Fin n))) : 0 ≤ mass s p x := by
  refine prod_nonneg fun i hi => ?_
  split
  · exact (hp i hi).1
  · exact sub_nonneg.mpr (hp i hi).2

end
end DigitalEndpoint
open DigitalEndpoint

theorem Conjectures.Goldbach.DigitalThinningEndpoint :
  (by
  classical
  exact ∀ (n : ℕ) (s : Finset (Fin n)) (q : Fin n → ℝ),
    (∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) →
    ∀ (F : Finset (Fin n) → ℝ),
    (∀ x y : Finset (Fin n), x ⊆ y → y ⊆ s → F x ≤ F y) →
    ∀ (H : Set (Finset (Fin n) → ℝ)),
    (∀ P ∈ H, ∀ z ⊆ s, (fun x => P (x ∩ z)) ∈ H) →
    ∀ A : ℝ,
    let mass := fun (p : Fin n → ℝ) (x : Finset (Fin n)) =>
      ∏ i ∈ s, if i ∈ x then p i else 1 - p i
    let ok := fun p => ∀ P ∈ H,
      (∑ x ∈ s.powerset, mass p x * ((F x - A) * P x ^ 2)) ≤ 0
    (ok q ↔ (∀ p : Fin n → ℝ, (∀ i ∈ s, 0 ≤ p i ∧ p i ≤ q i) → ok p))) := by
  intro n s q hq F hF H hH A w ok
  refine ⟨fun h p hp P hP => ?_, fun h => h q (fun i hi => ⟨(hq i hi).1, le_rfl⟩)⟩
  let t := fun i => p i / q i
  have ht (i) (hi : i ∈ s) : 0 ≤ t i ∧ t i ≤ 1 := by
    rcases hp i hi with ⟨ha,hb⟩
    rcases (hq i hi).1.eq_or_lt with hz|hz
    · simp [t, ← hz]
    · exact ⟨div_nonneg ha hz.le, (div_le_iff₀ hz).mpr (by simpa using hb)⟩
  have he (i) (hi : i ∈ s) : p i = q i * t i := by
    by_cases hz : q i = 0
    · have h0 := (hp i hi).2
      rw [hz] at h0
      rw [le_antisymm h0 (hp i hi).1, hz, zero_mul]
    · dsimp [t]
      field_simp
  change avg s p (fun x => (F x - A) * P x ^ 2) ≤ 0
  rw [restrict s p _ he, ← thin]
  refine sum_nonpos fun z hz => mul_nonpos_of_nonneg_of_nonpos (nonneg s t ht z) ?_
  have upper := h _ (hH P hP z (mem_powerset.mp hz))
  refine le_trans ?_ upper
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (sub_le_sub (hF _ _ inter_subset_left (mem_powerset.mp hx)) le_rfl)
      (sq_nonneg _)) (nonneg s q hq x)
