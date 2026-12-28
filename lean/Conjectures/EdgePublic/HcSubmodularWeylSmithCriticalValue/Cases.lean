import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace Weyl

theorem casesEq (r p:ℕ) (e:Fin r → ℕ) (c:ℝ)
    (d m : ℕ) (hr:0<r) (hc:c = (∑ j, 1 / (p:ℝ)^(e j)) / m)
    (h0:(r:ℚ)/m = (if r = 6 then 1/6 else if r = 7 then 1/9 else 1/15))
    (h1:((r:ℚ)-1 + (if p ∣ d then 1/(p:ℚ) else 1))/m =
        (if r = 6 ∧ p = 3 then 4/27 else if r = 7 ∧ p = 2 then 13/126 else (r:ℚ)/m)) :
    ((∀ j, e j = 0) →
      c = (if r = 6 then 1/6 else if r = 7 then 1/9 else 1/15)) ∧
    ((∀ j, e j = (if j.val+1 = r ∧ p ∣ d then 1 else 0)) →
      c = (if r = 6 ∧ p = 3 then 4/27 else if r = 7 ∧ p = 2 then 13/126 else (r:ℝ)/m)) := by
  have ci (P:Prop) [Decidable P] (x y:ℚ) : ((↑(if P then x else y):ℝ)) = if P then (x:ℝ) else (y:ℝ) := by split <;> rfl
  rw [hc]
  constructor
  · intro he
    simpa [he,ci] using congrArg (fun x:ℚ => (x:ℝ)) h0
  · intro he
    let k : Fin r := ⟨r-1,by omega⟩
    have htop (j:Fin r) : j.val+1 = r ↔ j=k := by
      rw [Fin.ext_iff]
      dsimp [k]
      omega
    have heq : (∑ j, 1 / (p:ℝ)^(e j)) =
        (r:ℝ)-1 + (if p ∣ d then 1/(p:ℝ) else 1) := by
      rw [← sum_erase_add _ _ (mem_univ k)]
      congr 1
      · calc
          _ = ∑ _j ∈ (univ.erase k), (1:ℝ) :=
            sum_congr rfl fun j hj => by simp [he,htop,(mem_erase.mp hj).1]
          _ = _ := by simp [card_erase_of_mem, Nat.cast_sub hr]
      · by_cases h:p ∣ d <;> simp [he,htop,h]
    rw [heq]
    simpa [ci] using congrArg (fun x:ℚ => (x:ℝ)) h1
end Weyl
