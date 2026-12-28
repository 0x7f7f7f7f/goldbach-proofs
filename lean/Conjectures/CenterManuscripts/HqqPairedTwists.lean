import Mathlib
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Final
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Selection

theorem Conjectures.CenterManuscripts.HqqPairedTwists : (by
  classical
  exact let pt := fun (d j : ℕ) => ∃ r y : ℚ, y ≠ 0 ∧ (let x := (j:ℚ)*r^2; y^2=x^3-(d:ℚ)^2*x); let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8=7 ∧ k % 8=1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); (∀ j k : ℕ, ok j k → ∃ n : ℕ, 0 < n ∧ Squarefree n ∧ n % 8=5 ∧ j ∣ n ∧ Nat.Coprime n k ∧ pt n j ∧ pt (n*k) j)) := by
  dsimp only
  rintro j k ⟨hj,hk,hs,ht,hc,hj8,hk8,hp,hq⟩
  exact HqqPT.paired_of_triangles HqqPT.rigid_triangle ⟨hj,hk,hs,ht,hc,hj8,hk8,hp,hq⟩
