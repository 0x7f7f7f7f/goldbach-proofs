import Conjectures.Goldbach.RoughShiftExceptionalSet.Part006

/-! 上界用的两个网格点向外取整。在分块右端添加最后一个点。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section

def broadNodes (M : ℕ) := insert M (nodes M)

theorem broad_nodes_card (M : ℕ) : (broadNodes M).card ≤ meshSize + 2 :=
  (card_insert_le M (nodes M)).trans (Nat.add_le_add_right (nodes_card M) 1)

theorem aligned_up {M k : ℕ} (_hk : k ≤ M) :
    min M (aligned M k + meshStep M) ∈ broadNodes M := by
  apply mem_insert.mpr
  rcases le_total M (aligned M k + meshStep M) with he|he
  · exact .inl (min_eq_left he)
  right
  rw [min_eq_right he]
  have h' := aligned_mem he
  have hid : aligned M (aligned M k + meshStep M) = aligned M k + meshStep M := by
    let q := k / meshStep M
    have heq : aligned M k + meshStep M = (q+1)*meshStep M := by
      rw [add_mul,one_mul]
      rfl
    rw [heq]
    unfold aligned
    rw [Nat.mul_div_cancel _ (show 0 < meshStep M from Nat.succ_pos _)]
  rwa [hid] at h'

theorem row_nodes {M n a b : ℕ} (hn : n ≤ M) :
    ∃ U ∈ broadNodes M, ∃ V ∈ broadNodes M,
      V ≤ U ∧ V ≤ a-1 ∧ min b n ≤ U ∧
      min U (n-1) - min V (n-1) ≤ b-a + 2*meshStep M := by
  let u := min b n
  let v := min (min a b - 1) n
  let V := aligned M v
  let U := min M (aligned M u + meshStep M)
  have hu : u ≤ M := (min_le_right ..).trans hn
  have hv : v ≤ M := (min_le_right ..).trans hn
  refine ⟨U,aligned_up hu,V,mem_insert_of_mem (aligned_mem hv),?_⟩
  have h₁ := aligned_bounds M v
  have h₂ := aligned_bounds M u
  unfold U V
  dsimp [u,v] at *
  omega

theorem node_gap {M n a b U V : ℕ} (hn : meshSize ≤ n) (hx : Shell M n)
    (h : min U (n-1) - min V (n-1) ≤ b-a + 2*meshStep M) :
    ((min U (n-1):ℕ):ℝ) - ((min V (n-1):ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) + 6/meshSize*n := by
  have h' : ((min U (n-1):ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) + 2*meshStep M + ((min V (n-1):ℕ):ℝ) :=
    by exact_mod_cast Nat.sub_le_iff_le_add.mp h
  have hm : 0 < (meshSize:ℝ) := by norm_num [meshSize]
  have hs : 2*(meshStep M:ℝ) ≤ 6/meshSize*n := by
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc (meshSize:ℝ) (6/meshSize),mul_div_cancel₀ _ hm.ne']
    linarith only [step_small hn hx]
  linarith only [h',hs]

end
end ExceptionalSetResearch.RoughShift
