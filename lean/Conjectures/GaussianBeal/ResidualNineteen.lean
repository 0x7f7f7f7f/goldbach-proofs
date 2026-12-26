import Conjectures.GaussianBeal.ResidualNineteen.FinalStep
import Conjectures.GaussianBeal.ResidualNineteen.Case1x1
import Conjectures.GaussianBeal.ResidualNineteen.Case2x0
import Conjectures.GaussianBeal.ResidualNineteen.Case2x1
import Conjectures.GaussianBeal.ResidualNineteen.Case2x2
import Conjectures.GaussianBeal.ResidualNineteen.Case3x0
import Conjectures.GaussianBeal.ResidualNineteen.Case3x1
import Conjectures.GaussianBeal.ResidualNineteen.Case3x2
import Conjectures.GaussianBeal.ResidualNineteen.Case3x3
import Conjectures.GaussianBeal.ResidualNineteen.Case4x0
import Conjectures.GaussianBeal.ResidualNineteen.Case4x1
import Conjectures.GaussianBeal.ResidualNineteen.Case4x2
import Conjectures.GaussianBeal.ResidualNineteen.Case4x3
import Conjectures.GaussianBeal.ResidualNineteen.Case4x4
import Conjectures.GaussianBeal.ResidualNineteen.Case5x0
import Conjectures.GaussianBeal.ResidualNineteen.Case5x1
import Conjectures.GaussianBeal.ResidualNineteen.Case5x2
import Conjectures.GaussianBeal.ResidualNineteen.Case5x3
import Conjectures.GaussianBeal.ResidualNineteen.Case5x4
import Conjectures.GaussianBeal.ResidualNineteen.Case5x5
import Conjectures.GaussianBeal.ResidualNineteen.Case6x0
import Conjectures.GaussianBeal.ResidualNineteen.Case6x1
import Conjectures.GaussianBeal.ResidualNineteen.Case6x2
import Conjectures.GaussianBeal.ResidualNineteen.Case6x3
import Conjectures.GaussianBeal.ResidualNineteen.Case6x4
import Conjectures.GaussianBeal.ResidualNineteen.Case6x5
import Conjectures.GaussianBeal.ResidualNineteen.Case6x6
import Conjectures.GaussianBeal.ResidualNineteen.Case7x0
import Conjectures.GaussianBeal.ResidualNineteen.Case7x1
import Conjectures.GaussianBeal.ResidualNineteen.Case7x2
import Conjectures.GaussianBeal.ResidualNineteen.Case7x3
import Conjectures.GaussianBeal.ResidualNineteen.Case7x4
import Conjectures.GaussianBeal.ResidualNineteen.Case7x5
import Conjectures.GaussianBeal.ResidualNineteen.Case7x6
import Conjectures.GaussianBeal.ResidualNineteen.Case7x7
import Conjectures.GaussianBeal.ResidualNineteen.Case8x0
import Conjectures.GaussianBeal.ResidualNineteen.Case8x1
import Conjectures.GaussianBeal.ResidualNineteen.Case8x2
import Conjectures.GaussianBeal.ResidualNineteen.Case8x3
import Conjectures.GaussianBeal.ResidualNineteen.Case8x4
import Conjectures.GaussianBeal.ResidualNineteen.Case8x5
import Conjectures.GaussianBeal.ResidualNineteen.Case8x6
import Conjectures.GaussianBeal.ResidualNineteen.Case8x7
import Conjectures.GaussianBeal.ResidualNineteen.Case9x0
import Conjectures.GaussianBeal.ResidualNineteen.Case9x1
import Conjectures.GaussianBeal.ResidualNineteen.Case9x2
import Conjectures.GaussianBeal.ResidualNineteen.Case9x3
import Conjectures.GaussianBeal.ResidualNineteen.Case9x4
import Conjectures.GaussianBeal.ResidualNineteen.Case9x5
import Conjectures.GaussianBeal.ResidualNineteen.Case9x6
import Conjectures.GaussianBeal.ResidualNineteen.Case10x0
import Conjectures.GaussianBeal.ResidualNineteen.Case10x1
import Conjectures.GaussianBeal.ResidualNineteen.Case10x2
import Conjectures.GaussianBeal.ResidualNineteen.Case10x3
import Conjectures.GaussianBeal.ResidualNineteen.Case10x4
import Conjectures.GaussianBeal.ResidualNineteen.Case10x5
import Conjectures.GaussianBeal.ResidualNineteen.Case11x0
import Conjectures.GaussianBeal.ResidualNineteen.Case11x1
import Conjectures.GaussianBeal.ResidualNineteen.Case11x2

namespace G33
private theorem shutCase1x1 : Shut 19 (1,1) := by
  apply finish Case1x1.done
  simp

private theorem shutCase2x0 : Shut 19 (2,0) := by
  apply finish Case2x0.done
  simp

private theorem shutCase2x1 : Shut 19 (2,1) := by
  apply finish Case2x1.done
  simp

private theorem shutCase2x2 : Shut 19 (2,2) := by
  apply finish Case2x2.done
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact ⟨0,0,by decide,by decide⟩

private theorem shutCase3x0 : Shut 19 (3,0) := by
  apply finish Case3x0.done
  simp

private theorem shutCase3x1 : Shut 19 (3,1) := by
  apply finish Case3x1.done
  simp

private theorem shutCase3x2 : Shut 19 (3,2) := by
  apply finish Case3x2.done
  simp

private theorem shutCase3x3 : Shut 19 (3,3) := by
  apply finish Case3x3.done
  simp

private theorem shutCase4x0 : Shut 19 (4,0) := by
  apply finish Case4x0.done
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact ⟨-32,-32,by decide,by decide⟩
  · exact ⟨-32,32,by decide,by decide⟩

private theorem shutCase4x1 : Shut 19 (4,1) := by
  apply finish Case4x1.done
  simp

private theorem shutCase4x2 : Shut 19 (4,2) := by
  apply finish Case4x2.done
  simp

private theorem shutCase4x3 : Shut 19 (4,3) := by
  apply finish Case4x3.done
  simp

private theorem shutCase4x4 : Shut 19 (4,4) := by
  apply finish Case4x4.done
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨-128,0,by decide,by decide⟩
  · exact ⟨0,-128,by decide,by decide⟩
  · exact ⟨128,0,by decide,by decide⟩

private theorem shutCase5x0 : Shut 19 (5,0) := by
  apply finish Case5x0.done
  simp

private theorem shutCase5x1 : Shut 19 (5,1) := by
  apply finish Case5x1.done
  simp

private theorem shutCase5x2 : Shut 19 (5,2) := by
  apply finish Case5x2.done
  simp

private theorem shutCase5x3 : Shut 19 (5,3) := by
  apply finish Case5x3.done
  simp

private theorem shutCase5x4 : Shut 19 (5,4) := by
  apply finish Case5x4.done
  simp

private theorem shutCase5x5 : Shut 19 (5,5) := by
  apply finish Case5x5.done
  simp

private theorem shutCase6x0 : Shut 19 (6,0) := by
  apply finish Case6x0.done
  simp

private theorem shutCase6x1 : Shut 19 (6,1) := by
  apply finish Case6x1.done
  simp

private theorem shutCase6x2 : Shut 19 (6,2) := by
  apply finish Case6x2.done
  simp

private theorem shutCase6x3 : Shut 19 (6,3) := by
  apply finish Case6x3.done
  simp

private theorem shutCase6x4 : Shut 19 (6,4) := by
  apply finish Case6x4.done
  simp

private theorem shutCase6x5 : Shut 19 (6,5) := by
  apply finish Case6x5.done
  simp

private theorem shutCase6x6 : Shut 19 (6,6) := by
  apply finish Case6x6.done
  simp

private theorem shutCase7x0 : Shut 19 (7,0) := by
  apply finish Case7x0.done
  simp

private theorem shutCase7x1 : Shut 19 (7,1) := by
  apply finish Case7x1.done
  simp

private theorem shutCase7x2 : Shut 19 (7,2) := by
  apply finish Case7x2.done
  simp

private theorem shutCase7x3 : Shut 19 (7,3) := by
  apply finish Case7x3.done
  simp

private theorem shutCase7x4 : Shut 19 (7,4) := by
  apply finish Case7x4.done
  simp

private theorem shutCase7x5 : Shut 19 (7,5) := by
  apply finish Case7x5.done
  simp

private theorem shutCase7x6 : Shut 19 (7,6) := by
  apply finish Case7x6.done
  simp

private theorem shutCase7x7 : Shut 19 (7,7) := by
  apply finish Case7x7.done
  simp

private theorem shutCase8x0 : Shut 19 (8,0) := by
  apply finish Case8x0.done
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨-256,-256,by decide,by decide⟩
  · exact ⟨0,0,by decide,by decide⟩
  · exact ⟨-256,256,by decide,by decide⟩

private theorem shutCase8x1 : Shut 19 (8,1) := by
  apply finish Case8x1.done
  simp

private theorem shutCase8x2 : Shut 19 (8,2) := by
  apply finish Case8x2.done
  simp

private theorem shutCase8x3 : Shut 19 (8,3) := by
  apply finish Case8x3.done
  simp

private theorem shutCase8x4 : Shut 19 (8,4) := by
  apply finish Case8x4.done
  simp

private theorem shutCase8x5 : Shut 19 (8,5) := by
  apply finish Case8x5.done
  simp

private theorem shutCase8x6 : Shut 19 (8,6) := by
  apply finish Case8x6.done
  simp

private theorem shutCase8x7 : Shut 19 (8,7) := by
  apply finish Case8x7.done
  simp

private theorem shutCase9x0 : Shut 19 (9,0) := by
  apply finish Case9x0.done
  simp

private theorem shutCase9x1 : Shut 19 (9,1) := by
  apply finish Case9x1.done
  simp

private theorem shutCase9x2 : Shut 19 (9,2) := by
  apply finish Case9x2.done
  simp

private theorem shutCase9x3 : Shut 19 (9,3) := by
  apply finish Case9x3.done
  simp

private theorem shutCase9x4 : Shut 19 (9,4) := by
  apply finish Case9x4.done
  simp

private theorem shutCase9x5 : Shut 19 (9,5) := by
  apply finish Case9x5.done
  simp

private theorem shutCase9x6 : Shut 19 (9,6) := by
  apply finish Case9x6.done
  simp

private theorem shutCase10x0 : Shut 19 (10,0) := by
  apply finish Case10x0.done
  simp

private theorem shutCase10x1 : Shut 19 (10,1) := by
  apply finish Case10x1.done
  simp

private theorem shutCase10x2 : Shut 19 (10,2) := by
  apply finish Case10x2.done
  simp

private theorem shutCase10x3 : Shut 19 (10,3) := by
  apply finish Case10x3.done
  simp

private theorem shutCase10x4 : Shut 19 (10,4) := by
  apply finish Case10x4.done
  simp

private theorem shutCase10x5 : Shut 19 (10,5) := by
  apply finish Case10x5.done
  simp

private theorem shutCase11x0 : Shut 19 (11,0) := by
  apply finish Case11x0.done
  simp

private theorem shutCase11x1 : Shut 19 (11,1) := by
  apply finish Case11x1.done
  simp

private theorem shutCase11x2 : Shut 19 (11,2) := by
  apply finish Case11x2.done
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact ⟨0,0,by decide,by decide⟩

private def points : List (Nat × Nat) :=
  [(1,1), (2,0), (2,1), (2,2), (3,0), (3,1), (3,2), (3,3), (4,0), (4,1), (4,2), (4,3), (4,4), (5,0), (5,1), (5,2), (5,3), (5,4), (5,5), (6,0), (6,1), (6,2), (6,3), (6,4), (6,5), (6,6), (7,0), (7,1), (7,2), (7,3), (7,4), (7,5), (7,6), (7,7), (8,0), (8,1), (8,2), (8,3), (8,4), (8,5), (8,6), (8,7), (9,0), (9,1), (9,2), (9,3), (9,4), (9,5), (9,6), (10,0), (10,1), (10,2), (10,3), (10,4), (10,5), (11,0), (11,1), (11,2)]

set_option maxHeartbeats 2500000 in
private theorem every : ∀ t ∈ points, Shut 19 t := by
  unfold points
  exact
    sector shutCase1x1 <|
    sector shutCase2x0 <|
    sector shutCase2x1 <|
    sector shutCase2x2 <|
    sector shutCase3x0 <|
    sector shutCase3x1 <|
    sector shutCase3x2 <|
    sector shutCase3x3 <|
    sector shutCase4x0 <|
    sector shutCase4x1 <|
    sector shutCase4x2 <|
    sector shutCase4x3 <|
    sector shutCase4x4 <|
    sector shutCase5x0 <|
    sector shutCase5x1 <|
    sector shutCase5x2 <|
    sector shutCase5x3 <|
    sector shutCase5x4 <|
    sector shutCase5x5 <|
    sector shutCase6x0 <|
    sector shutCase6x1 <|
    sector shutCase6x2 <|
    sector shutCase6x3 <|
    sector shutCase6x4 <|
    sector shutCase6x5 <|
    sector shutCase6x6 <|
    sector shutCase7x0 <|
    sector shutCase7x1 <|
    sector shutCase7x2 <|
    sector shutCase7x3 <|
    sector shutCase7x4 <|
    sector shutCase7x5 <|
    sector shutCase7x6 <|
    sector shutCase7x7 <|
    sector shutCase8x0 <|
    sector shutCase8x1 <|
    sector shutCase8x2 <|
    sector shutCase8x3 <|
    sector shutCase8x4 <|
    sector shutCase8x5 <|
    sector shutCase8x6 <|
    sector shutCase8x7 <|
    sector shutCase9x0 <|
    sector shutCase9x1 <|
    sector shutCase9x2 <|
    sector shutCase9x3 <|
    sector shutCase9x4 <|
    sector shutCase9x5 <|
    sector shutCase9x6 <|
    sector shutCase10x0 <|
    sector shutCase10x1 <|
    sector shutCase10x2 <|
    sector shutCase10x3 <|
    sector shutCase10x4 <|
    sector shutCase10x5 <|
    sector shutCase11x0 <|
    sector shutCase11x1 <|
    sector shutCase11x2 <|
    by simp

set_option maxHeartbeats 3000000 in
private theorem supported {x y : Nat} (hx : x ≤ 11) (hy : y ≤ x)
    (hl : 2 ≤ x*x+y*y) (hu : x*x+y*y ≤ 127) : Shut 19 (x,y) := by
  have hc : spanB (fun i => spanB (fun j =>
      decide (2 ≤ i*i+j*j → i*i+j*j ≤ 127 → (i,j) ∈ points)) 0 (i+1)) 0 12 = true := by
    decide +kernel
  have h1 := readSpan hc (Nat.zero_le x) (by omega)
  have h2 := readSpan h1 (Nat.zero_le y) (by omega)
  exact every _ ((of_decide_eq_true h2) hl hu)

end G33

theorem Conjectures.GaussianBeal.ResidualNineteen : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N b ≤ 177101353 →
    N c ≤ 127 →
    (0 ≤ c.im ∧ c.im ≤ c.re) →
    (∀ e : ℤ, 25 ∣ e ^ 2 + 1 →
      let f := fun z : GaussianInt => z.re + e * z.im
      (5 ∣ f a → 25 ∣ (f c) ^ 4 - 1) ∧ (5 ∣ f c → 25 ∣ (f a) ^ 4 - 1)) →
    a ^ 3 + b ^ 5 ≠ c ^ 19) := by
  intro a b c _ _ _ hl _ _ cop hb hc hs _
  obtain ⟨x,y,hx,hy,h1,h2,hr,hi⟩ := G33.c_box hl hc hs
  exact G33.excluded hr hi hb hl cop (G33.supported hx hy h1 h2)
