import Conjectures.GaussianBeal.QuarticThirteen.CQBaseGrid
namespace QuarticOdd.Axis

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def cell (b r s : G) (j : ℕ × ℕ × ℕ) (n : G) : Bool :=
  let l := j.2.2
  let c := n*r^j.1*s^j.2.1*3^l
  if 0≤c.re ∧ 0≤c.im ∧ 2≤N c ∧ N c≤31066 ∧ N b^4 ≤ 4*N c then
    !divides (b^2) (4*c) || inspect b n c l
  else true

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def group (b r s : G) : Bool :=
  (series r s).all fun v => (disk r s).all (cell b r s v)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def catalog : List (G × G × G) := [
  (⟨1,0⟩,⟨1,0⟩,⟨1,0⟩),
  (⟨1,1⟩,⟨1,1⟩,⟨1,0⟩),
  (⟨1,2⟩,⟨1,2⟩,⟨1,0⟩),
  (⟨1,3⟩,⟨1,1⟩,⟨2,1⟩),
  (⟨1,4⟩,⟨1,4⟩,⟨1,0⟩),
  (⟨2,0⟩,⟨1,1⟩,⟨1,0⟩),
  (⟨2,1⟩,⟨2,1⟩,⟨1,0⟩),
  (⟨2,2⟩,⟨1,1⟩,⟨1,0⟩),
  (⟨2,3⟩,⟨2,3⟩,⟨1,0⟩),
  (⟨3,0⟩,⟨1,0⟩,⟨1,0⟩),
  (⟨3,1⟩,⟨1,1⟩,⟨1,2⟩),
  (⟨3,2⟩,⟨3,2⟩,⟨1,0⟩),
  (⟨3,3⟩,⟨1,1⟩,⟨1,0⟩),
  (⟨4,0⟩,⟨1,1⟩,⟨1,0⟩),
  (⟨4,1⟩,⟨4,1⟩,⟨1,0⟩)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem covers {b : G} (hb : Reg b) (hy : N b≤18) :
    ∃ r s : G, (b,r,s)∈catalog := by
  have a := grid_cut (u:=b) (k:=4) (by omega)
  have e : b ∈ rectangle 1 4 0 4 :=
    mem_R ⟨hb.1,by omega⟩ ⟨hb.2,by omega⟩
  have test : (rectangle 1 4 0 4).all (fun z => decide (18<N z ∨ z ∈ catalog.map Prod.fst)) = true := by decide +kernel
  have w := of_decide_eq_true (List.all_eq_true.mp test b e)
  obtain ⟨⟨b',r,s⟩,t,u⟩ := List.mem_map.mp (w.resolve_left hy.not_gt)
  change b'=b at u
  exact ⟨r,s,u ▸ t⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem correctFactors : catalog.all (fun z => validB z.1 z.2.1 z.2.2) = true := by decide +kernel

end QuarticOdd.Axis
