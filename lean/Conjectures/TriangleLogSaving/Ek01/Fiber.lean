import Conjectures.TriangleLogSaving.Ek01.FiberCost
import Conjectures.TriangleLogSaving.Ek01.Scale

open Finset
noncomputable section
namespace EK01

/-- Remove pairs with no coprime choice of short divisors and bound each surviving fiber. -/
theorem fiber_control {Y Z d P z : ℕ} [Fact P.Prime] {D : Finset ℕ}
    (S : Finset (ZMod P × ZMod P)) (s : Scale Y Z d P) (v : Thin Y d D)
    (hz : 0 < z)
    (hS : ∀ x ∈ S, (0 < x.1.val ∧ x.1.val ≤ 2*Y^2000 ∧ ∃ t ∈ D, t ∣ x.1.val) ∧
      (0 < x.2.val ∧ x.2.val ≤ 2*Y^2000 ∧ ∃ t ∈ D, t ∣ x.2.val)) :
    ∃ G ⊆ S, (S.card:ℝ) ≤ (G.card:ℝ) + 4*(P:ℝ)^2*(mass D)/(Y:ℝ)^52 ∧
      ∀ n : ℕ, ((G.filter (fun x => 35*(z+2)*(3*x.1.val+z*x.2.val)=n)).card:ℝ) ≤
        7*(Y:ℝ)^2000*(mass D)^2 := by
  classical
  let ok := fun x : ZMod P × ZMod P => Fiber.covered D (Cube.good D) x
  let G := S.filter ok
  let B := S.filter fun x => ¬ ok x
  have hb : ∀ x ∈ B, Fiber.covered D (Cube.bad D) x := by
    intro x hx
    obtain ⟨hxS,hn⟩ := mem_filter.mp hx
    obtain ⟨t,ht,ha⟩ := (hS x hxS).1.2.2
    obtain ⟨r,hr,hb⟩ := (hS x hxS).2.2.2
    have hnr : ¬ t.Coprime r :=
      fun h => hn ⟨t,ht,r,mem_filter.mpr ⟨hr,h⟩,ha,hb⟩
    exact ⟨t,ht,r,mem_filter.mpr ⟨hr,hnr⟩,ha,hb⟩
  have hp : ∀ x ∈ B, 0 < x.1.val ∧ 0 < x.2.val := by
    intro x hx
    have h := hS x (mem_filter.mp hx).1
    exact ⟨h.1.1,h.2.1⟩
  have hcost := Fiber.bad_bound B s.hy s.dpos v.shape hp hb
  have hcard : G.card + B.card = S.card := card_filter_add_card_filter_not (s := S) ok
  refine ⟨G,filter_subset _ _,?_,?_⟩
  · rw [← hcard, Nat.cast_add]
    exact add_le_add le_rfl hcost
  · intro n
    have hd : d*d ≤ Y^2000 := by
      have he := Nat.mul_le_mul s.dup s.dup
      rw [← pow_add] at he
      exact powUp he s.hy (by decide)
    rw [← Nat.cast_pow]
    refine Fiber.good_bound _ v.shape hd hz (n := n) ?_ ?_
    · intro x hx
      obtain ⟨hxG,he⟩ := mem_filter.mp hx
      exact ⟨(hS x (mem_filter.mp hxG).1).1.2.1,he⟩
    · exact fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2

end EK01
