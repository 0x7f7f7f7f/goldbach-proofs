import Conjectures.TriangleLogSaving.Hd03.Geometry
import Conjectures.TriangleLogSaving.Hd03.Spectral
import Conjectures.TriangleLogSaving.Hd03.Estimates

-- GraphSplit
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

variable (L : Blocks Y X Z B M s 3 c) (R : Blocks Y X Z B M s 1 c)

open Arc

theorem signed_load (ψ : Vertex → ℝ) (z : Edge) :
    load L R z * (ψ (src L.tag R.tag z) - ψ (dst L.tag R.tag z)) =
      L.delta z.1 * R.delta z.2 *
        (ψ (true,code L.tag z.1) - ψ (false,code R.tag z.2)) := by
  by_cases l : L.tag z.1 = 1 <;> by_cases r : R.tag z.2 = 1 <;>
    norm_num [load,src,dst,pos,Blocks.delta,sign,l,r] <;> ring

theorem swap (v : ℕ → ℕ × ℕ → ℝ) :
    trilinear R.points L.points (centers X) val val R.delta L.delta (code R.tag) v =
      ∑ n ∈ centers X, ∑ z ∈ edges L R n,
        L.delta z.1 * R.delta z.2 * v n (code R.tag z.2) := by
  unfold trilinear
  refine sum_congr rfl fun n _ => ?_
  unfold edges center
  rw [sum_filter,sum_filter,sum_product,sum_product,sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [add_comm (val y),mul_comm (R.delta y)]

theorem split_sum (ψ : ℕ → Vertex → ℝ) {D : ℝ} (hD : 0 < D) :
    (∑ n ∈ centers X, err L R n (ψ n)) = D *
      (trilinear L.points R.points (centers X) val val L.delta R.delta (code L.tag)
        (fun n k => ψ n (true,k)/D) -
      trilinear R.points L.points (centers X) val val R.delta L.delta (code R.tag)
        (fun n k => ψ n (false,k)/D)) := by
  rw [swap L R,trilinear,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  change err L R n (ψ n) = D * ((∑ z ∈ edges L R n, L.delta z.1 * R.delta z.2 *
    (ψ n (true,code L.tag z.1)/D)) - _)
  rw [err,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [signed_load]
  field_simp

end HD03.Graph
end
end

-- GraphError
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Graph

variable {Y X Z B M s e P : ℕ} {c : ℝ}

variable (L : Blocks Y X Z B M s 3 c) (R : Blocks Y X Z B M s 1 c)

open Arc

private theorem scalar {x y e r l b : ℝ}
    (hb : 0 < b) (hb' : b = 2*(x^2*y^6)) (hl : |l| ≤ 2*e) (hr : |r| ≤ 2*e) :
    b*(l-r) ≤ 8*(x^2*y^6)*e := by
  have hd : l-r ≤ 4*e := by linarith [(abs_le.mp hl).2,(abs_le.mp hr).1]
  exact (mul_le_mul_of_nonneg_left hd hb.le).trans_eq (by rw [hb']; ring)

theorem discrepancy [Fact P.Prime] (a : Size Y X Z B M s P)
    {H : ℕ} (D : ∀ n, Data L R n H) :
    (∑ n ∈ centers X, err L R n (D n).ψ) ≤
      8*((X:ℝ)^2*(Y:ℝ)^6)*((X:ℝ)^6/(Y:ℝ)^1300) := by
  have hy := a.y
  have hx := a.x
  have hd : 0 < cap Y X := by unfold cap; positivity
  have hv (b : Bool) (n : ℕ) (k : ℕ × ℕ) : |(D n).ψ (b,k)/cap Y X| ≤ 1 := by
    rw [abs_div,abs_of_pos hd]
    exact (div_le_one hd).mpr ((D n).bdd _)
  rw [split_sum L R (fun n => (D n).ψ) hd]
  exact scalar hd rfl
    (L.mix R a (fun n k => (D n).ψ (true,k)/cap Y X) (hv true))
    (R.mix L a (fun n k => (D n).ψ (false,k)/cap Y X) (hv false))

end HD03.Graph
end
end
