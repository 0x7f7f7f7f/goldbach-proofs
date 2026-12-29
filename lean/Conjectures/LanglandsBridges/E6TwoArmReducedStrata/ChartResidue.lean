import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Trunc
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.SwapBasic

noncomputable section
open scoped Classical
open Polynomial
namespace ETS
namespace ChartAux

variable {k : Type} [Field k] {a b : ℕ} {u y v z : Pol k} {d e c w : Vec k}

theorem transfer_br (m : ℕ) (x x' w w' r : Vec k) :
    vcong m (w + br (x - x') r) w' ↔ vcong m w (w' + br (x' - x) r) := by
  change divs m (w + br (x - x') r - w') ↔ divs m (w - (w' + br (x' - x) r))
  rw [br_sub_left, br_sub_left]
  exact iff_of_eq (congrArg (divs m) (by abel))

theorem residual_lift (b : ℕ) (h : vcong a d e) :
    vcong (a+b) d (e + vs a (vtr b (vshift a (d - e)))) := by
  intro i
  rw [congr_iff]
  intro j hj
  rw [Pi.add_apply, coeff_add, vs, coeff_X_pow_mul']
  split
  · rename_i ha
    have hlt : j - a < b := by omega
    rw [vtr, coeff_trunc, ite_eq_left hlt, vshift, coeff_shift, Nat.add_sub_of_le ha,
      Pi.sub_apply, coeff_sub]
    abel
  · rw [add_zero]
    exact (congr_iff _ _ _).mp (h i) _ (by omega)

theorem residual_read (hc : vsmall b c) (h : vcong (a+b) d (e + vs a c)) :
    vtr b (vshift a (d-e)) = c := by
  funext i
  ext j
  rw [vtr, coeff_trunc]
  split
  · rename_i hj
    have hi := (congr_iff _ _ _).mp (h i) (a+j) (by omega)
    rw [Pi.add_apply, coeff_add, vs, Nat.add_comm a j, coeff_X_pow_mul] at hi
    rw [vshift, coeff_shift, Pi.sub_apply, coeff_sub, Nat.add_comm a j, hi, add_sub_cancel_left]
  · exact (hc i _ (by omega)).symm

theorem read_makeW (a : ℕ) (u y v z : Pol k) (hc : vsmall b c) :
    coordC a b u y v z (makeW a b u y v z c) = c := by
  apply residual_read hc
  apply (transfer_br _ _ _ _ _ _).mpr
  intro i
  exact cong_trunc _ _

theorem table_divs (h : ordOk a u y) : divs 1 (tx u y) ∧ divs 1 (tw u y) := by
  have hu : X ^ 1 ∣ u := dvd_trans (pow_dvd_pow X (le_max_left _ _)) h.1
  have hy : X ^ 1 ∣ y := dvd_trans (pow_dvd_pow X (le_max_left _ _)) h.2
  rw [pow_one, X_dvd_iff, ← constantCoeff_apply] at hu hy
  constructor <;> intro i <;> rw [pow_one, X_dvd_iff, ← constantCoeff_apply] <;>
    fin_cases i <;> simp [tx, tw, hu, hy, -constantCoeff_apply]

end ChartAux
end ETS
