import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.At
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Bridge
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Nice

noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

variable {K I : Type} [Field K] [Fintype K] [Fintype I] {b Q H : K[X]}

theorem corr_energy {A : I → Arr K[X]} {X : I → Site K} (hz : ∀ i, At (A i) (X i))
    (hA : ∀ i, (A i).det = b) (Q : K[X]) (z : I → ℂ) :
    Energy Q A z = |(coeff Q 1 X X z z).re| := by
  unfold Energy coeff
  congr 2
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [(at_hits Q 1 (hz i) (hz j) (by simp [hA])).2]

theorem corr_fold {A : I → Arr K[X]} {X : I × Ix H → Site K} {Y : I → Site K}
    (hX : ∀ p, At (tri H p.2 * A p.1) (X p)) (hY : ∀ j, At (A j) (Y j))
    (hA : ∀ i, (A i).det = b) (hn : H ≠ 0) (hc : IsCoprime Q H) (z : I → ℂ) :
    coeff Q H X Y (fun p => z p.1) z = coeff Q 1 X X (fun p => z p.1) (fun p => z p.1) := by
  unfold coeff
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type (f := fun p : I × Ix H =>
    ((hits Q 1 (X i) (X p)).card : ℂ) * starRingEnd ℂ (z i.1) * z p.1)]
  refine sum_congr rfl fun j _ => ?_
  have hh := at_hits Q H (hX i) (hY j) (by simp [tri_det,hA])
  have ht (e : Ix H) := (at_hits Q 1 (hX i) (hX (j,e)) (by simp [tri_det,hA])).2
  rw [← hh.2, ← fold_count hn hc _ _ hh.1, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  exact sum_congr rfl fun e _ => by rw [← ht e,rat_mul (tri H (j,e).2)]

theorem nice_at {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R)
    {A : I → Arr K[X]} {X : I → Site K} {n : ℕ} {z : I → ℂ}
    (hX : ∀ i, At (A i) (X i)) (hA : ∀ i, (A i).det = b)
    (hn : ∀ i, (X i).ht < n) (hz : ∑ i, z i = 0) : Nice b n (cloud π X z) :=
  nice π X z hn (fun i => by rw [← hA i]; exact at_fits (hX i)) hz

end Herm
end
