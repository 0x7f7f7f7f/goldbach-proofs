import Conjectures.TriangleLogSaving.Oe01.Recovery
import Conjectures.TriangleLogSaving.Oe01.DenseChecks
import Conjectures.TriangleLogSaving.Oe01.PairChecks
import Conjectures.TriangleLogSaving.Oe01.ScreenChecks
import Conjectures.TriangleLogSaving.Oe01.Coding

/- SPDX-License-Identifier: Apache-2.0
The transport step adapts cyrofan's Jr11 in goldbach-proofs,
revision 894fb94fd6fb793737fa43d6aa43ad0fc0ea8688.

The 175 rows on 171 points include a distinguished upper set. Two of
its four lower sets overlap. The coding uses only columns 0 through
165. A row on which the two signed readings differ has half the mass
of the sum of the signals. If two such rows are disjoint, their union
carries all the mass. When one of them is the upper set, its reading
on the difference is the negative of the other's. This lets us use
three signed groups and one erased coordinate in the dense case.
Other disjoint pairs reduce to a finite test on two ordinary labels. -/

open OEFrame Finset in
theorem Conjectures.TriangleLogSaving.Oe01 : (open scoped Classical in
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
∃ H : Finset (Finset ℕ), H ⊆ (Finset.range 166).powerset ∧ H.card = 175 ∧
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good Q w → good Q v →
    (∀ U ∈ H.erase E, sq Q (cut U) w = sq Q (cut U) v) → ∀ i ∈ Q, w i = v i) := by
  classical
  have recov : ∀ e ∈ range 175, ∀ w v : ℕ → ℝ, JR11Code.good JR11Code.D w →
      JR11Code.good JR11Code.D v →
      (∀ i ∈ range 175, i ≠ e →
        JR11Code.reading (R i) w = JR11Code.reading (R i) v) →
        ∀ x ∈ JR11Code.D, w x = v x := by
    intro e he w v hw hv hs x hx
    have eq (i) (hi : i ∈ Puncture.I) (hne : i ≠ e) :
        score w i ^ 2 = score v i ^ 2 := by
      rw [← readout,← readout]
      exact hs i hi hne
    have hm := make_scene hw.1 hv.1 hw.2 eq
    exact sub_eq_zero.mp (recover verifiedPairs verifiedBoards (fun {a} ha => rootPass (i:=a) ha) he hm x hx)
  obtain ⟨H,hsub,hcard,h⟩ :=
    realize166 available restricted coding inside row_size distinct recov
  refine ⟨H,hsub,hcard,?_⟩
  intro E he w v hw hv hs x hx
  apply h E he w v hw hv _ x hx
  intro U hu
  have hh := hs U hu
  simp only [ite_not] at hh
  exact hh
