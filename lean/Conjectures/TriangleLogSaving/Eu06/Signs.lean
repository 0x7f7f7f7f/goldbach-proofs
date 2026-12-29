import Conjectures.TriangleLogSaving.Eu06.SignParam

open Finset Filter
open scoped Classical
noncomputable section

namespace EU6

open SignCut

/- The short multiplicative prime interval used here is HD04.SW.prime_window
from chan1h's Hd04 (38724b37b7). The final extra prime adjusts the scale without
contributing a visible divisor. -/
set_option maxHeartbeats 700000 in
theorem signs : Signs := by
  intro d
  obtain ⟨N,hN⟩ := HD04.SW.prime_window (1/9) (by norm_num)
  obtain ⟨A,z,hA,hNA,hz,hzz,hsep⟩ := grid N d
  have hz0 (i) : 0 < z i := (show 0 < A by omega).trans_le (hz i)
  have hAA : 2 ≤ A*A :=
    (show 2 ≤ A by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  let Q := (A*A).factorial
  have hQ : 2 ≤ Q := hAA.trans (Nat.self_le_factorial _)
  have evenQ : Even Q := even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) hAA)
  have hdiv (i : Color d) (x : ℕ) (h : 0 < x) (hx : x < 125*z i) : x ∣ Q :=
    Nat.dvd_factorial h (hx.le.trans (hzz i))
  choose p hp hw using fun (j : Fin d) (i : Color d) =>
    chooseBand hN (z i) (hNA.trans (hz i)) (i j)
  let P (j : Fin d) := univ.image (p j)
  have hP (j) : ∀ q ∈ P j, q.Prime ∧ A < q := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    have he := (hw j i).range
    exact ⟨hp j i,by have := hz i; omega⟩
  have other (j : Fin d) (i : Color d) : ∀ q ∈ P j, q ≠ p j i →
      15*q ≤ 50*z i ∨ 125*z i ≤ q := by
    intro q hq hn
    obtain ⟨k,_,rfl⟩ := mem_image.mp hq
    have ne : k ≠ i := fun h => hn (congrArg (p j) h)
    have h := (hw j k).range
    rcases hsep k i ne with a | a <;> omega
  let D (j) := packet (P j)
  have ho (j) : Odd (D j) ∧ 1 < D j :=
    packet_ok (P j) fun q hq => ⟨(hP j q hq).1,hA.trans_lt (hP j q hq).2⟩
  obtain ⟨M,C,a,hM,hC,he,hgap,ha⟩ := params hN hQ z D hz0 (fun j => (ho j).2) hsep
  let u (j) := D j * a j
  have hu (j) : Odd (u j) ∧ M^16 ≤ u j ∧ u j ≤ 3*M^16 :=
    ⟨(ho j).1.mul (ha j).2.1,(ha j).2.2.2⟩
  refine ⟨Q,M,C,u,hQ,evenQ,hM,hC,hgap,hu,?_⟩
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop (univ.sup u)] with Y hy hy'
  intro n t h r i j hn hn' ht ht1 ht2 hh hh' hqh hr hr'
  have huy : u j ≤ Y := (le_sup (f := u) (mem_univ j)).trans hy'
  have hs := getScale (by omega : 0 < Y) (hz0 i) (hC i) (he i)
    (hu j).2.1 (hu j).2.2 hn hn' ht1 ht2
  rw [reduceWeight hs (hdiv i) (ho j).2 (ha j).1 rfl (ha j).2.2.1
    hy huy (hC i) hn hn' ht ht1 hh hh' hqh hr hr']
  exact evaluate hs hA (hzz i) (hz0 i) (P j) (hP j)
    (mem_image_of_mem (p j) (mem_univ i)) (hw j i) (other j i)

end EU6
