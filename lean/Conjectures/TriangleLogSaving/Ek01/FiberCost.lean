import Conjectures.TriangleLogSaving.Ek01.FiberBucket
import Conjectures.TriangleLogSaving.Ek01.FiberCover
import Conjectures.TriangleLogSaving.Ek01.CubeAtoms
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace EK01.Fiber

variable {P : ℕ} [Fact P.Prime]

private def multiples (P t : ℕ) [Fact P.Prime] : Finset (ZMod P) :=
  univ.filter fun x => x.val ≠ 0 ∧ t ∣ x.val

private theorem multiples_card {t : ℕ} (ht : 0 < t) :
    ((multiples P t).card:ℝ) ≤ (P:ℝ)*(t:ℝ)⁻¹ := by
  have hP : 0 < (P:ℝ) := Nat.cast_pos.mpr (Fact.out : P.Prime).pos
  have h := Cube.expect_hit (P := P) ht
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_le_iff₀ hP, mul_comm] at h
  simpa only [Cube.hit, sum_boole, multiples] using h

private theorem rectangle (S : Finset (ZMod P × ZMod P)) {t r : ℕ}
    (ht : 0 < t) (hr : 0 < r) (hS : ∀ x ∈ S, 0 < x.1.val ∧ 0 < x.2.val) :
    ((part S t r).card:ℝ) ≤ (P:ℝ)^2 * (t:ℝ)⁻¹ * (r:ℝ)⁻¹ := by
  have hi : part S t r ⊆ multiples P t ×ˢ multiples P r := by
    intro x hx
    obtain ⟨ha,hu,hv⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := hS x ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h1.ne',hu⟩,
      mem_filter.mpr ⟨mem_univ _,h2.ne',hv⟩⟩
  have hcard := (Nat.cast_le (α := ℝ)).mpr (card_le_card hi)
  rw [card_product, Nat.cast_mul] at hcard
  refine hcard.trans (le_trans (mul_le_mul (multiples_card ht) (multiples_card hr)
    (Nat.cast_nonneg _) (by positivity)) ?_)
  exact le_of_eq (by ring)

theorem bad_bound (S : Finset (ZMod P × ZMod P)) {Y d : ℕ} {D : Finset ℕ}
    (hY : 2 ≤ Y) (hd : 1 ≤ d) (v : Cube.Family Y d D)
    (hS : ∀ x ∈ S, 0 < x.1.val ∧ 0 < x.2.val)
    (hc : ∀ x ∈ S, covered D (Cube.bad D) x) :
    (S.card:ℝ) ≤ 4 * (P:ℝ)^2 * mass D / (Y:ℝ)^52 := by
  have hb : ∀ t ∈ D, mass (Cube.bad D t) ≤ 4 / (Y:ℝ)^52 :=
    fun _ ht => Cube.bad_mass hY hd v ht
  refine (cover_bound S D (Cube.bad D) (sq_nonneg (P:ℝ)) hc hb ?_).trans ?_
  · intro t ht r hr
    exact rectangle S (v.pos ht) (v.pos (mem_filter.mp hr).1) hS
  · exact le_of_eq (by ring)

theorem good_bound (S : Finset (ZMod P × ZMod P)) {Y d X z n : ℕ} {D : Finset ℕ}
    (v : Cube.Family Y d D) (hd : d*d ≤ X) (hz : 0 < z)
    (hS : ∀ x ∈ S, x.1.val ≤ 2*X ∧ 35*(z+2)*(3*x.1.val+z*x.2.val)=n)
    (hc : ∀ x ∈ S, covered D (Cube.good D) x) :
    (S.card:ℝ) ≤ 7 * (X:ℝ) * (mass D)^2 := by
  have hb : ∀ t ∈ D, mass (Cube.good D t) ≤ mass D := by
    intro t _
    exact sum_le_sum_of_subset_of_nonneg (Cube.good_sub D t) (fun _ _ _ => by positivity)
  rw [sq, ← mul_assoc]
  refine cover_bound S D (Cube.good D) (by positivity) hc hb ?_
  intro t ht r hr
  obtain ⟨hrD,htr⟩ := mem_filter.mp hr
  have hsm : t*r ≤ X := (Nat.mul_le_mul (v t ht).2.1 (v r hrD).2.1).trans hd
  refine bucket_bound (v.pos ht) (v.pos hrD) hsm ?_
  refine bucket_card (n := n) hz htr (part S t r) ?_
  intro x hx
  obtain ⟨hxS,hxt,hxr⟩ := mem_filter.mp hx
  exact ⟨(hS x hxS).1,hxt,hxr,(hS x hxS).2⟩

end EK01.Fiber
