import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesThreeData

/-! Coverage of the nonzero part of the three-factor score by rational triangles. -/
namespace AdjacentPair.Shares.Cone
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

/-- A nontrivial affine wall can be dropped from a share integral. -/
theorem ae_no_wall {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hf : ∀ (t : ℝ) x y z, f (t • (x - y) + z) = t * (f x - f y) + f z)
    {w : Fin d → ℝ} {c : ℝ} (hw : f w ≠ c) : ∀ᵐ x, f x ≠ c := by
  let A : AffineSubspace ℝ (Fin d → ℝ) :=
    ⟨{x | f x = c}, by
      intro t x y z hx hy hz
      change f (t • (x - y) + z) = c
      rw [hf,hx,hy,hz]
      ring⟩
  rw [ae_iff]
  simp only [not_not]
  refine Measure.addHaar_affineSubspace volume A fun h => ?_
  exact hw (show w ∈ A by rw [h]; exact Set.mem_univ _)

namespace Three

def hit (x y F : ℝ) := ∃ t ∈ tiles, t.covers ![x,y,1-x-y] F

theorem hidden {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (h : 1+18*(1-x-y) ≤ 27*x) : hit x y (pair (1-x-y) - 2) := by
  rw [pair, max_eq_right (by linarith : 1-x-y-2/5 ≤ 0),
    max_eq_right (by linarith : 1-x-y-9/20 ≤ 0)]
  split
  · apply hit2
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h : 0 ≤ (332*x+268*y-189)/11
  · apply hit0
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  apply hit1
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

theorem first {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (hh : y ≤ 1/4) (hh' : 1-x-y < 3/5) : hit x y (5*y-5/4) := by
  apply hit3
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

def middle (x y : ℝ) := 9/4 - 55/8*x - 17/4*y + 37/4 * max (x-9/40) 0 +
      19/4 * max (y-7/20) 0 + 15/2 * max (47/100-(1-x-y)) 0 - 9/2 * max (1-x-y-27/50) 0

set_option maxHeartbeats 900000 in
theorem piece0000 {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (_hw : 7/25 ≤ y) (_hw' : y < 39/100) (_hx' : x < 7/25) (_hz' : 2/5 < 1-x-y)
    (h0 : ¬ 0 ≤ x-9/40)
    (h1 : ¬ 0 ≤ y-7/20)
    (h2 : ¬ 0 ≤ 47/100-(1-x-y))
    (h3 : ¬ 0 ≤ 1-x-y-27/50)
    : hit x y (middle x y) := by
  rw [middle,max_eq_right (le_of_not_ge h0),
    max_eq_right (le_of_not_ge h1),
    max_eq_right (le_of_not_ge h2),
    max_eq_right (le_of_not_ge h3)]
  by_cases hG : 0 ≤ (-55*x - 34*y + 18)/8
  · apply hit4
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h5 : 0 ≤ (-450*x + 94860*y - 33120)/31
  · apply hit5
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h6 : 0 ≤ (136700*x + 348500*y - 137050)/9531
  · apply hit6
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h7 : 0 ≤ (416*x + 680*y - 284)/17
  · apply hit7
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h8 : 0 ≤ (106600*x + 105400*y - 48700)/4797
  · apply hit8
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  apply hit9
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem piece0001 {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (_hw : 7/25 ≤ y) (_hw' : y < 39/100) (_hx' : x < 7/25) (_hz' : 2/5 < 1-x-y)
    (h0 : ¬ 0 ≤ x-9/40)
    (h1 : ¬ 0 ≤ y-7/20)
    (h2 : ¬ 0 ≤ 47/100-(1-x-y))
    (h3 : 0 ≤ 1-x-y-27/50)
    : hit x y (middle x y) := by
  rw [middle,max_eq_right (le_of_not_ge h0),
    max_eq_right (le_of_not_ge h1),
    max_eq_right (le_of_not_ge h2),
    max_eq_left h3]
  by_cases hG : 0 ≤ (-475*x + 50*y + 36)/200
  · apply hit10
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h11 : 0 ≤ (-47925*x + 900*y + 5073)/50
  · apply hit11
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  apply hit12
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem piece0010 {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (_hw : 7/25 ≤ y) (_hw' : y < 39/100) (_hx' : x < 7/25) (_hz' : 2/5 < 1-x-y)
    (h0 : ¬ 0 ≤ x-9/40)
    (h1 : ¬ 0 ≤ y-7/20)
    (h2 : 0 ≤ 47/100-(1-x-y))
    (h3 : ¬ 0 ≤ 1-x-y-27/50)
    : hit x y (middle x y) := by
  rw [middle,max_eq_right (le_of_not_ge h0),
    max_eq_right (le_of_not_ge h1),
    max_eq_left h2,
    max_eq_right (le_of_not_ge h3)]
  apply hit13
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem piece0100 {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (_hw : 7/25 ≤ y) (_hw' : y < 39/100) (_hx' : x < 7/25) (_hz' : 2/5 < 1-x-y)
    (h0 : ¬ 0 ≤ x-9/40)
    (h1 : 0 ≤ y-7/20)
    (h2 : ¬ 0 ≤ 47/100-(1-x-y))
    (h3 : ¬ 0 ≤ 1-x-y-27/50)
    : hit x y (middle x y) := by
  rw [middle,max_eq_right (le_of_not_ge h0),
    max_eq_left h1,
    max_eq_right (le_of_not_ge h2),
    max_eq_right (le_of_not_ge h3)]
  by_cases hG : 0 ≤ (-550*x + 40*y + 47)/80
  · apply hit14
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h15 : 0 ≤ (-356400*x + 24120*y + 31158)/67
  · apply hit15
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h16 : 0 ≤ (-99000*x + 71500*y - 14025)/2592
  · apply hit16
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  apply hit17
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem piece0110 {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (_hw : 7/25 ≤ y) (_hw' : y < 39/100) (_hx' : x < 7/25) (_hz' : 2/5 < 1-x-y)
    (h0 : ¬ 0 ≤ x-9/40)
    (h1 : 0 ≤ y-7/20)
    (h2 : 0 ≤ 47/100-(1-x-y))
    (h3 : ¬ 0 ≤ 1-x-y-27/50)
    : hit x y (middle x y) := by
  rw [middle,max_eq_right (le_of_not_ge h0),
    max_eq_left h1,
    max_eq_left h2,
    max_eq_right (le_of_not_ge h3)]
  by_cases h18 : 0 ≤ (300*x + 1700*y - 705)/21
  · apply hit18
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h19 : 0 ≤ (320*x + 680*y - 310)/17
  · apply hit19
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  apply hit20
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem piece1000 {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (_hw : 7/25 ≤ y) (_hw' : y < 39/100) (_hx' : x < 7/25) (_hz' : 2/5 < 1-x-y)
    (h0 : 0 ≤ x-9/40)
    (h1 : ¬ 0 ≤ y-7/20)
    (h2 : ¬ 0 ≤ 47/100-(1-x-y))
    (h3 : ¬ 0 ≤ 1-x-y-27/50)
    : hit x y (middle x y) := by
  rw [middle,max_eq_left h0,
    max_eq_right (le_of_not_ge h1),
    max_eq_right (le_of_not_ge h2),
    max_eq_right (le_of_not_ge h3)]
  apply hit21
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem piece1010 {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (_hw : 7/25 ≤ y) (_hw' : y < 39/100) (_hx' : x < 7/25) (_hz' : 2/5 < 1-x-y)
    (h0 : 0 ≤ x-9/40)
    (h1 : ¬ 0 ≤ y-7/20)
    (h2 : 0 ≤ 47/100-(1-x-y))
    (h3 : ¬ 0 ≤ 1-x-y-27/50)
    : hit x y (middle x y) := by
  rw [middle,max_eq_left h0,
    max_eq_right (le_of_not_ge h1),
    max_eq_left h2,
    max_eq_right (le_of_not_ge h3)]
  by_cases h22 : 0 ≤ (175*x + 75*y - 70)/3
  · apply hit22
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h23 : 0 ≤ (100*x - 25)/3
  · apply hit23
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  by_cases h24 : 0 ≤ (180*x - 100*y - 10)/7
  · apply hit24
    · linarith
    · linarith
    · linarith
    · rw [abs_le]; constructor <;> linarith
  apply hit25
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

set_option maxHeartbeats 900000 in
theorem piece1110 {x y : ℝ} (_hx : 1/9 < x) (_hy : x < y) (_hz : y < 1-x-y)
    (_hw : 7/25 ≤ y) (_hw' : y < 39/100) (_hx' : x < 7/25) (_hz' : 2/5 < 1-x-y)
    (h0 : 0 ≤ x-9/40)
    (h1 : 0 ≤ y-7/20)
    (h2 : 0 ≤ 47/100-(1-x-y))
    (h3 : ¬ 0 ≤ 1-x-y-27/50)
    : hit x y (middle x y) := by
  rw [middle,max_eq_left h0,
    max_eq_left h1,
    max_eq_left h2,
    max_eq_right (le_of_not_ge h3)]
  apply hit26
  · linarith
  · linarith
  · linarith
  · rw [abs_le]; constructor <;> linarith

theorem second {x y : ℝ} (hx : 1/9 < x) (hy : x < y) (hz : y < 1-x-y)
    (hw : 7/25 ≤ y) (hw' : y < 39/100) (hx' : x < 7/25) (hz' : 2/5 < 1-x-y) :
    hit x y (middle x y) := by
  by_cases h0 : 0 ≤ x-9/40
  · by_cases h1 : 0 ≤ y-7/20
    · by_cases h2 : 0 ≤ 47/100-(1-x-y)
      · by_cases h3 : 0 ≤ 1-x-y-27/50
        · linarith
        · exact piece1110 hx hy hz hw hw' hx' hz' h0 h1 h2 h3
      · linarith
    · by_cases h2 : 0 ≤ 47/100-(1-x-y)
      · by_cases h3 : 0 ≤ 1-x-y-27/50
        · linarith
        · exact piece1010 hx hy hz hw hw' hx' hz' h0 h1 h2 h3
      · by_cases h3 : 0 ≤ 1-x-y-27/50
        · linarith
        · exact piece1000 hx hy hz hw hw' hx' hz' h0 h1 h2 h3
  · by_cases h1 : 0 ≤ y-7/20
    · by_cases h2 : 0 ≤ 47/100-(1-x-y)
      · by_cases h3 : 0 ≤ 1-x-y-27/50
        · linarith
        · exact piece0110 hx hy hz hw hw' hx' hz' h0 h1 h2 h3
      · by_cases h3 : 0 ≤ 1-x-y-27/50
        · linarith
        · exact piece0100 hx hy hz hw hw' hx' hz' h0 h1 h2 h3
    · by_cases h2 : 0 ≤ 47/100-(1-x-y)
      · by_cases h3 : 0 ≤ 1-x-y-27/50
        · linarith
        · exact piece0010 hx hy hz hw hw' hx' hz' h0 h1 h2 h3
      · by_cases h3 : 0 ≤ 1-x-y-27/50
        · exact piece0001 hx hy hz hw hw' hx' hz' h0 h1 h2 h3
        · exact piece0000 hx hy hz hw hw' hx' hz' h0 h1 h2 h3

theorem cover : ∀ᵐ z, z ∈ domain (1/9) 2 → value 2 z ≠ 0 →
    ∃ t ∈ tiles, t.covers (complete z) (value 2 z) := by
  have hwall : ∀ᵐ z : Fin 2 → ℝ, z 0 + z 1 ≠ 5/9 := by
    refine ae_no_wall (fun z => z 0 + z 1) ?_ (w := 0) ?_
    · intro t x y z
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    · norm_num
  filter_upwards [hwall] with z hw
  intro hz hv
  have hx : 1/9 < z 0 := by simpa [complete] using hz.2 (Fin.castSucc 0)
  have hy : z 0 < z 1 := by
    simpa only [complete, Fin.snoc_castSucc] using hz.1
      (Fin.castSucc_lt_castSucc_iff.mpr (show (0 : Fin 2) < 1 by decide))
  have h : z 1 < 1 - (z 0 + z 1) := by
    simpa only [complete, Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_two] using
      hz.1 (Fin.castSucc_lt_last (1 : Fin 2))
  have hz' : z 1 < 1 - z 0 - z 1 := by linarith
  have he : complete z = ![z 0,z 1,1-z 0-z 1] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · change complete z (Fin.last 2) = 1-z 0-z 1
      rw [complete,Fin.snoc_last,Fin.sum_univ_two]
      ring
  rw [he]
  change hit (z 0) (z 1) (value 2 z)
  by_cases hu : 27*z 0 < 1 + 18*(1-z 0-z 1)
  swap
  · rw [value, triple_hidden hz (le_of_not_gt hu)]
    exact hidden hx hy hz' (le_of_not_gt hu)
  rw [value,triple_score hz hw hu,triple] at hv ⊢
  split
  · next hh => exact first hx hy hz' hh.1 hh.2
  · next h₀ =>
    split
    · next hh => exact second hx hy hz' hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
    · next h₁ =>
      simp only [h₀,h₁,↓reduceIte] at hv
      exact False.elim (hv rfl)

theorem part_two : part 2 ≤ 215031 / 1000000 := by
  have h := triangle_bound good cover
  have h' : (((tiles.map (Triangle.price 2)).sum : ℕ) : ℝ) ≤ 5160744000000 := by
    exact_mod_cast price
  rw [precision] at h
  linarith only [h,h']

end Three
end
end AdjacentPair.Shares.Cone
