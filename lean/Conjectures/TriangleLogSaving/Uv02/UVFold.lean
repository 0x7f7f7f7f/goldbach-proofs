import Mathlib
import Conjectures.TriangleLogSaving.Uv02.UVPoint
import Conjectures.TriangleLogSaving.Uv02.UVPrimitive

open Finset
open ArithmeticFunction Filter Finset
open scoped Topology

/-!
# Counting the centers of folded boxes

Each residue class is counted in its own raw cell. The folded centers have
density 12√2 / π² in the first, second and fourth point coordinates.
-/

namespace UVFold

open UVPoint Filter Finset
open scoped Topology

/-- Eight odd classes, then the two surviving even classes. -/
def residues : Finset J :=
  {(1,0,0), (1,0,1), (1,1,0), (1,1,1),
   (3,0,0), (3,0,1), (3,1,0), (3,1,1),
   (0,1,0), (2,1,1)}

def residue (j : J) : J := (j.1 % 4, j.2.1 % 2, j.2.2 % 2)

noncomputable def cell (k : J) (l u a b e f : ℝ) : UVPrimitive.Cell :=
  ⟨k.1, k.2.1, k.2.2, l * G k, u * G k, a * (Real.sqrt 2 * G k),
    b * (Real.sqrt 2 * G k), e * G k, f * G k⟩

noncomputable def centers (M Q l u a b e f : ℝ) : Finset UVPoint.J :=
  residues.biUnion fun k => UVPrimitive.primitive (cell k l u a b e f) M Q

variable {k j : J} {M Q l u a b e f : ℝ}

theorem mem_residues : k ∈ residues ↔
    0 ≤ k.1 ∧ k.1 < 4 ∧ 0 ≤ k.2.1 ∧ k.2.1 < 2 ∧ 0 ≤ k.2.2 ∧ k.2.2 < 2 ∧
      (k.1 % 2 = 0 → k.2.1 = 1 ∧ k.2.2 = (k.1 / 2) % 2) := by
  obtain ⟨q,r,s⟩ := k
  simp only [residues, mem_insert, mem_singleton, Prod.mk.injEq]
  omega

theorem residue_mem (hg : Int.gcd j.1 j.2.1 = 1) :
    residue j ∈ residues ↔ (j.1 % 2 = 0 → j.2.2 % 2 = (j.1 / 2) % 2) := by
  have hp : j.1 % 2 = 0 → j.2.1 % 2 = 1 := by
    intro h
    by_contra hn
    have hdiv : 2 ∣ UVPrimitive.factor (j.1,j.2.1,j.2.2) :=
      UVPrimitive.dvd_factor.mpr ⟨by omega, by omega⟩
    simp [UVPrimitive.factor, hg] at hdiv
  simp only [mem_residues, residue]
  omega

theorem G_residue (j : J) : G (residue j) = G j := by
  simp only [G, residue, show j.1 % 4 % 2 = j.1 % 2 by omega]

private theorem scaled {x t c d : ℝ} (ht : 0 < t) :
    x / t ∈ Set.Ico c d ↔ x ∈ Set.Ico (c * t) (d * t) := by
  rw [Set.mem_Ico, Set.mem_Ico, le_div_iff₀ ht, div_lt_iff₀ ht]

theorem mem_cell (hM : 0 < M) (hQ : 0 < Q) (hk : k ∈ residues) :
    j ∈ UVPrimitive.primitive (cell k l u a b e f) M Q ↔
      residue j = k ∧ Int.gcd j.1 j.2.1 = 1 ∧
      (P M Q j 0).1 ∈ Set.Ico l u ∧ (P M Q j 0).2.1 ∈ Set.Ico a b ∧
      (P M Q j 0).2.2.2 ∈ Set.Ico e f := by
  obtain ⟨q,r,s⟩ := j
  obtain ⟨w,x,y⟩ := k
  obtain ⟨w0,w4,x0,x2,y0,y2,_⟩ := mem_residues.mp hk
  have he : residue (q,r,s) = (w,x,y) ↔
      q ≡ w [ZMOD 4] ∧ r ≡ x [ZMOD 2] ∧ s ≡ y [ZMOD 2] := by
    simp only [residue, Prod.mk.injEq, Int.ModEq, Int.emod_eq_of_lt w0 w4,
      Int.emod_eq_of_lt x0 x2, Int.emod_eq_of_lt y0 y2]
  have g : residue (q,r,s) = (w,x,y) → G (q,r,s) = G (w,x,y) := fun h =>
    (G_residue (q,r,s)).symm.trans (congrArg G h)
  rw [UVPrimitive.mem_primitive hM hQ]
  dsimp only [cell, P]
  rw [scaled (G_pos _), scaled (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
    (G_pos _)), scaled (G_pos _)]
  constructor
  · rintro ⟨⟨hq,ht⟩,⟨hr,hs,hz,hh⟩,hg⟩
    have h := he.mpr ⟨hq,hr,hs⟩
    rw [g h]
    exact ⟨h,hg,ht,hz,hh⟩
  · rintro ⟨h,hg,ht,hz,hh⟩
    rw [g h] at ht hz hh
    obtain ⟨hq,hr,hs⟩ := he.mp h
    exact ⟨⟨hq,ht⟩,⟨hr,hs,hz,hh⟩,hg⟩

/-- The finite union captures all eligible centers of the three windows. -/
theorem mem_centers (hM : 0 < M) (hQ : 0 < Q) (hl : 0 < l) (ha : 0 < a) :
    j ∈ centers M Q l u a b e f ↔ Good j ∧
      (P M Q j 0).1 ∈ Set.Ico l u ∧ (P M Q j 0).2.1 ∈ Set.Ico a b ∧
      (P M Q j 0).2.2.2 ∈ Set.Ico e f := by
  rw [centers, mem_biUnion]
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨rfl,hg,ht,hz,hh⟩ := (mem_cell hM hQ hk).mp h
    have hp : 0 < (j.1 : ℝ) := (div_pos_iff_of_pos_right hQ).mp
      ((div_pos_iff_of_pos_right (G_pos j)).mp (hl.trans_le ht.1))
    have hr : 0 < (j.2.1 : ℝ) := (div_pos_iff_of_pos_right hQ).mp
      ((div_pos_iff_of_pos_right (mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
        (G_pos j))).mp (ha.trans_le hz.1))
    exact ⟨⟨by exact_mod_cast hp, by exact_mod_cast hr,hg,(residue_mem hg).mp hk⟩,ht,hz,hh⟩
  · rintro ⟨⟨_,_,hg,hp⟩,ht,hz,hh⟩
    have hk := (residue_mem hg).mpr hp
    exact ⟨_,hk,(mem_cell hM hQ hk).mpr ⟨rfl,hg,ht,hz,hh⟩⟩

theorem card_centers (hM : 0 < M) (hQ : 0 < Q) :
    (centers M Q l u a b e f).card =
      ∑ k ∈ residues, (UVPrimitive.primitive (cell k l u a b e f) M Q).card := by
  apply card_biUnion
  intro i hi k hk hne
  refine disjoint_left.mpr fun j hj hj' => ?_
  exact hne (((mem_cell hM hQ hi).mp hj).1.symm.trans ((mem_cell hM hQ hk).mp hj').1)

theorem valid_cell (hk : k ∈ residues) (hl : 0 < l) (hlu : l < u)
    (ha : 0 < a) (hab : a < b) (hef : e < f) :
    ∃ B, UVPrimitive.Valid (cell k l u a b e f) B := by
  have hg := G_pos k
  have hz : 0 < Real.sqrt 2 * G k := by positivity
  have hp : Odd k.1 ∨ Odd k.2.1 := by
    obtain ⟨_,_,_,_,_,_,h⟩ := mem_residues.mp hk
    by_cases hq : k.1 % 2 = 0
    · exact Or.inr ⟨0, by have := (h hq).1; omega⟩
    · exact Or.inl ⟨k.1 / 2, by omega⟩
  refine ⟨max 1 (max (u * G k) (max (b * (Real.sqrt 2 * G k))
    (max (-(e * G k)) (f * G k)))), ?_⟩
  refine ⟨le_max_left _ _,hp,mul_pos hl hg,mul_le_mul_of_nonneg_right hlu.le hg.le,?_,
    mul_pos ha hz,mul_le_mul_of_nonneg_right hab.le hz.le,?_,?_,
    mul_le_mul_of_nonneg_right hef.le hg.le,?_⟩
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact neg_le.mp (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_left _ _))))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

theorem volume_cell (k : J) (l u a b e f : ℝ) :
    UVPrimitive.volume (cell k l u a b e f) =
      (G k)^3 * Real.sqrt 2 * ((u-l)*(b-a)*(f-e)) := by
  unfold UVPrimitive.volume cell
  dsimp
  ring

/-- Eight classes contribute weight one and two classes contribute weight eight. -/
theorem sum_weights : (∑ k ∈ residues, (G k)^3) = 24 := by
  have h : (∑ k ∈ residues, if k.1 % 2 = 0 then (8 : ℕ) else 1) = 24 := by decide
  have eq (k : J) : (G k)^3 = (((if k.1 % 2 = 0 then 8 else 1) : ℕ) : ℝ) := by
    unfold G
    split <;> norm_num
  simp only [eq, ← Nat.cast_sum, h, Nat.cast_ofNat]

theorem sum_density (l u a b e f : ℝ) :
    (∑ k ∈ residues, UVPrimitive.volume (cell k l u a b e f) / (2 * Real.pi^2)) =
      (12 * Real.sqrt 2 / Real.pi^2) * ((u-l)*(b-a)*(f-e)) := by
  simp only [volume_cell, ← Finset.sum_div, ← Finset.sum_mul, sum_weights]
  ring

/-- Limit of the normalized count in one fixed folded box. -/
theorem tendsto_centers {θ : ℝ} (ht : 0 < θ) (hu : θ < 1 / 4) (hl : 0 < l)
    (hlu : l < u) (ha : 0 < a) (hab : a < b) (hef : e < f) :
    Tendsto (fun M : ℕ => ((centers M (UVPoint.Q θ M) l u a b e f).card : ℝ) /
      (UVPoint.Q θ M * (UVPoint.Q θ M * (UVPoint.Q θ M / M)))) atTop
      (𝓝 ((12 * Real.sqrt 2 / Real.pi^2) * ((u-l)*(b-a)*(f-e)))) := by
  have hc (k : J) (hk : k ∈ residues) :
      Tendsto (fun M : ℕ => UVPrimitive.mass (cell k l u a b e f) M (UVPoint.Q θ M)) atTop
        (𝓝 (UVPrimitive.volume (cell k l u a b e f) / (2 * Real.pi^2))) := by
    obtain ⟨B,hB⟩ := valid_cell hk hl hlu ha hab hef
    exact UVPrimitive.tendsto_mass_nat hB ht hu
  have h := tendsto_finsetSum residues hc
  rw [sum_density] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
  have hp : 0 < (M : ℝ) := by positivity
  have hq : 0 < UVPoint.Q θ M := Real.rpow_pos_of_pos hp _
  rw [card_centers hp hq, Nat.cast_sum, Finset.sum_div]
  rfl


end UVFold
