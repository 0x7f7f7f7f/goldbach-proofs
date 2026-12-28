import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace SplitLat

private theorem weight_sum {L I : Type} [Field L] (v : AddValuation L (WithTop ℝ))
    (s : Finset I) (f : I → L) (t c : WithTop ℝ)
    (h : ∀ i ∈ s, t ≤ v (f i) + c) : t ≤ v (∑ i ∈ s, f i) + c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add (v.map_add _ _) (le_refl c))
    rcases le_total (v (f i)) (v (∑ j ∈ s, f j)) with hle | hle
    · rw [min_eq_left hle]
      exact h i (mem_insert_self ..)
    · rw [min_eq_right hle]
      exact ih fun j hj => h j (mem_insert_of_mem hj)

private theorem weight_term (x y z : WithTop ℝ) (a b c d : ℝ)
    (hx : ((b - a : ℝ) : WithTop ℝ) ≤ x)
    (hz : ((d - c : ℝ) : WithTop ℝ) ≤ z) :
    y + ((b - c : ℝ) : WithTop ℝ) ≤ x + y + z + ((a - d : ℝ) : WithTop ℝ) := by
  calc
    _ = y + (((b - a) + (d - c) + (a - d) : ℝ) : WithTop ℝ) := by
      rw [show b - a + (d - c) + (a - d) = b - c by ring]
    _ = ((b - a : ℝ) : WithTop ℝ) + y + ((d - c : ℝ) : WithTop ℝ) +
        ((a - d : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_add, WithTop.coe_add]
      ac_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add hx le_rfl) hz) le_rfl

theorem weight : ∀ (L X Y G H B C I A Ω : Type) [Field L] [AddCommGroup X] [Module ℝ X]
      [AddCommGroup Y] [Module ℝ Y] [Group G] [Group H] [MulAction G B]
      [MulAction H C] [Fintype I] [DecidableEq I] [DecidableEq Ω]
      (v : AddValuation L (WithTop ℝ)) (τ : I → Y →ₗ[ℝ] ℝ) (ω : I → Ω),
    let M := Matrix I I L
    let V := {m : M | ∀ i j, ω i ≠ ω j → m i j=0}
    let good := fun y z : Y => fun m : M => ∀ i j, ω i=ω j →
      ((τ j y-τ i z:ℝ):WithTop ℝ) ≤ v (m i j)
    let w := fun y : Y => fun m : M => Finset.univ.inf fun ij : I × I =>
      if ω ij.1=ω ij.2 then v (m ij.1 ij.2) +
        ((τ ij.1 y-τ ij.2 y:ℝ):WithTop ℝ) else ⊤
    ∀ (ρ : G →* Mˣ) (N : Subgroup G) (T W : Set G) (act : G → Y → Y)
      (a : A → Y →ₗ[ℝ] ℝ) (U : A → L → G)
      (p : Y → B) (stab : Y → Subgroup G) (f : H →* G) (j : C → B)
      (q : X → C) (l : X →ₗ[ℝ] Y) (b : Y) (J : Subgroup H) (K : Set X),
    let r := fun g => (ρ g : M)
    let tr := fun g m => r g*m*r g⁻¹
    let normal := fun g => ∀ y, ∀ m ∈ V, w (act g y) (tr g m) = w y m
    let root := fun y => {g | ∃ k u, g=U k u ∧ ((-a k y:ℝ):WithTop ℝ) ≤ v u}
    (∀ g, r g ∈ V) →
    (∀ g (m : M), m ∈ V → tr g m ∈ V) ∧
    (∀ (g : G) y z, good y z (r g) → good z y (r g⁻¹) →
      ∀ m ∈ V, w z (tr g m) = w y m) := by
  intro L X Y G H B C I A Ω _ _ _ _ _ _ _ _ _ _ _ _ v τ ω
    M V good w ρ N T W act a U p stab f j q l b J K r tr normal root hr
  have closed (m n : M) (hm : m ∈ V) (hn : n ∈ V) : m * n ∈ V := by
    intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : ω i = ω k
    · rw [hn k j (fun h => hij (hik.trans h)), mul_zero]
    · rw [hm i k hik, zero_mul]
  have hc (g : G) (m : M) (hm : m ∈ V) : tr g m ∈ V :=
    closed _ _ (closed _ _ (hr g) hm) (hr g⁻¹)
  refine ⟨hc, ?_⟩
  have forward (g : G) (y z : Y) (hg : good y z (r g)) (hi : good z y (r g⁻¹))
      (m : M) : w y m ≤ w z (tr g m) := by
    -- The infimum is top for empty I, and there are then no entries to test.
    apply Finset.le_inf
    rintro ⟨i, j⟩ _
    dsimp only
    split_ifs with hij
    · change w y m ≤ v ((r g * m * r g⁻¹) i j) + _
      rw [Matrix.mul_apply]
      apply weight_sum
      intro l _
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply weight_sum
      intro k _
      by_cases hik : ω i = ω k
      · by_cases hlj : ω l = ω j
        · have hkl := hik.symm.trans (hij.trans hlj.symm)
          have hmin := Finset.inf_le
            (f := fun ij : I × I => if ω ij.1 = ω ij.2 then v (m ij.1 ij.2) +
              ((τ ij.1 y - τ ij.2 y : ℝ) : WithTop ℝ) else ⊤)
            (Finset.mem_univ (k,l))
          dsimp only at hmin
          rw [ite_eq_left hkl] at hmin
          rw [v.map_mul, v.map_mul]
          exact hmin.trans (weight_term _ _ _ _ _ _ _ (hg i k hik) (hi l j hlj))
        · simp [(hr g⁻¹) l j hlj]
      · simp [(hr g) i k hik]
    · exact le_top
  intro g y z hg hi m _
  have hrinv : r g⁻¹ * r g = 1 := by
    dsimp only [r]
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hback : tr g⁻¹ (tr g m) = m := by
    dsimp only [tr]
    rw [inv_inv, ← mul_assoc, ← mul_assoc, hrinv, one_mul, mul_assoc, hrinv, mul_one]
  have hg' : good y z (r (g⁻¹)⁻¹) := by rwa [inv_inv]
  have rev := forward g⁻¹ z y hi hg' (tr g m)
  rw [hback] at rev
  exact le_antisymm rev (forward g y z hg hi m)

end SplitLat
