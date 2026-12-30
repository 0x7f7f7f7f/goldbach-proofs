import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Defs

noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]

/- Polarization using columns and elementary translations, after
   Sebastian Sonntag's PROOF_OMEGA in sebthedoc/list-edge-coloring-gp. -/
private def col (M : Matrix (ZMod p) (ZMod p) ℂ) (j : ZMod p) :
    (ZMod p → ℂ) →ₗ[ℂ] ℂ where
  toFun u := (M.updateCol j u).det
  map_add' := M.det_updateCol_add j
  map_smul' := fun c u => M.det_updateCol_smul j c u

private lemma c₀ (a b : ZMod p → ℂ) (s : ZMod p → ZMod p) :
    (mat a b s).det = col (mat 0 b s) 0 a := by
  change _ = (Matrix.updateCol _ _ _).det
  congr 1
  ext i j
  by_cases h : j = 0
  · subst j; simp [mat]
  · simp [mat, h]

private lemma c₁ (a b : ZMod p → ℂ) (s : ZMod p → ZMod p) :
    (mat a b s).det = col (mat a 0 s) 1 b := by
  change _ = (Matrix.updateCol _ _ _).det
  congr 1
  ext i j
  by_cases h : j = 1
  · subst j; simp [mat]
  · simp [mat, h]

private theorem expand (L : (ZMod p → ℂ) →ₗ[ℂ] ℂ) (a : ZMod p → ℂ) :
    L a = ∑ i, a i * L (atom i) := by
  have h : (∑ i, a i • atom i) = a := by
    ext j
    simp [Finset.sum_apply, atom, mul_ite]
  calc
    _ = L (∑ i, a i • atom i) := congrArg L h.symm
    _ = _ := by rw [map_sum]; simp only [map_smul, smul_eq_mul]

theorem left_sum (a b : ZMod p → ℂ) :
    phi a b = ∑ i, a i * phi (atom i) b := by
  unfold phi
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [c₀]
  exact expand _ _

theorem right_sum (a b : ZMod p → ℂ) :
    phi a b = ∑ i, b i * phi a (atom i) := by
  unfold phi
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [c₁]
  exact expand _ _

private theorem move_sign (ho : Odd p) (x : ZMod p) : Perm.sign (Equiv.addRight x) = 1 := by
  have h : (2 : ZMod p) ≠ 0 := by
    have h3 : 2 < p := lt_of_le_of_ne (Fact.out (p := p.Prime)).two_le
      (by rintro rfl; norm_num at ho)
    intro he
    have t : ((2 : ℕ) : ZMod p) = 0 := by simpa using he
    have := congrArg ZMod.val t
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h3, ZMod.val_zero] at this
    omega
  let : NeZero (2 : ZMod p) := ⟨h⟩
  let e : Perm (ZMod p) := Equiv.addRight (x/2)
  have he : Equiv.addRight x = e * e := by
    ext u
    change u + x = u + x/2 + x/2
    rw [add_assoc, add_halves]
  rw [he, map_mul, Int.units_mul_self]

theorem move (ho : Odd p) (t x : ZMod p) :
    phi (atom x) (wave t) = wave t x * phi (atom 0) (wave t) := by
  unfold phi
  rw [mul_sum]
  let e : Perm (ZMod p) := Equiv.addRight x
  refine Fintype.sum_equiv (Equiv.mulLeft e).symm _ _ ?_
  intro σ
  change _ = _ * (mat _ _ (⇑(e⁻¹ * σ))).det
  have h : (mat (atom x) (wave t) σ).submatrix e id =
      mat (atom 0) (wave t x • wave t) (⇑(e⁻¹ * σ)) := by
    ext j i
    simp only [Matrix.submatrix_apply, Matrix.of_apply, mat, id_eq, atom,
      show e j = j+x from rfl, show (e⁻¹ * σ) i = σ i - x from by
        change e.symm (σ i) = _
        rw [Equiv.symm_apply_eq]
        change _ = σ i - x + x
        simp]
    by_cases h₀ : i = 0
    · simp [h₀]
    by_cases h₁ : i = 1
    · simp [h₁, wave, mul_add, AddChar.map_add_eq_mul, mul_comm]
    · simp [h₀, h₁, ← add_sub_assoc, eq_sub_iff_add_eq]
  have hm : Perm.sign e = 1 := move_sign ho x
  calc
    _ = ((mat (atom x) (wave t) σ).submatrix e id).det := by
      rw [Matrix.det_permute, hm]; simp
    _ = _ := by rw [h, c₁, c₁ _ (wave t), map_smul, smul_eq_mul]
