import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Block

noncomputable section
open scoped Classical
open Matrix
namespace MCV

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem sum_dot (u v : ι → ℚ) (x y : κ → ℚ) :
    Sum.elim u x ⬝ᵥ Sum.elim v y = u ⬝ᵥ v + x ⬝ᵥ y := by
  rw [dotProduct, Fintype.sum_sum_type]
  rfl

private def prodVec (u : ι → ℚ) (x : κ → ℚ) (i : ι × κ) := u i.1 * x i.2

private theorem prod_dot (u v : ι → ℚ) (x y : κ → ℚ) :
    prodVec u x ⬝ᵥ prodVec v y = (u ⬝ᵥ v) * (x ⬝ᵥ y) := by
  simp only [dotProduct, Fintype.sum_prod_type, prodVec, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

private theorem prod_mulVec (A : Matrix ι ι ℚ) (B : Matrix κ κ ℚ)
    (v : ι → ℚ) (y : κ → ℚ) :
    kroneckerMap (· * ·) A B *ᵥ prodVec v y = prodVec (A *ᵥ v) (B *ᵥ y) := by
  funext ⟨i, j⟩
  exact prod_dot (A i) v (B j) y

variable [DecidableEq ι] [DecidableEq κ]

private def sumAct (r : StarAct ι) (s : StarAct κ) : StarAct (ι ⊕ κ) where
  ρ A := fromBlocks (r.ρ A) 0 0 (s.ρ A)
  one := by rw [r.one, s.one, fromBlocks_one]
  mul A B := by
    rw [r.mul, s.mul, fromBlocks_multiply]
    simp
  trans A := by rw [r.trans, s.trans, fromBlocks_transpose, transpose_zero, transpose_zero]

private def prodAct (r : StarAct ι) (s : StarAct κ) : StarAct (ι × κ) where
  ρ A := kroneckerMap (· * ·) (r.ρ A) (s.ρ A)
  one := by rw [r.one, s.one, one_kronecker_one]
  mul A B := by rw [r.mul, s.mul, mul_kronecker_mul]
  trans A := by
    rw [r.trans, s.trans]
    rfl

theorem Represents.add {f g : Func} (hf : Represents f) (hg : Represents g) :
    Represents (f + g) := by
  obtain ⟨α, hα, dα, r, u, v, hu⟩ := hf
  obtain ⟨β, hβ, dβ, s, x, y, hx⟩ := hg
  refine ⟨α ⊕ β, inferInstance, inferInstance, sumAct r s, Sum.elim u x, Sum.elim v y, ?_⟩
  intro A
  rw [Pi.add_apply, hu, hx]
  simp only [sumAct, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
  exact (sum_dot u (r.ρ A *ᵥ v) x (s.ρ A *ᵥ y)).symm

theorem Represents.mul {f g : Func} (hf : Represents f) (hg : Represents g) :
    Represents (f * g) := by
  obtain ⟨α, hα, dα, r, u, v, hu⟩ := hf
  obtain ⟨β, hβ, dβ, s, x, y, hx⟩ := hg
  refine ⟨α × β, inferInstance, inferInstance, prodAct r s, prodVec u x, prodVec v y, ?_⟩
  intro A
  rw [Pi.mul_apply, hu, hx]
  simp only [prodAct, prod_mulVec, prod_dot]

private theorem represents_coord (c : Cub ℚ) (z : Word 3) :
    Represents (fun A => push A c z) := by
  refine ⟨Slots 1, inferInstance, inferInstance, blockAct 1,
    Pi.single (fun _ => z) 1, tower 1 c, ?_⟩
  intro A
  simp only [blockAct, block_mul_tower, single_dotProduct, one_mul, tower, Fintype.prod_unique]

private theorem represents_const (r : ℚ) : Represents (algebraMap ℚ Func r) := by
  refine ⟨Slots 0, inferInstance, inferInstance, blockAct 0,
    Pi.single Fin.elim0 r, tower 0 0, ?_⟩
  intro A
  simp [blockAct, block_mul_tower, single_dotProduct, tower]

theorem represents_of_mem {c : Cub ℚ} {q : Func} (hq : q ∈ cubicAlg c) : Represents q := by
  unfold cubicAlg at hq
  induction hq using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨z, rfl⟩ := hf
    exact represents_coord c z
  | algebraMap r => exact represents_const r
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

end MCV
