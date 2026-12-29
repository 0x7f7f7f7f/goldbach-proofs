import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Coordinate
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Tensor

noncomputable section
open scoped Classical
namespace MCV

variable {K : Type} [CommRing K] [Algebra ℚ K]

theorem map_gen_det (f : P →ₐ[ℚ] K) : f gen.det = (gen.map f).det := f.map_det gen

theorem map_push_gen (f : P →ₐ[ℚ] K) (c : Cub ℚ) (z : Word 3) :
    f (push gen (qCub P c) z) = push (gen.map f) (qCub K c) z := by
  have h : (fun x => f.toRingHom (qCub P c x)) = qCub K c := by
    funext x
    exact f.commutes (c x)
  exact (push_map f.toRingHom gen (qCub P c) z).trans (by rw [h]; rfl)

@[simp] theorem ev_gen (A : Mat ℚ) : gen.map (ev A) = A := by
  ext i j
  exact MvPolynomial.aeval_X (fun p : I × I => A p.1 p.2) (i,j)

@[simp] theorem ev_det (A : Mat ℚ) : ev A gen.det = A.det := by
  rw [map_gen_det, ev_gen]

@[simp] theorem ev_push_gen (A : Mat ℚ) (c : Cub ℚ) (z : Word 3) :
    ev A (push gen (qCub P c) z) = push A c z := by
  rw [map_push_gen, ev_gen]
  rfl

theorem eval_mem {c : Cub ℚ} {p : P} (hp : p ∈ R c) : (fun A => ev A p) ∈ cubicAlg c := by
  let E : P →ₐ[ℚ] Func := AlgHom.pi ev
  have h : R c ≤ (cubicAlg c).comap E := by
    apply Algebra.adjoin_le
    rintro _ ⟨z, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨z, funext fun A => (ev_push_gen A c z).symm⟩
  exact h hp

theorem ev_ext {p q : P} (h : ∀ A : Mat ℚ, ev A p = ev A q) : p = q := by
  apply MvPolynomial.funext
  intro x
  rw [← MvPolynomial.aeval_eq_eval]
  exact h (Matrix.of fun i j => x (i,j))

theorem eval_ne_zero {p : P} (hp : p ≠ 0) : ∃ A : Mat ℚ, A.det ≠ 0 ∧ ev A p ≠ 0 := by
  have hd : gen.det ≠ 0 := by
    intro h
    have he := ev_det 1
    rw [h, map_zero, Matrix.det_one] at he
    exact zero_ne_one he
  by_contra! hn
  apply mul_ne_zero hp hd
  apply ev_ext
  intro A
  rw [map_mul, map_zero, ev_det]
  by_cases ha : A.det = 0
  · rw [ha, mul_zero]
  · rw [hn A ha, zero_mul]

end MCV
