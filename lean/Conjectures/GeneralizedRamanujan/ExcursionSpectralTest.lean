import Mathlib
import Conjectures.GeneralizedRamanujan.FullBundleProjection
namespace ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open Module MvPolynomial
noncomputable section
abbrev A (m : ℕ) := End ℂ (Fin m → ℂ)
variable {m n : ℕ} (i j : Fin n) (z : ℂ)

def entry (a b : Fin m) : A m →ₗ[ℂ] ℂ :=
  { toFun := fun f => f (Pi.single b 1) a
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

def mat (m : ℕ) (t : Bool) : Matrix (Fin m) (Fin m) (TuplePolynomial (A m) n) :=
  Matrix.of fun a b => X (i,t,entry a b)

theorem det_eval (x : Fin n → (A m)ˣ) :
    tupleEval (((C z : TuplePolynomial (A m) n) • mat j m true - mat i m true).det * (mat j m false).det) x =
    LinearMap.det (z • (x j).val - (x i).val) * LinearMap.det ((x j)⁻¹).val := by
  unfold tupleEval
  rw [map_mul,RingHom.map_det,RingHom.map_det,← LinearMap.det_toMatrix',← LinearMap.det_toMatrix']
  congr 2 <;> ext a b <;>
    simp [RingHom.mapMatrix_apply,mat,entry,LinearMap.toMatrix'_apply]
end
end ResearchSupport.Defs.Ramanujan.C3.SatakeTest
namespace ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open Module MvPolynomial
noncomputable section
variable {m n : ℕ} (i j : Fin n) (z : ℂ)
variable {Γ : Type} [Group Γ] {G J : Subgroup (A m)ˣ}

theorem det_inv_mul (a : (A m)ˣ) :
    LinearMap.det a.val * LinearMap.det (a⁻¹).val = 1 := by
  rw [← map_mul,Units.mul_inv,map_one]

def word (w : Γ) : ExcursionWord Γ G J where
  arity := n
  legs t := if t = i then w else 1
  test := ((C z : TuplePolynomial (A m) n) • mat j m true - mat i m true).det * (mat j m false).det
  invariant := by
    intro a _ b _ x _
    rw [det_eval,det_eval]
    simp only [Units.val_mul,mul_inv_rev]
    rw [← smul_mul_assoc,← mul_smul_comm,← sub_mul,← mul_sub]
    simp only [map_mul]
    generalize LinearMap.det (z • (x j).val - (x i).val) = t
    generalize LinearMap.det ((x j)⁻¹).val = u
    calc
      _ = (t * u) * (LinearMap.det a.val * LinearMap.det (a⁻¹).val) *
          (LinearMap.det b.val * LinearMap.det (b⁻¹).val) := by ac_rfl
      _ = _ := by rw [det_inv_mul,det_inv_mul,mul_one,mul_one]
end
end ResearchSupport.Defs.Ramanujan.C3.SatakeTest
namespace ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open Module MvPolynomial
noncomputable section
variable {m n : ℕ} (i j : Fin n) (z : ℂ)
variable {Γ : Type} [Group Γ] {G J : Subgroup (A m)ˣ}

theorem evaluate (w : Γ) (ρ : Γ →* G) (hne : j ≠ i) :
    jointValue ρ (word (J := J) i j z w) =
      LinearMap.det (algebraMap ℂ (A m) z - (ρ w).val.val) := by
  unfold jointValue
  dsimp only [word]
  rw [det_eval]
  simp [hne,Algebra.algebraMap_eq_smul_one]
end
end ResearchSupport.Defs.Ramanujan.C3.SatakeTest
open ResearchSupport.Defs.Ramanujan.C3.SatakeTest
theorem Conjectures.GeneralizedRamanujan.ExcursionSpectralTest : (by
  classical
  exact ∀ (Γ : Type) [Group Γ] (m n : ℕ)
    (G J : Subgroup (Module.End ℂ (Fin m → ℂ))ˣ)
    (ρ τ : Γ →* G), 2 ≤ n →
    (∀ b : ResearchSupport.Defs.Ramanujan.C3.ExcursionWord Γ G J, b.arity = n → ResearchSupport.Defs.Ramanujan.C3.jointValue ρ b = ResearchSupport.Defs.Ramanujan.C3.jointValue τ b) →
    ∀ (w : Γ) (z : ℂ),
      LinearMap.det (z • (1 : Module.End ℂ (Fin m → ℂ)) - (ρ w).val.val) =
      LinearMap.det (z • (1 : Module.End ℂ (Fin m → ℂ)) - (τ w).val.val)) := by
  intro Γ _ m n G J ρ τ hn eq w z
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have h : j ≠ i := by simp [i,j]
  have e := eq (word i j z w) rfl
  rw [evaluate i j z w ρ h,evaluate i j z w τ h] at e
  simpa only [Algebra.algebraMap_eq_smul_one] using e
