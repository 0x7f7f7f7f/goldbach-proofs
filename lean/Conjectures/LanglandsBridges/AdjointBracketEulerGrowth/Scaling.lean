import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Fixed
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Tilt

noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG

variable (δ : Direction) {K : Type} [Field K]

def scale (K : Type) [Field K] (a : EIC.L) : K := (↑((2 : ℚ) ^ (δ.wt a)) : K)

theorem scale_zero (K : Type) [Field K] [CharZero K] : scale δ K 0 = 1 := by simp [scale]

variable [CharZero K] {f : V8 K →ₗ[K] Space K}

theorem scale_mul (K : Type) [Field K] [CharZero K] (a b : EIC.L) :
    scale δ K (a+b) = scale δ K a * scale δ K b := by
  simp only [scale,map_add,zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),Rat.cast_mul]

theorem scale_inj {a b : EIC.L} (he : scale δ K a = scale δ K b) : (δ.wt a) = (δ.wt b) :=
  zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)
    (Rat.cast_injective (α := K) he)

def Scales (hf : Model K f) (S : Alg K →ₐ[K] Alg K) : Prop :=
  (∀ v : V8 K, ∃ w, S (letter K v) = letter K w) ∧
  ∀ n a z, z ∈ part hf n a → S z = scale δ K a • z

theorem has_torus (hf : Model K f) :
    ∃ g : Auto K, (∀ x ∈ Geometry.toral f, g x = x) ∧ Scales δ hf (auto g) := by
  let E := LinearEquiv.ofBijective f (model_bijective hf)
  let T := Diagonal.op (scale δ K)
  let d := LinearEquiv.ofBijective T (Diagonal.op_bijective (scale_zero δ K) (scale_mul δ K))
  let e := E.trans (d.trans E.symm)
  have he (v : V8 K) : f (e v) = T (f v) := E.apply_symm_apply _
  let g : Auto K := { e with
    map_lie' := by
      intro x y
      apply (model_bijective hf).1
      change f (e ⁅x,y⁆) = f ⁅e x,e y⁆
      rw [he,hf.2.2.2,hf.2.2.2,he,he]
      exact Diagonal.op_ad (scale_zero δ K) (scale_mul δ K) _ _ }
  refine ⟨g,?_,fun v => ⟨g v,auto_letter g v⟩,?_⟩
  · intro x hx
    apply (model_bijective hf).1
    change f (e x) = f x
    rw [he,Geometry.toral_eq hx]
    simp [T,Diagonal.op,cart,funext_iff]
  intro n a z hz
  refine scale_part hf _ _ (scale_zero δ K) (scale_mul δ K) ?_ hz
  intro i
  rw [auto_letter,← map_smul]
  apply congrArg (letter K)
  apply (model_bijective hf).1
  change f (e (rootVec hf i)) = _
  rw [he,map_smul,model_rootVec]
  exact Diagonal.op_basis (scale_zero δ K) _


end ABEG
