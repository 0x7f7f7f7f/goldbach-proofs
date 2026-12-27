import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.WeilParameterOrbit
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LowerKernel
namespace ResearchSupport.Defs.Ramanujan.Integration
open Matrix.SpecialLinearGroup
noncomputable section

theorem lowerChart (z : ℂˣ) :
    upper (↑z⁻¹ : ℂ) * diagonal z⁻¹ =
      lower z * reflectRoot * lower (↑z⁻¹ : ℂ) := by
  change _ * diag2 (↑z⁻¹ : ℂ) (Units.ne_zero z⁻¹) = _
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2_coe,upper,lower,reflectRoot,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.single_apply,Matrix.diagonal_apply,Units.ne_zero]

variable {A : Type} [Ring A] [Algebra ℂ A]
theorem conjFixed (u : Aˣ) (x : A) (hx : Commute u.val x) :
    conjMap u x = x := by rw [conj_apply,hx.eq,mul_assoc,Units.mul_inv,mul_one]

theorem conjWeight (u : Aˣ) (x y : A) :
    conjMap u (weightOp x y) = weightOp (conjMap u x) (conjMap u y) := by
  change conjMap u (x*y-y*x) = conjMap u x * conjMap u y - conjMap u y * conjMap u x
  simp [conj_apply,mul_sub,sub_mul,mul_assoc]

theorem conjIter (u : Aˣ) (e x : A) (he : conjMap u e = e) (k : ℕ) :
    (weightOp e ^ k) (conjMap u x) = conjMap u ((weightOp e ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,conjWeight,he]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem commTruncated (x y : Module.End ℂ V) (n : ℕ) (t : ℂ)
    (hy : weightOp x y = 0) : Commute (truncated n x t) y := by
  have hh : Commute x y := sub_eq_zero.mp hy
  change truncated n x t * y = y * truncated n x t
  unfold truncated
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,(hh.pow_left i).eq]

variable {W : Type} [Group W] {J G : Subgroup (Module.End ℂ V)ˣ}
  {r : W →* G} {z : W →* ℂˣ} {e : Module.End ℂ V} {ψ : W × SL →* G}

def weilUnits (ψ : W × SL →* G) : W →* (Module.End ℂ V)ˣ :=
  G.subtype.comp (ψ.comp (MonoidHom.inl W SL))

theorem chartIdentity (p : TripleRealization J G r z e ψ)
    (a : W) (x : Module.End ℂ V) (hx : conjMap (r a).val x = (z a : ℂ)^2 • x)
    (hf : weightOp p.f x = 0) :
    conjMap (slUnits ψ (upper (↑(z a)⁻¹ : ℂ))) x =
    (z a : ℂ)^2 • conjMap (weilUnits ψ a⁻¹)
      (conjMap (slUnits ψ (lower (z a) * reflectRoot)) x) := by
  let t := (↑(z a)⁻¹ : ℂ)
  have hlo : conjMap (slUnits ψ (lower t)) x = x := by
    apply conjFixed
    change Commute (wdValue ψ (1,lower t)) x
    rw [p.low]
    exact commTruncated _ _ _ _ hf
  have eq : slUnits ψ (upper t) = weilUnits ψ a⁻¹ * slUnits ψ (lower (z a) * reflectRoot) *
      slUnits ψ (lower t) * (r a).val := by
    rw [mul_assoc (weilUnits ψ a⁻¹) (slUnits ψ (lower (z a) * reflectRoot)), ← map_mul, ← lowerChart, ← p.diagonalValue]
    let B := G.subtype.comp ψ
    change B (1,upper t) = B (a⁻¹,1) * B (1,upper t * diagonal (z a)⁻¹) * B (a,diagonal (z a))
    rw [← map_mul,← map_mul]
    congr 1
    simp [mul_assoc]
  rw [eq,← conj_mul,hx,map_smul,← conj_mul,hlo,← conj_mul]

end
end ResearchSupport.Defs.Ramanujan.Integration
