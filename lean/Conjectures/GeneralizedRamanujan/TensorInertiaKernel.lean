import Mathlib
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def nilSquare (N : End ℂ V) : End ℂ (V ⊗[ℂ] V) :=
  TensorProduct.map N 1 + TensorProduct.map 1 N

end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def sideL : End ℂ V →ₐ[ℂ] End ℂ (V ⊗[ℂ] V) where
  toFun A := TensorProduct.map A 1
  map_zero' := by ext x y; simp
  map_one' := by ext x y; simp
  map_add' A B := by ext x y; simp [add_tmul]
  map_mul' A B := by ext x y; simp
  commutes' c := by ext x y; simp [Algebra.algebraMap_eq_smul_one,smul_tmul]
def sideR : End ℂ V →ₐ[ℂ] End ℂ (V ⊗[ℂ] V) where
  toFun A := TensorProduct.map 1 A
  map_zero' := by ext x y; simp
  map_one' := by ext x y; simp
  map_add' A B := by ext x y; simp [tmul_add]
  map_mul' A B := by ext x y; simp
  commutes' c := by ext x y; simp [Algebra.algebraMap_eq_smul_one]
theorem side_mul (A B : End ℂ V) : sideL A * sideR B = TensorProduct.map A B := by
  ext x y
  simp [sideL,sideR]
theorem sides_commute (A B : End ℂ V) : Commute (sideL A) (sideR B) := by
  change sideL A * sideR B = sideR B * sideL A
  ext x y
  simp [sideL,sideR]
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem slide_pow (L R : End ℂ V) (h : Commute L R) (y : V) (hy : L y = R y)
    (k : ℕ) : (L^k) y = (R^k) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ R,mul_apply_eq_comp,ih,← mul_apply_eq_comp,(h.pow_right k).eq,
      mul_apply_eq_comp,hy,mul_apply_eq_comp]

theorem slide_exp (N : End ℂ V) (y : V ⊗[ℂ] V) (hy : nilSquare N y = 0)
    (n : ℕ) (t : ℂ) :
    sideL (truncated n N t) y = sideR (truncated n N (-t)) y := by
  have h : sideL N y = (-sideR N) y := eq_neg_of_add_eq_zero_left hy
  unfold truncated
  rw [map_sum,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_pow,map_pow,LinearMap.smul_apply,LinearMap.smul_apply,
    slide_pow _ _ (sides_commute N N).neg_right y h]
  rcases Nat.even_or_odd i with hi|hi
  · rw [hi.neg_pow,hi.neg_pow]
  · rw [hi.neg_pow,hi.neg_pow,LinearMap.neg_apply,neg_div,neg_smul,smul_neg]
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration TensorProduct
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open Field
variable {F : Type} [Field F] {v : Place F} {ℓ : ℕ} [Fact ℓ.Prime]
    {B : DualFrame (absoluteGaloisGroup F) V} {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))

def rawLocal : p.weil →* End ℂ V :=
  (Units.coeHom _).comp (B.G.subtype.comp (s.σ.comp p.toGlobal))

theorem raw_on_kernel (hw : WDRestriction s p t P) (y : V ⊗[ℂ] V) (hy : nilSquare P.N y = 0)
    (a : p.frame.degree.ker) (ha : a ∈ (P.r.comp p.frame.degree.ker.subtype).ker) :
    TensorProduct.map (rawLocal s p a.val) (rawLocal s p a.val) y = y := by
  obtain ⟨_,n,_,_,he⟩ := hw
  have aux (b : p.frame.degree.ker) (hb : b ∈ (P.r.comp p.frame.degree.ker.subtype).ker) :
      rawLocal s p b.val = truncated n P.N (tameValue t ι b) := by
    have e : P.r b.val = 1 := hb
    exact (he b).trans (by rw [e];exact one_mul _)
  have slide : sideL (rawLocal s p a.val) y = sideR (rawLocal s p a.val⁻¹) y := by
    have hneg : tameValue t ι a⁻¹ = -tameValue t ι a := by simp [tameValue]
    rw [aux a ha,show rawLocal s p a.val⁻¹ = _ from aux (a⁻¹) (Subgroup.inv_mem _ ha),
      hneg,slide_exp P.N y hy]
  rw [← side_mul,(sides_commute _ _).eq,mul_apply_eq_comp,slide,← mul_apply_eq_comp,
    ← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,one_apply_eq_self]
end
end ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3
theorem Conjectures.GeneralizedRamanujan.TensorInertiaKernel : (by
  classical
  exact ∀ (F V : Type) [Field F] [AddCommGroup V] [Module ℂ V] 
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame (Field.absoluteGaloisGroup F) V) (v : ResearchSupport.Defs.Ramanujan.C3.Place F)
    (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ)
    (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)) (y : TensorProduct ℂ V V),
    ResearchSupport.Defs.Ramanujan.C3.WDRestriction s p t P →
    (TensorProduct.map P.N (1 : Module.End ℂ V) + TensorProduct.map (1 : Module.End ℂ V) P.N) y = 0 →
    ∀ a : p.frame.degree.ker, a ∈ (P.r.comp p.frame.degree.ker.subtype).ker →
      TensorProduct.map (s.σ (p.toGlobal a.val)).val.val (s.σ (p.toGlobal a.val)).val.val y = y) := by
  intro F V _ _ _ ℓ _ ι B v p s t P y hw hy a ha
  exact raw_on_kernel s p t P hw y hy a ha
