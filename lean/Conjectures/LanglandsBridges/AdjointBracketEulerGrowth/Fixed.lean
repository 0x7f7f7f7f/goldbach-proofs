import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Cartan
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Operators
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Torus

noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG

abbrev Auto (K : Type) [Field K] := V8 K ≃ₗ⁅K⁆ V8 K
abbrev GroupSet (K : Type) [Field K] := Set (Auto K × Kˣ)

variable {K : Type} [Field K]

def actPair (g : Auto K × Kˣ) :=
  TensorAlgebra.lift K
    ((g.2 : K)⁻¹ • ((letter K).comp g.1.toLinearEquiv.toLinearMap))

def fixed (H : GroupSet K) (z : Alg K) : Prop :=
  ∀ g ∈ H, ∀ w : U K, quot K w = z → actPair g w = z

def denom (P : Alg K → Prop) (n : ℕ) : Submodule K (Alg K) :=
  Submodule.span K {z | ∃ (i j : ℕ) (x y : Alg K), i+j+2 = n ∧
    x ∈ layers K i ∧ P x ∧ y ∈ layers K j ∧ z = comm ((i+1)*(j+1)) x y}

def residue (P : Alg K → Prop) (n : ℕ) : ℕ :=
  Module.finrank K (layers K (n-1)) - Module.finrank K (denom P n)

theorem denom_le (P : Alg K → Prop) (n : ℕ) : denom P n ≤ layers K (n-1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,x,y,rfl,hx,_,hy,rfl⟩
  rw [show i+j+2-1=i+1+j by omega]
  exact Representation.comm_closed hx hy

theorem equiv_sq (g : Auto K) (v : V8 K) (hv : v ∈ X8 K) :
    ((letter K).comp g.toLinearEquiv.toLinearMap) v *
      ((letter K).comp g.toLinearEquiv.toLinearMap) v = 0 := by
  apply letter_sq_zero (v := g v)
  refine ⟨fun h => hv.1 (g.injective (h.trans (map_zero g).symm)),?_⟩
  intro y
  obtain ⟨u,rfl⟩ := g.surjective y
  obtain ⟨a,ha⟩ := hv.2 u
  change ∃ a : K, ⁅g v,⁅g v,g u⁆⁆ = a • g v
  exact ⟨a,by rw [← g.map_lie,← g.map_lie,ha,map_smul]⟩

def auto (g : Auto K) : Alg K →ₐ[K] Alg K :=
  lift ((letter K).comp g.toLinearEquiv.toLinearMap) (equiv_sq g)

theorem auto_letter (g : Auto K) (v : V8 K) : auto g (letter K v) = letter K (g v) := by
  rw [auto,lift_letter]
  rfl

theorem auto_comp (g h : Auto K) (z : Alg K) :
    auto g (auto h z) = auto (h.trans g) z := by
  have he : (auto g).comp (auto h) = auto (h.trans g) := by
    apply hom_ext
    intro v
    rw [AlgHom.comp_apply,auto_letter,auto_letter,auto_letter]
    rfl
  exact DFunLike.congr_fun he z

theorem auto_inv (g : Auto K) (z : Alg K) : auto g.symm (auto g z) = z := by
  have he : (auto g.symm).comp (auto g) = AlgHom.id K (Alg K) := by
    apply hom_ext
    intro v
    rw [AlgHom.comp_apply,auto_letter,auto_letter,g.symm_apply_apply]
    rfl
  exact DFunLike.congr_fun he z

variable [CharZero K]

theorem denom_finite (P : Alg K → Prop) (n : ℕ) :
    FiniteDimensional K (denom P n) := by
  let _ := layer_finite K (n-1)
  exact Submodule.finiteDimensional_of_le (denom_le P n)

theorem residue_le {P Q : Alg K → Prop} (g : Auto K)
    (h : ∀ z, P z → Q (auto g z)) (n : ℕ) : residue Q n ≤ residue P n := by
  have hm (z : Alg K) (hz : z ∈ denom P n) : auto g z ∈ denom Q n := by
    apply (show denom P n ≤ Submodule.comap (auto g).toLinearMap (denom Q n) from ?_) hz
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,u,v,he,hu,hu',hv,rfl⟩
    change auto g (comm _ u v) ∈ denom Q n
    rw [Representation.map_comm]
    refine Submodule.subset_span ⟨i,j,auto g u,auto g v,he,?_,h u hu',?_,rfl⟩
    · exact Representation.preserve_layers _ (fun v => ⟨g v,auto_letter g v⟩) hu
    · exact Representation.preserve_layers _ (fun v => ⟨g v,auto_letter g v⟩) hv
  let F : denom P n →ₗ[K] denom Q n :=
    ((auto g).toLinearMap.comp (denom P n).subtype).codRestrict (denom Q n)
      (fun z => hm z.val z.property)
  have hi : Function.Injective F := by
    intro x y he
    have hh : auto g x.val = auto g y.val := congrArg Subtype.val he
    exact Subtype.ext ((auto_inv g x.val).symm.trans ((congrArg (auto g.symm) hh).trans
      (auto_inv g y.val)))
  let _ := denom_finite Q n
  exact Nat.sub_le_sub_left (LinearMap.finrank_le_finrank_of_injective (f := F) hi) _

end ABEG
