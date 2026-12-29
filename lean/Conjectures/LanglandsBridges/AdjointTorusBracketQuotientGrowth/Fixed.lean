import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Cartan
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Operators
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Torus

noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ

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

theorem auto_fixed {g : Auto K} {H : GroupSet K} (hg : (g,1) ∈ H) {z : Alg K}
    (hz : fixed H z) : auto g z = z := by
  obtain ⟨w,rfl⟩ := quot_surjective K z
  have h := hz (g,1) hg w rfl
  simp only [actPair,Units.val_one,inv_one,one_smul] at h
  exact h

def scale (K : Type) [Field K] (a : EIC.L) : K := (↑((2 : ℚ) ^ a 0) : K)

theorem scale_zero (K : Type) [Field K] [CharZero K] : scale K 0 = 1 := by simp [scale]

variable [CharZero K] {f : V8 K →ₗ[K] Space K}

theorem scale_mul (K : Type) [Field K] [CharZero K] (a b : EIC.L) :
    scale K (a+b) = scale K a * scale K b := by
  simp only [scale,Pi.add_apply,zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),Rat.cast_mul]

theorem scale_inj {a b : EIC.L} (he : scale K a = scale K b) : a 0 = b 0 :=
  zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num)
    (Rat.cast_injective (α := K) he)

def Scales (hf : Model K f) (S : Alg K →ₐ[K] Alg K) : Prop :=
  (∀ v : V8 K, ∃ w, S (letter K v) = letter K w) ∧
  ∀ n a z, z ∈ part hf n a → S z = scale K a • z

theorem has_torus (hf : Model K f) :
    ∃ g : Auto K, (∀ x ∈ Geometry.toral f, g x = x) ∧ Scales hf (auto g) := by
  let E := LinearEquiv.ofBijective f (model_bijective hf)
  let T := Diagonal.op (scale K)
  let d := LinearEquiv.ofBijective T (Diagonal.op_bijective (scale_zero K) (scale_mul K))
  let e := E.trans (d.trans E.symm)
  have he (v : V8 K) : f (e v) = T (f v) := E.apply_symm_apply _
  let g : Auto K := { e with
    map_lie' := by
      intro x y
      apply (model_bijective hf).1
      change f (e ⁅x,y⁆) = f ⁅e x,e y⁆
      rw [he,hf.2.2.2,hf.2.2.2,he,he]
      exact Diagonal.op_ad (scale_zero K) (scale_mul K) _ _ }
  refine ⟨g,?_,fun v => ⟨g v,auto_letter g v⟩,?_⟩
  · intro x hx
    apply (model_bijective hf).1
    change f (e x) = f x
    rw [he,Geometry.toral_eq hx]
    simp [T,Diagonal.op,cart,funext_iff]
  intro n a z hz
  refine scale_part hf _ _ (scale_zero K) (scale_mul K) ?_ hz
  intro i
  rw [auto_letter,← map_smul]
  apply congrArg (letter K)
  apply (model_bijective hf).1
  change f (e (rootVec hf i)) = _
  rw [he,map_smul,model_rootVec]
  exact Diagonal.op_basis (scale_zero K) _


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

theorem reduce_fixed [IsAlgClosed K] (hf : Model K f)
    (C : Submodule K (V8 K)) (H : GroupSet K)
    (hc : ∀ x ∈ C, ∀ y ∈ C, ⁅x,y⁆ = 0)
    (hd : ∀ x ∈ C, Submodule.span K {y : V8 K | ∃ c : K, ⁅x,y⁆ = c • y} = ⊤)
    (hH : ∀ g : Auto K, (∀ x ∈ C, g x = x) → (g,1) ∈ H) :
    ∃ S : Alg K →ₐ[K] Alg K, Scales hf S ∧
      ∀ n, residue (fun z => S z = z) n ≤ residue (fixed H) n := by
  obtain ⟨g,hg⟩ := Geometry.cartan hf C hc hd
  obtain ⟨d,hd',hs⟩ := has_torus hf
  let b := (g.trans d).trans g.symm
  have hb : (b,1) ∈ H := hH b (by
    intro x hx
    change g.symm (d (g x)) = x
    rw [hd' _ (hg x hx),g.symm_apply_apply])
  refine ⟨auto d,hs,residue_le g ?_⟩
  intro z hz
  have he := auto_fixed hb hz
  have he' : b.trans g = g.trans d := by
    ext v
    change g (g.symm (d (g v))) = d (g v)
    rw [g.apply_symm_apply]
  change auto d (auto g z) = auto g z
  rw [auto_comp,← he',← auto_comp,he]

end ATQ
