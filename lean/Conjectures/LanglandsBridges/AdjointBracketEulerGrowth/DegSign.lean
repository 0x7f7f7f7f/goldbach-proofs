import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegreeDefs
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Killing

/-! The scalar character and its inverse. The Killing orthogonal of a
stable complement realizes the contragredient character. For a quadratic
character this also gives nondegeneracy on the character subspace. -/

noncomputable section
open scoped Classical
open ACG EIC Module
namespace ABEG.Degree

variable {K : Type} [Field K]

def sign (H : GroupSet K) : Submodule K (V8 K) :=
  ⟨⟨⟨{x | ∀ a ∈ H, a.1 x = (a.2 : K) • x}, by
      intro x y hx hy a ha
      rw [map_add,hx a ha,hy a ha,smul_add]⟩,by intro a _; simp⟩, by
    intro c x hx a ha
    rw [map_smul,hx a ha,smul_comm]⟩

def plus (H : GroupSet K) : Submodule K (V8 K) :=
  ⟨⟨⟨{x | ∀ a ∈ H, a.1 x = x}, by
      intro x y hx hy a ha
      rw [map_add,hx a ha,hy a ha]⟩,by intro a _; simp⟩, by
    intro c x hx a ha
    rw [map_smul,hx a ha]⟩

abbrev Red (H : GroupSet K) :=
  ∀ P : Submodule K (V8 K), Stable H P → ∃ U, Stable H U ∧ IsCompl P U

abbrev Quad (H : GroupSet K) := ∀ a ∈ H, a.2 ^ 2 = 1

theorem square {H : GroupSet K} (hq : Quad H) {a : Auto K × Kˣ} (ha : a ∈ H) :
    (a.2 : K) * (a.2 : K) = 1 := by
  rw [← sq,← Units.val_pow_eq_pow_val,hq _ ha,Units.val_one]

theorem d_zero (H : GroupSet K) : d H 0 = finrank K (plus H) := by
  have he : {x : V8 K | ∀ a ∈ H, (a.2 : K) ^ 0 • a.1 x = x} = plus H := by
    ext x
    simp only [Set.mem_ofPred_eq,pow_zero,one_smul]
    rfl
  rw [d,he,Submodule.span_eq]

theorem d_quad {H : GroupSet K} (hq : Quad H) : d H 1 = finrank K (sign H) := by
  have he : {x : V8 K | ∀ a ∈ H, (a.2 : K) ^ 1 • a.1 x = x} = sign H := by
    ext x
    constructor
    · intro h a ha
      have hi := congrArg (fun y : V8 K => (a.2 : K) • y) (h a ha)
      simpa only [pow_one,smul_smul,square hq ha,one_smul] using hi
    · intro h a ha
      rw [pow_one,h a ha,smul_smul,square hq ha,one_smul]
  rw [d,he,Submodule.span_eq]

theorem bracket_sign {H : GroupSet K} (hq : Quad H) {x y : V8 K}
    (hx : x ∈ sign H) (hy : y ∈ sign H) : ⁅x,y⁆ ∈ plus H := by
  intro a ha
  rw [LieEquiv.map_lie,hx a ha,hy a ha,smul_lie,lie_smul,smul_smul,square hq ha,one_smul]

theorem sign_stable (H : GroupSet K) : Stable H (sign H) := by
  intro x hx a ha
  rw [hx a ha]
  exact Submodule.smul_mem _ _ hx

theorem orthogonal_action {H : GroupSet K} {U : Submodule K (V8 K)}
    (hs : Stable H U) (hc : IsCompl (sign H) U) {x : V8 K}
    (hx : x ∈ (killingForm K (V8 K)).orthogonal U) [LieAlgebra.IsKilling K (V8 K)] :
    ∀ a ∈ H, (a.2 : K) • a.1 x = x := by
  intro a ha
  apply sub_eq_zero.mp
  apply (LieAlgebra.IsKilling.killingForm_nondegenerate K (V8 K)).2
  intro y
  obtain ⟨v,rfl⟩ := a.1.surjective y
  have hu : a.1 v - (a.2 : K) • v ∈ U := by
    have hv : v ∈ sign H ⊔ U := by rw [hc.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨g,hg,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,hg a ha,smul_add,add_sub_add_left_eq_sub]
    exact U.sub_mem (hs _ hz _ ha) (U.smul_mem _ hz)
  have he := LinearMap.BilinForm.mem_orthogonal_iff.mp hx _ hu
  rw [map_sub, LinearMap.sub_apply,map_smul,LinearMap.smul_apply] at he
  change killingForm K (V8 K) (a.1 v) ((a.2 : K) • a.1 x - x) = 0
  rw [map_sub,map_smul,LieAlgebra.killingForm_of_equiv_apply,sub_eq_zero]
  exact (sub_eq_zero.mp he).symm

variable [CharZero K]

theorem rank_sign {H : GroupSet K} (hr : Red H) : finrank K (sign H) ≤ d H 1 := by
  obtain ⟨_,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  let _ := isKilling K
  obtain ⟨U,hs,hc⟩ := hr (sign H) (sign_stable H)
  have hrank := Submodule.finrank_add_eq_of_isCompl hc
  have he : finrank K (sign H) = finrank K ((killingForm K (V8 K)).orthogonal U) := by
    rw [LinearMap.BilinForm.finrank_orthogonal
      (LieAlgebra.IsKilling.killingForm_nondegenerate K (V8 K))]
    omega
  rw [he,d]
  apply Submodule.finrank_mono
  intro x hx
  apply Submodule.subset_span
  intro a ha
  rw [pow_one]
  exact orthogonal_action hs hc hx a ha

theorem sign_nondegenerate {H : GroupSet K} (hr : Red H) (hq : Quad H) :
    ((killingForm K (V8 K)).restrict (sign H)).Nondegenerate := by
  obtain ⟨_,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  let _ := isKilling K
  obtain ⟨U,hs,hc⟩ := hr (sign H) (sign_stable H)
  have hn := LieAlgebra.IsKilling.killingForm_nondegenerate K (V8 K)
  have hrefl := (LieModule.traceForm_isSymm K (V8 K) (V8 K)).isRefl
  have he : (killingForm K (V8 K)).orthogonal U = sign H := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx a ha
      have hi := congrArg (fun y : V8 K => (a.2 : K) • y) (orthogonal_action hs hc hx a ha)
      simpa only [smul_smul,square hq ha,one_smul] using hi
    · have hrank := Submodule.finrank_add_eq_of_isCompl hc
      rw [LinearMap.BilinForm.finrank_orthogonal hn]
      omega
  apply (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).mpr
  rwa [← he,LinearMap.BilinForm.orthogonal_orthogonal hn hrefl,he]

theorem inj_letter (K : Type) [Field K] [CharZero K] : Function.Injective (letter K) := by
  obtain ⟨f,hf⟩ := exists_model K
  let u : Letter → NormWord 1 := fun a => ⟨[a],rfl,by simp [normal]⟩
  have hi : Function.Injective u := fun _ _ e => List.cons.inj (congrArg Subtype.val e) |>.1
  apply LinearMap.injective_of_linearIndependent (rootBasis hf).span_eq
  have hl := (normal_li hf 1).comp u hi
  simpa only [Function.comp_def,u,valWord_cons,valWord_nil,mul_one,rootBasis_apply] using hl

theorem fixed_letter {H : GroupSet K} {v : V8 K} (hv : fixed H (letter K v)) :
    v ∈ sign H := by
  intro a ha
  have he := hv a ha (incl K v) rfl
  rw [actPair,incl,TensorAlgebra.lift_ι_apply,LinearMap.smul_apply,LinearMap.comp_apply] at he
  apply inj_letter K
  rw [map_smul,← he,smul_inv_smul₀ a.2.ne_zero]
  rfl

end ABEG.Degree
