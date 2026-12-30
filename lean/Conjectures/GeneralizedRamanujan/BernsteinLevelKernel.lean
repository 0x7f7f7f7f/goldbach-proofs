import Mathlib
import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module
noncomputable section
section

variable {H X : Type} [Group H] [MulAction H X]

def permute (a : H) : End ℂ (X →₀ ℂ) :=
  Finsupp.lift _ ℂ X (fun x => Finsupp.single (a • x) 1)

theorem permute_single (a : H) (x : X) (c : ℂ) :
    permute a (Finsupp.single x c) = Finsupp.single (a • x) c := by
  simp [permute,Finsupp.lift_apply,Finsupp.smul_single]

def permAction : H →* End ℂ (X →₀ ℂ) where
  toFun := permute
  map_one' := by
    apply Finsupp.lhom_ext
    intro x c
    rw [permute_single,one_smul];rfl
  map_mul' a b := by
    apply Finsupp.lhom_ext
    intro x c
    rw [mul_apply_eq_comp,permute_single,permute_single,permute_single,mul_smul]

variable [TopologicalSpace H]
theorem smooth_perm (h : ∀ x y : X, IsOpen {a : H | a • x = y}) (f : X →₀ ℂ) :
    IsOpen {a : H | permute a f = f} := by
  suffices ∀ g : X →₀ ℂ, IsOpen {a : H | permute a f = g} from this f
  induction f using Finsupp.induction_linear with
  | zero =>
    intro g
    by_cases e : g = 0
    · simp [e]
    · simp [Ne.symm e]
  | add f g hf hg =>
    intro z
    apply isOpen_iff_forall_mem_open.mpr
    intro a ha
    refine ⟨_,?_,(hf (permute a f)).inter (hg (permute a g)),rfl,rfl⟩
    rintro b ⟨hb,hb'⟩
    change permute b (f+g) = z
    rw [map_add,show permute b f = _ from hb,show permute b g = _ from hb',← map_add]
    exact ha
  | single x c =>
    intro g
    apply isOpen_iff_forall_mem_open.mpr
    intro a ha
    refine ⟨_,?_,h x (a • x),rfl⟩
    intro b hb
    change permute b (Finsupp.single x c) = g
    rw [permute_single,show b • x = a • x from hb,← permute_single]
    exact ha


end
section

variable {H : Type} [Group H] (K : Subgroup H)
  {U : Type} [AddCommGroup U] [Module ℂ U] (T : H →* End ℂ U) (x : U)

def orbitPush : (H ⧸ K →₀ ℂ) →ₗ[ℂ] U :=
  Finsupp.lift U ℂ (H ⧸ K) (fun q => T q.out x)

theorem orbit_single (hx : ∀ a ∈ K, T a x = x) (a : H) (c : ℂ) :
    orbitPush K T x (Finsupp.single (↑a : H ⧸ K) c) = c • T a x := by
  have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' (↑a : H ⧸ K)).symm
  have e := congrArg (T a) (hx _ h)
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] at e
  simp [orbitPush,Finsupp.lift_apply,e]

theorem orbit_equivariant (hx : ∀ a ∈ K, T a x = x) (a : H) (f : H ⧸ K →₀ ℂ) :
    orbitPush K T x (permute a f) = T a (orbitPush K T x f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | single q c =>
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q
    rw [permute_single]
    change orbitPush K T x (Finsupp.single (↑(a*b) : H ⧸ K) c) = _
    rw [orbit_single K T x hx,orbit_single K T x hx,map_smul,← mul_apply_eq_comp,← map_mul]

variable [TopologicalSpace H] [IsTopologicalGroup H]
def cosetModule (ho : IsOpen (K : Set H)) : SmoothModule H where
  V := H ⧸ K →₀ ℂ
  π := permAction
  smooth := by
    apply smooth_perm
    intro q r
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective r
    have e : {g : H | g • (↑a : H ⧸ K) = (↑b : H ⧸ K)} =
        (fun g => (g*a)⁻¹*b) ⁻¹' (K : Set H) := Set.ext fun _ => QuotientGroup.eq
    rw [e]
    exact ho.preimage (by fun_prop)


end
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} (ho : IsOpen (K : Set G))
local instance (M : SmoothModule G) : AddCommGroup M.V := M.add
local instance (M : SmoothModule G) : Module ℂ M.V := M.linear


def kernel (Z : BernsteinOperator G) : G ⧸ K →₀ ℂ :=
  Z.op (cosetModule K ho) (Finsupp.single (↑(1 : G) : G ⧸ K) 1)

theorem kernel_action (Z : BernsteinOperator G) (M : SmoothModule G) (x : M.V)
    (hx : ∀ a ∈ K, M.π a x = x) :
    Z.op M x = ∑ q ∈ (kernel ho Z).support, kernel ho Z q • M.π q.out x := by
  have e := Z.naturality (cosetModule K ho) M (orbitPush K M.π x)
    (orbit_equivariant K M.π x hx) (Finsupp.single (↑(1 : G) : G ⧸ K) 1)
  have h : orbitPush K M.π x (Finsupp.single (↑(1 : G) : G ⧸ K) 1) = x := by
    rw [orbit_single K M.π x hx,map_one,one_smul]; rfl
  change orbitPush K M.π x (kernel ho Z) =
    Z.op M (orbitPush K M.π x (Finsupp.single (↑(1 : G) : G ⧸ K) 1)) at e
  rw [h] at e
  rw [← e,orbitPush,Finsupp.lift_apply]
  rfl


theorem permute_value {A X : Type} [Group A] [MulAction A X] (g : A) (v : X →₀ ℂ) (q : X) :
    permute g v (g • q) = v q := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f h a b => simp [map_add,a,b]
  | single x c =>
    rw [permute_single]
    classical
    by_cases e : x = q
    · subst x; simp
    · rw [Finsupp.single_eq_of_ne (fun h => e ((MulAction.injective g) h.symm)),Finsupp.single_eq_of_ne (Ne.symm e)]

def seed (K : Subgroup G) : G ⧸ K →₀ ℂ := Finsupp.single (↑(1 : G) : G ⧸ K) 1

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem translate_seed (a : G) : permute a (seed K) = Finsupp.single (↑a : G ⧸ K) 1 := by
  rw [seed,permute_single]
  exact congrArg (fun q : G ⧸ K => Finsupp.single q (1:ℂ))
    (congrArg (fun g : G => (↑g : G ⧸ K)) (mul_one a))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem seed_fixed (a : G) (ha : a ∈ K) : permute a (seed K) = seed K := by
  rw [translate_seed,seed,QuotientGroup.eq.mpr (show a⁻¹ * 1 ∈ K by simpa using K.inv_mem ha)]

theorem invariant (Z : BernsteinOperator G) (a : G) (ha : a ∈ K) (q : G ⧸ K) :
    kernel ho Z (a • q) = kernel ho Z q := by
  have e := Z.equivariant (cosetModule K ho) a (seed K)
  change Z.op (cosetModule K ho) (permute a (seed K)) = permute a (kernel ho Z) at e
  rw [seed_fixed a ha] at e
  exact (congrArg (fun f : G ⧸ K →₀ ℂ => f (a • q)) e).trans (permute_value a _ q)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem reconstruct (h : G ⧸ K →₀ ℂ) :
    (∑ q ∈ h.support, h q • permute q.out (seed K)) = h := by
  simp only [translate_seed,QuotientGroup.out_eq',Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single h

end
end ResearchSupport.Defs.Ramanujan.C3.JointSelection

open ResearchSupport.Defs.Ramanujan.C3.JointSelection
theorem Conjectures.GeneralizedRamanujan.BernsteinLevelKernel : (by
  classical
  exact ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
 (K : Subgroup A), IsOpen (K : Set A) → ∀ Z : ResearchSupport.Defs.Ramanujan.C3.BernsteinOperator A,
 ∃! h : (A ⧸ K →₀ ℂ), (∀ a ∈ K, ∀ q : A ⧸ K, h (a • q) = h q) ∧
  ∀ M : ResearchSupport.Defs.Ramanujan.C3.SmoothModule A, letI := M.add
                          letI := M.linear
                          ∀ x : M.V, (∀ a ∈ K, M.π a x = x) →
                            Z.op M x = ∑ q ∈ h.support, h q • M.π q.out x) := by
  intro G _ _ _ K ho Z
  refine ⟨kernel ho Z,⟨fun a ha => invariant ho Z a ha,fun M x hx => kernel_action ho Z M x hx⟩,?_⟩
  rintro h ⟨_,he⟩
  have e := he (cosetModule K ho) (seed K) (fun a ha => seed_fixed a ha)
  exact (reconstruct h).symm.trans e.symm
