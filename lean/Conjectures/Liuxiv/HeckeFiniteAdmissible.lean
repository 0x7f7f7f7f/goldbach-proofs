import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite


theorem Conjectures.Liuxiv.HeckeFiniteAdmissible : (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G)
  (V : Submodule ℂ (G → ℂ)),
  (∀ f ∈ V, ∀ a : Γ, ∀ x, f (a.val * x) = f x) →
  (∀ f ∈ V, ∀ g : G, (fun x => f (x * g)) ∈ V) →
  let fixed : Subgroup G → Submodule ℂ (G → ℂ) := fun K : Subgroup G => (⨅ b : K,
    LinearMap.ker ((LinearMap.funLeft ℂ ℂ (fun x : G => x * b.val)) - LinearMap.id))
  let space : Subgroup G → Submodule ℂ (G → ℂ) := fun K : Subgroup G =>
    (⨅ a : Γ, LinearMap.ker ((LinearMap.funLeft ℂ ℂ (fun x : G => a.val * x)) -
      LinearMap.id)) ⊓ fixed K
  ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
  ∀ (D : Type) [Finite D] (π : G → D), Function.Surjective π →
  (∀ x y, π x = π y ↔ ∃ a : Γ, ∃ b : K, y = a.val * x * b.val) →
  (∃ e : (D → ℂ) ≃ₗ[ℂ] ↥(space K), ∀ f x, (e f).val x = f (π x)) ∧
  ∀ U : Submodule ℂ (G → ℂ), U ≤ V →
    FiniteDimensional ℂ ↥(U ⊓ fixed K) ∧
    Module.finrank ℂ ↥(U ⊓ fixed K) ≤ Nat.card D ∧
    (Module.finrank ℂ ↥(U ⊓ fixed K) = Nat.card D ↔ space K ≤ U)) := by
  classical
  intro G _ _ _ Γ V hV _ fixed space K _ _ D _ π hs hπ
  letI := Fintype.ofFinite D
  have hm (f : G → ℂ) : f ∈ space K ↔
      (∀ a : Γ, ∀ x, f (a.val*x) = f x) ∧ (∀ b : K, ∀ x, f (x*b.val) = f x) := by
    simp only [space,fixed,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, funext_iff,LinearMap.funLeft_apply]
  have hp (f : D → ℂ) : (LinearMap.funLeft ℂ ℂ π) f ∈ space K := by
    apply (hm _).mpr
    constructor
    · intro a x
      exact congrArg f ((hπ x (a.val*x)).mpr ⟨a,1,by simp⟩).symm
    · intro b x
      exact congrArg f ((hπ x (x*b.val)).mpr ⟨1,b,by simp⟩).symm
  let F := (LinearMap.funLeft ℂ ℂ π).codRestrict (space K) hp
  have hi : Function.Injective F := by
    intro f g h
    funext d
    obtain ⟨x,rfl⟩ := hs d
    exact congrArg (fun u : space K => u.val x) h
  have hu : Function.Surjective F := by
    intro f
    obtain ⟨r,hr⟩ := hs.hasRightInverse
    refine ⟨fun d => f.val (r d),Subtype.ext ?_⟩
    funext x
    change f.val (r (π x)) = f.val x
    obtain ⟨a,b,he⟩ := (hπ x (r (π x))).mp (hr _).symm
    obtain ⟨hl,hk⟩ := (hm f.val).mp f.property
    rw [he,hk b,hl a]
  let e := LinearEquiv.ofBijective F ⟨hi,hu⟩
  refine ⟨⟨e,fun _ _ => rfl⟩,?_⟩
  haveI : FiniteDimensional ℂ (space K) := Module.Finite.of_surjective F hu
  have hr : Module.finrank ℂ (space K) = Nat.card D := by
    rw [← e.finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
  intro U hU
  have hle : U ⊓ fixed K ≤ space K := by
    intro f hf
    refine (hm f).mpr ⟨hV f (hU hf.1),?_⟩
    have hk : f ∈ fixed K := hf.2
    simp only [fixed,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero, funext_iff,LinearMap.funLeft_apply] at hk
    exact hk
  refine ⟨Submodule.finiteDimensional_of_le hle,(Submodule.finrank_mono hle).trans_eq hr,?_⟩
  constructor
  · intro h
    exact (Submodule.eq_of_le_of_finrank_eq hle (h.trans hr.symm)).ge.trans inf_le_left
  · intro h
    rw [le_antisymm hle (le_inf h (show space K ≤ fixed K from inf_le_right))]
    exact hr
