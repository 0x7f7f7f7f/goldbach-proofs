import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.GroupTheory.Subgroup.Center

theorem Conjectures.LanglandsBridges.DanusCentralScalarLattice : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ G V) (K : Subgroup G) (F : Submodule ℂ V)
      [FiniteDimensional ℂ F] (T : Subgroup G) (a b : ℕ),
      F ≠ ⊥ → (∀ v, v ∈ F ↔ ∀ g ∈ K, ρ g v = v) →
      (∀ U : Submodule ℂ V, (∀ g v, v ∈ U → ρ g v ∈ U) → U = ⊥ ∨ U = ⊤) →
      0 < a → 0 < b → T ≤ Subgroup.center G →
      (∀ z ∈ Subgroup.center G, z ^ a ∈ T) →
      (∀ t ∈ T, ∀ v, ρ (t ^ b) v = v) →
      ∃! χ : ↥(Subgroup.center G) →* ℂˣ,
        (∀ z v, ρ z.val v = (χ z).val • v) ∧
        (∀ z, χ z ^ (a*b) = 1) ∧ (Set.range χ).Finite) := by
  classical
  intro G V _ _ _ ρ K F _ T a b hn hF hir ha hb _ hta htb
  let _ : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨w,_,hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have scalar (z : ↥(Subgroup.center G)) : ∃ c : ℂ, ∀ v, ρ z.val v = c • v := by
    have comm (g : G) (v : V) : ρ g (ρ z.val v) = ρ z.val (ρ g v) := by
      change (ρ g * ρ z.val) v = (ρ z.val * ρ g) v
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property g]
    have st : ∀ v ∈ F, ρ z.val v ∈ F := by
      intro v hv
      apply (hF _).mpr
      intro g hg
      rw [comm, (hF v).mp hv g hg]
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue ((ρ z.val).restrict st)
    obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
    have hx0 : (x : V) ≠ 0 := fun e => hx.2 (Subtype.ext e)
    have hm : (x : V) ∈ Module.End.eigenspace (ρ z.val) c :=
      Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hx.apply_eq_smul)
    have ht := hir (Module.End.eigenspace (ρ z.val) c) (by
      intro g v hv
      rw [Module.End.mem_eigenspace_iff, ← comm, Module.End.mem_eigenspace_iff.mp hv, map_smul])
    rcases ht with ht|ht
    · rw [ht] at hm
      exact (hx0 hm).elim
    exact ⟨c,fun v => Module.End.mem_eigenspace_iff.mp (by rw [ht]; trivial)⟩
  choose c hc using scalar
  let f : ↥(Subgroup.center G) →* ℂ :=
    { toFun := c
      map_one' := by
        apply smul_left_injective ℂ hw
        dsimp only
        rw [← hc, Subgroup.coe_one, map_one, one_smul]
        rfl
      map_mul' := by
        intro x y
        apply smul_left_injective ℂ hw
        dsimp only
        rw [← hc, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hc, hc, mul_smul] }
  let χ := f.toHomUnits
  have pow (z) : χ z ^ (a*b) = 1 := by
    rw [← map_pow]
    apply Units.ext
    change c (z ^ (a*b)) = 1
    apply smul_left_injective ℂ hw
    dsimp only
    rw [← hc, Subgroup.coe_pow, pow_mul, htb _ (hta z.val z.property), one_smul]
  let _ : NeZero (a*b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  refine ⟨χ,⟨hc,pow,?_⟩,?_⟩
  · apply (Set.finite_range (fun u : ↥(rootsOfUnity (a*b) ℂ) => u.val)).subset
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨χ z,(mem_rootsOfUnity _ _).mpr (pow z)⟩,rfl⟩
  · intro ψ hp
    apply MonoidHom.ext
    intro z
    apply Units.ext
    exact smul_left_injective ℂ hw ((hp.1 z w).symm.trans (hc z w))
