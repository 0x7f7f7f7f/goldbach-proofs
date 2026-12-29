import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Closure

theorem Conjectures.LanglandsBridges.TwistedGoldmanParabolicRank : (by
  classical
  exact
    ∀ (g : ℕ) (e6 : Bool), 2 ≤ g →
      let d := if e6 then 78 else 28
      let N := (g-1)*d
      let bound := if e6 then 36 else 10
      let levis := if e6 then ({20,36,16,30} : Set ℕ) else ({10,6} : Set ℕ)
      2*g*bound < 2*N ∧
      (∀ (Γ M C T : Type*) [Group Γ]
        [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
        [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
        [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
        (ρ : Γ →* Module.End ℂ M) (par : Set (Submodule ℂ M))
        (d₀ e₀ : M →ₗ[ℂ] C) (d₁ : C →ₗ[ℂ] M)
        (p : M ≃ₗ[ℂ] Module.Dual ℂ M) (q : C ≃ₗ[ℂ] Module.Dual ℂ C)
        (j h : C →ₗ[ℂ] C) (a : T →ₗ[ℂ] C),
        let keep := fun γ (P : Submodule ℂ M) => Submodule.map (ρ γ) P = P
        let Ω := fun t u => q (j (a t)) (a u)
        Module.finrank ℂ M = d → Module.finrank ℂ C = 2*g*d →
        (∀ P ∈ par, ∃ γ, ¬ keep γ P) →
        (∀ x : M, (x ≠ 0 → ∃ P ∈ par, ∀ γ, (ρ γ x = x → keep γ P))) →
        (∀ x, (d₀ x = 0 ↔ ∀ γ, ρ γ x = x)) →
        LinearMap.ker d₀ = LinearMap.ker e₀ →
        (∀ x y, p x (d₁ y) = q (e₀ x) y) →
        (∀ z, (d₁ z = 0 ↔ ∃ t x, z = a t + d₀ x)) →
        (∀ t x, (a t = d₀ x → t = 0)) →
        (∀ x, ∃ y, h (e₀ x) = d₀ y) →
        (∀ z, (d₁ z = 0 → ∃ x, h (j z) = z + d₀ x)) →
        (∀ x t, q (j (a t)) (d₀ x) = 0) →
        LinearMap.ker d₀ = ⊥ ∧ Function.Surjective d₁ ∧
          Module.finrank ℂ T = 2*N ∧ ∀ t, ((∀ u, Ω t u = 0) → t = 0)) ∧
      ∀ (X V : Type*) [TopologicalSpace X]
        [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (U : Set X) (ω : X → V →ₗ[ℂ] Module.Dual ℂ V),
        let rank := fun x => Module.finrank ℂ ↥(LinearMap.range (ω x))
        let C := fun n : ℕ => Fin (2*g) → Fin n → ℂ
        Dense U → (∀ n, IsOpen {x | n ≤ rank x}) →
        (∀ x ∈ U, ∃ l ∈ levis, ∃ (r : ℕ) (b : V →ₗ[ℂ] (C l × C r))
          (f : (C l × C r) →ₗ[ℂ] Module.Dual ℂ (C l × C r)),
          (∀ u v, ω x u v = f (b u) (b v)) ∧ (∀ y, f (0,y) = 0)) →
        ∀ x, rank x ≤ 2*g*bound) := by
  classical
  intro g e6 hg d N bound levis
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [N, d, bound]
    cases e6 <;> simp <;> omega
  · intro Γ M C T _ _ _ _ _ _ _ _ _ _ ρ par d₀ e₀ d₁ p q j h a keep Ω
      dm dc no fixed zero same adj split unique he hj ann
    have ker : LinearMap.ker d₀ = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      by_contra hn
      obtain ⟨P,hP,hfix⟩ := fixed x hn
      obtain ⟨γ,hγ⟩ := no P hP
      exact hγ (hfix γ ((zero x).mp hx γ))
    have sur : Function.Surjective d₁ := by
      apply LinearMap.dualMap_injective_iff.mp
      intro φ ψ hφ
      obtain ⟨x,rfl⟩ := p.surjective φ
      obtain ⟨y,rfl⟩ := p.surjective ψ
      have hq : q (e₀ x) = q (e₀ y) := by
        apply LinearMap.ext
        intro z
        rw [← adj,← adj]
        exact DFunLike.congr_fun hφ z
      have hi := LinearMap.ker_eq_bot.mp (same.symm.trans ker)
      rw [hi (q.injective hq)]
    refine ⟨ker,sur,?_,?_⟩
    · let F := a.coprod d₀
      have hi : Function.Injective F := by
        apply LinearMap.ker_eq_bot.mp
        apply LinearMap.ker_eq_bot'.mpr
        rintro ⟨t,x⟩ hz
        change a t + d₀ x = 0 at hz
        have ht : t = 0 := unique t (-x) (by rw [map_neg];exact eq_neg_of_add_eq_zero_left hz)
        rw [ht,map_zero,zero_add] at hz
        exact Prod.ext ht ((LinearMap.ker_eq_bot'.mp ker) x hz)
      have hf : LinearMap.range F = LinearMap.ker d₁ := by
        ext z
        rw [LinearMap.mem_ker,split]
        constructor
        · rintro ⟨⟨t,x⟩,rfl⟩
          exact ⟨t,x,rfl⟩
        · rintro ⟨t,x,rfl⟩
          exact ⟨(t,x), rfl⟩
      have dim := d₁.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr sur, finrank_top, ← hf,
        LinearMap.finrank_range_of_inj hi, Module.finrank_prod, dm, dc] at dim
      have hd : 2*g*d = 2*N + 2*d := by
        unfold N
        rw [← Nat.mul_assoc, ← Nat.add_mul,show 2*(g-1)+2=2*g by omega]
      omega
    · intro t ht
      have hk : q (j (a t)) ∈ LinearMap.range d₁.dualMap := by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
        intro z hz
        obtain ⟨u,x,rfl⟩ := (split _).mp (LinearMap.mem_ker.mp hz)
        rw [map_add,ann,add_zero]
        exact ht u
      obtain ⟨φ,hφ⟩ := hk
      obtain ⟨x,rfl⟩ := p.surjective φ
      have hx : e₀ x = j (a t) := by
        apply q.injective
        rw [← hφ]
        exact LinearMap.ext fun y => (adj x y).symm
      obtain ⟨y,hy⟩ := he x
      obtain ⟨z,hz⟩ := hj (a t) ((split _).mpr ⟨t,0,by rw [map_zero,add_zero]⟩)
      rw [hx,hz] at hy
      exact unique t (y-z) (by rw [map_sub,← hy,add_sub_cancel_right])
  · intro X V _ _ _ _ U ω rank C dense op factor x
    by_contra! bad
    obtain ⟨z,hz,hr⟩ := dense.exists_mem_open (op (2*g*bound+1)) ⟨x,bad⟩
    obtain ⟨l,hl,r,b,f,form,kill⟩ := factor z hz
    have hle : l ≤ bound := by
      dsimp only [levis] at hl
      dsimp only [bound]
      cases e6 <;> simp at hl ⊢ <;> omega
    let F := b.dualMap.comp (f.comp (LinearMap.inl ℂ (C l) (C r)))
    have contain : LinearMap.range (ω z) ≤ LinearMap.range F := by
      rintro _ ⟨u,rfl⟩
      refine ⟨(b u).1,LinearMap.ext fun v => ?_⟩
      change f ((b u).1,0) (b v) = ω z u v
      have hf : f (b u) = f ((b u).1,0) := by
        have h := map_add f ((b u).1,0) (0,(b u).2)
        rw [kill,add_zero] at h
        rw [← h]
        exact congrArg f (Prod.ext (add_zero _) (zero_add _)).symm
      rw [form, hf]
    have val : rank z ≤ Module.finrank ℂ (C l) :=
      (Submodule.finrank_mono contain).trans (LinearMap.finrank_range_le F)
    have dim : Module.finrank ℂ (C l) = 2*g*l := by
      simp [C,Module.finrank_pi_fintype]
    rw [dim] at val
    exact (Nat.not_succ_le_self _) (hr.trans (val.trans (Nat.mul_le_mul_left _ hle)))
