import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Nilpotent.Basic

theorem Conjectures.LanglandsBridges.NilpotentSupportHigherTorVanishing : (by
  classical
  exact
    ∀ (k I Φ : Type*) [Field k] [Fintype I]
      (P : I → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
      (n : ℕ → I → ℕ) (a : ∀ i, Module.End k (P i)),
      let term := fun j i => Fin (n j i) → P i
      let act := fun j i (x : term j i) (b : Fin (n j i)) => a i (x b)
      ∀ (d : ∀ j i, term (j+1) i →ₗ[k] term j i)
        (T : ℕ → I → Type*) [∀ j i, AddCommGroup (T j i)] [∀ j i, Module k (T j i)]
        (b : ∀ j i, Module.End k (T j i)) (ss : ℕ → I → Set Φ)
        (reg : Set Φ)
        (π : ∀ j i, ↥(LinearMap.ker (d j i)) →ₗ[k] T j i)
        (Total : ℕ → Type*) [∀ j, AddCommGroup (Total j)] [∀ j, Module k (Total j)],
        (∀ i, ∃ m : ℕ, (a i - 1) ^ m = 0) →
        (∀ j i x, d j i (d (j+1) i x) = 0) →
        (∀ j i x, d j i (act (j+1) i x) = act j i (d j i x)) →
        (∀ j i, Function.Surjective (π j i) ∧
          (∀ x : ↥(LinearMap.ker (d j i)), (π j i x = 0 ↔
            x.val ∈ LinearMap.range (d (j+1) i))) ∧
          (∀ x y : ↥(LinearMap.ker (d j i)),
            (y.val = act (j+1) i x.val → π j i y = b j i (π j i x)))) →
        (∀ j i, Disjoint (ss j i) reg) →
        (∀ j i, (Function.Bijective (b j i) → Nontrivial (T j i) →
          (ss j i ∩ reg).Nonempty)) →
        (∀ j, Nonempty (Total j ≃ₗ[k] (∀ i, T j i))) →
        (∀ i m, ((a i - 1) ^ (m : ℕ) = 0 →
          ∀ j, (b j i - 1) ^ m = 0 ∧ Function.Bijective (b j i))) ∧
        (∀ j i, LinearMap.range (d (j+1) i) = LinearMap.ker (d j i) ∧
          Subsingleton (T j i)) ∧
        (∀ j, Subsingleton (Total j))) := by
  classical
  intro k I Φ _ _ P _ _ n a term act d T _ _ b ss reg π Total _ _ nil d2 da epi dis meet tot
  have pass (i : I) (m : ℕ) (hm : (a i - 1)^m = 0) (j : ℕ) :
      (b j i - 1)^m = 0 ∧ Function.Bijective (b j i) := by
    have lift (r : ℕ) (x : ↥(LinearMap.ker (d j i))) :
        ∃ y : ↥(LinearMap.ker (d j i)),
          (∀ l, y.val l = ((a i - 1)^r) (x.val l)) ∧
          π j i y = ((b j i - 1)^r) (π j i x) := by
      induction r with
      | zero => exact ⟨x, by simp, by simp⟩
      | succ r ih =>
        obtain ⟨y, hy, hy'⟩ := ih
        let z : ↥(LinearMap.ker (d j i)) := ⟨act (j+1) i y.val, by
          rw [LinearMap.mem_ker, da, LinearMap.mem_ker.mp y.property]
          funext l
          exact map_zero (a i)⟩
        refine ⟨z - y, ?_, ?_⟩
        · intro l
          rw [pow_succ', Module.End.mul_apply, ← hy]
          rfl
        · rw [map_sub, (epi j i).2.2 y z rfl, pow_succ', Module.End.mul_apply, ← hy']
          rfl
    have hn : (b j i - 1)^m = 0 := by
      apply LinearMap.ext
      intro t
      obtain ⟨x, rfl⟩ := (epi j i).1 t
      obtain ⟨y, hy, heq⟩ := lift m x
      have yz : y = 0 := Subtype.ext (funext fun l => by rw [hy, hm]; rfl)
      rw [← heq, yz, map_zero, LinearMap.zero_apply]
    have hu : IsNilpotent (b j i - 1) := ⟨m, hn⟩
    exact ⟨hn, (Module.End.isUnit_iff _).mp (by simpa using hu.isUnit_add_one)⟩
  have zero (j : ℕ) (i : I) : Subsingleton (T j i) := by
    by_contra! h
    obtain ⟨m, hm⟩ := nil i
    obtain ⟨u, hu, hv⟩ := meet j i (pass i m hm j).2 h
    exact Set.disjoint_left.mp (dis j i) hu hv
  refine ⟨pass, fun j i => ⟨le_antisymm ?_ ?_, zero j i⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (d2 j i x)
  · intro x hx
    exact ((epi j i).2.1 ⟨x, hx⟩).mp ((zero j i).elim _ _)
  · intro j
    obtain ⟨e⟩ := tot j
    exact ⟨fun x y => e.injective (funext fun i => (zero j i).elim _ _)⟩
