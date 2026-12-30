import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Defs

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusSocleCyclicIsomorphism : (by
  classical
  exact
    ∀ (k B V : Type) [Field k] [CommRing B] [Algebra k B] [FiniteDimensional k B]
      [AddCommGroup V] [Module k V] [Module B V] [IsScalarTower k B V]
      [FiniteDimensional k V] (m : Ideal B) (s : B) (v : V),
      IsNilpotent m →
      (∀ x : B, (∀ a ∈ m, a * x = 0) ↔ ∃ c : k, x = c • s) →
      s • v ≠ 0 → Module.finrank k B = Module.finrank k V →
      ∃ e : B ≃ₗ[k] V, ∀ b, e b = b • v) := by
  classical
  intro k B V _ _ _ _ _ _ _ _ _ m s v hn hs hv he
  let f : B →ₗ[k] V :=
    { toFun := fun x => x • v
      map_add' := fun x y => add_smul x y v
      map_smul' := fun a x => smul_assoc a x v }
  have aux (n : ℕ) (x : B) (h : x • v = 0)
      (hnx : ∀ a ∈ m^n, a*x = 0) : x = 0 := by
    induction n generalizing x with
    | zero =>
      simpa using hnx 1 (by simp)
    | succ n ih =>
      have hh (a : B) (ha : a ∈ m) : a*x = 0 := by
        apply ih
        · rw [mul_smul,h,smul_zero]
        · intro b hb
          rw [← mul_assoc]
          exact hnx _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hb ha)
      obtain ⟨c,rfl⟩ := (hs x).mp hh
      rw [smul_assoc] at h
      have hc := (smul_eq_zero.mp h).resolve_right hv
      rw [hc,zero_smul]
  obtain ⟨n,hm⟩ := hn
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    refine aux n _ ?_ ?_
    · rw [sub_smul]
      exact sub_eq_zero.mpr h
    · intro a ha
      rw [hm] at ha
      have h0 : a = 0 := ha
      rw [h0,zero_mul]
  exact ⟨LinearEquiv.ofBijective f ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩,fun _ => rfl⟩
