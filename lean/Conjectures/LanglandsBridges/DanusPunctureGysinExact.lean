import Mathlib

theorem Conjectures.LanglandsBridges.DanusPunctureGysinExact : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (g : Module.End k V) (i : V →ₗ[k] W) (r : W →ₗ[k] V),
      IsNilpotent g → LinearMap.range r = LinearMap.ker g →
      LinearMap.range g = LinearMap.ker i → LinearMap.range i = LinearMap.ker r →
      LinearMap.range (i.comp r) = LinearMap.ker (i.comp r) →
      g = 0 ∧ Function.Surjective r ∧ LinearMap.ker r = LinearMap.range (i.comp r)) := by
  intro k V W _ _ _ _ _ g i r hn hr hg hi he
  have kill (x : V) (hx : x ∈ LinearMap.range g) (h : g x = 0) : x = 0 := by
    obtain ⟨w,rfl⟩ := show x ∈ LinearMap.range r by rw [hr]; exact h
    have hw : w ∈ LinearMap.ker (i.comp r) := by
      rw [hg] at hx
      exact hx
    rw [← he] at hw
    obtain ⟨z,rfl⟩ := hw
    apply LinearMap.mem_ker.mp
    rw [← hi]
    exact ⟨r z,rfl⟩
  have z : g = 0 := by
    obtain ⟨n,hn⟩ := hn
    apply LinearMap.ext
    intro x
    change g x = 0
    have h : (g^n) (g x) = 0 := by rw [hn]; rfl
    clear hn
    induction n with
    | zero => exact h
    | succ n ih =>
      apply ih
      apply kill
      · exact ⟨(g^n) x, DFunLike.congr_fun (show g.comp (g^n) = (g^n).comp g by
          change g * g^n = g^n * g
          rw [← pow_succ', pow_succ]) x⟩
      · rw [pow_succ'] at h
        exact h
  have ht : LinearMap.range r = ⊤ := by rw [hr,z,LinearMap.ker_zero]
  exact ⟨z, LinearMap.range_eq_top.mp ht, by rw [LinearMap.range_comp,ht,Submodule.map_top,hi]⟩
