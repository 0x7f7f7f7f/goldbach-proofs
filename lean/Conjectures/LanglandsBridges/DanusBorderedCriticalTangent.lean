import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusBorderedCriticalTangent : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (H : V →ₗ[k] Module.Dual k V) (h : Module.Dual k V) (w : V),
      (∀ x y, H x y = H y x) → H w = 0 → h w = 1 →
      let B : (V × k) →ₗ[k] (Module.Dual k V × k) :=
        { toFun := fun x => (H x.1 + x.2 • h, h x.1)
          map_add' := by intros; simp [add_smul]; abel
          map_smul' := by intros; simp [mul_smul] }
      (∀ x t, (B (x,t) = 0 ↔ (t = 0 ∧ H x = 0 ∧ h x = 0))) ∧
        Module.finrank k (LinearMap.range B) = Module.finrank k (LinearMap.range H) + 2) := by
  classical
  intro k V _ _ _ _ H h w sym hw he B
  have ker (x : V) (t : k) : B (x,t) = 0 ↔ t = 0 ∧ H x = 0 ∧ h x = 0 := by
    change (H x + t • h, h x) = ((0 : Module.Dual k V), (0:k)) ↔ _
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨a,b⟩
      have e := DFunLike.congr_fun a w
      have ht : t = 0 := by simpa [sym x w,hw,he] using e
      exact ⟨ht,by simpa [ht] using a,b⟩
    · rintro ⟨rfl,a,b⟩
      simp [a,b]
  refine ⟨ker,?_⟩
  let F : (V × k) →ₗ[k] (LinearMap.range H × k × k) :=
    { toFun := fun x => (H.rangeRestrict x.1,x.2,h x.1)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have eq : LinearMap.ker B = LinearMap.ker F := by
    ext ⟨x,t⟩
    rw [LinearMap.mem_ker, LinearMap.mem_ker,ker]
    change _ ↔ (H.rangeRestrict x,t,h x) = (0,0,0)
    simp only [Prod.mk.injEq, Subtype.ext_iff,Submodule.coe_zero]
    exact and_left_comm
  have sur : Function.Surjective F := by
    rintro ⟨⟨_,x,rfl⟩,t,c⟩
    refine ⟨(x+(c-h x) • w,t),?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change H (x+(c-h x) • w) = H x
      simp [hw]
    · apply Prod.ext
      · rfl
      · change h (x+(c-h x) • w) = c
        simp [he]
  have a := B.finrank_range_add_finrank_ker
  have b := LinearMap.finrank_range_add_finrank_ker (K := k) (V := V × k) (V₂ := (↥(LinearMap.range H) × k × k)) F
  rw [eq, ← b] at a
  have E := Nat.add_right_cancel a
  letI : Module.Free k (LinearMap.range H) := Module.Free.of_divisionRing (K := k) (V := ↥(LinearMap.range H))
  rw [E,LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,Module.finrank_prod,
    Module.finrank_self]
