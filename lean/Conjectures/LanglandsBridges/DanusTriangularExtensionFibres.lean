import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusTriangularExtensionFibres : (by
  classical
  exact
    ∀ (k U V X Y : Type) [Field k] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
      [AddCommGroup Y] [Module k Y] (a : U →ₗ[k] X) (b : V →ₗ[k] Y)
      (c : U → Y), Function.Surjective a → Function.Surjective b →
      let π := fun u : U × V => (a u.1, b u.2 + c u.1)
      ∃ e : (U × V) ≃ ((X × Y) × (LinearMap.ker a × LinearMap.ker b)),
        (∀ u, (e u).1 = π u) ∧
        (∀ z x y, (e.symm (z,(x,y))).1 = (e.symm (z,(0,0))).1 + x.val) ∧
        (∀ z x y, (e.symm (z,(x,y))).2 = (e.symm (z,(x,0))).2 + y.val)) := by
  classical
  intro k U V X Y _ _ _ _ _ _ _ _ _ a b c ha hb
  dsimp only
  let sA : X → U := fun x => Classical.choose (ha x)
  have hsA : ∀ x : X, a (sA x) = x := fun x => Classical.choose_spec (ha x)
  let sB : Y → V := fun y => Classical.choose (hb y)
  have hsB : ∀ y : Y, b (sB y) = y := fun y => Classical.choose_spec (hb y)
  let e : (U × V) ≃ ((X × Y) × (LinearMap.ker a × LinearMap.ker b)) :=
    { toFun := fun u =>
        ((a u.1, b u.2 + c u.1),
         (⟨u.1 - sA (a u.1), by rw [LinearMap.mem_ker, map_sub, hsA, sub_self]⟩,
          ⟨u.2 - sB (b u.2), by rw [LinearMap.mem_ker, map_sub, hsB, sub_self]⟩))
      invFun := fun p =>
        let u1 : U := sA p.1.1 + p.2.1.val
        (u1, sB (p.1.2 - c u1) + p.2.2.val)
      left_inv := fun u => by
        apply Prod.ext
        · change sA (a u.1) + (u.1 - sA (a u.1)) = u.1
          abel
        · have hu1 : sA (a u.1) + (u.1 - sA (a u.1)) = u.1 := by abel
          change sB (b u.2 + c u.1 - c (sA (a u.1) + (u.1 - sA (a u.1)))) + (u.2 - sB (b u.2)) = u.2
          rw [hu1, add_sub_cancel_right]
          abel
      right_inv := fun ⟨⟨x, y⟩, ⟨kx, hkx⟩, ⟨ky, hky⟩⟩ => by
        rw [LinearMap.mem_ker] at hkx hky
        have ha1 : a (sA x + kx) = x := by rw [map_add, hsA, hkx, add_zero]
        have hb1 : b (sB (y - c (sA x + kx)) + ky) = y - c (sA x + kx) := by
          rw [map_add, hsB, hky, add_zero]
        apply Prod.ext
        · apply Prod.ext
          · exact ha1
          · change b (sB (y - c (sA x + kx)) + ky) + c (sA x + kx) = y
            rw [hb1]
            abel
        · apply Prod.ext
          · apply Subtype.ext
            change sA x + kx - sA (a (sA x + kx)) = kx
            rw [ha1]
            abel
          · apply Subtype.ext
            change sB (y - c (sA x + kx)) + ky - sB (b (sB (y - c (sA x + kx)) + ky)) = ky
            rw [hb1]
            abel }
  refine ⟨e, fun _ => rfl, ?_, ?_⟩
  · intro z x y
    change sA z.1 + x.val = (sA z.1 + 0) + x.val
    rw [add_zero]
  · intro z x y
    change sB (z.2 - c (sA z.1 + x.val)) + y.val =
      (sB (z.2 - c (sA z.1 + x.val)) + 0) + y.val
    rw [add_zero]
