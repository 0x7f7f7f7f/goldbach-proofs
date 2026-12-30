import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusIntermediateQuadricAction : (by
  classical
  exact
    ∀ (k : Type) [Field k],
      let U := Fin 6 → k
      let V := k × k × U × U
      let Q := fun v : V => v.1 * v.2.1 + ∑ i, v.2.2.1 i * v.2.2.2 i
      let o : V := (0,1,0,0)
      ∀ x : V, x.2.1 = 1 → Q x = 0 →
        ∃ g : V ≃ₗ[k] V, g o = x ∧ (∀ v, Q (g v) = Q v) ∧
          (∀ v, (g v).2.1 = v.2.1) ∧
          ∀ v, (g v).2.2 = v.2.2 + v.2.1 • x.2.2) := by
  classical
  intro k _ U V Q o x hx hz
  dsimp only [V,U] at x
  let B : (k × k × (Fin 6 → k) × (Fin 6 → k)) → k := fun v => ∑ i, (v.2.2.1 i * x.2.2.2 i + x.2.2.1 i * v.2.2.2 i)
  let g : (k × k × (Fin 6 → k) × (Fin 6 → k)) →ₗ[k] (k × k × (Fin 6 → k) × (Fin 6 → k)) :=
    { toFun := fun v => (v.1+v.2.1*x.1-B v,v.2.1,v.2.2+v.2.1 • x.2.2)
      map_add' := by
        intro a b
        have ba : B (a+b) = B a + B b := by
          unfold B
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
          ring
        simp [ba,add_smul,add_mul]
        <;> abel <;> simp
      map_smul' := by
        intro r a
        have bs : B (r • a) = r * B a := by
          unfold B
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro i _
          simp
          <;> ring
        simp [bs,mul_smul,smul_add]
        <;> ring }
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨a,b,u,v⟩ e
    have t : b = 0 := congrArg (fun y => y.2.1) e
    subst b
    have z : (u,v) = (0 : (Fin 6 → k) × (Fin 6 → k)) := by simpa [g] using congrArg (fun y => y.2.2) e
    have u0 : u = 0 := congrArg Prod.fst z
    have v0 : v = 0 := congrArg Prod.snd z
    subst u v
    simpa [g,B] using e
  let e := LinearEquiv.ofBijective g ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  refine ⟨e,?_,?_,fun v => rfl,fun v => rfl⟩
  · change g o = x
    apply Prod.ext
    · simp [g,B,o,U,V]
    apply Prod.ext
    · exact hx.symm
    · change ((0,0) : (Fin 6 → k) × (Fin 6 → k)) + (1:k) • x.2.2 = _
      rw [one_smul];exact zero_add _
  · intro v
    dsimp only [V,U] at v
    change Q (g v) = Q v
    have h : x.1 = -(∑ i, x.2.2.1 i * x.2.2.2 i) := by
      dsimp [Q] at hz
      rw [hx,mul_one] at hz
      exact eq_neg_of_add_eq_zero_left hz
    simp only [Q,g,U,V,LinearMap.coe_mk,AddHom.coe_mk,B,h,Prod.smul_fst,Prod.smul_snd,
      Prod.fst_add,Prod.snd_add]
    have e1 (i : Fin 6) : (v.2.2.1 + v.2.1 • x.2.2.1) i * (v.2.2.2 + v.2.1 • x.2.2.2) i =
        v.2.2.1 i * v.2.2.2 i + v.2.1 * (v.2.2.1 i * x.2.2.2 i + x.2.2.1 i * v.2.2.2 i) +
        v.2.1^2 * (x.2.2.1 i * x.2.2.2 i) := by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    simp only [e1,sum_add_distrib,←mul_sum]
    ring
