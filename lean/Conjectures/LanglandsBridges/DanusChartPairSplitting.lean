import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fin.VecNotation

theorem Conjectures.LanglandsBridges.DanusChartPairSplitting : (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (f g : Module.Dual k V), LinearIndependent k ![f, g] →
    ∃ e : {x : V // f x = 1} ≃ k × ↥(LinearMap.ker f ⊓ LinearMap.ker g : Submodule k V),
      ∀ x, (e x).1 = g x.val) := by
  classical
  intro k V _ _ _ f g h
  have hg : g ≠ 0 := (linearIndependent_fin2.mp h).1
  have no (a : k) : a • g ≠ f := (linearIndependent_fin2.mp h).2 a
  obtain ⟨v,hv⟩ : ∃ v, g v ≠ 0 := by
    by_contra! nh
    exact hg (LinearMap.ext nh)
  let b := (g v)⁻¹ • v
  have gb : g b = 1 := by simp [b,hv]
  obtain ⟨u,gu,fu⟩ : ∃ u, g u = 0 ∧ f u ≠ 0 := by
    by_contra! hn
    apply no (f b)
    apply LinearMap.ext
    intro x
    have hh := hn (x - g x • b) (by simp [gb])
    simpa [mul_comm] using (sub_eq_zero.mp (by simpa using hh : f x - g x * f b = 0)).symm
  let a := (f u)⁻¹ • u
  have fa : f a = 1 := by simp [a,fu]
  have ga : g a = 0 := by simp [a,gu]
  let p := fun t : k => a + t • (b - f b • a)
  have fp (t) : f (p t) = 1 := by simp [p,fa]
  have gp (t) : g (p t) = t := by simp [p,ga,gb]
  let A := LinearMap.ker f ⊓ LinearMap.ker g
  let e : {x : V // f x = 1} ≃ k × A :=
    { toFun := fun x => (g x.val, ⟨x.val - p (g x.val),by
        exact ⟨LinearMap.mem_ker.mpr (by simp [x.property,fp]),
          LinearMap.mem_ker.mpr (by simp [gp])⟩⟩)
      invFun := fun z => ⟨z.2.val + p z.1,by simp [fp,LinearMap.mem_ker.mp z.2.property.1]⟩
      left_inv := by intro x; apply Subtype.ext; exact sub_add_cancel _ _
      right_inv := by
        rintro ⟨t,⟨x,hx⟩⟩
        have hgt : g (x + p t) = t := by rw [map_add,LinearMap.mem_ker.mp hx.2,gp,zero_add]
        refine Prod.ext hgt (Subtype.ext ?_)
        change x + p t - p (g (x + p t)) = x
        rw [hgt,add_sub_cancel_right] }
  exact ⟨e,fun _ => rfl⟩
