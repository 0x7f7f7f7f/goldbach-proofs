import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sets

theorem Conjectures.LanglandsBridges.DanusMarkedOrderingTrace : (by
  classical
  exact
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [AddCommMonoid V]
      (o : I) (f : Equiv.Perm I → V),
      (∑ σ, f σ) = ∑ i : I, ∑ τ : {τ : Equiv.Perm I // τ o = o}, f ((Equiv.swap o i) * τ.val)) := by
  intro I V _ _ _ o f
  let S := {τ : Equiv.Perm I // τ o = o}
  let φ : I × S → Equiv.Perm I := fun x => Equiv.swap o x.1 * x.2.val
  have hφ (x : I × S) : φ x o = x.1 := by
    change (Equiv.swap o x.1 * x.2.val) o = x.1
    rw [Equiv.Perm.mul_apply, x.2.property, Equiv.swap_apply_left]
  have hi : Function.Injective φ := by
    rintro ⟨i, τ⟩ ⟨j, υ⟩ h
    have hij : i=j := (hφ (i,τ)).symm.trans ((congrFun (congrArg Equiv.toFun h) o).trans (hφ (j,υ)))
    subst j
    have ht : τ.val=υ.val := mul_left_cancel h
    exact congrArg (fun t => (i,t)) (Subtype.ext ht)
  have hs : Function.Surjective φ := by
    intro σ
    let τ : S := ⟨Equiv.swap o (σ o) * σ, by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]⟩
    refine ⟨(σ o,τ), ?_⟩
    exact Equiv.swap_mul_self_mul o (σ o) σ
  calc
    (∑ σ, f σ) = ∑ x : I × S, f (φ x) :=
      (Fintype.sum_bijective φ ⟨hi,hs⟩ (fun x => f (φ x)) f (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

