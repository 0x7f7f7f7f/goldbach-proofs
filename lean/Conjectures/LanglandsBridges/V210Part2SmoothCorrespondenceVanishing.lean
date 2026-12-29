import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.Tactic.Abel
open CategoryTheory
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.V210Part2SmoothCorrespondenceVanishing : (by
  classical
  exact
    ∀ (k : Type) [Field k]
      (C D F U E : Type 1)
      [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D]
      [CategoryTheory.Category.{0} F] [CategoryTheory.Category.{0} U]
      [CategoryTheory.Category.{0} E]
      (j : CategoryTheory.Functor C D)
      [CategoryTheory.Functor.Full j] [CategoryTheory.Functor.Faithful j]
      (cut : CategoryTheory.Functor C F) (inc : CategoryTheory.Functor U F)
      (van : CategoryTheory.Functor F E)
      (A B : C) (Z : E),
      let zero := fun X : E => CategoryTheory.Limits.IsZero X
      let smoothCut := fun {T W : Type} (e : T → W) (d : T → k) =>
        Function.Surjective (fun v => (e v, d v)) →
          ∃ M : U, Nonempty (CategoryTheory.Iso (cut.obj B) (inc.obj M))
      (∀ M, zero (van.obj (inc.obj M))) →
      Nonempty (CategoryTheory.Iso (j.obj A) (j.obj B)) →
      Nonempty (CategoryTheory.Iso Z (van.obj (cut.obj A))) →
      (∀ (T W : Type) [AddCommGroup T] [Module k T] [AddCommGroup W] [Module k W]
        (e : T →ₗ[k] W) (d : T →ₗ[k] k),
        Function.Surjective e → (∃ v, e v = 0 ∧ d v ≠ 0) →
        smoothCut e d → zero Z) ∧
      (∀ (I V : Type) [Fintype I] [AddCommGroup V] [Module k V]
        (z y : I → k) (c : V →ₗ[k] k) (dz : I → V →ₗ[k] k),
        let e := fun v : V × (I → k) × (I → k) => (v.1, v.2.2)
        let d := fun v : V × (I → k) × (I → k) =>
          c v.1 + ∑ i, (dz i v.1 * y i + z i * v.2.1 i)
        (∃ i, z i ≠ 0) → smoothCut e d → zero Z) ∧
      ∀ (V : Type) [AddCommGroup V] [Module k V]
        (v : V) (df : V →ₗ[k] k),
        let e := fun w : k × V => w.2
        let d := fun w : k × V => df (w.1 • v + w.2)
        df v ≠ 0 → smoothCut e d → zero Z) := by
  classical
  intro k _ C D F U E _ _ _ _ _ j _ _ cut inc van A B Z zero smoothCut hzero hAB hZ
  obtain ⟨eAB⟩ := hAB
  obtain ⟨eZ⟩ := hZ
  have vanish (hm : ∃ M : U, Nonempty (cut.obj B ≅ inc.obj M)) : zero Z := by
    obtain ⟨M,⟨hM⟩⟩ := hm
    exact CategoryTheory.Limits.IsZero.of_iso (hzero M)
      (eZ ≪≫ van.mapIso (cut.mapIso (j.preimageIso eAB) ≪≫ hM))
  refine ⟨?_,?_,?_⟩
  · intro T W _ _ _ _ e d he hδ hcut
    apply vanish
    apply hcut
    rintro ⟨y,z⟩
    obtain ⟨w,hw⟩ := he y
    obtain ⟨v,hv,hd⟩ := hδ
    refine ⟨w + ((z - d w) / d v) • v,?_⟩
    apply Prod.ext
    · change e _ = y
      rw [map_add,map_smul,hv,smul_zero,add_zero,hw]
    · change d _ = z
      rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hd]
      abel
  · intro I V _ _ _ z y c dz e d hz hcut
    obtain ⟨i,hi⟩ := hz
    apply vanish
    apply hcut
    rintro ⟨⟨v,b⟩,t⟩
    let x := (t - (c v + ∑ j, dz j v * y j)) / z i
    let u : I → k := fun j => if j = i then x else 0
    refine ⟨(v,u,b),Prod.ext rfl ?_⟩
    have hsum : (∑ j, z j * u j) = t - (c v + ∑ j, dz j v * y j) := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp only [u,if_true,x,mul_div_cancel₀ _ hi]
      · intro j _ hj
        simp [u,hj]
    change c v + ∑ j, (dz j v * y j + z j * u j) = t
    rw [Finset.sum_add_distrib,hsum]
    abel
  · intro V _ _ v df e d hv hcut
    apply vanish
    apply hcut
    rintro ⟨y,z⟩
    refine ⟨((z - df y) / df v,y),Prod.ext rfl ?_⟩
    change df (((z - df y) / df v) • v + y) = z
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_add_cancel]
