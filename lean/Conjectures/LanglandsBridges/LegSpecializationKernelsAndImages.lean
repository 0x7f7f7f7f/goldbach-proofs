import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Choose

private theorem legBlock {k : Type} [Field k] {m : ℕ} (n : Fin m → ℕ)
    (L : ∀ j, Matrix (Fin (n j)) (Fin (n j)) k)
    (h : ∀ j, Function.Bijective (L j).mulVec) :
    Function.Bijective (fun v : (∀ j, Fin (n j)) → k =>
      fun x : ∀ j, Fin (n j) =>
        ∑ y : (∀ j, Fin (n j)), (∏ j, L j (x j) (y j)) * v y) := by
  classical
  choose R hR using fun j => Matrix.mulVec_surjective_iff_exists_right_inverse.mp (h j).2
  let I := ∀ j, Fin (n j)
  let A : Matrix I I k := Matrix.of fun x y => ∏ j, L j (x j) (y j)
  let B : Matrix I I k := Matrix.of fun x y => ∏ j, R j (x j) (y j)
  have hAB : A * B = 1 := by
    apply Matrix.ext
    intro x y
    calc
      _ = ∏ j, (L j * R j) (x j) (y j) := by
        simp only [Matrix.mul_apply, A, B, Matrix.of_apply]
        rw [Fintype.prod_sum (fun (j : Fin m) (z : Fin (n j)) => L j (x j) z * R j z (y j))]
        simp only [Finset.prod_mul_distrib, I]
      _ = _ := by
        simp only [hR, Matrix.one_apply, Fintype.prod_boole]
        by_cases h : x = y
        · subst y
          simp
        · rw [ite_eq_right h, ite_eq_right (fun hxy => h (funext hxy))]
  have hu : IsUnit A := isUnit_iff_exists_inv.mpr ⟨B, hAB⟩
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

set_option maxHeartbeats 800000 in
theorem Conjectures.LanglandsBridges.LegSpecializationKernelsAndImages : (by
  classical
  exact
    ∀ (k : Type) [Field k] (m : ℕ),
      let V := fun n : ℕ => Fin n → k
      let St := Σ d : Bool → ℕ, V (d false) →ₗ[k] V (d true)
      let C := ℤ → St
      let H := fun (A : C) (i : ℤ) (b : Bool) => V ((A i).1 b)
      let sp := fun (A : C) (i : ℤ) => (A i).2
      let ext := fun (A : C) =>
        ∀ i : ℤ, ∃ (r : ℕ) (n : Fin r → Fin m → ℕ)
          (L : ∀ t j, Matrix (Fin (n t j)) (Fin (n t j)) k)
          (e : ∀ b, H A i b ≃ₗ[k] ((Σ t : Fin r, ∀ j, Fin (n t j)) → k)),
          (∀ t j, Function.Bijective (L t j).mulVec) ∧
          ∀ v t (x : ∀ j, Fin (n t j)),
            e true (sp A i v) ⟨t,x⟩ =
              ∑ y : (∀ j, Fin (n t j)),
                (∏ j, L t j (x j) (y j)) * e false v ⟨t,y⟩
      let tri := fun (A B D : C) =>
        ∃ (f : ∀ i b, H A i b →ₗ[k] H B i b)
          (g : ∀ i b, H B i b →ₗ[k] H D i b)
          (δ : ∀ i b, H D i b →ₗ[k] H A (i+1) b),
          (∀ i b, LinearMap.range (f i b) = LinearMap.ker (g i b) ∧
            LinearMap.range (g i b) = LinearMap.ker (δ i b) ∧
            LinearMap.range (δ i b) = LinearMap.ker (f (i+1) b)) ∧
          (∀ i, (sp B i).comp (f i false) = (f i true).comp (sp A i) ∧
            (sp D i).comp (g i false) = (g i true).comp (sp B i) ∧
            (sp A (i+1)).comp (δ i false) = (δ i true).comp (sp D i))
      let build : ℕ → C → Prop :=
        Nat.rec (motive := fun _ => C → Prop) ext
          (fun _ prev B => prev B ∨ ∃ A D, prev A ∧ prev D ∧ tri A B D)
      ∀ (A : C) (a : ℕ), build a A →
        (∀ i, Function.Bijective (sp A i)) ∧
        ∀ (B : C) (b : ℕ), build b B →
          ∀ i (f : ∀ u, H A i u →ₗ[k] H B i u),
            (sp B i).comp (f false) = (f true).comp (sp A i) →
            Set.BijOn (sp A i) (LinearMap.ker (f false) : Set _)
              (LinearMap.ker (f true) : Set _) ∧
            Set.BijOn (sp B i) (LinearMap.range (f false) : Set _)
              (LinearMap.range (f true) : Set _)) := by
  classical
  intro k _ m V St C H sp ext tri build
  have all (a : ℕ) (A : C) (hA : build a A) (i : ℤ) : Function.Bijective (sp A i) := by
    induction a generalizing A i with
    | zero =>
      change ext A at hA
      obtain ⟨r, n, L, e, hL, he⟩ := hA i
      have hb (t : Fin r) := legBlock (n t) (L t) (hL t)
      constructor
      · intro v w hw
        apply (e false).injective
        funext z
        obtain ⟨t, x⟩ := z
        have h1 : (fun y => e false v ⟨t,y⟩) = (fun y => e false w ⟨t,y⟩) := by
          apply (hb t).1
          funext y
          exact (he v t y).symm.trans ((congrArg (fun u => e true u ⟨t,y⟩) hw).trans (he w t y))
        exact congrFun h1 x
      · intro w
        choose u hu using fun t => (hb t).2 (fun x => e true w ⟨t,x⟩)
        let v : (Σ t : Fin r, ∀ j, Fin (n t j)) → k := fun z => u z.1 z.2
        refine ⟨(e false).symm v, (e true).injective ?_⟩
        funext z
        obtain ⟨t, x⟩ := z
        rw [he, LinearEquiv.apply_symm_apply]
        exact congrFun (hu t) x
    | succ a ih =>
      change build a A ∨ ∃ B D, build a B ∧ build a D ∧ tri B A D at hA
      rcases hA with hA | ⟨B, D, hB, hD, f, g, δ, hex, hcomm⟩
      · exact ih A hA i
      obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by omega⟩
      let l := j + 1
      exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (δ j false) (f l false) (g l false) (δ l false)
        (δ j true) (f l true) (g l true) (δ l true)
        (sp D j) (sp B l) (sp A l) (sp D l) (sp B (l+1))
        (hcomm j).2.2.symm (hcomm l).1.symm (hcomm l).2.1.symm (hcomm l).2.2.symm
        (LinearMap.exact_iff.mpr (hex j false).2.2.symm)
        (LinearMap.exact_iff.mpr (hex l false).1.symm)
        (LinearMap.exact_iff.mpr (hex l false).2.1.symm)
        (LinearMap.exact_iff.mpr (hex j true).2.2.symm)
        (LinearMap.exact_iff.mpr (hex l true).1.symm)
        (LinearMap.exact_iff.mpr (hex l true).2.1.symm)
        (ih D hD j).2 (ih B hB l) (ih D hD l) (ih B hB (l+1)).1
  intro A a ha
  refine ⟨all a A ha, ?_⟩
  intro B b hb i f comm
  have hA := all a A ha i
  have hB := all b B hb i
  have eq (x : H A i false) : sp B i (f false x) = f true (sp A i x) :=
    DFunLike.congr_fun comm x
  constructor
  · refine ⟨?_, hA.1.injOn, ?_⟩
    · intro x hx
      change f false x = 0 at hx
      change f true (sp A i x) = 0
      rw [← eq, hx, map_zero]
    · intro y hy
      obtain ⟨x, rfl⟩ := hA.2 y
      refine ⟨x, ?_, rfl⟩
      change f false x = 0
      apply hB.1
      rw [eq, map_zero]
      exact hy
  · refine ⟨?_, hB.1.injOn, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨sp A i x, (eq x).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := hA.2 y
      exact ⟨f false x, ⟨x, rfl⟩, eq x⟩
