import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace PencilRoot
abbrev R := Fin 8 → ℤ
def D (a b : R) := (∑ i, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
  a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
def e (i j : Fin 8) : ℤ := if i = j then 1 else 0
def pair (u v : R) := D u v + D v u
def θ : R := ![6,3,4,2,5,4,3,2]
def κ := θ + (θ - e 7)
def b := -(e 7)
def a₀ := e 6
def a₁ := e 6 + e 7
theorem grading (u : R) : pair κ u = u 6 := by
  rw [show κ = ![12,6,8,4,10,8,6,3] by decide]
  simp [pair, D, Fin.sum_univ_succ]
  ring

theorem doubleStep (u : R) : D (u-b-b) (u-b-b) =
    2 * D (u-b) (u-b) - D u u + 2 := by
  simp [D, b, e, Fin.sum_univ_succ]
  ring

abbrev G (C : Type) := (Fin 8 → C) × (R → C)
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]
def tor (x : G C) : C := ∑ j : Fin 8, pair b (e j) • x.1 j
def X (t : k) (x : G C) : G C :=
  (fun i => x.1 i - t • (b i • x.2 (-b)),
   fun u => if D u u = 1 then x.2 u +
    (if u = b then (t^2) • x.2 (-b) - t • tor x else 0) +
    (if D (u-b) (u-b) = 1 then
      (if D b (u-b) % 2 = 0 then t else -t) • x.2 (u-b) else 0)
     else x.2 u)
theorem torX (t : k) (x : G C) :
    tor (X (-t) x) = tor x + (t • x.2 (-b) + t • x.2 (-b)) := by
  change (∑ j : Fin 8, pair b (e j) • (x.1 j - (-t) • (b j • x.2 (-b)))) = _
  simp only [neg_smul, sub_neg_eq_add, smul_add, Finset.sum_add_distrib, tor]
  congr 1
  rw [Finset.sum_eq_single_of_mem (7 : Fin 8) (Finset.mem_univ _)]
  · rw [show pair b (e 7) = -2 by decide, show b 7 = -1 by decide]
    simp [neg_smul, two_zsmul]
  · intro j _ hj
    simp [b, e, Ne.symm hj]

theorem still (t : k) (x : G C) (u : R) (ne : u ≠ b) (no : D (u-b) (u-b) ≠ 1) :
    (X t x).2 u = x.2 u := by
  simp [X, ne, no]

theorem minusB (t : k) (x : G C) : (X t x).2 (-b) = x.2 (-b) :=
  still t x _ (by decide) (by decide)
theorem atB (t : k) (x : G C) : (X t x).2 b =
    x.2 b + (t^2 • x.2 (-b) - t • tor x) := by
  simp only [X, show D b b = 1 by decide, show D (b-b) (b-b) ≠ 1 by decide,
    ite_false, ite_true, add_zero]

theorem step (t : k) (x : G C) (u : R) (hu : D u u = 1)
    (hn : u ≠ b) (hw : D (u-b) (u-b) = 1) :
    (X t x).2 u = x.2 u + (if D b (u-b) % 2 = 0 then t else -t) • x.2 (u-b) := by
  simp [X, hu, hn, hw]

theorem undo (t : k) (x : G C) : X t (X (-t) x) = x := by
  apply Prod.ext
  · funext i
    change (x.1 i - (-t) • (b i • x.2 (-b))) - t • (b i • (X (-t) x).2 (-b)) = x.1 i
    rw [minusB, neg_smul, sub_neg_eq_add, add_sub_cancel_right]
  · funext u
    by_cases hu : D u u = 1
    · by_cases hn : u = b
      · subst u
        rw [atB, atB, minusB, torX, neg_sq, neg_smul, smul_add, smul_add, pow_two, mul_smul]
        abel
      by_cases hw : D (u-b) (u-b) = 1
      · have ne : u-b ≠ b := by
          intro eq
          have ee : u = b+b := sub_eq_iff_eq_add.mp eq
          rw [ee] at hu
          exact (show D (b+b) (b+b) ≠ 1 by decide) hu
        have no : D (u-b-b) (u-b-b) ≠ 1 := by
          have := doubleStep u
          omega
        rw [step t _ u hu hn hw, step (-t) _ u hu hn hw, still _ _ _ ne no]
        split <;> simp [neg_smul]
      · rw [still _ _ _ hn hw, still _ _ _ hn hw]
    · simp [X, hu]

theorem atFirst (t : k) (x : G C) : (X t x).2 a₁ = x.2 a₁ :=
  still t x _ (by decide) (by decide)
theorem atSecond (t : k) (x : G C) : (X t x).2 a₀ = x.2 a₀ - t • x.2 a₁ := by
  rw [step t x a₀ (by decide) (by decide) (by decide),
    ite_eq_right (show D b (a₀-b) % 2 ≠ 0 by decide), neg_smul, ← sub_eq_add_neg,
    show a₀-b = a₁ by decide]

end PencilRoot

open PencilRoot
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.RegularPencilSimpleTangent : (by
  classical
  exact
    ∀ (k C : Type) [Field k] [CharP k 3] [AddCommGroup C] [Module k C]
      (n : ℕ) (a : Fin n → k) (U V : Submodule k C)
      (tr : C →ₗ[k] k) (ev : Fin n → C →ₗ[k] k),
      LinearMap.ker tr = U ⊔ V → Function.Surjective tr →
      let rel := Submodule.span k {x : C × C |
        (x.1 ∈ U ∧ x.2 ∈ U) ∨ (x.1 ∈ V ∧ x.2 ∈ V ∧
          ∀ j, ev j x.1 = a j * ev j x.2)}
      let Λ := Fin 8 → ℤ
      let D := fun a b : Fin 8 → ℤ =>
        (∑ i : Fin 8, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 -
          a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let e := fun (i j : Fin 8) => if i = j then (1 : ℤ) else 0
      let pair := fun u v : Λ => D u v + D v u
      let θ : Λ := ![6,3,4,2,5,4,3,2]
      let κ := θ + (θ - e 7)
      let b := -(e 7)
      let G := (Fin 8 → C) × (Λ → C)
      let X := fun (t : k) (x : G) =>
        let h := ∑ j : Fin 8, pair b (e j) • x.1 j
        (((fun i => x.1 i - t • (b i • x.2 (-b))),
          fun u => if D u u = 1 then x.2 u +
            (if u = b then (t^2) • x.2 (-b) - t • h else 0) +
            (if D (u-b) (u-b) = 1 then
              (if D b (u-b) % 2 = 0 then t else -t) • x.2 (u-b) else 0)
            else x.2 u) : G)
      let cl := fun x : G => rel.mkQ (x.2 (e 6 + e 7), x.2 (e 6))
      let O := PowerSeries k
      ∀ t : k,
        (∀ u : Λ, pair κ u = u 6) ∧
        (∀ x : G, X t (X (-t) x) = x) ∧
        ∃ L : ((C × C) ⧸ rel) →ₗ[k] k,
          Function.Surjective L ∧
          (∀ x y : C, L (rel.mkQ (x,y)) = tr (t • x + y)) ∧
          (∀ x : G, (∀ u : Λ, pair κ u = 1 → x.2 u = 0) → L (cl x) = 0) ∧
          ∀ (old pos aux : G),
            (∀ u : Λ, u 7 ≤ 0 → pos.2 u = 0) →
            (∀ u : Λ, pair κ u ≠ 0 → aux.2 u = 0) →
            let image := X t (pos + old) + aux
            ∀ (p q : ℕ) (s l v : Fin p → O) (m r : Fin q → O)
              (z h y f : O), PowerSeries.coeff 1 f = tr (old.2 (e 6)) →
              (∀ i, PowerSeries.coeff 0 (s i) = 0 ∧ PowerSeries.coeff 0 (l i) = 0) →
              (∀ i, PowerSeries.coeff 0 (m i) = 0 ∧ PowerSeries.coeff 0 (r i) = 0) →
              PowerSeries.coeff 0 z = 0 → PowerSeries.coeff 0 h = 0 →
              PowerSeries.coeff 1 (f + (∑ i, m i * r i) + (∑ i, l i * s i) +
                z * (h - ∑ i, l i * v i) + y * z^2) = L (cl image)) := by
  classical
  intro k C _ _ _ _ n a U V tr ev hker hsur rel Λ D e pair θ κ b G X cl O t
  refine ⟨grading, undo t, ?_⟩
  let R : (C × C) →ₗ[k] k :=
    tr.comp (t • LinearMap.fst k C C + LinearMap.snd k C C)
  have hR : rel ≤ LinearMap.ker R := by
    apply Submodule.span_le.mpr
    intro v hv
    change tr (t • v.1 + v.2) = 0
    rw [← LinearMap.mem_ker, hker]
    rcases hv with ⟨h₁,h₂⟩ | ⟨h₁,h₂,_⟩
    · exact (show U ≤ U ⊔ V from le_sup_left) (U.add_mem (U.smul_mem t h₁) h₂)
    · exact (show V ≤ U ⊔ V from le_sup_right) (V.add_mem (V.smul_mem t h₁) h₂)
  let L := rel.liftQ R hR
  have hL (x y : C) : L (rel.mkQ (x,y)) = tr (t • x + y) := rfl
  have read (x : G) : L (cl x) = tr (t • x.2 a₁ + x.2 a₀) := rfl
  have ha : pair κ a₀ = 1 := (grading a₀).trans (by decide)
  have hb : pair κ a₁ = 1 := (grading a₁).trans (by decide)
  refine ⟨L, ?_, hL, ?_, ?_⟩
  · intro c
    obtain ⟨y,hy⟩ := hsur c
    exact ⟨rel.mkQ (0,y), by rw [hL, smul_zero, zero_add, hy]⟩
  · intro x hx
    rw [read, hx a₀ ha, hx a₁ hb, smul_zero, zero_add, map_zero]
  · intro old pos aux hp hu image p q s l v m r z h y f hf hl hm hz hh
    have h₀ : aux.2 a₀ = 0 := hu _ (by rw [ha]; decide)
    have h₁ : aux.2 a₁ = 0 := hu _ (by rw [hb]; decide)
    have hi : t • image.2 a₁ + image.2 a₀ = old.2 a₀ := by
      change t • ((PencilRoot.X t (pos + old)).2 a₁ + aux.2 a₁) +
        ((PencilRoot.X t (pos + old)).2 a₀ + aux.2 a₀) = _
      rw [h₀, h₁, add_zero, add_zero, atFirst, atSecond, add_sub_cancel]
      change pos.2 a₀ + old.2 a₀ = old.2 a₀
      rw [hp _ (by decide), zero_add]
    rw [read, hi]
    unfold O at *
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at hl hm hz hh
    simp [map_sum, PowerSeries.coeff_one_mul, pow_two, hz, hh, hf, PencilRoot.a₀,
      fun i => (hl i).1, fun i => (hl i).2, fun i => (hm i).1, fun i => (hm i).2]
    rfl
