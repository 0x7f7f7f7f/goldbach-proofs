import Mathlib
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.SimultaneousLift

/-!
A common ramified base for the family of covers.

The proof first separates the tame coordinates from one finite image
that is faithful on wild inertia. Work over a rational function field
and use its Gauss point. A common change of coordinate removes a finite
list of scalar obstructions. Central layers and transfer then give the
finite nonabelian lift. Descend only the finitely many constants needed
for good reduction, the tame tests and the étale model. The common base
is chosen after taking the union over the index set. The last step
recovers the full profinite image with this same open subset.

References and community dependencies

* J. Liu, liuxiv 2612.0205v1, Theorem 4.5, as indicated in the task.
  For the Newton-slope and orbit argument we consulted T. J. Barton,
  hexagon 2612.10695v1, p. 3, and ProjectDXAI/math, Paper XXXIX,
  WildLiftingAndChar2Valuation405. The argument here uses valuations
  on the actual coefficient field.
* For comparison, M. Saïdi, arXiv 1010.1311, and the verified
  V221Part3WildInertiaDiscLifting by qubyyang and
  TameFrobeniusOrbitBasis by zhengzangw.
* We use the verified ProjectiveLiftsAndSelfTwists modules by van-zxc,
  especially Cyclic, Kummer and Obstruction. Their dependency chain
  includes the Artin–Schreier cohomology of Naganori Yamaguchi and
  the Tsen and crossed-product results credited to Claude, integrated
  by Ember Edison (NanachiKyubey). These community files are used
  under the Apache 2.0 license. The helper files specify their uses.
-/

theorem Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (I k₀ W : Type)
      [Finite I] [Field k₀] [Finite k₀] [CharP k₀ p]
      [CommRing W] [IsDomain W] [CharZero W] (hdW : IsDiscreteValuationRing W)
      [IsAdicComplete (Ideal.span {(p : W)}) W]
      (r₀ : W →+* k₀) (k B E Q : I → Type)
      [∀ i, Field (k i)] [∀ i, Finite (k i)] [∀ i, Algebra k₀ (k i)]
      [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)] [∀ i, CharZero (B i)]
      (hdB : ∀ i, IsDiscreteValuationRing (B i)) [∀ i, Algebra W (B i)]
      [∀ i, IsAdicComplete (Ideal.span {(p : B i)}) (B i)]
      [∀ i, Field (E i)] [∀ i, Algebra (PowerSeries (k i)) (E i)]
      [∀ i, IsFractionRing (PowerSeries (k i)) (E i)]
      [∀ i, Group (Q i)] [∀ i, TopologicalSpace (Q i)] [∀ i, T2Space (Q i)]
      [∀ i, CompactSpace (Q i)] [∀ i, IsTopologicalGroup (Q i)]
      [∀ i, TotallyDisconnectedSpace (Q i)]
      (r : ∀ i, B i →+* k i)
      (σ : ∀ i, (AlgebraicClosure (E i) ≃ₐ[E i] AlgebraicClosure (E i)) →* Q i),
      letI : IsDiscreteValuationRing W := hdW
      letI : ∀ i, IsDiscreteValuationRing (B i) := hdB
      Function.Surjective r₀ → RingHom.ker r₀ = Ideal.span {(p : W)} →
      (∀ i, Function.Surjective (r i) ∧
        RingHom.ker (r i) = Ideal.span {(p : B i)} ∧
        ∀ w, r i (algebraMap W (B i) w) = algebraMap k₀ (k i) (r₀ w)) →
      (∀ i, Function.Surjective (σ i) ∧
        (∀ N : Subgroup (Q i), (IsOpen (N : Set (Q i)) →
          ∃ S : Finset (AlgebraicClosure (E i)),
          ∀ g : AlgebraicClosure (E i) ≃ₐ[E i] AlgebraicClosure (E i),
            ((∀ x ∈ S, g x = x) → σ i g ∈ N))) ∧
        let L := AlgebraicClosure (E i)
        let z : L := algebraMap (E i) L
          (algebraMap (PowerSeries (k i)) (E i) PowerSeries.X)
        Set.Finite {a : Q i | ∃ g : L ≃ₐ[E i] L, σ i g = a ∧
          ∀ x : L, ((∃ n : ℕ, (0 < n ∧ x^(p^n) = x) ∨
            (¬ p ∣ n ∧ x^n = z)) → g x = x)}) →
      ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra W R),
        IsDiscreteValuationRing R ∧ Module.Finite W R ∧
        IsAdicComplete (Ideal.span {(p : R)}) R ∧
        Function.Injective (algebraMap W R) ∧
        (∀ x : R, ∃ w : W, ¬ IsUnit (x - algebraMap W R w)) ∧
        ∀ i : I,
          let T := TensorProduct W (B i) R
          let A := PowerSeries T
          ∃ (s : T →+* k i) (d : A),
            (∀ x : B i, s (algebraMap (B i) T x) = r i x) ∧
            PowerSeries.X ∣ d ∧ PowerSeries.map s d ≠ 0 ∧
            Module.Finite T (A ⧸ Ideal.span {d}) ∧
            Module.Free T (A ⧸ Ideal.span {d}) ∧
            let D := Localization.Away d
            ∀ (K V Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
              [Algebra D K] [IsScalarTower A D K]
              [NontriviallyNormedField V] [CompleteSpace V]
              [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω]
              (b : K →+* V) (j : AlgebraicClosure K →+* Ω)
              (res : Ω → AlgebraicClosure (E i)),
              DenseRange b →
              (∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖) →
              (∀ x : K, j (algebraMap K (AlgebraicClosure K) x) =
                algebraMap V Ω (b x)) →
              (∀ x y : Ω, ‖x+y‖ ≤ max ‖x‖ ‖y‖) →
              (∀ x : Ω, (‖x‖ ≤ 1 → (res x = 0 ↔ ‖x‖ < 1))) →
              (∀ x y : Ω, (‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
                res (x+y) = res x + res y ∧ res (x*y) = res x * res y)) →
              (∀ a : AlgebraicClosure (E i), ∃ x : Ω, ‖x‖ ≤ 1 ∧ res x = a) →
              (∀ x : A,
                let y := algebraMap V Ω (b (algebraMap A K x))
                ‖y‖ ≤ 1 ∧ res y = algebraMap (E i) (AlgebraicClosure (E i))
                  (algebraMap (PowerSeries (k i)) (E i) (PowerSeries.map s x))) →
              ∃ τ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Q i,
                (∀ N : Subgroup (Q i), (IsOpen (N : Set (Q i)) →
                  ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C)
                    (e : C →+* AlgebraicClosure K),
                    Module.Finite D C ∧ Algebra.Etale D C ∧
                    (∀ x : D, e (algebraMap D C x) =
                      algebraMap K (AlgebraicClosure K) (algebraMap D K x)) ∧
                    ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
                      ((∀ x, g (e x) = e x) → τ g ∈ N))) ∧
                ∀ t : Ω ≃ₐ[V] Ω,
                  ∃ (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
                    (u : AlgebraicClosure (E i) ≃ₐ[E i] AlgebraicClosure (E i)),
                    (∀ x, j (g x) = t (j x)) ∧
                    (∀ x : Ω, (‖x‖ ≤ 1 → res (t x) = u (res x))) ∧
                    τ g = σ i u) := by
  intro p hp I k₀ W _ _ _ _ _ _ _ hdW _ r₀ k B E Q
    _ _ _ _ _ _ hdB _ _ _ _ _ _ _ _ _ _ _ r σ
  let : IsDiscreteValuationRing W := hdW
  let : ∀ i, IsDiscreteValuationRing (B i) := hdB
  intro hr₀ hk₀ hr hσ
  have : ∀ i, CharP (k i) p := fun i => (Algebra.charP_iff k₀ (k i) p).mp inferInstance
  exact WL.conclude p r σ hσ
    (WL.simultaneous p I k₀ W r₀ k B E r hr₀ hk₀ hr (WL.one_place p W))
