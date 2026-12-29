import Mathlib
import Conjectures.LanglandsBridges.TenParameterContactChart.AllOrders
import Conjectures.LanglandsBridges.TenParameterContactChart.CritFinish

/-!
Jihao Liu, Global Langlands functoriality over function fields,
liuxiv 2612.0205v1, Theorem 25.5(i), pp. 1140–1144 and Theorem 9.7.
https://jihaoliu.org/abs/2612.0205v1/

The root lattice, signs and adjoint action use the verified
E8IntegralCartanObstruction modules by blhqqqqq, Goldbach Proofs (Apache-2.0).
RootSwap adapts Conjugate and GroupComm over rings in which two is a unit.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ab3ab4111a6c0b319236b9b8b849275b5a6d9de0

AllOrders transports an integral finite calculation to any enumeration.
NormalSolution separates the transverse quadratic part by graded iteration
and identifies the ten field parameters. CritFinish handles arbitrary pole
factors and the finite spanning bound, without inverting three.
-/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem Conjectures.LanglandsBridges.TenParameterContactChart : (by
  classical
  exact
    ∀ (R : Type) [CommRing R], (∀ n : ℕ, ¬ 3 ∣ n → IsUnit (n : R)) →
      let I := Fin 128 ⊕ Fin 57
      let A := MvPolynomial I R
      let X : I → A := MvPolynomial.X
      let d := fun i : Fin 128 => X (Sum.inl i)
      let v := fun i : Fin 57 => X (Sum.inr i)
      let L := Fin 8 → ℤ
      let e := fun i j : Fin 8 => if j = i then (1 : ℤ) else 0
      let θ : L := ![6,3,4,2,5,4,3,2]
      let B := fun a b : L => (∑ i, a i * b i) - a 0 * b 1 -
        a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
      let pos := fun a : L => B a a = 1 ∧ ∀ i, 0 ≤ a i
      let ht := fun a : L => (∑ i, a i).toNat
      ∀ (β : Fin 120 → L) (γ : Fin 57 → L) (wt : I → ℕ),
        Function.Injective β → Set.range β = {a | pos a} →
        Function.Injective γ → Set.range γ = {a | pos a ∧ 0 < a 7} →
        (∀ i : Fin 8, wt (Sum.inl (Fin.castAdd 120 i)) = 1) →
        (∀ i : Fin 120, wt (Sum.inl (Fin.natAdd 8 i)) = ht (β i) + 1) →
        (∀ i, wt (Sum.inr i) = ht (γ i)) →
        let step := fun (p : (Fin 8 → A) × (L → A)) (i : Fin 57) =>
          let a := γ i
          let z := v i
          let h := ∑ j, ((B a (e j) + B (e j) a : ℤ) : A) * p.1 j
          ((fun j : Fin 8 => p.1 j - z * p.2 (-a) * (a j : A)),
           (fun b : L => if B b b = 1 then p.2 b +
             (if b = a then z ^ 2 * p.2 (-a) - z * h else 0) +
             (if B (b - a) (b - a) = 1 then
               (if B a (b - a) % 2 = 0 then z else -z) * p.2 (b - a)
              else 0) else 0))
        ∀ (p : (Fin 8 → A) × (L → A)) (H : A),
          p = (List.finRange 57).reverse.foldl step (0,fun b => if b = -θ then 1 else 0) →
          H = (∑ i : Fin 8, (d (Fin.castAdd 120 i) * p.1 i + p.2 (e i))) +
            (∑ i : Fin 120, d (Fin.natAdd 8 i) * p.2 (-(β i))) →
          let weight := fun f : I → A =>
            (∀ i, ∀ m ∈ (f i).support, (∑ j, wt j * m j) = wt i) ∧
            (∀ i, ∀ m ∈ (f (Sum.inl i)).support, ∀ j, m (Sum.inr j) = 0)
          let a : Fin 10 → ℕ := ![0,1,2,3,0,1,2,3,0,1]
          let b : Fin 10 → ℕ := ![0,0,0,0,1,1,1,1,2,2]
          let poly := fun {T : Type} [CommRing T] (r s : T) (q : Fin 10 → T) (x y : T) =>
            r * x ^ 5 + s * y ^ 3 + ∑ j, q j * x ^ a j * y ^ b j
          ∃ (f g : I → A) (σ : (Fin 2 ⊕ Fin 55) ≃ Fin 57) (c : Fin 10 → Fin 128)
            (r s : R) (M : Matrix (Fin 55) (Fin 55) R),
            weight f ∧ weight g ∧ IsUnit r ∧ IsUnit s ∧ IsUnit M.det ∧ M.transpose = M ∧
            (∀ i, MvPolynomial.eval₂Hom MvPolynomial.C f (g i) = X i ∧
              MvPolynomial.eval₂Hom MvPolynomial.C g (f i) = X i) ∧
            wt (Sum.inr (σ (Sum.inl 0))) = 6 ∧ wt (Sum.inr (σ (Sum.inl 1))) = 10 ∧
            Function.Injective c ∧
            (∀ j, wt (Sum.inl (c j)) + 6 * a j + 10 * b j = 30) ∧
            let q := fun j => f (Sum.inl (c j))
            let x := f (Sum.inr (σ (Sum.inl 0)))
            let y := f (Sum.inr (σ (Sum.inl 1)))
            let U := fun j => f (Sum.inr (σ (Sum.inr j)))
            H = (∑ i, ∑ j, MvPolynomial.C (M i j) * U i * U j) +
              poly (MvPolynomial.C r) (MvPolynomial.C s) q x y ∧
            ∀ (S : Type) [CommRing S] [Algebra R S] (m n : ℕ), 0 < m →
              ∀ (h l : Fin m → I → S) (z : Fin m → S) (o : Fin 8 → S)
                (u : Fin n → S) (D : Matrix (Fin 8) (Fin n) S),
                let E := fun (i : Fin m) (P : A) => MvPolynomial.aeval (h i) P
                let grad := fun i j => E i (MvPolynomial.pderiv (Sum.inr j) H)
                let dt := fun (i : Fin m) (P : A) =>
                  ∑ j, l i j * E i (MvPolynomial.pderiv j P)
                let J := Fin m ⊕ Fin m
                let T := MvPolynomial J S
                let t : J → T := MvPolynomial.X
                let P := fun i : Fin m =>
                  poly (MvPolynomial.C (algebraMap R S r)) (MvPolynomial.C (algebraMap R S s))
                    (fun j => MvPolynomial.C (E i (q j))) (t (Sum.inl i)) (t (Sum.inr i))
                let dx := fun i => MvPolynomial.pderiv (Sum.inl i) (P i)
                let dy := fun i => MvPolynomial.pderiv (Sum.inr i) (P i)
                let dp := fun i : Fin m => poly 0 0
                  (fun j => MvPolynomial.C (dt i (q j))) (t (Sum.inl i)) (t (Sum.inr i))
                let val : T → S := MvPolynomial.eval (Sum.elim (fun i => E i x) (fun i => E i y))
                ((∀ a : Fin n → S, (∑ j, u j * a j) = 0) ∧ o + D.mulVec u = 0 ∧
                  (∀ i, E i H = 0 ∧ (∀ j, z i * grad i j = 0) ∧ z i * dt i H = 0) ↔
                  o = 0 ∧ u = 0 ∧ ∀ i, E i H = 0 ∧ (∀ j, z i * E i (U j) = 0) ∧
                    z i * val (dx i) = 0 ∧ z i * val (dy i) = 0 ∧ z i * val (dp i) = 0 ∧
                    (IsUnit (z i) → val (P i) = 0)) ∧
                let K := Ideal.span
                  ({p : T | ∃ i, p = P i ∨ p = dx i ∨ p = dy i ∨ p = dp i})
                Submodule.span S (Set.range (fun d : Fin m → Fin 4 × Fin 3 =>
                  Ideal.Quotient.mk K (∏ i, ((t (Sum.inl i)) ^ (d i).1.val *
                    (t (Sum.inr i)) ^ (d i).2.val)))) = ⊤) := by
  classical
  intro R _ hR I A X d v L e θ B pos ht β γ wt _ hiβ _ hiγ hd hb hv step p H hp hH
  have hp' : p = TC.act γ := by
    unfold TC.act TC.step TC.B TC.v TC.e TC.θ
    exact hp
  have hH' : H = TC.field β p := hH
  have he : H = TC.potential β γ := hH'.trans (congrArg (TC.field β) hp')
  have hn : TC.Normal wt H := he.symm ▸ TC.all_orders R hR β γ wt hiβ hiγ hd hb hv
  obtain ⟨f,g,σ,c,r,s,M,hf,hg,hr,hs,hm,ht,hfg,hx,hy,hi,hc,hform⟩ := hn
  exact ⟨f,g,σ,c,r,s,M,hf,hg,hr,hs,hm,ht,hfg,hx,hy,hi,hc,hform,
    TC.Crit.finish R hR wt H f g σ c r s M hf hg hr hs hm ht hfg hform⟩
