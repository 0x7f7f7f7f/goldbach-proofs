import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Linear
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Obstruction

/- 刘济豪，liuxiv:2612.0205v1，定理 6.8，第 131 至 135 页。射影提升、不可约性与自扭的独立断言。参照 Boyang Hu III，引理 5.7 的提升问题，在此直接证明所需的标量修正。 -/

theorem Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k X : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FiniteDimensional (RatFunc (ZMod p)) F] [NormedField k]
      [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k],
      (p ≠ l → 2 ≤ n →
      let G := Field.absoluteGaloisGroup F
      let M := Matrix (Fin n) (Fin n) k
      let same := fun a b : M => ∃ z : kˣ, a = (z : k) • b
      let coeff := fun A : G → M =>
        (∀ i j, Continuous (fun g => A g i j)) ∧
        ∃ L : Subalgebra (Padic l) k, FiniteDimensional (Padic l) ↥L ∧
          ∀ g i j, A g i j ∈ L
      let stable := fun (A : G → M) (U : Submodule k (Fin n → k)) =>
        ∀ (g : G) (v : Fin n → k), (v ∈ U → (A g).mulVec v ∈ U)
      ∀ (I D : X → Subgroup G) (S : Finset X) (a : G → M),
        ((∀ v, I v ≤ D v) →
        (∀ H : Subgroup G, (IsOpen (H : Set G) → Set.Finite {v : X | ¬ I v ≤ H})) →
        coeff a → (∀ g, IsUnit (a g)) → (∀ g h, same (a (g*h)) (a g * a h)) →
        (∀ v : X, (v ∉ S → ∀ g ∈ I v, same (a g) 1)) →
        (∀ U, (stable a U → ∃ V, stable a V ∧ IsCompl U V)) →
        Set.Finite {T : M | IsUnit T ∧ (∃ i j, T i j = 1) ∧
          ∀ g, same (T * a g) (a g * T)} →
        let lift := fun r : G →* M =>
          coeff (fun g => r g) ∧ (∀ g, same (r g) (a g)) ∧
          (∃ m : ℕ, 0 < m ∧ ∀ g, (r g).det ^ m = 1) ∧
          Set.Finite {v : X | ∃ g ∈ I v, r g ≠ 1}
        let twists := fun r : G →* M =>
          {z : G →* kˣ | ∃ T : M, IsUnit T ∧
            ∀ g, T * r g = (z g : k) • (r g * T)}
        let away := fun r => {z ∈ twists r | ∀ v ∈ S, ∀ g ∈ D v, z g = 1}
        (∃ r, lift r) ∧
        ∀ r, (lift r →
          (∀ U, (stable (fun g => r g) U → U = ⊥ ∨ U = ⊤)) ∧
          (twists r).Finite ∧ (away r).Finite ∧
          (∀ z ∈ twists r, Continuous (fun g => (z g : k)) ∧
            (∀ g, z g ^ n = 1) ∧ ∀ v : X, (v ∉ S → ∀ g ∈ I v, z g = 1)) ∧
          ∀ r', (lift r' → twists r = twists r' ∧ away r = away r'))))) := by
  classical
  intro p l n _ _ F k X _ _ _ _ _ _ _ _ hn G M same coeff stable I D S a
    _ hfin ha hu hp hS hs hcen lift twists away
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  have : CompactSpace G := PL.aut_compact F (AlgebraicClosure F)
  have : TotallyDisconnectedSpace G := PL.aut_td F (AlgebraicClosure F)
  have : T2Space G := inferInstanceAs (T2Space Gal((AlgebraicClosure F)/F))
  constructor
  · apply PL.lift_existence (l := l) hn I S a hfin ha hu hp hS
    intro c hl hc hpow
    exact PL.global_correction p F (AlgebraicClosure F) k n (by omega) c hl hc hpow
  · intro r hr
    obtain ⟨hft, hfa, hz, he⟩ := PL.self_twists hn I D S a hS hcen r ⟨hr.1.1, hr.2.1⟩
    refine ⟨?_, hft, hfa, hz, fun r' hr' => he r' ⟨hr'.1.1, hr'.2.1⟩⟩
    intro U hU
    apply PL.irreducible a hs hcen U
    intro g x hx
    obtain ⟨u, hu'⟩ := hr.2.1 g
    have hm : (r g).mulVec x ∈ U := hU g x hx
    rw [hu', Matrix.smul_mulVec] at hm
    simpa [smul_smul] using U.smul_mem (↑(u⁻¹) : k) hm
