import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

theorem Conjectures.LanglandsBridges.DanusSymmetricNodeLinearization : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] [DecidableEq I] (B : Matrix (Option I) (Option I) R),
      IsUnit (2 : R) → B.IsSymm → IsUnit (B none none) →
      let eval := fun {J : Type} [Fintype J] (A : Matrix J J R) (v : J → R) =>
        ∑ i, ∑ j, v i * A i j * v j
      ∃! c : R × (I → R) × Matrix I I R,
        IsUnit c.1 ∧ c.2.2.IsSymm ∧
        ∀ v : Option I → R, eval B v =
          c.1 * (v none)^2 + v none * (∑ i, c.2.1 i * v (some i)) +
          eval c.2.2 (fun i => v (some i))) := by
  classical
  intro R I _ _ _ B h2 hB hunit
  let ev {J : Type} [Fintype J] (A : Matrix J J R) (v : J → R) : R :=
    ∑ i, ∑ j, v i * A i j * v j
  let L : I → R := fun i => 2 * B none (some i)
  let C : Matrix I I R := fun i j => B (some i) (some j)
  change ∃! c : R × (I → R) × Matrix I I R,
    IsUnit c.1 ∧ c.2.2.IsSymm ∧
    ∀ v : Option I → R, ev B v = c.1 * (v none)^2 +
      v none * (∑ i, c.2.1 i * v (some i)) + ev c.2.2 (fun i => v (some i))
  have hC : C.IsSymm := by
    ext i j
    exact hB.apply (some i) (some j)
  have hdec (v : Option I → R) : ev B v =
      B none none * (v none)^2 + v none * (∑ i, L i * v (some i)) +
        ev C (fun i => v (some i)) := by
    have hm : (∑ i, v none * B none (some i) * v (some i)) +
        (∑ i, v (some i) * B (some i) none * v none) =
        ∑ i, v none * (L i * v (some i)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hB.apply none (some i)]
      dsimp [L]
      ring
    simp_rw [ev, Fintype.sum_option]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    change _ = B none none * (v none)^2 + (∑ i, v none * (L i * v (some i))) +
      ∑ i, ∑ j, v (some i) * B (some i) (some j) * v (some j)
    linear_combination hm
  refine ⟨(B none none, L, C), ⟨hunit, hC, hdec⟩, ?_⟩
  rintro ⟨a,b,D⟩ ⟨_, hD, hh⟩
  have hs (v : Option I → R) : a*(v none)^2 + v none*(∑ i, b i*v (some i)) +
      ev D (fun i => v (some i)) =
      B none none*(v none)^2 + v none*(∑ i, L i*v (some i)) +
      ev C (fun i => v (some i)) := (hh v).symm.trans (hdec v)
  have ha : a = B none none := by
    simpa [ev] using hs (fun o => o.elim 1 (fun _ => 0))
  have ht (x : I → R) : ev D x = ev C x := by
    simpa using hs (fun o => o.elim 0 x)
  have hev (A : Matrix I I R) (x : I → R) :
      ev A x = Matrix.toLinearMap₂' R A x x := by
    rw [Matrix.toLinearMap₂'_apply]
    dsimp only [ev]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_eq_mul]
    ring
  have hsingle (A : Matrix I I R) (i j : I) :
      Matrix.toLinearMap₂' R A (Pi.single i (1:R)) (Pi.single j (1:R)) = A i j := by
    rw [Matrix.toLinearMap₂'_apply]
    simp [Pi.single_apply, smul_eq_mul, ite_mul, mul_ite]
  have hdiag (i : I) : D i i = C i i := by
    simpa only [hev, hsingle] using ht (Pi.single i 1)
  have hmat : D = C := by
    ext i j
    have h := ht (Pi.single i 1 + Pi.single j 1)
    simp only [hev, map_add, LinearMap.add_apply, hsingle] at h
    apply h2.mul_right_inj.mp
    linear_combination h - hdiag i - hdiag j - hD.apply i j + hC.apply i j
  have hb (i : I) : b i = L i := by
    have hsum (f : I → R) : (∑ j, f j * ((Pi.single i (1:R)) : I → R) j) = f i := by
      simp [Pi.single_apply, mul_ite]
    have h := hs (fun o => o.elim 1 (Pi.single i 1))
    simp only [Option.elim_none, Option.elim_some, one_pow, mul_one, one_mul, hsum] at h
    linear_combination h - ha - ht (Pi.single i 1)
  exact Prod.ext ha (Prod.ext (funext hb) hmat)
