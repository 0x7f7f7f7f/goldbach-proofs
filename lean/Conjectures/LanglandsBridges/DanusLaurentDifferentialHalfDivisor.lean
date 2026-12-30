import Mathlib

theorem Conjectures.LanglandsBridges.DanusLaurentDifferentialHalfDivisor : (by
  classical
  exact
    ∀ (I : Type) (k : I → Type) [∀ i, Field (k i)] [∀ i, CharP (k i) 2]
      (x : ∀ i, LaurentSeries (k i)) (D : I →₀ ℤ),
      let dx := fun i => LaurentSeries.hasseDeriv (k i) 1 (x i)
      (∀ i, dx i ≠ 0) → (∀ i, D i = (dx i).order) →
      (∀ i n, (dx i).coeff n ≠ 0 → Even n) ∧
      ∃! H : I →₀ ℤ, H + H = D) := by
  classical
  intro I k _ _ x D dx hdx hD
  have evenCoeff (i : I) (n : ℤ) (hn : (dx i).coeff n ≠ 0) : Even n := by
    by_contra he
    rw [Int.even_iff] at he
    have e : n + 1 = 2 * ((n + 1) / 2) := by omega
    have hz : (2 : k i) = 0 := by simpa using CharP.cast_eq_zero (k i) 2
    apply hn
    dsimp only [dx]
    rw [LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, Nat.cast_one,
      zsmul_eq_mul, e, Int.cast_mul, Int.cast_ofNat, hz, zero_mul, zero_mul]
  refine ⟨evenCoeff, ?_⟩
  let H := D.mapRange (fun n => n / 2) (by simp)
  have hh : H + H = D := by
    ext i
    rw [Finsupp.add_apply]
    change D i / 2 + D i / 2 = D i
    have he : Even (D i) := by
      rw [hD]
      exact evenCoeff i _ (HahnSeries.coeff_order_eq_zero.not.2 (hdx i))
    obtain ⟨m,hm⟩ := he
    omega
  refine ⟨H, hh, ?_⟩
  intro T ht
  ext i
  have hi := DFunLike.congr_fun (ht.trans hh.symm) i
  rw [Finsupp.add_apply, Finsupp.add_apply] at hi
  omega
