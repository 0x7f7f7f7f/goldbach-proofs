import Mathlib

theorem Conjectures.Liuxiv.Oai158FormalLevi : (∀ (K : Type) [Field K] (n : ℕ) (M : Submodule K (Matrix (Fin n) (Fin n) K)) (a : PowerSeries (Matrix (Fin n) (Fin n) K)), let A := PowerSeries.constantCoeff a; A ∈ M → (∀ C : Matrix (Fin n) (Fin n) K, ∃ D, C + D * A - A * D ∈ M) → ∃ g : (PowerSeries (Matrix (Fin n) (Fin n) K))ˣ, PowerSeries.constantCoeff g.val = 1 ∧ ∀ r : ℕ, PowerSeries.coeff r (g.val * a * g.inv) ∈ M) := by
  classical
  intro K _ n M a A hA h
  let R := Matrix (Fin n) (Fin n) K
  choose D hd using h
  let L := fun (z : ℕ → R × R) (k : ℕ) =>
    ∑ i ∈ Finset.range (k+1), (z i).1 * PowerSeries.coeff (k+1-i) a
  let H := fun (z : ℕ → R × R) (k : ℕ) =>
    ∑ i ∈ Finset.range k, (z (i+1)).2 * (z (k+1-(i+1))).1
  let step : ∀ k : ℕ, (∀ j : ℕ, j < k → R × R) → R × R :=
    fun k prev =>
      let z := fun j => if h : j < k then prev j h else (0,0)
      let c := L z (k-1) - H z (k-1)
      if k = 0 then (1,A) else (D c, c + D c * A - A * D c)
  let z : ℕ → R × R := wellFounded_lt.fix (C := fun _ : ℕ => R × R) step
  have recz (k : ℕ) : z k = step k (fun j _ => z j) := by
    exact WellFounded.fix_eq _ step _
  have hz : z 0 = (1,A) := by rw [recz]; simp [step]
  have hz' (k : ℕ) : z (k+1) =
      (D (L z k - H z k), (L z k - H z k) + D (L z k - H z k) * A - A * D (L z k - H z k)) := by
    let w := fun j => if j < k+1 then z j else (0,0)
    have hl : L w k = L z k := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [w, if_pos (Finset.mem_range.mp hi)]
    have hh : H w k = H z k := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      simp only [w, if_pos (show i+1 < k+1 by omega), if_pos (show k+1-(i+1) < k+1 by omega)]
    rw [recz (k+1)]
    simp only [step,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,dite_eq_ite]
    change (D (L w k - H w k), (L w k - H w k) + D (L w k - H w k) * A - A * D (L w k - H w k)) = _
    rw [hl,hh]
  let g := PowerSeries.mk (fun i => (z i).1)
  let b := PowerSeries.mk (fun i => (z i).2)
  have hg : PowerSeries.constantCoeff g = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [g,hz]
  have eq : g * a = b * g := by
    apply PowerSeries.ext
    intro k
    cases k with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, b,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.mk (fun i => (z i).2)),hz,A]
    | succ k =>
      rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [g,b,PowerSeries.coeff_mk]
      rw [Finset.sum_range_succ _ (k+1), Finset.sum_range_succ _ (k+1)]
      conv_rhs => lhs; rw [Finset.sum_range_succ']
      simp only [Nat.sub_self,Nat.sub_zero,PowerSeries.coeff_zero_eq_constantCoeff_apply,hz,mul_one]
      change L z k + (z (k+1)).1 * A = H z k + A * (z (k+1)).1 + (z (k+1)).2
      rw [hz']
      dsimp only
      abel
  have hu : IsUnit g := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hg]; exact isUnit_one)
  refine ⟨hu.unit, hg, ?_⟩
  intro k
  have hgi : g * hu.unit.inv = 1 := hu.unit.val_inv
  change PowerSeries.coeff k (g * a * hu.unit.inv) ∈ M
  rw [eq, mul_assoc, hgi, mul_one]
  simp only [b,PowerSeries.coeff_mk]
  cases k with
  | zero => rw [hz]; exact hA
  | succ k => rw [hz']; exact hd _
