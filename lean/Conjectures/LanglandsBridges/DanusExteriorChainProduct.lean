import Mathlib

theorem Conjectures.LanglandsBridges.DanusExteriorChainProduct : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] [DecidableEq I]
      (t : R) (A H : ℕ → Matrix I I R) (q : ℕ → ℕ) (n : ℕ),
      (∀ l < n, A l * H l = H l * A (l+1)) →
      (∀ l < n, q l ≠ 0 → ∀ i j, t^(q l) ∣ (A l * H l) i j) →
      let P := ((List.range n).map H).prod
      let m := (Finset.range n).filter (fun l => q l ≠ 0)
      ∀ i j, t^(∑ l ∈ Finset.range n, q l) ∣ ((A 0)^m.card * P) i j) := by
  classical
  intro R I _ _ _ t A H q n h hd
  have slide (r : ℕ) (hr : r ≤ n) :
      A 0 * ((List.range r).map H).prod = ((List.range r).map H).prod * A r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ← mul_assoc, ih (by omega), mul_assoc, h r (by omega),
        ← mul_assoc]
  have aux (r : ℕ) (hr : r ≤ n) :
      ∀ i j, t ^ (∑ l ∈ Finset.range r, q l) ∣
        (A 0 ^ ((Finset.range r).filter (fun l => q l ≠ 0)).card *
          ((List.range r).map H).prod) i j := by
    induction r with
    | zero => simp
    | succ r ih =>
      intro i j
      specialize ih (by omega)
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, Finset.range_add_one, Finset.filter_insert]
      by_cases hz : q r = 0
      · rw [if_neg (not_not.mpr hz), hz, Nat.add_zero, ← mul_assoc, Matrix.mul_apply]
        exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (ih i a) _
      · rw [if_pos hz, Finset.card_insert_of_notMem (by simp), pow_succ,
          mul_assoc, ← mul_assoc (A 0), slide r (by omega), mul_assoc _ (A r),
          ← mul_assoc, Matrix.mul_apply, pow_add]
        exact Finset.dvd_sum fun a _ => mul_dvd_mul (ih i a) (hd r (by omega) hz a j)
  exact aux n le_rfl
