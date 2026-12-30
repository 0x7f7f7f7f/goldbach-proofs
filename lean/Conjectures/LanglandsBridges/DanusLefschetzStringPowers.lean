import Mathlib

theorem Conjectures.LanglandsBridges.DanusLefschetzStringPowers : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (L : Module.End k V) (v w : ℕ → V),
      (∀ i, L (v i) = v (i+1) + w i) → (∀ i, L (w i) = w (i+1)) →
      ∀ i : ℕ, ∀ h : ℕ,
      ((L^i) (v 0) = v i + (i : k) • w (i-1)) ∧
        ((L^i) (v 1 - (h : k) • w 0) = v (i+1) + ((i : k) - h) • w i) ∧
        Submodule.span k {v (i+1) + ((i : k)+1) • w i, v (i+1) + ((i : k)-h) • w i} =
          Submodule.span k {v (i+1),w i}) := by
  intro k V _ _ _ _ L v w left right i h
  have run (c : k) (n : ℕ) : (L^n) (v 1 + c • w 0) = v (n+1) + ((n:k)+c) • w n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_add,map_smul,left,right,Nat.cast_succ]
      rw [add_assoc,show (n:k) + 1 + c = 1 + ((n:k)+c) by ring,add_smul (1:k) ((n:k)+c),one_smul]
  constructor
  · cases i with
    | zero => simp
    | succ n =>
      rw [pow_succ,mul_apply_eq_comp,left]
      simpa using run 1 n
  constructor
  · simpa only [neg_smul,sub_eq_add_neg] using run (-(h:k)) i
  · let a := v (i+1)
    let b := w i
    let c := (i:k)+1
    let d := (i:k)-h
    let W := Submodule.span k {a + c • b,a + d • b}
    let U := Submodule.span k {a,b}
    have combine (t : k) : a + t • b ∈ U :=
      U.add_mem (Submodule.subset_span (by simp)) (U.smul_mem _ (Submodule.subset_span (by simp)))
    have first : a + c • b ∈ W := Submodule.subset_span (by simp)
    have second : a + d • b ∈ W := Submodule.subset_span (by simp)
    have nz : c - d ≠ 0 := by
      rw [show c - d = ((h+1:ℕ):k) by unfold c d; push_cast; ring]
      exact_mod_cast Nat.succ_ne_zero h
    have wb : b ∈ W := by
      apply (W.smul_mem_iff nz).mp
      rw [sub_smul]
      simpa only [add_sub_add_left_eq_sub] using W.sub_mem first second
    have wa : a ∈ W := (W.add_mem_iff_left (W.smul_mem c wb)).mp first
    change W = U
    apply le_antisymm
    · exact Submodule.span_le.mpr (Set.insert_subset (combine c) (Set.singleton_subset_iff.mpr (combine d)))
    · exact Submodule.span_le.mpr (Set.insert_subset wa (Set.singleton_subset_iff.mpr wb))
