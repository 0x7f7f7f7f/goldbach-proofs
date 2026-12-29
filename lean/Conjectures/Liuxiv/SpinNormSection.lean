import Mathlib

theorem Conjectures.Liuxiv.SpinNormSection : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
  (Q : QuadraticForm K V) (e f : V),
  Q e = 0 → Q f = 0 → Q (e + f) = 1 →
  let v := CliffordAlgebra.ι Q
  ∃ s : Kˣ →* (CliffordAlgebra Q)ˣ, ∀ a,
    (s a).val = v (a.val • e + f) * v (e + f) ∧
    s a ∈ lipschitzGroup Q ∧ (s a).val ∈ CliffordAlgebra.even Q ∧
    star (s a).val * (s a).val = algebraMap K (CliffordAlgebra Q) a.val ∧
    ∀ x, (s a).val * v x * ((s a)⁻¹).val =
      v (x + ((a.val - 1) * (Q (x + f) - Q x)) • e +
        (((a⁻¹).val - 1) * (Q (x + e) - Q x)) • f)) := by
  intro K V _ _ _ Q e f he hf hef v
  have hve : v e * v e = 0 := by
    simp [v, he]
  have hvf : v f * v f = 0 := by
    simp [v, hf]
  have hadd : v e * v f + v f * v e = 1 := by
    have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) e f
    simp only [QuadraticMap.polar, hef, he, hf, sub_zero, map_one] at h
    exact h
  set p : CliffordAlgebra Q := v e * v f
  set q : CliffordAlgebra Q := v f * v e
  have hpq : p * q = 0 := by
    calc p * q = v e * (v f * v f) * v e := by simp only [p, q, mul_assoc]
      _ = 0 := by simp [hvf]
  have hqp : q * p = 0 := by
    calc q * p = v f * (v e * v e) * v f := by simp only [p, q, mul_assoc]
      _ = 0 := by simp [hve]
  have hpp : p * p = p := by
    calc p * p = p * (p + q) - p * q := by rw [mul_add, add_sub_cancel_right]
      _ = p := by rw [hadd, mul_one, hpq, sub_zero]
  have hqq : q * q = q := by
    calc q * q = q * (p + q) - q * p := by rw [mul_add, add_sub_cancel_left]
      _ = q := by rw [hadd, mul_one, hqp, sub_zero]
  have hvep : v e * p = 0 := by
    calc v e * p = (v e * v e) * v f := by simp only [p, mul_assoc]
      _ = 0 := by simp [hve]
  have hveq : v e * q = v e := by
    calc v e * q = (v e * v f + v f * v e) * v e - v f * (v e * v e) := by
          simp only [q, add_mul, mul_assoc, add_sub_cancel_right]
      _ = v e := by rw [hadd, one_mul, hve, mul_zero, sub_zero]
  have hvfq : v f * q = 0 := by
    calc v f * q = (v f * v f) * v e := by simp only [q, mul_assoc]
      _ = 0 := by simp [hvf]
  have hvfp : v f * p = v f := by
    calc v f * p = (v e * v f + v f * v e) * v f - v e * (v f * v f) := by
          simp only [p, add_mul, mul_assoc, add_sub_cancel_left]
      _ = v f := by rw [hadd, one_mul, hvf, mul_zero, sub_zero]
  let val : K → CliffordAlgebra Q := fun a => a • p + q
  have hval_eq : ∀ a : K, val a = v (a • e + f) * v (e + f) := by
    intro a
    simp only [val, p, q, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, hve, hvf,
      smul_zero, zero_add]
    abel
  have hval_one : val 1 = 1 := by
    simp only [val, one_smul, hadd]
  have hval_mul : ∀ a b : K, val a * val b = val (a * b) := by
    intro a b
    simp only [val, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hpp, hpq, hqp, hqq,
      smul_zero, zero_add, add_zero, smul_smul, mul_comm b a]
  let s : Kˣ →* (CliffordAlgebra Q)ˣ :=
    { toFun := fun a =>
        { val := val a.val
          inv := val (a⁻¹).val
          val_inv := by rw [hval_mul, Units.mul_inv, hval_one]
          inv_val := by rw [hval_mul, Units.inv_mul, hval_one] }
      map_one' := Units.ext (by exact hval_one)
      map_mul' := fun a b => Units.ext (by exact (hval_mul a.val b.val).symm) }
  have hconj : ∀ (a : Kˣ) (x : V),
      (s a).val * v x * ((s a)⁻¹).val =
        v (x + ((a.val - 1) * (Q (x + f) - Q x)) • e +
          (((a⁻¹).val - 1) * (Q (x + e) - Q x)) • f) := by
    intro a x
    set α : K := Q (x + f) - Q x
    set β : K := Q (x + e) - Q x
    have hxf : v x * v f + v f * v x = algebraMap K _ α := by
      have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) x f
      simpa [QuadraticMap.polar, hf, α] using h
    have hxe : v x * v e + v e * v x = algebraMap K _ β := by
      have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) x e
      simpa [QuadraticMap.polar, he, β] using h
    have hfx : v f * v x = α • 1 - v x * v f := by
      rw [← Algebra.algebraMap_eq_smul_one, ← hxf, add_sub_cancel_left]
    have hex : v e * v x = β • 1 - v x * v e := by
      rw [← Algebra.algebraMap_eq_smul_one, ← hxe, add_sub_cancel_left]
    have hpx : p * v x = v x * p + α • v e - β • v f := by
      calc p * v x = v e * (v f * v x) := mul_assoc _ _ _
        _ = v e * (α • 1 - v x * v f) := by rw [hfx]
        _ = α • v e - (v e * v x) * v f := by
            rw [mul_sub, mul_smul_comm, mul_one, mul_assoc]
        _ = α • v e - (β • 1 - v x * v e) * v f := by rw [hex]
        _ = v x * p + α • v e - β • v f := by
            rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc]
            abel
    have hqx : q * v x = v x * q + β • v f - α • v e := by
      calc q * v x = v f * (v e * v x) := mul_assoc _ _ _
        _ = v f * (β • 1 - v x * v e) := by rw [hex]
        _ = β • v f - (v f * v x) * v e := by
            rw [mul_sub, mul_smul_comm, mul_one, mul_assoc]
        _ = β • v f - (α • 1 - v x * v f) * v e := by rw [hfx]
        _ = v x * q + β • v f - α • v e := by
            rw [sub_mul, smul_mul_assoc, one_mul, mul_assoc]
            abel
    have hlhs : (s a).val * v x = v x * (s a).val + (a.val - 1) • (α • v e - β • v f) := by
      change (a.val • p + q) * v x = v x * (a.val • p + q) + (a.val - 1) • (α • v e - β • v f)
      rw [add_mul, smul_mul_assoc, hpx, hqx, mul_add, mul_smul_comm]
      module
    have hve_inv : v e * ((s a)⁻¹).val = v e := by
      change v e * ((a⁻¹).val • p + q) = v e
      rw [mul_add, mul_smul_comm, hvep, hveq, smul_zero, zero_add]
    have hvf_inv : v f * ((s a)⁻¹).val = (a⁻¹).val • v f := by
      change v f * ((a⁻¹).val • p + q) = (a⁻¹).val • v f
      rw [mul_add, mul_smul_comm, hvfp, hvfq, add_zero]
    rw [hlhs, add_mul, mul_assoc, Units.mul_inv, mul_one, smul_mul_assoc, sub_mul,
      smul_mul_assoc, smul_mul_assoc, hve_inv, hvf_inv]
    simp only [map_add, map_smul, smul_smul, sub_eq_add_neg, add_assoc]
    congr 1
    rw [smul_add, smul_neg, smul_smul, smul_smul, ← neg_smul]
    congr 1
    have ha : a.val * (a⁻¹).val = 1 := Units.mul_inv a
    congr 1
    linear_combination -β * ha
  refine ⟨s, fun a => ?_⟩
  have heven : (s a).val ∈ CliffordAlgebra.even Q := by
    rw [show (s a).val = v (a.val • e + f) * v (e + f) from hval_eq a.val]
    exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q _ _
  have hstar : star (s a).val * (s a).val = algebraMap K (CliffordAlgebra Q) a.val := by
    change star (a.val • p + q) * (a.val • p + q) = algebraMap K (CliffordAlgebra Q) a.val
    have hsp : star p = q := by
      simp only [p, q, CliffordAlgebra.star_def, map_mul, v, CliffordAlgebra.involute_ι,
        neg_mul_neg, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι]
    have hsq : star q = p := by
      simp only [p, q, CliffordAlgebra.star_def, map_mul, v, CliffordAlgebra.involute_ι,
        neg_mul_neg, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι]
    have hstar_val : star (a.val • p + q) = a.val • q + p := by
      rw [CliffordAlgebra.star_def, map_add, map_smul, map_add, map_smul]
      change a.val • star p + star q = a.val • q + p
      rw [hsp, hsq]
    rw [hstar_val, add_mul, mul_add, mul_add,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, hqp, hqq, hpp, hpq]
    simp only [smul_zero, zero_add, add_zero]
    rw [← smul_add, add_comm q p, hadd, Algebra.algebraMap_eq_smul_one]
  refine ⟨hval_eq a.val, ?_, heven, hstar, hconj a⟩
  have hQef : v (e + f) * v (e + f) = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar, hef, map_one]
  have hQaef : v (a.val • e + f) * v (a.val • e + f) = a.val • 1 := by
    simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      hve, hvf, smul_zero, zero_add, add_zero, ← smul_add]
    rw [add_comm (v f * v e) (v e * v f), hadd]
  let u₁ : (CliffordAlgebra Q)ˣ :=
    { val := v (a.val • e + f)
      inv := (a⁻¹).val • v (a.val • e + f)
      val_inv := by rw [mul_smul_comm, hQaef, smul_smul, Units.inv_mul, one_smul]
      inv_val := by rw [smul_mul_assoc, hQaef, smul_smul, Units.inv_mul, one_smul] }
  let u₂ : (CliffordAlgebra Q)ˣ :=
    { val := v (e + f)
      inv := v (e + f)
      val_inv := hQef
      inv_val := hQef }
  have hsu : s a = u₁ * u₂ := Units.ext (hval_eq a.val)
  rw [hsu]
  exact Subgroup.mul_mem _
    (Subgroup.subset_closure ⟨a.val • e + f, rfl⟩)
    (Subgroup.subset_closure ⟨e + f, rfl⟩)
