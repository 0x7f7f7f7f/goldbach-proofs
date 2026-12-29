import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PairWork

theorem splitSlots {K : Type} [Field K] {m : ℕ} (X : Fin m → Type)
    [∀ j, Fintype (X j)] (A : ∀ j, Matrix (Fin 26) (X j) K)
    (B : ∀ j, Matrix (X j) (Fin 26) K) (hs : ∀ j, A j * B j = 1) :
    (Matrix.of (fun a : Fin m → Fin 26 => fun x : ∀ j, X j =>
      ∏ j, A j (a j) (x j))) *
    (Matrix.of (fun x : ∀ j, X j => fun a : Fin m → Fin 26 =>
      ∏ j, B j (x j) (a j))) = 1 := by
  classical
  apply Matrix.ext
  intro a b
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (x : X j) => A j (a j) x * B j x (b j))]
  have hAB (j : Fin m) : ∑ x, A j (a j) x * B j x (b j) =
      if a j = b j then 1 else 0 := by
    rw [← Matrix.mul_apply, hs, Matrix.one_apply]
  simp only [hAB, Matrix.one_apply]
  by_cases he : a = b
  · simp [he]
  rw [ite_eq_right he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem sandwich {K W U : Type} [Field K] [Fintype W] [DecidableEq W]
    [Fintype U] (A : Matrix W U K) (B : Matrix U W K) (R : Matrix W W K)
    (hs : A * B = 1) (hr : R * R = R) :
    let Q := B * (1 - R) * A
    Q * Q = Q ∧ Q.trace = (Fintype.card W : K) - R.trace := by
  intro Q
  have hi : (1 - R) * (1 - R) = 1 - R := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hr, sub_self, sub_zero]
  constructor
  · unfold Q
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hs,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B, hi]
  · unfold Q
    rw [Matrix.trace_mul_cycle, hs, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_one]


theorem removeFacts {K : Type} [Field K] {m : ℕ}
    (u v : Fin m) (hne : u ≠ v)
    (z l : Fin 26 × Fin 26 → K) (hz : (∑ p, l p * z p) = 1) :
    let R := Matrix.of (fun a b : Fin m → Fin 26 =>
      if ∀ j, (j ≠ u → j ≠ v → a j = b j) then
        z (a u, a v) * l (b u, b v) else (0 : K))
    R * R = R ∧ R.trace = (26 : K) ^ (m-2) := by
  classical
  intro R
  -- Separate the unchanged coordinates from the two active slots.
  let C := {j : Fin m // j ≠ u ∧ j ≠ v}
  let rest (a : Fin m → Fin 26) : C → Fin 26 := fun j => a j.val
  let pair (a : Fin m → Fin 26) := (a u, a v)
  let fill (c : C → Fin 26) (p : Fin 26 × Fin 26) (j : Fin m) :=
    if hu : j = u then p.1 else if hv : j = v then p.2 else c ⟨j, hu, hv⟩
  have hrest (c : C → Fin 26) (p : Fin 26 × Fin 26) :
      rest (fill c p) = c := by
    funext j
    simp [rest, fill, j.property.1, j.property.2]
  have hpair (c : C → Fin 26) (p : Fin 26 × Fin 26) :
      pair (fill c p) = p := by
    simp [pair, fill, hne.symm]
  let E : (Fin m → Fin 26) ≃ (C → Fin 26) × (Fin 26 × Fin 26) :=
    { toFun := fun a => (rest a, pair a)
      invFun := fun x => fill x.1 x.2
      left_inv := by
        intro a
        funext j
        change fill (rest a) (pair a) j = a j
        by_cases hu : j = u
        · subst j
          simp [fill, pair]
        by_cases hv : j = v
        · subst j
          simp [fill, pair, hne.symm]
        simp [fill, rest, hu, hv]
      right_inv := by
        intro x
        exact Prod.ext (hrest x.1 x.2) (hpair x.1 x.2) }
  have hsum (g : (Fin m → Fin 26) → K) :
      (∑ a, g a) = ∑ c : C → Fin 26, ∑ p : Fin 26 × Fin 26, g (fill c p) := by
    calc
      _ = ∑ x, g (E.symm x) := (Equiv.sum_comp E.symm g).symm
      _ = _ := Fintype.sum_prod_type (fun x => g (E.symm x))
  have hR (a b : Fin m → Fin 26) :
      R a b = if rest a = rest b then z (pair a) * l (pair b) else 0 := by
    have he : (∀ j, j ≠ u → j ≠ v → a j = b j) ↔ rest a = rest b :=
      ⟨fun h => funext fun j => h j.val j.property.1 j.property.2,
        fun h j hu hv => congrFun h ⟨j, hu, hv⟩⟩
    change (if ∀ j, j ≠ u → j ≠ v → a j = b j then
      z (pair a) * l (pair b) else 0) = _
    by_cases h : rest a = rest b
    · rw [ite_eq_left (he.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt he.mp h), ite_eq_right h]
  constructor
  · apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, hsum]
    simp only [hR, hrest, hpair]
    rw [Finset.sum_eq_single_of_mem (rest a) (Finset.mem_univ _)]
    · by_cases h : rest a = rest b
      · simp only [ite_eq_left (rfl : rest a = rest a), ite_eq_left h, if_true]
        calc
          _ = ∑ p, z (pair a) * (l p * z p) * l (pair b) := by
            exact Finset.sum_congr rfl fun _ _ => by ac_rfl
          _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hz, mul_one]
      · simp [h]
    · intro c _ hc
      simp [Ne.symm hc]
  · have hC : Fintype.card C = m - 2 := by
      have hf : Finset.univ.filter (fun j : Fin m => j ≠ u ∧ j ≠ v) =
          Finset.univ \ {u, v} := by
        ext j
        simp [not_or]
      change Fintype.card {j : Fin m // j ≠ u ∧ j ≠ v} = _
      rw [Fintype.card_subtype, hf, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_pair hne]
    have hz' : (∑ p, z p * l p) = 1 :=
      (Finset.sum_congr rfl fun p _ => mul_comm (z p) (l p)).trans hz
    have hdiag (c : C → Fin 26) (p : Fin 26 × Fin 26) :
        Matrix.diag R (fill c p) = z p * l p := by
      rw [Matrix.diag_apply, hR, ite_eq_left rfl, hpair]
    rw [Matrix.trace, hsum]
    simp only [hdiag, hz', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, Fintype.card_fin, hC, Nat.cast_pow, Nat.cast_ofNat]

theorem opRank {K U H : Type} [Field K] [CharZero K] [Fintype U]
    [AddCommGroup H] [Module K H] [FiniteDimensional K H] {d : ℕ}
    (Q : Matrix U U K) (op : Module.End K H)
    (e : H ≃ₗ[K] (Fin d → U → K))
    (he : ∀ h a x, e (op h) a x = ∑ y : U, Q x y * e h a y)
    (hid : Q * Q = Q) (t : ℕ) (ht : Q.trace = (t : K)) :
    Module.finrank K ↥(LinearMap.range op) = t * d := by
  classical
  have hp : LinearMap.IsProj (LinearMap.range Q.toLin') Q.toLin' := by
    apply (LinearMap.isProj_range_iff_isIdempotentElem _).mpr
    change Q.toLin'.comp Q.toLin' = Q.toLin'
    rw [← Matrix.toLin'_mul, hid]
  have rankQ : Module.finrank K (LinearMap.range Q.toLin') = t := by
    apply Nat.cast_injective (R := K)
    exact hp.trace.symm.trans (Q.trace_toLin'_eq.trans ht)
  have applyQ (x : H) (a : Fin d) : e (op x) a = Q.toLin' (e x a) := by
    funext i
    exact he x a i
  have inQ (x : LinearMap.range op) (a : Fin d) :
      e x.val a ∈ LinearMap.range Q.toLin' := by
    obtain ⟨z, hz⟩ := x.property
    exact ⟨e z a, (applyQ z a).symm.trans (congrArg (fun h => e h a) hz)⟩
  let f : ↥(LinearMap.range op) →ₗ[K] (Fin d → ↥(LinearMap.range Q.toLin')) :=
    { toFun := fun x a => ⟨e x.val a, inQ x a⟩
      map_add' := by
        intro x y
        funext a
        apply Subtype.ext
        change e (x.val + y.val) a = e x.val a + e y.val a
        rw [map_add, Pi.add_apply]
      map_smul' := by
        intro c x
        funext a
        apply Subtype.ext
        change e (c • x.val) a = c • e x.val a
        rw [map_smul, Pi.smul_apply] }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply e.injective
      funext a
      exact congrArg (fun z : LinearMap.range Q.toLin' => z.val) (congrFun hxy a)
    · intro y
      let z := e.symm (fun a => (y a).val)
      refine ⟨⟨op z, z, rfl⟩, ?_⟩
      funext a
      apply Subtype.ext
      change e (op z) a = (y a).val
      rw [applyQ]
      unfold z
      rw [LinearEquiv.apply_symm_apply]
      exact hp.map_id _ (y a).property
  calc
    _ = Module.finrank K (Fin d → ↥(LinearMap.range Q.toLin')) :=
      (LinearEquiv.ofBijective f hf).finrank_eq
    _ = ∑ _a : Fin d, Module.finrank K (LinearMap.range Q.toLin') :=
      Module.finrank_pi_fintype K (M := fun _ : Fin d => ↥(LinearMap.range Q.toLin'))
    _ = t * d := by simp [rankQ, Nat.mul_comm]

theorem coeffBound (m : ℕ) (hm : 0 < m) (i : ℤ) (r : ℤ → ℕ) :
    let F := ∏ j ∈ Finset.range (m-1),
      ((1 : Polynomial ℕ) + Polynomial.C (j+1) * Polynomial.X)
    Nat.factorial (m-1) * r i ≤
      ∑ j ∈ Finset.range m, F.coeff j * r (i + (m : ℤ) - 1 - (j : ℤ)) := by
  intro F
  have topBound (k : ℕ) :
      Nat.factorial k ≤ (∏ j ∈ Finset.range k,
        ((1 : Polynomial ℕ) + Polynomial.C (j+1) * Polynomial.X)).coeff k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_add, mul_one, ← mul_assoc,
        Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        Nat.factorial_succ, mul_comm (k+1)]
      exact (Nat.mul_le_mul_right (k+1) ih).trans (Nat.le_add_left _ _)
  have hj : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have he : i + (m : ℤ) - 1 - ((m-1 : ℕ) : ℤ) = i := by omega
  calc
    _ ≤ F.coeff (m-1) * r i := Nat.mul_le_mul_right _ (topBound (m-1))
    _ = F.coeff (m-1) * r (i + (m : ℤ) - 1 - ((m-1 : ℕ) : ℤ)) := by rw [he]
    _ ≤ _ := Finset.single_le_sum
      (f := fun j => F.coeff j * r (i + (m : ℤ) - 1 - (j : ℤ)))
      (fun _ _ => Nat.zero_le _) hj

end PairWork

theorem Conjectures.LanglandsBridges.PairedProjectorFactorialCoefficient : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] (n d : ℕ) (i : ℤ), 0 < n →
      let m := n - n / 2
      let I := Fin m
      let V := Fin 26
      let W := I → V
      let odd := Odd n ∧ 1 < n
      ∀ (u v : I) (X : I → Type) [∀ a, Fintype (X a)]
        (A : ∀ a, Matrix V (X a) K) (B : ∀ a, Matrix (X a) V K)
        (z l : V × V → K),
        (odd → u ≠ v) →
        (∀ a, Fintype.card (X a) = if Odd n ∧ a = u then 26 else 676) →
        (∀ a, A a * B a = 1) →
        (∑ p, l p * z p) = 1 →
        let U := ∀ a : I, X a
        let shrink := Matrix.of (fun a : W => fun x : U => ∏ j, A j (a j) (x j))
        let embedSlots := Matrix.of (fun x : U => fun a : W => ∏ j, B j (x j) (a j))
        let remove := Matrix.of (fun a b : W =>
          if odd ∧ (∀ j, (j ≠ u → j ≠ v → a j = b j)) then
            z (a u, a v) * l (b u, b v) else (0 : K))
        let Q := embedSlots * (1 - remove) * shrink
        ∀ (H : ℤ → Type) [∀ j, AddCommGroup (H j)] [∀ j, Module K (H j)]
          [∀ j, FiniteDimensional K (H j)] (op : ∀ j, Module.End K (H j))
          (e : H i ≃ₗ[K] (Fin d → U → K)),
          (∀ h a x, e (op i h) a x = ∑ y : U, Q x y * e h a y) →
          let F := ∏ j ∈ Finset.range (m-1),
            ((1 : Polynomial ℕ) + Polynomial.C (j+1) * Polynomial.X)
          let rhs := fun b : ℤ => ∑ j ∈ Finset.range m,
            F.coeff j * Module.finrank K ↥(LinearMap.range (op (b - (j : ℤ))))
          let top := i + (m : ℤ) - 1
          let base := Nat.factorial (m-1) * 26^m * d
          shrink * embedSlots = 1 ∧ Q * Q = Q ∧
          Module.finrank K ↥(LinearMap.range (op i)) =
            (if odd then 675 * 26^(m-2) else 26^m) * d ∧
          ((Even n ∨ n = 1) → base ≤ rhs top) ∧
          (odd → 675 * base ≤ 676 * rhs top)) := by
  classical
  intro K _ _ n d i hn m I V W odd u v X _ A B z l huv _ hs hz
    U shrink embedSlots remove Q H _ _ _ op e he F rhs top base
  have hm : 0 < m := by unfold m; omega
  have h2 (h : odd) : 2 ≤ m := by
    rcases h with ⟨⟨j,hj⟩,hg⟩
    unfold m
    omega
  have hpow (h : odd) : (26 : ℕ)^m = 676 * 26^(m-2) := by
    conv_lhs => rw [show m = 2 + (m-2) by have := h2 h; omega, pow_add]
    norm_num
  have hsplit : shrink * embedSlots = 1 :=
    PairWork.splitSlots X A B hs
  have hrem : remove * remove = remove ∧
      remove.trace = if odd then (26 : K)^(m-2) else 0 := by
    by_cases ho : odd
    · rw [ite_eq_left ho]
      have hr := PairWork.removeFacts u v (huv ho) z l hz
      simpa only [remove, ho, true_and] using hr
    · have heq : remove = 0 := by
        apply Matrix.ext
        intro a b
        simp [remove, ho]
      simp [heq, ho]
  obtain ⟨hid,htr⟩ := PairWork.sandwich shrink embedSlots remove hsplit hrem.1
  let t := if odd then 675 * 26^(m-2) else 26^m
  have traceQ : Q.trace = (t : K) := by
    have hcard : Fintype.card W = 26^m := by
      simp only [W, I, V, Fintype.card_fun, Fintype.card_fin]
    change Q.trace = (Fintype.card W : K) - remove.trace at htr
    rw [htr, hcard, hrem.2]
    by_cases ho : odd
    · rw [ite_eq_left ho, hpow ho]
      simp only [t, ite_eq_left ho]
      push_cast
      ring
    · simp [t, ho]
  have hr := PairWork.opRank Q (op i) e he hid t traceQ
  have bound : Nat.factorial (m-1) * Module.finrank K ↥(LinearMap.range (op i)) ≤
      rhs top := PairWork.coeffBound m hm i (fun a => Module.finrank K ↥(LinearMap.range (op a)))
  rw [hr] at bound
  refine ⟨hsplit, hid, hr, ?_, ?_⟩
  · intro h
    have hno : ¬ odd := by
      rintro ⟨ht,hg⟩
      rcases h with h | h
      · exact (Nat.not_even_iff_odd.mpr ht) h
      · omega
    simpa only [base, t, ite_eq_right hno, mul_assoc] using bound
  · intro ho
    calc
      675 * base = 676 * (Nat.factorial (m-1) * (t * d)) := by
        unfold base t
        rw [ite_eq_left ho, hpow ho]
        ring
      _ ≤ _ := Nat.mul_le_mul_left 676 bound
