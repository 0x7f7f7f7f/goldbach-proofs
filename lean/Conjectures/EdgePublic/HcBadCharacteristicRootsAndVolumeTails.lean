import Mathlib

open MeasureTheory

open Polynomial in
private lemma quadRoot {E : Type} [Field E] [IsAlgClosed E] (t d : E) :
    ∃ x : E, x^2 - t*x + d = 0 := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_root (C (1:E)*X^2 + C (-t)*X + C d)
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  exact ⟨x, by simpa [IsRoot.def, sub_eq_add_neg] using h⟩

set_option maxHeartbeats 2000000 in
private lemma regular {E : Type} [Field E] [IsAlgClosed E] [CharP E 2]
    (A : Matrix (Fin 2) (Fin 2) E) (hb : A 0 1 ≠ 0) (ht : A.trace ≠ 0) :
    ∃ (g : (Matrix (Fin 2) (Fin 2) E)ˣ) (z : Fin 2 → E),
      z 0 ≠ z 1 ∧ z 0 - z 1 = A.trace ∧
      (↑g : Matrix (Fin 2) (Fin 2) E) * Matrix.diagonal z * (↑(g⁻¹) : Matrix (Fin 2) (Fin 2) E) = A := by
  obtain ⟨x,hx⟩ := quadRoot A.trace A.det
  let z : Fin 2 → E := ![x, A.trace-x]
  have diff : z 0 - z 1 = A.trace := by
    change x - (A.trace-x) = _
    rw [sub_eq_add_neg A.trace, CharTwo.neg_eq x, add_comm A.trace, ← sub_sub, sub_self, zero_sub, CharTwo.neg_eq]
  have root (j : Fin 2) : z j ^ 2 - A.trace * z j + A.det = 0 := by
    fin_cases j
    · exact hx
    · change (A.trace-x)^2 - A.trace*(A.trace-x) + A.det = 0
      linear_combination hx
  let G : Matrix (Fin 2) (Fin 2) E := Matrix.of fun i j =>
    if i = 0 then A 0 1 else z j - A 0 0
  have hd : G.det = -(A 0 1 * A.trace) := by
    rw [Matrix.det_fin_two]
    simp only [G, Matrix.of_apply, ite_true, one_ne_zero, ite_false]
    linear_combination -A 0 1 * diff
  have hu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr
    (isUnit_iff_ne_zero.mpr (by rw [hd]; exact neg_ne_zero.mpr (mul_ne_zero hb ht)))
  have eq : G * Matrix.diagonal z = A * G := by
    ext i j
    have h := root j
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [G]
    · ring
    · linear_combination h
  refine ⟨hu.unit, z, sub_ne_zero.mp (by rw [diff]; exact ht), diff, ?_⟩
  have cancel := hu.unit.mul_inv
  rw [hu.unit_spec] at cancel
  rw [hu.unit_spec, eq, Matrix.mul_assoc, cancel, Matrix.mul_one]

set_option maxHeartbeats 8000000 in
theorem Conjectures.EdgePublic.HcBadCharacteristicRootsAndVolumeTails : (by
  classical
  exact ((∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (v : AddValuation K (WithTop ℤ)) (m : ℕ) (q : ℝ), 0 < m → 1 < q →
      (p ≠ 2 → v 2 = 0) →
      ∀ (x : ℕ → K) (w : ℕ → ℤ),
      (∀ n, v (x n) = ((m+n : ℕ) : WithTop ℤ)) →
      (∀ n, v ((1 + x n)^2 - 1) = (w n : WithTop ℤ)) →
      let e : ℕ := if p = 2 then 2 else 1
      let V := fun (s : ℝ) (n : ℕ) => q ^ (s * w n - (n : ℝ))
      (∀ n, w n = (e : ℤ) * ((m:ℤ)+n)) ∧
      (∀ s : ℝ, (Summable (V s) ↔ s < (if p = 2 then 1/2 else 1))) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsFiniteMeasure μ] (f : Ω → ENNReal),
      let M := fun u : ℝ => MeasureTheory.lintegral μ (fun y => f y ^ u)
      (∀ u : ℝ, 0 < u → ∃ A : ℝ, 0 < A ∧
        M u = ENNReal.ofReal A * ∑' n, ENNReal.ofReal (V (u-1) n)) →
      ∀ u : ℝ, 0 < u → (M u < ⊤ ↔ u < (if p = 2 then 3/2 else 2))) ∧
    (∀ (r p : ℕ), (r,p) ∈ [(2,3),(4,2)] →
      let short := fun i : Fin r => i.val < r/2
      let C := fun i j : Fin r => if i = j then (2 : ℤ) else
        if i.val+1 = j.val ∨ j.val+1 = i.val then
          if short i ∧ ¬short j then -(p : ℤ) else -1 else 0
      ∀ i j : Fin r, short i → ¬short j → i.val+1 = j.val →
      C j i = -1 ∧ C i j = -(p:ℤ) ∧
      ∀ (K E : Type) [Field K] [CharP K p] [AddCommGroup E] [Module K E]
        (B : E →ₗ[K] E →ₗ[K] K) (b : E →ₗ[K] E →ₗ[K] E)
        (a a' d d' : E) (Z : Set E),
      let h := b a a'
      let k := b d d'
      a ≠ 0 → b k a = (C j i : K) • a → b h d = (C i j : K) • d →
      (∀ x y, B x y = B y x) →
      (∀ x y z, B (b x y) z = B x (b y z)) →
      Submodule.span K (insert a' Z) = ⊤ →
      (∀ z ∈ Z, ∃ (g : E ≃ₗ[K] E) (u t : K),
        (∀ x y, B (g x) (g y) = B x y) ∧ g a = u • a ∧ g z = t • z ∧ u*t ≠ 1) →
      B h k = -(1:K) * B a a' ∧ B h k = -(p : K) * B d d' ∧
      B a a' = 0 ∧ (∀ z, B a z = 0) ∧ (∃ y : E, y ≠ 0 ∧ ∀ z, B y z = 0)) ∧
    (∀ (F : Type) [Field F] [CharP F 2] (v : AddValuation F (WithTop ℤ))
      (q : ℕ), 1 < q →
      let M := Matrix (Fin 2) (Fin 2) F
      ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosed E]
        (P : MvPolynomial (Fin 2 × Fin 2) E) (D : M → F),
      let N := Matrix (Fin 2) (Fin 2) E
      let eval := fun A : N => MvPolynomial.eval (fun i => A i.1 i.2) P
      (∀ A : M, algebraMap F E (D A) = eval (A.map (algebraMap F E))) →
      (∀ (g : Nˣ) A, eval ((g : N) * A * (↑(g⁻¹) : N)) = eval A) →
      (∀ z : Fin 2 → E, z 0 ≠ z 1 → eval (Matrix.diagonal z) = (z 0 - z 1)^2) →
      let O := {x : F | 0 ≤ v x}
      let L := {A : M | ∀ i j, A i j ∈ O}
      let ball := fun (a : F) (n : ℕ) x => (n : WithTop ℤ) ≤ v (x-a)
      (∀ A : M, (∀ B : M, (A*B).trace = 0) → A = 0) ∧
      (∀ A : M, D A = A.trace^2) ∧
      ∀ [MeasurableSpace M] (μ : MeasureTheory.Measure M)
        [MeasureTheory.IsProbabilityMeasure μ],
      μ L = 1 → MeasurableSet L →
      (∀ B ∈ L, ∀ U : Set M, μ ((fun A => A+B) ⁻¹' U) = μ U) →
      (∀ n : ℕ, ∃ R : Fin (q^n) → F, (∀ i, R i ∈ O) ∧
        ∀ x ∈ O, ∃! i, ball (R i) n x) →
      (∀ a ∈ O, ∀ n, MeasurableSet {A : M | ball a n A.trace}) →
      let tail := fun n : ℕ => μ {A : M | (n : WithTop ℤ) ≤ v (D A)}
      (∀ n, ∀ a ∈ O, μ {A : M | ball a n A.trace} = ((q:ENNReal)^n)⁻¹) ∧
      (∀ n, tail n = ((q:ENNReal)^((n+1)/2))⁻¹) ∧
      (∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ k : ℕ, N ≤ 2*k ∧
        ENNReal.ofReal C * ((q:ENNReal)^(2*k))⁻¹ < tail (2*k))))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p hp K _ _ v m q hm hq h2 x w hx hw e V
    have hq0 : 0 < q := by linarith
    have he (n : ℕ) : w n = (e : ℤ) * ((m:ℤ)+n) := by
      apply WithTop.coe_injective (α := ℤ)
      rw [← hw, show (1+x n)^2-1 = (2+x n)*x n by ring, v.map_mul]
      by_cases h : p = 2
      · have z : (2 : K) = 0 := by simpa [h] using CharP.cast_eq_zero K p
        rw [z, zero_add, hx]
        simp [e, h, two_mul]
      · have lt : v 2 < v (x n) := by
          rw [h2 h, hx]
          exact_mod_cast (show 0 < m+n by omega)
        have add : v (2+x n) = v 2 := by
          refine le_antisymm (le_of_not_gt ?_) ((min_eq_left lt.le).symm.le.trans (v.map_add _ _))
          intro bad
          have hh := (lt_min bad (show v 2 < v (-x n) by rw [v.map_neg]; exact lt)).trans_le (v.map_add _ _)
          simp at hh
        rw [add, h2 h, zero_add, hx]
        simp [e, h]
    have hs (s : ℝ) : Summable (V s) ↔ s < (if p = 2 then 1/2 else 1) := by
      have eq : V s = fun n : ℕ => q ^ (s * e * m) * (q ^ (s * e - 1)) ^ n := by
        funext n
        dsimp [V]
        rw [he, ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
        push_cast
        congr 1
        ring
      rw [eq, summable_mul_left_iff (by positivity), summable_geometric_iff_norm_lt_one,
        Real.norm_of_nonneg (by positivity), Real.rpow_lt_one_iff hq0.le]
      by_cases h : p = 2 <;> simp [e, h, hq, hq0.ne', not_lt.mpr hq.le]; constructor <;> intro h' <;> linarith
    refine ⟨he, hs, ?_⟩
    intro Ω _ μ _ f M hM u hu
    obtain ⟨A, hA, h⟩ := hM u hu
    have pos (n : ℕ) : 0 ≤ V (u-1) n := (Real.rpow_pos_of_pos hq0 _).le
    rw [h]
    have iff : Summable (V (u-1)) ↔ u < (if p = 2 then 3/2 else 2) := by
      rw [hs]
      split <;> constructor <;> intro h' <;> linarith
    rw [← iff]
    constructor
    · intro fin
      have ht : ∑' n, ENNReal.ofReal (V (u-1) n) ≠ ⊤ := by
        intro ht
        rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA).ne'] at fin
        exact lt_irrefl _ fin
      simpa [ENNReal.toReal_ofReal, pos] using ENNReal.summable_toReal ht
    · intro summ
      rw [← ENNReal.ofReal_tsum_of_nonneg pos summ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · intro r p _ short C i j hi hj hij
    have ne : i ≠ j := by intro eq; exact hj (eq ▸ hi)
    have c1 : C j i = -1 := by simp [C, ne.symm, hj, hij]
    have c2 : C i j = -(p:ℤ) := by simp [C, ne, hi, hj, hij]
    refine ⟨c1, c2, ?_⟩
    intro K E _ _ _ _ B b a a' d d' Z h k ha hk hh sym inv span sep
    have e1 : B h k = -(1:K) * B a a' := by
      rw [sym, show h = b a a' from rfl, ← inv, hk, c1]
      simp
    have e2 : B h k = -(p:K) * B d d' := by
      rw [show k = b d d' from rfl, ← inv, hh, c2]
      simp
    have zero : B a a' = 0 := by
      simpa [CharP.cast_eq_zero K p] using e1.symm.trans e2
    have rad (z : E) : B a z = 0 := by
      have hz : z ∈ Submodule.span K (insert a' Z) := by rw [span]; trivial
      suffices Submodule.span K (insert a' Z) ≤ LinearMap.ker (B a) from this hz
      apply Submodule.span_le.mpr
      rintro y (rfl | hy)
      · exact zero
      obtain ⟨g,u,t,iso,ga,gy,ut⟩ := sep y hy
      have eq := iso a y
      rw [ga, gy, map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc] at eq
      exact (mul_eq_zero.mp (show (u*t-1)*B a y = 0 by rw [sub_mul, one_mul, eq, sub_self])).resolve_left (sub_ne_zero.mpr ut)
    exact ⟨e1, e2, zero, rad, a, ha, rad⟩
  · intro F _ _ v q hq M E _ _ _ P D N ev compat conj diag O L ball
    refine ⟨?_, ?_⟩
    · intro A h
      ext i j
      have hh := Matrix.trace_mul_single A j i 1
      exact (by simpa using hh.symm.trans (h (Matrix.single j i 1)) : A i j = 0)
    let _ : CharP E 2 := by
      constructor
      intro n
      rw [← CharP.cast_eq_zero_iff F 2, ← (algebraMap F E).injective.eq_iff,
        map_natCast, map_zero]
    let T : MvPolynomial (Fin 2 × Fin 2) E := MvPolynomial.X (0,0) + MvPolynomial.X (1,1)
    let U : MvPolynomial (Fin 2 × Fin 2) E := MvPolynomial.X (0,1) * T
    have poly : U * (P - T^2) = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [U, T, map_mul, map_sub, map_pow, map_zero, map_add, MvPolynomial.eval_X]
      by_cases hb : x (0,1) = 0
      · rw [hb, zero_mul, zero_mul]
      by_cases ht : x (0,0) + x (1,1) = 0
      · rw [ht, mul_zero, zero_mul]
      let A : Matrix (Fin 2) (Fin 2) E := Matrix.of fun i j => x (i,j)
      obtain ⟨g,z,hz,diff,eq⟩ := regular A hb (by rw [Matrix.trace_fin_two]; exact ht)
      have hh : ev A = A.trace^2 := by
        calc
          _ = ev ((↑g : N) * Matrix.diagonal z * (↑(g⁻¹) : N)) := congrArg ev eq.symm
          _ = _ := (conj g _).trans ((diag z hz).trans (congrArg (· ^ 2) diff))
      rw [Matrix.trace_fin_two] at hh
      exact mul_eq_zero.mpr (.inr (sub_eq_zero.mpr hh))
    have un : U ≠ 0 := by
      intro h
      have hh := congrArg (MvPolynomial.eval (fun i : Fin 2 × Fin 2 => if i.1 = 0 then (1:E) else 0)) h
      simp [U,T] at hh
    have pp := sub_eq_zero.mp ((mul_eq_zero.mp poly).resolve_left un)
    have DD (A : M) : D A = A.trace^2 := by
      apply (algebraMap F E).injective
      rw [compat]
      simp [ev, pp, T, Matrix.trace_fin_two]
    refine ⟨DD, ?_⟩
    intro ms μ prob full meas trans reps measurable tail
    have oz : (0:F) ∈ O := by change 0 ≤ v 0; rw [v.map_zero]; exact le_top
    have balls (n : ℕ) (a : F) (ha : a ∈ O) :
        μ {A : M | ball a n A.trace} = ((q:ENNReal)^n)⁻¹ := by
      let S := fun c : F => {A : M | ball c n A.trace}
      have shift (c : F) (hc : c ∈ O) : μ (S c) = μ (S 0) := by
        let B : M := Matrix.single 0 0 c
        have mem : B ∈ L := by
          intro i j
          fin_cases i <;> fin_cases j <;> simp [B, hc, oz]
        have tr : B.trace = c := by simp [B]
        have eq : (fun A => A+B) ⁻¹' S c = S 0 := by
          ext A
          change ball c n (A+B).trace ↔ ball 0 n A.trace
          rw [Matrix.trace_add, tr]
          simp [ball]
        exact (trans B mem (S c)).symm.trans (congrArg μ eq)
      obtain ⟨R,ho,cover⟩ := reps n
      let U' := fun i => S (R i) ∩ L
      have trO (A : M) (h : A ∈ L) : A.trace ∈ O := by
        change 0 ≤ v A.trace
        rw [Matrix.trace_fin_two]
        exact (le_min (h 0 0) (h 1 1)).trans (v.map_add _ _)
      have union : (⋃ i, U' i) = L := by
        ext A
        rw [Set.mem_iUnion]
        exact ⟨fun ⟨_,hi⟩ => hi.2, fun h => by
          obtain ⟨i,hi,_⟩ := cover _ (trO A h)
          exact ⟨i,hi,h⟩⟩
      have dis : Pairwise (Function.onFun Disjoint U') := by
        intro i j ne
        apply Set.disjoint_left.mpr
        intro A hi hj
        exact ne ((cover _ (trO A hi.2)).unique hi.1 hj.1)
      have aeL : ∀ᵐ A ∂μ, A ∈ L := by
        rw [ae_iff]
        change μ Lᶜ = 0
        rw [prob_compl_eq_one_sub meas, full, tsub_self]
      have same (i) : μ (U' i) = μ (S a) := by
        refine Eq.trans ?_ ((shift _ (ho i)).trans (shift a ha).symm)
        apply measure_congr
        filter_upwards [aeL] with A h
        exact and_iff_left h
      have sum := measure_iUnion (μ := μ) dis (fun i => (measurable _ (ho i) n).inter meas)
      rw [union, full, tsum_fintype] at sum
      apply ENNReal.eq_inv_of_mul_eq_one_left
      simpa [same, nsmul_eq_mul, mul_comm, S] using sum.symm
    have tails (n : ℕ) : tail n = ((q:ENNReal)^((n+1)/2))⁻¹ := by
      refine Eq.trans ?_ (balls _ _ oz)
      apply congrArg μ
      ext A
      change (n : WithTop ℤ) ≤ v (D A) ↔ ball 0 _ A.trace
      rw [DD, v.map_pow, two_nsmul]
      simp only [ball, sub_zero]
      cases v A.trace with
      | top => simp
      | coe z =>
        rw [← WithTop.coe_add, ← WithTop.coe_natCast, ← WithTop.coe_natCast, WithTop.coe_le_coe,
          WithTop.coe_le_coe]
        omega
    refine ⟨balls, tails, ?_⟩
    intro C hC N₀
    have hq' : (1:ℝ) < q := by exact_mod_cast hq
    have qp : 0 < (q:ℝ) := by linarith
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt C hq'
    let k := max j N₀
    have hk : C < (q:ℝ)^k := hj.trans_le (pow_le_pow_right₀ hq'.le (le_max_left _ _))
    refine ⟨k, by unfold k; omega, ?_⟩
    rw [tails, show (2*k+1)/2 = k by omega]
    have lt : C * ((q:ℝ)^(2*k))⁻¹ < ((q:ℝ)^k)⁻¹ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity), two_mul, pow_add,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      exact hk
    have hh := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr lt
    simpa only [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_inv_of_pos (pow_pos qp _),
      ENNReal.ofReal_pow qp.le, ENNReal.ofReal_natCast] using hh
