import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

private theorem el_flags (k : Type) [Field k] :
      let flags3 := ∀ p q : k,
        let A := (!![0,1,0; 0,0,1; q,p,0] : Matrix (Fin 3) (Fin 3) k)
        Set.Finite {x : Fin 3 → k | x 0 = 1 ∧ ∃ z : k, A.mulVec x = z • x} ∧
        ∀ (z : k) (x : Fin 3 → k),
          (A.mulVec x = z • x ↔ x = x 0 • ![1,z,z^2] ∧
            (x 0 ≠ 0 → z^3 = q+p*z))
      let flags2 := ∀ p : k,
        let A := (!![0,1; p,0] : Matrix (Fin 2) (Fin 2) k)
        Set.Finite {x : Fin 2 → k | x 0 = 1 ∧ ∃ z : k, A.mulVec x = z • x} ∧
        ∀ (z : k) (x : Fin 2 → k),
          (A.mulVec x = z • x ↔ x = x 0 • ![1,z] ∧
            (x 0 ≠ 0 → z^2 = p))
      flags3 ∧ flags2 := by
  classical
  intro flags3 flags2
  constructor
  · intro p q A
    have hiff (z : k) (x : Fin 3 → k) :
        A.mulVec x = z • x ↔ x = x 0 • ![1,z,z^2] ∧ (x 0 ≠ 0 → z^3 = q+p*z) := by
      have hrow₀ : A.mulVec x 0 = x 1 := by
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hrow₁ : A.mulVec x 1 = x 2 := by
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hrow₂ : A.mulVec x 2 = q * x 0 + p * x 1 := by
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      constructor
      · intro he
        have h₁ : x 1 = z * x 0 := hrow₀.symm.trans (congrFun he 0)
        have h₂ : x 2 = z * x 1 := hrow₁.symm.trans (congrFun he 1)
        have h₃ : q * x 0 + p * x 1 = z * x 2 := hrow₂.symm.trans (congrFun he 2)
        constructor
        · funext i
          fin_cases i
          · change x 0 = x 0 * 1
            rw [mul_one]
          · change x 1 = x 0 * z
            rw [h₁, mul_comm]
          · change x 2 = x 0 * z^2
            rw [h₂, h₁]
            ring
        · intro hn
          apply mul_right_cancel₀ hn
          calc
            z^3 * x 0 = z * x 2 := by rw [h₂, h₁]; ring
            _ = q * x 0 + p * x 1 := h₃.symm
            _ = (q + p * z) * x 0 := by rw [h₁]; ring
      · rintro ⟨hv, hz⟩
        have h₁ : x 1 = x 0 * z := congrFun hv 1
        have h₂ : x 2 = x 0 * z^2 := congrFun hv 2
        funext i
        fin_cases i
        · change A.mulVec x 0 = z * x 0
          rw [hrow₀, h₁, mul_comm]
        · change A.mulVec x 1 = z * x 1
          rw [hrow₁, h₂, h₁]
          ring
        · change A.mulVec x 2 = z * x 2
          rw [hrow₂, h₁, h₂]
          by_cases hn : x 0 = 0
          · simp [hn]
          · calc
              _ = (q + p*z) * x 0 := by ring
              _ = _ := by rw [← hz hn]; ring
    refine ⟨?_, hiff⟩
    let P : Polynomial k :=
      Polynomial.C 1 * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
      Polynomial.C (-p) * Polynomial.X + Polynomial.C (-q)
    have hp : P ≠ 0 := by
      have hd : P.natDegree = 3 :=
        Polynomial.natDegree_cubic (b := 0) (c := -p) (d := -q) (one_ne_zero : (1 : k) ≠ 0)
      intro h
      rw [h] at hd
      simp at hd
    refine (P.roots.toFinset.finite_toSet.image (fun z : k => (![1,z,z^2] : Fin 3 → k))).subset ?_
    rintro x ⟨hx, z, he⟩
    obtain ⟨hv, hz⟩ := (hiff z x).mp he
    have hn : x 0 ≠ 0 := by rw [hx]; exact one_ne_zero
    refine ⟨z, ?_, ?_⟩
    · change z ∈ P.roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      change Polynomial.eval z P = 0
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, hz hn]
      ring
    · rw [hx, one_smul] at hv
      exact hv.symm
  · intro p A
    have hiff (z : k) (x : Fin 2 → k) :
        A.mulVec x = z • x ↔ x = x 0 • ![1,z] ∧ (x 0 ≠ 0 → z^2 = p) := by
      have hrow₀ : A.mulVec x 0 = x 1 := by
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have hrow₁ : A.mulVec x 1 = p * x 0 := by
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      constructor
      · intro he
        have h₁ : x 1 = z * x 0 := hrow₀.symm.trans (congrFun he 0)
        have h₂ : p * x 0 = z * x 1 := hrow₁.symm.trans (congrFun he 1)
        constructor
        · funext i
          fin_cases i
          · change x 0 = x 0 * 1
            rw [mul_one]
          · change x 1 = x 0 * z
            rw [h₁, mul_comm]
        · intro hn
          apply mul_right_cancel₀ hn
          calc
            z^2 * x 0 = z * x 1 := by rw [h₁]; ring
            _ = p * x 0 := h₂.symm
      · rintro ⟨hv, hz⟩
        have h₁ : x 1 = x 0 * z := congrFun hv 1
        funext i
        fin_cases i
        · change A.mulVec x 0 = z * x 0
          rw [hrow₀, h₁, mul_comm]
        · change A.mulVec x 1 = z * x 1
          rw [hrow₁, h₁]
          by_cases hn : x 0 = 0
          · simp [hn]
          · rw [← hz hn]
            ring
    refine ⟨?_, hiff⟩
    let P : Polynomial k :=
      Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C (-p)
    have hp : P ≠ 0 := by
      have hd : P.natDegree = 2 :=
        Polynomial.natDegree_quadratic (b := 0) (c := -p) (one_ne_zero : (1 : k) ≠ 0)
      intro h
      rw [h] at hd
      simp at hd
    refine (P.roots.toFinset.finite_toSet.image (fun z : k => (![1,z] : Fin 2 → k))).subset ?_
    rintro x ⟨hx, z, he⟩
    obtain ⟨hv, hz⟩ := (hiff z x).mp he
    have hn : x 0 ≠ 0 := by rw [hx]; exact one_ne_zero
    refine ⟨z, ?_, ?_⟩
    · change z ∈ P.roots.toFinset
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      change Polynomial.eval z P = 0
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, hz hn]
      ring
    · rw [hx, one_smul] at hv
      exact hv.symm

private theorem el_coord {k : Type} [Field k] {n r : ℕ} (μ : Fin r → Fin n → ℤ)
    (a : Fin n → k) (ha : ∀ m, (∑ i, μ m i • a i) = 0) (j : Fin n)
    (hj : (fun i => if i = j then (1 : ℤ) else 0) ∈ AddSubgroup.closure (Set.range μ)) :
    a j = 0 := by
  let f : (Fin n → ℤ) →+ k :=
    { toFun := fun x => ∑ i, x i • a i
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib] }
  let H : AddSubgroup (Fin n → ℤ) :=
    { carrier := {x | f x = 0}, zero_mem' := map_zero f, add_mem' := by
        intro x y hx hy
        change f x = 0 at hx
        change f y = 0 at hy
        change f (x+y) = 0
        rw [map_add, hx, hy, zero_add]
      neg_mem' := by
        intro x hx
        change f x = 0 at hx
        change f (-x) = 0
        rw [map_neg, hx, neg_zero] }
  have hsub : AddSubgroup.closure (Set.range μ) ≤ H := by
    apply (AddSubgroup.closure_le H).mpr
    rintro _ ⟨m, rfl⟩
    exact ha m
  have hz : (∑ i : Fin n, (if i = j then (1 : ℤ) else 0) • a i) = 0 := hsub hj
  rw [Finset.sum_eq_single j] at hz
  · simpa using hz
  · intro i _ hi
    simp [hi]
  · simp

private theorem el_test :
    ∀ (k : Type) [Field k]
      (mu6 : Fin 2 → Fin 6 → ℤ) (mu7 : Fin 4 → Fin 7 → ℤ),
      let central6 := fun x : Fin 6 → ℤ =>
        2*x 2 = x 0+x 3 ∧ 2*x 3 = x 2 ∧ 2*x 4 = x 0+x 5 ∧ 2*x 5 = x 4
      let central7 := fun x : Fin 7 → ℤ =>
        2*x 1 = x 0 ∧ 2*x 4 = x 0+x 5 ∧ 2*x 6 = x 5
      let Spec := (Fin 6 → k) ⊕ (Fin 7 → k)
      let nil := fun x : Spec => Sum.elim (fun a => a = 0) (fun a => a = 0) x
      let six := fun (a : Fin 6 → k) (i j : Fin 3) =>
        a 0 + ![0,a 2,a 2+a 3] i + ![0,a 4,a 4+a 5] j
      let seven := fun (a : Fin 7 → k) (u : Bool) (i j : Fin 2) =>
        if u then a 5 + ![0,a 4] i + ![0,a 6] j
        else a 0 + ![0,a 1] i + ![0,a 4] j
      let tested := fun x : Spec =>
        Sum.elim
          (fun a => (∀ i j, six a i j = 0) ∧
            ∀ m, six a 0 0 + ∑ i, mu6 m i • a i = 0)
          (fun a => (∀ u i j, seven a u i j = 0) ∧
            ∀ m, seven a false 0 0 + ∑ i, mu7 m i • a i = 0) x
      (∀ x, (central6 x → x ∈ AddSubgroup.closure (Set.range mu6))) →
      (∀ x, (central7 x → x ∈ AddSubgroup.closure (Set.range mu7))) →
      (∀ x, tested x → nil x) := by
  intro k _ mu6 mu7 central6 central7 Spec nil six seven tested hc6 hc7 x hx
  cases x with
  | inl a =>
    change a = 0
    change (∀ i j, six a i j = 0) ∧ (∀ m, six a 0 0 + ∑ i, mu6 m i • a i = 0) at hx
    obtain ⟨hs, hm⟩ := hx
    have ha (m : Fin 2) : (∑ i, mu6 m i • a i) = 0 := by
      have he := hm m
      rw [hs 0 0, zero_add] at he
      exact he
    have h0 : a 0 = 0 := by simpa using (show a 0 + 0 + 0 = 0 from hs 0 0)
    have h1 : a 1 = 0 := el_coord mu6 a ha 1
      (hc6 (fun i => if i = 1 then 1 else 0) (by dsimp only [central6]; decide))
    have h2 : a 2 = 0 := by simpa [h0] using (show a 0 + a 2 + 0 = 0 from hs 1 0)
    have h3 : a 3 = 0 := by
      simpa [h0, h2] using (show a 0 + (a 2 + a 3) + 0 = 0 from hs 2 0)
    have h4 : a 4 = 0 := by simpa [h0] using (show a 0 + 0 + a 4 = 0 from hs 0 1)
    have h5 : a 5 = 0 := by
      simpa [h0, h4] using (show a 0 + 0 + (a 4 + a 5) = 0 from hs 0 2)
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  | inr a =>
    change a = 0
    change (∀ u i j, seven a u i j = 0) ∧
      (∀ m, seven a false 0 0 + ∑ i, mu7 m i • a i = 0) at hx
    obtain ⟨hs, hm⟩ := hx
    have ha (m : Fin 4) : (∑ i, mu7 m i • a i) = 0 := by
      have he := hm m
      rw [hs false 0 0, zero_add] at he
      exact he
    have h0 : a 0 = 0 := by simpa using (show a 0 + 0 + 0 = 0 from hs false 0 0)
    have h1 : a 1 = 0 := by simpa [h0] using (show a 0 + a 1 + 0 = 0 from hs false 1 0)
    have h2 : a 2 = 0 := el_coord mu7 a ha 2
      (hc7 (fun i => if i = 2 then 1 else 0) (by dsimp only [central7]; decide))
    have h3 : a 3 = 0 := el_coord mu7 a ha 3
      (hc7 (fun i => if i = 3 then 1 else 0) (by dsimp only [central7]; decide))
    have h4 : a 4 = 0 := by simpa [h0] using (show a 0 + 0 + a 4 = 0 from hs false 0 1)
    have h5 : a 5 = 0 := by simpa using (show a 5 + 0 + 0 = 0 from hs true 0 0)
    have h6 : a 6 = 0 := by simpa [h5] using (show a 5 + 0 + a 6 = 0 from hs true 0 1)
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6

private theorem el_vacuum (E : Type) [Field E] [CharZero E]
    (Y I : Type) [Fintype I] (N : Y → Prop) :
      let V := fun n : ℕ => Fin n → E
      let slice := fun a b c d : ℕ =>
        ∃ (f : V a →ₗ[E] V b) (g : V b →ₗ[E] V c) (h : V c →ₗ[E] V d),
          LinearMap.range f = LinearMap.ker g ∧ LinearMap.range g = LinearMap.ker h
      ∀ (d n r : ℕ) (o : Y)
        (st : I → Y → ℤ → ℕ) (cost comp : I → ℤ → ℕ)
        (epsilon : I → ℕ) (offset : I → ℤ)
        (ambient cone sumTest vacuum : I → ℤ → ℕ)
        (a b err : ℤ → ℕ) (cmp : ∀ i, V (a i) →ₗ[E] V (b i)),
        (∀ q x i, (0 < st q x i → N x)) →
        (∀ q i, (-(d : ℤ) < i → st q o i = 0) ∧
          (i < (d : ℤ) → cost q i = 0)) →
        ((∀ q x i, (0 < st q x i → N x)) →
          ∀ q i, cost q i = st q o (i-2*d) ∧ comp q i = st q o (i-2*d)) →
        (∀ q i, ambient q i = 0) →
        (∀ q i, slice (ambient q i) (cone q i) (comp q i) (ambient q (i+1))) →
        (∀ q i, let j := i - (n : ℤ) + (epsilon q : ℤ) - 1
          cone q i = sumTest q j + sumTest q (j-1)) →
        (∀ q i, sumTest q i = vacuum q (i+1-(r : ℤ)-(epsilon q : ℤ))) →
        (∀ i, err i ≤ ∑ q, vacuum q (i-offset q)) →
        (∀ i, ∃ (u : V (err (i-1)) →ₗ[E] V (a i)) (v : V (b i) →ₗ[E] V (err i)),
          LinearMap.range u = LinearMap.ker (cmp i) ∧
          LinearMap.range (cmp i) = LinearMap.ker v) →
        (∀ q x i, (0 < st q x i → N x)) ∧
        (∀ q i, comp q i = vacuum q (i-(n : ℤ)-r) +
          vacuum q (i-(n : ℤ)-r-1)) ∧
        (∀ q i, st q o i = 0 ∧ comp q i = 0 ∧ vacuum q i = 0) ∧
        ∀ i, Function.Bijective (cmp i) := by
  classical
  intro V slice d n r o st cost comp epsilon offset ambient cone sumTest vacuum a b err cmp
  intro hN hbound hshift hamb hslice hcone htest herr hcmp
  have hbij {i j l m : ℕ} (f : V i →ₗ[E] V j) (g : V j →ₗ[E] V l) (h : V l →ₗ[E] V m)
      (hfg : LinearMap.range f = LinearMap.ker g)
      (hgh : LinearMap.range g = LinearMap.ker h)
      (hi : i = 0) (hm : m = 0) : Function.Bijective g := by
    constructor
    · intro x y he
      have hxy : x - y ∈ LinearMap.range f := by
        rw [hfg, LinearMap.mem_ker, map_sub, he, sub_self]
      obtain ⟨z, hz⟩ := hxy
      have hz0 : z = 0 := by
        funext t
        have ht := t.isLt
        omega
      apply sub_eq_zero.mp
      rw [← hz, hz0, map_zero]
    · intro x
      apply LinearMap.mem_range.mp
      rw [hgh, LinearMap.mem_ker]
      funext t
      have ht := t.isLt
      omega
  have hdim (q : I) (i : ℤ) : cone q i = comp q i := by
    obtain ⟨f, g, h, hfg, hgh⟩ := hslice q i
    have hg := hbij f g h hfg hgh (hamb q i) (hamb q (i+1))
    simpa [V] using (LinearEquiv.ofBijective g hg).finrank_eq
  have hform (q : I) (i : ℤ) :
      comp q i = vacuum q (i - (n : ℤ) - r) + vacuum q (i - (n : ℤ) - r - 1) := by
    let j := i - (n : ℤ) + (epsilon q : ℤ) - 1
    have hj : j + 1 - (r : ℤ) - (epsilon q : ℤ) = i - (n : ℤ) - r := by
      unfold j
      omega
    have hj' : j - 1 + 1 - (r : ℤ) - (epsilon q : ℤ) = i - (n : ℤ) - r - 1 := by
      unfold j
      omega
    calc
      _ = cone q i := (hdim q i).symm
      _ = sumTest q j + sumTest q (j-1) := hcone q i
      _ = _ := by rw [htest q j, htest q (j-1), hj, hj']
  have hoff (q : I) (i : ℤ) (hi : i ≠ (d : ℤ)) : comp q i = 0 := by
    obtain ⟨hc, hs⟩ := hshift hN q i
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact hs.trans (hc.symm.trans ((hbound q i).2 hlt))
    · exact hs.trans ((hbound q (i-2*d)).1 (by omega))
  have hvac (q : I) (i : ℤ) : vacuum q i = 0 := by
    let j := i + (n : ℤ) + r
    by_cases hj : j = (d : ℤ)
    · have he := hform q (j+1)
      have hk : j + 1 - (n : ℤ) - r - 1 = i := by unfold j; omega
      rw [hoff q (j+1) (by omega), hk] at he
      omega
    · have he := hform q j
      have hk : j - (n : ℤ) - r = i := by unfold j; omega
      rw [hoff q j hj, hk] at he
      omega
  have hcomp (q : I) (i : ℤ) : comp q i = 0 := by
    simp [hform, hvac]
  have hst (q : I) (i : ℤ) : st q o i = 0 := by
    have he := (hshift hN q (i + 2 * d)).2
    have hj : i + 2 * d - 2 * d = i := by omega
    rw [hcomp, hj] at he
    exact he.symm
  have herr0 (i : ℤ) : err i = 0 := by
    simpa [hvac] using herr i
  refine ⟨hN, hform, fun q i => ⟨hst q i, hcomp q i, hvac q i⟩, ?_⟩
  intro i
  obtain ⟨u, v, hu, hv⟩ := hcmp i
  exact hbij u (cmp i) v hu hv (herr0 (i-1)) (herr0 i)
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.EllipticLeviMinusculeShiftsAndVacuumSpecialization : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [Field E] [CharZero E]
      (Y I : Type) [Fintype I]
      (mu6 : Fin 2 → Fin 6 → ℤ) (mu7 : Fin 4 → Fin 7 → ℤ),
      let central6 := fun x : Fin 6 → ℤ =>
        2*x 2 = x 0+x 3 ∧ 2*x 3 = x 2 ∧ 2*x 4 = x 0+x 5 ∧ 2*x 5 = x 4
      let central7 := fun x : Fin 7 → ℤ =>
        2*x 1 = x 0 ∧ 2*x 4 = x 0+x 5 ∧ 2*x 6 = x 5
      let flags3 := ∀ p q : k,
        let A := (!![0,1,0; 0,0,1; q,p,0] : Matrix (Fin 3) (Fin 3) k)
        Set.Finite {x : Fin 3 → k | x 0 = 1 ∧ ∃ z : k, A.mulVec x = z • x} ∧
        ∀ (z : k) (x : Fin 3 → k),
          (A.mulVec x = z • x ↔ x = x 0 • ![1,z,z^2] ∧
            (x 0 ≠ 0 → z^3 = q+p*z))
      let flags2 := ∀ p : k,
        let A := (!![0,1; p,0] : Matrix (Fin 2) (Fin 2) k)
        Set.Finite {x : Fin 2 → k | x 0 = 1 ∧ ∃ z : k, A.mulVec x = z • x} ∧
        ∀ (z : k) (x : Fin 2 → k),
          (A.mulVec x = z • x ↔ x = x 0 • ![1,z] ∧
            (x 0 ≠ 0 → z^2 = p))
      let Spec := (Fin 6 → k) ⊕ (Fin 7 → k)
      let nil := fun x : Spec => Sum.elim (fun a => a = 0) (fun a => a = 0) x
      let six := fun (a : Fin 6 → k) (i j : Fin 3) =>
        a 0 + ![0,a 2,a 2+a 3] i + ![0,a 4,a 4+a 5] j
      let seven := fun (a : Fin 7 → k) (u : Bool) (i j : Fin 2) =>
        if u then a 5 + ![0,a 4] i + ![0,a 6] j
        else a 0 + ![0,a 1] i + ![0,a 4] j
      let tested := fun x : Spec =>
        Sum.elim
          (fun a => (∀ i j, six a i j = 0) ∧
            ∀ m, six a 0 0 + ∑ i, mu6 m i • a i = 0)
          (fun a => (∀ u i j, seven a u i j = 0) ∧
            ∀ m, seven a false 0 0 + ∑ i, mu7 m i • a i = 0) x
      let V := fun n : ℕ => Fin n → E
      let slice := fun a b c d : ℕ =>
        ∃ (f : V a →ₗ[E] V b) (g : V b →ₗ[E] V c) (h : V c →ₗ[E] V d),
          LinearMap.range f = LinearMap.ker g ∧ LinearMap.range g = LinearMap.ker h
      (∀ x, (central6 x → x ∈ AddSubgroup.closure (Set.range mu6))) →
      (∀ x, (central7 x → x ∈ AddSubgroup.closure (Set.range mu7))) →
      flags3 ∧ flags2 ∧ (∀ x, tested x → nil x) ∧
      ∀ (d n r : ℕ) (o : Y) (spec : Y → Spec)
        (st : I → Y → ℤ → ℕ) (cost comp : I → ℤ → ℕ)
        (epsilon : I → ℕ) (offset : I → ℤ)
        (ambient cone sumTest vacuum : I → ℤ → ℕ)
        (a b err : ℤ → ℕ) (cmp : ∀ i, V (a i) →ₗ[E] V (b i)),
        (flags3 → flags2 → ∀ q x i, (0 < st q x i → tested (spec x))) →
        (∀ q i, (-(d : ℤ) < i → st q o i = 0) ∧
          (i < (d : ℤ) → cost q i = 0)) →
        ((∀ q x i, (0 < st q x i → nil (spec x))) →
          ∀ q i, cost q i = st q o (i-2*d) ∧ comp q i = st q o (i-2*d)) →
        (∀ q i, ambient q i = 0) →
        (∀ q i, slice (ambient q i) (cone q i) (comp q i) (ambient q (i+1))) →
        (∀ q i, let j := i - (n : ℤ) + (epsilon q : ℤ) - 1
          cone q i = sumTest q j + sumTest q (j-1)) →
        (∀ q i, sumTest q i = vacuum q (i+1-(r : ℤ)-(epsilon q : ℤ))) →
        (∀ i, err i ≤ ∑ q, vacuum q (i-offset q)) →
        (∀ i, ∃ (u : V (err (i-1)) →ₗ[E] V (a i)) (v : V (b i) →ₗ[E] V (err i)),
          LinearMap.range u = LinearMap.ker (cmp i) ∧
          LinearMap.range (cmp i) = LinearMap.ker v) →
        (∀ q x i, (0 < st q x i → nil (spec x))) ∧
        (∀ q i, comp q i = vacuum q (i-(n : ℤ)-r) +
          vacuum q (i-(n : ℤ)-r-1)) ∧
        (∀ q i, st q o i = 0 ∧ comp q i = 0 ∧ vacuum q i = 0) ∧
        ∀ i, Function.Bijective (cmp i)) := by
  classical
  intro k E _ _ _ Y I _ mu6 mu7 central6 central7 flags3 flags2 Spec nil six seven tested V slice h6 h7
  obtain ⟨hf3,hf2⟩ := el_flags k
  have ht : ∀ x, tested x → nil x := el_test k mu6 mu7 h6 h7
  refine ⟨hf3,hf2,ht,?_⟩
  intro d n r o spec st cost comp epsilon offset ambient cone sumTest vacuum a b err cmp h
  exact el_vacuum E Y I (fun x => nil (spec x)) d n r o st cost comp epsilon offset
    ambient cone sumTest vacuum a b err cmp (fun q x i hi => ht _ (h hf3 hf2 q x i hi))
