import Conjectures.Goldbach.MixedSumGapPacking.ReciprocalSelection

/-!
把每条边的两项仿射禁式，或一项带任意低次项的二次禁式，变成可相乘的证书。
同一对顶点可以出现多条边，每条边只消耗两端各一份列表余量。
-/

open Finset MvPolynomial
noncomputable section
namespace MixedSumGapPackingReciprocalSelection

variable {V R : Type} [CommRing R]
variable {d e : V →₀ ℕ} {w : V → R} {P Q : (V → R) → Prop}

/-- 求值非零时强制谓词成立。用这个接口合并局部条件，无需在外部写出整张图的多项式。 -/
def Safe (w : V → R) (d : V →₀ ℕ) (P : (V → R) → Prop) : Prop :=
  ∃ p, Certificate w d p ∧ ∀ x, eval x p ≠ 0 → P x

theorem Safe.mono (h : Safe w d P) (h' : ∀ x, P x → Q x) : Safe w d Q := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, fun x hx => h' x (h x hx)⟩

theorem Safe.and [IsDomain R] (h : Safe w d P) (k : Safe w e Q) :
    Safe w (d+e) (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨q, hq, k⟩ := k
  refine ⟨p*q, hp.mul hq, ?_⟩
  intro x hx
  rw [map_mul] at hx
  exact ⟨h x (left_ne_zero_of_mul hx), k x (right_ne_zero_of_mul hx)⟩

theorem Safe.all [IsDomain R] {E : Type} (s : Finset E)
    (cost : E → V →₀ ℕ) (rel : E → (V → R) → Prop)
    (h : ∀ i ∈ s, Safe w (cost i) (rel i)) :
    Safe w (∑ i ∈ s, cost i) (fun x => ∀ i ∈ s, rel i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, fun _ _ i hi => by simp at hi⟩
    simpa using (Certificate.one w)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    apply ((h i (mem_insert_self _ _)).and (ih fun j hj => h j (mem_insert_of_mem hj))).mono
    intro x hx j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hx.1
    · exact hx.2 j hj

theorem Safe.choose [Finite V] [LinearOrder R] [IsStrictOrderedRing R]
    (h : Safe w d P) (hw : ∀ i, 0 < w i)
    (S : V → Finset R) (hs : ∀ i, d i < (S i).card) :
    ∃ x, (∀ i, x i ∈ S i) ∧ P x := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨x, hx, he⟩ := hp.select hw S hs
  exact ⟨x, hx, h x he⟩

/-- 一条边在两个端点各记一次。 -/
def incidence (i j : V) : V →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1

@[simp] theorem degree_incidence (i j : V) : Finsupp.degree (incidence i j) = 2 := by
  simp [incidence]

def linear (i j : V) (a b : R) : MvPolynomial V R := C a * X i + C b * X j

theorem linear_ne {i j : V} (hij : i ≠ j) {a : R} (ha : a ≠ 0) (b : R) :
    linear i j a b ≠ 0 := by
  classical
  intro h
  have he := congrArg (eval (fun k => if k = i then (1 : R) else 0)) h
  simp [linear, hij.symm, ha] at he

theorem linear_le [Nontrivial R] (i j : V) (a b : R) :
    (linear i j a b).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_mul _ _).trans (by simp)) ((totalDegree_mul _ _).trans (by simp))

theorem linear_dual (w : V → R) (i j : V) (a b : R) :
    Dual w (incidence i j) (linear i j a b) (linear j i (w j * a) (w i * b)) := by
  refine ⟨Bool, inferInstance, fun t => Finsupp.single (if t then i else j) 1,
    fun t => Finsupp.single (if t then j else i) 1, fun t => if t then a else b,
    ?_, ?_, ?_⟩
  · intro t
    cases t <;> simp [incidence, add_comm]
  · unfold linear
    rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
    simp
  · unfold linear
    rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
    simp

/-- 二次禁式可加任意仿射误差。 -/
theorem quadratic [Nontrivial R] (w : V → R) {i j : V} (hij : i ≠ j)
    {a : R} (ha : a ≠ 0) (b : R) (r : MvPolynomial V R) (hr : r.totalDegree < 2) :
    Safe w (incidence i j) (fun x =>
      (a*x i + b*x j)*(w j*a*x j + w i*b*x i) + eval x r ≠ 0) := by
  let f := linear i j a b
  let g := linear j i (w j * a) (w i * b)
  refine ⟨f*g + r, ⟨f, g, linear_dual w i j a b, linear_ne hij ha b, ?_⟩, ?_⟩
  · rw [degree_incidence]
    exact Top.of_lower ((totalDegree_mul _ _).trans
      (Nat.add_le_add (linear_le _ _ _ _) (linear_le _ _ _ _))) hr
  · intro x hx
    simpa [f, g, linear] using hx

/-- 一对仿射禁式的常数项彼此独立，第一式与第二式的系数按顶点权重互换。 -/
theorem affine_pair [Nontrivial R] (w : V → R) {i j : V} (hij : i ≠ j)
    {a : R} (ha : a ≠ 0) (b u v : R) :
    Safe w (incidence i j) (fun x =>
      a*x i + b*x j ≠ u ∧ w j*a*x j + w i*b*x i ≠ v) := by
  let f := linear i j a b
  let g := linear j i (w j * a) (w i * b)
  refine ⟨(f + C (-u)) * (g + C (-v)),
    ⟨f, g, linear_dual w i j a b, linear_ne hij ha b, ?_⟩, ?_⟩
  · rw [degree_incidence]
    exact (Top.of_lower (linear_le _ _ _ _) (show (C (-u) : MvPolynomial V R).totalDegree < 1 by
      simp)).mul (Top.of_lower (linear_le _ _ _ _) (by simp))
  · intro x hx
    rw [map_mul] at hx
    constructor
    · intro he
      apply left_ne_zero_of_mul hx
      simp [f, linear, he]
    · intro he
      apply right_ne_zero_of_mul hx
      simp [g, linear, he]

/-- 允许平行边、任意偏移、不同斜率的列表选择结论。 -/
theorem graph [Finite V] [LinearOrder R] [IsStrictOrderedRing R]
    {E : Type} (edges : Finset E) (l r : E → V) (h : ∀ e ∈ edges, l e ≠ r e)
    (a b u v : E → R) (ha : ∀ e ∈ edges, a e ≠ 0)
    (w : V → R) (hw : ∀ i, 0 < w i) (S : V → Finset R)
    (hs : ∀ i, (∑ e ∈ edges, incidence (l e) (r e)) i < (S i).card) :
    ∃ x : V → R, (∀ i, x i ∈ S i) ∧ ∀ e ∈ edges,
      a e*x (l e) + b e*x (r e) ≠ u e ∧
      w (r e)*a e*x (r e) + w (l e)*b e*x (l e) ≠ v e := by
  refine Safe.choose ?_ hw S hs
  apply Safe.all edges (fun e => incidence (l e) (r e)) (fun e x =>
    a e*x (l e) + b e*x (r e) ≠ u e ∧
    w (r e)*a e*x (r e) + w (l e)*b e*x (l e) ≠ v e)
  exact fun e he => affine_pair w (h e he) (ha e he) _ _ _

end MixedSumGapPackingReciprocalSelection
