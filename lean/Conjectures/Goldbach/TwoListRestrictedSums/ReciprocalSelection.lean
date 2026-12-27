import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
指数互补的两组多项式给出列表选择证书。低次项可以任意改变。
互补关系在相乘后保持，因此每个局部条件可以单独核验。
-/

open Finset MvPolynomial
noncomputable section
namespace TwoListRestrictedSumsReciprocalSelection

variable {V R : Type} [CommRing R]

/-- 把每个变量按给定比例缩放时，单项式得到的乘数。 -/
def scale (w : V → R) (a : V →₀ ℕ) : R := a.prod fun i k => w i ^ k

@[simp] theorem scale_zero (w : V → R) : scale w 0 = 1 := Finsupp.prod_zero_index

@[simp] theorem scale_single (w : V → R) (i : V) (k : ℕ) :
    scale w (Finsupp.single i k) = w i ^ k :=
  Finsupp.prod_single_index (by simp)

theorem scale_add (w : V → R) (a b : V →₀ ℕ) :
    scale w (a+b) = scale w a * scale w b :=
  Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _)

/-- 两端按同一批项展开，每对指数恰好相加成指定向量。允许重复指数。 -/
def Dual (w : V → R) (d : V →₀ ℕ) (f g : MvPolynomial V R) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a b : I → V →₀ ℕ) (c : I → R),
    (∀ i, a i + b i = d) ∧
    f = ∑ i, monomial (a i) (c i) ∧
    g = ∑ i, monomial (b i) (scale w (b i) * c i)

variable {w : V → R} {d e : V →₀ ℕ} {f g p q : MvPolynomial V R}

theorem Dual.one (w : V → R) : Dual w 0 1 1 := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun _ => 0, fun _ => 1, ?_, ?_, ?_⟩ <;>
    simp [monomial_zero']

theorem Dual.mul (h : Dual w d f g) (k : Dual w e p q) :
    Dual w (d+e) (f*p) (g*q) := by
  obtain ⟨I, iI, a, b, c, hab, rfl, rfl⟩ := h
  obtain ⟨J, iJ, u, v, z, huv, rfl, rfl⟩ := k
  refine ⟨I × J, inferInstance, fun t => a t.1 + u t.2,
    fun t => b t.1 + v t.2, fun t => c t.1 * z t.2, ?_, ?_, ?_⟩
  · intro t
    rw [add_add_add_comm, hab, huv]
  · rw [sum_mul, Fintype.sum_prod_type]
    simp only [mul_sum, monomial_mul_monomial]
  · rw [sum_mul, Fintype.sum_prod_type]
    simp only [mul_sum, monomial_mul_monomial, scale_add]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_mul_mul_comm]

theorem Dual.coeff (h : Dual w d f g) {a b : V →₀ ℕ} (hab : a+b = d) :
    g.coeff b = scale w b * f.coeff a := by
  classical
  obtain ⟨I, iI, u, v, c, huv, rfl, rfl⟩ := h
  rw [coeff_sum, coeff_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_monomial, coeff_monomial]
  have heq : v i = b ↔ u i = a := by
    constructor
    · intro hv
      exact add_right_cancel (show u i + b = a + b by rw [← hv, huv, hv, hab])
    · intro hu
      exact add_left_cancel (show a + v i = a + b by rw [← hu, huv, hu, hab])
  by_cases hi : v i = b
  · rw [ite_eq_left hi, ite_eq_left (heq.mp hi), hi]
  · rw [ite_eq_right hi, ite_eq_right (mt heq.mpr hi), mul_zero]

/-- 求和限制在互补的指数上。此式也可在有限域中用作直接检验。 -/
theorem Dual.coeff_mul_eq [DecidableEq V] (h : Dual w d f g) :
    (f*g).coeff d = ∑ t ∈ antidiagonal d, scale w t.2 * (f.coeff t.1)^2 := by
  rw [coeff_mul]
  apply sum_congr rfl
  intro t ht
  rw [h.coeff (mem_antidiagonal.mp ht)]
  ring

theorem Dual.coeff_pos [LinearOrder R] [IsStrictOrderedRing R]
    (h : Dual w d f g) (hw : ∀ i, 0 < w i) (hf : f ≠ 0) :
    0 < (f*g).coeff d := by
  classical
  have hpos (a : V →₀ ℕ) : 0 < scale w a := by
    unfold scale Finsupp.prod
    exact prod_pos fun i _ => pow_pos (hw i) _
  rw [h.coeff_mul_eq]
  refine sum_pos' (fun t _ => mul_nonneg (hpos _).le (sq_nonneg _)) ?_
  obtain ⟨m, hm⟩ := support_nonempty.mpr hf
  have hm' := mem_support_iff.mp hm
  obtain ⟨I, iI, u, v, c, huv, hf', _⟩ := h
  have hex : ∃ i, u i = m := by
    by_contra! hnone
    apply hm'
    rw [hf', coeff_sum]
    exact sum_eq_zero fun i _ => by rw [coeff_monomial, ite_eq_right (hnone i)]
  obtain ⟨i, rfl⟩ := hex
  exact ⟨(u i, v i), mem_antidiagonal.mpr (huv i), mul_pos (hpos _) (sq_pos_of_ne_zero hm')⟩

/-- 只比较第 n 层，另记下两边都没有更高次项。 -/
structure Top (n : ℕ) (p f : MvPolynomial V R) : Prop where
  left : p.totalDegree ≤ n
  right : f.totalDegree ≤ n
  same : ∀ a : V →₀ ℕ, Finsupp.degree a = n → p.coeff a = f.coeff a

variable {m n : ℕ}

theorem Top.one : Top 0 (1 : MvPolynomial V R) 1 :=
  ⟨by simp, by simp, fun _ _ => rfl⟩

theorem Top.mul (h : Top m p f) (k : Top n q g) : Top (m+n) (p*q) (f*g) := by
  classical
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.left k.left),
    (totalDegree_mul _ _).trans (Nat.add_le_add h.right k.right), ?_⟩
  intro a ha
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro t ht
  have ht' : Finsupp.degree t.1 + Finsupp.degree t.2 = m+n := by
    rw [← map_add, mem_antidiagonal.mp ht, ha]
  have zero {x : V →₀ ℕ} {r : MvPolynomial V R} {b : ℕ}
      (hr : r.totalDegree ≤ b) (hx : b < Finsupp.degree x) : r.coeff x = 0 :=
    coeff_eq_zero_of_totalDegree_lt (by rw [← Finsupp.degree_apply]; exact hr.trans_lt hx)
  rcases lt_trichotomy (Finsupp.degree t.1) m with hl | he | hg
  · have hh : n < Finsupp.degree t.2 := by omega
    rw [zero k.left hh, zero k.right hh, mul_zero, mul_zero]
  · rw [h.same _ he, k.same _ (by omega)]
  · rw [zero h.left hg, zero h.right hg, zero_mul, zero_mul]

theorem Top.of_lower {r : MvPolynomial V R} (hf : f.totalDegree ≤ n)
    (hr : r.totalDegree < n) : Top n (f+r) f := by
  refine ⟨(totalDegree_add _ _).trans (max_le hf hr.le), hf, ?_⟩
  intro a ha
  change f.coeff a + r.coeff a = f.coeff a
  rw [coeff_eq_zero_of_totalDegree_lt (f := r) (d := a)
    (by rw [← Finsupp.degree_apply, ha]; exact hr), add_zero]

/-- 可相乘的局部证书。它不要求展开全图多项式。 -/
def Certificate (w : V → R) (d : V →₀ ℕ) (p : MvPolynomial V R) : Prop :=
  ∃ f g, Dual w d f g ∧ f ≠ 0 ∧ Top (Finsupp.degree d) p (f*g)

theorem Certificate.one [Nontrivial R] (w : V → R) : Certificate w 0 1 := by
  refine ⟨1, 1, Dual.one w, one_ne_zero, ?_⟩
  simpa only [map_zero, one_mul] using (Top.one (V := V) (R := R))

theorem Certificate.mul [IsDomain R] (h : Certificate w d p)
    (k : Certificate w e q) : Certificate w (d+e) (p*q) := by
  obtain ⟨a, b, hab, ha, hp⟩ := h
  obtain ⟨u, v, huv, hu, hq⟩ := k
  exact ⟨a*u, b*v, hab.mul huv, mul_ne_zero ha hu, by
    rw [map_add, mul_mul_mul_comm]; exact hp.mul hq⟩

theorem Certificate.prod [IsDomain R] {E : Type} (s : Finset E)
    (r : E → MvPolynomial V R) (cost : E → V →₀ ℕ)
    (h : ∀ i ∈ s, Certificate w (cost i) (r i)) :
    Certificate w (∑ i ∈ s, cost i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Certificate.one w)
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Certificate.coeff_pos [LinearOrder R] [IsStrictOrderedRing R]
    (h : Certificate w d p) (hw : ∀ i, 0 < w i) : 0 < p.coeff d := by
  obtain ⟨a, b, hab, ha, hp⟩ := h
  rw [hp.same _ rfl]
  exact hab.coeff_pos hw ha

/-- 从度数上界与单个系数证书选点，允许使用任意整环。 -/
theorem select_of_coeff [Finite V] [IsDomain R] (hd : p.totalDegree ≤ Finsupp.degree d)
    (hp : p.coeff d ≠ 0) (S : V → Finset R) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → R, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  have hl : Finsupp.degree d ≤ p.totalDegree := by
    exact le_totalDegree (mem_support_iff.mpr hp)
  exact combinatorial_nullstellensatz_exists_eval_ne_zero p d hp (le_antisymm hd hl) S hs

theorem Certificate.select [Finite V] [LinearOrder R] [IsStrictOrderedRing R]
    (h : Certificate w d p) (hw : ∀ i, 0 < w i)
    (S : V → Finset R) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → R, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  have hp := (h.coeff_pos hw).ne'
  obtain ⟨_, _, _, _, ht⟩ := h
  exact select_of_coeff ht.left hp S hs

end TwoListRestrictedSumsReciprocalSelection
