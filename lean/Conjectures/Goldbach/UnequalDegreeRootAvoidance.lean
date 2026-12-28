import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

section
open Finset MvPolynomial
noncomputable section
namespace ReciprocalSelection

variable {V R : Type} [CommRing R]

def scale (w : V → R) (a : V →₀ ℕ) : R := a.prod fun i k => w i ^ k

@[simp] theorem scale_zero (w : V → R) : scale w 0 = 1 := Finsupp.prod_zero_index

@[simp] theorem scale_single (w : V → R) (i : V) (k : ℕ) :
    scale w (Finsupp.single i k) = w i ^ k :=
  Finsupp.prod_single_index (by simp)

theorem scale_add (w : V → R) (a b : V →₀ ℕ) :
    scale w (a+b) = scale w a * scale w b :=
  Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _)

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

end ReciprocalSelection
end
end

section
open Equiv Equiv.Perm Matrix Finset
noncomputable section
namespace PairMoment

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]

abbrev Slot (I : Type) := I × Bool

def turn (b : Bool) : Perm Bool := if b then swap false true else 1

theorem turn_false (b : Bool) : turn b false = b := by cases b <;> decide
theorem turn_true (b : Bool) : turn b true = !b := by cases b <;> decide

def transport (p : Perm I × (I → Bool)) : Perm (Slot I) :=
  (prodCongrLeft (fun _ : Bool => p.1)) *
  (prodCongrRight (fun i => turn (p.2 i)))

omit [Fintype I] [DecidableEq I] in
theorem transport_left (p : Perm I × (I → Bool)) (i : I) :
    transport p (i,false) = (p.1 i, p.2 i) := by
  simp [transport, mul_apply, turn_false]

omit [Fintype I] [DecidableEq I] in
theorem transport_right (p : Perm I × (I → Bool)) (i : I) :
    transport p (i,true) = (p.1 i, !p.2 i) := by
  simp [transport, mul_apply, turn_true]

omit [Fintype I] [DecidableEq I] in
theorem transport_injective : Function.Injective (transport (I := I)) := by
  intro p q h
  have he (i : I) := congrArg (fun (π : Perm (Slot I)) => π (i,false)) h
  simp only [transport_left, Prod.mk.injEq] at he
  exact Prod.ext (Perm.ext fun i => (he i).1) (funext fun i => (he i).2)

theorem transport_sign (p : Perm I × (I → Bool)) :
    sign (transport p) = ∏ i, sign (turn (p.2 i)) := by
  rw [transport, Equiv.Perm.sign_mul, sign_prodCongrLeft, sign_prodCongrRight, Fintype.prod_bool,
    Int.units_mul_self, one_mul]

omit [DecidableEq I] in

theorem transport_range (π : Perm (Slot I))
    (h : ∀ i, π (i,true) = ((π (i,false)).1, !(π (i,false)).2)) :
    ∃ p, transport p = π := by
  let f := fun i : I => (π (i,false)).1
  have hin : Function.Injective f := by
    intro i j hij
    change (π (i,false)).1 = (π (j,false)).1 at hij
    by_cases hb : (π (i,false)).2 = (π (j,false)).2
    · exact congrArg Prod.fst (π.injective (Prod.ext hij hb))
    · have he : π (i,false) = π (j,true) := by
        rw [h]
        refine Prod.ext hij ?_
        change (π (i,false)).2 = !(π (j,false)).2
        grind
      exact congrArg Prod.fst (π.injective he)
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin),
    fun i => (π (i,false)).2), ?_⟩
  apply Perm.ext
  rintro ⟨i,b⟩
  cases b
  · rw [transport_left]
    rfl
  · rw [transport_right, h]
    rfl

def alt (M : I → Slot I → Slot I → R) (π : Perm (Slot I)) : R :=
  ((sign π : ℤ) : R) * ∏ i, M i (π (i,false)) (π (i,true))

def block (M : I → Slot I → Slot I → R) : Matrix I I R :=
  Matrix.of fun j i => M i (j,false) (j,true) - M i (j,true) (j,false)

theorem sum_turns (M : I → Slot I → Slot I → R) (σ : Perm I) :
    (∑ b : I → Bool, alt M (transport (σ,b))) = ∏ i, block M (σ i) i := by
  let A := fun i (b : Bool) =>
    ((sign (turn b) : ℤ) : R) * M i (σ i,b) (σ i,!b)
  have hA (i : I) : block M (σ i) i = ∑ b, A i b := by
    rw [Fintype.sum_bool]
    simp [block, A, turn, sign_swap (show false ≠ true by decide), sub_eq_add_neg, add_comm]
  simp_rw [hA]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  simp only [alt, A, transport_sign, transport_left, transport_right, prod_mul_distrib]
  congr 1
  rw [← Int.cast_prod]
  exact congrArg (fun z : ℤ => (z : R)) (map_prod (Units.coeHom ℤ)
    (fun i => sign (turn (b i))) univ)

theorem compression (M : I → Slot I → Slot I → R) (w : Slot I → ℕ) (k : ℕ)
    (hpair : ∀ i, w (i,false) + w (i,true) = k)
    (hunique : ∀ a b, w a + w b = k → b = (a.1,!a.2))
    (hzero : ∀ i a b, w a + w b < k → M i a b = 0) :
    (∑ π, alt M π) = (block M).permanent := by
  let S := (univ : Finset (Perm I × (I → Bool))).image transport
  have hrest (π : Perm (Slot I)) (_ : π ∈ univ) (hπ : π ∉ S) : alt M π = 0 := by
    by_contra hne
    have hge (i : I) (_ : i ∈ univ) : k ≤ w (π (i,false)) + w (π (i,true)) := by
      by_contra! hlt
      exact hne (by
        unfold alt
        rw [prod_eq_zero (mem_univ i) (hzero i _ _ hlt), mul_zero])
    have he : (∑ _ : I, k) = ∑ i : I, (w (π (i,false)) + w (π (i,true))) := by
      have hs := Equiv.sum_comp π w
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
      simp only [Fintype.sum_bool, add_comm (w (_,true)) (w (_,false)), hpair] at hs
      rw [← hs]
      exact sum_congr rfl fun i _ => add_comm _ _
    have hall := (sum_eq_sum_iff_of_le hge).mp he
    obtain ⟨p, hp⟩ := transport_range π (fun i => hunique _ _ (hall i (mem_univ _)).symm)
    exact hπ (mem_image.mpr ⟨p, mem_univ _, hp⟩)
  rw [← sum_subset (subset_univ S) hrest]
  dsimp only [S]
  rw [sum_image transport_injective.injOn, Fintype.sum_prod_type]
  exact sum_congr rfl fun σ _ => sum_turns M σ

end PairMoment
end
end

section
open Equiv Equiv.Perm Matrix Finset
noncomputable section
namespace PairMoment

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
variable {A : I → Type} [∀ i, Fintype (A i)]

def adjusted (w : ∀ i, A i → R) (i : I) (t : A i × Bool) : R :=
  if t.2 then w i t.1 else -w i t.1

def points (u v : ∀ i, A i → R) (i : I) (t : A i × Bool) (b : Bool) : R :=
  if b && t.2 then v i t.1 else u i t.1

def dataMatrix (k : Slot I → ℕ) (u v : ∀ i, A i → R) (t : ∀ i, A i × Bool) :
    Matrix (Slot I) (Slot I) R :=
  Matrix.of fun a b => points u v b.1 (t b.1) b.2 ^ k a

def moment (u v w : ∀ i, A i → R) (i : I) (a b : ℕ) : R :=
  ∑ t, w i t * u i t ^ a * (v i t ^ b - u i t ^ b)

def table (k : Slot I → ℕ) (u v w : ∀ i, A i → R) (i : I) (a b : Slot I) : R :=
  moment u v w i (k a) (k b)

omit [Fintype I] [DecidableEq I] in
theorem moment_expand (u v w : ∀ i, A i → R) (i : I) (a b : ℕ) :
    moment u v w i a b = ∑ t : A i × Bool, adjusted w i t *
      (points u v i t true ^ b * points u v i t false ^ a) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  simp only [Fintype.sum_bool, adjusted, points, Bool.false_eq_true, Bool.and_true,
    Bool.and_false, Bool.false_and, ↓reduceIte]
  ring

theorem expand (k : Slot I → ℕ) (u v w : ∀ i, A i → R) :
    (∑ π, alt (table k u v w) π) =
      ∑ t : ∀ i, A i × Bool, (∏ i, adjusted w i (t i)) * (dataMatrix k u v t).det := by
  simp only [alt, table, moment_expand, Fintype.prod_sum, Matrix.det_apply', mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro π _
  rw [Fintype.prod_prod_type]
  simp only [dataMatrix, Matrix.of_apply, Fintype.prod_bool, prod_mul_distrib]
  ring

def endpoints (u v : ∀ i, A i → R) (x : ∀ i, A i) (p : Slot I) :=
  if p.2 then v p.1 (x p.1) else u p.1 (x p.1)

theorem select_of_alt (k : Slot I → ℕ) (u v w : ∀ i, A i → R)
    (hn : (∑ π, alt (table k u v w) π) ≠ 0) :
    ∃ x : ∀ i, A i, Function.Injective (endpoints u v x) := by
  rw [expand] at hn
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hd := right_ne_zero_of_mul ht
  have hin : Function.Injective (fun p : Slot I => points u v p.1 (t p.1) p.2) := by
    intro a b h
    by_contra hne
    apply hd
    exact det_zero_of_column_eq hne fun j => congrArg (fun z : R => z ^ k j) h
  have hon (i : I) : (t i).2 = true := by
    by_contra h
    have he : points u v i (t i) false = points u v i (t i) true := by simp [points, h]
    have heq : (i,false) = (i,true) := hin (a₁ := (i,false)) (a₂ := (i,true)) he
    simp at heq
  refine ⟨fun i => (t i).1, ?_⟩
  simpa [endpoints, points, hon, Function.Injective] using hin

theorem select (k : Slot I → ℕ) (K : ℕ)
    (hpair : ∀ i, k (i,false) + k (i,true) = K)
    (hunique : ∀ a b, k a + k b = K → b = (a.1,!a.2))
    (u v w : ∀ i, A i → R)
    (hz : ∀ i a b, a+b < K → moment u v w i a b = 0)
    (hn : (block (table k u v w)).permanent ≠ 0) :
    ∃ x : ∀ i, A i, Function.Injective (endpoints u v x) := by
  rw [← compression (table k u v w) k K hpair hunique (fun i a b h => hz i _ _ h)] at hn
  exact select_of_alt k u v w hn

def exponent (n : ℕ) (p : Slot (Fin n)) : ℕ :=
  if p.2 then 2*n-1-p.1.val else p.1.val

theorem exponent_pair {n : ℕ} (i : Fin n) :
    exponent n (i,false) + exponent n (i,true) = 2*n-1 := by
  simp [exponent]
  omega

theorem exponent_unique {n : ℕ} (a b : Slot (Fin n))
    (h : exponent n a + exponent n b = 2*n-1) : b = (a.1,!a.2) := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  cases x <;> cases y <;> simp [exponent, Fin.ext_iff] at h ⊢ <;> omega

theorem moment_selection {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
    (u v w : ∀ i, B i → R)
    (hz : ∀ i a b, a+b < 2*n-1 → moment u v w i a b = 0)
    (hn : (block (table (exponent n) u v w)).permanent ≠ 0) :
    ∃ x : ∀ i, B i, Function.Injective (endpoints u v x) :=
  select (exponent n) (2*n-1) exponent_pair exponent_unique u v w hz hn

end PairMoment
end
end

section
open Finset Polynomial Matrix
noncomputable section
namespace PairMoment

variable {R : Type} [Field R]

def lagWeight (A : Finset R) (N : ℕ) (x : R) : R := by
  classical
  exact (Lagrange.basis A id x).coeff N

theorem lag_read (A : Finset R) (N : ℕ) (f : R[X]) (h : f.natDegree < A.card) :
    (∑ t : A, lagWeight A N t * f.eval (t : R)) = f.coeff N := by
  classical
  have hdeg : f.degree < (A.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h)
  have he := congrArg (fun p : R[X] => p.coeff N)
    (Lagrange.eq_interpolate (v := id) (s := A) (fun _ _ _ _ hh => hh) hdeg)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, id_eq] at he
  rw [he, univ_eq_attach]
  exact (sum_attach A (fun t => lagWeight A N t * f.eval t)).trans
    (sum_congr rfl fun _ _ => mul_comm _ _)

def line (c b : R) : R[X] := C c * X + C b

theorem line_power (c b : R) (j : ℕ) :
    ((line c b)^j).natDegree ≤ j ∧ ((line c b)^j).coeff j = c^j := by
  have hd : (line c b).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  have ht := coeff_pow_of_natDegree_le (m := j) hd
  rw [Nat.mul_one] at ht
  refine ⟨natDegree_pow_le.trans ((Nat.mul_le_mul_left j hd).trans (by simp)), ?_⟩
  rw [ht]
  simp [line]

theorem interpolation_term (A : Finset R) {N : ℕ} (hA : N < A.card)
    (c b : R) (p j : ℕ) (h : j+p ≤ N) :
    (∑ t : A, lagWeight A N t * ((t : R)^p * (c*t+b)^j)) =
      if j+p = N then c^j else 0 := by
  have hd : (X^p * (line c b)^j).natDegree ≤ j+p :=
    natDegree_mul_le.trans (by
      rw [natDegree_X_pow, add_comm j]
      exact Nat.add_le_add_left (line_power c b j).1 p)
  have he := lag_read A N _ (hd.trans_lt (h.trans_lt hA))
  simp only [eval_mul, eval_pow, eval_X, line, eval_add, eval_C] at he
  rw [he]
  split
  · next htop =>
      rw [← htop, coeff_X_pow_mul]
      exact (line_power c b j).2
  · next hlow => exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_le_of_ne h hlow))

def curveMoment (A : Finset R) (N : ℕ) (c b : R) (p q : ℕ) : R :=
  ∑ t : A, (lagWeight A N t / (c*t+b-t)) * (t : R)^p * ((c*t+b)^q - (t : R)^q)

theorem curve_formula (A : Finset R) {N : ℕ} (hA : N < A.card)
    (c b : R) (hne : ∀ t ∈ A, c*t+b ≠ t)
    (p q : ℕ) (h : p+q ≤ N+1) :
    curveMoment A N c b p q = if p+q = N+1 then ∑ j ∈ range q, c^j else 0 := by
  have hm (t : A) :
      (lagWeight A N t / (c*t+b-t)) * (t : R)^p * ((c*t+b)^q - (t : R)^q) =
        ∑ j ∈ range q, lagWeight A N t * ((t : R)^(p + (q-1-j)) * (c*t+b)^j) := by
    have hdiff := sub_ne_zero.mpr (hne t t.property)
    rw [← geom_sum₂_mul, mul_comm _ (_ - _), mul_mul_mul_comm, div_mul_cancel₀ _ hdiff]
    simp only [mul_sum, pow_add]
    exact sum_congr rfl (fun j _ => by ring)
  unfold curveMoment
  simp_rw [hm]
  rw [sum_comm]
  have hsum : (if p+q = N+1 then ∑ j ∈ range q, c^j else 0) =
      ∑ j ∈ range q, if p+q = N+1 then c^j else 0 := by rw [sum_ite_irrel, sum_const_zero]
  rw [hsum]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [interpolation_term A hA c b _ _ (by omega)]
  split <;> split <;> first | rfl | omega

def kernel (n : ℕ) (k : Fin n) (c : R) : R :=
  (∑ j ∈ range (2*n-1-k.val), c^j) - ∑ j ∈ range k.val, c^j

def slopeMatrix {n : ℕ} (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k i => kernel n k (c i)

theorem affine_selection {n : ℕ} (A : Fin n → Finset R) (c b : Fin n → R)
    (hA : ∀ i, 2*n-1 ≤ (A i).card) (hd : ∀ i, ∀ t ∈ A i, c i*t+b i ≠ t)
    (hn : (slopeMatrix c).permanent ≠ 0) :
    ∃ x : Fin n → R, (∀ i, x i ∈ A i) ∧
      Function.Injective (fun p : Slot (Fin n) =>
        if p.2 then c p.1*x p.1+b p.1 else x p.1) := by
  let N := 2*n-2
  let u : ∀ i, A i → R := fun _ t => t
  let v : ∀ i, A i → R := fun i t => c i*t+b i
  let w : ∀ i, A i → R := fun i t => lagWeight (A i) N t / (v i t-u i t)
  have hm (i : Fin n) (p q : ℕ) (h : p+q ≤ 2*n-1) :
      moment u v w i p q = if p+q = 2*n-1 then ∑ j ∈ range q, c i^j else 0 := by
    have hN : N+1 = 2*n-1 := by have := i.isLt; unfold N; omega
    rw [← hN]
    exact curve_formula (A i) (by have := hA i; omega) (c i) (b i) (hd i) p q (by omega)
  have hc : block (table (exponent n) u v w) = slopeMatrix c := by
    ext k i
    have hk := exponent_pair k
    simp only [block, of_apply, table, slopeMatrix]
    rw [hm _ _ _ hk.le, hm _ _ _ (le_of_eq ((add_comm _ _).trans hk)),
      ite_eq_left hk, ite_eq_left ((add_comm _ _).trans hk)]
    rfl
  rw [← hc] at hn
  obtain ⟨x,hx⟩ := moment_selection u v w (fun i a d h => by
    rw [hm i _ _ h.le, ite_eq_right h.ne]) hn
  exact ⟨fun i => x i, fun i => (x i).property, hx⟩

end PairMoment
end
end

section
open Finset MvPolynomial ReciprocalSelection
noncomputable section
namespace WeightedSelection

variable {V F : Type} [Field F]

theorem grid_read [Fintype V] [DecidableEq V] (p : MvPolynomial V F)
    (d : V →₀ ℕ)
    (h : ∀ a ∈ p.support, a ≠ d → ∃ i, a i < d i)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    (∑ x : ∀ i, S i, (∏ i, PairMoment.lagWeight (S i) (d i) (x i)) *
      eval (fun i => (x i : F)) p) = p.coeff d := by
  classical
  have term (a : V →₀ ℕ) :
      (∑ x : ∀ i, S i, (∏ i, PairMoment.lagWeight (S i) (d i) (x i)) *
        (p.coeff a * ∏ i, (x i : F) ^ a i)) =
        p.coeff a * ∏ i, ∑ t : S i, PairMoment.lagWeight (S i) (d i) t * (t : F) ^ a i := by
    rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
  have read (i : V) (k : ℕ) (hk : k ≤ d i) :
      (∑ t : S i, PairMoment.lagWeight (S i) (d i) t * (t : F) ^ k) =
        if d i = k then 1 else 0 := by
    have ht := PairMoment.lag_read (S i) (d i) (Polynomial.X ^ k : Polynomial F)
      (by rw [Polynomial.natDegree_X_pow]; exact hk.trans_lt (hs i))
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] using ht
  simp_rw [eval_eq', mul_sum]
  rw [sum_comm]
  simp_rw [term]
  rw [sum_eq_single d]
  · rw [prod_eq_one (fun i _ => (read i _ le_rfl).trans (ite_eq_left rfl)), mul_one]
  · intro a ha hne
    obtain ⟨i,hi⟩ := h a ha hne
    rw [prod_eq_zero (mem_univ i) (by rw [read i _ hi.le, ite_eq_right hi.ne']), mul_zero]
  · intro hn
    have hc : p.coeff d = 0 := by simpa only [mem_support_iff,not_not] using hn
    rw [hc,zero_mul]

theorem read_coefficient [Fintype V] [DecidableEq V] (p : MvPolynomial V F)
    (d : V →₀ ℕ) (_hd : p.coeff d ≠ 0)
    (h : ∀ a ∈ p.support, a ≠ d → ∃ i, a i < d i)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    (∑ x : ∀ i, S i, (∏ i, PairMoment.lagWeight (S i) (d i) (x i)) *
      eval (fun i => (x i : F)) p) = p.coeff d :=
  grid_read p d h S hs

theorem maximal [Finite V] (p : MvPolynomial V F) (d : V →₀ ℕ) (hd : p.coeff d ≠ 0)
    (h : ∀ a ∈ p.support, a ≠ d → ∃ i, a i < d i)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → F, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  classical
  let _ := Fintype.ofFinite V
  by_contra! hn
  apply hd
  rw [← read_coefficient p d hd h S hs]
  exact sum_eq_zero fun x _ => by rw [hn _ (fun i => (x i).property), mul_zero]

theorem weighted [Finite V] (ω : V → ℤ) (hw : ∀ i, 0 < ω i)
    (p : MvPolynomial V F) (d : V →₀ ℕ) (hd : p.coeff d ≠ 0)
    (h : ∀ a, Finsupp.weight ω d < Finsupp.weight ω a → p.coeff a = 0)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → F, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  classical
  let _ := Fintype.ofFinite V
  refine maximal p d hd ?_ S hs
  intro a ha hne
  by_contra! hn
  have ht : ∃ i, d i < a i := by
    by_contra! hk
    exact hne (Finsupp.ext fun i => le_antisymm (hk i) (hn i))
  apply (mem_support_iff.mp ha) (h _ ?_)
  have ht' (v : V →₀ ℕ) : Finsupp.weight ω v = ∑ i, (v i : ℤ) * ω i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [nsmul_eq_mul]
  rw [ht', ht']
  obtain ⟨i,hi⟩ := ht
  exact sum_lt_sum (fun j _ => by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn j) (hw j).le)
    ⟨i, mem_univ _, by
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) (hw i)⟩

structure Principal (ω : V → ℤ) (k : ℤ) (p q : MvPolynomial V F) : Prop where
  left : ∀ a, k < Finsupp.weight ω a → p.coeff a = 0
  right : ∀ a, k < Finsupp.weight ω a → q.coeff a = 0
  same : ∀ a, Finsupp.weight ω a = k → p.coeff a = q.coeff a

variable {ω : V → ℤ} {k l : ℤ} {p q r s : MvPolynomial V F}

theorem Principal.zero (ω : V → ℤ) (k : ℤ) :
    Principal ω k (0 : MvPolynomial V F) 0 :=
  ⟨by simp, by simp, fun _ _ => rfl⟩

theorem Principal.const (ω : V → ℤ) (x : F) :
    Principal ω 0 (C x) (C x) := by
  classical
  have h (a : V →₀ ℕ) (ha : (0:ℤ) < Finsupp.weight ω a) :
      (C x).coeff a = 0 := by
    rw [coeff_C, ite_eq_right]
    rintro rfl
    simp at ha
  exact ⟨h,h,fun _ _ => rfl⟩

theorem Principal.one (ω : V → ℤ) : Principal ω 0 (1 : MvPolynomial V F) 1 := by
  simpa using Principal.const ω (1 : F)

theorem Principal.var (ω : V → ℤ) (i : V) :
    Principal ω (ω i) (X i : MvPolynomial V F) (X i) := by
  classical
  have h (a : V →₀ ℕ) (ha : ω i < Finsupp.weight ω a) :
      (X i : MvPolynomial V F).coeff a = 0 := by
    rw [coeff_X, ite_eq_right]
    rintro rfl
    simp [Finsupp.weight_single] at ha
  exact ⟨h,h,fun _ _ => rfl⟩

theorem Principal.lower (h : Principal ω k p q) (hk : k < l) :
    Principal ω l p 0 :=
  ⟨fun a ha => h.left a (hk.trans ha), by simp, fun a ha => by
    rw [h.left _ (by omega)]; rfl⟩

theorem Principal.neg (h : Principal ω k p q) : Principal ω k (-p) (-q) :=
  ⟨fun a ha => by rw [coeff_neg, h.left a ha, neg_zero],
   fun a ha => by rw [coeff_neg, h.right a ha, neg_zero],
   fun a ha => by rw [coeff_neg, coeff_neg, h.same a ha]⟩

theorem Principal.add (h : Principal ω k p q) (g : Principal ω k r s) :
    Principal ω k (p+r) (q+s) :=
  ⟨fun a ha => by
     change p.coeff a + r.coeff a = 0
     rw [h.left a ha, g.left a ha, add_zero],
   fun a ha => by
     change q.coeff a + s.coeff a = 0
     rw [h.right a ha, g.right a ha, add_zero],
   fun a ha => by
     change p.coeff a + r.coeff a = q.coeff a + s.coeff a
     rw [h.same a ha, g.same a ha]⟩

theorem Principal.mul (h : Principal ω k p q) (g : Principal ω l r s) :
    Principal ω (k+l) (p*r) (q*s) := by
  classical
  have split (a : V →₀ ℕ) (t : (V →₀ ℕ) × (V →₀ ℕ)) (ht : t ∈ antidiagonal a) :
      Finsupp.weight ω t.1 + Finsupp.weight ω t.2 = Finsupp.weight ω a := by
    rw [← map_add, mem_antidiagonal.mp ht]
  constructor
  · intro a ha
    rw [coeff_mul]
    apply sum_eq_zero
    intro t ht
    have := split a t ht
    by_cases hk : k < Finsupp.weight ω t.1
    · rw [h.left _ hk, zero_mul]
    · rw [g.left _ (by omega), mul_zero]
  · intro a ha
    rw [coeff_mul]
    apply sum_eq_zero
    intro t ht
    have := split a t ht
    by_cases hk : k < Finsupp.weight ω t.1
    · rw [h.right _ hk, zero_mul]
    · rw [g.right _ (by omega), mul_zero]
  · intro a ha
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun t ht => ?_
    have := split a t ht
    rcases lt_trichotomy k (Finsupp.weight ω t.1) with hk | hk | hk
    · rw [h.left _ hk, h.right _ hk, zero_mul, zero_mul]
    · rw [h.same _ hk.symm, g.same _ (by omega)]
    · have hl : l < Finsupp.weight ω t.2 := by omega
      rw [g.left _ hl, g.right _ hl, mul_zero, mul_zero]

theorem Principal.sum {I : Type} (s : Finset I) (p q : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Principal ω k (p i) (q i)) :
    Principal ω k (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Principal.zero (F := F) ω k
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Principal.prod {I : Type} (s : Finset I) (d : I → ℤ) (p q : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Principal ω (d i) (p i) (q i)) :
    Principal ω (∑ i ∈ s, d i) (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Principal.one (F := F) ω
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Principal.det {I : Type} [Fintype I] [DecidableEq I] (u v : I → ℤ)
    (A B : Matrix I I (MvPolynomial V F)) (h : ∀ i j, Principal ω (u i - v j) (A i j) (B i j)) :
    Principal ω ((∑ i, u i) - ∑ i, v i) A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply Principal.sum
  intro σ _
  have hp := Principal.prod univ (fun i => u (σ i) - v i) (fun i => A (σ i) i)
    (fun i => B (σ i) i) (fun i _ => h _ _)
  rw [sum_sub_distrib, Equiv.sum_comp σ u] at hp
  have hc := Principal.const ω ((Equiv.Perm.sign σ : ℤ) : F)
  rw [map_intCast] at hc
  simpa only [zero_add] using hc.mul hp

def Mirror (d : V →₀ ℕ) (p q : MvPolynomial V F) : Prop :=
  Dual (fun _ => 1) d p q

variable {d : V →₀ ℕ}

theorem Mirror.single (a b : V →₀ ℕ) (c : F) :
    Mirror (a+b) (monomial a c) (monomial b c) := by
  refine ⟨Unit, inferInstance, fun _ => a, fun _ => b, fun _ => c, fun _ => rfl, ?_, ?_⟩
  · simp
  · have ht : scale (fun _ : V => (1 : F)) b = 1 := by simp [scale, Finsupp.prod]
    simp [ht]

theorem Mirror.zero (d : V →₀ ℕ) : Mirror d (0 : MvPolynomial V F) 0 := by
  simpa using Mirror.single d 0 (0 : F)

theorem Mirror.const (c : F) : Mirror 0 (C c : MvPolynomial V F) (C c) := by
  simpa [monomial_zero'] using Mirror.single (V := V) 0 0 c

theorem Mirror.top (i : V) :
    Mirror (Finsupp.single i 1) (1 : MvPolynomial V F) (X i) := by
  simpa [monomial_zero', X] using Mirror.single 0 (Finsupp.single i 1) (1 : F)

theorem Mirror.low (i : V) :
    Mirror (Finsupp.single i 1) (X i : MvPolynomial V F) 1 := by
  simpa [monomial_zero', X] using Mirror.single (Finsupp.single i 1) 0 (1 : F)

theorem Mirror.add (h : Mirror d p q) (g : Mirror d r s) : Mirror d (p+r) (q+s) := by
  obtain ⟨I,fi,a,b,u,hab,rfl,rfl⟩ := h
  obtain ⟨J,fj,c,e,v,hce,rfl,rfl⟩ := g
  refine ⟨I ⊕ J, inferInstance, Sum.elim a c, Sum.elim b e, Sum.elim u v, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hab i
    · exact hce j
  · rw [Fintype.sum_sum_type]; rfl
  · rw [Fintype.sum_sum_type]; rfl

theorem Mirror.scale_by (c : F) (h : Mirror d p q) : Mirror d (C c*p) (C c*q) := by
  have hg := Dual.mul (Mirror.const (V := V) c) h
  rw [zero_add] at hg
  exact hg

theorem Mirror.neg (h : Mirror d p q) : Mirror d (-p) (-q) := by
  simpa using h.scale_by (-1)

theorem Mirror.prod {I : Type} (s : Finset I) (t : I → V →₀ ℕ) (p q : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Mirror (t i) (p i) (q i)) :
    Mirror (∑ i ∈ s, t i) (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mirror.const (V := V) (1 : F)
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact Dual.mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Mirror.sum {I : Type} (s : Finset I) (p q : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Mirror d (p i) (q i)) :
    Mirror d (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Mirror.zero (F := F) d
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Mirror.det {I : Type} [Fintype I] [DecidableEq I] (t : I → V →₀ ℕ)
    (A B : Matrix I I (MvPolynomial V F)) (h : ∀ i j, Mirror (t i) (A i j) (B i j)) :
    Mirror (∑ i, t i) A.det B.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply Mirror.sum
  intro σ _
  have hp := Mirror.prod univ (fun i => t (σ i)) (fun i => A (σ i) i) (fun i => B (σ i) i)
    (fun i _ => h _ _)
  rw [Equiv.sum_comp σ t] at hp
  have hc := hp.scale_by ((Equiv.Perm.sign σ : ℤ) : F)
  rw [map_intCast] at hc
  exact hc

def Certified (ω : V → ℤ) (d : V →₀ ℕ) (p : MvPolynomial V F) : Prop :=
  ∃ f g, Mirror d f g ∧ f ≠ 0 ∧ Principal ω (Finsupp.weight ω d) p (f*g)

theorem Certified.prod {I : Type} (s : Finset I) (t : I → V →₀ ℕ) (p : I → MvPolynomial V F)
    (h : ∀ i ∈ s, Certified ω (t i) (p i)) :
    Certified ω (∑ i ∈ s, t i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty]
    refine ⟨1,1,by simpa using Mirror.const (V := V) (1:F),one_ne_zero,?_⟩
    simpa using Principal.one (F := F) ω
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    obtain ⟨a,b,he,hn,hp⟩ := h i (mem_insert_self _ _)
    obtain ⟨c,e,hf,hm,hq⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    exact ⟨a*c,b*e,Dual.mul he hf,mul_ne_zero hn hm,by rw [map_add,mul_mul_mul_comm]; exact hp.mul hq⟩

theorem Certified.select [LinearOrder F] [IsStrictOrderedRing F] [Finite V]
    (h : Certified ω d p) (hw : ∀ i, 0 < ω i)
    (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → F, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  obtain ⟨f,g,he,hn,hp⟩ := h
  refine weighted ω hw p d ?_ hp.left S hs
  rw [hp.same d rfl]
  exact (Dual.coeff_pos he (fun _ => one_pos) hn).ne'

theorem lift_selection [Finite V] {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : K →+* F) {g : MvPolynomial V K}
    (hc : Certified ω d g) (hp : Principal ω (Finsupp.weight ω d) p (MvPolynomial.map φ g))
    (hw : ∀ i, 0 < ω i) (S : V → Finset F) (hs : ∀ i, d i < (S i).card) :
    ∃ x : V → F, (∀ i, x i ∈ S i) ∧ eval x p ≠ 0 := by
  obtain ⟨a,b,he,hn,hg⟩ := hc
  refine weighted ω hw p d ?_ hp.left S hs
  rw [hp.same d rfl, coeff_map, hg.same d rfl]
  exact (map_ne_zero_iff φ φ.injective).mpr (Dual.coeff_pos he (fun _ => one_pos) hn).ne'

end WeightedSelection
end
end

section
open Finset Matrix MvPolynomial WeightedSelection
noncomputable section
namespace EvenFiber

variable {V F : Type} [Field F] {N : ℕ}

structure Frame (V : Type) (N : ℕ) where
  label : Fin N → V
  lo : Fin N → Fin N
  hi : Fin N → Fin N
  lt : ∀ i, lo i < hi i

abbrev Place (N : ℕ) := Fin N × Bool

def column (t : Place N) : ℕ :=
  if t.2 then 2*(N-1-t.1.val)+1 else 2*t.1.val

theorem column_lt (t : Place N) : column t < 2*N := by
  unfold column
  split <;> omega

theorem column_inj : Function.Injective (column (N := N)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [column, Fin.ext_iff] at h ⊢ <;> omega

theorem column_surj {u : ℕ} (h : u < 2*N) : ∃ t : Place N, column t = u := by
  let f : Place N → Fin (2*N) := fun t => ⟨column t,column_lt t⟩
  have hf : Function.Injective f := fun _ _ he => column_inj (congrArg Fin.val he)
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp [Place, mul_comm]⟩
  obtain ⟨t,ht⟩ := hb.2 ⟨u,h⟩
  exact ⟨t, congrArg Fin.val ht⟩

def Fits (T : Frame V N) (d : V → ℕ) : Prop :=
  ∀ i, 2*(T.hi i).val = 2*(T.lo i).val + d (T.label i)

def cost (T : Frame V N) : V →₀ ℕ := ∑ i, Finsupp.single (T.label i) 1

def first (T : Frame V N) (i : Place N) : ℕ :=
  column ((if i.2 then T.hi i.1 else T.lo i.1), i.2)

def last (T : Frame V N) (i : Place N) : ℕ :=
  column ((if i.2 then T.lo i.1 else T.hi i.1), i.2)

theorem span {T : Frame V N} {d : V → ℕ} (h : Fits T d) (i : Place N) :
    last T i = first T i + d (T.label i.1) := by
  have ht := h i.1
  have h₁ := (T.hi i.1).isLt
  have h₂ := (T.lo i.1).isLt
  unfold last first column
  cases he : i.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem total_weight {T : Frame V N} {d : V → ℕ} (h : Fits T d) :
    (∑ i, (last T i : ℤ)) - (∑ j : Place N, (column j : ℤ)) =
      Finsupp.weight (fun v => (d v : ℤ)) (cost T) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_sub_distrib, cost, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht := h i
  have h₁ := (T.lo i).isLt
  have h₂ := (T.hi i).isLt
  simp only [Fintype.sum_bool, last, column, Bool.false_eq_true, ↓reduceIte,
    Finsupp.weight_single, one_smul]
  omega

def half (F : Type) [Field F] (T : Frame V N) (b : Bool) :
    Matrix (Fin N) (Fin N) (MvPolynomial V F) :=
  Matrix.of fun i j =>
    (if T.lo i = j then (if b then -1 else -X (T.label i)) else 0) +
    (if T.hi i = j then (if b then X (T.label i) else 1) else 0)

theorem mirror_half (T : Frame V N) :
    Mirror (cost T) (half F T false).det (half F T true).det := by
  apply Mirror.det
  intro i j
  simp only [half, of_apply, Bool.false_eq_true, ↓reduceIte]
  apply Mirror.add
  · split
    · exact (Mirror.low _).neg
    · exact Mirror.zero _
  · split
    · exact Mirror.top _
    · exact Mirror.zero _

def Head (F : Type) [Field F] (T : Frame V N) : Matrix (Place N) (Place N) (MvPolynomial V F) :=
  blockDiagonal (half F T)

theorem head_split (T : Frame V N) :
    (Head F T).det = (half F T false).det * (half F T true).det := by
  rw [Head, det_blockDiagonal, Fintype.prod_bool, mul_comm]

theorem head_weight {T : Frame V N} {d : V → ℕ} (h : Fits T d) (i j : Place N) :
    Principal (fun v => (d v : ℤ)) ((last T i : ℤ) - column j)
      (Head F T i j) (Head F T i j) := by
  classical
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  have hh := span h (i,a)
  simp only [Head, blockDiagonal_apply]
  by_cases he : a = b
  · subst b
    simp only [↓reduceIte, half, of_apply]
    apply Principal.add
    · split
      · next ht =>
        subst j
        cases a
        · have heq : (last T (i,false) : ℤ) - column (T.lo i,false) = (d (T.label i) : ℤ) := by
            change last T (i,false) = column (T.lo i,false) + d (T.label i) at hh
            omega
          rw [heq]
          exact (Principal.var _ _).neg
        · rw [show (last T (i,true) : ℤ) - column (T.lo i,true) = 0 from sub_self _]
          exact (Principal.one _).neg
      · exact Principal.zero _ _
    · split
      · next ht =>
        subst j
        cases a
        · rw [show (last T (i,false) : ℤ) - column (T.hi i,false) = 0 from sub_self _]
          exact Principal.one _
        · have heq : (last T (i,true) : ℤ) - column (T.hi i,true) = (d (T.label i) : ℤ) := by
            change last T (i,true) = column (T.hi i,true) + d (T.label i) at hh
            omega
          rw [heq]
          exact Principal.var _ _
      · exact Principal.zero _ _
  · rw [ite_eq_right he]
    exact Principal.zero _ _

def Lower (d : V → ℕ) (P : V → ℕ → MvPolynomial V F) : Prop :=
  ∀ v k, k < d v → ∀ a, (d v : ℤ) ≤ Finsupp.weight (fun j => (d j : ℤ)) a + k →
    (P v k).coeff a = 0

theorem lower_const (d : V → ℕ) (a : V → ℕ → F) : Lower d (fun i k => C (a i k)) := by
  classical
  intro v k hk b hb
  rw [coeff_C, ite_eq_right]
  rintro rfl
  rw [map_zero] at hb
  omega

def part (T : Frame V N) (P : V → ℕ → MvPolynomial V F) (i j : Place N) (k : ℕ) :
    MvPolynomial V F :=
  if first T i + k = column j then
    if i.2 then -P (T.label i.1) k else P (T.label i.1) k
  else 0

def full (T : Frame V N) (d : V → ℕ) (P : V → ℕ → MvPolynomial V F) :
    Matrix (Place N) (Place N) (MvPolynomial V F) :=
  Matrix.of fun i j => Head F T i j + ∑ k ∈ range (d (T.label i.1)), part T P i j k

theorem lower_weight {T : Frame V N} {d : V → ℕ} {P : V → ℕ → MvPolynomial V F}
    (h : Fits T d) (hl : Lower d P) (i j : Place N) (k : ℕ) (hk : k < d (T.label i.1)) :
    Principal (fun v => (d v : ℤ)) ((last T i : ℤ) - column j) (part T P i j k) 0 := by
  unfold part
  split
  · next he =>
    have hspan := span h i
    have hq (a : V →₀ ℕ) (ha : (last T i : ℤ) - column j ≤
        Finsupp.weight (fun v => (d v : ℤ)) a) : (P (T.label i.1) k).coeff a = 0 :=
      hl _ _ hk _ (by omega)
    have hg : Principal (fun v => (d v : ℤ)) ((last T i : ℤ) - column j)
        (P (T.label i.1) k) 0 := ⟨fun a ha => hq a ha.le,by simp,fun a ha => by
          rw [hq _ ha.ge]; rfl⟩
    split
    · simpa only [neg_zero] using hg.neg
    · exact hg
  · exact Principal.zero _ _

theorem full_weight {T : Frame V N} {d : V → ℕ} {P : V → ℕ → MvPolynomial V F}
    (h : Fits T d) (hl : Lower d P) :
    Principal (fun v => (d v : ℤ)) (Finsupp.weight (fun v => (d v : ℤ)) (cost T))
      (full T d P).det (Head F T).det := by
  rw [← total_weight h]
  apply Principal.det
  intro i j
  have hr := Principal.sum (range (d (T.label i.1))) (part T P i j) (fun _ => 0)
    (fun k hk => lower_weight h hl i j k (mem_range.mp hk))
  simpa only [full, of_apply, sum_const_zero, add_zero] using
    (head_weight (F := F) h i j).add hr

theorem certified {T : Frame V N} {d : V → ℕ} {P : V → ℕ → MvPolynomial V F}
    (h : Fits T d) (hl : Lower d P) (hn : (half F T false).det ≠ 0) :
    Certified (fun v => (d v : ℤ)) (cost T) (full T d P).det :=
  ⟨_, _, mirror_half T, hn, by rw [← head_split]; exact full_weight h hl⟩

theorem head_change {K : Type} [Field K] (T : Frame V N) (φ : K →+* F) :
    MvPolynomial.map φ (Head K T).det = (Head F T).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Head, blockDiagonal_apply, half, of_apply]
  split_ifs <;> simp

theorem certified_head {T : Frame V N} {d : V → ℕ} (h : Fits T d)
    (hn : (half F T false).det ≠ 0) :
    Certified (fun v => (d v : ℤ)) (cost T) (Head F T).det := by
  refine ⟨_, _, mirror_half T, hn, ?_⟩
  rw [← head_split, ← total_weight h]
  exact Principal.det _ _ _ _ (head_weight h)

theorem select_product [CharZero F] [Finite V] {I : Type}
    (edges : Finset I) (d : V → ℕ) (hd : ∀ v, 0 < d v) (m : I → ℕ)
    (T : ∀ e, Frame V (m e)) (P : I → V → ℕ → MvPolynomial V F)
    (hf : ∀ e ∈ edges, Fits (T e) d) (hp : ∀ e ∈ edges, Lower d (P e))
    (hc : ∀ e ∈ edges, (half ℚ (T e) false).det ≠ 0)
    (S : V → Finset F) (hs : ∀ v, (∑ e ∈ edges, cost (T e)) v < (S v).card) :
    ∃ x : V → F, (∀ v, x v ∈ S v) ∧
      eval x (∏ e ∈ edges, (full (T e) d (P e)).det) ≠ 0 := by
  have ht := Certified.prod edges (fun e => cost (T e)) (fun e => (Head ℚ (T e)).det)
    (fun e he => certified_head (hf e he) (hc e he))
  refine lift_selection (Rat.castHom F) ht ?_ (fun i => by exact_mod_cast hd i) S hs
  rw [map_sum, map_prod]
  simp_rw [head_change]
  exact Principal.prod _ _ _ _ (fun e he => full_weight (hf e he) (hp e he))

end EvenFiber
end
end

section
open Finset Matrix MvPolynomial WeightedSelection
noncomputable section
namespace EvenFiber

variable {V F E : Type} [Field F] [Field E] {N : ℕ}

def equation (d : V → ℕ) (P : V → ℕ → MvPolynomial V F) (ψ : MvPolynomial V F →+* E)
    (v : V) (z : E) : E :=
  z^(d v) - ψ (X v) + ∑ k ∈ range (d v), ψ (P v k) * z^k

def orientation (E : Type) [Field E] (t : Place N) : E := if t.2 then -1 else 1

theorem head_dot (T : Frame V N) (ψ : MvPolynomial V F →+* E) (z : E) (i : Place N) :
    (∑ j, ψ (Head F T i j) * z^(column j)) =
      orientation E i * (z^(last T i) - ψ (X (T.label i.1)) * z^(first T i)) := by
  classical
  rcases i with ⟨i,a⟩
  rw [Fintype.sum_prod_type]
  cases a <;>
    simp [Head, blockDiagonal_apply, half, apply_ite ψ, add_mul, ite_mul,
      sum_add_distrib, orientation, last, first] <;> ring

theorem part_dot {T : Frame V N} {d : V → ℕ} (h : Fits T d)
    (P : V → ℕ → MvPolynomial V F) (ψ : MvPolynomial V F →+* E) (z : E)
    (i : Place N) (k : ℕ) (hk : k < d (T.label i.1)) :
    (∑ j, ψ (part T P i j k) * z^(column j)) =
      orientation E i * z^(first T i) * (ψ (P (T.label i.1) k) * z^k) := by
  have hl : last T i < 2*N := column_lt _
  rw [span h] at hl
  obtain ⟨t,ht⟩ := column_surj (N := N) (show first T i+k < 2*N by omega)
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · rw [part, ite_eq_left ht.symm, ht, pow_add]
    simp only [orientation]
    split
    · rw [map_neg]; ring
    · ring
  · intro j _ hj
    have he : first T i+k ≠ column j := fun eq => hj (column_inj (eq.symm.trans ht.symm))
    rw [part, ite_eq_right he, map_zero, zero_mul]

theorem full_dot {T : Frame V N} {d : V → ℕ} (h : Fits T d)
    (P : V → ℕ → MvPolynomial V F) (ψ : MvPolynomial V F →+* E) (z : E)
    (i : Place N) :
    (∑ j, ψ (full T d P i j) * z^(column j)) =
      orientation E i * z^(first T i) * equation d P ψ (T.label i.1) z := by
  simp only [full, of_apply, map_add, map_sum, add_mul, sum_mul, sum_add_distrib]
  rw [head_dot, sum_comm, equation, mul_add, mul_sum]
  have he := span h i
  congr 1
  · rw [he, pow_add]
    ring
  · exact sum_congr rfl fun k hk => part_dot h P ψ z i k (mem_range.mp hk)

theorem no_common {T : Frame V N} {d : V → ℕ} (h : Fits T d) (hn : 0 < N)
    (P : V → ℕ → MvPolynomial V F) (ψ : MvPolynomial V F →+* E)
    (hd : ψ (full T d P).det ≠ 0) (z : E) :
    ∃ i, equation d P ψ (T.label i) z ≠ 0 := by
  classical
  by_contra! hall
  rw [RingHom.map_det] at hd
  have ht : (ψ.mapMatrix (full T d P)) *ᵥ (fun j => z^(column j)) = 0 := by
    funext i
    change (∑ j, ψ (full T d P i j) * z^(column j)) = 0
    rw [full_dot h, hall, mul_zero]
  have he := congrFun (eq_zero_of_mulVec_eq_zero hd ht) (⟨0,hn⟩,false)
  simp [column] at he

theorem select [CharZero F] [Finite V] {I : Type}
    (edges : Finset I) (d : V → ℕ) (hd : ∀ v, 0 < d v) (m : I → ℕ)
    (T : ∀ e, Frame V (m e)) (P : I → V → ℕ → MvPolynomial V F)
    (hm : ∀ e ∈ edges, 0 < m e) (hf : ∀ e ∈ edges, Fits (T e) d)
    (hp : ∀ e ∈ edges, Lower d (P e)) (hc : ∀ e ∈ edges, (half ℚ (T e) false).det ≠ 0)
    (S : V → Finset F) (hs : ∀ v, (∑ e ∈ edges, cost (T e)) v < (S v).card) :
    ∃ x : V → F, (∀ v, x v ∈ S v) ∧
      ∀ e ∈ edges, ∀ ι : F →+* E, ∀ z, ∃ i,
        equation d (P e) (ι.comp (eval x)) ((T e).label i) z ≠ 0 := by
  classical
  obtain ⟨x,hx,hh⟩ := select_product edges d hd m T P hf hp hc S hs
  rw [map_prod] at hh
  refine ⟨x,hx,fun e he ι z => no_common (hf e he) (hm e he) (P e) _ ?_ z⟩
  have hne := (prod_ne_zero_iff.mp hh e he)
  exact (map_ne_zero_iff ι ι.injective).mpr hne

end EvenFiber
end
end

section
open Polynomial
noncomputable section
namespace BinomialResultant

variable {K : Type} [Field K]

def Formula (K : Type) [Field K] (m n : ℕ) : Prop :=
  ∀ a b : K, a ≠ 0 → b ≠ 0 → ∃ k : ℕ,
  resultant (X^m-C a) (X^n-C b) m n =
    (-1)^k * (a^(n/m.gcd n) - b^(m/m.gcd n))^(m.gcd n)

theorem base (K : Type) [Field K] {m : ℕ} (hm : 0 < m) : Formula K m 0 := by
  intro a b _ _
  refine ⟨0, ?_⟩
  simp [Nat.div_self hm]

theorem swap {m n : ℕ} (H : Formula K m n) : Formula K n m := by
  intro b a hb ha
  obtain ⟨k,h⟩ := H a b ha hb
  refine ⟨n*m+k+m.gcd n,?_⟩
  rw [resultant_comm, h, Nat.gcd_comm n m, pow_add, pow_add,
    show b^(m / m.gcd n) - a^(n / m.gcd n) =
      (-1) * (a^(n / m.gcd n) - b^(m / m.gcd n)) by ring,
    mul_pow]
  have hv : (-1:K)^(m.gcd n) * (-1:K)^(m.gcd n) = 1 := by
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  linear_combination -(-1:K)^(n*m) * (-1:K)^k *
    (a^(n / m.gcd n) - b^(m / m.gcd n))^(m.gcd n) * hv

theorem step {m n : ℕ} (hm : 0 < m) (H : Formula K m n) : Formula K m (n+m) := by
  intro a b ha hb
  obtain ⟨k,h⟩ := H a (b/a) ha (div_ne_zero hb ha)
  refine ⟨k,?_⟩
  have hp : X^(n+m) - C b =
      C a * (X^n - C (b/a)) + (X^m - C a) * X^n := by
    rw [pow_add,mul_sub,← map_mul,mul_div_cancel₀ _ ha]
    ring
  have hm' : (X^m-C a).natDegree ≤ m := (natDegree_X_pow_sub_C a).le
  have hlead : (X^m-C a).coeff m = 1 := by
    simp [coeff_X_pow,coeff_C,hm.ne']
  rw [hp,resultant_add_mul_right _ _ _ _ _ (by simp) hm',
    resultant_C_mul_right,resultant_add_right_deg _ _ _ _ _ (natDegree_X_pow_sub_C _).le,
    hlead,one_pow,one_mul,h,Nat.gcd_add_self_right,Nat.add_div_of_dvd_left (Nat.gcd_dvd_left m n),
    pow_add,mul_left_comm (a^m)]
  have he : a^(m / m.gcd n) * (a^(n / m.gcd n) - (b/a)^(m / m.gcd n)) =
      a^(n / m.gcd n) * a^(m / m.gcd n) - b^(m / m.gcd n) := by
    rw [mul_sub,← mul_pow,mul_div_cancel₀ _ ha,mul_comm]
  rw [← he,mul_pow,← pow_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left m n)]

theorem compute_field (K : Type) [Field K] {m n : ℕ} (h : 0 < m+n) : Formula K m n := by
  induction k : m+n using Nat.strong_induction_on generalizing m n with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact swap (base K (by omega))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact base K hm
    by_cases hmn : m ≤ n
    · have ht : Formula K m (n-m) := ih (m+(n-m)) (by omega) (by omega) rfl
      simpa only [Nat.sub_add_cancel hmn] using step hm ht
    · have ht : Formula K n (m-n) := ih (n+(m-n)) (by omega) (by omega) rfl
      simpa only [Nat.sub_add_cancel (le_of_not_ge hmn)] using swap (step hn ht)

theorem compute {R : Type} [CommRing R] [IsDomain R] (m n : ℕ) (h : 0 < m+n)
    (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ k : ℕ, resultant (X^m-C a) (X^n-C b) m n =
      (-1)^k * (a^(n/m.gcd n) - b^(m/m.gcd n))^(m.gcd n) := by
  let φ := algebraMap R (FractionRing R)
  have hin : Function.Injective φ := IsFractionRing.injective _ _
  obtain ⟨k,hk⟩ := compute_field (FractionRing R) h (φ a) (φ b)
    (fun hz => ha (hin (hz.trans (map_zero φ).symm))) (fun hz => hb (hin (hz.trans (map_zero φ).symm)))
  refine ⟨k,hin ?_⟩
  rw [← resultant_map_map, Polynomial.map_sub, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C]
  simpa only [map_mul,map_pow,map_neg,map_one,map_sub] using hk

end BinomialResultant
end
end

section
open Finset Polynomial WeightedSelection
noncomputable section
namespace FiberResultant

variable {V F K : Type} [Field F] [Field K]

def weight (d : V → ℕ) (v : V) : ℤ := d v

def head (F : Type) [Field F] (d : V → ℕ) (v : V) : Polynomial (MvPolynomial V F) :=
  X^(d v) - C (MvPolynomial.X v)

def poly (d : V → ℕ) (P : V → ℕ → MvPolynomial V F) (v : V) :
    Polynomial (MvPolynomial V F) :=
  head F d v + ∑ k ∈ range (d v), C (P v k) * X^k

def result (d : V → ℕ) (P : V → ℕ → MvPolynomial V F) (u v : V) : MvPolynomial V F :=
  resultant (poly d P u) (poly d P v) (d u) (d v)

theorem eval_poly (d : V → ℕ) (P : V → ℕ → MvPolynomial V F) (v : V)
    (ψ : MvPolynomial V F →+* K) (z : K) :
    (poly d P v).eval₂ ψ z = EvenFiber.equation d P ψ v z := by
  simp only [poly,head,EvenFiber.equation,eval₂_add,eval₂_sub,eval₂_finsetSum,
    eval₂_mul,eval₂_C,eval₂_X_pow]

theorem coeff_poly (d : V → ℕ) (P : V → ℕ → MvPolynomial V F) (v : V) (k : ℕ) :
    (poly d P v).coeff k = (head F d v).coeff k + if k < d v then P v k else 0 := by
  simp [poly]

theorem degree_poly (d : V → ℕ) (P : V → ℕ → MvPolynomial V F) (v : V) :
    (poly d P v).natDegree ≤ d v := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_poly, ite_eq_right (by omega), add_zero]
  exact natDegree_le_iff_coeff_eq_zero.mp (natDegree_X_pow_sub_C _).le _ hk

theorem avoid (d : V → ℕ) (hd : ∀ v, 0 < d v) (P : V → ℕ → MvPolynomial V F)
    (u v : V) (ψ : MvPolynomial V F →+* K) (hr : ψ (result d P u v) ≠ 0) (z : K) :
    EvenFiber.equation d P ψ u z ≠ 0 ∨ EvenFiber.equation d P ψ v z ≠ 0 := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant (poly d P u) (poly d P v)
    (degree_poly d P u) (degree_poly d P v) (Or.inl (hd u).ne')
  by_contra! hn
  have ht := congrArg (fun f => eval₂ ψ z f) he
  simp only [eval₂_add, eval₂_mul, eval_poly, hn.1, hn.2, zero_mul, add_zero,eval₂_C] at ht
  exact hr ht.symm

theorem head_weight (d : V → ℕ) (hd : ∀ v, 0 < d v) (v : V) (k : ℕ) :
    Principal (weight d) ((d v:ℤ)-k) ((head F d v).coeff k) ((head F d v).coeff k) := by
  have hv := hd v
  unfold head
  rw [coeff_sub, coeff_X_pow, coeff_C]
  by_cases h0 : k = 0
  · subst k
    simpa [hv.ne',hv.ne,weight] using (Principal.var (F := F) (weight d) v).neg
  by_cases h1 : k = d v
  · subst k
    simpa [h0,Ne.symm h0] using Principal.one (F := F) (weight d)
  simpa [h0,Ne.symm h0,h1,Ne.symm h1] using
    Principal.zero (F := F) (weight d) ((d v:ℤ)-k)

theorem coeff_weight {d : V → ℕ} (hd : ∀ v, 0 < d v)
    {P : V → ℕ → MvPolynomial V F} (hp : EvenFiber.Lower d P) (v : V) (k : ℕ) :
    Principal (weight d) ((d v:ℤ)-k) ((poly d P v).coeff k) ((head F d v).coeff k) := by
  rw [coeff_poly]
  split
  · next hk =>
    have h : Principal (weight d) ((d v:ℤ)-k) (P v k) 0 := by
      have hc (a : V →₀ ℕ) (ha : (d v:ℤ)-k ≤ Finsupp.weight (weight d) a) :
          (P v k).coeff a = 0 :=
        hp v k hk a (sub_le_iff_le_add.mp ha)
      exact ⟨fun a ha => hc a ha.le,by simp,fun a ha => by rw [hc a ha.ge]; rfl⟩
    simpa only [add_zero] using (head_weight d hd v k).add h
  · rw [add_zero]
    exact head_weight d hd v k

def finish (m n : ℕ) (j : Fin (m+n)) : ℤ :=
  j.addCases (fun a => -(a.val:ℤ) - n) (fun b => -(b.val:ℤ) - m)

theorem total (m n : ℕ) :
    (∑ i : Fin (m+n), -(i.val:ℤ)) - ∑ j, finish m n j = (m:ℤ)*n := by
  rw [← sum_sub_distrib,Fin.sum_univ_add]
  simp [finish,sub_eq_add_neg,add_assoc,add_comm]

theorem principal {d : V → ℕ} (hd : ∀ v, 0 < d v)
    {P : V → ℕ → MvPolynomial V F} (hp : EvenFiber.Lower d P) (u v : V) :
    Principal (weight d) ((d u:ℤ)*d v) (result d P u v)
      (resultant (head F d u) (head F d v) (d u) (d v)) := by
  rw [← total, result, resultant, resultant]
  apply Principal.det
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left,finish]
    split
    · next h =>
      rw [show -(i.val:ℤ)-(-(j.val:ℤ)-d v)=(d v:ℤ)-↑(i.val-j.val) by
        have := h.1
        omega]
      exact coeff_weight hd hp v _
    · exact Principal.zero _ _
  | right j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right,finish]
    split
    · next h =>
      rw [show -(i.val:ℤ)-(-(j.val:ℤ)-d u)=(d u:ℤ)-↑(i.val-j.val) by
        have := h.1
        omega]
      exact coeff_weight hd hp u _
    · exact Principal.zero _ _

end FiberResultant
end
end

section
open Finset MvPolynomial WeightedSelection
noncomputable section
namespace SignedBinomial

variable {V E F : Type} [Field F]

def Balanced (s : Finset E) (a b : E → V →₀ ℕ) : Prop :=
  ∀ u ⊆ s, (∑ i ∈ u, a i) = ∑ i ∈ u, b i → Even u.card

theorem balanced_of_labels (s : Finset E) (a b : E → V →₀ ℕ)
    (r t : V → ℤ) (m : ℤ) (hm : m ≠ 0)
    (hr : ∀ i ∈ s, Finsupp.weight r (b i) ≤ Finsupp.weight r (a i))
    (ht : ∀ i ∈ s, Finsupp.weight r (b i) = Finsupp.weight r (a i) →
      ∃ z : ℤ, Finsupp.weight t (a i) - Finsupp.weight t (b i) = (2*z+1)*m) :
    Balanced s a b := by
  classical
  intro u hu he
  have hsum (w : V → ℤ) :
      (∑ i ∈ u, (Finsupp.weight w (a i) - Finsupp.weight w (b i))) = 0 := by
    rw [sum_sub_distrib, ← map_sum, ← map_sum, he, sub_self]
  have hz (i : E) (hi : i ∈ u) : Finsupp.weight r (b i) = Finsupp.weight r (a i) :=
    (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j hj => sub_nonneg.mpr (hr j (hu hj)))).mp (hsum r) i hi)).symm
  have hv (i : E) (hi : i ∈ u) := ht i (hu hi) (hz i hi)
  choose! z h using hv
  have hm' : (2 * ∑ i ∈ u, z i) + (u.card : ℤ) = 0 := by
    apply mul_right_cancel₀ hm
    rw [zero_mul, ← hsum t, show (u.card : ℤ) = ∑ _i ∈ u, (1 : ℤ) by simp]
    simp only [mul_sum, ← sum_add_distrib, sum_mul]
    exact sum_congr rfl fun i hi => (h i hi).symm
  rw [Nat.even_iff]
  omega

def factor (F : Type) [Field F] (a b : V →₀ ℕ) : MvPolynomial V F :=
  -(monomial b 1) + monomial a 1

theorem coefficient [DecidableEq V] (s : Finset E) (a b : E → V →₀ ℕ) (h : Balanced s a b) :
    (∏ i ∈ s, factor F (a i) (b i)).coeff (∑ i ∈ s, a i) =
      ((s.powerset.filter fun u => (∑ i ∈ u, a i) = ∑ i ∈ u, b i).card : F) := by
  classical
  unfold factor
  rw [prod_add,coeff_sum,card_filter,Nat.cast_sum]
  refine sum_congr rfl fun u hu => ?_
  have hsub := mem_powerset.mp hu
  have he : (∑ i ∈ u, b i) + (∑ i ∈ s \ u, a i) = ∑ i ∈ s, a i ↔
      (∑ i ∈ u, a i) = ∑ i ∈ u, b i := by
    rw [add_comm, ← sum_sdiff (f := a) hsub, add_right_inj, eq_comm]
  simp_rw [← neg_one_mul (monomial _ (1 : F))]
  rw [prod_mul_distrib, prod_const, ← monomial_sum_one, ← monomial_sum_one, mul_assoc, monomial_mul_monomial,
    one_mul, show (-1 : MvPolynomial V F) ^ u.card = C ((-1 : F)^u.card) by simp,
    coeff_C_mul, coeff_monomial]
  by_cases hv : (∑ i ∈ u, a i) = ∑ i ∈ u, b i
  · rw [ite_eq_left (he.mpr hv),ite_eq_left hv,(h u hsub hv).neg_one_pow]
    simp
  · rw [ite_eq_right (mt he.mp hv),ite_eq_right hv]
    simp

theorem nonzero [CharZero F] (s : Finset E) (a b : E → V →₀ ℕ) (h : Balanced s a b) :
    (∏ i ∈ s, factor F (a i) (b i)).coeff (∑ i ∈ s, a i) ≠ 0 := by
  classical
  rw [coefficient s a b h, Nat.cast_ne_zero]
  exact (card_pos.mpr ⟨∅, by simp⟩).ne'

theorem select [CharZero F] [Finite V] (s : Finset E) (a b : E → V →₀ ℕ)
    (h : Balanced s a b) (ω : V → ℤ) (hw : ∀ v, 0 < ω v)
    (P : MvPolynomial V F)
    (hP : Principal ω (Finsupp.weight ω (∑ i ∈ s, a i)) P (∏ i ∈ s, factor F (a i) (b i)))
    (S : V → Finset F) (hs : ∀ v, (∑ i ∈ s, a i) v < (S v).card) :
    ∃ x : V → F, (∀ i, x i ∈ S i) ∧ eval x P ≠ 0 := by
  refine weighted ω hw P _ ?_ hP.left S hs
  rw [hP.same _ rfl]
  exact nonzero s a b h

end SignedBinomial
end
end

section
open Finset WeightedSelection SignedBinomial MvPolynomial
noncomputable section
namespace FiberOrientation

variable {V I F K : Type} [Field F] [Field K]

abbrev Token (I : Type) := Σ _ : I, ℕ

def count (d : V → ℕ) (u v : V) := (d u).gcd (d v)

def tokens (s : Finset I) (d : V → ℕ) (l r : I → V) : Finset (Token I) :=
  s.sigma fun i => range (count d (l i) (r i))

def left (d : V → ℕ) (u v : V) : V →₀ ℕ :=
  Finsupp.single u (d v / count d u v)

def charge (d : V → ℕ) (u v : V) (b : Bool) : V →₀ ℕ :=
  if b then left d v u else left d u v

def chosen (d : V → ℕ) (l r : I → V) (b : I → ℕ → Bool) (t : Token I) : V →₀ ℕ :=
  charge d (l t.1) (r t.1) (b t.1 t.2)

def other (d : V → ℕ) (l r : I → V) (b : I → ℕ → Bool) (t : Token I) : V →₀ ℕ :=
  charge d (l t.1) (r t.1) (!b t.1 t.2)

def cost (s : Finset I) (d : V → ℕ) (l r : I → V) (b : I → ℕ → Bool) : V →₀ ℕ :=
  ∑ t ∈ tokens s d l r, chosen d l r b t

theorem weight_charge (d : V → ℕ) (u v : V) (b : Bool) :
    (count d u v : ℤ) * Finsupp.weight (FiberResultant.weight d) (charge d u v b)
      = (d u : ℤ) * d v := by
  cases b
  · simp only [charge,Bool.false_eq_true,↓reduceIte,left,Finsupp.weight_single,
      nsmul_eq_mul,FiberResultant.weight,← mul_assoc,count]
    rw [mul_comm _ (↑(d v / (d u).gcd (d v)) : ℤ),← Nat.cast_mul,
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),mul_comm]
  · simp only [charge,↓reduceIte,left,Finsupp.weight_single,
      nsmul_eq_mul,FiberResultant.weight,← mul_assoc,count]
    rw [Nat.gcd_comm (d v) (d u),mul_comm _ (↑(d u / (d u).gcd (d v)) : ℤ),← Nat.cast_mul,
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem edge_weight (d : V → ℕ) (u v : V) (b : ℕ → Bool) :
    (∑ j ∈ range (count d u v), Finsupp.weight (FiberResultant.weight d)
      (charge d u v (b j))) = (d u : ℤ) * d v := by
  by_cases hg : count d u v = 0
  · have hn := weight_charge d u v false
    rw [hg,Nat.cast_zero,zero_mul] at hn
    rw [hg,range_zero,sum_empty,hn]
  have h (j : ℕ) : Finsupp.weight (FiberResultant.weight d) (charge d u v (b j))
      = Finsupp.weight (FiberResultant.weight d) (charge d u v false) :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg : (count d u v : ℤ) ≠ 0)
      ((weight_charge d u v (b j)).trans (weight_charge d u v false).symm)
  simp only [h,sum_const,card_range,nsmul_eq_mul,weight_charge]

theorem total (s : Finset I) (d : V → ℕ) (l r : I → V) (b : I → ℕ → Bool) :
    Finsupp.weight (FiberResultant.weight d) (cost s d l r b) =
      ∑ i ∈ s, (d (l i):ℤ) * d (r i) := by
  rw [cost,map_sum,tokens,sum_sigma]
  exact sum_congr rfl fun i _ => edge_weight d _ _ _

def sign (F : Type) [Field F] (b : Bool) : F := if b then -1 else 1

theorem oriented (d : V → ℕ) (u v : V) (b : Bool) :
    factor F (charge d u v b) (charge d u v (!b)) =
      C (sign F b) * (X u^(d v/count d u v) - X v^(d u/count d u v)) := by
  cases b <;>
    simp only [factor,charge,sign,left,count,Nat.gcd_comm (d v) (d u),Bool.not_false,
      Bool.not_true,Bool.false_eq_true,↓reduceIte,map_one,map_neg,X_pow_eq_monomial] <;> ring

theorem edge {d : V → ℕ} (hd : ∀ v, 0 < d v)
    {P : V → ℕ → MvPolynomial V F} (hp : EvenFiber.Lower d P)
    (u v : V) (b : ℕ → Bool) :
    ∃ c : F, Principal (FiberResultant.weight d) ((d u:ℤ)*d v)
      (C c * FiberResultant.result d P u v)
      (∏ j ∈ range (count d u v), factor F (charge d u v (b j)) (charge d u v (!b j))) := by
  classical
  obtain ⟨k,hk⟩ := BinomialResultant.compute (d u) (d v) (Nat.add_pos_left (hd u) _)
    (X u : MvPolynomial V F) (X v) (X_ne_zero _) (X_ne_zero _)
  let c := ∏ j ∈ range (count d u v), sign F (b j)
  refine ⟨c * (-1)^k, ?_⟩
  have hh := (Principal.const (FiberResultant.weight d) (c * (-1)^k)).mul
    (FiberResultant.principal hd hp u v)
  rw [zero_add] at hh
  convert hh using 1
  simp only [oriented, prod_mul_distrib, prod_const, card_range, ← map_prod,
    FiberResultant.head,hk,count,map_mul,map_pow,map_neg,map_one]
  have hn : (-1:MvPolynomial V F)^k * (-1)^k = 1 := by
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  rw [mul_assoc (C c),← mul_assoc ((-1:MvPolynomial V F)^k),hn,one_mul]
  rfl

theorem select_of_coeff [Finite V] (s : Finset I) (d : V → ℕ) (hd : ∀ v, 0 < d v)
    (l r : I → V) (b : I → ℕ → Bool)
    (D : V →₀ ℕ) (htot : Finsupp.weight (FiberResultant.weight d) D =
      ∑ i ∈ s, (d (l i):ℤ) * d (r i))
    (hcoef : (∏ t ∈ tokens s d l r, factor F (chosen d l r b t) (other d l r b t)).coeff D ≠ 0)
    (P : I → V → ℕ → MvPolynomial V F) (hp : ∀ i ∈ s, EvenFiber.Lower d (P i))
    (S : V → Finset F) (hs : ∀ v, D v < (S v).card) :
    ∃ x : V → F, (∀ v, x v ∈ S v) ∧ ∀ i ∈ s, ∀ ι : F →+* K, ∀ z,
      EvenFiber.equation d (P i) (ι.comp (eval x)) (l i) z ≠ 0 ∨
      EvenFiber.equation d (P i) (ι.comp (eval x)) (r i) z ≠ 0 := by
  classical
  have h (i : I) (hi : i ∈ s) := edge hd (hp i hi) (l i) (r i) (b i)
  choose! c hc using h
  let A := fun i => C (c i) * FiberResultant.result d (P i) (l i) (r i)
  have ht : Principal (FiberResultant.weight d)
      (Finsupp.weight (FiberResultant.weight d) D)
      (∏ i ∈ s, A i)
      (∏ t ∈ tokens s d l r, factor F (chosen d l r b t) (other d l r b t)) := by
    rw [htot,tokens,prod_sigma]
    exact Principal.prod _ _ _ _ hc
  have hw (v : V) : 0 < FiberResultant.weight d v := by
    unfold FiberResultant.weight
    exact_mod_cast hd v
  obtain ⟨x,hx,he⟩ := weighted _ hw _ D (by rw [ht.same _ rfl]; exact hcoef) ht.left S hs
  rw [eval_prod,prod_ne_zero_iff] at he
  refine ⟨x,hx,fun i hi ι z => FiberResultant.avoid d hd (P i) _ _ _ ?_ z⟩
  have hn := he i hi
  unfold A at hn
  rw [map_mul] at hn
  exact fun hz => right_ne_zero_of_mul hn (ι.injective (hz.trans (map_zero ι).symm))

theorem select [CharZero F] [Finite V] (s : Finset I) (d : V → ℕ) (hd : ∀ v, 0 < d v)
    (l r : I → V) (b : I → ℕ → Bool)
    (hpairs : Balanced (tokens s d l r) (chosen d l r b) (other d l r b))
    (P : I → V → ℕ → MvPolynomial V F) (hp : ∀ i ∈ s, EvenFiber.Lower d (P i))
    (S : V → Finset F) (hs : ∀ v, cost s d l r b v < (S v).card) :
    ∃ x : V → F, (∀ v, x v ∈ S v) ∧ ∀ i ∈ s, ∀ ι : F →+* K, ∀ z,
      EvenFiber.equation d (P i) (ι.comp (eval x)) (l i) z ≠ 0 ∨
      EvenFiber.equation d (P i) (ι.comp (eval x)) (r i) z ≠ 0 := by
  exact select_of_coeff s d hd l r b (cost s d l r b) (total _ _ _ _ _)
    (SignedBinomial.nonzero _ _ _ hpairs) P hp S hs

end FiberOrientation
end
end

section
open Finset WeightedSelection SignedBinomial MvPolynomial FiberOrientation
noncomputable section
namespace FiberRounding

variable {V I F K : Type} [Field F] [Field K]

def half (d : V → ℕ) (u v : V) := (count d u v + 1) / 2

def tax (d : V → ℕ) (u v : V) : V →₀ ℕ :=
  half d u v • (left d u v + left d v u)

def base (F : Type) [Field F] (d : V → ℕ) (u v : V) : MvPolynomial V F :=
  factor F (left d u v) (left d v u)

def square (F : Type) [Field F] (d : V → ℕ) (u v : V) : MvPolynomial V F :=
  (base F d u v * (-base F d u v)) ^ half d u v

theorem base_eq (d : V → ℕ) (u v : V) :
    base F d u v = X u^(d v/count d u v) - X v^(d u/count d u v) := by
  simpa [base,charge,sign] using oriented (F := F) d u v false

theorem nonzero {d : V → ℕ} (hd : ∀ v, 0 < d v) (u v : V) (h : u ≠ v) :
    base F d u v ≠ 0 := by
  classical
  let x : V → F := fun w => if w = u then 1 else 0
  have hk : d u / count d u v ≠ 0 := by
    intro he
    have ht := Nat.div_mul_cancel (Nat.gcd_dvd_left (d u) (d v))
    change d u / count d u v * count d u v = d u at ht
    rw [he,zero_mul] at ht
    exact (hd u).ne ht
  intro hz
  have he := congrArg (eval x) hz
  simp [base_eq, x,h.symm,hk] at he

theorem dual (d : V → ℕ) (u v : V) :
    Mirror (left d u v + left d v u) (base F d u v) (-base F d u v) := by
  have a := Mirror.single (left d u v) (left d v u) (1 : F)
  have b := Mirror.single (left d v u) (left d u v) (1 : F)
  rw [add_comm] at b
  have h := b.neg.add a
  simpa only [base,factor,neg_add_rev,neg_neg] using h

theorem own (ω : V → ℤ) (a : V →₀ ℕ) :
    Principal ω (Finsupp.weight ω a) (monomial a (1:F)) (monomial a 1) := by
  classical
  have h (b : V →₀ ℕ) (hb : Finsupp.weight ω a < Finsupp.weight ω b) :
      (monomial a (1:F)).coeff b = 0 := by
    rw [coeff_monomial,ite_eq_right (fun e => hb.ne (congrArg _ e))]
  exact ⟨h,h,fun _ _ => rfl⟩

theorem same_weight {d : V → ℕ} (hd : ∀ v, 0 < d v) (u v : V) :
    Finsupp.weight (FiberResultant.weight d) (left d u v) =
      Finsupp.weight (FiberResultant.weight d) (left d v u) := by
  have hg : (count d u v:ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ (hd u)).ne'
  exact mul_left_cancel₀ hg ((weight_charge d u v false).trans (weight_charge d u v true).symm)

theorem homogeneous {d : V → ℕ} (hd : ∀ v, 0 < d v) (u v : V) :
    Principal (FiberResultant.weight d)
      (Finsupp.weight (FiberResultant.weight d) (left d u v)) (base F d u v) (base F d u v) := by
  have h := own (F := F) (FiberResultant.weight d) (left d v u)
  rw [← same_weight hd] at h
  exact h.neg.add (own _ _)

theorem power {ω : V → ℤ} {f g : MvPolynomial V F} {k : ℤ}
    (hp : Principal ω k f g) (m : ℕ) : Principal ω ((m:ℤ)*k) (f^m) (g^m) := by
  induction m with
  | zero => simpa using Principal.one (F := F) ω
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hp

theorem certificate {d : V → ℕ} (hd : ∀ v, 0 < d v) (u v : V) (h : u ≠ v) :
    Certified (FiberResultant.weight d) (tax d u v) (square F d u v) := by
  have hg := homogeneous (F := F) hd u v
  let a := left d u v + left d v u
  have hm := Mirror.prod (range (half d u v)) (fun _ => a)
    (fun _ => base F d u v) (fun _ => -base F d u v) (fun _ _ => dual _ _ _)
  rw [sum_const,prod_const,prod_const,card_range] at hm
  refine ⟨_,_,hm,pow_ne_zero _ (nonzero hd _ _ h),?_⟩
  rw [← mul_pow, tax,map_nsmul,nsmul_eq_mul,map_add,← same_weight hd u v]
  exact power (hg.mul hg.neg) _

theorem scale (d : V → ℕ) (u v : V) (φ : K →+* F) :
    MvPolynomial.map φ (square K d u v) = square F d u v := by
  simp [square,base_eq]

theorem pad {d : V → ℕ} (hd : ∀ v, 0 < d v)
    {P : V → ℕ → MvPolynomial V F} (hp : EvenFiber.Lower d P) (u v : V) :
    ∃ q : MvPolynomial V F, Principal (FiberResultant.weight d)
      (Finsupp.weight (FiberResultant.weight d) (tax d u v))
      (q * FiberResultant.result d P u v) (square F d u v) := by
  obtain ⟨c,hc⟩ := edge hd hp u v (fun _ => false)
  have he : (∏ j ∈ range (count d u v),
      factor F (charge d u v false) (charge d u v (!false))) =
        (base F d u v) ^ count d u v := by
    rw [prod_const,card_range]
    rfl
  rw [he] at hc
  let m := 2 * half d u v - count d u v
  have hm : m + count d u v = 2 * half d u v := by
    unfold m half
    omega
  have hh := (Principal.const (FiberResultant.weight d) ((-1:F)^half d u v)).mul
    ((power (homogeneous (F := F) hd u v) m).mul hc)
  refine ⟨C ((-1:F)^half d u v) * (base F d u v ^ m * C c),?_⟩
  have ht : Finsupp.weight (FiberResultant.weight d) (tax d u v) =
      (m:ℤ)*Finsupp.weight (FiberResultant.weight d) (left d u v) + (d u:ℤ)*d v := by
    have hdg := weight_charge d u v false
    change (count d u v:ℤ)*Finsupp.weight (FiberResultant.weight d) (left d u v) = _ at hdg
    rw [tax,map_nsmul,nsmul_eq_mul,map_add,← same_weight hd u v,← hdg,← add_mul,
      ← Nat.cast_add,hm,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [zero_add, ← ht, ← pow_add,hm] at hh
  have hs : C ((-1:F) ^ half d u v) * base F d u v ^ (2*half d u v) = square F d u v := by
    rw [map_pow,map_neg,map_one,pow_mul,← mul_pow,square]
    congr 1
    ring
  rw [hs] at hh
  simpa only [mul_assoc] using hh

theorem select [CharZero F] [Finite V] (s : Finset I) (d : V → ℕ) (hd : ∀ v, 0 < d v)
    (l r : I → V) (hne : ∀ i ∈ s, l i ≠ r i)
    (P : I → V → ℕ → MvPolynomial V F) (hp : ∀ i ∈ s, EvenFiber.Lower d (P i))
    (S : V → Finset F) (hs : ∀ v, (∑ i ∈ s, tax d (l i) (r i)) v < (S v).card) :
    ∃ x : V → F, (∀ v, x v ∈ S v) ∧ ∀ i ∈ s, ∀ ι : F →+* K, ∀ z,
      EvenFiber.equation d (P i) (ι.comp (eval x)) (l i) z ≠ 0 ∨
      EvenFiber.equation d (P i) (ι.comp (eval x)) (r i) z ≠ 0 := by
  classical
  have h (i : I) (hi : i ∈ s) := pad hd (hp i hi) (l i) (r i)
  choose! q hq using h
  let A := fun i => q i * FiberResultant.result d (P i) (l i) (r i)
  let B := fun i => square ℚ d (l i) (r i)
  let φ := Rat.castHom F
  have hc := Certified.prod s (fun i => tax d (l i) (r i)) B
    (fun i hi => certificate hd (l i) (r i) (hne i hi))
  have ht : Principal (FiberResultant.weight d)
      (Finsupp.weight (FiberResultant.weight d) (∑ i ∈ s, tax d (l i) (r i)))
      (∏ i ∈ s, A i) (MvPolynomial.map φ (∏ i ∈ s, B i)) := by
    rw [map_sum,map_prod]
    apply Principal.prod
    intro i hi
    exact (scale d (l i) (r i) φ).symm ▸ hq i hi
  have hw (v : V) : 0 < FiberResultant.weight d v := by
    unfold FiberResultant.weight
    exact_mod_cast hd v
  obtain ⟨x,hx,he⟩ := lift_selection φ hc ht hw S hs
  rw [eval_prod,prod_ne_zero_iff] at he
  refine ⟨x,hx,fun i hi ι z => FiberResultant.avoid d hd (P i) _ _ _ ?_ z⟩
  have hn := he i hi
  unfold A at hn
  rw [map_mul] at hn
  exact fun hz => right_ne_zero_of_mul hn (ι.injective (hz.trans (map_zero ι).symm))

end FiberRounding
end
end

theorem Conjectures.Goldbach.UnequalDegreeRootAvoidance :
  (by
  classical
  exact ∀ (V I F K : Type) [Field F] [Field K] [CharZero F] [Finite V]
    (s : Finset I) (d : V → ℕ) (l r : I → V)
    (P : I → V → ℕ → MvPolynomial V F) (S : V → Finset F),
    let left := fun u v => Finsupp.single u (d v / (d u).gcd (d v))
    let fee := fun u v => (((d u).gcd (d v)+1)/2) • (left u v + left v u)
    let Q := fun (x : V → F) i (ι : F →+* K) v (z : K) =>
      let ψ := ι.comp (MvPolynomial.eval x)
      z^(d v) - ψ (MvPolynomial.X v) + ∑ k ∈ Finset.range (d v), ψ (P i v k) * z^k
    (∀ v, 0 < d v) → (∀ i ∈ s, l i ≠ r i) →
    (∀ i ∈ s, ∀ v k, k < d v → ∀ a, (d v : ℤ) ≤
      Finsupp.weight (fun j => (d j : ℤ)) a + k → (P i v k).coeff a = 0) →
    (∀ v, (∑ i ∈ s, fee (l i) (r i)) v < (S v).card) →
    ∃ x : V → F, (∀ v, x v ∈ S v) ∧ ∀ i ∈ s, ∀ ι : F →+* K, ∀ z,
      Q x i ι (l i) z ≠ 0 ∨ Q x i ι (r i) z ≠ 0) := by
  intro V I F K _ _ _ _ s d l r P S left fee Q hd hne hp hs
  exact FiberRounding.select (K:=K) s d hd l r hne P hp S hs
