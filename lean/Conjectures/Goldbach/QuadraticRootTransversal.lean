import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp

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
  rw [transport, sign_mul, sign_prodCongrLeft, sign_prodCongrRight, Fintype.prod_bool,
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

open Equiv Equiv.Perm Matrix Finset
noncomputable section
namespace PairMoment

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]

theorem alt_change_one (M N : I → Slot I → Slot I → R) (i : I)
    (he : ∀ j, j ≠ i → M j = N j)
    (hs : ∀ a b, M i a b - M i b a = N i a b - N i b a) :
    (∑ π, alt M π) = ∑ π, alt N π := by
  let τ := swap (i,false) (i,true)
  have hne : (i,false) ≠ (i,true) := by simp
  rw [← sub_eq_zero, ← sum_sub_distrib]
  apply sum_involution (fun π _ => π * τ)
  · intro π _
    let B (T : I → Slot I → Slot I → R) (ρ : Perm (Slot I)) :=
      ∏ j ∈ univ.erase i, T j (ρ (j,false)) (ρ (j,true))
    have ha (T : I → Slot I → Slot I → R) (ρ : Perm (Slot I)) :
        alt T ρ = ((sign ρ : ℤ) : R) * (B T ρ * T i (ρ (i,false)) (ρ (i,true))) := by
      unfold alt B
      rw [prod_erase_mul _ _ (mem_univ i)]
    have hb (ρ : Perm (Slot I)) : B M ρ = B N ρ := by
      apply prod_congr rfl
      intro j hj
      rw [he _ (mem_erase.mp hj).1]
    have hc : B N (π * τ) = B N π := by
      apply prod_congr rfl
      intro j hj
      have h := (mem_erase.mp hj).1
      have hf (b : Bool) : τ (j,b) = (j,b) :=
        swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])
      simp only [mul_apply, hf]
    simp only [ha, hb, hc, sign_mul, show sign τ = -1 from sign_swap hne,
      mul_neg, mul_one, Units.val_neg, Int.cast_neg, mul_apply,
      show τ (i,false) = (i,true) from swap_apply_left _ _,
      show τ (i,true) = (i,false) from swap_apply_right _ _]
    rw [sub_eq_iff_eq_add.mp (hs (π (i,false)) (π (i,true)))]
    ring
  · intro π _ _ heq
    have h := congrArg (fun ρ : Perm (Slot I) => ρ (i,false)) heq
    exact hne (π.injective (by simpa [τ, mul_apply] using h.symm))
  · exact fun _ _ => mem_univ _
  · intro π _
    rw [mul_assoc, show τ * τ = 1 by simp [τ], mul_one]

theorem alt_change (M N : I → Slot I → Slot I → R)
    (hs : ∀ i a b, M i a b - M i b a = N i a b - N i b a) :
    (∑ π, alt M π) = ∑ π, alt N π := by
  let T (s : Finset I) (j : I) := if j ∈ s then N j else M j
  have h (s : Finset I) : (∑ π, alt M π) = ∑ π, alt (T s) π := by
    induction s using Finset.induction_on with
    | empty => simp [T]
    | @insert i s hi ih =>
      rw [ih]
      apply alt_change_one _ _ i
      · intro j hj
        simp [T, hj]
      · intro a b
        simpa [T, hi] using hs i a b
  simpa [T] using h univ

theorem compression_skew (M : I → Slot I → Slot I → R) (w : Slot I → ℕ) (k : ℕ)
    (hpair : ∀ i, w (i,false) + w (i,true) = k)
    (hunique : ∀ a b, w a + w b = k → b = (a.1,!a.2))
    (hzero : ∀ i a b, w a + w b < k → M i a b = M i b a) :
    (∑ π, alt M π) = (block M).permanent := by
  let T (i : I) (a b : Slot I) := if w a + w b < k then 0 else M i a b
  have hs (i : I) (a b : Slot I) : M i a b - M i b a = T i a b - T i b a := by
    by_cases h : w a + w b < k
    · simp [T, h, add_comm (w b) (w a), hzero i a b h]
    · simp [T, h, add_comm (w b) (w a)]
  have hb : block M = block T := by
    ext a b
    exact hs b _ _
  rw [alt_change M T hs, hb]
  exact compression T w k hpair hunique fun i a b h => ite_eq_left h

variable {A : I → Type} [∀ i, Fintype (A i)]

def minorMoment (u v w : ∀ i, A i → R) (i : I) (a b : ℕ) : R :=
  ∑ t, w i t * (u i t ^ a * v i t ^ b - u i t ^ b * v i t ^ a)

omit [Fintype I] [DecidableEq I] in
theorem moment_sub (u v w : ∀ i, A i → R) (i : I) (a b : ℕ) :
    moment u v w i a b - moment u v w i b a = minorMoment u v w i a b := by
  rw [moment, moment, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  ring

theorem skew_selection {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
    (u v w : ∀ i, B i → R)
    (hz : ∀ i a b, a+b < 2*n-1 → minorMoment u v w i a b = 0)
    (hn : (Matrix.of fun (j i : Fin n) =>
      minorMoment u v w i j.val (2*n-1-j.val)).permanent ≠ 0) :
    ∃ x : ∀ i, B i, Function.Injective (endpoints u v x) := by
  have hb : (Matrix.of fun (j i : Fin n) => minorMoment u v w i j.val (2*n-1-j.val)) =
      block (table (exponent n) u v w) := by
    ext j i
    simp [block, table, exponent, moment_sub]
  rw [hb, ← compression_skew _ _ _ exponent_pair exponent_unique] at hn
  · exact select_of_alt _ u v w hn
  · intro i a b h
    apply sub_eq_zero.mp
    rw [table, table, moment_sub]
    exact hz i _ _ h

end PairMoment
end

open Finset Polynomial Matrix
noncomputable section
namespace PairMoment

variable {R : Type} [Field R]

def recur {A : Type} [CommRing A] (s p : A) : ℕ → A
  | 0 => 1
  | 1 => s
  | k + 2 => s * recur s p (k+1) - p * recur s p k

theorem coeff_product (f g : R[X]) {a b : ℕ} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    (f*g).coeff (a+b) = f.coeff a * g.coeff b := by
  have h : (f*g).natDegree ≤ f.natDegree + g.natDegree := natDegree_mul_le
  rcases hf.eq_or_lt with rfl | hf
  · rcases hg.eq_or_lt with rfl | hg
    · rw [coeff_mul_degree_add_degree, coeff_natDegree, coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (show (f*g).natDegree < f.natDegree + b by omega),
          coeff_eq_zero_of_natDegree_lt hg, mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (show (f*g).natDegree < a+b by omega),
        coeff_eq_zero_of_natDegree_lt hf, zero_mul]

theorem recur_top (s p : R[X]) (hs : s.natDegree ≤ 1) (hp : p.natDegree ≤ 2) (k : ℕ) :
    (recur s p k).natDegree ≤ k ∧
    (recur s p k).coeff k = recur (s.coeff 1) (p.coeff 2) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [recur]
  | one => simp [recur, hs]
  | more k hi hj =>
    rw [recur, recur]
    constructor
    · apply (natDegree_sub_le _ _).trans
      exact max_le (natDegree_mul_le.trans ((Nat.add_le_add hs hj.1).trans (by omega)))
        (natDegree_mul_le.trans ((Nat.add_le_add hp hi.1).trans (by omega)))
    · rw [coeff_sub]
      have h₁ := coeff_product s _ hs hj.1
      have h₂ := coeff_product p _ hp hi.1
      rw [show 1 + (k+1) = k + 2 by omega, hj.2] at h₁
      rw [show 2 + k = k + 2 by omega, hi.2] at h₂
      rw [h₁,h₂]

theorem recur_value (s p : R[X]) {x y t : R} (hs : s.eval t = x+y) (hp : p.eval t = x*y)
    (k : ℕ) : (y-x) * (recur s p k).eval t = y^(k+1) - x^(k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [recur]
  | one => rw [recur, hs]; ring
  | more k hi hj =>
    rw [recur, eval_sub, eval_mul, eval_mul, hs, hp]
    calc
      _ = (x+y)*((y-x)*(recur s p (k+1)).eval t) - x*y*((y-x)*(recur s p k).eval t) := by ring
      _ = _ := by rw [hj,hi]; ring

theorem minor_top (A : Finset R) (u v : A → R) (s p : R[X])
    (hs : s.natDegree ≤ 1) (hp : p.natDegree ≤ 2)
    (hu : ∀ t : A, s.eval (t : R) = u t + v t) (hv : ∀ t : A, p.eval (t : R) = u t * v t)
    (hd : ∀ t, v t ≠ u t) {N : ℕ} (hA : N < A.card)
    (a b : ℕ) (hab : a < b) (h : a+b ≤ N+1) :
    (∑ t : A, (lagWeight A N t / (v t-u t)) * (u t^a*v t^b - u t^b*v t^a)) =
      if a+b = N+1 then p.coeff 2 ^ a * recur (s.coeff 1) (p.coeff 2) (b-a-1) else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have ht := recur_top s p hs hp k
  let f := p^a * recur s p k
  have hpow : (p^a).natDegree ≤ a*2 := natDegree_pow_le.trans (Nat.mul_le_mul_left a hp)
  have hdeg : f.natDegree ≤ a*2 + k := natDegree_mul_le.trans (Nat.add_le_add hpow ht.1)
  have he (t : A) : u t^a * v t^(a+k+1) - u t^(a+k+1)*v t^a =
      (v t-u t) * f.eval (t : R) := by
    dsimp [f]
    rw [eval_mul, eval_pow, hv, mul_left_comm, recur_value s p (hu t) (hv t) k]
    ring
  simp_rw [he]
  have he' (t : A) : lagWeight A N t / (v t-u t) * ((v t-u t) * f.eval (t : R)) =
      lagWeight A N t * f.eval (t : R) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr (hd t))]
  simp_rw [he']
  rw [lag_read _ _ _ (hdeg.trans_lt (by omega))]
  split
  · next htop =>
    rw [show a+k+1-a-1 = k by omega,
        show N = a*2+k by omega]
    exact (coeff_product _ _ hpow ht.1).trans
      (congrArg₂ (· * ·) (coeff_pow_of_natDegree_le hp) ht.2)
  · next hlow => exact coeff_eq_zero_of_natDegree_lt (by omega)

def rootMatrix {n : ℕ} (s p : Fin n → R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k i => (p i).coeff 2 ^ k.val *
    recur ((s i).coeff 1) ((p i).coeff 2) (2*n-2-2*k.val)

theorem root_selection {n : ℕ} (A : Fin n → Finset R)
    (u v : ∀ i, A i → R) (s p : Fin n → R[X])
    (hs : ∀ i, (s i).natDegree ≤ 1) (hp : ∀ i, (p i).natDegree ≤ 2)
    (hu : ∀ i, ∀ t : A i, (s i).eval (t : R) = u i t + v i t) (hv : ∀ i, ∀ t : A i, (p i).eval (t : R) = u i t * v i t)
    (hd : ∀ i t, v i t ≠ u i t) (hA : ∀ i, 2*n-1 ≤ (A i).card)
    (hn : (rootMatrix s p).permanent ≠ 0) :
    ∃ x : ∀ i, A i, Function.Injective (endpoints u v x) := by
  let w : ∀ i, A i → R := fun i t => lagWeight (A i) (2*n-2) t / (v i t - u i t)
  have hm (i : Fin n) (a b : ℕ) (hab : a < b) (h : a+b ≤ 2*n-1) :
      minorMoment u v w i a b =
      if a+b = 2*n-1 then (p i).coeff 2 ^ a *
        recur ((s i).coeff 1) ((p i).coeff 2) (b-a-1) else 0 := by
    have hi := i.isLt
    have he : 2*n-2+1 = 2*n-1 := by omega
    rw [← he]
    exact minor_top (A i) (u i) (v i) (s i) (p i) (hs i) (hp i) (hu i) (hv i) (hd i)
      (by have := hA i; omega) a b hab (by omega)
  have hzero (i : Fin n) (a b : ℕ) (hab : a < b) (h : a+b < 2*n-1) :
      minorMoment u v w i a b = 0 := by rw [hm i a b hab h.le, ite_eq_right h.ne]
  apply skew_selection u v w
  · intro i a b h
    rcases lt_trichotomy a b with lt | eq | gt
    · exact hzero i a b lt h
    · simp [eq, minorMoment]
    · rw [← moment_sub]
      exact sub_eq_zero.mpr (sub_eq_zero.mp
        ((moment_sub u v w i b a).trans (hzero i b a gt (by omega)))).symm
  · convert hn using 2
    ext k i
    have he : k.val + (2*n-1-k.val) = 2*n-1 := by omega
    simp only [rootMatrix, of_apply]
    rw [hm i _ _ (by omega) he.le, ite_eq_left he,
        show 2*n-1-k.val-k.val-1 = 2*n-2-2*k.val by omega]

theorem recur_line (c : R) (k : ℕ) :
    recur (1+c) c k = ∑ j ∈ range (k+1), c^j := by
  induction k using Nat.twoStepInduction with
  | zero => simp [recur]
  | one => simp [recur, sum_range_succ]
  | more k hi hj =>
    rw [recur, hj, hi, sum_range_succ _ (k+2), sum_range_succ _ (k+1), pow_succ c (k+1)]
    ring

theorem root_matrix_eq {n : ℕ} (s p : Fin n → R[X]) (c : Fin n → R)
    (hs : ∀ i, (s i).coeff 1 = 1+c i) (hp : ∀ i, (p i).coeff 2 = c i) :
    rootMatrix s p = slopeMatrix c := by
  ext k i
  simp only [rootMatrix, slopeMatrix, of_apply, hs, hp, recur_line, kernel]
  rw [show 2*n-1-k.val = k.val + (2*n-2-2*k.val+1) by omega,
      sum_range_add _ k.val (2*n-2-2*k.val+1), add_sub_cancel_left]
  simp [mul_sum, pow_add]

end PairMoment
end

theorem Conjectures.Goldbach.QuadraticRootTransversal :
  (by
  classical
  exact ∀ (R : Type) [Field R] (n : ℕ) (A : Fin n → Finset R) (u v : ∀ i, A i → R)
    (s p : Fin n → Polynomial R) (H : Fin n → ℕ → R),
    (∀ i, (s i).natDegree ≤ 1) → (∀ i, (p i).natDegree ≤ 2) →
    (∀ i, ∀ t : A i, (s i).eval (t:R) = u i t + v i t) →
    (∀ i, ∀ t : A i, (p i).eval (t:R) = u i t * v i t) →
    (∀ i t, v i t ≠ u i t) → (∀ i, 2*n-1 ≤ (A i).card) →
    (∀ i, H i 0 = 1) → (∀ i, H i 1 = (s i).coeff 1) →
    (∀ i k, H i (k+2) = (s i).coeff 1 * H i (k+1) - (p i).coeff 2 * H i k) →
    let M : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun k i => (p i).coeff 2 ^ k.val * H i (2*n-2-2*k.val)
    M.permanent ≠ 0 →
    ∃ x : ∀ i, A i, Function.Injective (fun z : Fin n × Bool =>
      if z.2 then v z.1 (x z.1) else u z.1 (x z.1))) := by
  intro R _ n A u v s p H hs hp hu hv hd hA h0 h1 step
  dsimp only
  intro h
  apply PairMoment.root_selection A u v s p hs hp hu hv hd hA
  have hh (i : Fin n) (k : ℕ) : H i k =
      PairMoment.recur ((s i).coeff 1) ((p i).coeff 2) k := by
    induction k using Nat.twoStepInduction with
    | zero => simpa [PairMoment.recur] using h0 i
    | one => simpa [PairMoment.recur] using h1 i
    | more k hi hj => rw [step, hi, hj, PairMoment.recur]
  simpa only [hh,PairMoment.rootMatrix] using h
