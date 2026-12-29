import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M01
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M04
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime

noncomputable section

-- === StanleyM3.HFT.Bezout ===
section
/-! Eight explicit Bezout identities for the two columns in each row of
the HFT table. Each equality is proved in the polynomial ring itself. -/
namespace StanleyM3.HFT.Cert
open Polynomial

abbrev F := ZMod 101
instance prime101 : Fact (Nat.Prime 101) := ⟨by norm_num⟩

theorem char101 : (101 : F[X]) = 0 := by
  have h : (101 : F) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (C : F →+* F[X]) h

-- Row 1, (), columns 0 and 0.
def left1 : F[X] := 1
def right1 : F[X] := 1
def u1 : F[X] := 0
def v1 : F[X] := 1

theorem bezout1 : u1 * left1 + v1 * right1 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (0) := by unfold u1 left1 v1 right1; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime1 : IsCoprime left1 right1 := ⟨u1,v1,bezout1⟩

-- Row 2, (()), columns 0 and 1.
def left2 : F[X] := 4 + 2 * X
def right2 : F[X] := 2
def u2 : F[X] := 0
def v2 : F[X] := 51

theorem bezout2 : u2 * left2 + v2 * right2 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (1) := by unfold u2 left2 v2 right2; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime2 : IsCoprime left2 right2 := ⟨u2,v2,bezout2⟩

-- Row 3, (()()), columns 0 and 1.
def left3 : F[X] := 57 + 18 * X + 95 * X ^ 2
def right3 : F[X] := 57 + 2 * X
def u3 : F[X] := 86
def v3 : F[X] := 54 + 56 * X

theorem bezout3 : u3 * left3 + v3 * right3 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (79 + 48 * X + 82 * X ^ 2) := by unfold u3 left3 v3 right3; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime3 : IsCoprime left3 right3 := ⟨u3,v3,bezout3⟩

-- Row 4, ((())), columns 0 and 1.
def left4 : F[X] := 99 + 52 * X + 6 * X ^ 2
def right4 : F[X] := 22 + 31 * X
def u4 : F[X] := 48
def v4 : F[X] := 9 + 7 * X

theorem bezout4 : u4 * left4 + v4 * right4 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (49 + 29 * X + 5 * X ^ 2) := by unfold u4 left4 v4 right4; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime4 : IsCoprime left4 right4 := ⟨u4,v4,bezout4⟩

-- Row 5, (()()()), columns 0 and 2.
def left5 : F[X] := 70 + 70 * X + 47 * X ^ 2 + 36 * X ^ 3 + 62 * X ^ 4 + 37 * X ^ 5
def right5 : F[X] := 2 + 90 * X + 62 * X ^ 2 + 36 * X ^ 3 + 44 * X ^ 4
def u5 : F[X] := 22 + 41 * X + 24 * X ^ 2 + 38 * X ^ 3
def v5 : F[X] := 89 + 52 * X + 88 * X ^ 2 + 53 * X ^ 3 + 92 * X ^ 4

theorem bezout5 : u5 * left5 + v5 * right5 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (17 + 124 * X + 158 * X ^ 2 + 213 * X ^ 3 + 226 * X ^ 4 + 228 * X ^ 5 + 157 * X ^ 6 + 88 * X ^ 7 + 54 * X ^ 8) := by unfold u5 left5 v5 right5; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime5 : IsCoprime left5 right5 := ⟨u5,v5,bezout5⟩

-- Row 6, (()(())), columns 0 and 1.
def left6 : F[X] := 79 + 77 * X + 37 * X ^ 2 + 48 * X ^ 3 + 28 * X ^ 4
def right6 : F[X] := 29 + 70 * X ^ 2 + 91 * X ^ 3 + 69 * X ^ 4
def u6 : F[X] := 81 + 100 * X + 43 * X ^ 2 + 27 * X ^ 3
def v6 : F[X] := 58 + 21 * X + 81 * X ^ 2 + 11 * X ^ 3

theorem bezout6 : u6 * left6 + v6 * right6 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (80 + 146 * X + 203 * X ^ 2 + 199 * X ^ 3 + 221 * X ^ 4 + 153 * X ^ 5 + 90 * X ^ 6 + 15 * X ^ 7) := by unfold u6 left6 v6 right6; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime6 : IsCoprime left6 right6 := ⟨u6,v6,bezout6⟩

-- Row 7, ((()())), columns 0 and 1.
def left7 : F[X] := 88 + 69 * X + 59 * X ^ 2 + 98 * X ^ 3 + 77 * X ^ 4
def right7 : F[X] := 66 + 6 * X + 65 * X ^ 2 + 70 * X ^ 3 + 24 * X ^ 4
def u7 : F[X] := 74 + 40 * X + 4 * X ^ 2 + 82 * X ^ 3
def v7 : F[X] := 10 + 36 * X ^ 2 + 82 * X ^ 3

theorem bezout7 : u7 * left7 + v7 * right7 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (71 + 86 * X + 104 * X ^ 2 + 232 * X ^ 3 + 184 * X ^ 4 + 160 * X ^ 5 + 148 * X ^ 6 + 82 * X ^ 7) := by unfold u7 left7 v7 right7; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime7 : IsCoprime left7 right7 := ⟨u7,v7,bezout7⟩

-- Row 8, (((()))), columns 0 and 1.
def left8 : F[X] := 14 + 2 * X + 88 * X ^ 2 + 28 * X ^ 3 + 23 * X ^ 4 + 64 * X ^ 5
def right8 : F[X] := 11 + 82 * X + 17 * X ^ 2 + 88 * X ^ 4
def u8 : F[X] := 38 + 20 * X + 79 * X ^ 2 + 10 * X ^ 3
def v8 : F[X] := 16 + 32 * X + 8 * X ^ 2 + 57 * X ^ 3 + 57 * X ^ 4

theorem bezout8 : u8 * left8 + v8 * right8 = 1 := by
  calc
    _ = 1 + (101 : F[X]) * (7 + 20 * X + 74 * X ^ 2 + 49 * X ^ 3 + 151 * X ^ 4 + 143 * X ^ 5 + 50 * X ^ 6 + 102 * X ^ 7 + 56 * X ^ 8) := by unfold u8 left8 v8 right8; ring
    _ = 1 := by rw [char101, zero_mul, add_zero]

theorem coprime8 : IsCoprime left8 right8 := ⟨u8,v8,bezout8⟩

end StanleyM3.HFT.Cert
end

-- === StanleyM3.HFT.Divisibility ===
section
namespace StanleyM3.HFT
open RTree Polynomial UniqueFactorizationMonoid EuclideanDomain

variable {K : Type} [Field K]

theorem derivative_cover (d b : K[X])
    (cover : ∀ q : K[X], Prime q → q ∣ d → q ∣ b) :
    d ∣ derivative d * b := by
  classical
  have hr : radical d ∣ b := by
    unfold radical
    apply Finset.prod_dvd_of_isRelPrime
    · exact pairwise_primeFactors_isRelPrime
    intro q hq
    have h := mem_primeFactors.mp hq
    exact cover q (prime_of_normalized_factor q h) (dvd_of_mem_normalizedFactors h)
  rw [mul_comm]
  simpa only [radical_mul_divRadical] using mul_dvd_mul hr (divRadical_dvd_derivative d)

theorem prime_in_forest {q : K[X]} (hq : Prime q) (π : R →+* K)
    (s : Multiset RTree) (hd : q ∣ (s.map D).prod.map π) :
    ∃ x ∈ s, q ∣ x.D.map π := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.map_one] at hd
    exact (hq.not_isUnit (isUnit_of_dvd_one hd)).elim
  | @cons x s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,hq.dvd_mul] at hd
    rcases hd with h|h
    · exact ⟨x, by simp, h⟩
    · obtain ⟨y,hy,e⟩ := ih h
      exact ⟨y,Multiset.mem_cons_of_mem hy,e⟩

/-- A partner contributes either its full polynomial (smaller order) or
a difference with the initial power of T removed (equal order). -/
def Supplies {A : Type} [CommRing A] (d y b : A[X]) : Prop :=
  y ∣ b ∨ ∃ (v : A[X]) (e : ℕ), y - d = X ^ e * v ∧ v ∣ b

theorem Supplies.covers {d y b q : K[X]} (hs : Supplies d y b)
    (hn : d.coeff 0 ≠ 0) (hq : Prime q) (hd : q ∣ d) (hy : q ∣ y) :
    q ∣ b := by
  rcases hs with h | ⟨v,e,hv,hb⟩
  · exact hy.trans h
  have h := dvd_sub hy hd
  rw [hv, hq.dvd_mul] at h
  rcases h with hx | h
  · have hX := hq.dvd_of_dvd_pow hx
    exact (hn (X_dvd_iff.mp ((hq.irreducible.dvd_symm irreducible_X hX).trans hd))).elim
  · exact h.trans hb

/-- The divisibility step in the proof of small indices. No assumptions
on repeated roots or distinct choices of partners are needed. -/
theorem D_dvd_B (π : R →+* K) {s t : Multiset RTree} {x : RTree}
    (hx : x ∈ s) (hu : π x.U ≠ 0)
    (he : (s.map D).prod.map π = (t.map D).prod.map π)
    (b : K[X]) (cover : ∀ y ∈ t, Supplies (x.D.map π) (y.D.map π) b) :
    x.D.map π ∣ derivative (x.L.map π) * b := by
  have hn : (x.D.map π).coeff 0 ≠ 0 := by
    rw [coeff_map, RTree.D_eq, L_eq]
    simpa using hu
  have deriv : derivative (x.D.map π) = derivative (x.L.map π) := by
    rw [RTree.D_eq, Polynomial.map_add, Polynomial.map_C, derivative_add, derivative_C, add_zero]
  rw [← deriv]
  apply derivative_cover
  intro q hq hd
  have h : x.D.map π ∣ (s.map D).prod.map π := by
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul]
    exact dvd_mul_right _ _
  rw [he] at h
  obtain ⟨y,hy,hdy⟩ := prime_in_forest hq π t (hd.trans h)
  exact (cover y hy).covers hn hq hd hdy

end StanleyM3.HFT
end

-- === StanleyM3.HFT.Columns ===
section
/-! Monic division over arbitrary coefficient rings. Write V for the
inner indeterminate. Reduction modulo L(T) - V computes all b_i(V).
The second operation after reducing can be specialization or evaluation. -/
namespace StanleyM3.HFT
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]

def divisor (l : A[X]) : A[X][X] := l.map C - C X
def column (l b : A[X]) (i : ℕ) : A[X] := ((b.map C) %ₘ divisor l).coeff i

variable {l : A[X]} [Nontrivial A]

theorem divisor_info (hm : l.Monic) (hd : 0 < l.natDegree) :
    (divisor l).Monic ∧ (divisor l).natDegree = l.natDegree := by
  have h : (C X : A[X][X]).natDegree < (l.map C).natDegree := by
    rw [natDegree_C, hm.natDegree_map]; exact hd
  exact ⟨(hm.map _).sub_of_left (degree_lt_degree h),
    (natDegree_sub_eq_left_of_natDegree_lt h).trans (hm.natDegree_map _)⟩

theorem column_low (hm : l.Monic) {b : A[X]} (hb : b.natDegree < l.natDegree) (i : ℕ) :
    column l b i = C (b.coeff i) := by
  obtain ⟨h,d⟩ := divisor_info hm (Nat.zero_le _ |>.trans_lt hb)
  have hlt : (b.map C).natDegree < (divisor l).natDegree :=
    d.symm ▸ (natDegree_map_le.trans_lt hb)
  rw [column, (modByMonic_eq_self_iff h).mpr (degree_lt_degree hlt), coeff_map]

theorem column_step (hm : l.Monic) (hd : 0 < l.natDegree) (a b : A[X]) (i : ℕ) :
    column l (a + l * b) i = column l a i + X * column l b i := by
  have h := (divisor_info hm hd).1
  have e : (divisor l) ∣ (l.map C * b.map C - C X * b.map C) := by
    rw [← sub_mul]; exact dvd_mul_right _ _
  simp only [column, Polynomial.map_add, Polynomial.map_mul, add_modByMonic,
    modByMonic_eq_of_dvd_sub h e, C_mul', smul_modByMonic, coeff_add]
  rw [smul_eq_C_mul, coeff_C_mul]

theorem column_rec (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (i : ℕ) :
    column l b i = C ((b %ₘ l).coeff i) + X * column l (b /ₘ l) i := by
  have h1 : l ≠ 1 := by intro e; simp [e] at hd
  have h := column_step hm hd (b %ₘ l) (b /ₘ l) i
  rwa [modByMonic_add_div, column_low hm (natDegree_modByMonic_lt _ hm h1)] at h

theorem column_bound (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X])
    (q : ℕ) (h : b.natDegree < l.natDegree * (q+1)) (i : ℕ) :
    (column l b i).natDegree ≤ q := by
  induction q generalizing b with
  | zero =>
    simp only [zero_add, mul_one] at h
    simp [column_low hm h]
  | succ q ih =>
    rw [column_rec hm hd]
    apply natDegree_add_le_of_degree_le (by simp)
    have ht : (b /ₘ l).natDegree < l.natDegree * (q+1) := by
      rw [natDegree_divByMonic _ hm]
      rw [Nat.mul_succ l.natDegree (q+1)] at h
      have : 0 < l.natDegree * (q+1) := Nat.mul_pos hd (Nat.succ_pos q)
      omega
    apply natDegree_mul_le.trans
    rw [natDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right (ih _ ht) _

theorem column_lead (hm : l.Monic) (b : A[X]) (q h : ℕ) (hh : h < l.natDegree)
    (he : b.natDegree = l.natDegree * q + h) :
    (column l b h).coeff q = b.leadingCoeff := by
  have hd : 0 < l.natDegree := by omega
  induction q generalizing b with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add] at he
    rw [column_low hm (he.trans_lt hh), ← he, coeff_natDegree, coeff_C_zero]
  | succ q ih =>
    rw [Nat.mul_succ] at he
    have hdeg : l.degree ≤ b.degree := by
      have hb : b ≠ 0 := by intro e; rw [e,natDegree_zero] at he; omega
      rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hb]
      exact_mod_cast (show l.natDegree ≤ b.natDegree by omega)
    rw [column_rec hm hd, coeff_add, coeff_X_mul, coeff_C, ite_eq_right (by omega), zero_add,
      ih (b /ₘ l) (by rw [natDegree_divByMonic _ hm]; omega),
      leadingCoeff_divByMonic_of_monic hm hdeg]

theorem column_map (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (i : ℕ)
    (φ : A →+* B) : (column l b i).map φ = column (l.map φ) (b.map φ) i := by
  change mapRingHom φ _ = _
  unfold column
  rw [← coeff_map, map_modByMonic _ (divisor_info hm hd).1]
  simp only [divisor, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map,
    mapRingHom_comp_C, show mapRingHom φ X = X from Polynomial.map_X _]

theorem column_eval (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (i : ℕ)
    (u : A) (h : l + C u ∣ b) : (column l b i).eval (-u) = 0 := by
  change evalRingHom (-u) _ = _
  unfold column
  rw [← coeff_map, map_modByMonic _ (divisor_info hm hd).1]
  have ev : (evalRingHom (-u)).comp C = RingHom.id A := by ext; simp
  simp only [divisor, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, ev,
    map_id, coe_evalRingHom, eval_X, map_neg, sub_neg_eq_add]
  have mm : (l + C u).Monic := hm.add_of_left (degree_lt_degree (by simpa using hd))
  rw [(modByMonic_eq_zero_iff_dvd mm).mpr h,coeff_zero]

variable {K F : Type} [CommRing K] [Nontrivial K] [CommRing F] [IsDomain F]

omit [Nontrivial A] [Nontrivial K] in
/-- Integral specialization without dividing by any coefficient. The
Sylvester determinant is taken at the *bounds* q,q, so only the first
column must retain its degree. This also handles a constant second column. -/
theorem lift_coprime (π : A →+* K) (inj : Function.Injective π) (φ : A →+* F)
    (a b : A[X]) (q : ℕ) (ha : a.natDegree ≤ q) (hb : b.natDegree ≤ q)
    (hl : (a.map φ).coeff q ≠ 0) (hc : IsCoprime (a.map φ) (b.map φ))
    (v : K) (ea : (a.map π).eval v = 0) (eb : (b.map π).eval v = 0) : False := by
  by_cases hq : q = 0
  · subst q
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ha)
    rw [e, Polynomial.map_C, eval_C] at ea
    have hz := inj (ea.trans (map_zero π).symm)
    rw [Polynomial.coeff_map,hz,map_zero] at hl
    exact hl rfl
  have h1 := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans ha) hl
  have h2 : (b.map φ).natDegree ≤ q := natDegree_map_le.trans hb
  have hr : (a.map φ).resultant (b.map φ) q q ≠ 0 := by
    let d := q - (b.map φ).natDegree
    have e : (b.map φ).natDegree + d = q := Nat.add_sub_of_le h2
    have hn := resultant_ne_zero _ _ hc
    rw [h1] at hn
    have e' := resultant_add_right_deg (a.map φ) (b.map φ) q _ d le_rfl
    rw [e] at e'
    rw [e']
    exact mul_ne_zero (pow_ne_zero _ hl) hn
  obtain ⟨u,w,_,_,huw⟩ := exists_mul_add_mul_eq_C_resultant a b ha hb (.inl hq)
  have he := congrArg (fun z : A[X] => (z.map π).eval v) huw
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_C,
    eval_add, eval_mul, ea, eb, zero_mul, add_zero] at he
  have hzero : a.resultant b q q = 0 := inj (he.symm.trans (map_zero π).symm)
  apply hr
  rw [resultant_map_map, hzero, map_zero]

theorem exclude_row (π : A →+* K) (inj : Function.Injective π) (φ : A →+* F)
    (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (q i j : ℕ)
    (hb : b.natDegree < l.natDegree * (q+1))
    (hl : (column (l.map φ) (b.map φ) i).coeff q ≠ 0)
    (hc : IsCoprime (column (l.map φ) (b.map φ) i) (column (l.map φ) (b.map φ) j))
    (u : K) (ht : l.map π + C u ∣ b.map π) : False := by
  rw [← column_map hm hd] at hl
  rw [← column_map hm hd, ← column_map hm hd] at hc
  apply lift_coprime π inj φ _ _ q (column_bound hm hd b q hb i)
    (column_bound hm hd b q hb j) hl hc (-u)
  · rw [column_map hm hd]
    exact column_eval (hm.map π) (by rwa [hm.natDegree_map]) _ _ u ht
  · rw [column_map hm hd]
    exact column_eval (hm.map π) (by rwa [hm.natDegree_map]) _ _ u ht

end StanleyM3.HFT
end

-- === StanleyM3.HFT.Gauss ===
section
namespace StanleyM3.HFT
open Polynomial
variable {A K F : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [Field K] [CommRing F] [IsDomain F]

/-- An integral polynomial vanishing at v supplies a primitive irreducible
equation. Here V is already the translated top variable -U. -/
theorem primitive_factor (π : A →+* K) (inj : Function.Injective π) (v : K)
    (a : A[X]) (ha : a ≠ 0) (ea : (a.map π).eval v = 0) :
    ∃ g : A[X], Irreducible g ∧ g.IsPrimitive ∧ 0 < g.natDegree ∧
      g ∣ a ∧ (g.map π).eval v = 0 := by
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (ha rfl).elim
  | unit a hu =>
    exact ((hu.map ((evalRingHom v).comp (mapRingHom π))).ne_zero ea).elim
  | mul a g ha' hg ih =>
    rw [Polynomial.map_mul,eval_mul] at ea
    rcases mul_eq_zero.mp ea with e|e
    · have hd : g.natDegree ≠ 0 := by
        intro h
        have hc := eq_C_of_natDegree_eq_zero h
        rw [hc,Polynomial.map_C,eval_C] at e
        have hz := inj (e.trans (map_zero π).symm)
        exact hg.ne_zero (by rw [hc,hz,map_zero])
      exact ⟨g,hg,hg.isPrimitive hd,Nat.pos_of_ne_zero hd,dvd_mul_right _ _,e⟩
    · obtain ⟨g',h1,h2,h3,h4,h5⟩ := ih ha' e
      exact ⟨g',h1,h2,h3,dvd_mul_of_dvd_right h4 _,h5⟩

/-- Gauss's lemma, with no reduction of a fraction modulo a prime. -/
theorem gauss_dvd (π : A →+* K) (inj : Function.Injective π) (v : K)
    {g b : A[X]} (hg : Irreducible g) (hp : g.IsPrimitive)
    (eg : (g.map π).eval v = 0) (eb : (b.map π).eval v = 0) : g ∣ b := by
  let _ := Classical.arbitrary (NormalizedGCDMonoid A)
  let ι := algebraMap A (FractionRing A)
  let ρ : FractionRing A →+* K := IsFractionRing.lift inj
  have eq : ρ.comp ι = π := RingHom.ext (IsFractionRing.lift_algebraMap inj)
  apply hp.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing A)
  by_contra h
  have hi : Irreducible (g.map ι) := hp.irreducible_iff_irreducible_map_fraction_map.mp hg
  have hc := (hi.coprime_iff_not_dvd.mpr h).map ((evalRingHom v).comp (mapRingHom ρ))
  change IsCoprime (((g.map ι).map ρ).eval v) (((b.map ι).map ρ).eval v) at hc
  rw [Polynomial.map_map,Polynomial.map_map,eq,eg,eb] at hc
  exact (hc.isUnit_of_dvd (dvd_refl _)).ne_zero rfl

theorem gauss_exclude (π : A →+* K) (inj : Function.Injective π) (φ : A →+* F)
    (a b : A[X]) (q : ℕ) (ha : a.natDegree ≤ q)
    (hl : (a.map φ).coeff q ≠ 0) (hc : IsCoprime (a.map φ) (b.map φ))
    (v : K) (ea : (a.map π).eval v = 0) (eb : (b.map π).eval v = 0) : False := by
  have hn : a.map φ ≠ 0 := by intro e; rw [e,coeff_zero] at hl; contradiction
  have hn' : a ≠ 0 := by intro e; rw [e,Polynomial.map_zero] at hn; contradiction
  obtain ⟨g,hg,hp,hd,hga,eg⟩ := primitive_factor π inj v a hn' ea
  have hgb := gauss_dvd π inj v hg hp eg eb
  have hu := hc.isUnit_of_dvd' (map_dvd (mapRingHom φ) hga) (map_dvd (mapRingHom φ) hgb)
  have hz : (g.map φ).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have he := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_map_le.trans ha) hl
  obtain ⟨d,rfl⟩ := hga
  have hdn := right_ne_zero_of_mul hn'
  rw [natDegree_mul hg.ne_zero hdn] at ha
  rw [Polynomial.map_mul] at hn he
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn), hz] at he
  have hd' := natDegree_map_le (f := φ) (p := d)
  omega

theorem exclude_gauss (π : A →+* K) (inj : Function.Injective π) (φ : A →+* F)
    {l : A[X]} (hm : l.Monic) (hd : 0 < l.natDegree) (b : A[X]) (q i j : ℕ)
    (hb : b.natDegree < l.natDegree * (q+1))
    (hl : (column (l.map φ) (b.map φ) i).coeff q ≠ 0)
    (hc : IsCoprime (column (l.map φ) (b.map φ) i) (column (l.map φ) (b.map φ) j))
    (u : K) (ht : l.map π + C u ∣ b.map π) : False := by
  rw [← column_map hm hd] at hl
  rw [← column_map hm hd, ← column_map hm hd] at hc
  apply gauss_exclude π inj φ _ _ q (column_bound hm hd b q hb i) hl hc (-u)
  · rw [column_map hm hd]
    exact column_eval (hm.map π) (by rwa [hm.natDegree_map]) _ _ u ht
  · rw [column_map hm hd]
    exact column_eval (hm.map π) (by rwa [hm.natDegree_map]) _ _ u ht

end StanleyM3.HFT
end

-- === StanleyM3.HFT.Integral ===
section
/-! Embed the integral lower-variable ring into the residue field.
The two maps from Low are kept separate: there is no reduction of a
rational function modulo 101. -/
namespace StanleyM3.HFT
open RTree Polynomial

abbrev Low (n : ℕ) := MvPolynomial (Fin n) ℤ
def inc (n : ℕ) : Low n →+* R :=
  (MvPolynomial.rename (R := ℚ) (fun i : Fin n => i.val + 1)).toRingHom.comp
    (MvPolynomial.map (Int.castRingHom ℚ))

theorem inc_var {n : ℕ} (i : Fin n) :
    inc n (MvPolynomial.X i) = p (i.val + 1) := by simp [inc,p]

theorem inc_injective (n : ℕ) : Function.Injective (inc n) :=
  (MvPolynomial.rename_injective (R := ℚ) (fun i : Fin n => i.val + 1)
    (fun _ _ e => Fin.ext (Nat.add_right_cancel e))).comp
    (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)

theorem inc_vars {n i : ℕ} (a : Low n) (h : i ∈ (inc n a).vars) :
    1 ≤ i ∧ i < n+1 := by
  obtain ⟨j,_,rfl⟩ := MvPolynomial.mem_vars_rename (fun j : Fin n => j.val + 1)
    (MvPolynomial.map (Int.castRingHom ℚ) a) h
  omega

theorem inc_below {n : ℕ} (a : Low n) : Below (n+1) (inc n a) := by
  intro φ hφ
  have e : MvPolynomial.aeval (fun i => φ (p i)) = φ :=
    MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ _
  conv_lhs => rw [← e]
  exact unchanged _ fun i hi => hφ i (inc_vars a hi).2

theorem low_injective {n : ℕ} {f : R} (hf : Factor f (n+1)) :
    Function.Injective ((toK f (n+1)).comp (inc n)) := by
  intro a b h
  rw [← sub_eq_zero, ← map_sub] at h
  change toK f (n+1) (inc n (a-b)) = 0 at h
  have hc : cut (n+1) (inc n (a-b)) = inc n (a-b) := by
    apply unchanged
    intro i hi
    have hi' := inc_vars _ hi
    simp [hi'.1,hi'.2.le]
  rw [hf.toK_zero,hc] at h
  exact sub_eq_zero.mp (inc_injective n ((hf.lower (inc_below _) h).trans
    (map_zero (inc n)).symm))

def sample (n : ℕ) : Low n →+* Cert.F :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i =>
    if i.val = 0 then 2 else if i.val = 1 then 5 else 11)

theorem sample_var {n : ℕ} (i : Fin n) : sample n (MvPolynomial.X i) =
    if i.val = 0 then 2 else if i.val = 1 then 5 else 11 :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem Supplies.map {A B : Type} [CommRing A] [CommRing B] {d y b : A[X]}
    (h : Supplies d y b) (φ : A →+* B) :
    Supplies (d.map φ) (y.map φ) (b.map φ) := by
  rcases h with ⟨k, hk⟩ | ⟨v, e, he, k, hk⟩
  · exact Or.inl ⟨k.map φ, by rw [hk, Polynomial.map_mul]⟩
  · refine Or.inr ⟨v.map φ, e, ?_, k.map φ, by rw [hk, Polynomial.map_mul]⟩
    rw [← Polynomial.map_sub, he, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- Data for a single row, entirely independent of the hypothetical f. -/
structure Row (x : RTree) (n : ℕ) (l b : Polynomial (Low n)) (q i j : ℕ) : Prop where
  size : x.order = n+1
  core : l.map (inc n) = x.L
  monic : l.Monic
  deg : l.natDegree = n+1
  partners : ∀ y : RTree, y.order ≤ n+1 → y ≠ x → Supplies x.D y.D (b.map (inc n))
  bound : (derivative l * b).natDegree < (n+1)*(q+1)
  lead : (column (l.map (sample n)) ((derivative l * b).map (sample n)) i).coeff q ≠ 0
  cert : IsCoprime (column (l.map (sample n)) ((derivative l * b).map (sample n)) i)
    (column (l.map (sample n)) ((derivative l * b).map (sample n)) j)

theorem Row.exclude {x : RTree} {n q i j : ℕ} {l b : Polynomial (Low n)} (row : Row x n l b q i j)
    {f : R} (hf : Factor f (n+1)) {s t : Multiset RTree} (h : Bags f (n+1) s t)
    (hx : x ∈ s) : False := by
  let _ := hf.base_domain
  have ht := D_dvd_B (toK f (n+1)) hx (h.nonzero x row.size) h.product
    ((b.map (inc n)).map (toK f (n+1))) (fun y hy =>
      (row.partners y (h.bound y (Multiset.mem_add.mpr (.inr hy)))
        (fun ey => Multiset.disjoint_left.mp h.disjoint hx (ey ▸ hy))).map _)
  have hd : 0 < l.natDegree := by rw [row.deg]; omega
  apply exclude_gauss _ (low_injective hf) (sample n) row.monic hd (derivative l * b) q i j
    (by rw [row.deg]; exact row.bound) row.lead row.cert (toK f (n+1) x.U)
  rw [Polynomial.map_mul, ← derivative_map, ← Polynomial.map_map, ← Polynomial.map_map,
    row.core]
  rw [RTree.D_eq, Polynomial.map_add, Polynomial.map_C] at ht
  exact ht

end StanleyM3.HFT
end

-- === StanleyM3.HFT.PureExtension ===
section
open Polynomial
namespace StanleyM3.HFT

/-- Adjoining arbitrarily many indeterminates preserves irreducibility. -/
theorem irr_adjoin (σ : Type) {K : Type} [Field K] {f : K[X]} (hf : Irreducible f) :
    Irreducible (f.map (MvPolynomial.C : K →+* MvPolynomial σ K)) := by
  let E := (MvPolynomial.optionEquivLeft K σ).symm.trans (MvPolynomial.optionEquivRight K σ)
  have he : E.toRingEquiv.toRingHom.comp (mapRingHom MvPolynomial.C) =
      (MvPolynomial.C : K[X] →+* MvPolynomial σ K[X]) := by
    apply Polynomial.ringHom_ext
    · intro a
      change E ((C a).map _) = _
      rw [Polynomial.map_C,← MvPolynomial.optionEquivLeft_C]
      simp [E]
    · change E (X.map _) = _
      rw [Polynomial.map_X,← MvPolynomial.optionEquivLeft_X_none]
      simp [E]
  have eq : E (f.map MvPolynomial.C) = MvPolynomial.C f := DFunLike.congr_fun he f
  apply Prime.irreducible
  rw [← MulEquiv.prime_iff E.toMulEquiv]
  change Prime (E _)
  rw [eq,MvPolynomial.prime_C_iff]
  exact hf.prime

theorem cyclotomic_pure (σ : Type) (K : Type) [Field K] [Algebra (MvPolynomial σ ℚ) K]
    [IsFractionRing (MvPolynomial σ ℚ) K] {m : ℕ} (hm : 0 < m) :
    Irreducible (cyclotomic m K) := by
  have h := irr_adjoin σ (cyclotomic.irreducible_rat hm)
  rw [map_cyclotomic] at h
  rw [← map_cyclotomic m (algebraMap (MvPolynomial σ ℚ) K)]
  exact (cyclotomic.monic _ _).isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp h

/-- Paper §3, Lemma 'Affine orbits', over the field of rational functions
in an arbitrary set of variables. The roots are taken in an algebraic closure. -/
theorem orbits (σ : Type) (K : Type) [Field K] [CharZero K]
    [Algebra (MvPolynomial σ ℚ) K] [IsFractionRing (MvPolynomial σ ℚ) K]
    {L : Type} [Field L] [Algebra K L] [IsAlgClosure K L]
    {m : ℕ} [NeZero m] {ζ a : L} (hζ : IsPrimitiveRoot ζ m) (ha : a ≠ 0) :
    ∃ i : ZMod m, m.totient ≤ Affine.loss m * (minpoly K (a * ζ^i.val)).natDegree :=
  Galois.degree_orbit K hζ ha (cyclotomic_pure σ K (NeZero.pos _))

end StanleyM3.HFT
end

-- === StanleyM3.HFT.DirectionClasses ===
section
open IntermediateField Polynomial Module
namespace StanleyM3.HFT
open Galois
variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] [IsAlgClosure K L]
  {M D k p j r q : ℕ} [NeZero M] {ζ a : L}

theorem adjacent_degree (h : Direction M D k p j) (hζ : IsPrimitiveRoot ζ M)
    (hc : Irreducible (cyclotomic M K)) {x y : L} (hxy : y/x = ζ)
    (hx : (minpoly K x).natDegree < D) (hy : (minpoly K y).natDegree < D) : False := by
  have he (z : L) := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) z)
  let E := K⟮x⟯ ⊔ K⟮y⟯
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) y)
  have hz : K⟮ζ⟯ ≤ E := by
    rw [adjoin_simple_le_iff,← hxy]
    exact E.div_mem ((show K⟮y⟯ ≤ E from le_sup_right) (mem_adjoin_simple_self K y))
      ((show K⟮x⟯ ≤ E from le_sup_left) (mem_adjoin_simple_self K x))
  rw [← he x] at hx
  rw [← he y] at hy
  apply h.no_small_pair hx hy (Module.finrank_pos (R := K) (M := E))
    (finrank_sup_le _ _) _ (finrank_dvd_of_le_right le_sup_left) (finrank_dvd_of_le_right le_sup_right)
  have hd := finrank_dvd_of_le_right hz
  rwa [he,← hζ.minpoly_eq_cyclotomic_of_irreducible hc,natDegree_cyclotomic] at hd

theorem two_classes (h : Direction M D k p j) (hζ : IsPrimitiveRoot ζ M) (ha : a ≠ 0)
    (hc : Irreducible (cyclotomic M K))
    (hu : ∀ i : ZMod M, (minpoly K (val a ζ i)).natDegree ≤ D) :
    ∃ i j : ZMod M, (minpoly K (val a ζ i)).natDegree = D ∧
      (minpoly K (val a ζ j)).natDegree = D ∧ minpoly K (val a ζ i) ≠ minpoly K (val a ζ j) := by
  classical
  by_contra! bad
  let s := Finset.univ.filter fun i : ZMod M => (minpoly K (val a ζ i)).natDegree = D
  have hs : ∀ i, i ∈ s ↔ (minpoly K (val a ζ i)).natDegree = D := by simp [s]
  have hl : s.card ≤ D := by
    rcases s.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    have hi' := (hs _).mp hi
    have hsub : Set.MapsTo (val a ζ) (s : Set (ZMod M)) (images K (val a ζ i)) := by
      intro j hj
      rw [images_eq,mem_rootSet,bad i j hi' ((hs j).mp hj)]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),minpoly.aeval _ _⟩
    have hc' := Nat.card_le_card_of_injective (Set.MapsTo.restrict _ _ _ hsub)
      (fun _ _ e => Subtype.ext (val_inj hζ ha (congrArg Subtype.val e)))
    change Nat.card ↥s ≤ Nat.card (images K (val a ζ i)) at hc'
    simpa only [images_card,hi',Nat.card_eq_fintype_card,Fintype.card_coe] using hc'
  have hh : 2*D < M := by
    rcases h with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> decide
  obtain ⟨i,hi,hj⟩ := adjacent_outside (Equiv.addRight 1) s (by rw [ZMod.card]; omega)
  have hd (t : ZMod M) (ht : t ∉ s) : (minpoly K (val a ζ t)).natDegree < D :=
    lt_of_le_of_ne (hu t) (mt (hs _).mpr ht)
  apply adjacent_degree K h hζ hc _ (hd _ hi) (hd _ hj)
  change val a ζ (i + 1) / val a ζ i = ζ
  rw [Galois.val,Galois.val,div_eq_iff (mul_ne_zero ha (pow_ne_zero _ (hζ.ne_zero (NeZero.ne M))))]
  have he : ζ ^ (i+1).val = ζ ^ (i.val+1) := by
    rw [← ZMod.natCast_zmod_val i,← Nat.cast_one (R := ZMod M),← Nat.cast_add,
      ZMod.val_natCast,ZMod.natCast_zmod_val]
    exact (congrArg (fun d => ζ ^ ((i.val + 1) % d)) hζ.eq_orderOf).trans (pow_mod_orderOf _ _)
  rw [he,pow_succ]; ring


/-- Arithmetic and field-theoretic conclusions from the direction-degree
bound. The bound itself comes from the leading-weight relation. -/
theorem direction_classes (σ : Type)
    [Algebra (MvPolynomial σ ℚ) K] [IsFractionRing (MvPolynomial σ ℚ) K]
    (hp : 0 < p) (hq : 0 < q) (hj : 2*j < r) (hk : k*j < r)
    (hM : M = r / Nat.gcd r p) (hD : D = min (k/q) ((j-1)/p))
    (hζ : IsPrimitiveRoot ζ M) (ha : a ≠ 0)
    (hu : ∀ i : ZMod M, (minpoly K (val a ζ i)).natDegree ≤ D) :
    q = 1 ∧ r = M*p ∧ Direction M D k p j ∧
    ∃ i j : ZMod M, (minpoly K (val a ζ i)).natDegree = D ∧
      (minpoly K (val a ζ j)).natDegree = D ∧ minpoly K (val a ζ i) ≠ minpoly K (val a ζ j) := by
  obtain ⟨i,h⟩ := orbits σ K hζ ha
  have hh := h.trans (Nat.mul_le_mul_left _ (hu i))
  have hb : M.totient ≤ D ∨ 8 ∣ M ∧ M.totient ≤ 2*D := by
    unfold Affine.loss at hh
    split at hh
    · exact Or.inr ⟨by assumption,hh⟩
    · exact Or.inl (by simpa using hh)
  obtain ⟨hq',hr,hd⟩ := directions hp hq hj hk hM hD hb
  exact ⟨hq',hr,hd,two_classes K hd hζ ha (cyclotomic_pure σ K (NeZero.pos M)) hu⟩

end StanleyM3.HFT
end

-- === StanleyM3.HFT.SmallTrees ===
section
namespace StanleyM3.HFT.Small
open RTree Polynomial

def t1 : RTree := node (0)
def t2 : RTree := node (t1 ::ₘ 0)
def t3 : RTree := node (t1 ::ₘ t1 ::ₘ 0)
def t4 : RTree := node (t2 ::ₘ 0)
def t5 : RTree := node (t1 ::ₘ t1 ::ₘ t1 ::ₘ 0)
def t6 : RTree := node (t1 ::ₘ t2 ::ₘ 0)
def t7 : RTree := node (t3 ::ₘ 0)
def t8 : RTree := node (t4 ::ₘ 0)
@[simp] theorem order1 : t1.order = 1 := by simp only [t1, order_node, total_zero]
@[simp] theorem order2 : t2.order = 2 := by simp only [t2, order_node, total_cons, total_zero, order1]
@[simp] theorem order3 : t3.order = 3 := by simp only [t3, order_node, total_cons, total_zero, order1]
@[simp] theorem order4 : t4.order = 3 := by simp only [t4, order_node, total_cons, total_zero, order2]
@[simp] theorem order5 : t5.order = 4 := by simp only [t5, order_node, total_cons, total_zero, order1]
@[simp] theorem order6 : t6.order = 4 := by simp only [t6, order_node, total_cons, total_zero, order1, order2]
@[simp] theorem order7 : t7.order = 4 := by simp only [t7, order_node, total_cons, total_zero, order3]
@[simp] theorem order8 : t8.order = 4 := by simp only [t8, order_node, total_cons, total_zero, order4]

theorem uncons {s : Multiset RTree} {n : ℕ} (h : total s ≤ n) :
    s = 0 ∨ ∃ a b, s = a ::ₘ b ∧ a.order ≤ n ∧ total b < n := by
  induction s using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a b _ =>
    rw [total_cons] at h
    have := a.order_pos
    exact Or.inr ⟨a,b,rfl,by omega,by omega⟩

theorem forest0 {s : Multiset RTree} (h : total s ≤ 0) : s = 0 := by
  rcases uncons h with e|⟨a,b,_,_,hb⟩
  · exact e
  · omega

theorem class1 (x : RTree) (h : x.order ≤ 1) : x = t1 := by
  obtain ⟨s,rfl⟩ : ∃ s, x = node s := ⟨_,(node_children x).symm⟩
  rw [order_node] at h
  have ht : total s ≤ 0 := by omega
  rw [forest0 ht]; rfl

theorem forest1 {s : Multiset RTree} (h : total s ≤ 1) :
    s = 0 ∨ s = t1 ::ₘ 0 := by
  rcases uncons h with rfl|⟨a,b,rfl,ha,hb⟩
  · exact Or.inl rfl
  have e := forest0 (s := b) (by omega)
  rcases class1 a ha with rfl
  rcases e with rfl
  exact Or.inr rfl

theorem class2 (x : RTree) (h : x.order ≤ 2) : x = t1 ∨ x = t2 := by
  obtain ⟨s,rfl⟩ : ∃ s, x = node s := ⟨_,(node_children x).symm⟩
  rw [order_node] at h
  have ht : total s ≤ 1 := by omega
  rcases forest1 ht with rfl|rfl
  all_goals repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr

theorem forest2 {s : Multiset RTree} (h : total s ≤ 2) :
    s = 0 ∨ s = t1 ::ₘ 0 ∨ s = t1 ::ₘ t1 ::ₘ 0 ∨ s = t2 ::ₘ 0 := by
  rcases uncons h with rfl|⟨a,b,rfl,ha,hb⟩
  · exact Or.inl rfl
  have e := forest1 (s := b) (by omega)
  rcases class2 a ha with rfl|rfl <;> rcases e with rfl|rfl
  all_goals first | (simp only [total_cons,total_zero] at h; simp at h; done) | (repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr)

theorem class3 (x : RTree) (h : x.order ≤ 3) : x = t1 ∨ x = t2 ∨ x = t3 ∨ x = t4 := by
  obtain ⟨s,rfl⟩ : ∃ s, x = node s := ⟨_,(node_children x).symm⟩
  rw [order_node] at h
  have ht : total s ≤ 2 := by omega
  rcases forest2 ht with rfl|rfl|rfl|rfl
  all_goals repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr

theorem forest3 {s : Multiset RTree} (h : total s ≤ 3) :
    s = 0 ∨ s = t1 ::ₘ 0 ∨ s = t1 ::ₘ t1 ::ₘ 0 ∨ s = t2 ::ₘ 0 ∨ s = t1 ::ₘ t1 ::ₘ t1 ::ₘ 0 ∨ s = t1 ::ₘ t2 ::ₘ 0 ∨ s = t3 ::ₘ 0 ∨ s = t4 ::ₘ 0 := by
  rcases uncons h with rfl|⟨a,b,rfl,ha,hb⟩
  · exact Or.inl rfl
  have e := forest2 (s := b) (by omega)
  rcases class3 a ha with rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl|rfl
  all_goals try rw [Multiset.cons_swap t2 t1]
  all_goals first | (simp only [total_cons,total_zero] at h; simp at h; done) | (repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr)

theorem class4 (x : RTree) (h : x.order ≤ 4) : x = t1 ∨ x = t2 ∨ x = t3 ∨ x = t4 ∨ x = t5 ∨ x = t6 ∨ x = t7 ∨ x = t8 := by
  obtain ⟨s,rfl⟩ : ∃ s, x = node s := ⟨_,(node_children x).symm⟩
  rw [order_node] at h
  have ht : total s ≤ 3 := by omega
  rcases forest3 ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals repeat' first | exact rfl | exact Or.inl rfl | apply Or.inr


end StanleyM3.HFT.Small
end

-- === StanleyM3.HFT.Expansions ===
section
/-! Explicit identities for the eight unordered trees in the small-index table. -/
namespace StanleyM3.HFT.Small
open RTree Polynomial

set_option maxHeartbeats 2000000 in
theorem U_of_L (x : RTree) :
    x.U = ∑ i ∈ Finset.range x.order, p (x.order-i) * x.L.coeff (x.order-i) := by
  unfold U complete
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [L,coeff_reflect,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self h.le]
  rfl

set_option maxHeartbeats 2000000 in
def z (n i : ℕ) (h : i < n) : Low n := MvPolynomial.X ⟨i,h⟩

set_option maxHeartbeats 2000000 in
theorem inc_z (n i : ℕ) (h : i < n) : inc n (z n i h) = p (i+1) := inc_var _

set_option maxHeartbeats 2000000 in
theorem sample_z (n i : ℕ) (h : i < n) :
    sample n (z n i h) = if i = 0 then 2 else if i = 1 then 5 else 11 := sample_var _

set_option maxHeartbeats 2000000 in
theorem L1 : t1.L = C (1) * X ^ 1 := by
  rw [L_eq,t1,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

set_option maxHeartbeats 2000000 in
theorem U1 : t1.U = p 1 := by
  rw [U_of_L, order1, L1]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

set_option maxHeartbeats 2000000 in
theorem D1 : t1.D = C (p 1) + C (1) * X ^ 1 := by
  rw [D_eq,L1,U1,add_comm] <;> ring

set_option maxHeartbeats 2000000 in
theorem L2 : t2.L = C (p 1) * X ^ 1 + C (1) * X ^ 2 := by
  rw [L_eq,t2,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D1,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

set_option maxHeartbeats 2000000 in
theorem U2 : t2.U = p 1 * p 1 + p 2 := by
  rw [U_of_L, order2, L2]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

set_option maxHeartbeats 2000000 in
theorem D2 : t2.D = C (p 1 * p 1 + p 2) + C (p 1) * X ^ 1 + C (1) * X ^ 2 := by
  rw [D_eq,L2,U2,add_comm] <;> ring

set_option maxHeartbeats 2000000 in
theorem L3 : t3.L = C (p 1 * p 1) * X ^ 1 + C (2 * p 1) * X ^ 2 + C (1) * X ^ 3 := by
  rw [L_eq,t3,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D1,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

set_option maxHeartbeats 2000000 in
theorem U3 : t3.U = p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3 := by
  rw [U_of_L, order3, L3]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

set_option maxHeartbeats 2000000 in
theorem D3 : t3.D = C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) + C (p 1 * p 1) * X ^ 1 + C (2 * p 1) * X ^ 2 + C (1) * X ^ 3 := by
  rw [D_eq,L3,U3,add_comm] <;> ring

set_option maxHeartbeats 2000000 in
theorem L4 : t4.L = C (p 1 * p 1 + p 2) * X ^ 1 + C (p 1) * X ^ 2 + C (1) * X ^ 3 := by
  rw [L_eq,t4,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D2,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

set_option maxHeartbeats 2000000 in
theorem U4 : t4.U = p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3 := by
  rw [U_of_L, order4, L4]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

set_option maxHeartbeats 2000000 in
theorem D4 : t4.D = C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) + C (p 1 * p 1 + p 2) * X ^ 1 + C (p 1) * X ^ 2 + C (1) * X ^ 3 := by
  rw [D_eq,L4,U4,add_comm] <;> ring

set_option maxHeartbeats 2000000 in
theorem L5 : t5.L = C (p 1 * p 1 * p 1) * X ^ 1 + C (3 * p 1 * p 1) * X ^ 2 + C (3 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [L_eq,t5,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D1,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

set_option maxHeartbeats 2000000 in
theorem U5 : t5.U = p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 3 * p 1 * p 3 + p 4 := by
  rw [U_of_L, order5, L5]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

set_option maxHeartbeats 2000000 in
theorem D5 : t5.D = C (p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 3 * p 1 * p 3 + p 4) + C (p 1 * p 1 * p 1) * X ^ 1 + C (3 * p 1 * p 1) * X ^ 2 + C (3 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [D_eq,L5,U5,add_comm] <;> ring

set_option maxHeartbeats 2000000 in
theorem L6 : t6.L = C (p 1 * p 1 * p 1 + p 1 * p 2) * X ^ 1 + C (2 * p 1 * p 1 + p 2) * X ^ 2 + C (2 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [L_eq,t6,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D1,D2,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

set_option maxHeartbeats 2000000 in
theorem U6 : t6.U = p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 2 * p 1 * p 3 + p 2 * p 2 + p 4 := by
  rw [U_of_L, order6, L6]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

set_option maxHeartbeats 2000000 in
theorem D6 : t6.D = C (p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 2 * p 1 * p 3 + p 2 * p 2 + p 4) + C (p 1 * p 1 * p 1 + p 1 * p 2) * X ^ 1 + C (2 * p 1 * p 1 + p 2) * X ^ 2 + C (2 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [D_eq,L6,U6,add_comm] <;> ring

set_option maxHeartbeats 2000000 in
theorem L7 : t7.L = C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) * X ^ 1 + C (p 1 * p 1) * X ^ 2 + C (2 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [L_eq,t7,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D3,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

set_option maxHeartbeats 2000000 in
theorem U7 : t7.U = p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 3 * p 1 * p 3 + p 4 := by
  rw [U_of_L, order7, L7]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

set_option maxHeartbeats 2000000 in
theorem D7 : t7.D = C (p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 3 * p 1 * p 3 + p 4) + C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) * X ^ 1 + C (p 1 * p 1) * X ^ 2 + C (2 * p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [D_eq,L7,U7,add_comm] <;> ring

set_option maxHeartbeats 2000000 in
theorem L8 : t8.L = C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) * X ^ 1 + C (p 1 * p 1 + p 2) * X ^ 2 + C (p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [L_eq,t8,children_node]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero,D4,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub]
  ring

set_option maxHeartbeats 2000000 in
theorem U8 : t8.U = p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 2 * p 1 * p 3 + p 2 * p 2 + p 4 := by
  rw [U_of_L, order8, L8]
  simp only [Finset.sum_range_succ, coeff_add, coeff_C_mul_X_pow]
  all_goals norm_num <;> ring

set_option maxHeartbeats 2000000 in
theorem D8 : t8.D = C (p 1 * p 1 * p 1 * p 1 + 3 * p 1 * p 1 * p 2 + 2 * p 1 * p 3 + p 2 * p 2 + p 4) + C (p 1 * p 1 * p 1 + 2 * p 1 * p 2 + p 3) * X ^ 1 + C (p 1 * p 1 + p 2) * X ^ 2 + C (p 1) * X ^ 3 + C (1) * X ^ 4 := by
  rw [D_eq,L8,U8,add_comm] <;> ring

end StanleyM3.HFT.Small
end

-- === StanleyM3.HFT.Row1 ===
section
/-! Explicit identities for the eight unordered trees in the small-index table. -/
namespace StanleyM3.HFT.Small
open RTree Polynomial

open Cert

set_option maxHeartbeats 2000000 in
def l1 : Polynomial (Low 0) := C (1) * X ^ 1
set_option maxHeartbeats 2000000 in
def b1 : Polynomial (Low 0) := 1

set_option maxHeartbeats 2000000 in
theorem core1 : l1.map (inc 0) = t1.L := by
  rw [L1]
  simp (config := {decide := true}) only [l1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

set_option maxHeartbeats 2000000 in
theorem monic1 : l1.Monic :=
  monic_of_injective (inc_injective 0) (by rw [core1]; exact L_monic _)

set_option maxHeartbeats 2000000 in
theorem deg1 : l1.natDegree = 1 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 0),core1,L_degree,order1]

set_option maxHeartbeats 2000000 in
theorem partners1 (y : RTree) (hy : y.order ≤ 1) (hne : y ≠ t1) :
    Supplies t1.D y.D (b1.map (inc 0)) := by
  rcases class1 y hy with rfl
  · exact (hne rfl).elim

set_option maxHeartbeats 2000000 in
theorem bound1 : (derivative l1 * b1).natDegree ≤ 0 := by
  have ha : b1.natDegree ≤ 0 := by
    unfold b1 
    compute_degree!
  have hb := natDegree_derivative_le l1
  rw [deg1] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

set_option maxHeartbeats 2000000 in
def c1 : F[X] := C (1) * X ^ 1
set_option maxHeartbeats 2000000 in
def h1_0 : F[X] := C (1) * X ^ 0

set_option maxHeartbeats 2000000 in
theorem specL1 : l1.map (sample 0) = c1 := by
  simp (config := {decide := true}) only [l1,c1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

set_option maxHeartbeats 2000000 in
theorem specB1 : (derivative l1 * b1).map (sample 0) = h1_0 := by
  rw [Polynomial.map_mul, ← derivative_map, specL1]
  calc
    _ = (h1_0) + 101 * (0) := by
      simp (config := {decide := true}) only [b1,c1,h1_0,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

set_option maxHeartbeats 2000000 in
theorem degree_preserved1 :
    (derivative l1 * b1).natDegree = 0 ∧
    ((derivative l1 * b1).map (sample 0)).natDegree = 0 := by
  have h : ((derivative l1 * b1).map (sample 0)).coeff 0 = 1 := by
    have e : (derivative l1 * b1).map (sample 0) = C (1) * X ^ 0 := by
      rw [specB1]
      calc
        (h1_0) = (C (1) * X ^ 0) + 101 * (0) := by
          simp (config := {decide := true}) only [c1,h1_0,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 0) (p := derivative l1 * b1)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound1) (h.symm ▸ (by decide : (1 : F) ≠ 0))
  exact ⟨le_antisymm bound1 (hb.ge.trans ha),hb⟩

set_option maxHeartbeats 2000000 in
theorem columns1 :
    column c1 (h1_0) 0 = left1 ∧
    column c1 (h1_0) 0 = right1 := by
  have hm : c1.Monic := specL1 ▸ monic1.map _
  have hd : c1.natDegree = 1 := by rw [← specL1,monic1.natDegree_map,deg1]
  have h0 : h1_0.natDegree < c1.natDegree := by rw [hd]; unfold h1_0; compute_degree!
  simp (config := {decide := true}) only [column_low hm h0]
  simp (config := {decide := true}) only [h1_0,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left1,right1]
  all_goals constructor <;> ring

set_option maxHeartbeats 2000000 in
theorem row1 : Row t1 0 l1 b1 0 0 0 := by
  refine ⟨order1,core1,monic1,deg1,partners1,bound1.trans_lt (by decide),?_,?_⟩
  · rw [specL1,specB1,columns1.1]
    have e : left1 = C (1) * X ^ 0 := by simp (config := {decide := true}) only [left1,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL1,specB1,columns1.1]
    exact coprime1

end StanleyM3.HFT.Small
end

-- === StanleyM3.HFT.Row2 ===
section
/-! Explicit identities for the eight unordered trees in the small-index table. -/
namespace StanleyM3.HFT.Small
open RTree Polynomial

open Cert

set_option maxHeartbeats 2000000 in
def l2 : Polynomial (Low 1) := C (z 1 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
set_option maxHeartbeats 2000000 in
def f2_1 : Polynomial (Low 1) := C (z 1 0 (by decide)) + C (1) * X ^ 1
set_option maxHeartbeats 2000000 in
def b2 : Polynomial (Low 1) := f2_1

set_option maxHeartbeats 2000000 in
theorem core2 : l2.map (inc 1) = t2.L := by
  rw [L2]
  simp (config := {decide := true}) only [l2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

set_option maxHeartbeats 2000000 in
theorem monic2 : l2.Monic :=
  monic_of_injective (inc_injective 1) (by rw [core2]; exact L_monic _)

set_option maxHeartbeats 2000000 in
theorem deg2 : l2.natDegree = 2 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 1),core2,L_degree,order2]

set_option maxHeartbeats 2000000 in
theorem partners2 (y : RTree) (hy : y.order ≤ 2) (hne : y ≠ t2) :
    Supplies t2.D y.D (b2.map (inc 1)) := by
  rcases class2 y hy with rfl|rfl
  · have hv : (f2_1.map (inc 1)) ∣ b2.map (inc 1) := by
      unfold b2
      repeat' rw [Polynomial.map_mul]
      exact dvd_refl _
    left
    have e : t1.D = f2_1.map (inc 1) := by
      rw [D1]
      simp (config := {decide := true}) only [f2_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · exact (hne rfl).elim

set_option maxHeartbeats 2000000 in
theorem bound2 : (derivative l2 * b2).natDegree ≤ 2 := by
  have ha : b2.natDegree ≤ 1 := by
    unfold b2 f2_1
    compute_degree!
  have hb := natDegree_derivative_le l2
  rw [deg2] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

set_option maxHeartbeats 2000000 in
def c2 : F[X] := C (2) * X ^ 1 + C (1) * X ^ 2
set_option maxHeartbeats 2000000 in
def h2_0 : F[X] := C (4) * X ^ 0 + C (2) * X ^ 1
set_option maxHeartbeats 2000000 in
def h2_1 : F[X] := C (2) * X ^ 0

set_option maxHeartbeats 2000000 in
theorem specL2 : l2.map (sample 1) = c2 := by
  simp (config := {decide := true}) only [l2,c2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

set_option maxHeartbeats 2000000 in
theorem specB2 : (derivative l2 * b2).map (sample 1) = h2_0 + c2 * (h2_1) := by
  rw [Polynomial.map_mul, ← derivative_map, specL2]
  calc
    _ = (h2_0 + c2 * (h2_1)) + 101 * (0) := by
      simp (config := {decide := true}) only [b2,f2_1,c2,h2_0,h2_1,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

set_option maxHeartbeats 2000000 in
theorem degree_preserved2 :
    (derivative l2 * b2).natDegree = 2 ∧
    ((derivative l2 * b2).map (sample 1)).natDegree = 2 := by
  have h : ((derivative l2 * b2).map (sample 1)).coeff 2 = 2 := by
    have e : (derivative l2 * b2).map (sample 1) = C (4) * X ^ 0 + C (6) * X ^ 1 + C (2) * X ^ 2 := by
      rw [specB2]
      calc
        (h2_0 + c2 * (h2_1)) = (C (4) * X ^ 0 + C (6) * X ^ 1 + C (2) * X ^ 2) + 101 * (0) := by
          simp (config := {decide := true}) only [c2,h2_0,h2_1,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 1) (p := derivative l2 * b2)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound2) (h.symm ▸ (by decide : (2 : F) ≠ 0))
  exact ⟨le_antisymm bound2 (hb.ge.trans ha),hb⟩

set_option maxHeartbeats 2000000 in
theorem columns2 :
    column c2 (h2_0 + c2 * (h2_1)) 0 = left2 ∧
    column c2 (h2_0 + c2 * (h2_1)) 1 = right2 := by
  have hm : c2.Monic := specL2 ▸ monic2.map _
  have hd : c2.natDegree = 2 := by rw [← specL2,monic2.natDegree_map,deg2]
  have h0 : h2_0.natDegree < c2.natDegree := by rw [hd]; unfold h2_0; compute_degree!
  have h1 : h2_1.natDegree < c2.natDegree := by rw [hd]; unfold h2_1; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1]
  simp (config := {decide := true}) only [h2_0,h2_1,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left2,right2]
  all_goals constructor <;> ring

set_option maxHeartbeats 2000000 in
theorem row2 : Row t2 1 l2 b2 1 0 1 := by
  refine ⟨order2,core2,monic2,deg2,partners2,bound2.trans_lt (by decide),?_,?_⟩
  · rw [specL2,specB2,columns2.1]
    have e : left2 = C (4) * X ^ 0 + C (2) * X ^ 1 := by simp (config := {decide := true}) only [left2,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL2,specB2,columns2.1,columns2.2]
    exact coprime2

end StanleyM3.HFT.Small
end

-- === StanleyM3.HFT.Row3 ===
section
/-! Explicit identities for the eight unordered trees in the small-index table. -/
namespace StanleyM3.HFT.Small
open RTree Polynomial

open Cert

set_option maxHeartbeats 2000000 in
def l3 : Polynomial (Low 2) := C (z 2 0 (by decide) * z 2 0 (by decide)) * X ^ 1 + C (2 * z 2 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f3_1 : Polynomial (Low 2) := C (z 2 0 (by decide)) + C (1) * X ^ 1
set_option maxHeartbeats 2000000 in
def f3_2 : Polynomial (Low 2) := C (z 2 0 (by decide) * z 2 0 (by decide) + z 2 1 (by decide)) + C (z 2 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
set_option maxHeartbeats 2000000 in
def f3_4 : Polynomial (Low 2) := C (z 2 1 (by decide)) + C (-1 * z 2 0 (by decide)) * X ^ 1
set_option maxHeartbeats 2000000 in
def b3 : Polynomial (Low 2) := f3_1 * f3_2 * f3_4

set_option maxHeartbeats 2000000 in
theorem core3 : l3.map (inc 2) = t3.L := by
  rw [L3]
  simp (config := {decide := true}) only [l3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

set_option maxHeartbeats 2000000 in
theorem monic3 : l3.Monic :=
  monic_of_injective (inc_injective 2) (by rw [core3]; exact L_monic _)

set_option maxHeartbeats 2000000 in
theorem deg3 : l3.natDegree = 3 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 2),core3,L_degree,order3]

set_option maxHeartbeats 2000000 in
theorem partners3 (y : RTree) (hy : y.order ≤ 3) (hne : y ≠ t3) :
    Supplies t3.D y.D (b3.map (inc 2)) := by
  rcases class3 y hy with rfl|rfl|rfl|rfl
  · have hv : (f3_1.map (inc 2)) ∣ b3.map (inc 2) := by
      unfold b3
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
    left
    have e : t1.D = f3_1.map (inc 2) := by
      rw [D1]
      simp (config := {decide := true}) only [f3_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f3_2.map (inc 2)) ∣ b3.map (inc 2) := by
      unfold b3
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    left
    have e : t2.D = f3_2.map (inc 2) := by
      rw [D2]
      simp (config := {decide := true}) only [f3_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · exact (hne rfl).elim
  · have hv : (f3_4.map (inc 2)) ∣ b3.map (inc 2) := by
      unfold b3
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D4,D3]
    simp (config := {decide := true}) only [f3_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring

set_option maxHeartbeats 2000000 in
theorem bound3 : (derivative l3 * b3).natDegree ≤ 6 := by
  have ha : b3.natDegree ≤ 4 := by
    unfold b3 f3_1 f3_2 f3_4
    compute_degree!
  have hb := natDegree_derivative_le l3
  rw [deg3] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

set_option maxHeartbeats 2000000 in
def c3 : F[X] := C (4) * X ^ 1 + C (4) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def h3_0 : F[X] := C (57) * X ^ 0 + C (57) * X ^ 1 + C (90) * X ^ 2
set_option maxHeartbeats 2000000 in
def h3_1 : F[X] := C (18) * X ^ 0 + C (2) * X ^ 1 + C (23) * X ^ 2
set_option maxHeartbeats 2000000 in
def h3_2 : F[X] := C (95) * X ^ 0

set_option maxHeartbeats 2000000 in
theorem specL3 : l3.map (sample 2) = c3 := by
  simp (config := {decide := true}) only [l3,c3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

set_option maxHeartbeats 2000000 in
theorem specB3 : (derivative l3 * b3).map (sample 2) = h3_0 + c3 * (h3_1 + c3 * (h3_2)) := by
  rw [Polynomial.map_mul, ← derivative_map, specL3]
  calc
    _ = (h3_0 + c3 * (h3_1 + c3 * (h3_2))) + 101 * (3 + 7 * X + -12 * X ^ 2 + -31 * X ^ 3 + -24 * X ^ 4 + -8 * X ^ 5 + -1 * X ^ 6) := by
      simp (config := {decide := true}) only [b3,f3_1,f3_2,f3_4,c3,h3_0,h3_1,h3_2,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

set_option maxHeartbeats 2000000 in
theorem degree_preserved3 :
    (derivative l3 * b3).natDegree = 6 ∧
    ((derivative l3 * b3).map (sample 2)).natDegree = 6 := by
  have h : ((derivative l3 * b3).map (sample 2)).coeff 6 = 95 := by
    have e : (derivative l3 * b3).map (sample 2) = C (57) * X ^ 0 + C (28) * X ^ 1 + C (74) * X ^ 2 + C (27) * X ^ 3 + C (51) * X ^ 4 + C (76) * X ^ 5 + C (95) * X ^ 6 := by
      rw [specB3]
      calc
        (h3_0 + c3 * (h3_1 + c3 * (h3_2))) = (C (57) * X ^ 0 + C (28) * X ^ 1 + C (74) * X ^ 2 + C (27) * X ^ 3 + C (51) * X ^ 4 + C (76) * X ^ 5 + C (95) * X ^ 6) + 101 * (X + 16 * X ^ 2 + 31 * X ^ 3 + 23 * X ^ 4 + 7 * X ^ 5) := by
          simp (config := {decide := true}) only [c3,h3_0,h3_1,h3_2,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 2) (p := derivative l3 * b3)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound3) (h.symm ▸ (by decide : (95 : F) ≠ 0))
  exact ⟨le_antisymm bound3 (hb.ge.trans ha),hb⟩

set_option maxHeartbeats 2000000 in
theorem columns3 :
    column c3 (h3_0 + c3 * (h3_1 + c3 * (h3_2))) 0 = left3 ∧
    column c3 (h3_0 + c3 * (h3_1 + c3 * (h3_2))) 1 = right3 := by
  have hm : c3.Monic := specL3 ▸ monic3.map _
  have hd : c3.natDegree = 3 := by rw [← specL3,monic3.natDegree_map,deg3]
  have h0 : h3_0.natDegree < c3.natDegree := by rw [hd]; unfold h3_0; compute_degree!
  have h1 : h3_1.natDegree < c3.natDegree := by rw [hd]; unfold h3_1; compute_degree!
  have h2 : h3_2.natDegree < c3.natDegree := by rw [hd]; unfold h3_2; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2]
  simp (config := {decide := true}) only [h3_0,h3_1,h3_2,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left3,right3]
  all_goals constructor <;> ring

set_option maxHeartbeats 2000000 in
theorem row3 : Row t3 2 l3 b3 2 0 1 := by
  refine ⟨order3,core3,monic3,deg3,partners3,bound3.trans_lt (by decide),?_,?_⟩
  · rw [specL3,specB3,columns3.1]
    have e : left3 = C (57) * X ^ 0 + C (18) * X ^ 1 + C (95) * X ^ 2 := by simp (config := {decide := true}) only [left3,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL3,specB3,columns3.1,columns3.2]
    exact coprime3

end StanleyM3.HFT.Small
end

-- === StanleyM3.HFT.Row4 ===
section
/-! Explicit identities for the eight unordered trees in the small-index table. -/
namespace StanleyM3.HFT.Small
open RTree Polynomial

open Cert

set_option maxHeartbeats 2000000 in
def l4 : Polynomial (Low 2) := C (z 2 0 (by decide) * z 2 0 (by decide) + z 2 1 (by decide)) * X ^ 1 + C (z 2 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f4_1 : Polynomial (Low 2) := C (z 2 0 (by decide)) + C (1) * X ^ 1
set_option maxHeartbeats 2000000 in
def f4_2 : Polynomial (Low 2) := C (z 2 0 (by decide) * z 2 0 (by decide) + z 2 1 (by decide)) + C (z 2 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
set_option maxHeartbeats 2000000 in
def f4_3 : Polynomial (Low 2) := C (-1 * z 2 1 (by decide)) + C (z 2 0 (by decide)) * X ^ 1
set_option maxHeartbeats 2000000 in
def b4 : Polynomial (Low 2) := f4_1 * f4_2 * f4_3

set_option maxHeartbeats 2000000 in
theorem core4 : l4.map (inc 2) = t4.L := by
  rw [L4]
  simp (config := {decide := true}) only [l4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

set_option maxHeartbeats 2000000 in
theorem monic4 : l4.Monic :=
  monic_of_injective (inc_injective 2) (by rw [core4]; exact L_monic _)

set_option maxHeartbeats 2000000 in
theorem deg4 : l4.natDegree = 3 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 2),core4,L_degree,order4]

set_option maxHeartbeats 2000000 in
theorem partners4 (y : RTree) (hy : y.order ≤ 3) (hne : y ≠ t4) :
    Supplies t4.D y.D (b4.map (inc 2)) := by
  rcases class3 y hy with rfl|rfl|rfl|rfl
  · have hv : (f4_1.map (inc 2)) ∣ b4.map (inc 2) := by
      unfold b4
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
    left
    have e : t1.D = f4_1.map (inc 2) := by
      rw [D1]
      simp (config := {decide := true}) only [f4_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f4_2.map (inc 2)) ∣ b4.map (inc 2) := by
      unfold b4
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    left
    have e : t2.D = f4_2.map (inc 2) := by
      rw [D2]
      simp (config := {decide := true}) only [f4_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f4_3.map (inc 2)) ∣ b4.map (inc 2) := by
      unfold b4
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D3,D4]
    simp (config := {decide := true}) only [f4_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · exact (hne rfl).elim

set_option maxHeartbeats 2000000 in
theorem bound4 : (derivative l4 * b4).natDegree ≤ 6 := by
  have ha : b4.natDegree ≤ 4 := by
    unfold b4 f4_1 f4_2 f4_3
    compute_degree!
  have hb := natDegree_derivative_le l4
  rw [deg4] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

set_option maxHeartbeats 2000000 in
def c4 : F[X] := C (9) * X ^ 1 + C (2) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def h4_0 : F[X] := C (99) * X ^ 0 + C (22) * X ^ 1 + C (11) * X ^ 2
set_option maxHeartbeats 2000000 in
def h4_1 : F[X] := C (52) * X ^ 0 + C (31) * X ^ 1 + C (94) * X ^ 2
set_option maxHeartbeats 2000000 in
def h4_2 : F[X] := C (6) * X ^ 0

set_option maxHeartbeats 2000000 in
theorem specL4 : l4.map (sample 2) = c4 := by
  simp (config := {decide := true}) only [l4,c4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

set_option maxHeartbeats 2000000 in
theorem specB4 : (derivative l4 * b4).map (sample 2) = h4_0 + c4 * (h4_1 + c4 * (h4_2)) := by
  rw [Polynomial.map_mul, ← derivative_map, specL4]
  calc
    _ = (h4_0 + c4 * (h4_1 + c4 * (h4_2))) + 101 * (-9 + -11 * X + -12 * X ^ 2 + -12 * X ^ 3 + -3 * X ^ 4 + -1 * X ^ 5) := by
      simp (config := {decide := true}) only [b4,f4_1,f4_2,f4_3,c4,h4_0,h4_1,h4_2,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

set_option maxHeartbeats 2000000 in
theorem degree_preserved4 :
    (derivative l4 * b4).natDegree = 6 ∧
    ((derivative l4 * b4).map (sample 2)).natDegree = 6 := by
  have h : ((derivative l4 * b4).map (sample 2)).coeff 6 = 6 := by
    have e : (derivative l4 * b4).map (sample 2) = C (99) * X ^ 0 + C (86) * X ^ 1 + C (72) * X ^ 2 + C (65) * X ^ 3 + C (48) * X ^ 4 + C (17) * X ^ 5 + C (6) * X ^ 6 := by
      rw [specB4]
      calc
        (h4_0 + c4 * (h4_1 + c4 * (h4_2))) = (C (99) * X ^ 0 + C (86) * X ^ 1 + C (72) * X ^ 2 + C (65) * X ^ 3 + C (48) * X ^ 4 + C (17) * X ^ 5 + C (6) * X ^ 6) + 101 * (4 * X + 8 * X ^ 2 + 11 * X ^ 3 + 3 * X ^ 4 + X ^ 5) := by
          simp (config := {decide := true}) only [c4,h4_0,h4_1,h4_2,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 2) (p := derivative l4 * b4)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound4) (h.symm ▸ (by decide : (6 : F) ≠ 0))
  exact ⟨le_antisymm bound4 (hb.ge.trans ha),hb⟩

set_option maxHeartbeats 2000000 in
theorem columns4 :
    column c4 (h4_0 + c4 * (h4_1 + c4 * (h4_2))) 0 = left4 ∧
    column c4 (h4_0 + c4 * (h4_1 + c4 * (h4_2))) 1 = right4 := by
  have hm : c4.Monic := specL4 ▸ monic4.map _
  have hd : c4.natDegree = 3 := by rw [← specL4,monic4.natDegree_map,deg4]
  have h0 : h4_0.natDegree < c4.natDegree := by rw [hd]; unfold h4_0; compute_degree!
  have h1 : h4_1.natDegree < c4.natDegree := by rw [hd]; unfold h4_1; compute_degree!
  have h2 : h4_2.natDegree < c4.natDegree := by rw [hd]; unfold h4_2; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2]
  simp (config := {decide := true}) only [h4_0,h4_1,h4_2,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left4,right4]
  all_goals constructor <;> ring

set_option maxHeartbeats 2000000 in
theorem row4 : Row t4 2 l4 b4 2 0 1 := by
  refine ⟨order4,core4,monic4,deg4,partners4,bound4.trans_lt (by decide),?_,?_⟩
  · rw [specL4,specB4,columns4.1]
    have e : left4 = C (99) * X ^ 0 + C (52) * X ^ 1 + C (6) * X ^ 2 := by simp (config := {decide := true}) only [left4,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL4,specB4,columns4.1,columns4.2]
    exact coprime4

end StanleyM3.HFT.Small
end

-- === StanleyM3.HFT.Row5 ===
section
/-! Explicit identities for the eight unordered trees in the small-index table. -/
namespace StanleyM3.HFT.Small
open RTree Polynomial

open Cert

set_option maxHeartbeats 2000000 in
def l5 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (3 * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 2 + C (3 * z 3 0 (by decide)) * X ^ 3 + C (1) * X ^ 4
set_option maxHeartbeats 2000000 in
def f5_1 : Polynomial (Low 3) := C (z 3 0 (by decide)) + C (1) * X ^ 1
set_option maxHeartbeats 2000000 in
def f5_2 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) + C (z 3 0 (by decide)) * X ^ 1 + C (1) * X ^ 2
set_option maxHeartbeats 2000000 in
def f5_3 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (2 * z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f5_4 : Polynomial (Low 3) := C (z 3 0 (by decide) * z 3 0 (by decide) * z 3 0 (by decide) + 2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 1 + C (z 3 0 (by decide)) * X ^ 2 + C (1) * X ^ 3
set_option maxHeartbeats 2000000 in
def f5_6 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 2 (by decide) + z 3 1 (by decide) * z 3 1 (by decide)) + C (z 3 0 (by decide) * z 3 1 (by decide)) * X ^ 1 + C (-1 * z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2 + C (-1 * z 3 0 (by decide)) * X ^ 3
set_option maxHeartbeats 2000000 in
def f5_7 : Polynomial (Low 3) := C (2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) + C (-2 * z 3 0 (by decide) * z 3 0 (by decide)) * X ^ 1 + C (-1 * z 3 0 (by decide)) * X ^ 2
set_option maxHeartbeats 2000000 in
def f5_8 : Polynomial (Low 3) := C (-1 * z 3 0 (by decide) * z 3 2 (by decide) + z 3 1 (by decide) * z 3 1 (by decide)) + C (2 * z 3 0 (by decide) * z 3 1 (by decide) + z 3 2 (by decide)) * X ^ 1 + C (-2 * z 3 0 (by decide) * z 3 0 (by decide) + z 3 1 (by decide)) * X ^ 2 + C (-2 * z 3 0 (by decide)) * X ^ 3
set_option maxHeartbeats 2000000 in
def b5 : Polynomial (Low 3) := f5_1 * f5_2 * f5_3 * f5_4 * f5_6 * f5_7 * f5_8

set_option maxHeartbeats 2000000 in
theorem core5 : l5.map (inc 3) = t5.L := by
  rw [L5]
  simp (config := {decide := true}) only [l5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]

set_option maxHeartbeats 2000000 in
theorem monic5 : l5.Monic :=
  monic_of_injective (inc_injective 3) (by rw [core5]; exact L_monic _)

set_option maxHeartbeats 2000000 in
theorem deg5 : l5.natDegree = 4 := by
  rw [← natDegree_map_eq_of_injective (inc_injective 3),core5,L_degree,order5]

set_option maxHeartbeats 2000000 in
theorem partners5 (y : RTree) (hy : y.order ≤ 4) (hne : y ≠ t5) :
    Supplies t5.D y.D (b5.map (inc 3)) := by
  rcases class4 y hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hv : (f5_1.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _) _
    left
    have e : t1.D = f5_1.map (inc 3) := by
      rw [D1]
      simp (config := {decide := true}) only [f5_1,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f5_2.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    left
    have e : t2.D = f5_2.map (inc 3) := by
      rw [D2]
      simp (config := {decide := true}) only [f5_2,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f5_3.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    left
    have e : t3.D = f5_3.map (inc 3) := by
      rw [D3]
      simp (config := {decide := true}) only [f5_3,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · have hv : (f5_4.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    left
    have e : t4.D = f5_4.map (inc 3) := by
      rw [D4]
      simp (config := {decide := true}) only [f5_4,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    rw [e]
    exact hv
  · exact (hne rfl).elim
  · have hv : (f5_6.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D6,D5]
    simp (config := {decide := true}) only [f5_6,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f5_7.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    refine Or.inr ⟨_,1,?_,hv⟩
    rw [D7,D5]
    simp (config := {decide := true}) only [f5_7,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring
  · have hv : (f5_8.map (inc 3)) ∣ b5.map (inc 3) := by
      unfold b5
      repeat' rw [Polynomial.map_mul]
      exact dvd_mul_left _ _
    refine Or.inr ⟨_,0,?_,hv⟩
    rw [D8,D5]
    simp (config := {decide := true}) only [f5_8,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,inc_z]
    ring

set_option maxHeartbeats 2000000 in
theorem bound5 : (derivative l5 * b5).natDegree ≤ 20 := by
  have ha : b5.natDegree ≤ 17 := by
    unfold b5 f5_1 f5_2 f5_3 f5_4 f5_6 f5_7 f5_8
    compute_degree!
  have hb := natDegree_derivative_le l5
  rw [deg5] at hb
  exact natDegree_mul_le.trans (Nat.add_le_add hb ha)

set_option maxHeartbeats 2000000 in
def c5 : F[X] := C (8) * X ^ 1 + C (12) * X ^ 2 + C (6) * X ^ 3 + C (1) * X ^ 4
set_option maxHeartbeats 2000000 in
def h5_0 : F[X] := C (70) * X ^ 0 + C (4) * X ^ 1 + C (2) * X ^ 2 + C (34) * X ^ 3
set_option maxHeartbeats 2000000 in
def h5_1 : F[X] := C (70) * X ^ 0 + C (80) * X ^ 1 + C (90) * X ^ 2 + C (56) * X ^ 3
set_option maxHeartbeats 2000000 in
def h5_2 : F[X] := C (47) * X ^ 0 + C (45) * X ^ 1 + C (62) * X ^ 2 + C (27) * X ^ 3
set_option maxHeartbeats 2000000 in
def h5_3 : F[X] := C (36) * X ^ 0 + C (70) * X ^ 1 + C (36) * X ^ 2 + C (42) * X ^ 3
set_option maxHeartbeats 2000000 in
def h5_4 : F[X] := C (62) * X ^ 0 + C (41) * X ^ 1 + C (44) * X ^ 2 + C (13) * X ^ 3
set_option maxHeartbeats 2000000 in
def h5_5 : F[X] := C (37) * X ^ 0

set_option maxHeartbeats 2000000 in
theorem specL5 : l5.map (sample 3) = c5 := by
  simp (config := {decide := true}) only [l5,c5,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte]
  all_goals ring

set_option maxHeartbeats 2000000 in
theorem specB5 : (derivative l5 * b5).map (sample 3) = h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5))))) := by
  rw [Polynomial.map_mul, ← derivative_map, specL5]
  calc
    _ = (h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5)))))) + 101 * (605026 + 10566276 * X + 54829202 * X ^ 2 + 119363824 * X ^ 3 + 117888950 * X ^ 4 + 47061284 * X ^ 5 + -6127796 * X ^ 6 + -14964072 * X ^ 7 + -8413905 * X ^ 8 + -3390553 * X ^ 9 + -1311158 * X ^ 10 + -721439 * X ^ 11 + -487506 * X ^ 12 + -274426 * X ^ 13 + -118462 * X ^ 14 + -38836 * X ^ 15 + -9554 * X ^ 16 + -1777 * X ^ 17 + -248 * X ^ 18 + -23 * X ^ 19 + -1 * X ^ 20) := by
      simp (config := {decide := true}) only [b5,f5_1,f5_2,f5_3,f5_4,f5_6,f5_7,f5_8,c5,h5_0,h5_1,h5_2,h5_3,h5_4,h5_5,derivative_add,derivative_C_mul_X_pow]
      simp (config := {decide := true}) only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Polynomial.map_neg,Polynomial.map_ofNat,Nat.reduceAdd,map_add,map_mul,map_pow,map_one,map_ofNat,map_neg,map_zero,map_sub,sample_z,↓reduceIte,Nat.reduceSub,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
      ring
    _ = _ := by rw [char101,zero_mul,add_zero]

set_option maxHeartbeats 2000000 in
theorem degree_preserved5 :
    (derivative l5 * b5).natDegree = 20 ∧
    ((derivative l5 * b5).map (sample 3)).natDegree = 20 := by
  have h : ((derivative l5 * b5).map (sample 3)).coeff 20 = 37 := by
    have e : (derivative l5 * b5).map (sample 3) = C (70) * X ^ 0 + C (59) * X ^ 1 + C (46) * X ^ 2 + C (49) * X ^ 3 + C (55) * X ^ 4 + C (4) * X ^ 5 + C (98) * X ^ 6 + C (3) * X ^ 7 + C (55) * X ^ 8 + C (13) * X ^ 9 + C (58) * X ^ 10 + C (66) * X ^ 11 + C (48) * X ^ 12 + C (11) * X ^ 13 + C (71) * X ^ 14 + C (95) * X ^ 15 + C (70) * X ^ 16 + C (31) * X ^ 17 + C (39) * X ^ 18 + C (12) * X ^ 19 + C (37) * X ^ 20 := by
      rw [specB5]
      calc
        (h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5)))))) = (C (70) * X ^ 0 + C (59) * X ^ 1 + C (46) * X ^ 2 + C (49) * X ^ 3 + C (55) * X ^ 4 + C (4) * X ^ 5 + C (98) * X ^ 6 + C (3) * X ^ 7 + C (55) * X ^ 8 + C (13) * X ^ 9 + C (58) * X ^ 10 + C (66) * X ^ 11 + C (48) * X ^ 12 + C (11) * X ^ 13 + C (71) * X ^ 14 + C (95) * X ^ 15 + C (70) * X ^ 16 + C (31) * X ^ 17 + C (39) * X ^ 18 + C (12) * X ^ 19 + C (37) * X ^ 20) + 101 * (5 * X + 44 * X ^ 2 + 321 * X ^ 3 + 3947 * X ^ 4 + 32504 * X ^ 5 + 149724 * X ^ 6 + 430881 * X ^ 7 + 846284 * X ^ 8 + 1200876 * X ^ 9 + 1276584 * X ^ 10 + 1039981 * X ^ 11 + 657792 * X ^ 12 + 324759 * X ^ 13 + 124941 * X ^ 14 + 37111 * X ^ 15 + 8352 * X ^ 16 + 1378 * X ^ 17 + 157 * X ^ 18 + 11 * X ^ 19) := by
          simp (config := {decide := true}) only [c5,h5_0,h5_1,h5_2,h5_3,h5_4,h5_5,map_ofNat,map_one]
          ring
        _ = _ := by rw [char101,zero_mul,add_zero]
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  have ha := natDegree_map_le (f := sample 3) (p := derivative l5 * b5)
  have hb := natDegree_eq_of_le_of_coeff_ne_zero (ha.trans bound5) (h.symm ▸ (by decide : (37 : F) ≠ 0))
  exact ⟨le_antisymm bound5 (hb.ge.trans ha),hb⟩

set_option maxHeartbeats 2000000 in
theorem columns5 :
    column c5 (h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5)))))) 0 = left5 ∧
    column c5 (h5_0 + c5 * (h5_1 + c5 * (h5_2 + c5 * (h5_3 + c5 * (h5_4 + c5 * (h5_5)))))) 2 = right5 := by
  have hm : c5.Monic := specL5 ▸ monic5.map _
  have hd : c5.natDegree = 4 := by rw [← specL5,monic5.natDegree_map,deg5]
  have h0 : h5_0.natDegree < c5.natDegree := by rw [hd]; unfold h5_0; compute_degree!
  have h1 : h5_1.natDegree < c5.natDegree := by rw [hd]; unfold h5_1; compute_degree!
  have h2 : h5_2.natDegree < c5.natDegree := by rw [hd]; unfold h5_2; compute_degree!
  have h3 : h5_3.natDegree < c5.natDegree := by rw [hd]; unfold h5_3; compute_degree!
  have h4 : h5_4.natDegree < c5.natDegree := by rw [hd]; unfold h5_4; compute_degree!
  have h5 : h5_5.natDegree < c5.natDegree := by rw [hd]; unfold h5_5; compute_degree!
  simp (config := {decide := true}) only [column_step hm (by omega),column_low hm h0,column_low hm h1,column_low hm h2,column_low hm h3,column_low hm h4,column_low hm h5]
  simp (config := {decide := true}) only [h5_0,h5_1,h5_2,h5_3,h5_4,h5_5,coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
  simp (config := {decide := true}) only [map_ofNat,map_zero,map_one,left5,right5]
  all_goals constructor <;> ring

set_option maxHeartbeats 2000000 in
theorem row5 : Row t5 3 l5 b5 5 0 2 := by
  refine ⟨order5,core5,monic5,deg5,partners5,bound5.trans_lt (by decide),?_,?_⟩
  · rw [specL5,specB5,columns5.1]
    have e : left5 = C (70) * X ^ 0 + C (70) * X ^ 1 + C (47) * X ^ 2 + C (36) * X ^ 3 + C (62) * X ^ 4 + C (37) * X ^ 5 := by simp (config := {decide := true}) only [left5,map_ofNat,map_one]; ring
    rw [e]
    simp (config := {decide := true}) only [coeff_add,coeff_C_mul_X_pow,↓reduceIte,zero_add,add_zero]
    all_goals decide
  · rw [specL5,specB5,columns5.1,columns5.2]
    exact coprime5

end StanleyM3.HFT.Small
end

end
