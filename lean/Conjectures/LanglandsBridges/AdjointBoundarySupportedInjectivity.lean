import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
noncomputable section

namespace Boundary
open Module LinearMap Finset
abbrev R := Fin 8
abbrev J := Fin 248

def edges : List (R × R) := [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7)]
def cart (i j : R) : ℤ :=
  if i = j then 2 else if (i,j) ∈ edges ∨ (j,i) ∈ edges then -1 else 0

variable {K U : Type} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
  [FiniteDimensional K U]

structure Data (K U : Type) [Field K] [CharZero K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] where
  A : U →ₗ[K] End K U
  b : Basis J K U
  d : J → U
  indices : Finset J
  allIdx : indices = univ
  alt : ∀ x, A x x = 0
  jac : ∀ x y, A (A x y) = A x * A y - A y * A x
  dual : ∀ i j, trace K U (A (b i) * A (d j)) = if i = j then 60 else 0

structure Frame (g : Data K U) where
  e : R → U
  f : R → U
  h : R → U
  nz : e ≠ 0
  hh : ∀ i j, g.A (h i) (h j) = 0
  he : ∀ i j, g.A (h i) (e j) = (cart i j : K) • e j
  hf : ∀ i j, g.A (h i) (f j) = -(cart i j : K) • f j
  ef : ∀ i, g.A (e i) (f i) = h i

variable (g : Data K U) (p : Frame g)

theorem Data.sk (x y : U) : g.A x y = -g.A y x := by
  have h := g.alt (x + y)
  simpa [map_add, g.alt, add_comm, eq_neg_iff_add_eq_zero] using h

theorem Data.der (x y z : U) :
    g.A x (g.A y z) = g.A (g.A x y) z + g.A y (g.A x z) := by
  rw [g.jac, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_add_cancel]

include g in
theorem Data.dim : finrank K U = 248 := by simpa using finrank_eq_card_basis g.b


-- Each positive weight records a simple step and the distance to its parent.
structure Step where
  w : R → ℤ
  i : R
  n : ℕ

def row (a b c d e f g h : ℤ) (i : R) (n : ℕ) : Step :=
  ⟨fun j => match j.val with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h, i, n⟩

def roots : List Step :=
  [row 0 0 0 0 0 0 0 1 7 1,
   row 0 0 0 0 0 0 1 (-1) 6 1,
   row 0 0 0 0 0 1 (-1) 0 5 1,
   row 0 0 0 0 1 (-1) 0 0 4 1,
   row 1 0 0 0 (-1) 0 0 0 0 1,
   row (-1) 1 1 0 0 0 0 0 2 2,
   row 0 (-1) 1 0 0 0 0 0 2 2,
   row 0 1 (-1) 1 0 0 0 0 1 1,
   row 1 (-1) (-1) 1 0 0 0 0 0 1,
   row (-1) 0 0 1 1 0 0 0 4 5,
   row 0 1 0 (-1) 0 0 0 0 1 1,
   row 1 (-1) 0 (-1) 0 0 0 0 0 1,
   row (-1) 0 1 (-1) 1 0 0 0 4 3,
   row 0 0 (-1) 0 1 0 0 0 4 3,
   row 0 0 0 1 (-1) 1 0 0 5 5,
   row 0 0 1 (-1) (-1) 1 0 0 5 5,
   row 1 0 (-1) 0 (-1) 1 0 0 5 5,
   row (-1) 1 0 0 0 1 0 0 5 5,
   row 0 (-1) 0 0 0 1 0 0 5 5,
   row 0 0 0 1 0 (-1) 1 0 6 10,
   row 0 0 1 (-1) 0 (-1) 1 0 6 10,
   row 1 0 (-1) 0 0 (-1) 1 0 6 10,
   row (-1) 1 0 0 1 (-1) 1 0 6 10,
   row 0 (-1) 0 0 1 (-1) 1 0 6 10,
   row 0 1 0 0 (-1) 0 1 0 6 10,
   row 1 (-1) 0 0 (-1) 0 1 0 6 10,
   row (-1) 0 1 0 0 0 1 0 6 10,
   row 0 0 (-1) 1 0 0 1 0 6 10,
   row 0 0 0 (-1) 0 0 1 0 6 10,
   row 0 0 0 1 0 0 (-1) 1 7 28,
   row 0 0 1 (-1) 0 0 (-1) 1 7 28,
   row 1 0 (-1) 0 0 0 (-1) 1 7 28,
   row (-1) 1 0 0 1 0 (-1) 1 7 28,
   row 0 (-1) 0 0 1 0 (-1) 1 7 28,
   row 0 1 0 0 (-1) 1 (-1) 1 7 28,
   row 1 (-1) 0 0 (-1) 1 (-1) 1 7 28,
   row (-1) 0 1 0 0 1 (-1) 1 7 28,
   row 0 0 (-1) 1 0 1 (-1) 1 7 28,
   row 0 0 0 (-1) 0 1 (-1) 1 7 28,
   row 0 1 0 0 0 (-1) 0 1 7 28,
   row 1 (-1) 0 0 0 (-1) 0 1 7 28,
   row (-1) 0 1 0 1 (-1) 0 1 7 28,
   row 0 0 (-1) 1 1 (-1) 0 1 7 28,
   row 0 0 0 (-1) 1 (-1) 0 1 7 28,
   row 0 0 1 0 (-1) 0 0 1 7 28,
   row 1 0 (-1) 1 (-1) 0 0 1 7 28,
   row (-1) 1 0 1 0 0 0 1 7 28,
   row 0 (-1) 0 1 0 0 0 1 7 28,
   row 1 0 0 (-1) (-1) 0 0 1 7 28,
   row (-1) 1 1 (-1) 0 0 0 1 7 28,
   row 0 (-1) 1 (-1) 0 0 0 1 7 28,
   row 0 1 (-1) 0 0 0 0 1 7 28,
   row 1 (-1) (-1) 0 0 0 0 1 7 28,
   row (-1) 0 0 0 1 0 0 1 7 28,
   row 0 0 0 0 (-1) 1 0 1 7 28,
   row 0 0 0 0 0 (-1) 1 1 7 28,
   row 0 0 0 0 0 0 (-1) 2 7 0,
   row 0 0 0 1 0 0 0 (-1) 3 1,
   row 0 0 1 (-1) 0 0 0 (-1) 2 1,
   row 1 0 (-1) 0 0 0 0 (-1) 0 1,
   row (-1) 1 0 0 1 0 0 (-1) 4 2,
   row 0 (-1) 0 0 1 0 0 (-1) 4 2,
   row 0 1 0 0 (-1) 1 0 (-1) 5 5,
   row 1 (-1) 0 0 (-1) 1 0 (-1) 5 5,
   row (-1) 0 1 0 0 1 0 (-1) 5 5,
   row 0 0 (-1) 1 0 1 0 (-1) 5 5,
   row 0 0 0 (-1) 0 1 0 (-1) 5 5,
   row 0 1 0 0 0 (-1) 1 (-1) 6 17,
   row 1 (-1) 0 0 0 (-1) 1 (-1) 6 17,
   row (-1) 0 1 0 1 (-1) 1 (-1) 6 17,
   row 0 0 (-1) 1 1 (-1) 1 (-1) 6 17,
   row 0 0 0 (-1) 1 (-1) 1 (-1) 6 17,
   row 0 0 1 0 (-1) 0 1 (-1) 6 17,
   row 1 0 (-1) 1 (-1) 0 1 (-1) 6 17,
   row (-1) 1 0 1 0 0 1 (-1) 6 17,
   row 0 (-1) 0 1 0 0 1 (-1) 6 17,
   row 1 0 0 (-1) (-1) 0 1 (-1) 6 17,
   row (-1) 1 1 (-1) 0 0 1 (-1) 6 17,
   row 0 (-1) 1 (-1) 0 0 1 (-1) 6 17,
   row 0 1 (-1) 0 0 0 1 (-1) 6 17,
   row 1 (-1) (-1) 0 0 0 1 (-1) 6 17,
   row (-1) 0 0 0 1 0 1 (-1) 6 17,
   row 0 0 0 0 (-1) 1 1 (-1) 6 17,
   row 0 0 0 0 0 (-1) 2 (-1) 6 0,
   row 0 1 0 0 0 0 (-1) 0 1 1,
   row 1 (-1) 0 0 0 0 (-1) 0 0 1,
   row (-1) 0 1 0 1 0 (-1) 0 4 3,
   row 0 0 (-1) 1 1 0 (-1) 0 4 3,
   row 0 0 0 (-1) 1 0 (-1) 0 4 5,
   row 0 0 1 0 (-1) 1 (-1) 0 5 11,
   row 1 0 (-1) 1 (-1) 1 (-1) 0 5 11,
   row (-1) 1 0 1 0 1 (-1) 0 5 11,
   row 0 (-1) 0 1 0 1 (-1) 0 5 11,
   row 1 0 0 (-1) (-1) 1 (-1) 0 5 11,
   row (-1) 1 1 (-1) 0 1 (-1) 0 5 11,
   row 0 (-1) 1 (-1) 0 1 (-1) 0 5 11,
   row 0 1 (-1) 0 0 1 (-1) 0 5 11,
   row 1 (-1) (-1) 0 0 1 (-1) 0 5 11,
   row (-1) 0 0 0 1 1 (-1) 0 5 11,
   row 0 0 0 0 (-1) 2 (-1) 0 5 0,
   row 0 0 1 0 0 (-1) 0 0 2 1,
   row 1 0 (-1) 1 0 (-1) 0 0 0 1,
   row (-1) 1 0 1 1 (-1) 0 0 4 8,
   row 0 (-1) 0 1 1 (-1) 0 0 4 8,
   row 1 0 0 (-1) 0 (-1) 0 0 0 1,
   row (-1) 1 1 (-1) 1 (-1) 0 0 4 9,
   row 0 (-1) 1 (-1) 1 (-1) 0 0 4 9,
   row 0 1 (-1) 0 1 (-1) 0 0 4 10,
   row 1 (-1) (-1) 0 1 (-1) 0 0 4 11,
   row (-1) 0 0 0 2 (-1) 0 0 4 0,
   row 0 1 0 1 (-1) 0 0 0 3 4,
   row 1 (-1) 0 1 (-1) 0 0 0 3 4,
   row (-1) 0 1 1 0 0 0 0 3 4,
   row 0 0 (-1) 2 0 0 0 0 3 0,
   row 0 1 1 (-1) (-1) 0 0 0 2 3,
   row 1 (-1) 1 (-1) (-1) 0 0 0 2 4,
   row (-1) 0 2 (-1) 0 0 0 0 2 0,
   row 1 1 (-1) 0 (-1) 0 0 0 1 2,
   row (-1) 2 0 0 0 0 0 0 1 0,
   row 2 (-1) (-1) 0 (-1) 0 0 0 0 0]

-- These coefficients pair the simple roots with successive powers of eight.
-- A single regular element therefore separates all the listed weights.
def coeff : R → ℤ := ![16423318, 8211663, 10949092, 5474802, 13685880, 10944346, 8170044, 5133598]
def key (s : Step) : ℤ :=
  coeff 0 * s.w 0 +
  coeff 1 * s.w 1 +
  coeff 2 * s.w 2 +
  coeff 3 * s.w 3 +
  coeff 4 * s.w 4 +
  coeff 5 * s.w 5 +
  coeff 6 * s.w 6 +
  coeff 7 * s.w 7

def test (s : Step) (l : List Step) : Bool :=
  match s.n with
  | 0 => decide (∀ j, s.w j = cart j s.i)
  | n+1 => match l[n]? with
    | none => false
    | some t => decide (t.w s.i = -1 ∧ ∀ j, s.w j = cart j s.i + t.w j)

def valid : List Step → Bool
  | [] => true
  | s :: l => test s l && valid l

theorem checked : valid roots = true := by decide +kernel
theorem ordered : roots.IsChain (fun s t => key t < key s) := by decide +kernel
theorem positive : ∀ s ∈ roots, 0 < key s := by decide +kernel

def moment (a : Step → ℤ) := (roots.map a).sum
theorem twoMoment : ∀ i j : R, moment (fun s => s.w i * s.w j) = 30 * cart i j := by
  decide +kernel

def four (i j k l : R) : Prop :=
  moment (fun s => s.w i * s.w j * s.w k * s.w l) =
    6 * (cart i j * cart k l + cart i k * cart j l + cart i l * cart j k)
instance (i j k l : R) : Decidable (four i j k l) := by unfold four; infer_instance

theorem moments : ∀ i j k l : R, i ≤ j → j ≤ k → k ≤ l → four i j k l := by
  decide +kernel

theorem cartSym : ∀ i j, cart i j = cart j i := by decide +kernel
theorem cartDiag : ∀ i, cart i i = 2 := by decide +kernel

theorem fourAll (i j k l : R) : four i j k l := by
  have a (x y z t : R) (h : four y x z t) : four x y z t := by
    unfold four at *
    rw [show (fun s : Step => s.w x * s.w y * s.w z * s.w t) =
      (fun s => s.w y * s.w x * s.w z * s.w t) by funext; ring, h, cartSym y x]
    ring
  have b (x y z t : R) (h : four x z y t) : four x y z t := by
    unfold four at *
    rw [show (fun s : Step => s.w x * s.w y * s.w z * s.w t) =
      (fun s => s.w x * s.w z * s.w y * s.w t) by funext; ring, h, cartSym z y]
    ring
  have c (x y z t : R) (h : four x y t z) : four x y z t := by
    unfold four at *
    rw [show (fun s : Step => s.w x * s.w y * s.w z * s.w t) =
      (fun s => s.w x * s.w y * s.w t * s.w z) by funext; ring, h, cartSym t z]
    ring
  have h1 (x y z t : R) (h : y ≤ z) (h' : z ≤ t) : four x y z t := by
    rcases le_total x y with e|e
    · exact moments _ _ _ _ e h h'
    apply a
    rcases le_total x z with f|f
    · exact moments _ _ _ _ e f h'
    apply b
    rcases le_total x t with u|u
    · exact moments _ _ _ _ h f u
    exact c _ _ _ _ (moments _ _ _ _ h h' u)
  have h2 (x y z t : R) (h : z ≤ t) : four x y z t := by
    rcases le_total y z with e|e
    · exact h1 _ _ _ _ e h
    apply b
    rcases le_total y t with u|u
    · exact h1 _ _ _ _ e u
    exact c _ _ _ _ (h1 _ _ _ _ h u)
  rcases le_total k l with e|e
  · exact h2 _ _ _ _ e
  exact c _ _ _ _ (h2 _ _ _ _ e)

-- A vector of weight minus one cannot be killed by the raising operator.
theorem raiseNZ (H E F : End K U) (ef : E * F - F * E = H)
    (hf : H * F - F * H = (-2 : K) • F)
    (x : U) (hx : x ≠ 0) (hw : H x = (-1 : K) • x) : E x ≠ 0 := by
  intro he
  let v := fun n : ℕ => (F ^ n) x
  have step (n : ℕ) : v (n+1) = F (v n) := by simp [v, pow_succ']
  have h (n : ℕ) : H (v n) = (-1 - 2 * n : K) • v n := by
    induction n with
    | zero => simpa [v] using hw
    | succ n ih =>
      have a := DFunLike.congr_fun hf (v n)
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, ih, map_smul] at a
      rw [step, sub_eq_iff_eq_add.mp a, Nat.cast_succ]
      module
  have e (n : ℕ) : E (v (n+1)) = (-((n:K)+1)^2) • v n := by
    have a (m : ℕ) := DFunLike.congr_fun ef (v m)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, h] at a
    induction n with
    | zero => simpa [v, he] using a 0
    | succ n ih =>
      rw [step, sub_eq_iff_eq_add.mp (a _), ih, map_smul, ← step, Nat.cast_succ]
      module
  have nz (n : ℕ) : v n ≠ 0 := by
    induction n with
    | zero => simpa [v] using hx
    | succ n ih =>
      intro z
      have a := e n
      rw [z, map_zero] at a
      exact (smul_ne_zero (by simp [Nat.cast_add_one_ne_zero]) ih) a.symm
  have li := H.eigenvectors_linearIndependent' (fun n : ℕ => (-1 - 2 * n : K))
    (by intro n m q; simpa using q) v (fun n => ⟨End.mem_eigenspace_iff.mpr (h n), nz n⟩)
  have := li.finite
  exact not_finite ℕ

namespace Frame
variable {g}

theorem allNZ (i : R) : p.e i ≠ 0 := by
  have edge (x y : R) (h : cart x y = -1) (z : p.e x = 0) : p.e y = 0 := by
    have a := p.he x y
    simpa [← p.ef, z, h] using a
  have n0 : p.e 0 ≠ 0 := by
    intro z
    apply p.nz
    have z1 := edge 0 1 (by decide) z
    have z2 := edge 0 2 (by decide) z
    have z3 := edge 2 3 (by decide) z2
    have z4 := edge 0 4 (by decide) z
    have z5 := edge 4 5 (by decide) z4
    have z6 := edge 5 6 (by decide) z5
    have z7 := edge 6 7 (by decide) z6
    funext j
    fin_cases j <;> assumption
  have n1 := mt (edge 1 0 (by decide)) n0
  have n2 := mt (edge 2 0 (by decide)) n0
  have n3 := mt (edge 3 2 (by decide)) n2
  have n4 := mt (edge 4 0 (by decide)) n0
  have n5 := mt (edge 5 4 (by decide)) n4
  have n6 := mt (edge 6 5 (by decide)) n5
  have n7 := mt (edge 7 6 (by decide)) n6
  fin_cases i <;> assumption

def inverse : R → R → ℤ := ![![30,15,20,10,24,18,12,6],
  ![15,8,10,5,12,9,6,3],
  ![20,10,14,7,16,12,8,4],
  ![10,5,7,4,8,6,4,2],
  ![24,12,16,8,20,15,10,5],
  ![18,9,12,6,15,12,8,4],
  ![12,6,8,4,10,8,6,3],
  ![6,3,4,2,5,4,3,2]]

theorem invEq (i k : R) :
    ∑ j, cart i j * inverse j k = if i = k then 1 else 0 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  revert i k
  decide +kernel

theorem hLI : LinearIndependent K p.h := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have step (j : R) : ∑ i, c i * (cart i j : K) = 0 := by
    apply (smul_eq_zero_iff_left (p.allNZ j)).mp
    have a := congrArg (fun x => g.A x (p.e j)) hc
    simpa [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, he, smul_smul, sum_smul] using a
  intro k
  have hh : ∑ j, (∑ i, c i * (cart i j : K)) * (inverse j k : K) = 0 := by simp [step]
  simp only [sum_mul, mul_assoc] at hh
  rw [sum_comm] at hh
  have he (i : R) : ∑ j, (cart i j : K) * (inverse j k : K) = if i = k then 1 else 0 := by
    exact_mod_cast invEq i k
  simpa only [← mul_sum, he, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using hh

def Has (s : Step) := ∃ x : U, x ≠ 0 ∧ ∀ j, g.A (p.h j) x = (s.w j : K) • x

theorem has (l : List Step) (hl : valid l = true) (s : Step) (hs : s ∈ l) : p.Has s := by
  induction l generalizing s with
  | nil => simp at hs
  | cons a l ih =>
    rw [valid, Bool.and_eq_true] at hl
    rcases List.mem_cons.mp hs with rfl|ht
    · have ha := hl.1
      unfold test at ha
      split at ha
      · have hw := of_decide_eq_true ha
        exact ⟨p.e s.i, p.allNZ _, fun j => by rw [he, hw]⟩
      · split at ha
        · contradiction
        · rename_i t ht
          obtain ⟨hn, heq⟩ := List.getElem?_eq_some_iff.mp ht
          obtain ⟨x,hx,hw⟩ := ih hl.2 t (heq ▸ List.getElem_mem hn)
          obtain ⟨hm, hs⟩ := of_decide_eq_true ha
          refine ⟨g.A (p.e s.i) x, raiseNZ (g.A (p.h s.i)) _ (g.A (p.f s.i)) ?_ ?_ _ hx ?_, ?_⟩
          · rw [← g.jac, ef]
          · rw [← g.jac, p.hf, cartDiag, map_smul]
            norm_num
          · rw [hw, hm]; norm_num
          · intro j
            rw [g.der, p.he, map_smul, LinearMap.smul_apply, hw, map_smul, hs, Int.cast_add, add_smul]
    · exact ih hl.2 _ ht

def negFrame : Frame g where
  e := p.f
  f := p.e
  h i := -p.h i
  nz := by
    intro z
    have a := p.he 0 0
    rw [← p.ef, z, Pi.zero_apply, map_zero, map_zero, LinearMap.zero_apply, cartDiag] at a
    exact smul_ne_zero (by norm_num) (p.allNZ 0) a.symm
  hh := by simp [hh]
  he := by simp [hf]
  hf := by simp [he]
  ef := by intro i; rw [g.sk, ef]
end Frame

abbrev Pos := Fin roots.length
abbrev Idx := Pos ⊕ Pos
def wt : Idx → R → ℤ :=
  Sum.elim (fun i => (roots.get i).w) (fun i j => -(roots.get i).w j)
def val : Idx → ℤ := Sum.elim (fun i => key (roots.get i)) (fun i => -key (roots.get i))

theorem pos (i : Pos) : 0 < key (roots.get i) := positive _ (roots.get_mem i)

theorem valNZ (i : Idx) : val i ≠ 0 := by
  cases i with
  | inl i => exact (pos i).ne'
  | inr i => exact neg_ne_zero.mpr (pos i).ne'

theorem valInj : Function.Injective val := by
  have : Trans (fun s t => key t < key s) (fun s t => key t < key s)
      (fun s t => key t < key s) := ⟨fun a b => lt_trans b a⟩
  have hi : StrictAnti (fun i : Pos => key (roots.get i)) :=
    fun i j h => List.pairwise_iff_get.mp ordered.pairwise i j h
  rintro (i|i) (j|j) h <;> simp only [val, Sum.elim_inl, Sum.elim_inr, neg_inj] at h
  · exact congrArg Sum.inl (hi.injective h)
  · have := pos i; have := pos j; omega
  · have := pos i; have := pos j; omega
  · exact congrArg Sum.inr (hi.injective h)

theorem keyEq (i : Idx) : ∑ j, coeff j * wt i j = val i := by
  cases i <;> simp [Fin.sum_univ_succ, val, wt, key, add_assoc]

theorem momentSum (a : Step → ℤ) : ∑ i : Pos, a (roots.get i) = moment a := by
  have h := List.map_ofFn (f := roots.get) (g := a)
  rw [List.ofFn_get] at h
  exact (List.sum_ofFn (f := a ∘ roots.get)).symm.trans (congrArg List.sum h.symm)

theorem wtSum (f : (R → ℤ) → ℤ) (hf : ∀ w, f (fun i => -w i) = f w) :
    ∑ i, f (wt i) = 2 * moment (fun s => f s.w) := by
  rw [Fintype.sum_sum_type, two_mul]
  simp only [wt, Sum.elim_inl, Sum.elim_inr, hf, ← momentSum]

omit [CharZero K] in
theorem wt2 (i j : R) :
    ∑ r, (wt r i : K) * (wt r j : K) = 60 * (cart i j : K) := by
  have h := wtSum (fun w => w i * w j) (by simp)
  rw [twoMoment] at h
  have a := congrArg (Int.cast : ℤ → K) h
  push_cast at a
  rw [a]; ring

omit [CharZero K] in
theorem wt4 (i j k l : R) :
    ∑ r, (wt r i : K) * wt r j * wt r k * wt r l =
    12 * ((cart i j : K) * cart k l + (cart i k : K) * cart j l + (cart i l : K) * cart j k) := by
  have h := wtSum (fun w => w i * w j * w k * w l) (by intro; ring)
  have e := fourAll i j k l
  unfold four at e
  rw [e] at h
  have a := congrArg (Int.cast : ℤ → K) h
  push_cast at a
  rw [a]; ring

namespace Frame
variable {g}

def reg : U := ∑ i, (coeff i : K) • p.h i

theorem regH (i : R) : g.A p.reg (p.h i) = 0 := by
  simp [reg, LinearMap.sum_apply, hh]

theorem regWt (i : Idx) (x : U) (h : ∀ j, g.A (p.h j) x = (wt i j : K) • x) :
    g.A p.reg x = (val i : K) • x := by
  rw [← keyEq]
  simp [reg, LinearMap.sum_apply, h, sum_smul, smul_smul]

theorem basisEx : ∃ b : Basis (R ⊕ Idx) K U, (∀ i, b (.inl i) = p.h i) ∧
    ∀ i j, g.A (p.h j) (b (.inr i)) = (wt i j : K) • b (.inr i) := by
  have ex (i : Idx) : ∃ x : U, x ≠ 0 ∧ ∀ j, g.A (p.h j) x = (wt i j : K) • x := by
    cases i with
    | inl i => exact p.has roots checked _ (roots.get_mem i)
    | inr i =>
      obtain ⟨x,hx,hw⟩ := p.negFrame.has roots checked _ (roots.get_mem i)
      refine ⟨x,hx, fun j => ?_⟩
      simpa [negFrame, wt] using congrArg Neg.neg (hw j)
  choose v nv hv using ex
  have ev (i : Idx) := p.regWt i _ (hv i)
  have li := (g.A p.reg).eigenvectors_linearIndependent' (fun i => (val i : K))
    (Int.cast_injective.comp valInj) v
    (fun i => ⟨End.mem_eigenspace_iff.mpr (ev i), nv i⟩)
  have dis : Disjoint (Submodule.span K (Set.range p.h)) (Submodule.span K (Set.range v)) := by
    rw [Submodule.disjoint_def]
    intro x a b
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp a
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp b
    have hh : ∑ i, (d i * (val i : K)) • v i = 0 := by
      have eq := congrArg (g.A p.reg) (hd.trans hc.symm)
      simpa [map_sum, ev, smul_smul, regH] using eq
    have z (i : Idx) : d i = 0 := (mul_eq_zero.mp
      (Fintype.linearIndependent_iff.mp li _ hh i)).resolve_right (by exact_mod_cast valNZ i)
    simpa [z] using hd.symm
  have big := p.hLI.sum_type li dis
  have eq : Fintype.card (R ⊕ Idx) = finrank K U := by
    rw [g.dim]; simp [Idx, Pos, R, show roots.length = 120 from rfl]
  exact ⟨Basis.mk big (big.span_eq_top_of_card_eq_finrank eq).ge, fun _ => by rw [Basis.mk_apply]; rfl,
    fun i j => by simpa only [Basis.mk_apply, Sum.elim_inr] using hv i j⟩
end Frame

namespace Data

def B : U →ₗ[K] U →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => trace K U (g.A x * g.A y) / 60)
    (by intros; simp [add_mul, add_div])
    (by intros; simp [mul_div_assoc])
    (by intros; simp [mul_add, add_div])
    (by intros; simp [mul_div_assoc])

theorem form (x y : U) : g.B x y = trace K U (g.A x * g.A y) / 60 := rfl

theorem sym (x y : U) : g.B x y = g.B y x := by rw [form, form, trace_mul_comm]

theorem inv (x y z : U) : g.B (g.A x y) z = g.B x (g.A y z) := by
  rw [form, form, g.jac, g.jac, sub_mul, mul_sub, map_sub, map_sub,
    trace_mul_cycle K (g.A y) (g.A x) (g.A z)]
  simp only [mul_assoc, trace_mul_cycle' K (g.A z) (g.A y) (g.A x)]

theorem skew (x y z : U) : g.B (g.A x y) z = -g.B y (g.A x z) := by
  rw [g.sk x y, map_neg, LinearMap.neg_apply, g.inv]

theorem coord (i : J) (x : U) : g.B (g.d i) x = g.b.repr x i := by
  have h : g.B (g.d i) = g.b.coord i := by
    apply g.b.ext
    intro j
    rw [g.sym, form, g.dual, Basis.coord_apply, Basis.repr_self_apply]
    split <;> norm_num
  rw [h, Basis.coord_apply]

theorem extB {x y : U} (h : ∀ z, g.B z x = g.B z y) : x = y := by
  apply g.b.repr.injective
  ext i
  rw [← g.coord, ← g.coord, h]

theorem sumB (x : U) : ∑ i, g.B (g.d i) x • g.b i = x := by
  simp only [coord, Basis.sum_repr]

theorem sumD (x : U) : ∑ i, g.B (g.b i) x • g.d i = x := by
  apply g.extB
  intro y
  simp only [map_sum, map_smul, smul_eq_mul]
  conv_rhs => rw [g.sym, ← g.sumB y, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, g.sym y, g.sym x, mul_comm]

theorem tr (M : End K U) : trace K U M = ∑ i, g.B (g.d i) (M (g.b i)) := by
  simp [coord, trace_eq_matrix_trace K g.b, Matrix.trace, LinearMap.toMatrix_apply]

def P (x y : U) : End K U := (g.B y).smulRight x

theorem pa (x y z : U) : g.P x y z = g.B y z • x := rfl

theorem expand (M : End K U) : ∑ i, g.P (M (g.b i)) (g.d i) = M := by
  ext x
  simp only [LinearMap.sum_apply, pa, ← map_smul, ← map_sum, sumB]

theorem trD (M : End K U) : trace K U M = ∑ i, g.B (g.b i) (M (g.d i)) := by
  have h : ∑ i, g.P (M (g.d i)) (g.b i) = M := by
    ext x
    simp only [LinearMap.sum_apply, pa, ← map_smul, ← map_sum, sumD]
  rw [← h]
  conv_rhs => rw [h]
  simp only [map_sum, P, trace_smulRight]

theorem trA (x : U) : trace K U (g.A x) = 0 := by
  have a : trace K U (g.A x) = -trace K U (g.A x) := by
    conv_lhs => rw [g.tr]
    conv_rhs => rw [g.trD, ← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => (g.sym _ _).trans (g.skew _ _ _))
  linear_combination a / 2

theorem reverse3 (x y z : U) :
    trace K U (g.A x * g.A y * g.A z) = -trace K U (g.A z * g.A y * g.A x) := by
  conv_lhs => rw [g.tr]
  conv_rhs => rw [g.trD, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mul_apply_eq_comp]
  rw [g.sym, g.skew, g.skew, g.skew, neg_neg]

theorem tr3 (x y z : U) :
    trace K U (g.A x * g.A y * g.A z) = 30 * g.B (g.A x y) z := by
  rw [form, g.jac, sub_mul, map_sub, trace_mul_cycle K (g.A y) (g.A x) (g.A z),
    ← neg_eq_iff_eq_neg.mpr (g.reverse3 x y z)]
  ring

end Data

namespace Data

-- Remove the two commutator corrections from the fourth trace to make it
-- symmetric, then subtract the products of the normalized Killing forms.
def Q (x y z t : U) : K :=
  trace K U (g.A x * g.A y * g.A z * g.A t) -
  10 * (g.B (g.A x y) (g.A z t) - g.B (g.A x t) (g.A y z)) -
  12 * (g.B x y * g.B z t + g.B x z * g.B y t + g.B x t * g.B y z)

theorem rot (x y z t : U) : g.Q x y z t = g.Q t x y z := by
  unfold Q
  rw [trace_mul_cycle, ← mul_assoc, g.sk t x, g.sk t z, map_neg, map_neg,
    LinearMap.neg_apply, LinearMap.neg_apply, g.sym (g.A z t), g.sym t x, g.sym t y, g.sym t z]
  ring

theorem swap (x y z t : U) : g.Q x y z t = g.Q y x z t := by
  have h := g.tr3 (g.A x y) z t
  rw [g.inv (g.A x y), g.jac, sub_mul, sub_mul, map_sub] at h
  have a : g.B (g.A x y) (g.A z t) =
      g.B (g.A x z) (g.A y t) - g.B (g.A x t) (g.A y z) := by
    rw [g.inv, g.der y z, map_add, ← g.inv x z, g.sk (g.A y z) t,
      map_neg, ← g.inv x t, sub_eq_add_neg, add_comm]
  unfold Q
  rw [g.sk y x, map_neg, LinearMap.neg_apply, g.sym (g.A y t), g.sym y x, a]
  rw [a] at h
  linear_combination h

theorem last (x y z t : U) : g.Q x y z t = g.Q x y t z := by
  rw [rot, rot, swap, ← rot, ← rot]

theorem mid (x y z t : U) : g.Q x y z t = g.Q x z y t := by
  rw [← rot, swap, rot]

def first (y z t : U) : U →ₗ[K] K where
  toFun x := g.Q x y z t
  map_add' := by
    intros
    simp only [Q, map_add, LinearMap.add_apply, add_mul]
    ring
  map_smul' := by
    intros
    simp only [Q, map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_eq_mul, RingHom.id_apply]
    ring

theorem qs (c : K) (x y z t : U) : g.Q (c • x) y z t = c * g.Q x y z t :=
  map_smul (g.first y z t) c x

theorem qtr (u x y z t : U) :
    trace K U (g.A (g.A u x) * g.A y * g.A z * g.A t) +
    trace K U (g.A x * g.A (g.A u y) * g.A z * g.A t) +
    trace K U (g.A x * g.A y * g.A (g.A u z) * g.A t) +
    trace K U (g.A x * g.A y * g.A z * g.A (g.A u t)) = 0 := by
  simp only [jac, sub_mul, mul_sub, map_sub, ← mul_assoc]
  rw [trace_mul_cycle K (g.A x * g.A y * g.A z) (g.A t) (g.A u), ← mul_assoc, ← mul_assoc]
  ring

theorem qbr (u x y z t : U) :
    g.B (g.A (g.A u x) y) (g.A z t) + g.B (g.A x (g.A u y)) (g.A z t) +
    g.B (g.A x y) (g.A (g.A u z) t) + g.B (g.A x y) (g.A z (g.A u t)) = 0 := by
  rw [add_assoc (g.B _ _ + _), ← map_add, ← LinearMap.add_apply, ← map_add,
    ← g.der, ← g.der, g.skew, neg_add_cancel]

theorem qinv (u x y z t : U) :
    g.Q (g.A u x) y z t + g.Q x (g.A u y) z t +
    g.Q x y (g.A u z) t + g.Q x y z (g.A u t) = 0 := by
  unfold Q
  simp only [g.skew u]
  linear_combination g.qtr u x y z t - 10 * g.qbr u x y z t + 10 * g.qbr u x t y z

end Data

namespace Frame
variable {g}

theorem diag (M : End K U) (c : Idx → K) (mh : ∀ i, M (p.h i) = 0)
    (mw : ∀ i x, (∀ j, g.A (p.h j) x = (wt i j : K) • x) → M x = c i • x) :
    trace K U M = ∑ i, c i := by
  obtain ⟨b,h,e⟩ := p.basisEx
  rw [trace_eq_matrix_trace K b, Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, h, mh, map_zero, Finsupp.zero_apply,
    sum_const_zero, zero_add]
  apply sum_congr rfl
  intro i _
  rw [mw i _ (e i), map_smul, Finsupp.smul_apply, b.repr_self_apply]
  simp

theorem formH (i j : R) : g.B (p.h i) (p.h j) = (cart i j : K) := by
  rw [g.form, p.diag _ (fun r => (wt r i : K) * wt r j), wt2]
  · ring
  · simp [hh]
  · intro r x h
    simp [h, smul_smul, mul_comm]

theorem baseQ (i j k l : R) : g.Q (p.h i) (p.h j) (p.h k) (p.h l) = 0 := by
  unfold Data.Q
  rw [p.diag _ (fun r => (wt r i : K) * wt r j * wt r k * wt r l), wt4]
  · simp [hh, formH]
  · simp [hh]
  · intro r x h
    simp only [mul_apply_eq_comp, h, map_smul, smul_smul]
    congr 1
    ring

-- Invariance recovers one new argument at a time. For a root vector u
-- choose a Cartan direction r with nonzero weight. Insert h r repeatedly
-- to isolate the desired term in the four-term invariance relation.
theorem extendQ (y z t : U) (hh : ∀ i, g.Q (p.h i) y z t = 0)
    (hw : ∀ u (a : R → K), (∀ i, g.A u (p.h i) = a i • u) →
      ∀ r, a r ≠ 0 → g.Q u y z t = 0) (x : U) : g.Q x y z t = 0 := by
  obtain ⟨b,h,e⟩ := p.basisEx
  suffices eq : g.first y z t = 0 from DFunLike.congr_fun eq x
  apply b.ext
  rintro (i|i)
  · rw [h]; exact hh _
  · have ex : ∃ j, -(wt i j : K) ≠ 0 := by
      by_contra! he
      have z (j : R) : wt i j = 0 := by exact_mod_cast neg_eq_zero.mp (he j)
      apply valNZ i
      simp [← keyEq, z]
    obtain ⟨r,hr⟩ := ex
    exact hw _ (fun j => -(wt i j : K)) (fun j => by rw [g.sk, e, neg_smul]) r hr

theorem oneQ (x : U) (i j k : R) : g.Q x (p.h i) (p.h j) (p.h k) = 0 := by
  refine p.extendQ _ _ _ (fun l => p.baseQ l i j k) ?_ x
  intro u a h r hr
  have eq (b c d : R) : a r * g.Q u (p.h b) (p.h c) (p.h d) +
      a b * g.Q u (p.h r) (p.h c) (p.h d) +
      a c * g.Q u (p.h r) (p.h b) (p.h d) +
      a d * g.Q u (p.h r) (p.h b) (p.h c) = 0 := by
    have q := g.qinv u (p.h r) (p.h b) (p.h c) (p.h d)
    rw [h, h, h, h, g.swap _ (a b • u), g.mid _ _ (a c • u),
      g.swap _ (a c • u), g.rot _ _ _ (a d • u)] at q
    simpa only [g.qs] using q
  have z : g.Q u (p.h r) (p.h r) (p.h r) = 0 := by
    apply (mul_eq_zero.mp (show a r * g.Q u (p.h r) (p.h r) (p.h r) = 0 by
      linear_combination eq r r r / 4)).resolve_left hr
  have z1 (d : R) : g.Q u (p.h r) (p.h r) (p.h d) = 0 := by
    apply (mul_eq_zero.mp (show a r * g.Q u (p.h r) (p.h r) (p.h d) = 0 by
      linear_combination (eq r r d - a d * z) / 3)).resolve_left hr
  have z2 (c d : R) : g.Q u (p.h r) (p.h c) (p.h d) = 0 := by
    apply (mul_eq_zero.mp (show a r * g.Q u (p.h r) (p.h c) (p.h d) = 0 by
      linear_combination (eq r c d - a c * z1 d - a d * z1 c) / 2)).resolve_left hr
  exact (mul_eq_zero.mp (show a r * g.Q u (p.h i) (p.h j) (p.h k) = 0 by
    simpa only [z2, mul_zero, add_zero] using eq i j k)).resolve_left hr

theorem twoQ (x y : U) (i j : R) : g.Q x y (p.h i) (p.h j) = 0 := by
  refine p.extendQ _ _ _ (fun l => by rw [g.swap, p.oneQ]) ?_ x
  intro u a h r hr
  have eq (b c : R) : a r * g.Q u y (p.h b) (p.h c) +
      a b * g.Q u y (p.h r) (p.h c) + a c * g.Q u y (p.h r) (p.h b) = 0 := by
    have q := g.qinv u (p.h r) y (p.h b) (p.h c)
    rw [h, h, h, g.swap _ (g.A u y), p.oneQ, add_zero, g.mid _ _ (a b • u),
      g.swap _ (a b • u), g.mid (a b • u), g.rot _ _ _ (a c • u), g.mid (a c • u)] at q
    simpa only [g.qs] using q
  have z : g.Q u y (p.h r) (p.h r) = 0 := by
    exact (mul_eq_zero.mp (show a r * g.Q u y (p.h r) (p.h r) = 0 by
      linear_combination eq r r / 3)).resolve_left hr
  have z1 (c : R) : g.Q u y (p.h r) (p.h c) = 0 := by
    exact (mul_eq_zero.mp (show a r * g.Q u y (p.h r) (p.h c) = 0 by
      linear_combination (eq r c - a c * z) / 2)).resolve_left hr
  exact (mul_eq_zero.mp (show a r * g.Q u y (p.h i) (p.h j) = 0 by
    simpa only [z1, mul_zero, add_zero] using eq i j)).resolve_left hr

include p

theorem threeQ (x y z : U) (i : R) : g.Q x y z (p.h i) = 0 := by
  refine p.extendQ _ _ _ (fun l => by rw [g.swap, g.mid, p.twoQ]) ?_ x
  intro u a h r hr
  have eq (b : R) : a r * g.Q u y z (p.h b) + a b * g.Q u y z (p.h r) = 0 := by
    have q := g.qinv u (p.h r) y z (p.h b)
    rw [h, h, g.swap _ (g.A u y), g.mid (g.A u y), p.twoQ, add_zero,
      g.swap (p.h r) y, g.mid y, p.twoQ, add_zero,
      g.rot _ _ _ (a b • u), g.mid (a b • u), g.last (a b • u)] at q
    simpa only [g.qs] using q
  have e : g.Q u y z (p.h r) = 0 := (mul_eq_zero.mp (show a r * g.Q u y z (p.h r) = 0 by
    linear_combination eq r / 2)).resolve_left hr
  exact (mul_eq_zero.mp (show a r * g.Q u y z (p.h i) = 0 by
    simpa only [e, mul_zero, add_zero] using eq i)).resolve_left hr

theorem quartic (x y z t : U) : g.Q x y z t = 0 := by
  refine p.extendQ _ _ _ (fun l => by rw [← g.rot, p.threeQ]) ?_ x
  intro u a h r hr
  have q := g.qinv u (p.h r) y z t
  rw [h, g.qs, ← g.rot _ _ _ (p.h r), p.threeQ, ← g.rot _ _ _ (p.h r), p.threeQ,
    ← g.rot _ _ _ (p.h r), p.threeQ, add_zero, add_zero, add_zero] at q
  exact (mul_eq_zero.mp q).resolve_left hr
end Frame

namespace Data

def lr (X Y : End K U) : End K (End K U) := LinearMap.mulLeftRight K (X,Y)

omit [CharZero K] [FiniteDimensional K U] in
theorem lrA (X Y M : End K U) : lr X Y M = X * M * Y := rfl

def O : End K (End K U) :=
  -∑ i ∈ g.indices, lr (g.A (g.b i)) (g.A (g.d i))

def F : End K U →ₗ[K] U :=
  ∑ i ∈ g.indices, (g.A.flip (g.d i)).comp (LinearMap.applyₗ (g.b i))

theorem oa (M : End K U) :
    g.O M = -∑ i, g.A (g.b i) * M * g.A (g.d i) := by
  simp only [O, g.allIdx, LinearMap.neg_apply, LinearMap.sum_apply, lrA]

theorem fa (M : End K U) : g.F M = ∑ i, g.A (M (g.b i)) (g.d i) := by
  simp only [F, g.allIdx, LinearMap.sum_apply]
  rfl

theorem pairO (M : End K U) (u v : U) :
    g.B u (g.O M v) = -trace K U (g.A u * M * g.A v) := by
  rw [oa, LinearMap.neg_apply, LinearMap.sum_apply, map_neg, map_sum, g.trD]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [mul_apply_eq_comp]
  rw [← g.inv, g.sk (g.d i) v, map_neg, map_neg, g.skew, neg_neg]

theorem pairF (M : End K U) (u : U) :
    g.B u (g.F M) = trace K U (g.A u * M) := by
  rw [fa, map_sum, g.tr]
  apply sum_congr rfl
  intro i _
  rw [← g.inv, g.sym, mul_apply_eq_comp]

theorem pairA (u v : U) : trace K U (g.A u * g.A v) = 60 * g.B u v := by
  rw [form]; ring

theorem OI : g.O 1 = (-60 : K) • (1 : End K U) := by
  ext v
  apply g.extB
  intro u
  rw [g.pairO, mul_one, g.pairA, LinearMap.smul_apply, one_apply_eq_self, map_smul,
    smul_eq_mul, neg_mul]

theorem OA (x : U) : g.O (g.A x) = (-30 : K) • g.A x := by
  ext v
  apply g.extB
  intro u
  rw [g.pairO, g.tr3, g.inv, LinearMap.smul_apply, map_smul, smul_eq_mul, neg_mul]

theorem FA (x : U) : g.F (g.A x) = (60 : K) • x := by
  apply g.extB
  intro u
  rw [g.pairF, g.pairA, map_smul, smul_eq_mul]

theorem FP (x y : U) : g.F (g.P x y) = g.A x y := by
  rw [fa]
  simp only [pa, map_smul, LinearMap.smul_apply, g.sym y (g.b _)]
  simp only [← map_smul, ← map_sum, sumD]

theorem OP (x y : U) : g.O (g.P x y) = -(g.A x * g.A y) := by
  ext v
  rw [oa, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.neg_apply]
  simp only [mul_apply_eq_comp, pa, map_smul]
  congr 1
  have eq (i : J) : g.B y (g.A (g.d i) v) = -g.B (g.d i) (g.A y v) := by
    rw [← g.inv, g.skew]
  simp only [eq, g.sk (g.b _) x, neg_smul, smul_neg, neg_neg]
  simp only [← map_smul, ← map_sum, sumB]

theorem FO (M : End K U) : g.F (g.O M) = (-30 : K) • g.F M := by
  have h (x y : U) : g.F (g.O (g.P x y)) = (-30 : K) • g.F (g.P x y) := by
    apply g.extB
    intro u
    rw [g.OP, g.pairF, mul_neg, ← mul_assoc, map_neg, g.tr3, g.inv, g.FP,
      map_smul, smul_eq_mul, neg_mul]
  rw [← g.expand M]
  simp only [map_sum, h, smul_sum]

theorem trO (M : End K U) : trace K U (g.O M) = -60 * trace K U M := by
  have h (x y : U) : trace K U (g.O (g.P x y)) = -60 * trace K U (g.P x y) := by
    rw [g.OP, map_neg, g.pairA, P, trace_smulRight, g.sym, neg_mul]
  rw [← g.expand M]
  simp only [map_sum, h, mul_sum]

theorem derivation (M : End K U)
    (hm : ∀ x y, M (g.A x y) = g.A x (M y) - g.A y (M x)) (hf : g.F M = 0) :
    M = 0 := by
  have eq (x : U) : g.A (M x) = M * g.A x - g.A x * M := by
    ext y
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hm, g.sk]
    abel
  ext x
  apply g.extB
  intro y
  have h := g.pairF M (g.A x y)
  rw [hf, map_zero, g.jac, sub_mul, map_sub] at h
  have a := g.pairA y (M x)
  rw [eq, mul_sub, map_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle K (g.A y) M (g.A x)] at a
  rw [LinearMap.zero_apply, map_zero]
  linear_combination (-a - h) / 60

end Data

namespace Data

theorem Oflip (x y : U) : g.O (g.P y x) = g.O (g.P x y) + g.A (g.A x y) := by
  rw [OP, OP, jac]
  abel

variable {g}
include p

-- On a rank-one map the square is controlled by the fourth trace.
-- Applying O once more eliminates the transposed rank-one term.
theorem squareP (x y : U) :
    g.O (g.O (g.P x y)) =
      (12 : K) • (g.P x y + g.P y x + trace K U (g.P x y) • (1 : End K U)) -
      (10 : K) • g.O (g.P x y) + (10 : K) • g.A (g.A x y) := by
  ext v
  apply g.extB
  intro u
  rw [g.pairO, g.OP, mul_neg, neg_mul, map_neg, neg_neg, ← mul_assoc]
  have h := p.quartic u x y v
  unfold Q at h
  rw [g.inv u x, g.inv u v, g.sk v (g.A x y), map_neg] at h
  have trp : trace K U (g.P x y) = g.B y x := trace_smulRight _ _
  simp only [trp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, pa,
    one_apply_eq_self, LinearMap.neg_apply, mul_apply_eq_comp, map_add, map_sub, map_smul,
    smul_eq_mul, map_neg, g.sym y x]
  linear_combination h

theorem cubicP (x y : U) :
    g.O (g.O (g.O (g.P x y))) =
      (24 : K) • g.O (g.P x y) - (288 : K) • g.A (g.F (g.P x y)) -
      (720 : K) • trace K U (g.P x y) • (1 : End K U) - (10 : K) • g.O (g.O (g.P x y)) := by
  conv_lhs => rw [squareP p]
  simp only [map_sub, map_smul, map_add, g.Oflip x y, g.OI, g.OA, g.FP]
  module

theorem cubic (M : End K U) :
    g.O (g.O (g.O M)) = (24 : K) • g.O M - (288 : K) • g.A (g.F M) -
      (720 : K) • trace K U M • (1 : End K U) - (10 : K) • g.O (g.O M) := by
  rw [← g.expand M]
  simp only [map_sum, cubicP p, sum_sub_distrib, smul_sum, sum_smul]

end Data

namespace Data

def entry (i j : J) : End K U →ₗ[K] K :=
  (g.B (g.d i)).comp (LinearMap.applyₗ (g.b j))

theorem entryA (i j : J) (M : End K U) : g.entry i j M = g.B (g.d i) (M (g.b j)) := rfl

theorem traceEnd (L : End K (End K U)) :
    trace K (End K U) L = ∑ j, ∑ i, g.B (g.d i) (L (g.P (g.b i) (g.d j)) (g.b j)) := by
  have e : ∑ j, ∑ i, (g.entry i j).smulRight (L (g.P (g.b i) (g.d j))) = L := by
    ext M x
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ← map_smul, ← map_sum]
    suffices h : ∑ j, ∑ i, g.entry i j M • g.P (g.b i) (g.d j) = M by rw [h]
    ext y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, pa, entryA]
    simp_rw [smul_comm _ (g.B (g.d _) y), ← Finset.smul_sum, g.sumB, ← map_smul]
    rw [← map_sum, g.sumB]
  conv_lhs => rw [← e]
  simp only [map_sum, trace_smulRight, entryA]

include g in
theorem traceLR (X Y : End K U) :
    trace K (End K U) (lr X Y) = trace K U X * trace K U Y := by
  rw [g.traceEnd, g.tr X, g.tr Y, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [lrA, mul_apply_eq_comp, mul_apply_eq_comp, pa, map_smul, map_smul,
    smul_eq_mul, mul_comm]

theorem traceO : trace K (End K U) g.O = 0 := by
  simp only [O, g.allIdx, map_neg, map_sum, g.traceLR, g.trA, mul_zero, sum_const_zero, neg_zero]

theorem traceSquare : trace K (End K U) (g.O * g.O) = 892800 := by
  have e (X Y Z W : End K U) :
      lr X Y * lr Z W =
        lr (X*Z) (W*Y) := by
    ext M x
    simp only [mul_apply_eq_comp, lrA]
  have aux (i : J) : ∑ j, trace K U (g.A (g.b i) * g.A (g.b j)) *
      trace K U (g.A (g.d j) * g.A (g.d i)) = 3600 := by
    have h := congrArg (g.B (g.d i)) (g.sumD (g.b i))
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simp only [g.coord, Basis.repr_self_apply] at h
    simp only [g.pairA, g.sym (g.b i) (g.b _), g.sym (g.d _) (g.d i), g.coord]
    simp only [ite_true] at h
    calc
      _ = 3600 * ∑ j, g.B (g.b j) (g.b i) * g.b.repr (g.d j) i := by
        rw [mul_sum]
        apply sum_congr rfl
        intros
        ring
      _ = _ := by rw [h, mul_one]
  let L := fun i => lr (g.A (g.b i)) (g.A (g.d i))
  have eq : g.O * g.O = ∑ i, ∑ j, L i * L j := by
    apply LinearMap.ext
    intro M
    simp only [O, g.allIdx, mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.sum_apply,
      map_neg, map_sum, L]
    rw [sum_neg_distrib, neg_neg, sum_comm]
  rw [eq]
  simp only [L, map_sum, e, g.traceLR, aux]
  norm_num [J]

theorem traceAF : trace K (End K U) (g.A.comp g.F) = 14880 := by
  rw [trace_comp_comm']
  have e : g.F.comp g.A = (60 : K) • (1 : End K U) := by
    ext x
    rw [LinearMap.comp_apply, FA, LinearMap.smul_apply, one_apply_eq_self]
  rw [e, map_smul, trace_one, g.dim]
  norm_num

end Data

namespace Data

def R2 : End K (End K U) := (2 : K) • LinearMap.id - g.O
def support := LinearMap.range g.R2 ⊓ LinearMap.ker g.F

theorem ra (M : End K U) : g.R2 M = (2 : K) • M - g.O M := rfl

theorem FR (M : End K U) : g.F (g.R2 M) = (32 : K) • g.F M := by
  rw [ra, map_sub, map_smul, FO]
  module

-- The projection onto the eigenvalue two of the split Casimir.
def E : End K (End K U) := (1/28 : K) •
  (g.O * g.O + (12 : K) • g.O - (9 : K) • (g.A.comp g.F) -
    (360/31 : K) • (trace K U).smulRight (1 : End K U))

theorem ea (M : End K U) :
    g.E M = (1/28 : K) • (g.O (g.O M) + (12 : K) • g.O M -
    (9 : K) • g.A (g.F M) - (360/31 : K) • trace K U M • (1 : End K U)) := rfl

theorem fixes {M : End K U} (h : g.R2 M = 0) : g.E M = M := by
  have e := (sub_eq_zero.mp ((g.ra M).symm.trans h)).symm
  have f : g.F M = 0 := (smul_eq_zero_iff_right (by norm_num : (32 : K) ≠ 0)).mp
    (by rw [← g.FR, h, map_zero])
  have t : trace K U M = 0 := by
    have a := g.trO M
    rw [e, map_smul, smul_eq_mul] at a
    linear_combination a / 62
  rw [ea, e, map_smul, e, f, map_zero, t, zero_smul]
  module

theorem traceE : trace K (End K U) g.E = 27000 := by
  rw [E, map_smul, map_sub, map_sub, map_add, map_smul, map_smul, map_smul,
    g.traceSquare, g.traceO, g.traceAF, trace_smulRight, trace_one, g.dim]
  norm_num

variable {g}
include p

theorem eig (M : End K U) : g.O (g.E M) = (2 : K) • g.E M := by
  rw [ea, map_smul, map_sub, map_sub, map_add, cubic p, map_smul, map_smul, g.OA,
    map_smul, map_smul, g.OI]
  module

theorem ER (M : End K U) : g.E (g.R2 M) = 0 := by
  have e : g.E (g.O M) = g.O (g.E M) := by
    rw [ea, ea, g.FO, g.trO]
    simp only [map_smul, map_sub, map_add, OA, OI]
    module
  rw [ra, map_sub, map_smul, e, eig p, sub_self]

theorem separate (M : End K U) (h : M ∈ LinearMap.range g.R2) (k : g.R2 M = 0) : M = 0 := by
  obtain ⟨N,rfl⟩ := h
  exact (g.fixes k).symm.trans (ER p N)

theorem kerDim : finrank K (LinearMap.ker g.R2) = 27000 := by
  have e : LinearMap.IsProj (LinearMap.ker g.R2) g.E :=
    ⟨fun M => by rw [LinearMap.mem_ker, ra, eig p, sub_self], fun _ h => g.fixes h⟩
  have h := e.trace.symm.trans g.traceE
  exact_mod_cast h

-- Restrict contraction to the image of R2. It is still onto because
-- F after R2 after A acts by 1920 on U.
theorem dimension : finrank K g.support = 34256 := by
  let V := LinearMap.range g.R2
  let f := g.F.comp V.subtype
  have sur : LinearMap.range f = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    refine ⟨⟨g.R2 (g.A ((1/1920 : K) • x)), ⟨_, rfl⟩⟩, ?_⟩
    change g.F (g.R2 _) = x
    rw [FR, FA]
    module
  have eq : (LinearMap.ker f).map V.subtype = g.support := by
    ext M
    constructor
    · rintro ⟨N,h,rfl⟩
      exact ⟨N.property, h⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨M,h⟩, k, rfl⟩
  have d := g.R2.finrank_range_add_finrank_ker
  rw [kerDim p, finrank_linearMap, g.dim] at d
  have e := f.finrank_range_add_finrank_ker
  rw [sur, finrank_top, g.dim] at e
  rw [← eq, Submodule.finrank_map_subtype_eq]
  change finrank K V + 27000 = 248 * 248 at d
  omega
end Data

variable {T I B S Z : Type} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup I] [Module K I] [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S] [AddCommGroup Z] [Module K Z]

namespace Data

variable (T) in
def space : Submodule K (U →ₗ[K] T →ₗ[K] U) :=
  { add_mem' := fun {_ _} h k t => g.support.add_mem (h t) (k t)
    carrier := {X | ∀ t, X.flip t ∈ g.support}
    zero_mem' := fun _ => g.support.zero_mem
    smul_mem' := fun c _ h t => g.support.smul_mem c (h t) }

variable (T) in
def toSpace : (T →ₗ[K] g.support) ≃ₗ[K] g.space T where
  toFun f := ⟨(g.support.subtype.comp f).flip, fun t => (f t).property⟩
  invFun X := X.val.flip.codRestrict g.support X.property
  left_inv := by intro f; ext t; rfl
  right_inv := by intro X; ext u t; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [FiniteDimensional K T] in
theorem desc (r : (U →ₗ[K] T →ₗ[K] U) → (U →ₗ[K] T →ₗ[K] U))
    (hr : ∀ X t, (r X).flip t = g.R2 (X.flip t)) :
    Submodule.span K {X | (∃ Y, r Y = X) ∧ ∀ t : T, (∑ i, g.A (X (g.b i) t) (g.d i)) = 0} =
      g.space T := by
  have eq : {X | (∃ Y, r Y = X) ∧ ∀ t : T, (∑ i, g.A (X (g.b i) t) (g.d i)) = 0} =
      (g.space T : Set (U →ₗ[K] T →ₗ[K] U)) := by
    ext X
    constructor
    · rintro ⟨⟨Y,rfl⟩,k⟩ t
      exact ⟨⟨Y.flip t,(hr Y t).symm⟩, LinearMap.mem_ker.mpr ((g.fa _).trans (k t))⟩
    · intro h
      have hh : ∀ t, X.flip t ∈ g.support := h
      refine ⟨?_, fun t => (g.fa (X.flip t)).symm.trans (LinearMap.mem_ker.mp (hh t).2)⟩
      obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective _
        (LinearMap.range_rangeRestrict g.R2)
      let f := X.flip.codRestrict (LinearMap.range g.R2) (fun t => (hh t).1)
      refine ⟨(s.comp f).flip, ?_⟩
      ext u t
      change (r _).flip t u = _
      rw [hr]
      exact congrArg (fun z : LinearMap.range g.R2 => z.val u) (DFunLike.congr_fun hs (f t))
  rw [eq, Submodule.span_eq]

omit [FiniteDimensional K T] in
theorem point (post : U →ₗ[K] End K (T →ₗ[K] U))
    (hp : ∀ x v, post x v = (g.A x).comp v) (X : U →ₗ[K] T →ₗ[K] U) (t : T) :
    (-(∑ i, ((post (g.b i)).comp X).comp (g.A (g.d i)))).flip t = g.O (X.flip t) := by
  ext u
  simp only [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, hp, g.oa, mul_apply_eq_comp]

end Data

namespace Data
variable {g}

omit [FiniteDimensional K T] in
theorem acts (act : U →ₗ[K] End K I) (inc : (T →ₗ[K] U) →ₗ[K] I)
    (ha : ∀ x y, act (g.A x y) = act x * act y - act y * act x)
    (hi : Function.Injective inc)
    (hc : ∀ x v, act x (inc v) = inc ((g.A x).comp v))
    (X : U →ₗ[K] T →ₗ[K] U) (y : I) (h : ∀ u, inc (X u) = act u y) (t : T)
    (hf : g.F (X.flip t) = 0) : X.flip t = 0 := by
  apply g.derivation _ _ hf
  intro u v
  have e : X (g.A u v) = (g.A u).comp (X v) - (g.A v).comp (X u) := by
    apply hi
    rw [h, ha, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub,
      ← hc, ← hc, h, h]
  exact DFunLike.congr_fun e t

include p in
theorem finish (act : U →ₗ[K] End K I) (inc : (T →ₗ[K] U) →ₗ[K] I)
    (a : I →ₗ[K] U →ₗ[K] I) (q : (U →ₗ[K] I) →ₗ[K] Z)
    (ev : (U →ₗ[K] T →ₗ[K] U) →ₗ[K] B) (cup : B →ₗ[K] S) (forget : S →ₗ[K] Z)
    (ha : ∀ x y, act (g.A x y) = act x * act y - act y * act x)
    (hi : Function.Injective inc)
    (hc : ∀ x v, act x (inc v) = inc ((g.A x).comp v))
    (aa : ∀ x y, a x y = act y x)
    (hq : LinearMap.ker q = LinearMap.range a)
    (r : (U →ₗ[K] T →ₗ[K] U) → (U →ₗ[K] T →ₗ[K] U))
    (hr : ∀ X t, (r X).flip t = g.R2 (X.flip t))
    (he : ∀ X, q (inc.comp (r X)) = forget (cup (ev X))) :
    finrank K (g.space T) = 34256 * finrank K T ∧
    Set.InjOn ev (g.space T : Set _) ∧
    Set.InjOn (cup.comp ev) (g.space T : Set _) ∧
    Set.InjOn cup (ev '' (g.space T : Set _)) ∧
    34256 * finrank K T ≤ finrank K B ∧
    34256 * finrank K T ≤ finrank K S := by
  have dim : finrank K (g.space T) = 34256 * finrank K T := by
    rw [← (g.toSpace T).finrank_eq, finrank_linearMap, dimension p, Nat.mul_comm]
  have hz (X : U →ₗ[K] T →ₗ[K] U) (hx : X ∈ g.space T) (h : forget (cup (ev X)) = 0) :
      X = 0 := by
    have m : inc.comp (r X) ∈ LinearMap.range a := by
      rw [← hq, LinearMap.mem_ker, he, h]
    obtain ⟨y,hy⟩ := m
    have ae (u : U) : inc (r X u) = act u y := by rw [← aa, hy, LinearMap.comp_apply]
    ext u t
    have s : X.flip t ∈ g.support := hx t
    have hf : g.F ((r X).flip t) = 0 := by
      rw [hr, FR, LinearMap.mem_ker.mp s.2, smul_zero]
    have z := acts act inc ha hi hc (r X) y ae t hf
    rw [hr] at z
    exact DFunLike.congr_fun (separate p _ s.1 z) u
  have cs : Set.InjOn (cup.comp ev) (g.space T : Set _) := by
    intro X hx Y hy h
    apply sub_eq_zero.mp
    apply hz _ ((g.space T).sub_mem hx hy)
    change cup (ev X) = cup (ev Y) at h
    rw [map_sub, map_sub, h, sub_self, map_zero]
  have es : Set.InjOn ev (g.space T : Set _) := fun _ hx _ hy h => cs hx hy (congrArg cup h)
  refine ⟨dim, es, cs, ?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    exact congrArg ev (cs hx hy h)
  · rw [← dim]
    exact LinearMap.finrank_le_finrank_of_injective (f := ev.domRestrict (g.space T))
      (fun x y h => Subtype.ext (es x.property y.property h))
  · rw [← dim]
    exact LinearMap.finrank_le_finrank_of_injective (f := (cup.comp ev).domRestrict (g.space T))
      (fun x y h => Subtype.ext (cs x.property y.property h))
end Data

end Boundary
end

theorem Conjectures.LanglandsBridges.AdjointBoundarySupportedInjectivity : (by
  classical
  exact
    ∀ (K U T I B S Z : Type) [Field K] [CharZero K] [IsAlgClosed K]
      [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      [AddCommGroup T] [Module K T] [FiniteDimensional K T]
      [AddCommGroup I] [Module K I]
      [AddCommGroup B] [Module K B] [FiniteDimensional K B]
      [AddCommGroup S] [Module K S] [FiniteDimensional K S]
      [AddCommGroup Z] [Module K Z],
      let R := Fin 8
      let J := Fin 248
      let C := fun i j : R =>
        if i = j then (2 : K)
        else if (i,j) ∈ ([(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7)] : List (R × R)) ∨
          (j,i) ∈ ([(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7)] : List (R × R))
          then -1 else 0
      let H := T →ₗ[K] U
      let W := U →ₗ[K] H
      let Y := U →ₗ[K] I
      ∀ (br : U →ₗ[K] Module.End K U) (e f h : R → U) (b : Module.Basis J K U)
        (d : J → U) (post : U →ₗ[K] Module.End K H) (act : U →ₗ[K] Module.End K I)
        (inc : H →ₗ[K] I) (a : I →ₗ[K] Y)
        (q : Y →ₗ[K] Z) (ev : W →ₗ[K] B)
        (cup : B →ₗ[K] S) (forget : S →ₗ[K] Z)
        (plus minus : W →ₗ[K] Z),
        (∀ x, br x x = 0) →
        (∀ x y, br (br x y) = br x * br y - br y * br x) →
        e ≠ 0 →
        (∀ i j, br (h i) (h j) = 0 ∧ br (h i) (e j) = C i j • e j ∧
          br (h i) (f j) = (-C i j) • f j ∧
          br (e i) (f j) = if i = j then h i else 0) →
        (∀ i j, LinearMap.trace K U (br (b i) * br (d j)) =
          if i = j then 60 else 0) →
        (∀ x v, post x v = (br x).comp v) →
        (∀ x y, act (br x y) = act x * act y - act y * act x) →
        Function.Injective inc →
        (∀ x v, act x (inc v) = inc ((br x).comp v)) →
        (∀ x y, a x y = act y x) →
        LinearMap.ker q = LinearMap.range a →
        let Ω := fun X : W => -∑ i : J,
          ((post (b i)).comp X).comp (br (d i))
        let R₂ := fun X : W => (2 : K) • X - Ω X
        let D := Submodule.span K {X : W | (∃ Y : W, R₂ Y = X) ∧
          ∀ t : T, (∑ i : J, br (X (b i) t) (d i)) = 0}
        (∀ X, plus X - minus X = -q (inc.comp (Ω X))) →
        (∀ X, plus X - minus X =
          (-2 : K) • q (inc.comp X) + forget (cup (ev X))) →
        Module.finrank K ↥D = 34256 * Module.finrank K T ∧
        Set.InjOn ev (D : Set W) ∧
        Set.InjOn (cup.comp ev) (D : Set W) ∧
        Set.InjOn cup (ev '' (D : Set W)) ∧
        34256 * Module.finrank K T ≤ Module.finrank K B ∧
        34256 * Module.finrank K T ≤ Module.finrank K S) := by
  classical
  intro K U T I B S Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    R J C H W Y br e f h b d post act inc a q ev cup forget plus minus
    alt jac nz rel dual hp ha hi hc aa hq Ω R₂ D h₁ h₂
  let g : Boundary.Data K U := ⟨br,b,d,Finset.univ,rfl,alt,jac,dual⟩
  have castC (i j : R) : (Boundary.cart i j : K) = C i j := by
    unfold Boundary.cart C Boundary.edges
    split_ifs <;> norm_num
  let p : Boundary.Frame g :=
    { e := e, f := f, h := h, nz := nz
      hh := fun i j => (rel i j).1
      he := fun i j => by rw [castC]; exact (rel i j).2.1
      hf := fun i j => by rw [castC]; exact (rel i j).2.2.1
      ef := fun i => by simpa using (rel i i).2.2.2 }
  have hr (X : W) (t : T) : (R₂ X).flip t = g.R2 (X.flip t) := by
    have sub (Y : W) : ((2 : K) • X - Y).flip t = (2 : K) • X.flip t - Y.flip t := by
      ext u
      rfl
    exact (sub (Ω X)).trans (by rw [g.ra, ← g.point post hp])
  have hd : D = g.space T := g.desc R₂ hr
  rw [hd]
  refine Boundary.Data.finish p act inc a q ev cup forget ha hi hc aa hq R₂ hr ?_
  intro X
  have eq := (h₁ X).symm.trans (h₂ X)
  unfold R₂
  rw [LinearMap.comp_sub, LinearMap.comp_smul, map_sub, map_smul]
  rw [neg_smul] at eq
  rw [sub_eq_add_neg, eq]
  abel
