import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum

/-!
Elementary root geometry for the integral adjoint matrices in
Jihao Liu, Global Langlands functoriality over function fields,
Theorem 9.5(2). All pairings below use the lattice in the statement.
-/

noncomputable section
open scoped Classical

namespace WJS

def unitVec {r : ℕ} (i j : Fin r) : ℤ := if i = j then 1 else 0

def form {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (u v : Fin r → ℤ) : ℤ :=
  ∑ i, ∑ j, Q i j * u i * v j

def isRoot {r n : ℕ} (a : Fin n → Fin r → ℤ) (v : Fin r → ℤ) :=
  v ∈ Set.range a ∨ -v ∈ Set.range a

structure Data where
  r : ℕ
  n : ℕ
  a : Fin n → Fin r → ℤ
  Q : Matrix (Fin r) (Fin r) ℤ
  symm : Q.IsSymm
  pos : ∀ u, u ≠ 0 → 0 < form Q u u
  inj : Function.Injective a
  unit : ∀ i, unitVec i ∈ Set.range a
  good : ∀ i, a i ≠ 0 ∧ ∀ j, 0 ≤ a i j
  roots : ∀ u v, isRoot a u → isRoot a v → form Q v v ∣ 2 * form Q u v ∧
    isRoot a (u - (2 * form Q u v / form Q v v) • v) ∧
    (form Q u v ^ 2 = form Q u u * form Q v v → u = v ∨ u = -v)
  N : (Fin r → ℤ) → (Fin r → ℤ) → ℤ
  normN : ∀ u v, isRoot a u → isRoot a v → isRoot a (u+v) →
    N u v = -N v u ∧ (N u v).natAbs = 1 +
      ((Finset.range 3).filter (fun d => isRoot a (v - (d+1) • u))).card

namespace Data

variable (D : Data)

abbrev I := Fin D.n
abbrev H := Fin D.r
abbrev V := D.H → ℤ
abbrev J := D.H ⊕ (Bool × D.I)
abbrev T := Bool × D.I
abbrev B := form D.Q
abbrev e : D.H → D.V := unitVec
abbrev Rt := isRoot D.a

def ht (u : D.V) : ℤ := ∑ i, u i
def root : D.J → D.V := Sum.elim (fun _ => 0)
  (fun t => if t.1 then D.a t.2 else -(D.a t.2))
def pair (u v : D.V) := 2 * D.B u v / D.B v v
def w (u : D.V) (q : D.H) := D.pair u (D.e q)
def deg (l : D.H → ℤ) (u : D.V) := ∑ i, l i * D.w u i
def refl (q : D.H) (u : D.V) := u - D.w u q • D.e q

@[simp] lemma root_cart (q : D.H) : D.root (.inl q) = 0 := rfl
@[simp] lemma root_pos (i : D.I) : D.root (.inr (true,i)) = D.a i := rfl
@[simp] lemma root_neg (i : D.I) : D.root (.inr (false,i)) = -D.a i := rfl

lemma rt_a (i : D.I) : D.Rt (D.a i) := Or.inl (Set.mem_range_self i)
lemma rt_e (q : D.H) : D.Rt (D.e q) := Or.inl (D.unit q)
lemma rt_neg {u : D.V} (h : D.Rt u) : D.Rt (-u) := by
  simpa [Rt, isRoot, or_comm] using h
lemma rt_root (i : D.T) : D.Rt (D.root (.inr i)) := by
  rcases i with ⟨b,i⟩
  cases b
  · exact D.rt_neg (D.rt_a i)
  · exact D.rt_a i
lemma root_exists {u : D.V} (h : D.Rt u) : ∃ i : D.T, D.root (.inr i) = u := by
  rcases h with ⟨i,rfl⟩ | ⟨i,h⟩
  · exact ⟨(true,i), rfl⟩
  · exact ⟨(false,i), by rw [root_neg, h, neg_neg]⟩
lemma rt_ne {u : D.V} (h : D.Rt u) : u ≠ 0 := by
  rcases h with ⟨i,rfl⟩ | ⟨i,h⟩
  · exact (D.good i).1
  · intro h0
    exact (D.good i).1 (by rw [h,h0,neg_zero])
lemma rt_pos {u : D.V} (h : D.Rt u) : 0 < D.B u u := D.pos u (D.rt_ne h)
@[simp] lemma ht_zero : D.ht 0 = 0 := by simp [ht]
@[simp] lemma ht_e (i : D.H) : D.ht (D.e i) = 1 := by simp [ht, e, unitVec]
@[simp] lemma ht_neg (u : D.V) : D.ht (-u) = -D.ht u := by simp [ht, Finset.sum_neg_distrib]
lemma ht_add (u v : D.V) : D.ht (u+v) = D.ht u + D.ht v := by simp [ht, Finset.sum_add_distrib]
lemma ht_sub (u v : D.V) : D.ht (u-v) = D.ht u - D.ht v := by simp [ht, Finset.sum_sub_distrib]
lemma ht_mul (m : ℤ) (u : D.V) : D.ht (m • u) = m * D.ht u := by simp [ht, Finset.mul_sum]
lemma ht_nmul (m : ℕ) (u : D.V) : D.ht (m • u) = m * D.ht u := by simp [ht, Finset.mul_sum]
lemma ht_a (i : D.I) : 0 < D.ht (D.a i) := by
  obtain ⟨hn,hp⟩ := D.good i
  refine lt_of_le_of_ne (Finset.sum_nonneg fun q _ => hp q) ?_
  exact fun h => hn (funext fun q => (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hp j)).mp h.symm q (Finset.mem_univ q))
lemma ht_ne {u : D.V} (h : D.Rt u) : D.ht u ≠ 0 := by
  rcases h with ⟨i,rfl⟩ | ⟨i,h⟩
  · exact (D.ht_a i).ne'
  · have he := D.ht_a i
    rw [h,ht_neg] at he
    omega
lemma coords {u : D.V} (h : D.Rt u) (hp : 0 < D.ht u) : ∀ j, 0 ≤ u j := by
  rcases h with ⟨i,rfl⟩ | ⟨i,h⟩
  · exact (D.good i).2
  · have he := D.ht_a i
    rw [h,ht_neg] at he
    omega
lemma root_inj {i j : D.T} (h : D.root (.inr i) = D.root (.inr j)) : i = j := by
  rcases i with ⟨b,i⟩
  rcases j with ⟨c,j⟩
  have he := congrArg D.ht h
  have hi := D.ht_a i
  have hj := D.ht_a j
  cases b <;> cases c <;> simp only [root_neg,root_pos,ht_neg,neg_inj] at h he
  all_goals first | omega | rw [D.inj h]
lemma root_unique {j : D.J} {i : D.T} (h : D.root j = D.root (.inr i)) : j = .inr i := by
  cases j with
  | inl q => exact False.elim (D.rt_ne (D.rt_root i) h.symm)
  | inr j => rw [D.root_inj h]

lemma B_comm (u v : D.V) : D.B u v = D.B v u := by
  unfold B form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show D.Q j i = D.Q i j from D.symm.apply i j]
  ring
lemma B_add (u v t : D.V) : D.B (u+v) t = D.B u t + D.B v t := by
  simp [B,form,mul_add,add_mul,Finset.sum_add_distrib]
lemma B_sub (u v t : D.V) : D.B (u-v) t = D.B u t - D.B v t := by
  simp [B,form,mul_sub,sub_mul,Finset.sum_sub_distrib]
lemma B_mul (m : ℤ) (u t : D.V) : D.B (m • u) t = m * D.B u t := by
  simp [B,form,Finset.mul_sum,mul_assoc,mul_left_comm]
lemma B_sum (u t : D.V) : D.B u t = ∑ i, u i * D.B (D.e i) t := by
  simp [B,form,e,unitVec,Finset.mul_sum,mul_ite,ite_mul,mul_assoc,mul_left_comm]
lemma B_sum' (u t : D.V) : D.B u t = ∑ i, t i * D.B u (D.e i) := by
  rw [B_comm,B_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [B_comm]
lemma pair_eq {u v : D.V} (hu : D.Rt u) (hv : D.Rt v) :
    D.pair u v * D.B v v = 2 * D.B u v :=
  Int.ediv_mul_cancel (D.roots u v hu hv).1
lemma w_eq (u : D.V) (q : D.H) : D.w u q * D.B (D.e q) (D.e q) = 2 * D.B u (D.e q) := by
  apply Int.ediv_mul_cancel
  rw [D.B_sum u,Finset.mul_sum]
  refine Finset.dvd_sum fun i _ => ?_
  rw [mul_left_comm]
  exact dvd_mul_of_dvd_right (D.roots _ _ (D.rt_e i) (D.rt_e q)).1 _
lemma w_sum (u : D.V) (q : D.H) : D.w u q = ∑ i, u i * D.w (D.e i) q := by
  apply mul_right_cancel₀ (D.rt_pos (D.rt_e q)).ne'
  rw [D.w_eq, D.B_sum u, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, D.w_eq, mul_left_comm]
@[simp] lemma w_zero (q : D.H) : D.w 0 q = 0 := by rw [D.w_sum]; simp
@[simp] lemma w_e (q : D.H) : D.w (D.e q) q = 2 := by
  apply mul_right_cancel₀ (D.rt_pos (D.rt_e q)).ne'
  exact D.w_eq _ _
lemma w_sub (u v : D.V) (q : D.H) : D.w (u-v) q = D.w u q - D.w v q := by
  rw [D.w_sum, D.w_sum u, D.w_sum v]
  simp [sub_mul, Finset.sum_sub_distrib]
lemma w_mul (m : ℤ) (u : D.V) (q : D.H) : D.w (m • u) q = m * D.w u q := by
  rw [D.w_sum,D.w_sum u]
  simp [Finset.mul_sum, mul_assoc]
@[simp] lemma w_neg (u : D.V) (q : D.H) : D.w (-u) q = -D.w u q := by
  simpa using D.w_sub 0 u q
lemma w_inj {u v : D.V} (h : ∀ q, D.w u q = D.w v q) : u = v := by
  by_contra he
  have hp := D.pos _ (sub_ne_zero.mpr he)
  have hz (i : D.H) : D.B (u-v) (D.e i) = 0 := by
    have hh := D.w_eq (u-v) i
    rw [w_sub,h] at hh
    omega
  change 0 < D.B (u-v) (u-v) at hp
  rw [B_sum'] at hp
  simp [hz] at hp

lemma deg_sum (l : D.H → ℤ) (u : D.V) : D.deg l u = ∑ i, u i * D.deg l (D.e i) := by
  unfold deg
  simp only [D.w_sum u, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_left_comm]
lemma deg_add (l : D.H → ℤ) (u v : D.V) : D.deg l (u+v) = D.deg l u + D.deg l v := by
  rw [D.deg_sum,D.deg_sum l u,D.deg_sum l v]
  simp [add_mul,Finset.sum_add_distrib]
@[simp] lemma deg_zero (l : D.H → ℤ) : D.deg l 0 = 0 := by simp [deg]
@[simp] lemma deg_neg (l : D.H → ℤ) (u : D.V) : D.deg l (-u) = -D.deg l u := by
  simp [deg,Finset.sum_neg_distrib]
lemma deg_pos (l : D.H → ℤ) (hl : ∀ i, 0 ≤ D.deg l (D.e i))
    {u : D.V} (hu : D.Rt u) (h : 0 < D.ht u) : 0 ≤ D.deg l u := by
  rw [D.deg_sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (D.coords hu h i) (hl i)

lemma rt_refl (q : D.H) {u : D.V} (h : D.Rt u) : D.Rt (D.refl q u) :=
  (D.roots _ _ h (D.rt_e q)).2.1
@[simp] lemma refl_zero (q : D.H) : D.refl q 0 = 0 := by simp [refl]
@[simp] lemma refl_e (q : D.H) : D.refl q (D.e q) = -D.e q := by
  rw [refl,w_e,two_smul]
  abel
@[simp] lemma refl_neg (q : D.H) (u : D.V) : D.refl q (-u) = -D.refl q u := by
  rw [refl,refl,w_neg,neg_smul]
  abel
lemma w_refl (q : D.H) (u : D.V) (i : D.H) :
    D.w (D.refl q u) i = D.w u i - D.w u q * D.w (D.e q) i := by rw [refl,w_sub,w_mul]
@[simp] lemma refl_refl (q : D.H) (u : D.V) : D.refl q (D.refl q u) = u := by
  rw [refl,w_refl,w_e,show D.w u q - D.w u q * 2 = -D.w u q by ring,neg_smul,refl]
  abel
lemma refl_descend {u : D.V} (hu : D.Rt u) (hp : 0 < D.ht u) :
    ∃ i, D.ht (D.refl i u) < D.ht u := by
  by_contra! hn
  have h := D.rt_pos hu
  rw [B_sum'] at h
  apply h.not_ge
  refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (D.coords hu hp i) ?_
  have he := hn i
  rw [refl,ht_sub,ht_mul,ht_e] at he
  have hh := mul_nonpos_of_nonpos_of_nonneg (show D.w u i ≤ 0 by omega) (D.rt_pos (D.rt_e i)).le
  rw [D.w_eq] at hh
  omega
lemma refl_positive (q : D.H) {u : D.V} (hu : D.Rt u) (hp : 0 < D.ht u) (hne : u ≠ D.e q) :
    0 < D.ht (D.refl q u) := by
  by_contra! hn
  have hr := D.rt_refl q hu
  have hq := D.coords (D.rt_neg hr) (by rw [D.ht_neg]; have := D.ht_ne hr; omega)
  have he : u = u q • D.e q := by
    funext i
    by_cases h : q = i
    · subst i; simp [e, unitVec]
    have h₁ := hq i
    have h₂ := D.coords hu hp i
    simp only [refl, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      e,unitVec,ite_eq_right h] at h₁ ⊢
    omega
  have hc : D.B u (D.e q) ^ 2 = D.B u u * D.B (D.e q) (D.e q) := by
    conv_lhs => rw [he,B_mul]
    conv_rhs => rw [he,B_mul,D.B_comm (D.e q), B_mul]
    ring
  rcases (D.roots _ _ hu (D.rt_e q)).2.2 hc with h | h
  · exact hne h
  · rw [h,ht_neg,ht_e] at hp; omega

end Data
end WJS
