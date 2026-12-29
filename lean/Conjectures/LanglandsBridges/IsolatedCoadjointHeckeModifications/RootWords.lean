import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Adapted from rtchou67's WhittakerJetSphericalStratum, Apache-2.0,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c336ed267e9c13f3ab0fc7085cb8d9ea80d6b754/lean/Conjectures/LanglandsBridges/WhittakerJetSphericalStratum
See repository LICENSE. Root and integral splitting lemmas have been
grouped and applied to the full flag problem, with either root sign. -/

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Roots -/
section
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
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Brackets -/
section
noncomputable section
open scoped Classical

namespace WJS.Data

variable (D : Data)

def cor (u : D.V) (q : D.H) : ℤ := u q * D.B (D.e q) (D.e q) / D.B u u

def br (i j l : D.J) : ℤ :=
  let u := D.root i
  let v := D.root j
  match i, j with
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inl q, Sum.inr _ => if l = j then D.w v q else 0
  | Sum.inr _, Sum.inl q => if l = i then -(D.w u q) else 0
  | Sum.inr _, Sum.inr _ =>
      if v = -u then
        match l with
        | Sum.inl q => D.cor u q
        | Sum.inr _ => 0
      else if D.root l = u + v then D.N u v else 0

def Jacobi : Prop := ∀ i j l s : D.J, ∑ b : D.J,
  (D.br i j b * D.br b l s + D.br j l b * D.br b i s + D.br l i b * D.br b j s) = 0

lemma br_ht (i j l : D.J) (h : D.br i j l ≠ 0) :
    D.root l = D.root i + D.root j := by
  rcases i with i|i <;> rcases j with j|j
  · exact False.elim (h rfl)
  · by_cases he : l = .inr j
    · simp [he]
    · exact False.elim (h (by simp [br,he]))
  · by_cases he : l = .inr i
    · simp [he]
    · exact False.elim (h (by simp [br,he]))
  · by_cases hn : D.root (.inr j) = -D.root (.inr i)
    · cases l with
      | inl q => simp [hn]
      | inr t => exact False.elim (h (by simp [br, hn]))
    by_contra he
    exact h (by simp [br,hn,he])

lemma br_h (q : D.H) (j l : D.J) :
    D.br (.inl q) j l = if l = j then D.w (D.root j) q else 0 := by
  cases j <;> simp [br]
lemma br_h' (q : D.H) (j l : D.J) :
    D.br j (.inl q) l = if l = j then -D.w (D.root j) q else 0 := by
  cases j <;> simp [br]
lemma br_opp {i j : D.T} (he : D.root (.inr j) = -D.root (.inr i)) (q : D.H) :
    D.br (.inr i) (.inr j) (.inl q) = D.cor (D.root (.inr i)) q := by simp [br, he]
lemma cor_e (q i : D.H) : D.cor (D.e q) i = if q = i then 1 else 0 := by
  have hn := (D.rt_pos (D.rt_e q)).ne'
  unfold cor
  by_cases h : q = i
  · subst i
    rw [show D.e q q = 1 by simp [e,unitVec],one_mul,Int.ediv_self hn,ite_eq_left rfl]
  · rw [show D.e q i = 0 by simp [e,unitVec,h],zero_mul,Int.zero_ediv,ite_eq_right h]

lemma cor_neg_e (q i : D.H) : D.cor (-D.e q) i = if q = i then -1 else 0 := by
  have he : D.B (-D.e q) (-D.e q) = D.B (D.e q) (D.e q) := by
    simp [B,form]
  unfold cor
  rw [he,Pi.neg_apply]
  by_cases h : q = i
  · subst i
    rw [show D.e q q = 1 by simp [e, unitVec],neg_mul,one_mul,ite_eq_left rfl]
    exact Int.ediv_eq_of_eq_mul_left (D.rt_pos (D.rt_e q)).ne' (by ring)
  · rw [show D.e q i = 0 by simp [e,unitVec,h],neg_zero,zero_mul,Int.zero_ediv,ite_eq_right h]

abbrev Mat (R : Type) := Matrix D.J D.J R

variable {R : Type} [CommRing R]

def ad (R : Type) [CommRing R] (i : D.J) : D.Mat R :=
  Matrix.of fun s j => (D.br i j s : R)

def Pres (g : D.Mat R) := ∀ j : D.J, g * D.ad R j = (∑ b, g b j • D.ad R b) * g

@[simp] lemma ad_apply (i j l : D.J) : D.ad R i l j = (D.br i j l : R) := rfl

lemma pres_one : D.Pres (1 : D.Mat R) := by
  intro j
  simp [Matrix.one_apply, ite_smul]

lemma pres_mul {g h : D.Mat R} (hg : D.Pres g) (hh : D.Pres h) : D.Pres (g*h) := by
  intro j
  unfold Pres at hg
  rw [mul_assoc,hh,← mul_assoc]
  simp only [Finset.mul_sum, Matrix.mul_smul, hg, ← mul_assoc, Finset.sum_mul,
    smul_mul_assoc, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm (h q j)]

lemma pres_h {g : D.Mat R} (hg : D.Pres g) (q : D.H) (j s : D.J) :
    (D.w (D.root j) q : R) * g s j =
      ∑ b, g b (.inl q) * ∑ t, (D.br b t s : R) * g t j := by
  have he := congrArg (fun M : D.Mat R => M s j) (hg (.inl q))
  simp only [Finset.sum_mul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,ad_apply,br_h,apply_ite (Int.cast (R := R)),Int.cast_zero,mul_ite,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  rw [mul_comm]
  rw [Finset.sum_comm] at he
  simpa only [Finset.mul_sum,mul_assoc] using he

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Lengths -/
section
noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data)

lemma B_sub_self (u v : D.V) : D.B (u-v) (u-v) = D.B u u - 2 * D.B u v + D.B v v := by
  rw [B_sub,B_comm D u,B_sub,B_comm D v (u-v),B_sub,B_comm D v u]
  ring

lemma B_sq (m : ℤ) (u : D.V) : D.B (m • u) (m • u) = m^2 * D.B u u := by
  rw [B_mul,B_comm D u,B_mul]
  ring

lemma B_neg (u : D.V) : D.B (-u) (-u) = D.B u u := by simp [B,form]

lemma cs (u v : D.V) (hv : 0 < D.B v v) : D.B u v ^ 2 ≤ D.B u u * D.B v v := by
  apply le_of_mul_le_mul_left _ hv
  let z := D.B v v • u - D.B u v • v
  have hz : 0 ≤ D.B z z := by
    by_cases h : z = 0
    · simp [h,B,form]
    · exact (D.pos _ h).le
  dsimp only [z] at hz
  rw [B_sub_self,B_sq,B_sq,B_mul,D.B_comm u (D.B u v • v),B_mul,D.B_comm v u] at hz
  linarith

lemma pair_bound {u v : D.V} (hu : D.Rt u) (hv : D.Rt v) :
    -3 ≤ D.pair u v ∧ D.pair u v ≤ 3 := by
  have hp := D.rt_pos hu
  have hq := D.rt_pos hv
  have a := D.pair_eq hu hv
  have b := D.pair_eq hv hu
  rw [D.B_comm v u] at b
  rcases (D.cs u v hq).eq_or_lt with h|h
  · rcases (D.roots _ _ hu hv).2.2 h with rfl|rfl
    · have hc : D.pair u u = 2 := mul_right_cancel₀ hp.ne' a
      omega
    · have hc : D.B (-v) v = -D.B v v := by simp [B,form]
      rw [hc] at a
      have he : D.pair (-v) v = -2 := mul_right_cancel₀ hq.ne' (by rw [a];ring)
      omega
  have hlt : D.pair u v * D.pair v u < 4 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hq hp).le
    calc
      _ = (D.pair u v * D.B v v) * (D.pair v u * D.B u u) := by ring
      _ = 4 * D.B u v ^ 2 := by rw [a,b]; ring
      _ < _ := by rw [mul_comm (D.B v v)]; linarith
  rcases lt_trichotomy (D.pair v u) 0 with hn|hz|hp'
  · have hh : D.pair u v < 0 :=
      neg_of_mul_neg_left (by rw [a,← b];exact mul_neg_of_neg_of_pos hn hp) hq.le
    have he := mul_le_mul_of_nonpos_left (show D.pair v u ≤ -1 by omega) hh.le
    omega
  · rw [hz,zero_mul] at b
    have := (mul_eq_zero.mp (a.trans b.symm)).resolve_right hq.ne'
    omega
  · have hh : 0 < D.pair u v :=
      pos_of_mul_pos_left (by rw [a,← b];exact mul_pos hp' hp) hq.le
    have he := mul_le_mul_of_nonneg_left (show 1 ≤ D.pair v u by omega) hh.le
    omega

lemma refl_length (i : D.H) (u : D.V) : D.B (D.refl i u) (D.refl i u) = D.B u u := by
  rw [refl,B_sub_self,B_sq,D.B_comm u (D.w u i • D.e i),B_mul,D.B_comm (D.e i)]
  linear_combination D.w u i * D.w_eq u i

lemma cor_dvd_pos {u : D.V} (hu : D.Rt u) (hp : 0 < D.ht u) (q : D.H) :
    D.B u u ∣ u q * D.B (D.e q) (D.e q) := by
  obtain ⟨i,hi⟩ := D.refl_descend hu hp
  by_cases he : u = D.e i
  · subst u
    by_cases h : i = q
    · subst q; exact dvd_mul_left _ _
    · simp [e,unitVec,h]
  have hpos := D.refl_positive i hu hp he
  have ha := cor_dvd_pos (D.rt_refl i hu) hpos q
  rw [D.refl_length] at ha
  have hb : D.B u u ∣ (D.w u i • D.e i) q * D.B (D.e q) (D.e q) := by
    by_cases h : i = q
    · subst q
      rw [Pi.smul_apply,smul_eq_mul,show D.e i i = 1 by simp [e,unitVec],mul_one,
        D.w_eq,D.B_comm u (D.e i)]
      exact (D.roots _ _ (D.rt_e i) hu).1
    · simp [e,unitVec,h]
  have hc := dvd_add ha hb
  rwa [refl,Pi.sub_apply,← add_mul,sub_add_cancel] at hc
termination_by (D.ht u).toNat
decreasing_by omega

lemma cor_eq {u : D.V} (hu : D.Rt u) (q : D.H) :
    D.cor u q * D.B u u = u q * D.B (D.e q) (D.e q) := by
  apply Int.ediv_mul_cancel
  rcases lt_or_gt_of_ne (D.ht_ne hu) with hn|hp
  · simpa [B_neg] using D.cor_dvd_pos (D.rt_neg hu) (by rw [ht_neg];omega) q
  · exact D.cor_dvd_pos hu hp q

lemma cor_neg {u : D.V} (hu : D.Rt u) (q : D.H) : D.cor (-u) q = -D.cor u q := by
  apply mul_right_cancel₀ (D.rt_pos hu).ne'
  conv_lhs => rhs; rw [← D.B_neg u]
  rw [D.cor_eq (D.rt_neg hu),neg_mul,D.cor_eq hu,Pi.neg_apply,neg_mul]

lemma cor_w {u : D.V} (hu : D.Rt u) : ∑ q, D.cor u q * D.w u q = 2 := by
  apply mul_right_cancel₀ (D.rt_pos hu).ne'
  rw [Finset.sum_mul]
  conv_rhs => rw [D.B_sum' u u,Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_right_comm,D.cor_eq hu,mul_assoc,mul_comm (D.B _ _),D.w_eq,mul_left_comm]

lemma br_skew (i j l : D.J) : D.br i j l = -D.br j i l := by
  rcases i with i|i <;> rcases j with j|j
  · simp [br]
  · simp [br]; split <;> simp
  · simp [br]; split <;> simp
  · by_cases he : D.root (.inr j) = -D.root (.inr i)
    · have he' : D.root (.inr i) = -D.root (.inr j) := by rw [he,neg_neg]
      unfold br
      dsimp only
      rw [ite_eq_left he,ite_eq_left he']
      cases l with
      | inl q => simp [he,D.cor_neg (D.rt_root i)]
      | inr k => simp
    have he' : D.root (.inr i) ≠ -D.root (.inr j) := fun h => he (by rw [h,neg_neg])
    unfold br
    dsimp only
    rw [ite_eq_right he,ite_eq_right he',add_comm (D.root (.inr j))]
    split
    · rename_i h
      have hr : D.Rt (D.root (.inr i) + D.root (.inr j)) := by
        rw [← h]
        cases l with
        | inr k => exact D.rt_root k
        | inl q =>
          rw [root_cart] at h
          exact False.elim (he' (eq_neg_of_add_eq_zero_left h.symm))
      exact (D.normN _ _ (D.rt_root i) (D.rt_root j) hr).1
    · simp

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Strings -/
section
noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data)

def E (i : D.T) : D.Mat ℤ := Matrix.of fun s j => D.br (.inr i) j s

@[simp] lemma E_apply (i : D.T) (s j : D.J) : D.E i s j = D.br (.inr i) j s := rfl

lemma root_or_zero (j : D.J) : D.Rt (D.root j) ∨ D.root j = 0 := by
  cases j with
  | inl i => exact Or.inr rfl
  | inr i => exact Or.inl (D.rt_root i)

lemma pair_wt {u v : D.V} (hu : D.Rt u) (hv : D.Rt v ∨ v = 0) :
    (D.pair v u * D.B u u = 2 * D.B v u) ∧ -3 ≤ D.pair v u ∧ D.pair v u ≤ 3 := by
  rcases hv with hv|rfl
  · exact ⟨D.pair_eq hv hu, D.pair_bound hv hu⟩
  · simp [pair,B,form]

lemma jump {u v t : D.V} (hu : D.Rt u) (hv : D.Rt v ∨ v = 0)
    (ht : D.Rt t ∨ t = 0) (he : t = u + v) :
    D.pair t u = D.pair v u + 2 := by
  apply mul_right_cancel₀ (D.rt_pos hu).ne'
  rw [(D.pair_wt hu ht).1,add_mul,(D.pair_wt hu hv).1,he,B_add]
  ring

lemma jump_br {i : D.T} {s j : D.J} (h : D.br (.inr i) j s ≠ 0) :
    D.pair (D.root s) (D.root (.inr i)) = D.pair (D.root j) (D.root (.inr i)) + 2 :=
  D.jump (D.rt_root i) (D.root_or_zero j) (D.root_or_zero s) (D.br_ht _ _ _ h)

lemma jump_bounds (i : D.T) (s : D.J) :
    -3 ≤ D.pair (D.root s) (D.root (.inr i)) ∧ D.pair (D.root s) (D.root (.inr i)) ≤ 3 :=
  (D.pair_wt (D.rt_root i) (D.root_or_zero s)).2

lemma rt_of_jump {i : D.T} {s : D.J}
    (h : D.pair (D.root s) (D.root (.inr i)) ≠ 0) : D.Rt (D.root s) :=
  (D.root_or_zero s).resolve_right fun he => h (by rw [he];simp [pair,B,form])

lemma E_pow {i : D.T} {n : ℕ} {j s : D.J} (h : (D.E i ^ n) s j ≠ 0) :
    D.root s = D.root j + n • D.root (.inr i) ∧
    D.pair (D.root s) (D.root (.inr i)) = D.pair (D.root j) (D.root (.inr i)) + 2 * n := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero,Matrix.one_apply] at h
    have he : s = j := by by_contra he; exact h (ite_eq_right he)
    simp [he]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply] at h
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h₁ := left_ne_zero_of_mul hb
    rw [E_apply] at h₁
    obtain ⟨he,hp⟩ := ih (right_ne_zero_of_mul hb)
    constructor
    · rw [D.br_ht _ _ _ h₁,he,succ_nsmul]
      abel
    · rw [D.jump_br h₁,hp]; omega

lemma E_four (i : D.T) : D.E i ^ 4 = 0 := by
  ext s j
  by_contra he
  have hs := D.jump_bounds i s
  have hj := D.jump_bounds i j
  have h := (D.E_pow (i := i) (n := 4) (s := s) (j := j) he).2
  omega

def back (u v : D.V) := ((Finset.range 3).filter (fun d => D.Rt (v - (d+1) • u))).card

lemma back_add {u v : D.V} (hu : D.Rt u) (hv : D.Rt v) (hw : D.Rt (u+v)) :
    D.back u (u+v) = D.back u v + 1 := by
  have hn : ¬D.Rt (v - (3:ℕ) • u) := by
    intro h
    have hm := D.jump hu (Or.inl hv) (Or.inl hw) rfl
    have ht := D.pair_bound hw hu
    have hb := D.pair_bound h hu
    have he : D.pair (v - (3:ℕ) • u) u = D.pair v u - 6 := by
      apply mul_right_cancel₀ (D.rt_pos hu).ne'
      rw [D.pair_eq h hu,sub_mul,D.pair_eq hv hu,D.B_sub,← natCast_zsmul u 3,D.B_mul]
      ring
    omega
  have h₁ : u + v - (1:ℕ) • u = v := by rw [one_smul];abel
  have h₂ : u + v - (2:ℕ) • u = v - (1:ℕ) • u := by rw [two_smul,one_smul];abel
  have h₃ : u + v - (3:ℕ) • u = v - (2:ℕ) • u := by rw [show (3:ℕ) = 2+1 by rfl,succ_nsmul];abel
  simp only [back,Finset.card_filter,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceAdd,h₁,h₂,h₃,ite_eq_left hv,ite_eq_right hn]
  omega

lemma abs_br {i : D.T} {j s : D.J} (hj : D.Rt (D.root j)) (hs : D.Rt (D.root s))
    (h : D.br (.inr i) j s ≠ 0) : (D.br (.inr i) j s).natAbs =
      1 + D.back (D.root (.inr i)) (D.root j) := by
  have he := D.br_ht _ _ _ h
  have hne : D.root j ≠ -D.root (.inr i) := by
    intro hn
    apply D.rt_ne hs
    rw [he,hn,add_neg_cancel]
  cases j with
  | inl p => exact False.elim (D.rt_ne hj rfl)
  | inr j =>
    unfold br
    dsimp only
    rw [ite_eq_right hne,ite_eq_left he]
    exact (D.normN _ _ (D.rt_root i) hj (he ▸ hs)).2

lemma E_opp_sq (i : D.T) (j : D.T) (he : D.root (.inr j) = -D.root (.inr i)) (s : D.J) :
    (D.E i ^ 2) s (.inr j) = if s = .inr i then -2 else 0 := by
  rw [pow_two,Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [E_apply,br,he,ite_eq_left, mul_zero,Finset.sum_const_zero,add_zero]
  by_cases h : s = .inr i
  · simp only [ite_eq_left h,neg_mul,Finset.sum_neg_distrib]
    rw [← D.cor_w (D.rt_root i)]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun p _ => mul_comm _ _)
  · simp [h]

lemma E_sq_dvd (i : D.T) (j s : D.J) : (Nat.factorial 2 : ℤ) ∣ (D.E i ^ 2) s j := by
  by_cases hj : D.root j = -D.root (.inr i)
  · rcases j with j|j
    · exact False.elim (D.rt_ne (D.rt_neg (D.rt_root i)) hj.symm)
    rw [D.E_opp_sq i j hj]
    split <;> decide
  rw [pow_two,Matrix.mul_apply]
  refine Finset.dvd_sum fun t _ => ?_
  rw [E_apply,E_apply]
  by_cases hs : D.br (.inr i) t s = 0
  · rw [hs,zero_mul]; exact dvd_zero _
  by_cases ht : D.br (.inr i) j t = 0
  · rw [ht,mul_zero]; exact dvd_zero _
  have h₁ := D.jump_br hs
  have h₂ := D.jump_br ht
  have h₃ := D.jump_bounds i s
  have h₄ := D.jump_bounds i j
  have rj := D.rt_of_jump (i := i) (s := j) (by omega)
  have rs := D.rt_of_jump (i := i) (s := s) (by omega)
  have rt := (D.root_or_zero t).resolve_right fun h =>
    hj (eq_neg_of_add_eq_zero_right ((D.br_ht _ _ _ ht).symm.trans h))
  have ha := D.back_add (D.rt_root i) rj ((D.br_ht _ _ _ ht) ▸ rt)
  rw [← D.br_ht _ _ _ ht] at ha
  rw [Int.natCast_dvd, Int.natAbs_mul,D.abs_br rt rs hs,D.abs_br rj rt ht,ha]
  have hc := Nat.factorial_dvd_ascFactorial (1 + D.back (D.root (.inr i)) (D.root j)) 2
  simpa [Nat.ascFactorial_succ,add_assoc] using hc

lemma E_cube_dvd (i : D.T) (j s : D.J) : (Nat.factorial 3 : ℤ) ∣ (D.E i ^ 3) s j := by
  rw [show (3:ℕ) = 2 + 1 by rfl,pow_succ',Matrix.mul_apply]
  refine Finset.dvd_sum fun b _ => ?_
  rw [pow_two,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.dvd_sum fun t _ => ?_
  rw [E_apply,E_apply,E_apply]
  by_cases hs : D.br (.inr i) b s = 0
  · rw [hs,zero_mul]; exact dvd_zero _
  by_cases hb : D.br (.inr i) t b = 0
  · rw [hb,zero_mul,mul_zero]; exact dvd_zero _
  by_cases ht : D.br (.inr i) j t = 0
  · rw [ht,mul_zero,mul_zero]; exact dvd_zero _
  have h₁ := D.jump_br hs
  have h₂ := D.jump_br ht
  have h₃ := D.jump_br hb
  have h₄ := D.jump_bounds i s
  have h₅ := D.jump_bounds i j
  have rj := D.rt_of_jump (i := i) (s := j) (by omega)
  have rs := D.rt_of_jump (i := i) (s := s) (by omega)
  have rb := D.rt_of_jump (i := i) (s := b) (by omega)
  have rt := D.rt_of_jump (i := i) (s := t) (by omega)
  have ha := D.back_add (D.rt_root i) rj ((D.br_ht _ _ _ ht) ▸ rt)
  have hd := D.back_add (D.rt_root i) rt ((D.br_ht _ _ _ hb) ▸ rb)
  rw [← D.br_ht _ _ _ ht] at ha
  rw [← D.br_ht _ _ _ hb] at hd
  rw [Int.natCast_dvd, Int.natAbs_mul,Int.natAbs_mul,D.abs_br rb rs hs,D.abs_br rt rb hb,
    D.abs_br rj rt ht,hd,ha]
  have hc := Nat.factorial_dvd_ascFactorial (1 + D.back (D.root (.inr i)) (D.root j)) 3
  simpa [Nat.ascFactorial_succ,add_assoc] using hc

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Convolution -/
section
/-! A telescoping form of the product rule for finite matrix exponentials. -/
noncomputable section
open scoped Classical
namespace WJS.Data

variable {D : Data} {R : Type} [CommRing R]

def conv (f g : ℕ → D.Mat R) (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i * g (n-i)

lemma conv_diff (f g : ℕ → D.Mat R) (a b : D.Mat R)
    (hf : ∀ n : ℕ, (n+1) • f (n+1) = a * f n - f n * b)
    (hg : ∀ n : ℕ, (n+1) • g (n+1) = b * g n) (n : ℕ) :
    (n+1) • conv f g (n+1) = a * conv f g n := by
  unfold conv
  rw [Finset.smul_sum]
  calc
    _ = ∑ i ∈ Finset.range (n+1+1), ((i • f i) * g (n+1-i) + f i * ((n+1-i) • g (n+1-i))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.mp hi
      rw [smul_mul_assoc,mul_smul_comm,← add_smul,show i+(n+1-i) = n+1 by omega]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_range_succ', Finset.sum_range_succ
        (fun i => f i * ((n+1-i) • g (n+1-i)))]
      simp only [zero_smul,zero_mul,mul_zero,Nat.sub_self,add_zero,← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.mp hi
      rw [Nat.add_sub_add_right,show n+1-i = (n-i)+1 by omega,hf,hg,sub_mul,mul_assoc (f i),
        sub_add_cancel, mul_assoc]

lemma conv_prod (f g : ℕ → D.Mat R)
    (hf : ∀ n, 4 ≤ n → f n = 0) (hg : ∀ n, 4 ≤ n → g n = 0) :
    (∑ i ∈ Finset.range 4, f i) * (∑ i ∈ Finset.range 4, g i) =
      ∑ i ∈ Finset.range 7, conv f g i := by
  simp only [mul_add,add_mul,conv,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceSub,zero_add,add_zero,hf 4 (by decide),hf 5 (by decide),
    hf 6 (by decide),hg 4 (by decide),hg 5 (by decide),hg 6 (by decide),zero_mul,mul_zero]
  abel

variable [IsDomain R] [CharZero R]

lemma cancel_nat {n : ℕ} (hn : n ≠ 0) {x y : D.Mat R} (h : n • x = n • y) : x = y := by
  ext i j
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : R) ≠ 0)
  have he := congrArg (fun m : D.Mat R => m i j) h
  simpa only [Matrix.smul_apply,nsmul_eq_mul] using he

lemma combine (f g y : ℕ → D.Mat R) (a b : D.Mat R)
    (hf : ∀ n : ℕ, (n+1) • f (n+1) = a * f n - f n * b)
    (hg : ∀ n : ℕ, (n+1) • g (n+1) = b * g n)
    (hy : ∀ n : ℕ, (n+1) • y (n+1) = a * y n)
    (h0 : f 0 * g 0 = y 0)
    (hf' : ∀ n, 4 ≤ n → f n = 0) (hg' : ∀ n, 4 ≤ n → g n = 0)
    (hy' : ∀ n, 4 ≤ n → y n = 0) :
    (∑ i ∈ Finset.range 4, f i) * (∑ i ∈ Finset.range 4, g i) =
      ∑ i ∈ Finset.range 4, y i := by
  have hc (n : ℕ) : conv f g n = y n := by
    induction n with
    | zero => simpa [conv] using h0
    | succ n ih =>
      apply cancel_nat (Nat.succ_ne_zero n)
      rw [conv_diff f g a b hf hg,ih,hy]
  rw [conv_prod f g hf' hg']
  simp only [hc]
  symm
  apply Finset.sum_subset (Finset.range_mono (show 4 ≤ 7 by decide))
  exact fun i _ hi => hy' i (by simp at hi;exact hi)

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Exponential -/
section
noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R : Type} [CommRing R]

def term (i : D.T) (t : R) (n : ℕ) : D.Mat R :=
  Matrix.of fun s j => (((D.E i ^ n) s j / (Nat.factorial n : ℤ) : ℤ) : R) * t ^ n

def x (i : D.T) (t : R) : D.Mat R := ∑ n ∈ Finset.range 4, D.term i t n

lemma x_apply (i : D.T) (t : R) (s j : D.J) :
    D.x i t s j = ∑ n ∈ Finset.range 4,
      (((D.E i ^ n) s j / (Nat.factorial n : ℤ) : ℤ) : R) * t ^ n := by
  rw [x, Matrix.sum_apply]
  rfl

@[simp] lemma term_zero (i : D.T) (t : R) : D.term i t 0 = 1 := by
  ext s j
  simp [term,Matrix.one_apply]
@[simp] lemma term_one (i : D.T) (t : R) : D.term i t 1 = t • D.ad R (.inr i) := by
  ext s j
  simp [term,mul_comm]
lemma term_high (i : D.T) (t : R) (n : ℕ) (hn : 4 ≤ n) : D.term i t n = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  ext s j
  simp [term,pow_add,E_four]
@[simp] lemma x_zero (i : D.T) : D.x i (0 : R) = 1 := by
  rw [x,Finset.sum_eq_single 0,term_zero]
  · intro n _ hn
    ext s j
    simp [term,zero_pow hn]
  · simp

lemma term_fact (i : D.T) (t : R) (n : ℕ) :
    n.factorial • D.term i t n = (t • D.ad R (.inr i)) ^ n := by
  have he : D.ad R (.inr i) = (D.E i).map (Int.castRingHom R) := rfl
  rw [smul_pow,he,← Matrix.map_pow]
  ext s j
  have hd : (n.factorial : ℤ) ∣ (D.E i ^ n) s j := by
    by_cases h : 4 ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      simp [pow_add,E_four]
    have h' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases h' with rfl|rfl|rfl|rfl
    · simp
    · simp
    · exact D.E_sq_dvd i j s
    · exact D.E_cube_dvd i j s
  simp only [term,Matrix.smul_apply,Matrix.of_apply,nsmul_eq_mul,smul_eq_mul,
    Matrix.map_apply,Int.coe_castRingHom]
  have hc := congrArg (Int.cast (R := R)) (Int.ediv_mul_cancel hd)
  rw [Int.cast_mul,Int.cast_natCast] at hc
  rw [← mul_assoc,mul_comm (n.factorial : R),hc,mul_comm]

lemma ad_comm (law : D.Jacobi) (i j : D.J) :
    D.ad R i * D.ad R j - D.ad R j * D.ad R i =
      ∑ b, (D.br i j b : R) • D.ad R b := by
  ext s l
  simp only [Matrix.sub_apply,Matrix.mul_apply,ad_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,← Int.cast_mul,← Int.cast_sum,← Int.cast_sub]
  apply congrArg (Int.cast (R := R))
  have h := law i j l s
  rw [← Finset.sum_sub_distrib,← sub_eq_zero,← Finset.sum_sub_distrib]
  rw [← neg_zero,← h,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [D.br_skew b i s,D.br_skew b j s,D.br_skew l i b]
  ring

def colAd (g : D.Mat R) (j : D.J) : D.Mat R := ∑ b, g b j • D.ad R b

lemma colAd_mul (law : D.Jacobi) (i : D.J) (t : R) (g : D.Mat R) (j : D.J) :
    D.colAd ((t • D.ad R i) * g) j =
    (t • D.ad R i) * D.colAd g j - D.colAd g j * (t • D.ad R i) := by
  have he (b : D.J) : (t • D.ad R i) * (g b j • D.ad R b) -
      (g b j • D.ad R b) * (t • D.ad R i) =
      ∑ k, ((t * (D.br i b k : R)) * g b j) • D.ad R k := by
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm (g b j),
      ← smul_sub,← smul_sub,D.ad_comm law]
    simp only [Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc,mul_comm (g b j)]
  unfold colAd
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [he,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,ad_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

lemma colAd_nsmul (m : ℕ) (g : D.Mat R) (j : D.J) :
    D.colAd (m • g) j = m • D.colAd g j := by
  simp only [colAd,Matrix.smul_apply,Finset.smul_sum,smul_assoc]

variable [IsDomain R] [CharZero R]
lemma term_left (i : D.T) (t : R) (n : ℕ) :
    (n+1) • D.term i t (n+1) = (t • D.ad R (.inr i)) * D.term i t n := by
  apply cancel_nat (Nat.factorial_ne_zero n)
  rw [← mul_nsmul,← Nat.factorial_succ,D.term_fact,← mul_smul_comm,D.term_fact,pow_succ']

lemma term_right (i : D.T) (t : R) (n : ℕ) :
    (n+1) • D.term i t (n+1) = D.term i t n * (t • D.ad R (.inr i)) := by
  apply cancel_nat (Nat.factorial_ne_zero n)
  rw [← mul_nsmul,← Nat.factorial_succ,D.term_fact,← smul_mul_assoc,D.term_fact,pow_succ]

lemma x_pres (law : D.Jacobi) (i : D.T) (t : R) : D.Pres (D.x i t) := by
  intro j
  have h := combine (fun n => D.colAd (D.term i t n) j) (D.term i t)
    (fun n => D.term i t n * D.ad R j) (t • D.ad R (.inr i)) (t • D.ad R (.inr i))
    (fun n => by rw [← colAd_nsmul,D.term_left,colAd_mul _ law]) (D.term_left i t)
    (fun n => by rw [← smul_mul_assoc,D.term_left,mul_assoc])
    (by simp [colAd,Matrix.one_apply,ite_smul])
    (fun n hn => by simp [D.term_high i t n hn,colAd]) (D.term_high i t)
    (fun n hn => by rw [D.term_high i t n hn,zero_mul])
  rw [x, Finset.sum_mul,h.symm]
  congr 1
  simp only [colAd, Matrix.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

lemma x_inv (i : D.T) (t : R) : D.x i (-t) * D.x i t = 1 := by
  let y := fun n : ℕ => if n = 0 then (1 : D.Mat R) else 0
  have h := combine (D.term i (-t)) (D.term i t) y 0 (t • D.ad R (.inr i))
    (fun n => by rw [D.term_right,neg_smul,mul_neg,zero_mul,zero_sub]) (D.term_left i t)
    (fun n => by simp [y]) (by simp [y]) (D.term_high _ _) (D.term_high _ _)
    (fun n hn => ite_eq_right (by omega))
  simpa [x,y] using h

lemma x_inv' (i : D.T) (t : R) : D.x i t * D.x i (-t) = 1 := by
  simpa only [neg_neg] using D.x_inv i (-t)

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Lower -/
section
/-!
The lower unipotent group is recognized by its Cartan columns.
We work over an integral lift so distinct weights remain distinct.
-/

noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R : Type} [CommRing R]

structure Lower (g : D.Mat R) : Prop where
  pres : D.Pres g
  diag : ∀ i, g i i = 1
  cart : ∀ q b, 0 ≤ D.ht (D.root b) → g b (.inl q) = if b = .inl q then 1 else 0

lemma lower_one : D.Lower (1 : D.Mat R) :=
  ⟨D.pres_one,fun i => by simp,fun q b _ => Matrix.one_apply⟩

variable {D} {g f : D.Mat R}

lemma Lower.hEq (hg : D.Lower g) (q : D.H) (j s : D.J) :
    ((D.w (D.root j) q - D.w (D.root s) q : ℤ) : R) * g s j =
      ∑ b ∈ Finset.univ.filter (fun b => D.ht (D.root b) < 0),
        g b (.inl q) * ∑ t, (D.br b t s : R) * g t j := by
  rw [Int.cast_sub,sub_mul,D.pres_h hg.pres]
  let F := fun b => g b (.inl q) * ∑ t, (D.br b t s : R) * g t j
  have hi : (∑ b ∈ Finset.univ.filter (fun b => ¬ D.ht (D.root b) < 0), F b) =
      (D.w (D.root s) q : R) * g s j := by
    rw [Finset.sum_eq_single (.inl q)]
    · simp only [F,hg.diag,one_mul,D.br_h,apply_ite (Int.cast (R := R)),Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    · intro b hb he
      have hp := le_of_not_gt (Finset.mem_filter.mp hb).2
      simp only [F,hg.cart _ _ hp,ite_eq_right he,zero_mul]
    · simp
  rw [← hi]
  exact sub_eq_of_eq_add ((Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun b => D.ht (D.root b) < 0) F).symm)

variable [IsDomain R] [CharZero R]

lemma Lower.step (hg : D.Lower g) {j s : D.J} (he : g s j ≠ 0) (hne : s ≠ j) :
    ∃ b t : D.J, D.ht (D.root b) < 0 ∧ D.root s = D.root b + D.root t ∧ g t j ≠ 0 := by
  have hw : D.root j ≠ D.root s := by
    intro hw
    cases j with
    | inl i =>
      exact he (by rw [hg.cart _ _ (by rw [← hw];simp), ite_eq_right hne])
    | inr i => exact hne (D.root_unique hw.symm)
  obtain ⟨q,hq⟩ := not_forall.mp (mt D.w_inj hw)
  have hsum := mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hq) :
    ((D.w (D.root j) q - D.w (D.root s) q : ℤ) : R) ≠ 0) he
  rw [hg.hEq] at hsum
  obtain ⟨b,hb,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  exact ⟨b,t,(Finset.mem_filter.mp hb).2,D.br_ht _ _ _
    (Int.cast_ne_zero.mp (left_ne_zero_of_mul ht)),right_ne_zero_of_mul ht⟩

lemma Lower.support (hg : D.Lower g) (l : D.H → ℤ) (hl : ∀ i, 0 ≤ D.deg l (D.e i))
    (s j : D.J) (hs : g s j ≠ 0) :
    s = j ∨ D.ht (D.root s) < D.ht (D.root j) ∧ D.deg l (D.root s) ≤ D.deg l (D.root j) := by
  let ok := fun t => t = j ∨ D.ht (D.root t) < D.ht (D.root j) ∧
    D.deg l (D.root t) ≤ D.deg l (D.root j)
  let F := Finset.univ.filter fun t => g t j ≠ 0 ∧ ¬ ok t
  by_contra h
  have hF : F.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,h⟩⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image F (fun t => D.ht (D.root t)) hF
  obtain ⟨hu₁,hu₂⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨b,t,hb,he,ht⟩ := hg.step hu₁ (fun he => hu₂ (Or.inl he))
  have hlt : D.ht (D.root u) < D.ht (D.root t) := by rw [he,ht_add]; omega
  have ht' : ok t := by
    by_contra hn
    exact hlt.not_ge (hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hn⟩))
  have hn : D.deg l (D.root b) ≤ 0 := by
    cases b with
    | inl i => simp
    | inr i =>
      have hi := D.deg_pos l hl (D.rt_neg (D.rt_root i)) (by rw [ht_neg];omega)
      rwa [deg_neg,neg_nonneg] at hi
  apply hu₂
  right
  have hle : D.deg l (D.root u) ≤ D.deg l (D.root t) := by rw [he,deg_add];omega
  rcases ht' with rfl|⟨ht₁,ht₂⟩
  · exact ⟨hlt,hle⟩
  · exact ⟨hlt.trans ht₁,hle.trans ht₂⟩

lemma Lower.tri (hg : D.Lower g) {s j : D.J} (he : g s j ≠ 0) :
    s = j ∨ D.ht (D.root s) < D.ht (D.root j) :=
  (hg.support 0 (by simp [deg]) s j he).imp_right And.left

lemma Lower.mul (hg : D.Lower g) (hf : D.Lower f) : D.Lower (g*f) := by
  refine ⟨D.pres_mul hg.pres hf.pres,?_,?_⟩
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hg.diag,hf.diag,one_mul]
    · intro j _ hji
      by_contra h
      exact lt_asymm ((hg.tri (left_ne_zero_of_mul h)).resolve_left (Ne.symm hji))
        ((hf.tri (right_ne_zero_of_mul h)).resolve_left hji)
    · simp
  · intro q b hb
    rw [Matrix.mul_apply,Finset.sum_eq_single (.inl q)]
    · rw [hf.diag,mul_one,hg.cart _ _ hb]
    · intro j _ hj
      by_contra h
      have hn := (hf.tri (right_ne_zero_of_mul h)).resolve_left hj
      rw [root_cart,ht_zero] at hn
      rcases hg.tri (left_ne_zero_of_mul h) with rfl|hb'
      · exact hn.not_ge hb
      · exact (hb'.trans hn).not_ge hb
    · simp

lemma Lower.simple (hg : D.Lower g) (q : D.H) {i j : D.T}
    (hi : D.root (.inr i) = D.e q) (hj : D.root (.inr j) = -D.e q) (p : D.H) :
    g (.inr j) (.inl p) + (D.w (D.e q) p : R) * g (.inl q) (.inr i) = 0 := by
  have h := hg.hEq p (.inr i) (.inl q)
  rw [root_cart,w_zero,sub_zero,hi,Finset.sum_eq_single (.inr j)] at h
  · rw [Finset.sum_eq_single (.inr i)] at h
    · rw [D.br_opp (show D.root (.inr i) = -D.root (.inr j) by rw [hi,hj,neg_neg]),
        hj,D.cor_neg_e,ite_eq_left rfl,Int.cast_neg,Int.cast_one,hg.diag,mul_one,mul_neg_one] at h
      rw [h,add_neg_cancel]
    · intro t _ ht
      by_cases hb : D.br (.inr j) t (.inl q) = 0
      · simp [hb]
      have he := D.br_ht _ _ _ hb
      rw [root_cart,hj] at he
      exact False.elim (ht (D.root_unique (by rw [hi]; exact (neg_add_eq_zero.mp he.symm).symm)))
    · simp
  · intro b hb hne
    have hneg := (Finset.mem_filter.mp hb).2
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra hbad
    have he := D.br_ht _ _ _ (Int.cast_ne_zero.mp (left_ne_zero_of_mul hbad))
    rw [root_cart] at he
    have he' := congrArg D.ht he
    rw [ht_zero,ht_add] at he'
    rcases hg.tri (right_ne_zero_of_mul hbad) with rfl|hlt
    · apply hne
      apply D.root_unique
      rw [hj]
      rw [hi] at he
      exact eq_neg_of_add_eq_zero_left he.symm
    · rw [hi,ht_e] at hlt
      omega
  · simp [hj]

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Flip -/
section
noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R : Type} [CommRing R]

structure Flip (q : D.H) (n : D.Mat R) : Prop where
  pres : D.Pres n
  cart : ∀ p s, n s (.inl p) = (if s = .inl p then 1 else 0)
    - (D.w (D.e q) p : R) * (if s = .inl q then 1 else 0)

variable {D} {q : D.H} {g n m : D.Mat R}

lemma Flip.prod_cart (hn : D.Flip q n) (f : D.Mat R) (p : D.H) (s : D.J) :
    (f * n) s (.inl p) = f s (.inl p) - (D.w (D.e q) p : R) * f s (.inl q) := by
  simp only [Matrix.mul_apply,hn.cart,mul_sub,Finset.sum_sub_distrib,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

variable [IsDomain R] [CharZero R]

lemma Flip.weight (hn : D.Flip q n) {s j : D.J} (he : n s j ≠ 0) :
    D.root j = D.refl q (D.root s) := by
  apply D.w_inj
  intro p
  rw [D.w_refl]
  apply (Int.cast_injective (α := R))
  rw [Int.cast_sub,Int.cast_mul]
  apply mul_right_cancel₀ he
  rw [D.pres_h hn.pres]
  simp only [hn.cart,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
    mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,D.br_h,
    apply_ite (Int.cast (R := R)),Int.cast_zero,Finset.sum_ite_eq]
  ring

lemma Flip.monomial (hn : D.Flip q n) (hmn : m * n = 1) (i : D.T) :
    ∃ j : D.T, D.root (.inr j) = D.refl q (D.root (.inr i)) ∧ n (.inr j) (.inr i) ≠ 0 ∧
      ∀ s, s ≠ .inr j → n s (.inr i) = 0 := by
  obtain ⟨j,hj⟩ := D.root_exists (D.rt_refl q (D.rt_root i))
  have hz : ∀ s, s ≠ .inr j → n s (.inr i) = 0 := by
    intro s hs
    by_contra h
    exact hs (D.root_unique (by rw [hj,hn.weight h,refl_refl]))
  refine ⟨j,hj,?_,hz⟩
  have ho := congrArg (fun a : D.Mat R => a (.inr i) (.inr i)) hmn
  change (m * n) (.inr i) (.inr i) = _ at ho
  rw [Matrix.mul_apply,Finset.sum_eq_single (.inr j)] at ho
  · intro h
    simp [h] at ho
  · exact fun s _ hs => mul_eq_zero_of_right _ (hz s hs)
  · simp

lemma Flip.cross (hn : D.Flip q n) (hm : D.Flip q m) (hnm : n * m = 1)
    (hg : D.Lower g)
    (hg' : ∀ i : D.T, D.root (.inr i) = -D.e q → ∀ p, g (.inr i) (.inl p) = 0) :
    D.Lower (n * g * m) := by
  have he (s : D.J) (hs : 0 ≤ D.ht (D.root s)) (p : D.H) :
      (n * g) s (.inl p) = n s (.inl p) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (.inl p)]
    · rw [hg.diag,mul_one]
    · intro b _ hb
      by_contra h
      have h₁ := hn.weight (left_ne_zero_of_mul h)
      have h₂ := (hg.tri (right_ne_zero_of_mul h)).resolve_left hb
      rw [root_cart,ht_zero] at h₂
      cases s with
      | inl l => rw [root_cart,refl_zero] at h₁; rw [h₁,ht_zero] at h₂; omega
      | inr l =>
        have hpos := lt_of_le_of_ne hs (Ne.symm (D.ht_ne (D.rt_root l)))
        by_cases hl : D.root (.inr l) = D.e q
        · rw [hl,refl_e] at h₁
          cases b with
          | inl i => simp at h₂
          | inr i => exact (right_ne_zero_of_mul h) (hg' i h₁ p)
        · rw [h₁] at h₂
          exact (D.refl_positive q (D.rt_root l) hpos hl).not_ge h₂.le
    · simp
  have hc (p : D.H) (s : D.J) (hs : 0 ≤ D.ht (D.root s)) :
      (n * g * m) s (.inl p) = if s = .inl p then 1 else 0 := by
    rw [hm.prod_cart,he s hs,he s hs,← hm.prod_cart,hnm,Matrix.one_apply]
  refine ⟨D.pres_mul (D.pres_mul hn.pres hg.pres) hm.pres,?_,hc⟩
  rintro (p|i)
  · rw [hc p (.inl p) (by simp),ite_eq_left rfl]
  obtain ⟨j,hj,_,hz⟩ := hm.monomial hnm i
  have ha : (n*g) (.inr i) (.inr j) = n (.inr i) (.inr j) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (.inr j)]
    · rw [hg.diag,mul_one]
    · intro b _ hb
      by_contra h
      exact hb (D.root_unique ((hn.weight (left_ne_zero_of_mul h)).trans hj.symm))
    · simp
  calc
    _ = (n*m) (.inr i) (.inr i) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = .inr j
      · rw [hb,ha]
      · rw [hz b hb,mul_zero,mul_zero]
    _ = 1 := by rw [hnm]; simp

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Step -/
section
noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R : Type} [CommRing R]

def sm (q : D.H) : D.T := (true, (D.unit q).choose)
def op (i : D.T) : D.T := (!i.1,i.2)

@[simp] lemma root_sm (q : D.H) : D.root (.inr (D.sm q)) = D.e q := (D.unit q).choose_spec
@[simp] lemma root_op (i : D.T) : D.root (.inr (D.op i)) = -D.root (.inr i) := by
  rcases i with ⟨b,i⟩
  cases b <;> simp [op]
@[simp] lemma op_op (i : D.T) : D.op (D.op i) = i := by simp [op]

lemma term_support {i : D.T} {t : R} {n : ℕ} {s j : D.J}
    (h : D.term i t n s j ≠ 0) : D.root s = D.root j + n • D.root (.inr i) := by
  apply (D.E_pow (i := i) (n := n) (s := s) (j := j) _).1
  intro he
  exact h (by simp [term,he])

lemma x_support {i : D.T} {t : R} {s j : D.J}
    (h : D.x i t s j ≠ (1 : D.Mat R) s j) :
    ∃ n : ℕ, 0 < n ∧ D.root s = D.root j + n • D.root (.inr i) := by
  by_contra hn
  apply h
  rw [x,Matrix.sum_apply,Finset.sum_eq_single 0,term_zero]
  · intro n _ he
    by_contra h'
    exact hn ⟨n,Nat.pos_of_ne_zero he,D.term_support h'⟩
  · simp

lemma x_diag (i : D.T) (t : R) (s : D.J) : D.x i t s s = 1 := by
  by_contra h
  obtain ⟨n,hn,he⟩ := D.x_support (s := s) (j := s) (i := i) (t := t) (by simpa using h)
  have h' := congrArg D.ht he
  rw [ht_add,ht_nmul] at h'
  have hh := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne' : (n : ℤ) ≠ 0) (D.ht_ne (D.rt_root i))
  omega

lemma E_self (i : D.T) (s : D.J) : D.E i s (.inr i) = 0 := by
  rw [E_apply]
  have h := D.br_skew (.inr i) (.inr i) s
  omega

lemma E_cart_sq (i : D.T) (q : D.H) (s : D.J) : (D.E i ^ 2) s (.inl q) = 0 := by
  rw [pow_two,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [D.E_apply i b,br_h']
  by_cases h : b = .inr i
  · rw [h,E_self,zero_mul]
  · rw [ite_eq_right h,mul_zero]

lemma E_opp_cube (i : D.T) (s : D.J) : (D.E i ^ 3) s (.inr (D.op i)) = 0 := by
  rw [show (3:ℕ) = 2 + 1 by rfl,pow_succ',Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [E_opp_sq _ _ _ (D.root_op i)]
  by_cases h : b = .inr i
  · rw [h,E_self,zero_mul]
  · rw [ite_eq_right h,mul_zero]

lemma x_3 (i : D.T) (t : R) (s j : D.J) :
    D.x i t s j = (if s = j then 1 else 0) + (D.E i s j : R) * t +
      (((D.E i ^ 2) s j / 2 : ℤ) : R) * t ^ 2 +
      (((D.E i ^ 3) s j / 6 : ℤ) : R) * t ^ 3 := by
  rw [x,Matrix.sum_apply]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,D.term_zero,D.term_one,
    Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,ad_apply]
  rw [mul_comm t]
  rfl

lemma x_cart (i : D.T) (t : R) (s : D.J) (p : D.H) :
    D.x i t s (.inl p) = (if s = .inl p then 1 else 0) -
      (if s = .inr i then (D.w (D.root (.inr i)) p : R) * t else 0) := by
  have he : (D.E i ^ 3) s (.inl p) = 0 := by
    rw [show (3:ℕ) = 2 + 1 by rfl,pow_succ',Matrix.mul_apply]
    simp only [D.E_cart_sq,mul_zero,Finset.sum_const_zero]
  rw [x_3,E_cart_sq,he,E_apply,br_h']
  by_cases h : s = .inr i <;> simp [h,sub_eq_add_neg]

lemma x_self (i : D.T) (t : R) (s : D.J) :
    D.x i t s (.inr i) = (if s = .inr i then 1 else 0) := by
  have he (n : ℕ) : (D.E i ^ (n+1)) s (.inr i) = 0 := by
    rw [pow_succ,Matrix.mul_apply]
    simp only [D.E_self,mul_zero,Finset.sum_const_zero]
  rw [x_3,E_self,he 1,he 2]
  simp

lemma x_opp (q : D.H) (i : D.T) (z : ℤ)
    (hc : ∀ p, D.cor (D.root (.inr i)) p = if q = p then z else 0) (t : R) (s : D.J) :
    D.x i t s (.inr (D.op i)) = (if s = .inr (D.op i) then 1 else 0) +
      (if s = .inl q then (z : R) * t else 0) - (if s = .inr i then t ^ 2 else 0) := by
  have he : D.E i s (.inr (D.op i)) = if s = .inl q then z else 0 := by
    cases s with
    | inl p => simp [br,hc,eq_comm]
    | inr b => simp [br]
  rw [x_3,E_opp_sq _ _ _ (D.root_op i),E_opp_cube,he]
  by_cases h : s = .inr i <;> by_cases h' : s = .inl q <;>
    simp [h,h',sub_eq_add_neg,show (-2:ℤ) / 2 = -1 by decide]

lemma mul_x_cart (f : D.Mat R) (i : D.T) (t : R) (s : D.J) (p : D.H) :
    (f * D.x i t) s (.inl p) =
    f s (.inl p) - f s (.inr i) * ((D.w (D.root (.inr i)) p : R) * t) := by
  simp only [Matrix.mul_apply,x_cart,mul_sub,Finset.sum_sub_distrib,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
lemma mul_x_self (f : D.Mat R) (i : D.T) (t : R) (s : D.J) :
    (f * D.x i t) s (.inr i) = f s (.inr i) := by
  simp only [Matrix.mul_apply,x_self,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
lemma mul_x_opp (f : D.Mat R) (q : D.H) (i : D.T) (z : ℤ)
    (hc : ∀ p, D.cor (D.root (.inr i)) p = if q = p then z else 0) (t : R) (s : D.J) :
    (f * D.x i t) s (.inr (D.op i)) = f s (.inr (D.op i)) +
      f s (.inl q) * ((z : R) * t) - f s (.inr i) * t ^ 2 := by
  simp only [Matrix.mul_apply,x_opp D q i z hc,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

variable [CharZero R] [IsDomain R]

lemma x_lower (law : D.Jacobi) (i : D.T) (h : D.ht (D.root (.inr i)) < 0) (t : R) :
    D.Lower (D.x i t) := by
  refine ⟨D.x_pres law i t,D.x_diag i t,?_⟩
  intro q b hb
  have hne : b ≠ .inr i := by rintro rfl; omega
  rw [x_cart,ite_eq_right hne,sub_zero]

lemma x_slide {q : D.H} {n m : D.Mat R} (hn : D.Flip q n) (hmn : m * n = 1)
    (i : D.T) (t : R) :
    ∃ j : D.T, D.root (.inr j) = D.refl q (D.root (.inr i)) ∧
      ∃ u : R, n * D.x i t = D.x j u * n := by
  obtain ⟨j,hj,_,hz⟩ := hn.monomial hmn i
  let c := n (.inr j) (.inr i)
  have he : n * (t • D.ad R (.inr i)) = (t*c) • D.ad R (.inr j) * n := by
    rw [mul_smul_comm, hn.pres,Finset.sum_eq_single (.inr j)]
    · rw [← smul_mul_assoc,smul_smul]
    · intro b _ hb; rw [hz b hb,zero_smul]
    · simp
  refine ⟨j,hj,t*c,?_⟩
  rw [x,x,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  apply cancel_nat (Nat.factorial_ne_zero d)
  rw [← mul_smul_comm,← smul_mul_assoc,term_fact,term_fact]
  exact SemiconjBy.pow_right he d

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Reflection -/
section
noncomputable section
open scoped Classical
namespace WJS.Data
variable (D : Data) {R : Type} [CommRing R] [IsDomain R] [CharZero R]

def dn (q : D.H) : D.T := D.op (D.sm q)

@[simp] lemma root_dn (q : D.H) : D.root (.inr (D.dn q)) = -D.e q := by simp [dn]

def rep (q : D.H) (t u : R) : D.Mat R :=
  D.x (D.dn q) t * D.x (D.sm q) (-u) * D.x (D.dn q) t

lemma dn_lower (law : D.Jacobi) (q : D.H) (t : R) : D.Lower (D.x (D.dn q) t) :=
  D.x_lower law _ (by simp) _

lemma rep_inv (q : D.H) (t u : R) : D.rep q t u * D.rep q (-t) (-u) = 1 := by
  unfold rep
  rw [neg_neg,← mul_assoc,← mul_assoc, mul_assoc _ (D.x (D.dn q) t),x_inv',mul_one,
    mul_assoc _ (D.x (D.sm q) (-u)),x_inv,mul_one,x_inv']

lemma rep_inv' (q : D.H) (t u : R) : D.rep q (-t) (-u) * D.rep q t u = 1 := by
  simpa only [neg_neg] using D.rep_inv q (-t) (-u)

omit [IsDomain R] [CharZero R] in
private lemma cart_formula (a b c d z t u : R) (h : t*u = 1) :
    a - c * (-z*t) - d * (z * (-u)) -
      (c + (b - c * (-2*t)) * (-u) - d * (-u)^2) * (-z*t) = a - z*b := by
  linear_combination -(z * (b + 2*c*t + d*u)) * h

lemma rep_flip (law : D.Jacobi) (q : D.H) {t u : R} (h : t * u = 1) :
    D.Flip q (D.rep q t u) := by
  refine ⟨D.pres_mul (D.pres_mul (D.x_pres law _ _) (D.x_pres law _ _))
    (D.x_pres law _ _),?_⟩
  intro p s
  have hc : ∀ i, D.cor (D.root (.inr (D.sm q))) i = if q = i then 1 else 0 :=
    fun i => by rw [root_sm,cor_e]
  unfold rep
  rw [mul_x_cart,mul_x_cart,show D.dn q = D.op (D.sm q) from rfl,
    D.mul_x_opp _ q (D.sm q) 1 hc,x_cart,x_cart,x_self]
  simp only [root_op,root_sm,w_neg,w_e,Int.cast_neg,Int.cast_ofNat,Int.cast_one ,one_mul]
  have ht (z : R) : (if s = Sum.inr (D.op (D.sm q)) then z else 0) =
      (if s = Sum.inr (D.op (D.sm q)) then 1 else 0) * z := by split <;> simp
  rw [ht (-↑(D.w (D.e q) p) * t),ht (-2 * t)]
  exact cart_formula _ _ _ _ _ _ _ h

lemma rep_slide (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1)
    (i : D.T) (z : R) : ∃ j : D.T, D.root (.inr j) = D.refl q (D.root (.inr i)) ∧
      ∃ w : R, D.rep q t u * D.x i z = D.x j w * D.rep q t u :=
  D.x_slide (D.rep_flip law q h) (D.rep_inv' q t u) i z

lemma rep_back (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1)
    (i : D.T) (z : R) : ∃ j : D.T, D.root (.inr j) = D.refl q (D.root (.inr i)) ∧
      ∃ w : R, D.x i z * D.rep q t u = D.rep q t u * D.x j w := by
  obtain ⟨j,hj,w,he⟩ := D.rep_slide law q (show (-t)*(-u) = 1 by rw [neg_mul_neg,h]) i z
  refine ⟨j,hj,w,?_⟩
  calc
    _ = D.rep q t u * (D.rep q (-t) (-u) * D.x i z) * D.rep q t u := by
      rw [← mul_assoc,rep_inv,one_mul]
    _ = _ := by rw [he,mul_assoc,mul_assoc,rep_inv',mul_one]

lemma rep_swap (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1) (z : R) :
    ∃ w, D.rep q t u * D.x (D.sm q) z = D.x (D.dn q) w * D.rep q t u := by
  obtain ⟨j,hj,w,he⟩ := D.rep_slide law q h (D.sm q) z
  have h' : j = D.dn q := D.root_inj (by rw [hj,root_sm,refl_e,root_dn])
  exact ⟨w,h' ▸ he⟩

lemma split_dn (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1) :
    ∃ v, D.x (D.dn q) t = D.x (D.sm q) v * D.rep q t u * D.x (D.sm q) u := by
  obtain ⟨j,hj,v,he⟩ := D.rep_slide law q h (D.dn q) (-t)
  have h' : j = D.sm q := D.root_inj (by rw [hj,root_dn,refl_neg,refl_e,neg_neg,root_sm])
  subst j
  refine ⟨v,?_⟩
  rw [← he,rep,mul_assoc _ (D.x (D.dn q) t),x_inv',mul_one,mul_assoc,x_inv,mul_one]

lemma rep_cross (law : D.Jacobi) (q : D.H) {t u : R} (h : t*u = 1)
    {g : D.Mat R} (hg : D.Lower g) :
    ∃ p : D.Mat R, D.Lower p ∧ ∃ z : R,
      D.rep q t u * g = p * (D.rep q t u * D.x (D.dn q) z) := by
  let z := g (.inl q) (.inr (D.sm q))
  let f := g * D.x (D.dn q) z
  have hf : D.Lower f := hg.mul (D.dn_lower law q z)
  have hz : ∀ i : D.T, D.root (.inr i) = -D.e q → ∀ p, f (.inr i) (.inl p) = 0 := by
    intro i hi p
    have he : i = D.dn q := D.root_inj (by rw [hi,root_dn])
    subst i
    unfold f
    rw [mul_x_cart,hg.diag,one_mul,root_dn,w_neg,Int.cast_neg,neg_mul,sub_neg_eq_add]
    exact hg.simple q (D.root_sm q) (D.root_dn q) p
  have hh : (-t)*(-u) = 1 := by rw [neg_mul_neg,h]
  refine ⟨_,(D.rep_flip law q h).cross (D.rep_flip law q hh) (D.rep_inv q t u) hf hz,-z,?_⟩
  rw [← mul_assoc,mul_assoc _ (D.rep q (-t) (-u)),rep_inv',mul_one]
  unfold f
  rw [mul_assoc,mul_assoc,x_inv',mul_one]

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Splitting -/
section
/-!
A double coset argument with lower unipotent factors on both sides.
For the word induction compare the Apache-2.0 Goldbach proofs
E8IntegralCartanObstruction.Bruhat and ExtremeJetPositiveOrbits.PositiveWords.
Here all root operations are obtained from Jacobi, including in small characteristic.
-/

noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R k : Type} [CommRing R] [Field k] (φ : R →+* k)

lemma map_x (i : D.T) (z : R) : φ.mapMatrix (D.x i z) = D.x i (φ z) := by
  ext s j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,x_apply,map_sum,map_mul,map_intCast,map_pow]

def Normal (n : D.Mat k) : Prop := ∃ ψ : D.V →+ D.V,
    (∀ s j, n s j ≠ 0 → D.root j = ψ (D.root s)) ∧ ∀ i : D.T,
    ∃ j : D.T, D.root (.inr j) = ψ (D.root (.inr i)) ∧
      (∀ f : D.J → k, Matrix.vecMul f n (.inr j) = 0 → f (.inr i) = 0) ∧
      ∀ t : R, ∃ u : R, φ.mapMatrix (D.x i t) * n = n * φ.mapMatrix (D.x j u)

def Split (g : D.Mat k) : Prop := ∃ a : D.Mat R, D.Lower a ∧
  ∃ n : D.Mat k, D.Normal φ n ∧ ∃ b : D.Mat R, D.Lower b ∧
    g = φ.mapMatrix a * n * φ.mapMatrix b

lemma normal_one : D.Normal φ 1 := by
  refine ⟨AddMonoidHom.id _,?_,fun i => ⟨i,rfl,?_,fun t => ⟨t,by simp⟩⟩⟩
  · intro s j h
    by_cases hs : s = j
    · subst s; rfl
    · exact False.elim (h (by simp [hs]))
  · simp

lemma split_one : D.Split φ 1 :=
  ⟨1,D.lower_one,1,D.normal_one φ,1,D.lower_one,by simp⟩

variable {D φ}

lemma Normal.mul {g h : D.Mat k} (hg : D.Normal φ g) (hh : D.Normal φ h) :
    D.Normal φ (g*h) := by
  obtain ⟨ψ,wψ,hψ⟩ := hg
  obtain ⟨θ,wθ,hθ⟩ := hh
  refine ⟨θ.comp ψ,?_,fun i => ?_⟩
  · intro s j h
    rw [Matrix.mul_apply] at h
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [wθ _ _ (right_ne_zero_of_mul hb),wψ _ _ (left_ne_zero_of_mul hb)];rfl
  obtain ⟨j,hj,hf,hx⟩ := hψ i
  obtain ⟨l,hl,hf',hx'⟩ := hθ j
  refine ⟨l,by rw [hl,hj];rfl,?_,?_⟩
  · intro f he
    rw [← Matrix.vecMul_vecMul] at he
    exact hf f (hf' _ he)
  · intro t
    obtain ⟨u,hu⟩ := hx t
    obtain ⟨v,hv⟩ := hx' u
    exact ⟨v,by rw [← mul_assoc,hu,mul_assoc,hv,mul_assoc]⟩

variable [IsDomain R] [CharZero R]

lemma Split.left {a : D.Mat R} {g : D.Mat k} (ha : D.Lower a) (hg : D.Split φ g) :
    D.Split φ (φ.mapMatrix a * g) := by
  obtain ⟨b,hb,n,hn,c,hc,rfl⟩ := hg
  exact ⟨a*b,ha.mul hb,n,hn,c,hc,by simp only [map_mul,mul_assoc]⟩

lemma Split.right {a : D.Mat R} {g : D.Mat k} (hg : D.Split φ g) (ha : D.Lower a) :
    D.Split φ (g * φ.mapMatrix a) := by
  obtain ⟨b,hb,n,hn,c,hc,rfl⟩ := hg
  exact ⟨b,hb,n,hn,c*a,hc.mul ha,by rw [map_mul,mul_assoc]⟩

variable (D φ)

def reflHom (q : D.H) : D.V →+ D.V where
  toFun := D.refl q
  map_zero' := D.refl_zero q
  map_add' u v := by
    have hw : D.w (u+v) q = D.w u q + D.w v q := by
      rw [← sub_neg_eq_add,w_sub,w_neg,sub_neg_eq_add]
    rw [refl,refl,refl,hw,add_smul]
    abel

lemma rep_normal (law : D.Jacobi) (q : D.H) {t u : R} (hu : t * u = 1) :
    D.Normal φ (φ.mapMatrix (D.rep q t u)) := by
  refine ⟨D.reflHom q,?_,fun i => ?_⟩
  · intro s j h
    apply (D.rep_flip law q hu).weight
    intro he
    exact h (by simp only [RingHom.mapMatrix_apply,Matrix.map_apply,he,map_zero])
  have hi := D.rep_flip law q (show (-t)*(-u) = 1 by rw [neg_mul_neg,hu])
  obtain ⟨j,hj,_,hz⟩ := hi.monomial (D.rep_inv q t u) i
  refine ⟨j,hj,?_,?_⟩
  · intro f hf
    have he : Matrix.vecMul f (φ.mapMatrix (D.rep q t u) * φ.mapMatrix (D.rep q (-t) (-u))) =
        f := by rw [← map_mul,rep_inv,map_one,Matrix.vecMul_one]
    conv_lhs => rw [← he,← Matrix.vecMul_vecMul]
    unfold Matrix.vecMul dotProduct
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : s = .inr j
    · rw [hs]
      exact mul_eq_zero_of_left hf _
    · apply mul_eq_zero_of_right
      change φ (D.rep q (-t) (-u) s (.inr i)) = 0
      rw [hz s hs,map_zero]
  · intro z
    obtain ⟨l,hl,w,hw⟩ := D.rep_back law q hu i z
    have h' := D.root_inj (hl.trans hj.symm)
    subst l
    exact ⟨w,by rw [← map_mul,hw,map_mul]⟩

def HasInverses : Prop := ∀ z : R, φ z ≠ 0 → ∃ u : R, z * u = 1

lemma split_middle (law : D.Jacobi) (inv : HasInverses φ) (q : D.H) {t u : R}
    (hu : t * u = 1) (z : R) {m : D.Mat k} (hm : D.Normal φ m) :
    D.Split φ (φ.mapMatrix (D.rep q t u) * φ.mapMatrix (D.x (D.dn q) z) * m) := by
  have hn := D.rep_normal φ law q hu
  by_cases hz : φ z = 0
  · refine ⟨1,D.lower_one,_,hn.mul hm,1,D.lower_one,?_⟩
    rw [D.map_x,hz,x_zero,mul_one,map_one,one_mul,mul_one]
  obtain ⟨ψ,wψ,hψ⟩ := hm
  obtain ⟨a,ha,_,hx⟩ := hψ (D.dn q)
  rcases lt_or_gt_of_ne (D.ht_ne (D.rt_root a)) with hlt|hgt
  · obtain ⟨v,hv⟩ := hx z
    refine ⟨1,D.lower_one,_,hn.mul ⟨ψ,wψ,hψ⟩,_,D.x_lower law _ hlt v,?_⟩
    rw [map_one,one_mul,mul_assoc,hv,mul_assoc]
  obtain ⟨b,hb,_,hx'⟩ := hψ (D.sm q)
  have hneg : D.root (.inr a) = -D.root (.inr b) := by rw [ha,hb,root_dn,root_sm,map_neg]
  rw [hneg,ht_neg] at hgt
  obtain ⟨w,hw⟩ := inv z hz
  obtain ⟨v,hv⟩ := D.split_dn law q hw
  obtain ⟨y,hy⟩ := D.rep_swap law q hu v
  obtain ⟨x,hx''⟩ := hx' w
  refine ⟨_,D.dn_lower law q y,_,(hn.mul (D.rep_normal φ law q hw)).mul ⟨ψ,wψ,hψ⟩,
    _,D.x_lower law b (by omega) x,?_⟩
  rw [hv,map_mul,map_mul,← mul_assoc,← mul_assoc,← map_mul,hy,map_mul]
  simp only [mul_assoc,hx'']

lemma split_rep (law : D.Jacobi) (inv : HasInverses φ) (q : D.H) {t u : R}
    (hu : t*u = 1) {g : D.Mat k} (hg : D.Split φ g) :
    D.Split φ (φ.mapMatrix (D.rep q t u) * g) := by
  obtain ⟨b,hb,n,hn,c,hc,rfl⟩ := hg
  obtain ⟨a,ha,z,hz⟩ := D.rep_cross law q hu hb
  rw [← mul_assoc,← mul_assoc,← map_mul,hz,map_mul,map_mul,mul_assoc (φ.mapMatrix a)]
  exact Split.right (Split.left ha (D.split_middle φ law inv q hu z hn)) hc

lemma split_root (law : D.Jacobi) (inv : HasInverses φ) (i : D.T) (z : R)
    {g : D.Mat k} (hg : D.Split φ g) : D.Split φ (φ.mapMatrix (D.x i z) * g) := by
  rcases lt_or_gt_of_ne (D.ht_ne (D.rt_root i)) with hlt|hgt
  · exact Split.left (D.x_lower law _ hlt z) hg
  obtain ⟨q,hq⟩ := D.refl_descend (D.rt_root i) hgt
  have hu : (1 : R) * 1 = 1 := one_mul _
  obtain ⟨j,hj,v,hv⟩ := D.rep_slide law q hu i z
  have h₁ := D.split_rep φ law inv q hu hg
  have h₂ := split_root law inv j v h₁
  have h₃ := D.split_rep φ law inv q (show (-1 : R) * -1 = 1 by simp) h₂
  rw [← mul_assoc (φ.mapMatrix (D.x j v)),← map_mul,← hv,map_mul,← mul_assoc,← mul_assoc,
    ← map_mul,rep_inv',map_one,one_mul] at h₃
  exact h₃
termination_by (D.ht (D.root (.inr i))).toNat
decreasing_by rw [hj];omega

lemma split_list (law : D.Jacobi) (inv : HasInverses φ) (f : D.I → R) (l : List D.I) :
    D.Split φ (l.map fun i => D.x (true,i) (φ (f i))).prod := by
  induction l with
  | nil => exact D.split_one φ
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,← D.map_x]
    exact D.split_root φ law inv _ _ ih

end WJS.Data
end
end

/- Adapted from Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Flag -/
section
noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R k : Type} [CommRing R] [Field k] (φ : R →+* k)
    [IsDomain R] [CharZero R]

def degHom (l : D.H → ℤ) : D.V →+ ℤ where
  toFun := D.deg l
  map_zero' := D.deg_zero l
  map_add' := D.deg_add l

lemma positive_hom (f : D.V →+ ℤ) (hf : ∀ q, 0 ≤ f (D.e q))
    {v : D.V} (hv : D.Rt v) (hp : 0 < D.ht v) : 0 ≤ f v := by
  have he : ∑ q, v q • D.e q = v := by
    ext i
    simp [Finset.sum_apply,e,unitVec]
  conv_rhs => rw [← he,map_sum]
  apply Finset.sum_nonneg
  intro q _
  rw [map_zsmul,smul_eq_mul]
  exact mul_nonneg (D.coords hv hp q) (hf q)

variable {D}
lemma Lower.mapped {g : D.Mat R} (hg : D.Lower g) (l : D.H → ℤ)
    (hl : ∀ i, 0 ≤ D.deg l (D.e i)) (s j : D.J) (hs : φ.mapMatrix g s j ≠ 0) :
    s = j ∨ D.ht (D.root s) < D.ht (D.root j) ∧ D.deg l (D.root s) ≤ D.deg l (D.root j) :=
  hg.support l hl s j (fun h => hs (by change φ (g s j) = 0;rw [h,map_zero]))

lemma Lower.action {g : D.Mat R} (hg : D.Lower g) (f : D.J → k) (j : D.J)
    (hf : ∀ i, i ≠ j → φ.mapMatrix g i j ≠ 0 → f i = 0) :
    Matrix.vecMul f (φ.mapMatrix g) j = f j := by
  change (∑ s, f s * φ.mapMatrix g s j) = f j
  rw [Finset.sum_eq_single j]
  · change f j * φ (g j j) = f j
    rw [hg.diag,map_one,mul_one]
  · intro i _ hi
    by_cases h : φ.mapMatrix g i j = 0
    · rw [h,mul_zero]
    · rw [hf i hi h,zero_mul]
  · simp

lemma Lower.kill {g : D.Mat R} (hg : D.Lower g) (l : D.H → ℤ)
    (hl : ∀ i, 0 ≤ D.deg l (D.e i)) (f : D.J → k)
    (h : ∀ j, D.deg l (D.root j) < 0 → Matrix.vecMul f (φ.mapMatrix g) j = 0) :
    ∀ j, D.deg l (D.root j) < 0 → f j = 0 := by
  intro j hj
  by_contra hf
  let S := Finset.univ.filter fun s => D.deg l (D.root s) < 0 ∧ f s ≠ 0
  have hn : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hf⟩⟩
  obtain ⟨s,hs,hm⟩ := Finset.exists_min_image S (fun i => D.ht (D.root i)) hn
  obtain ⟨hs₁,hs₂⟩ := (Finset.mem_filter.mp hs).2
  apply hs₂
  rw [← h s hs₁]
  symm
  apply hg.action
  intro i hi hne
  obtain ⟨ht,hd⟩ := (hg.mapped φ l hl i s hne).resolve_left hi
  by_contra hb
  exact ht.not_ge (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.trans_lt hs₁,hb⟩))

lemma Split.flag {g : D.Mat k} (hg : D.Split φ g) (l : D.H → ℤ)
    (hl : ∀ i, 0 ≤ D.deg l (D.e i)) (f : D.J → k)
    (hf : ∀ j, f j ≠ 0 ↔ D.ht (D.root j) = 1)
    (h : ∀ j, D.deg l (D.root j) < 0 → Matrix.vecMul f g j = 0) :
    ∀ s j, 0 < D.ht (D.root s) → D.deg l (D.root j) < 0 → g s j = 0 := by
  obtain ⟨a,ha,n,⟨ψ,hw,hψ⟩,b,hb,rfl⟩ := hg
  have hp (q : D.H) : 0 ≤ D.deg l (ψ (D.e q)) := by
    by_contra! hn
    obtain ⟨j,hj,hf',_⟩ := hψ (D.sm q)
    rw [root_sm] at hj
    have hh := hb.kill φ l hl (Matrix.vecMul f (φ.mapMatrix a * n))
      (fun i hi => by rw [Matrix.vecMul_vecMul]; exact h i hi) (.inr j) (by rw [hj];exact hn)
    rw [← Matrix.vecMul_vecMul] at hh
    have hz := hf' _ hh
    rw [ha.action φ f] at hz
    · exact (hf _).mpr (by simp) hz
    · intro i hi he
      have hlt := ((ha.mapped φ l hl i (.inr (D.sm q)) he).resolve_left hi).1
      rw [root_sm,ht_e] at hlt
      exact not_ne_iff.mp fun hn => hlt.ne ((hf i).mp hn)
  intro s j hs hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro v _
  by_contra he
  have h₁ := ha.mapped φ l hl s v (left_ne_zero_of_mul (left_ne_zero_of_mul he))
  have h₂ := hb.mapped φ l hl u j (right_ne_zero_of_mul he)
  have h₃ := hw v u (right_ne_zero_of_mul (left_ne_zero_of_mul he))
  have hv : 0 < D.ht (D.root v) := by
    rcases h₁ with rfl|h₁
    · exact hs
    · exact hs.trans h₁.1
  have hu : D.deg l (D.root u) < 0 := by
    rcases h₂ with rfl|h₂
    · exact hj
    · exact h₂.2.trans_lt hj
  rw [h₃] at hu
  apply hu.not_ge
  refine D.positive_hom ((D.degHom l).comp ψ) hp ?_ hv
  cases v with
  | inl p => simp at hv
  | inr i => exact D.rt_root i

end WJS.Data
end
end
