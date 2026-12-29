import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 35.11(1), pp. 1917–1921. -/

namespace ThreeB
open scoped BigOperators
abbrev H := Fin 8 → ℤ
def dot (x y : H) := ∑ i, x i * y i
def rt (x : H) := dot x x = 8 ∧
        ((∀ i, Even (x i)) ∨ ((∀ i, Odd (x i)) ∧ 4 ∣ ∑ i, x i))
def levi (x : H) := rt x ∧ x 6 + x 7 = 0
def b : H := ![0,0,0,0,0,2,0,2]
def d : Fin 3 → H :=
        ![![0,0,0,0,-2,0,0,2], ![0,0,0,0,0,2,2,0], ![0,0,0,0,2,0,0,2]]
theorem tiny (x : ℤ) (hx : x*x ≤ 8) : -2 ≤ x ∧ x ≤ 2 := by
  constructor
  · by_contra! h
    have h' : x ≤ -3 := by omega
    nlinarith
  · by_contra! h
    have h' : 3 ≤ x := by omega
    nlinarith
theorem odd_sq (x : ℤ) (h : Odd x) : 1 ≤ x*x := by
  obtain ⟨a,ha⟩ := h
  have hx : x ≠ 0 := by omega
  nlinarith [sq_pos_of_ne_zero hx]
theorem even_sq (x : ℤ) (h : Even x) (hn : x ≠ 0) : 4 ≤ x*x := by
  obtain ⟨a,ha⟩ := h
  have hx : a ≠ 0 := by omega
  have ht : 1 ≤ a*a := by nlinarith [sq_pos_of_ne_zero hx]
  rw [ha]
  nlinarith
theorem classify (x : H) (hx : rt x) :
    (∀ i, x i = -2 ∨ x i = 0 ∨ x i = 2) ∨ (∀ i, x i = -1 ∨ x i = 1) := by
  have hle (i : Fin 8) : -2 ≤ x i ∧ x i ≤ 2 := by
    apply tiny
    rw [← hx.1]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rcases hx.2 with h | h
  · left
    intro i
    obtain ⟨a,ha⟩ := h i
    specialize hle i
    omega
  · right
    intro i
    obtain ⟨a,ha⟩ := h.1 i
    specialize hle i
    omega
theorem tail (x : H) (hx : levi x) (hb : dot x b = 4) :
    (x 5 = 2 ∧ x 6 = 0 ∧ x 7 = 0) ∨
    (x 5 = 0 ∧ x 6 = -2 ∧ x 7 = 2) ∨
    (x 5 = 1 ∧ x 6 = -1 ∧ x 7 = 1) := by
  simp [dot,Fin.sum_univ_succ,b] at hb
  have h := hx.2
  rcases classify x hx.1 with he|ho
  · have h5 := he 5
    have h7 := he 7
    omega
  · have h5 := ho 5
    have h7 := ho 7
    omega
end ThreeB

namespace ThreeB
def q : Fin 27 → H := ![
  ![0,0,0,0,0,0,-2,2],
  ![-2,0,0,0,0,2,0,0],
  ![2,0,0,0,0,2,0,0],
  ![0,-2,0,0,0,2,0,0],
  ![0,2,0,0,0,2,0,0],
  ![0,0,-2,0,0,2,0,0],
  ![0,0,2,0,0,2,0,0],
  ![0,0,0,-2,0,2,0,0],
  ![0,0,0,2,0,2,0,0],
  ![0,0,0,0,-2,2,0,0],
  ![0,0,0,0,2,2,0,0],
  ![-1,-1,-1,-1,-1,1,-1,1],
  ![-1,-1,-1,1,1,1,-1,1],
  ![-1,-1,1,-1,1,1,-1,1],
  ![-1,-1,1,1,-1,1,-1,1],
  ![-1,1,-1,-1,1,1,-1,1],
  ![-1,1,-1,1,-1,1,-1,1],
  ![-1,1,1,-1,-1,1,-1,1],
  ![-1,1,1,1,1,1,-1,1],
  ![1,-1,-1,-1,1,1,-1,1],
  ![1,-1,-1,1,-1,1,-1,1],
  ![1,-1,1,-1,-1,1,-1,1],
  ![1,-1,1,1,1,1,-1,1],
  ![1,1,-1,-1,-1,1,-1,1],
  ![1,1,-1,1,1,1,-1,1],
  ![1,1,1,-1,1,1,-1,1],
  ![1,1,1,1,-1,1,-1,1]]
theorem q_valid (i : Fin 27) : levi (q i) ∧ dot (q i) b = 4 := by
  unfold levi rt dot
  fin_cases i <;> decide
def code (x : H) := x 0 + 5*x 1 + 25*x 2 + 125*x 3 + 625*x 4 + 3125*x 5
def codes : Fin 27 → ℤ := ![0,6248,6252,6240,6260,6200,6300,6000,6500,5000,7500,2344,3844,3644,2644,3604,2604,2404,3904,3596,2596,2396,3896,2356,3856,3656,2656]
theorem q_inj : Function.Injective q := by
  have h : ∀ i j : Fin 27, codes i = codes j → i = j := by decide +kernel
  have e (i : Fin 27) : code (q i) = codes i := by fin_cases i <;> decide
  intro i j hij
  exact h i j (by rw [← e,← e,hij])
end ThreeB

namespace ThreeB
set_option maxHeartbeats 1600000 in
theorem q_cover (x : H) (hx : levi x) (hb : dot x b = 4) : x ∈ Set.range q := by
  have hn := hx.1.1
  simp [dot,Fin.sum_univ_succ] at hn
  have n0 := mul_self_nonneg (x 0)
  have n1 := mul_self_nonneg (x 1)
  have n2 := mul_self_nonneg (x 2)
  have n3 := mul_self_nonneg (x 3)
  have n4 := mul_self_nonneg (x 4)
  rcases tail x hx hb with ⟨e5,e6,e7⟩|⟨e5,e6,e7⟩|⟨e5,e6,e7⟩
  · rw [e5,e6,e7] at hn
    rcases classify x hx.1 with he | ho
    case inr => specialize ho 5; omega
    by_cases e0 : x 0 = 0
    case neg =>
      rcases he 0 with e0|ec|e0
      · rw [e0] at hn
        have e1 : x 1 = 0 := by nlinarith
        have e2 : x 2 = 0 := by nlinarith
        have e3 : x 3 = 0 := by nlinarith
        have e4 : x 4 = 0 := by nlinarith
        refine ⟨1,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
      · contradiction
      · rw [e0] at hn
        have e1 : x 1 = 0 := by nlinarith
        have e2 : x 2 = 0 := by nlinarith
        have e3 : x 3 = 0 := by nlinarith
        have e4 : x 4 = 0 := by nlinarith
        refine ⟨2,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    by_cases e1 : x 1 = 0
    case neg =>
      rcases he 1 with e1|ec|e1
      · rw [e1] at hn
        have e2 : x 2 = 0 := by nlinarith
        have e3 : x 3 = 0 := by nlinarith
        have e4 : x 4 = 0 := by nlinarith
        refine ⟨3,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
      · contradiction
      · rw [e1] at hn
        have e2 : x 2 = 0 := by nlinarith
        have e3 : x 3 = 0 := by nlinarith
        have e4 : x 4 = 0 := by nlinarith
        refine ⟨4,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    by_cases e2 : x 2 = 0
    case neg =>
      rcases he 2 with e2|ec|e2
      · rw [e2] at hn
        have e3 : x 3 = 0 := by nlinarith
        have e4 : x 4 = 0 := by nlinarith
        refine ⟨5,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
      · contradiction
      · rw [e2] at hn
        have e3 : x 3 = 0 := by nlinarith
        have e4 : x 4 = 0 := by nlinarith
        refine ⟨6,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    by_cases e3 : x 3 = 0
    case neg =>
      rcases he 3 with e3|ec|e3
      · rw [e3] at hn
        have e4 : x 4 = 0 := by nlinarith
        refine ⟨7,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
      · contradiction
      · rw [e3] at hn
        have e4 : x 4 = 0 := by nlinarith
        refine ⟨8,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    by_cases e4 : x 4 = 0
    case neg =>
      rcases he 4 with e4|ec|e4
      · rw [e4] at hn
        refine ⟨9,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
      · contradiction
      · rw [e4] at hn
        refine ⟨10,?_⟩
        funext i
        fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    rw [e0,e1,e2,e3,e4] at hn
    norm_num at hn
  · rw [e5,e6,e7] at hn
    have e0 : x 0 = 0 := by nlinarith
    have e1 : x 1 = 0 := by nlinarith
    have e2 : x 2 = 0 := by nlinarith
    have e3 : x 3 = 0 := by nlinarith
    have e4 : x 4 = 0 := by nlinarith
    refine ⟨0,?_⟩
    funext i
    fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
  · rcases hx.1.2 with h|h
    · obtain ⟨a,ha⟩ := h 5
      omega
    have hm := h.2
    simp [Fin.sum_univ_succ,e5,e6,e7] at hm
    rcases classify x hx.1 with he | ho
    case inl => specialize he 5; omega
    all_goals rcases ho 0 with e0|e0
    all_goals rcases ho 1 with e1|e1
    all_goals rcases ho 2 with e2|e2
    all_goals rcases ho 3 with e3|e3
    all_goals rcases ho 4 with e4|e4
    · refine ⟨11,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · omega
    · refine ⟨12,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · refine ⟨13,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · refine ⟨14,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · omega
    · refine ⟨15,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · refine ⟨16,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · refine ⟨17,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · omega
    · refine ⟨18,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · refine ⟨19,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · refine ⟨20,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · refine ⟨21,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · omega
    · refine ⟨22,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · refine ⟨23,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · omega
    · refine ⟨24,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
    · refine ⟨25,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · refine ⟨26,?_⟩
      funext i
      fin_cases i <;> first | exact e0.symm | exact e1.symm | exact e2.symm | exact e3.symm | exact e4.symm | exact e5.symm | exact e6.symm | exact e7.symm
    · omega
theorem q_iff (x : H) : x ∈ Set.range q ↔ levi x ∧ dot x b = 4 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact q_valid i
  · exact fun h => q_cover x h.1 h.2
end ThreeB

namespace ThreeB
open scoped Classical
def L₀ (S : Type) [CommRing S] (t : Fin 27 → S) :=
  ∑ i, if b - q i ∈ Set.range d then t i else 0
theorem L₀_surj (S : Type) [CommRing S] : Function.Surjective (L₀ S) := by
  intro z
  have h : b - q 0 ∈ Set.range d := by
    refine ⟨1,?_⟩
    funext i
    fin_cases i <;> decide
  refine ⟨fun i => if i = 0 then z else 0,?_⟩
  unfold L₀
  rw [Finset.sum_eq_single 0]
  · simp [h]
  · intro i _ hi
    simp [hi]
  · simp
end ThreeB

namespace ThreeB
def wt (x : H) := rt x ∧ x 6 + x 7 = 2
def gr (x : H) := x 5 + x 7
theorem gr_add (x y : H) : gr (x+y) = gr x + gr y := by
  simp [gr]
  ring
theorem gr_q (i : Fin 27) : gr (q i) = 2 := by
  have h := (q_valid i).2
  simp [dot,Fin.sum_univ_succ,b] at h
  unfold gr
  omega
theorem gr_b : gr b = 4 := by decide
theorem wt_b : wt b := by unfold wt rt dot; decide
theorem gr_d (i : Fin 3) : gr (d i) = 2 := by fin_cases i <;> decide
theorem wt_d (i : Fin 3) : wt (d i) := by unfold wt rt dot; fin_cases i <;> decide
theorem wt_bq (i : Fin 27) : wt (b - q i) := by
  unfold wt rt dot
  fin_cases i <;> decide
theorem gr_le {x : H} (h : wt x) : gr x ≤ 4 := by
  rcases classify x h.1 with he|ho
  · have h5 := he 5
    have h7 := he 7
    unfold gr
    omega
  · have h5 := ho 5
    have h7 := ho 7
    unfold gr
    omega
theorem gr_top {x : H} (h : wt x) (hx : gr x = 4) : x = b := by
  have hh : x 5 = 2 ∧ x 7 = 2 := by
    unfold gr at hx
    rcases classify x h.1 with he|ho
    · have h5 := he 5
      have h7 := he 7
      omega
    · have h5 := ho 5
      have h7 := ho 7
      omega
  have hn := h.1.1
  simp [dot,Fin.sum_univ_succ,hh.1,hh.2] at hn
  have e (i : Fin 8) (hi : i ≠ 5) (hj : i ≠ 7) : x i = 0 := by
    have n0 := mul_self_nonneg (x 0)
    have n1 := mul_self_nonneg (x 1)
    have n2 := mul_self_nonneg (x 2)
    have n3 := mul_self_nonneg (x 3)
    have n4 := mul_self_nonneg (x 4)
    have n6 := mul_self_nonneg (x 6)
    fin_cases i <;> simp at hi hj ⊢ <;> nlinarith
  funext i
  fin_cases i <;> first | exact hh.1 | exact hh.2 | exact e _ (by decide) (by decide)
end ThreeB

namespace ThreeB
open Matrix
variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]
    {Y : Matrix ι ι k} {v B : ι → k} {c u : k}
theorem diag_excl (hv : v ≠ 0) (hY : Y.mulVec v = c • v)
    (hB : Y.mulVec B = u • v + c • B) (P : Matrix ι ι k) (t : ι → k)
    (hp : IsUnit P) (hd : Y * P = P * diagonal t) : u = 0 := by
  obtain ⟨p,rfl⟩ := hp
  let Q : Matrix ι ι k := ↑(p⁻¹)
  have hl : Q * (p.val) = 1 := p.inv_val
  have hr : (p.val) * Q = 1 := p.val_inv
  have eq : Q * Y = diagonal t * Q := by
    calc
      Q * Y = Q * (Y * (p.val)) * Q := by rw [Matrix.mul_assoc Q,Matrix.mul_assoc Y,hr,mul_one]
      _ = _ := by rw [hd,← Matrix.mul_assoc,hl,one_mul]
  have hv' : Q.mulVec v ≠ 0 := by
    intro h
    apply hv
    rw [← one_mulVec v,← hr,← mulVec_mulVec,h,mulVec_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv'
  change Q.mulVec v i ≠ 0 at hi
  have h₁ := congrFun (congrArg Q.mulVec hY) i
  have h₂ := congrFun (congrArg Q.mulVec hB) i
  rw [mulVec_mulVec,eq,← mulVec_mulVec,mulVec_diagonal,mulVec_smul,Pi.smul_apply,smul_eq_mul] at h₁
  have he := mul_right_cancel₀ hi h₁
  rw [mulVec_mulVec,eq,← mulVec_mulVec,mulVec_diagonal,he,mulVec_add,mulVec_smul,mulVec_smul,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at h₂
  exact (mul_eq_zero.mp (add_right_cancel (h₂.symm.trans (zero_add _).symm))).resolve_right hi
theorem idem_excl [CharP k 2] (i : ι) (hv : v i = 1) (hb : B i = 0)
    (hY : Y.mulVec v = c • v) (hB : Y.mulVec B = u • v + c • B) (hid : Y*Y = Y) : u = 0 := by
  have h := congrFun (congrArg (fun Z : Matrix ι ι k => Z.mulVec B) hid) i
  change (Y*Y).mulVec B i = Y.mulVec B i at h
  rw [← mulVec_mulVec,hB,mulVec_add,mulVec_smul,mulVec_smul,hY,hB] at h
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,hb,mul_zero,mul_one,add_zero] at h
  rw [mul_comm u,CharTwo.add_self_eq_zero] at h
  exact h.symm
end ThreeB

namespace ThreeB
open Matrix
abbrev I := Fin 56
variable {S : Type} [CommRing S] {a : I → H}
def E (a : I → H) (r : H) (s : S) : Matrix I I S :=
  Matrix.of (fun i j => if a i = a j + r then s else 0)
def X (a : I → H) (r : H) (s : S) : Matrix I I S :=
  (1 : Matrix I I S) + E a r s
def un (a : I → H) (t : Fin 27 → S) := (List.ofFn fun i => X a (q i) (t i)).prod
theorem entry_list (t : Fin 27 → S) (l : List (Fin 27)) (i j : I)
    (h : gr (a i) ≤ gr (a j) + 2) :
    (l.map fun r => X a (q r) (t r)).prod i j =
      (1 : Matrix I I S) i j + (l.map fun r => E a (q r) (t r) i j).sum := by
  induction l generalizing i with
  | nil => simp
  | cons r l ih =>
    let M := (l.map fun r => X a (q r) (t r)).prod
    have hm : (E a (q r) (t r) * M) i j = E a (q r) (t r) i j := by
      conv => rhs; rw [← Matrix.mul_one (E a (q r) (t r))]
      rw [Matrix.mul_apply,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      by_cases he : a i = a k + q r
      · rw [he,gr_add,gr_q] at h
        have ht : M k j = (1 : Matrix I I S) k j := by
          unfold M
          rw [ih k (by omega)]
          have hz : (l.map fun m => E a (q m) (t m) k j).sum = 0 := by
            apply List.sum_eq_zero
            intro z hz
            obtain ⟨m,_,rfl⟩ := List.mem_map.mp hz
            have hn : a k ≠ a j + q m := by
              intro hr
              rw [hr,gr_add,gr_q] at h
              omega
            simp [E,hn]
          rw [hz,add_zero]
        rw [ht]
      · simp [E,he]
    rw [List.map_cons,List.prod_cons,X,Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,hm,ih i h,
      List.map_cons,List.sum_cons]
    abel
theorem entry (t : Fin 27 → S) (i j : I) (h : gr (a i) ≤ gr (a j) + 2) :
    un a t i j = (1 : Matrix I I S) i j + ∑ r, E a (q r) (t r) i j := by
  rw [un,List.ofFn_eq_map,entry_list t _ i j h,← List.ofFn_eq_map,List.sum_ofFn]
theorem extract (t : Fin 27 → S) (r : Fin 27) (i j : I)
    (hi : a i = b) (hj : a j = b - q r) : un a t i j = t r := by
  have hr : a i = a j + q r := by rw [hi,hj,sub_add_cancel]
  have hgr : gr (a i) = gr (a j) + 2 := by rw [hr,gr_add,gr_q]
  have hij : i ≠ j := by intro h; subst j; omega
  rw [entry t i j hgr.le,Matrix.one_apply,if_neg hij,zero_add,Finset.sum_eq_single r]
  · simp [E,hr]
  · intro s _ hs
    have hn : a i ≠ a j + q s := fun h => hs (q_inj (add_left_cancel (h.symm.trans hr)))
    simp [E,hn]
  · simp
theorem un_inj (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    Function.Injective (un (S := S) a) := by
  intro t u e
  funext r
  obtain ⟨i,hi⟩ := (ha b).mpr wt_b
  obtain ⟨j,hj⟩ := (ha _).mpr (wt_bq r)
  rw [← extract t r i j hi hj,e,extract u r i j hi hj]
end ThreeB

namespace ThreeB
open Matrix
open scoped Classical
variable {S : Type} [CommRing S] {a : I → H}
def v (S : Type) [CommRing S] (a : I → H) (i : I) := if a i ∈ Set.range d then (1 : S) else 0
def B (S : Type) [CommRing S] (a : I → H) (i : I) := if a i = b then (1 : S) else 0
theorem E_action (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (s : S) (r : Fin 27) (i : I) :
    (E a (q r) s).mulVec (v S a) i =
      (if b - q r ∈ Set.range d then s else 0) * B S a i := by
  by_cases hi : a i = b
  · obtain ⟨j,hj⟩ := (ha _).mpr (wt_bq r)
    rw [mulVec,dotProduct,Finset.sum_eq_single j]
    · simp [E,v,B,hi,hj]
    · intro k _ hk
      have he : a i ≠ a k + q r := by
        intro e
        apply hk
        apply hinj
        rw [hj,← hi,e,add_sub_cancel_right]
      simp [E,he]
    · simp
  · rw [B,ite_eq_right hi,mul_zero,mulVec,dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : a j ∈ Set.range d
    · obtain ⟨m,hm⟩ := hj
      have he : a i ≠ a j + q r := by
        intro e
        apply hi
        apply gr_top ((ha _).mp ⟨i,rfl⟩)
        rw [e,gr_add,gr_q,← hm,gr_d]
        decide
      simp [E,he]
    · simp [v,hj]
theorem un_action (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (t : Fin 27 → S) :
    (un a t).mulVec (v S a) = v S a + L₀ S t • B S a := by
  funext i
  have hu : (un a t).mulVec (v S a) i =
      (1 : Matrix I I S).mulVec (v S a) i + ∑ r, (E a (q r) (t r)).mulVec (v S a) i := by
    simp only [mulVec,dotProduct]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 27))),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : a j ∈ Set.range d
    · obtain ⟨m,hm⟩ := hj
      have hh := gr_le ((ha _).mp ⟨i,rfl⟩)
      have h2 : gr (a j) = 2 := by rw [← hm,gr_d]
      rw [entry t i j (by omega),add_mul,Finset.sum_mul]
    · simp [v,hj]
  simp only [hu,one_mulVec,E_action hinj ha,Pi.add_apply,Pi.smul_apply,smul_eq_mul,L₀,Finset.sum_mul]
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
abbrev M (S : Type) := Matrix I I S
abbrev R (k : Type) [Field k] := MvPolynomial (I × I) k
variable {k S T : Type} [Field k] [CommRing S] [CommRing T] {a : I → H}
def G (k : Type) [Field k] (a : I → H) :=
  Submonoid.closure {g : M k | ∃ r : H, levi r ∧ ∃ s : k, g = X a r s}
def coord (g : M S) (p : I × I) := g p.1 p.2
def J (k : Type) [Field k] (a : I → H) : Ideal (R k) :=
  ⨅ g : ↥(G k a), RingHom.ker (MvPolynomial.eval (coord g.val))
def gen (k : Type) [Field k] (i j : I) := (MvPolynomial.X (i,j) : R k)
def held (x : I → k) (l : Bool) :=
  let u := fun i => ∑ j, gen k i j * MvPolynomial.C (x j)
  if l then Ideal.span (Set.range fun p : I × I =>
    u p.1 * MvPolynomial.C (x p.2) - u p.2 * MvPolynomial.C (x p.1))
  else Ideal.span (Set.range fun i => u i - MvPolynomial.C (x i))
def A (k : Type) [Field k] (a : I → H) (l : Bool) := J k a ⊔ held (v k a) l
def C (k : Type) [Field k] (a : I → H) (l : Bool) := A k a l ⊔ held (B k a) true
def pt [Algebra k S] (I₀ : Ideal (R k)) (g : M S) :=
  ∀ f ∈ I₀, MvPolynomial.eval₂Hom (algebraMap k S) (coord g) f = 0
theorem un_G (t : Fin 27 → k) : un a t ∈ G k a := by
  apply Submonoid.list_prod_mem
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact Submonoid.subset_closure ⟨q i,(q_valid i).1,t i,rfl⟩
theorem map_X (f : S →+* T) (r : H) (s : S) :
    f.mapMatrix (X a r s) = X a r (f s) := by
  ext i j
  simp [X,E,Matrix.one_apply,apply_ite f]
theorem map_un (f : S →+* T) (t : Fin 27 → S) :
    f.mapMatrix (un a t) = un a (f ∘ t) := by
  rw [un,un,map_list_prod,List.map_ofFn]
  congr 2
  funext i
  exact map_X f _ _
theorem ev_map (f : S →+* T) (φ : k →+* S) (g : M S) (p : R k) :
    f (MvPolynomial.eval₂Hom φ (coord g) p) =
    MvPolynomial.eval₂Hom (f.comp φ) (coord (f.mapMatrix g)) p := by
  change (f.comp (MvPolynomial.eval₂Hom φ (coord g))) p = _
  congr 1
  ext <;> simp [coord]
theorem un_J [Infinite k] [Algebra k S] (t : Fin 27 → S) : pt (J k a) (un a t) := by
  intro p hp
  let Y := (MvPolynomial.X : Fin 27 → MvPolynomial (Fin 27) k)
  have h : MvPolynomial.eval₂Hom MvPolynomial.C (coord (un a Y)) p = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_zero,ev_map,map_un]
    have hz : MvPolynomial.eval z ∘ Y = z := by funext i; simp [Y]
    rw [hz]
    have hh := (Ideal.mem_iInf.mp hp) ⟨_,un_G (a := a) z⟩
    rw [RingHom.mem_ker] at hh
    have he : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id k := by ext; simp
    rw [he]
    exact hh
  apply_fun MvPolynomial.eval₂Hom (algebraMap k S) t at h
  rw [map_zero,ev_map,map_un] at h
  have ht : MvPolynomial.eval₂Hom (algebraMap k S) t ∘ Y = t := by funext i; simp [Y]
  have he : (MvPolynomial.eval₂Hom (algebraMap k S) t).comp MvPolynomial.C = algebraMap k S := by ext; simp
  rw [ht,he] at h
  exact h
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {a : I → H}
theorem pt_sup (J₁ J₂ : Ideal (R k)) (g : M S) :
    pt (J₁ ⊔ J₂) g ↔ pt J₁ g ∧ pt J₂ g := by
  let φ := MvPolynomial.eval₂Hom (algebraMap k S) (coord g)
  change J₁ ⊔ J₂ ≤ RingHom.ker φ ↔ J₁ ≤ RingHom.ker φ ∧ J₂ ≤ RingHom.ker φ
  exact sup_le_iff
theorem pt_range {ι : Type} (z : ι → R k) (g : M S) :
    pt (Ideal.span (Set.range z)) g ↔ ∀ i, MvPolynomial.eval₂Hom (algebraMap k S) (coord g) (z i) = 0 := by
  let φ := MvPolynomial.eval₂Hom (algebraMap k S) (coord g)
  change Ideal.span (Set.range z) ≤ RingHom.ker φ ↔ _
  rw [Ideal.span_le,Set.range_subset_iff]
  rfl
theorem held_false (x : I → k) (g : M S) :
    pt (held x false) g ↔ g.mulVec (algebraMap k S ∘ x) = algebraMap k S ∘ x := by
  simp only [held,Bool.false_eq_true,ite_false,pt_range,map_sum,map_mul,map_sub,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,Function.comp_apply,gen,coord,funext_iff,mulVec,dotProduct,sub_eq_zero]
theorem held_true (x : I → k) (g : M S) :
    pt (held x true) g ↔ ∀ i j, g.mulVec (algebraMap k S ∘ x) i * algebraMap k S (x j) =
      g.mulVec (algebraMap k S ∘ x) j * algebraMap k S (x i) := by
  simp only [held,ite_true,pt_range,map_sum,map_mul,map_sub,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C,Function.comp_apply,gen,coord,mulVec,dotProduct,sub_eq_zero,Prod.forall]
theorem v_alg : algebraMap k S ∘ v k a = v S a := by
  funext i
  simp [v,apply_ite (algebraMap k S)]
theorem b_not_d : b ∉ Set.range d := by
  rintro ⟨i,h⟩
  fin_cases i <;> revert h <;> decide
theorem un_A [Infinite k] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (l : Bool) (t : Fin 27 → S) : pt (A k a l) (un a t) ↔ L₀ S t = 0 := by
  obtain ⟨i,hi⟩ := (ha _).mpr wt_b
  obtain ⟨j,hj⟩ := (ha _).mpr (wt_d 0)
  have hv : v S a i = 0 := by rw [v,hi,ite_eq_right b_not_d]
  have hB : B S a i = 1 := by simp [B,hi]
  have hvj : v S a j = 1 := by
    have h : a j ∈ Set.range d := ⟨0,hj.symm⟩
    simp [v,h]
  rw [A,pt_sup,and_iff_right (un_J t)]
  cases l
  · rw [held_false,v_alg,un_action hinj ha]
    constructor
    · intro h
      simpa [hv,hB] using congrFun h i
    · intro h
      simp [h]
  · rw [held_true]
    simp only [← Function.comp_apply (f := algebraMap k S) (g := v k a),v_alg,un_action hinj ha]
    constructor
    · intro h
      simpa [hv,hB,hvj] using h i j
    · intro h i j
      simp [h,mul_comm]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k]
def ε : R k →+* k := MvPolynomial.eval (coord 1)
def df (Y : M k) (f : R k) :=
  ∑ p : I × I, ε (MvPolynomial.pderiv p f) * coord Y p
def tang (J₁ : Ideal (R k)) := Submodule.span k {Y : M k | ∀ f ∈ J₁, df Y f = 0}
theorem mem_tang {Y : M k} {J₁ : Ideal (R k)} :
    Y ∈ tang J₁ ↔ ∀ f ∈ J₁, df Y f = 0 := by
  refine ⟨fun h => ?_,fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp [df,coord]
  | add x y _ _ hx hy =>
    intro f hf
    simpa only [df,coord,Matrix.add_apply,mul_add,Finset.sum_add_distrib,zero_add] using
      congrArg₂ (· + ·) (hx f hf) (hy f hf)
  | smul c x _ hx =>
    intro f hf
    simpa only [df,coord,Matrix.smul_apply,smul_eq_mul,mul_left_comm _ c,Finset.mul_sum,mul_zero]
      using congrArg (c * ·) (hx f hf)
theorem df_add (Y : M k) (f g : R k) : df Y (f + g) = df Y f + df Y g := by
  simp only [df,map_add,add_mul,Finset.sum_add_distrib]
theorem df_sub (Y : M k) (f g : R k) : df Y (f - g) = df Y f - df Y g := by
  simp only [df,map_sub,sub_mul,Finset.sum_sub_distrib]
theorem df_mul (Y : M k) (f g : R k) :
    df Y (f*g) = df Y f * ε g + ε f * df Y g := by
  simp only [df,MvPolynomial.pderiv_mul,map_add,map_mul,add_mul,Finset.sum_add_distrib,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  simp_rw [mul_comm (ε g) (coord Y _)]
theorem df_gen (Y : M k) (i j : I) : df Y (gen k i j) = Y i j := by
  rw [df,Finset.sum_eq_single (i,j)]
  · simp [gen,coord]
  · intro p _ hp
    rw [gen,MvPolynomial.pderiv_X_of_ne (Ne.symm hp),map_zero,zero_mul]
  · simp
theorem df_C (Y : M k) (c : k) : df Y (MvPolynomial.C c) = 0 := by
  simp [df]
theorem tang_sup {Y : M k} {J₁ J₂ : Ideal (R k)} :
    Y ∈ tang (J₁ ⊔ J₂) ↔ Y ∈ tang J₁ ∧ Y ∈ tang J₂ := by
  simp only [mem_tang]
  refine ⟨fun h => ⟨fun f hf => h f (Ideal.mem_sup_left hf),fun g hg => h g (Ideal.mem_sup_right hg)⟩,?_⟩
  rintro ⟨h₁,h₂⟩ f hf
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hf
  rw [df_add,h₁ _ hx,h₂ _ hy,add_zero]
theorem tang_span {Y : M k} {s : Set (R k)} (hs : ∀ z ∈ s, ε z = 0) :
    Y ∈ tang (Ideal.span s) ↔ ∀ z ∈ s, df Y z = 0 := by
  rw [mem_tang]
  refine ⟨fun h z hz => h z (Ideal.subset_span hz),?_⟩
  intro h f hf
  have hm : Ideal.span s ≤ RingHom.ker ε := Ideal.span_le.mpr fun z hz => hs z hz
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [df]
  | add x y _ _ hx hy => rw [df_add,hx,hy,add_zero]
  | smul c x hx ih =>
    rw [smul_eq_mul,df_mul,ih,RingHom.mem_ker.mp (hm hx),mul_zero,mul_zero,add_zero]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] {Y : M k}
def lin (x : I → k) (i : I) := ∑ j, gen k i j * MvPolynomial.C (x j)
theorem ε_lin (x : I → k) (i : I) : ε (lin x i) = x i := by
  simp [lin,ε,gen,coord,Matrix.one_apply]
theorem ε_C (x : k) : ε (MvPolynomial.C x) = x := by simp [ε]
theorem df_lin (Y : M k) (x : I → k) (i : I) : df Y (lin x i) = Y.mulVec x i := by
  have hx (s : Finset I) : df Y (∑ j ∈ s,gen k i j * MvPolynomial.C (x j)) =
      ∑ j ∈ s, df Y (gen k i j * MvPolynomial.C (x j)) := by
    induction s using Finset.induction_on with
    | empty => simp [df]
    | @insert j s hj ih => rw [Finset.sum_insert hj,df_add,ih,Finset.sum_insert hj]
  rw [lin,hx,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  change df Y _ = _
  rw [df_mul,df_gen,ε_C,df_C,mul_zero,add_zero]
theorem tang_held_false (x : I → k) :
    Y ∈ tang (held x false) ↔ Y.mulVec x = 0 := by
  let z := fun i => lin x i - MvPolynomial.C (x i)
  have hz : ∀ p ∈ Set.range z, ε p = 0 := by
    rintro _ ⟨i,rfl⟩
    unfold z
    rw [map_sub,ε_lin,ε_C,sub_self]
  change Y ∈ tang (Ideal.span (Set.range z)) ↔ _
  rw [tang_span hz]
  simp only [Set.forall_mem_range,z,df_sub,df_lin,df_C,sub_zero,funext_iff,Pi.zero_apply]
theorem tang_held_true (x : I → k) :
    Y ∈ tang (held x true) ↔ ∀ i j, Y.mulVec x i * x j = Y.mulVec x j * x i := by
  let z := fun p : I × I => lin x p.1 * MvPolynomial.C (x p.2) - lin x p.2 * MvPolynomial.C (x p.1)
  have hz : ∀ p ∈ Set.range z, ε p = 0 := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    simp only [z,map_sub,map_mul,ε_lin,ε_C,mul_comm (x i),sub_self]
  change Y ∈ tang (Ideal.span (Set.range z)) ↔ _
  rw [tang_span hz]
  simp only [Set.forall_mem_range,z,df_sub,df_mul,df_lin,df_C,ε_C,mul_zero,add_zero,sub_eq_zero,Prod.forall]
theorem tang_line (x : I → k) {i : I} (hx : x i = 1) :
    Y ∈ tang (held x true) ↔ ∃ c : k, Y.mulVec x = c • x := by
  rw [tang_held_true]
  constructor
  · intro h
    refine ⟨Y.mulVec x i,?_⟩
    funext j
    simpa [hx] using h j i
  · rintro ⟨c,h⟩ i j
    rw [h,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] {a : I → H}
def line (Y : M k) : R k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun p => Polynomial.C (coord 1 p) + Polynomial.X * Polynomial.C (coord Y p))
theorem eval_line (Y : M k) (t : k) (f : R k) :
    Polynomial.eval t (line Y f) = MvPolynomial.eval (coord (1 + t • Y)) f := by
  change ((Polynomial.evalRingHom t).comp (line Y)) f = _
  have e : (Polynomial.evalRingHom t).comp (line Y) = MvPolynomial.eval (coord (1 + t • Y)) := by
    ext p
    · simp only [RingHom.comp_apply,line,MvPolynomial.eval₂Hom_C,MvPolynomial.eval_C]
      exact Polynomial.eval_C
    · rw [RingHom.comp_apply,line,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X]
      change Polynomial.eval t _ = _
      simp [coord]
      exact mul_comm _ _
  rw [e]
theorem line_df (Y : M k) (f : R k) :
    Polynomial.eval 0 (Polynomial.derivative (line Y f)) = df Y f := by
  induction f using MvPolynomial.induction_on with
  | C x => rw [line,MvPolynomial.eval₂Hom_C,Polynomial.derivative_C,Polynomial.eval_zero,df_C]
  | add x y hx hy => rw [map_add,map_add,Polynomial.eval_add,hx,hy,df_add]
  | mul_X x p hx =>
    have h0 : Polynomial.eval 0 (line Y x) = ε x := by rw [eval_line,zero_smul,add_zero];rfl
    have h1 : line Y (MvPolynomial.X p) =
        Polynomial.C (coord 1 p) + Polynomial.X * Polynomial.C (coord Y p) := MvPolynomial.eval₂Hom_X' _ _ _
    have h2 : df Y (MvPolynomial.X p) = coord Y p := df_gen Y p.1 p.2
    have h3 : ε (MvPolynomial.X p) = coord (1:M k) p := MvPolynomial.eval_X _
    rw [map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,hx,h0,h1,df_mul,h2,h3]
    simp
theorem line_tang [Infinite k] {Y : M k} (h : ∀ t : k, 1 + t • Y ∈ G k a) : Y ∈ tang (J k a) := by
  rw [mem_tang]
  intro f hf
  have he : line Y f = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero,eval_line]
    exact RingHom.mem_ker.mp (Ideal.mem_iInf.mp hf ⟨_,h t⟩)
  rw [← line_df,he,map_zero,Polynomial.eval_zero]
theorem root_tang [Infinite k] {r : H} (hr : levi r) : E a r (1 : k) ∈ tang (J k a) := by
  apply line_tang
  intro t
  apply Submonoid.subset_closure
  refine ⟨r,hr,t,?_⟩
  rw [X]
  refine congrArg (1 + ·) ?_
  ext i j
  simp [E]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] {a : I → H}
def top : H := ![0,0,0,0,0,0,2,2]
def r (i j : Fin 3) := top - d i - d j
def w (k : Type) [Field k] (a : I → H) (x : H) (i : I) := if a i = x then (1 : k) else 0
theorem E_w (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    (y : H) {x : H} (hx : wt x) : (E a y (1 : k)).mulVec (w k a x) = w k a (x+y) := by
  obtain ⟨j,rfl⟩ := (ha _).mpr hx
  funext i
  rw [mulVec,dotProduct,Finset.sum_eq_single j]
  · simp [E,w]
  · intro l _ hl
    simp [w,hinj.ne hl]
  · simp
theorem w_zero (ha : ∀ x, x ∈ Set.range a ↔ wt x)
    {x : H} (hx : ¬wt x) : w k a x = 0 := by
  funext i
  rw [w,ite_eq_right (show a i ≠ x from fun hi => hx ((ha x).mp ⟨_,hi⟩))]
  rfl
theorem w_sum : v k a = w k a (d 0) + w k a (d 1) + w k a (d 2) := by
  funext i
  by_cases h : a i ∈ Set.range d
  · obtain ⟨j,hj⟩ := h
    have hd : a i ∈ Set.range d := ⟨j,hj⟩
    rw [v,ite_eq_left hd]
    simp only [Pi.add_apply,w,← hj]
    fin_cases j <;> norm_num [show d 0 ≠ d 1 by decide,show d 0 ≠ d 2 by decide,
      show d 1 ≠ d 0 by decide,show d 1 ≠ d 2 by decide,show d 2 ≠ d 0 by decide,show d 2 ≠ d 1 by decide]
  · have hn (j : Fin 3) : a i ≠ d j := fun he => h ⟨_,he.symm⟩
    rw [v,ite_eq_right h]
    simp [w,hn]
def N (k : Type) [Field k] (a : I → H) :=
  E a (r 0 1) (1 : k) + E a (r 0 2) 1 + E a (r 1 2) 1
theorem N_tang [Infinite k] : N k a ∈ tang (J k a) := by
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · apply root_tang; unfold levi rt dot; decide
    · apply root_tang; unfold levi rt dot; decide
  · apply root_tang; unfold levi rt dot; decide
theorem N_B (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    (N k a).mulVec (B k a) = v k a := by
  change (N k a).mulVec (w k a b) = _
  simp only [N,add_mulVec,E_w hinj ha _ wt_b]
  rw [show b + r 0 1 = d 2 by decide,show b + r 0 2 = d 1 by decide,show b + r 1 2 = d 0 by decide,w_sum]
  abel
theorem N_v [CharP k 2] (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    (N k a).mulVec (v k a) = 0 := by
  rw [w_sum]
  simp only [N,add_mulVec,mulVec_add,E_w hinj ha _ (wt_d _)]
  rw [w_zero ha (x := d 2 + r 0 1) (by unfold wt rt dot; decide),
    w_zero ha (x := d 1 + r 0 2) (by unfold wt rt dot; decide),
    w_zero ha (x := d 0 + r 1 2) (by unfold wt rt dot; decide),
    show d 0 + r 0 1 = d 2 + r 1 2 by decide,show d 1 + r 0 1 = d 2 + r 0 2 by decide,
    show d 0 + r 0 2 = d 1 + r 1 2 by decide]
  simp only [zero_add,add_zero]
  generalize w k a (d 2 + r 1 2) = x
  generalize w k a (d 2 + r 0 2) = y
  generalize w k a (d 1 + r 1 2) = z
  have hd (t : I → k) : t+t=0 := by funext i; exact CharTwo.add_self_eq_zero _
  calc
    _ = (x+x)+(y+y)+(z+z) := by abel
    _ = 0 := by rw [hd x,hd y,hd z,add_zero,add_zero]
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] [Infinite k] [CharP k 2] {a : I → H}
theorem active_coord (ha : ∀ x, x ∈ Set.range a ↔ wt x) :
    ∃ i, v k a i = 1 ∧ B k a i = 0 := by
  obtain ⟨i,hi⟩ := (ha _).mpr (wt_d 0)
  refine ⟨i,?_,?_⟩
  · rw [v,ite_eq_left (show a i ∈ Set.range d from ⟨0,hi.symm⟩)]
  · rw [B,hi,ite_eq_right (show d 0 ≠ b by decide)]
theorem N_A (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) :
    N k a ∈ tang (A k a l) := by
  rw [A,tang_sup]
  refine ⟨N_tang,?_⟩
  cases l
  · exact (tang_held_false _).mpr (N_v hinj ha)
  · rw [tang_held_true,N_v hinj ha]
    simp
theorem N_not_C (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) :
    N k a ∉ tang (C k a l) := by
  obtain ⟨i,hi,hb⟩ := active_coord (k := k) ha
  obtain ⟨j,hj⟩ := (ha _).mpr wt_b
  have hB : B k a j = 1 := by simp [B,hj]
  rw [C,tang_sup,tang_held_true,N_B hinj ha]
  intro h
  have h' := h.2 i j
  simp [hi,hb,hB] at h'
theorem strict (hinj : Function.Injective a) (ha : ∀ x, x ∈ Set.range a ↔ wt x) (l : Bool) :
    tang (C k a l) < tang (A k a l) :=
  lt_of_le_not_ge (fun _ h => (tang_sup.mp h).1)
    (fun h => N_not_C hinj ha l (h (N_A hinj ha l)))
theorem full_plane {Y : M k} {l : Bool} (ha : ∀ x, x ∈ Set.range a ↔ wt x) (hY : Y ∈ tang (A k a l))
    (hplane : ∀ c : k, Y.mulVec (v k a) = c • v k a →
       ∃ u : k, Y.mulVec (B k a) = u • v k a + c • B k a) :
    ∃ c u : k, (l = false → c = 0) ∧ Y.mulVec (v k a) = c • v k a ∧
      Y.mulVec (B k a) = u • v k a + c • B k a ∧ (u = 0 ↔ Y ∈ tang (C k a l)) ∧
      (Y*Y = Y → u = 0) ∧
      ∀ (P : M k) (t : I → k), IsUnit P → Y * P = P * Matrix.diagonal t → u = 0 := by
  obtain ⟨i,hi,hb⟩ := active_coord (k := k) ha
  obtain ⟨j,hj⟩ := (ha _).mpr wt_b
  have hB : B k a j = 1 := by simp [B,hj]
  have hh := (tang_sup.mp hY).2
  have h : ∃ c : k, (l = false → c = 0) ∧ Y.mulVec (v k a) = c • v k a := by
    cases l
    · exact ⟨0,fun _ => rfl,by rw [(tang_held_false _).mp hh,zero_smul]⟩
    · obtain ⟨c,hc⟩ := (tang_line _ hi).mp hh
      exact ⟨c,by simp,hc⟩
  obtain ⟨c,hc,hv⟩ := h
  obtain ⟨u,hu⟩ := hplane c hv
  refine ⟨c,u,hc,hv,hu,?_,idem_excl i hi hb hv hu,diag_excl ?_ hv hu⟩
  · rw [C,tang_sup,and_iff_right hY,tang_line _ hB]
    constructor
    · intro hz
      exact ⟨c,by rw [hu,hz,zero_smul,zero_add]⟩
    · rintro ⟨z,hz⟩
      simpa [hi,hb] using congrFun (hu.symm.trans hz) i
  · intro he
    rw [he] at hi
    exact zero_ne_one hi
end
end ThreeB

namespace ThreeB
noncomputable section
open Matrix
open scoped Classical
variable {k : Type} [Field k] {a : I → H}
abbrev D := Fin 4 → ℤ
def cut (x : H) (j : Fin 4) := x ⟨j.val,by omega⟩
def root (β : D) := (∑ i, β i * β i) = 4 ∨ (∑ i, β i * β i) = 8
def row (k : Type) [Field k] (a : I → H) (β : D) : M k :=
  Matrix.of fun i j : I =>
    let r := a i - a j
    if levi r ∧ dot r b = 0 ∧ cut r = β then (1 : k) else 0
def bracket (x y : M k) := x*y - y*x
def part (a : I → H) (Y : M k) (β : D) : M k :=
  Matrix.of (fun i j : I => if cut (a i - a j) = β then Y i j else 0)
theorem diagonal_zero {Y : M k} (h : ∃ t, Y = diagonal t) (hn : Y^56 = 0) : Y = 0 := by
  obtain ⟨t,rfl⟩ := h
  rw [diagonal_pow] at hn
  have ht : t = 0 := by
    funext i
    have he := congrArg (fun m : M k => m i i) hn
    change diagonal (t^56) i i = 0 at he
    rw [diagonal_apply_eq,Pi.pow_apply] at he
    by_contra h
    exact (pow_ne_zero 56 h) he
  rw [ht]; exact Matrix.diagonal_zero
theorem root_neg {β : D} (hβ : root β) : root (-β) := by
  simpa [root] using hβ
theorem exclude_nil (T : Submodule k (M k))
    (hs : ∀ Y ∈ T, ∀ β : D, (∃ t, part a Y β = diagonal t) ∨
      (root β ∧ ∃ c : k, part a Y β = c • row k a β))
    (hr : ∀ β, root β → row k a β ∈ T ∧ bracket (row k a β) (row k a (-β)) ≠ 0)
    (hd : ∀ β, root β → ∃ t, bracket (row k a β) (row k a (-β)) = diagonal t)
    (U : Submodule k (M k)) (hu : U ≤ T)
    (hn : ∀ Y ∈ U, Y^56 = 0)
    (hb : ∀ Y ∈ U, ∀ Z ∈ T, bracket Z Y ∈ U)
    (hp : ∀ Y ∈ U, ∀ β : D, part a Y β ∈ U) : U = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Y hY
  have hz (β : D) : part a Y β = 0 := by
    rcases hs Y (hu hY) β with he|⟨hβ,c,hc⟩
    · exact diagonal_zero he (hn _ (hp _ hY β))
    by_cases h : c = 0
    · rw [hc,h,zero_smul]
    have hm : row k a β ∈ U := (U.smul_mem_iff h).mp (hc ▸ hp _ hY β)
    have hh := hb _ hm _ (hr _ (root_neg hβ)).1
    have hl : bracket (row k a β) (row k a (-β)) ∈ U := by
      simpa only [bracket,neg_sub] using U.neg_mem hh
    exact ((hr _ hβ).2 (diagonal_zero (hd _ hβ) (hn _ hl))).elim
  ext i j
  have h := congrArg (fun m : M k => m i j) (hz (cut (a i - a j)))
  simpa [part] using h
end
end ThreeB
