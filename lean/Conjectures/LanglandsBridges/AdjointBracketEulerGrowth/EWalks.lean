import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.BoostPaths

/-! Real weighted paths. We adapt our private proof of Theorem 37.4 (Walks,
Transfer, ClosedPaths) to a general integral direction and a positive tilt.
All arguments are rechecked for Theorem 37.1. -/
noncomputable section
open scoped Classical
open ACG EIC Matrix
namespace ABEG.Passage

variable (δ : Direction)

local instance words (n : ℕ) : Fintype (NormWord n) := by
  let _ := normWord_finite n
  exact Fintype.ofFinite _

theorem psi_zero (t : ℝ) : tilt δ t 0 = 1 := by simp [tilt]

theorem psi_add (t : ℝ) (a b : EIC.L) : tilt δ t (a+b) = tilt δ t a * tilt δ t b := by
  simp [tilt,mul_add,Real.exp_add]

theorem sum_empty (g : List Letter → ℝ) : ∑ w : NormWord 0, g w.val = g [] := by
  let e : NormWord 0 := ⟨[],rfl,List.isChain_nil⟩
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · intro w _ hw
    exact (hw (Subtype.ext (List.length_eq_zero_iff.mp w.property.1))).elim

theorem H_zero (t : ℝ) : mass δ t 0 = 1 := by
  rw [mass,sum_empty (fun w => tilt δ t (weight w)),weight_nil,psi_zero]

def allM (t : ℝ) : Matrix Letter Letter ℝ :=
  Matrix.of fun i j => if Std i j then 0 else tilt δ t (wtL j)

def compM (t : ℝ) : Matrix Letter Letter ℝ :=
  Matrix.of fun i j => if Std i j then -tilt δ t (wtL j) else 0

def rowM (t : ℝ) : Matrix Letter Letter ℝ :=
  Matrix.of fun _ j => tilt δ t (wtL j)

theorem rank_one (t : ℝ) : allM δ t - compM δ t = rowM δ t := by
  ext i j
  simp only [Matrix.sub_apply,allM,compM,rowM,Matrix.of_apply]
  split <;> simp

def after (t : ℝ) (n : ℕ) (i : Letter) : ℝ :=
  ∑ w : NormWord n, if normal Std (i::w.val) then tilt δ t (weight w.val) else 0

theorem H_succ (t : ℝ) (n : ℕ) :
    mass δ t (n+1) = ∑ i : Letter, tilt δ t (wtL i) * after δ t n i := by
  rw [mass,Boost.split_cons (fun w => tilt δ t (weight w))]
  simp only [weight_cons,psi_add,after,Finset.mul_sum,mul_ite,mul_zero]

theorem after_next (t : ℝ) (n : ℕ) :
    after δ t (n+1) = allM δ t *ᵥ after δ t n := by
  funext i
  rw [after,Boost.split_cons (fun w => if normal Std (i::w) then tilt δ t (weight w) else 0)]
  change _ = ∑ j, allM δ t i j * after δ t n j
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [after, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [normal,List.isChain_cons_cons,weight_cons,psi_add,allM,Matrix.of_apply]
  by_cases h : Std i j <;> by_cases hh : List.IsChain (fun a b => ¬ Std a b) (j :: w.val) <;> simp [h,hh]

theorem after_pow (t : ℝ) (n : ℕ) (i : Letter) :
    after δ t n i = ∑ j, (allM δ t ^ n) i j := by
  induction n generalizing i with
  | zero =>
    rw [after, sum_empty (fun w => if normal Std (i::w) then tilt δ t (weight w) else 0)]
    simp [normal,weight_nil,psi_zero,Matrix.one_apply]
  | succ n ih =>
    rw [after_next,pow_succ']
    change ∑ j, allM δ t i j * after δ t n j = _
    simp_rw [ih,Finset.mul_sum,Matrix.mul_apply]
    exact Finset.sum_comm

theorem H_trace (t : ℝ) (n : ℕ) :
    mass δ t (n+1) = Matrix.trace (rowM δ t * allM δ t^n) := by
  rw [H_succ,Matrix.trace]
  simp only [after_pow,Finset.mul_sum,Matrix.diag_apply,Matrix.mul_apply,rowM,Matrix.of_apply]
  exact Finset.sum_comm

theorem rowM_mul (t : ℝ) (n : ℕ) :
    rowM δ t * allM δ t ^ n * rowM δ t = mass δ t (n+1) • rowM δ t := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul,H_trace,Matrix.trace,Finset.sum_mul,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => rfl

end ABEG.Passage
