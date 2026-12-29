import Conjectures.LanglandsBridges.TenParameterContactChart.Terms
import Conjectures.LanglandsBridges.TenParameterContactChart.BasicTail
import Conjectures.LanglandsBridges.TenParameterContactChart.Hessian

noncomputable section
namespace TC.Calc
open MvPolynomial

variable {R : Type} [CommRing R]

def diffMon (j : Fin 57) (c : ℤ) : Mon → Terms
  | [] => []
  | k :: m =>
    (if k = j then [(c,m)] else []) ++ mul 1 [k] (diffMon j c m)

def diff (j : Fin 57) (s : Terms) : Terms :=
  s.flatMap fun t => diffMon j t.1 t.2

theorem eval_diffMon (j : Fin 57) (c : ℤ) (m : Mon) :
    (TC.Calc.eval (diffMon j c m) : A R) = (c : A R) * pderiv (.inr j) (word m) := by
  induction m with
  | nil => simp [diffMon]
  | cons k m ih =>
    rw [diffMon,eval_append,eval_mul,ih,word_cons k m,pderiv_mul]
    by_cases h : k = j
    · subst k
      simp [v]
      ring
    · simp [h,v]
      ring

theorem eval_diff (j : Fin 57) (L : Terms) :
    (TC.Calc.eval (diff j L) : A R) = pderiv (.inr j) (TC.Calc.eval L) := by
  induction L with
  | nil => simp [diff]
  | cons p L ih =>
    change TC.Calc.eval (diffMon j p.1 p.2 ++ diff j L) = _
    rw [eval_append,eval_diffMon,ih,eval_cons,map_add]
    have h : (p.1 : A R) = C (p.1 : R) := by simp
    rw [h,pderiv_C_mul]

theorem field_word (i : Fin 128) (m : Mon) :
    pderiv (.inl i) (word m : A R) = 0 := by
  induction m with
  | nil => simp
  | cons k m ih => simp [ih, v]

theorem field_eval (i : Fin 128) (L : Terms) :
    pderiv (.inl i) (TC.Calc.eval L : A R) = 0 := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [eval_cons,map_add,ih]
    have h : (z.1 : A R) = C (z.1 : R) := by simp
    rw [h,pderiv_C_mul,field_word,mul_zero,zero_add]

def linear (m : Mon) (j : Fin 57) : ℤ := if m = [j] then 1 else 0

theorem coeff_word (m : Mon) (j : Fin 57) :
    (word m : A R).coeff (Finsupp.single (.inr j) 1) = (linear m j : R) := by
  rw [← constant_diff]
  cases m with
  | nil => simp [linear]
  | cons k m =>
    rw [word_cons,pderiv_mul,map_add,map_mul,map_mul]
    cases m with
    | nil => by_cases h : k = j <;> simp [h,v,linear]
    | cons a m => simp [word_cons,v,linear]

def coefficient (L : Terms) (j : Fin 57) : ℤ :=
  (L.map fun p => p.1 * linear p.2 j).sum

theorem coeff_eval (L : Terms) (j : Fin 57) :
    (TC.Calc.eval L : A R).coeff (Finsupp.single (.inr j) 1) = (coefficient L j : R) := by
  induction L with
  | nil => simp [coefficient]
  | cons p L ih =>
    have h : (p.1 : A R) = C (p.1 : R) := by simp
    rw [eval_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,h,coeff_C_mul,coeff_word,ih]
    simp [coefficient]

end TC.Calc
