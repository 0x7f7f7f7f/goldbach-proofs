import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Lift
import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Series
import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Tower

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS.Data

variable (D : Data) {k : Type} [Field k] {M : ℕ}

def step (x : Grid M D.I → k) (j : Fin M) (i : D.I) :=
  D.x (true,i) (C (x (j,i)) * X ^ j.val : PowerSeries k)
def level (x : Grid M D.I → k) (j : Fin M) := (List.ofFn (D.step x j)).prod
def g (x : Grid M D.I → k) := (List.ofFn (D.level x)).prod
def value (A : D.J → PowerSeries k) (x : Grid M D.I → k) (i : D.I) :=
  ∑ l, A l * D.g x l (.inr (false,i))
def test (A : D.J → PowerSeries k) (u : D.I → k) (i : D.I) :=
  ∑ l : D.I, ∑ b : D.J, u l * (D.E (true,l) b (.inr (false,i)) : k) * coeff 0 (A b)
def firstZero (x : Grid M D.I → k) := ∀ w, w.1.val = 0 → x w = 0

lemma level_ps (j : Fin M) (s b : D.J) :
    PSeries fun x : Grid M D.I → k => D.level x j s b := by
  simp only [level,List.ofFn_eq_map]
  apply ps_list
  intro i s b
  simp only [step,x_apply]
  exact ps_sum _ _ fun d => (ps_const _).mul ((ps_term (j,i) j.val).pow d)

lemma value_ps (A : D.J → PowerSeries k) (i : D.I) :
    PSeries fun x : Grid M D.I → k => D.value A x i := by
  simp only [value,g,List.ofFn_eq_map]
  refine ps_sum _ _ fun l => (ps_const _).mul ?_
  exact ps_list _ _ (fun j s b => D.level_ps j s b) _ _

lemma cc_high (x : Grid M D.I → k) (j : Fin M) (hj : j.val ≠ 0) :
    constantCoeff.mapMatrix (D.level x j) = 1 := by
  rw [level,List.ofFn_eq_map]
  apply const_list
  intro i
  rw [step,map_x,map_mul,map_pow,constantCoeff_X,zero_pow hj,mul_zero,x_zero]

lemma cc_g (x : Grid M D.I → k) (hM : 0 < M) :
    constantCoeff.mapMatrix (D.g x) = D.word (row x ⟨0,hM⟩) (List.finRange D.n) := by
  cases M with
  | zero => omega
  | succ M =>
    rw [g,List.ofFn_succ,List.prod_cons,map_mul,List.ofFn_eq_map]
    have h := const_list (fun j : Fin M => D.level x j.succ) (List.finRange M)
      (fun j => D.cc_high _ _ (by simp))
    rw [h,mul_one,level,List.ofFn_eq_map,map_list_prod,List.map_map,word]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply,step,D.map_x,constantCoeff_C,
      Fin.val_zero,pow_zero,mul_one,row]
    rfl

lemma cc_value (A : D.J → PowerSeries k) (x : Grid M D.I → k) (i : D.I) :
    coeff 0 (D.value A x i) =
      Matrix.vecMul (fun l => coeff 0 (A l)) (constantCoeff.mapMatrix (D.g x)) (.inr (false,i)) := by
  simp only [value,coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,Matrix.vecMul,dotProduct]
  rfl

lemma cc_first {x : Grid M D.I → k} (hx : D.firstZero x) (j : Fin M) (i : D.I) :
    constantCoeff (C (x (j,i)) * X ^ j.val : PowerSeries k) = 0 := by
  rw [map_mul,map_pow,constantCoeff_C,constantCoeff_X]
  by_cases h : j.val = 0
  · rw [hx (j,i) h,zero_mul]
  · rw [zero_pow h,mul_zero]

lemma cc_level {x : Grid M D.I → k} (hx : D.firstZero x) (j : Fin M) :
    constantCoeff.mapMatrix (D.level x j) = 1 := by
  rw [level,List.ofFn_eq_map]
  apply const_list
  intro i
  rw [step,D.map_x,D.cc_first hx,x_zero]

lemma cc_g_zero {x : Grid M D.I → k} (hx : D.firstZero x) :
    constantCoeff.mapMatrix (D.g x) = 1 := by
  rw [g,List.ofFn_eq_map]
  exact const_list _ _ (D.cc_level hx)

lemma cut_zero {x : Grid M D.I → k} (hx : D.firstZero x) (n : ℕ) :
    D.firstZero (cut x n) := by
  intro w hw
  simp [cut,hx w hw]

lemma mshift_step {x : Grid M D.I → k} (hx : D.firstZero x)
    (n : ℕ) (j : Fin M) (i : D.I) :
    MShift n (D.step x j i) (D.step (cut x n) j i)
      (if j.val = n then x (j,i) • D.ad k (.inr (true,i)) else 0) := by
  intro s b
  let f := C (x (j,i)) * X ^ j.val
  let g := C (cut x n (j,i)) * X ^ j.val
  let a := if j.val = n then x (j,i) else 0
  have h : Shift n f g a := shift_scalar _ _ _
  let r := fun d : ℕ => ((D.E (true,i) ^ d) s b / (Nat.factorial d : ℤ) : ℤ)
  have hp (d : ℕ) := (h.pow (D.cc_first hx j i) (D.cc_first (D.cut_zero hx n) j i) d).const_mul
    (r d : PowerSeries k)
  rw [step,step,D.x_apply,D.x_apply]
  have he : (if j.val = n then x (j,i) • D.ad k (.inr (true,i)) else (0 : D.Mat k)) s b =
      ∑ d ∈ Finset.range 4, constantCoeff (r d : PowerSeries k) * (if d = 1 then a else 0) := by
    rw [Finset.sum_eq_single 1]
    · by_cases h' : j.val = n <;> simp [h',a,r,mul_comm]
    · intro d _ hd; rw [ite_eq_right hd,mul_zero]
    · simp
  rw [he]
  exact shift_sum _ _ _ _ hp

def tangent (u : D.I → k) := ∑ i, u i • D.ad k (.inr (true,i))

lemma mshift_level {x : Grid M D.I → k} (hx : D.firstZero x) (n : ℕ) (j : Fin M) :
    MShift n (D.level x j) (D.level (cut x n) j)
      (if j.val = n then D.tangent (row x j) else 0) := by
  have hc {y : Grid M D.I → k} (hy : D.firstZero y) (i : D.I) :
      constantCoeff.mapMatrix (D.step y j i) = 1 := by
    rw [step,D.map_x,D.cc_first hy,x_zero]
  have h := mshift_list (List.finRange D.n) _ _ _ (D.mshift_step hx n j)
    (hc hx) (hc (D.cut_zero hx n))
  rw [← List.ofFn_eq_map,← List.ofFn_eq_map,← List.ofFn_eq_map,Fin.sum_ofFn] at h
  by_cases hj : j.val = n
  · simpa only [ite_eq_left hj,level,tangent,row] using h
  · simpa only [ite_eq_right hj,level,Finset.sum_const_zero] using h

lemma mshift_g {x : Grid M D.I → k} (hx : D.firstZero x) (n : Fin M) :
    MShift n.val (D.g x) (D.g (cut x n.val)) (D.tangent (row x n)) := by
  have h := mshift_list (List.finRange M) _ _ _ (D.mshift_level hx n.val)
    (D.cc_level hx) (D.cc_level (D.cut_zero hx n.val))
  rw [← List.ofFn_eq_map,← List.ofFn_eq_map,← List.ofFn_eq_map,Fin.sum_ofFn,
    Finset.sum_eq_single n] at h
  · simpa only [ite_true,g] using h
  · intro j _ hj; exact ite_eq_right (mt Fin.ext hj)
  · simp

lemma coeff_value (A : D.J → PowerSeries k) {x : Grid M D.I → k} (hx : D.firstZero x)
    (n : Fin M) (i : D.I) :
    coeff n.val (D.value A x i) =
    coeff n.val (D.value A (cut x n.val) i) + D.test A (row x n) i := by
  have hf (b : D.J) :=
    ((D.mshift_g hx n) b (.inr (false,i))).const_mul (A b)
  have he := (shift_sum Finset.univ _ _ _ hf).coeff_eq
  rw [value,value,he]
  congr 1
  simp only [tangent,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,ad_apply,Finset.mul_sum,
    test,E_apply,coeff_zero_eq_constantCoeff_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

end WJS.Data
