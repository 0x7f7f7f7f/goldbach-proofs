import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Polynomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic

noncomputable section
open scoped Classical
open PowerSeries
namespace WJS

variable {k U I : Type} [Field k]

def PSeries (f : (U → k) → PowerSeries k) := ∀ d, Poly (fun x => coeff d (f x))

lemma ps_const (a : PowerSeries k) : PSeries fun _ : U → k => a := fun _ => poly_const _

lemma ps_term (w : U) (j : ℕ) : PSeries fun x : U → k => C (x w) * X ^ j := by
  intro d
  by_cases h : d = j
  · simpa only [coeff_C_mul_X_pow,ite_eq_left h] using (poly_var (k := k) w)
  · simpa only [coeff_C_mul_X_pow,ite_eq_right h] using (poly_const (U := U) (0 : k))

lemma ps_sum (s : Finset I) (f : I → (U → k) → PowerSeries k) (hf : ∀ i, PSeries (f i)) :
    PSeries fun x => ∑ i ∈ s, f i x := by
  intro d
  simp only [map_sum]
  exact poly_sum s _ fun i => hf i d

lemma PSeries.mul {f g : (U → k) → PowerSeries k} (hf : PSeries f) (hg : PSeries g) :
    PSeries fun x => f x * g x := by
  intro d
  simp only [coeff_mul]
  exact poly_sum _ _ fun p => (hf p.1).mul (hg p.2)
lemma PSeries.pow {f : (U → k) → PowerSeries k} (hf : PSeries f) (n : ℕ) :
    PSeries fun x => f x ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using (ps_const (U := U) (1 : PowerSeries k))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

def Shift (n : ℕ) (f g : PowerSeries k) (a : k) : Prop :=
  ∃ e : PowerSeries k, f = g + X^n * e ∧ constantCoeff e = a

variable {n : ℕ} {a b : k} {f g p q : PowerSeries k}

lemma shift_same (n : ℕ) (f : PowerSeries k) : Shift n f f 0 := ⟨0, by simp⟩

lemma Shift.coeff_eq (h : Shift n f g a) : coeff n f = coeff n g + a := by
  obtain ⟨e,he,rfl⟩ := h
  rw [he,map_add]
  have hc := coeff_X_pow_mul e n 0
  rw [zero_add,coeff_zero_eq_constantCoeff_apply] at hc
  rw [hc]

lemma Shift.mul (hf : Shift n f g a) (hp : Shift n p q b) :
    Shift n (f*p) (g*q) (a * constantCoeff p + constantCoeff g * b) := by
  obtain ⟨e,he,rfl⟩ := hf
  obtain ⟨d,hd,rfl⟩ := hp
  refine ⟨e*p + g*d, ?_, by rw [map_add,map_mul,map_mul]⟩
  rw [he,hd]
  ring

lemma Shift.const_mul (h : Shift n f g a) (c : PowerSeries k) :
    Shift n (c*f) (c*g) (constantCoeff c * a) := by
  simpa only [zero_mul,zero_add] using (shift_same n c).mul h

lemma Shift.pow (h : Shift n f g a) (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (d : ℕ) :
    Shift n (f^d) (g^d) (if d = 1 then a else 0) := by
  induction d with
  | zero => simpa using shift_same n (1 : PowerSeries k)
  | succ d ih =>
    cases d with
    | zero => simpa using h
    | succ d =>
      rw [pow_succ,pow_succ g]
      simpa [hf,hg] using ih.mul h

lemma shift_sum (s : Finset I) (f g : I → PowerSeries k) (a : I → k)
    (h : ∀ i, Shift n (f i) (g i) (a i)) :
    Shift n (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, a i) := by
  unfold Shift at h
  choose e he hc using h
  exact ⟨∑ i ∈ s, e i, by simp only [he,Finset.sum_add_distrib,Finset.mul_sum],
    by simp only [map_sum,hc]⟩

lemma shift_scalar (n j : ℕ) (a : k) :
    Shift n (C a * X^j) (C (if j < n then a else 0) * X^j)
      (if j = n then a else 0) := by
  rcases lt_trichotomy j n with hj|rfl|hj
  · rw [ite_eq_left hj,ite_eq_right hj.ne]
    exact shift_same _ _
  · rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    exact ⟨C a,by simp [mul_comm],by simp⟩
  · rw [ite_eq_right hj.not_gt,ite_eq_right hj.ne']
    refine ⟨C a * X^(j-n),?_,?_⟩
    · rw [map_zero,zero_mul,zero_add,mul_left_comm,← pow_add,Nat.add_sub_of_le hj.le]
    · rw [map_mul,map_pow,constantCoeff_X,zero_pow (by omega),mul_zero]

variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Sq (J k : Type) := Matrix J J k

lemma ps_list (l : List I) (F : (U → k) → I → Sq J (PowerSeries k))
    (h : ∀ i s j, PSeries fun x => F x i s j) (s j : J) :
    PSeries fun x => (l.map (F x)).prod s j := by
  induction l generalizing s with
  | nil => exact ps_const _
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.mul_apply]
    exact ps_sum _ _ fun b => (h i s b).mul (ih b)

def MShift (n : ℕ) (f g : Sq J (PowerSeries k)) (a : Sq J k) :=
  ∀ s j, Shift n (f s j) (g s j) (a s j)

lemma MShift.mul {f g p q : Sq J (PowerSeries k)} {a b : Sq J k}
    (hf : MShift n f g a) (hp : MShift n p q b)
    (hg : constantCoeff.mapMatrix g = 1) (hp' : constantCoeff.mapMatrix p = 1) :
    MShift n (f*p) (g*q) (a+b) := by
  intro s j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  have he : (a+b) s j = ∑ i, (a s i * constantCoeff (p i j) + constantCoeff (g s i) * b i j) := by
    rw [Finset.sum_add_distrib]
    change (a+b) s j = (a * constantCoeff.mapMatrix p) s j + (constantCoeff.mapMatrix g * b) s j
    rw [hp',hg,one_mul,mul_one,Matrix.add_apply]
  rw [he]
  exact shift_sum _ _ _ _ fun i => (hf s i).mul (hp i j)

lemma const_list (F : I → Sq J (PowerSeries k)) (l : List I)
    (h : ∀ i, constantCoeff.mapMatrix (F i) = 1) :
    constantCoeff.mapMatrix (l.map F).prod = 1 := by
  induction l with
  | nil => rw [List.map_nil,List.prod_nil,map_one]
  | cons i l ih => rw [List.map_cons,List.prod_cons,map_mul,h,ih,one_mul]

lemma mshift_list (l : List I) (F G : I → Sq J (PowerSeries k)) (A : I → Sq J k)
    (hs : ∀ i, MShift n (F i) (G i) (A i))
    (hf : ∀ i, constantCoeff.mapMatrix (F i) = 1)
    (hg : ∀ i, constantCoeff.mapMatrix (G i) = 1) :
    MShift n (l.map F).prod (l.map G).prod (l.map A).sum := by
  induction l with
  | nil => exact fun s j => shift_same n ((1 : Sq J (PowerSeries k)) s j)
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.sum_cons]
    exact (hs i).mul ih (hg i) (const_list F l hf)

end WJS
