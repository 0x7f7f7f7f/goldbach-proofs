import Mathlib.Algebra.Module.BigOperators
import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Roots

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
