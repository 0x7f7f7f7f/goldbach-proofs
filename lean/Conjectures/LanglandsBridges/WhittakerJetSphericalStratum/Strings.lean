import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Lengths
import Mathlib.Data.Nat.Choose.Basic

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
