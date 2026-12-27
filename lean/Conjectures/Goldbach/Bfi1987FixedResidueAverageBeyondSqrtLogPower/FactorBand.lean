import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FactorBox
-- SPDX-License-Identifier: Apache-2.0

/- A single dyadic partition on the smaller variable. No gaps at the
diagonal, and no restriction on the relative lengths of the factors. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High Sampling.Arc
open scoped BigOperators Classical

structure StripTest (U T : ℕ) (g : ℕ → ℂ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  small : ∀ a : ℕ, 1 ≤ a → a ≤ T^2 → ∀ l h : ℕ, h ≤ U →
    ‖∑ b ∈ Icc l h, g (a*b)‖ ≤ ε*U/T^2
  big : ∀ A : ℕ, T ≤ A → A*A ≤ U → ProductTest A (U/A+1) g ε

def depth (U : ℕ) := Nat.log 2 U + 1

def toll (U : ℕ) : ℝ := (depth U : ℝ) * fee (U+1) * 8

variable {L U T : ℕ} {g α β : ℕ → ℂ} {ε W V : ℝ}

lemma fee_one {q : ℕ} (hq : 0 < q) : 1 ≤ fee q := by
  have h := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)
  unfold fee
  linarith

lemma fee_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : fee a ≤ fee b := by
  unfold fee
  gcongr

lemma toll_one (U : ℕ) : 1 ≤ toll U := by
  have h : (1:ℝ) ≤ depth U := by exact_mod_cast (Nat.le_add_left 1 (Nat.log 2 U))
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h (fee_one (by omega))) (by norm_num)

lemma depth_cover (U T : ℕ) (ht : 0 < T) : U < T*2^depth U :=
  (Nat.lt_pow_succ_log_self one_lt_two U).trans_le (Nat.le_mul_of_pos_left _ ht)

lemma split_Ico (F : ℕ → ℂ) (T D : ℕ) :
    (∑ a ∈ Ico T (T*2^D), F a) =
      ∑ i ∈ range D, ∑ a ∈ Ico (T*2^i) (2*(T*2^i)), F a := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ,← ih,show T*2^(D+1) = 2*(T*2^D) by ring]
    exact (sum_Ico_consecutive F (Nat.le_mul_of_pos_right _ (by positivity)) (by omega)).symm

lemma triangle_zero (α β g : ℕ → ℂ) {a L U k : ℕ} (ha : 0 < a) (hs : U < a*a) :
    triangle L U k α β g a = 0 := by
  have hb : U/a < a := (Nat.div_lt_iff_lt_mul ha).mpr hs
  rw [triangle,Ico_eq_empty_of_le (by omega),sum_empty]

lemma triangle_range (g β : ℕ → ℂ) {k : ℕ} (ht : 0 < T)
    (hα : ∀ a < T, α a = 0) :
    (∑ a ∈ Icc 1 U, triangle L U k α β g a) =
      ∑ i ∈ range (depth U), ∑ a ∈ Ico (T*2^i) (2*(T*2^i)), triangle L U k α β g a := by
  rw [← split_Ico]
  have hu := depth_cover U T ht
  have he : ∑ a ∈ Icc 1 U, triangle L U k α β g a =
      ∑ a ∈ Ico 1 (T*2^depth U), triangle L U k α β g a := by
    refine sum_subset (fun a h => mem_Ico.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans_lt hu⟩) ?_
    intro a ha hna
    have h := mem_Ico.mp ha
    have hh : U < a := lt_of_not_ge (fun hl => hna (mem_Icc.mpr ⟨h.1,hl⟩))
    exact triangle_zero _ _ _ h.1 (hh.trans_le (Nat.le_mul_of_pos_right _ h.1))
  rw [he]
  symm
  refine sum_subset (fun a h => mem_Ico.mpr ⟨ht.trans_le (mem_Ico.mp h).1,(mem_Ico.mp h).2⟩) ?_
  intro a ha hna
  have hh : a < T := lt_of_not_ge (fun h => hna (mem_Ico.mpr ⟨h,(mem_Ico.mp ha).2⟩))
  simp [triangle,hα a hh]

lemma size_box {A : ℕ} (ha : 0 < A) (hu : A*A ≤ U) :
    A ≤ U/A+1 ∧ U ≤ A*(U/A+1) ∧ A*(U/A+1) ≤ 2*U := by
  have h1 := (Nat.le_div_iff_mul_le ha).mpr hu
  have h2 : U < (U/A+1)*A := (Nat.div_lt_iff_lt_mul ha).mp (by omega)
  have h3 := Nat.mul_div_le U A
  have h4 := (Nat.le_mul_of_pos_right A ha).trans hu
  rw [Nat.mul_comm _ A] at h2
  rw [Nat.mul_add,Nat.mul_one] at h2 ⊢
  omega

lemma StripTest.block (hs : StripTest U T g ε) (ht : 0 < T)
    (hW : 0 < W) (hV : 0 < V) (hα : ∀ a, ‖α a‖ ≤ W)
    (hβ : ∀ b, ‖β b‖ ≤ V) (L k : ℕ) {A : ℕ} (hA : T ≤ A) :
    ‖∑ a ∈ Ico A (2*A), triangle L U k α β g a‖ ≤
      W * V * (fee (U+1) * (4*U*ε)) := by
  have ha := ht.trans_le hA
  have he := hs.nonneg
  have hf := zero_lt_one.trans_le (fee_one (Nat.succ_pos U))
  by_cases hu : A*A ≤ U
  · have hv (a) (ha' : a ∈ Ico A (2*A)) : U/a+1 ≤ U/A+1 :=
      Nat.succ_le_succ (Nat.div_le_div_left (mem_Ico.mp ha').1 ha)
    refine ((hs.big A hA hu).weighted ha (Nat.succ_pos _) hW hV (fun a _ => hα a) hβ
      (fun a => max (a+k) (lower L a)) (fun a => U/a+1) hv).trans ?_
    have f : 0 ≤ fee (U/A+1) := zero_le_one.trans (fee_one (Nat.succ_pos _))
    have h : (2:ℝ)*A*((U/A+1:ℕ):ℝ) ≤ 4*U := by
      have hi : (A:ℝ)*((U/A+1:ℕ):ℝ) ≤ 2*U := by exact_mod_cast (size_box ha hu).2.2
      linarith
    have hm := fee_mono (Nat.succ_pos (U/A)) (Nat.succ_le_succ (Nat.div_le_self U A))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hm (mul_le_mul_of_nonneg_right h he) (by positivity) hf.le) (by positivity)
  have hz (a) (ha' : a ∈ Ico A (2*A)) : triangle L U k α β g a = 0 :=
    triangle_zero _ _ _ (ha.trans_le (mem_Ico.mp ha').1)
      ((lt_of_not_ge hu).trans_le (Nat.mul_le_mul (mem_Ico.mp ha').1 (mem_Ico.mp ha').1))
  rw [sum_eq_zero hz,norm_zero]
  positivity

lemma StripTest.half (hs : StripTest U T g ε) (ht : 0 < T)
    (hW : 0 < W) (hV : 0 < V) (hα : ∀ a, ‖α a‖ ≤ W)
    (hβ : ∀ b, ‖β b‖ ≤ V) (hc : ∀ a < T, α a = 0) (L k : ℕ) :
    ‖∑ a ∈ Icc 1 U, triangle L U k α β g a‖ ≤ (toll U/2) * W*V*(ε*U) := by
  rw [triangle_range g β ht hc]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (s:=range (depth U)) (fun i _ =>
    hs.block ht hW hV hα hβ L k (Nat.le_mul_of_pos_right T (by positivity : 0 < 2^i)))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,toll]
  ring

lemma StripTest.typeII (hs : StripTest U T g ε) (ht : 0 < T)
    (hW : 0 < W) (hV : 0 < V) (hα : ∀ a, ‖α a‖ ≤ W)
    (hβ : ∀ b, ‖β b‖ ≤ V) (h1 : ∀ a < T, α a = 0) (h2 : ∀ b < T, β b = 0)
    (hl : 0 < L) :
    ‖∑ n ∈ Icc L U, conv α β n * g n‖ ≤ toll U*W*V*(ε*U) := by
  rw [conv_triangles hl]
  refine (norm_add_le _ _).trans ((add_le_add (hs.half ht hW hV hα hβ h1 L 0)
    (hs.half ht hV hW hβ hα h2 L 1)).trans_eq ?_)
  ring

end Conjectures.Goldbach.Maynard11over21.Single
