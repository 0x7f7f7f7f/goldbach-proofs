import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FactorTest
-- SPDX-License-Identifier: Apache-2.0

/- Weights that can be tested on every terminal interval. The cost
is multiplied by the normalized bound of the test, so the same
calculation covers minor arcs and the order-three dual. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

structure Tested (L U T : ℕ) (C : ℝ) (f : ℕ → ℂ) : Prop where
  cost : 0 ≤ C
  bound : ∀ {g : ℕ → ℂ} {ε : ℝ}, StripTest U T g ε → ∀ l ≥ L,
    ‖∑ n ∈ Icc l U, f n * g n‖ ≤ C * (ε*U)

def clip (l h : ℕ) (f : ℕ → ℂ) (n : ℕ) := if n ∈ Icc l h then f n else 0

variable {L U T : ℕ} {C D ε : ℝ} {f g w : ℕ → ℂ}

lemma terminal_clip (l h i U : ℕ) (f g : ℕ → ℂ) :
    (∑ n ∈ Icc i U, clip l h f n * g n) =
    (∑ n ∈ Icc (max l i) U, f n*g n) -
      ∑ n ∈ Icc (max (h+1) (max l i)) U, f n*g n := by
  have he : (Icc i U).filter (fun n => n ∈ Icc l h) =
      Icc (max l i) U \ Icc (max (h+1) (max l i)) U := by
    ext n
    simp only [mem_filter,mem_sdiff,mem_Icc]
    omega
  simp only [clip,ite_mul,zero_mul,← sum_filter,he]
  exact sum_sdiff_eq_sub (fun n hn => by
    have := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega,this.2⟩)

lemma Tested.mono (hf : Tested L U T C f) (h : C ≤ D) : Tested L U T D f :=
  ⟨hf.cost.trans h, fun hs l hl => (hf.bound hs l hl).trans
    (mul_le_mul_of_nonneg_right h (mul_nonneg hs.nonneg (Nat.cast_nonneg _)))⟩

lemma Tested.clip (hf : Tested L U T C f) (l h : ℕ) : Tested L U T (2*C) (clip l h f) := by
  refine ⟨mul_nonneg (by norm_num) hf.cost,?_⟩
  intro g ε hs i hi
  rw [terminal_clip]
  exact (norm_sub_le _ _).trans ((add_le_add (hf.bound hs _ (by omega))
    (hf.bound hs _ (by omega))).trans_eq (by ring))

lemma Tested.sub (hf : Tested L U T C f) (hw : Tested L U T D w) :
    Tested L U T (C+D) (fun n => f n - w n) := by
  refine ⟨add_nonneg hf.cost hw.cost,?_⟩
  intro g ε hs l hl
  simp only [sub_mul,sum_sub_distrib,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf.bound hs l hl) (hw.bound hs l hl))

lemma Tested.mix {ι : Type} (s : Finset ι) {F : ι → ℕ → ℂ} (β : ι → ℂ)
    (hf : ∀ i ∈ s, Tested L U T C (F i)) :
    Tested L U T ((∑ i ∈ s, ‖β i‖)*C) (fun n => ∑ i ∈ s, β i * F i n) := by
  constructor
  · rw [sum_mul]
    exact sum_nonneg fun i hi => mul_nonneg (norm_nonneg _) (hf i hi).cost
  intro g ε hs l hl
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sum,norm_mul]
  exact mul_le_mul_of_nonneg_left ((hf i hi).bound hs l hl) (norm_nonneg _)

lemma tested_mang (ht : 0 < T) (hl : T < L) (hu : 1 < U) :
    Tested L U T ((3 + toll U)*Real.log U) mang := by
  have h1 := toll_one U
  have h2 := Real.log_pos (show (1:ℝ) < U by exact_mod_cast hu)
  exact ⟨mul_nonneg (by linarith) h2.le,fun hs _ hi => hs.mangoldt ht (hl.trans_le hi) hu⟩

lemma tested_conv (ht : 0 < T) (hl : 0 < L) (hC : 0 < C) (hD : 0 < D)
    (hf : ∀ a ≤ U, ‖f a‖ ≤ C) (hw : ∀ b ≤ U, ‖w b‖ ≤ D)
    (hf0 : ∀ a < T, f a = 0) (hw0 : ∀ b < T, w b = 0) :
    Tested L U T (toll U * C * D) (conv f w) :=
  ⟨mul_nonneg (mul_nonneg (zero_le_one.trans (toll_one U)) hC.le) hD.le,
    fun hs _ hi => restricted_typeII hs ht hC hD hf hw hf0 hw0 (hl.trans_le hi)⟩

def divWeight (f : ℕ → ℂ) (n : ℕ) := ∑ d ∈ n.divisors, f d

lemma divWeight_eq (f : ℕ → ℂ) (n : ℕ) : divWeight f n = conv f (fun _ => 1) n := by
  simp only [conv,mul_one]
  exact (Nat.sum_divisorsAntidiagonal (fun d _ => f d)).symm

lemma divWeight_split {n A : ℕ} (hf : ∀ d > A, f d = 0) (hn : T*A ≤ n) :
    divWeight f n =
      conv (restrict f T) (fun _ => 1) n +
      conv (fun d => if T < d then f d else 0) (fun b => if T ≤ b then 1 else 0) n := by
  rw [divWeight_eq,conv,conv,conv,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  by_cases h : p.1 ≤ T
  · simp [restrict,h,not_lt.mpr h]
  by_cases ha : p.1 ≤ A
  · have ht : T ≤ p.2 := by
      by_contra! ht
      have hx : p.1*p.2 < A*T :=
        (Nat.mul_le_mul_right _ ha).trans_lt (Nat.mul_lt_mul_of_pos_left ht
          ((Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)).trans_le ha))
      rw [(Nat.mem_divisorsAntidiagonal.mp hp).1,Nat.mul_comm A T] at hx
      exact hx.not_ge hn
    simp [restrict,h,lt_of_not_ge h,ht]
  simp [restrict,h,hf _ (lt_of_not_ge ha)]

lemma tested_divWeight {A : ℕ} (ht : 0 < T) (hl : 0 < L) (hL : T*A ≤ L)
    (hC : 0 < C) (hf : ∀ a ≤ U, ‖f a‖ ≤ C) (hf0 : ∀ d > A, f d = 0) :
    Tested L U T ((1 + toll U)*C) (divWeight f) := by
  have hu := zero_lt_one.trans_le (toll_one U)
  refine ⟨by positivity,?_⟩
  intro g ε hs i hi
  have h1 := hs.typeI (α:=restrict f T) (β:=fun _ => 1) ht hC one_pos
    (fun a _ ha => by unfold restrict; split; exact hf _ ha;simpa using hC.le)
    (fun l h _ _ _ => by simp [variation])
    (fun a h _ => by simp [restrict,not_le.mpr ((Nat.le_self_pow (by decide : 2 ≠ 0) T).trans_lt h)])
    (hl.trans_le hi)
  have h2 := restricted_typeII (α:=fun d => if T < d then f d else 0)
    (β:=fun b => if T ≤ b then 1 else 0) hs ht hC one_pos
    (fun a ha => by split;exact hf _ ha;simpa using hC.le) (fun b _ => by split <;> simp)
    (fun a ha => by simp [not_lt.mpr ha.le]) (fun b hb => by simp [not_le.mpr hb]) (hl.trans_le hi)
  rw [sum_congr rfl (fun n hn => congrArg (· * g n)
    (divWeight_split hf0 (hL.trans (hi.trans (mem_Icc.mp hn).1))))]
  simp only [add_mul,sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end Conjectures.Goldbach.Maynard11over21.Single
