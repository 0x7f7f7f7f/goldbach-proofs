import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic

noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

namespace Filtered

/-- A matrix with no entries below the specified increase in root height. -/
def Up (a : Fin n → Vec r) (d : ℤ) (A : Matrix (Slot r n) (Slot r n) S) : Prop :=
  ∀ l j, ht (root a l) - ht (root a j) < d → A l j = 0

variable {d b : ℤ} {A B C U V W : Matrix (Slot r n) (Slot r n) S}

theorem Up.zero : Up a d (0 : Matrix (Slot r n) (Slot r n) S) :=
  fun _ _ _ => rfl

theorem Up.lower (h : Up a d A) (hb : b ≤ d) : Up a b A :=
  fun l j he => h l j (he.trans_le hb)

theorem Up.add (h : Up a d A) (g : Up a d B) : Up a d (A + B) := by
  intro l j he
  rw [Matrix.add_apply, h l j he, g l j he, add_zero]

theorem Up.sub (h : Up a d A) (g : Up a d B) : Up a d (A - B) := by
  intro l j he
  rw [Matrix.sub_apply, h l j he, g l j he, sub_zero]

theorem Up.smul (h : Up a d A) (c : S) : Up a d (c • A) := by
  intro l j he
  rw [Matrix.smul_apply, h l j he, smul_zero]

theorem Up.mul (h : Up a d A) (g : Up a b B) : Up a (d + b) (A * B) := by
  intro l j he
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hlt : ht (root a l) - ht (root a m) < d
  · rw [h l m hlt, zero_mul]
  · rw [g m j (by omega), mul_zero]

theorem Up.prod (h : Up a 1 (A - 1)) (g : Up a 1 (B - 1)) :
    Up a 1 (A * B - 1) := by
  rw [show A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) by noncomm_ring]
  exact (h.add g).add ((h.mul g).lower (by norm_num))

/-- A and B have identity constant part. Their difference is C through height d,
and C itself has no entries of smaller height. -/
def Approx (a : Fin n → Vec r) (d : ℤ) (A B C : Matrix (Slot r n) (Slot r n) S) :=
  Up a 1 (A - 1) ∧ Up a 1 (B - 1) ∧ Up a d C ∧ Up a (d + 1) (A - B - C)

theorem Approx.diff (h : Approx a d A B C) : Up a d (A - B) := by
  have h' := (h.2.2.2.lower (show d ≤ d + 1 by omega)).add h.2.2.1
  rwa [sub_add_cancel] at h'

theorem Approx.prod (h : Approx a d A B C) (g : Approx a d U V W) :
    Approx a d (A * U) (B * V) (C + W) := by
  refine ⟨h.1.prod g.1, h.2.1.prod g.2.1, h.2.2.1.add g.2.2.1, ?_⟩
  rw [show A * U - B * V - (C + W) =
      (A - B - C) + (U - V - W) + (A - B) * (U - 1) + (B - 1) * (U - V) by
    noncomm_ring]
  have hx := h.2.1.mul g.diff
  rw [add_comm 1 d] at hx
  exact ((h.2.2.2.add g.2.2.2).add (h.diff.mul g.1)).add hx

theorem gen_up (a : Fin n → Vec r) (p : ℕ) (i : Fin n) :
    Up a (ht (a i)) (gen a S p i) := by
  intro l j hlt
  have hoff : root a l ≠ root a j + a i := by
    intro he
    rw [he, ht_add] at hlt
    omega
  cases j with
  | inl q =>
    rw [root_cart, zero_add] at hoff
    simp [gen, hoff]
  | inr z =>
    by_cases h : root a (.inr z) = -a i
    · rw [h, neg_add_cancel] at hoff
      cases l with
      | inl q => exact (hoff (root_cart a q)).elim
      | inr w => simp [gen, h]
    · simp [gen, h, hoff]

theorem step_remainder (ha : Good p a) (i : Fin n) (x : S) :
    Up a (ht (a i) + 1) (step a p i x - 1 - x • gen a S p i) := by
  intro l j hlt
  have hi := ht_pos ha i
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    step, gen, Matrix.of_apply, add_sub_cancel_left, sub_eq_zero]
  cases j with
  | inl q => simp [mul_ite, mul_comm]
  | inr z =>
    simp only
    by_cases h : root a (.inr z) = -a i
    · rw [ite_eq_left h, ite_eq_left h]
      cases l with
      | inl q => simp [mul_comm]
      | inr w =>
        have hne : root a (.inr w) ≠ a i := by
          intro he
          rw [he, h, ht_neg] at hlt
          omega
        simp [hne]
    · rw [ite_eq_right h, ite_eq_right h]
      rw [Finset.sum_eq_single_of_mem 1 (by simp)]
      · simp [mul_ite, mul_comm]
      · intro m hm hm1
        have hm2 : (1 : ℤ) < m := by
          have hm0 := (Finset.mem_Icc.mp hm).1
          omega
        have hne : root a l ≠ root a (.inr z) + m • a i := by
          intro he
          rw [he, ht_add, ht_nsmul] at hlt
          have := Int.mul_lt_mul_of_pos_right hm2 hi
          omega
        exact ite_eq_right hne

theorem step_up (ha : Good p a) (i : Fin n) (x : S) :
    Up a 1 (step a p i x - 1) := by
  have hi := ht_pos ha i
  have h := ((step_remainder ha i x).lower (show (1 : ℤ) ≤ ht (a i) + 1 by omega)).add
    (((gen_up a p i).smul x).lower (by omega))
  rwa [sub_add_cancel] at h

theorem step_approx (ha : Good p a) (i : Fin n) (x y : S) {m : ℕ}
    (he : wt a i < m → x = y) :
    Approx a m (step a p i x) (step a p i y) ((x - y) • gen a S p i) := by
  refine ⟨step_up ha i x, step_up ha i y, ?_⟩
  by_cases h : wt a i < m
  · rw [he h, sub_self, zero_smul, sub_self, sub_zero]
    exact ⟨Up.zero, Up.zero⟩
  have hi : (m : ℤ) ≤ ht (a i) := by rw [ht_wt ha]; omega
  refine ⟨((gen_up a p i).smul (x - y)).lower hi, ?_⟩
  have h' := (step_remainder ha i x).sub (step_remainder ha i y)
  rw [sub_sub_sub_comm, sub_sub_sub_cancel_right, ← sub_smul] at h'
  exact h'.lower (by omega)

theorem word_approx (ha : Good p a) (x y : Fin n → S) {m : ℕ}
    (he : ∀ i, wt a i < m → x i = y i) :
    Approx a m (word a p x) (word a p y) (∑ i, (x i - y i) • gen a S p i) := by
  suffices h : ∀ L : List (Fin n), Approx a m
      (L.map (fun i => step a p i (x i))).prod
      (L.map (fun i => step a p i (y i))).prod
      (L.map (fun i => (x i - y i) • gen a S p i)).sum by
    simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn, word] using
      h (List.ofFn fun i : Fin n => i)
  intro L
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, Approx, sub_self]
    exact ⟨Up.zero, Up.zero, Up.zero, Up.zero⟩
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (step_approx ha i (x i) (y i) (he i)).prod ih

end Filtered

theorem word_diff (ha : Good p a) (x y : Fin n → S) (l j : Slot r n) {m : ℕ}
    (he : ∀ i, wt a i < m → x i = y i)
    (hl : ht (root a l) - ht (root a j) ≤ (m : ℤ)) :
    word a p x l j - word a p y l j = ∑ i, (x i - y i) * gen a S p i l j := by
  have h := (Filtered.word_approx ha x y he).2.2.2 l j (by omega)
  simpa only [Matrix.sub_apply, sub_eq_zero, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] using h

theorem phi_diff (ha : Good p a) (x y : Fin n → S) (j : Slot r n)
    (he : ∀ i, wt a i < ow a j → x i = y i) :
    phi a p x j - phi a p y j = ∑ i, tangent a S p i j * (x i - y i) := by
  calc
    _ = ∑ l, xi a S l * ∑ i, (x i - y i) * gen a S p i l j := by
      rw [phi, phi, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : ht (root a l) = 1
      · have hb : ht (root a l) - ht (root a j) ≤ (ow a j : ℤ) := by
          rw [hl, ow]
          omega
        rw [ite_eq_left hl, ite_eq_left hl, sub_sub_sub_cancel_right, xi, ite_eq_left hl,
          one_mul, word_diff ha x y l j he hb]
      · rw [ite_eq_right hl, ite_eq_right hl, sub_zero, xi, ite_eq_right hl, zero_mul]
    _ = _ := by
      simp only [tangent, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      ring

end ECO
