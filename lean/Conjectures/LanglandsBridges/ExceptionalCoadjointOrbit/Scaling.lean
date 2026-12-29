import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic

noncomputable section
open scoped Classical
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

private theorem gen_off_shift (a : Fin n → Vec r) (S : Type) [CommRing S] (p : ℕ)
    (i : Fin n) (l j : Slot r n) (h : root a l ≠ root a j + a i) :
    gen a S p i l j = 0 := by
  cases j with
  | inl b =>
    rw [root_cart, zero_add] at h
    simp [gen, h]
  | inr t =>
    by_cases he : root a (.inr t) = -a i
    · rw [he, neg_add_cancel] at h
      cases l with
      | inl b => exact (h (root_cart a b)).elim
      | inr z => simp [gen, he]
    · simp [gen, he, h]

theorem tangent_support (ha : Good p a) (S : Type) [CommRing S] (i : Fin n)
    (j : Slot r n) (h : wt a i ≠ ow a j) : tangent a S p i j = 0 := by
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : ht (root a l) = 1
  · rw [xi, ite_eq_left hl, one_mul]
    apply gen_off_shift
    intro he
    rw [he, ht_add, ht_wt ha] at hl
    apply h
    unfold ow
    omega
  · rw [xi, ite_eq_right hl, zero_mul]

private def ScaleEntry (s : S) (d : ℤ) (x y : S) : Prop :=
  (d < 0 → x = 0) ∧ y = s ^ d.toNat * x

private theorem ScaleEntry.zero (s : S) (d : ℤ) : ScaleEntry s d 0 0 :=
  ⟨fun _ => rfl, (mul_zero _).symm⟩

private theorem ScaleEntry.add {s x y u v : S} {d : ℤ}
    (hx : ScaleEntry s d x y) (hu : ScaleEntry s d u v) :
    ScaleEntry s d (x + u) (y + v) := by
  exact ⟨fun h => by rw [hx.1 h, hu.1 h, add_zero], by rw [hx.2, hu.2, mul_add]⟩

private theorem ScaleEntry.sum {ι : Type} {s : S} {d : ℤ} {f g : ι → S} {L : Finset ι}
    (h : ∀ i ∈ L, ScaleEntry s d (f i) (g i)) :
    ScaleEntry s d (∑ i ∈ L, f i) (∑ i ∈ L, g i) := by
  refine ⟨fun hd => Finset.sum_eq_zero fun i hi => (h i hi).1 hd, ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

private theorem ScaleEntry.mul {s x y u v : S} {d e : ℤ}
    (hx : ScaleEntry s d x y) (hu : ScaleEntry s e u v) :
    ScaleEntry s (d + e) (x * u) (y * v) := by
  rw [hx.2, hu.2]
  by_cases hd : d < 0
  · rw [hx.1 hd, mul_zero, zero_mul, zero_mul]
    exact ScaleEntry.zero _ _
  by_cases he : e < 0
  · rw [hu.1 he, mul_zero, mul_zero, mul_zero]
    exact ScaleEntry.zero _ _
  refine ⟨by omega, ?_⟩
  rw [show (d + e).toNat = d.toNat + e.toNat from by omega, pow_add]
  ring

private theorem scale_monomial (s t c : S) (w k : ℕ) (d : ℤ)
    (h : d = ↑(w * k)) :
    ScaleEntry s d (c * t ^ k) (c * (s ^ w * t) ^ k) := by
  subst d
  refine ⟨by omega, ?_⟩
  rw [Int.toNat_natCast, mul_pow, pow_mul]
  ring

private theorem scale_linear (s t c : S) (w : ℕ) (d : ℤ) (h : d = ↑w) :
    ScaleEntry s d (c * t) (c * (s ^ w * t)) := by
  simpa only [pow_one] using scale_monomial s t c w 1 d (by simpa using h)

private theorem scale_diagonal (a : Fin n → Vec r) (s : S) (l j : Slot r n) :
    ScaleEntry s (ht (root a l) - ht (root a j))
      (if l = j then 1 else 0) (if l = j then 1 else 0) := by
  by_cases h : l = j
  · subst l
    simp [ScaleEntry]
  · rw [ite_eq_right h]
    exact ScaleEntry.zero _ _

private theorem scale_step (ha : Good p a) (s t : S) (i : Fin n) (l j : Slot r n) :
    ScaleEntry s (ht (root a l) - ht (root a j))
      (step a p i t l j) (step a p i (s ^ wt a i * t) l j) := by
  simp only [step, Matrix.of_apply]
  refine ScaleEntry.add (scale_diagonal a s l j) ?_
  cases j with
  | inl b =>
    simp only
    by_cases h : root a l = a i
    · rw [ite_eq_left h, ite_eq_left h]
      apply scale_linear
      rw [h, root_cart, ht_zero, sub_zero, ht_wt ha]
    · rw [ite_eq_right h, ite_eq_right h]
      exact ScaleEntry.zero _ _
  | inr z =>
    simp only
    by_cases h : root a (.inr z) = -a i
    · rw [ite_eq_left h, ite_eq_left h]
      cases l with
      | inl b =>
        simp only
        apply scale_linear
        rw [h, root_cart, ht_neg, ht_zero, ht_wt ha]
        omega
      | inr w =>
        simp only
        by_cases hl : root a (.inr w) = a i
        · rw [ite_eq_left hl, ite_eq_left hl]
          have he : ht (root a (.inr w)) - ht (root a (.inr z)) = ↑(wt a i * 2) := by
            rw [hl, h, ht_neg, ht_wt ha]
            omega
          simpa only [one_mul] using scale_monomial s t 1 (wt a i) 2 _ he
        · rw [ite_eq_right hl, ite_eq_right hl]
          exact ScaleEntry.zero _ _
    · rw [ite_eq_right h, ite_eq_right h]
      apply ScaleEntry.sum
      intro d _
      by_cases hd : root a l = root a (.inr z) + d • a i
      · rw [ite_eq_left hd, ite_eq_left hd]
        apply scale_monomial
        rw [hd, ht_add, ht_nsmul, ht_wt ha, Nat.cast_mul]
        ring
      · rw [ite_eq_right hd, ite_eq_right hd]
        exact ScaleEntry.zero _ _

private theorem scale_word (ha : Good p a) (x : Fin n → S) (s : S) (l j : Slot r n) :
    ScaleEntry s (ht (root a l) - ht (root a j))
      (word a p x l j) (word a p (fun i => s ^ wt a i * x i) l j) := by
  suffices hs : ∀ L : List (Fin n), ∀ l j : Slot r n,
      ScaleEntry s (ht (root a l) - ht (root a j))
        ((L.map (fun i => step a p i (x i))).prod l j)
        ((L.map (fun i => step a p i (s ^ wt a i * x i))).prod l j) by
    simpa only [List.map_ofFn, Function.comp_def, word] using
      hs (List.ofFn fun i : Fin n => i) l j
  intro L
  induction L with
  | nil =>
    intro u v
    simpa only [List.map_nil, List.prod_nil, Matrix.one_apply] using scale_diagonal a s u v
  | cons i L ih =>
    intro u v
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply ScaleEntry.sum
    intro b _
    have h := (scale_step ha s (x i) i u b).mul (ih b v)
    rwa [sub_add_sub_cancel] at h

theorem phi_scale (ha : Good p a) (x : Fin n → S) (s : S) (j : Slot r n) :
    phi a p (fun i => s ^ wt a i * x i) j = s ^ ow a j * phi a p x j := by
  rw [phi, phi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : ht (root a l) = 1
  · have hw := (scale_word ha x s l j).2
    have hd := (scale_diagonal a s l j).2
    rw [h] at hw hd
    rw [ite_eq_left h, ite_eq_left h, mul_sub, ow, hw]
    exact congrArg (fun t => s ^ (1 - ht (root a j)).toNat * word a p x l j - t) hd
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

end ECO
