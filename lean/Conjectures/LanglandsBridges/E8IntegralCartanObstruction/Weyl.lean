import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Positive

noncomputable section
open scoped Classical
namespace EIC

/-- Reflections act from the right end of the list to the left end. -/
def weyl : List I → L → L
  | [], a => a
  | i :: l, a => EIC.refl (e i) (weyl l a)

theorem weyl_nil (a : L) : weyl [] a = a := rfl

theorem weyl_cons (i : I) (l : List I) (a : L) :
    weyl (i :: l) a = EIC.refl (e i) (weyl l a) := rfl

theorem weyl_append (l m : List I) (a : L) :
    weyl (l ++ m) a = weyl l (weyl m a) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, weyl_cons, ih, weyl_cons]

theorem weyl_rt (l : List I) {a : L} (ha : Rt a) : Rt (weyl l a) := by
  induction l with
  | nil => exact ha
  | cons i l ih => exact rt_refl (rt_e i) ih

private theorem reflect_neg (a b : L) : EIC.refl a (-b) = -EIC.refl a b := by
  rw [EIC.refl, EIC.refl, ip_neg_right, neg_smul]
  abel

theorem weyl_neg (l : List I) (a : L) : weyl l (-a) = -weyl l a := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [weyl_cons, ih, reflect_neg, weyl_cons]

theorem weyl_add (l : List I) (a b : L) : weyl l (a + b) = weyl l a + weyl l b := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [weyl_cons, ih, weyl_cons, weyl_cons, EIC.refl, EIC.refl, EIC.refl,
      ip_add_right, add_smul]
    abel

private theorem reflect_twice {b : L} (hb : Rt b) (a : L) :
    EIC.refl b (EIC.refl b a) = a := by
  have he : ip b (EIC.refl b a) = -ip b a := by
    rw [EIC.refl, ip_sub_right, ip_smul_right, ip_self hb]
    omega
  rw [EIC.refl, he, EIC.refl, neg_smul]
  abel

theorem weyl_left_inv (l : List I) (a : L) : weyl l.reverse (weyl l a) = a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, weyl_append, weyl_cons, weyl_nil, weyl_cons, reflect_twice (rt_e i), ih]

theorem weyl_right_inv (l : List I) (a : L) : weyl l (weyl l.reverse a) = a := by
  simpa only [List.reverse_reverse] using weyl_left_inv l.reverse a

private theorem reflect_sub_smul (b x y : L) (z : ℤ) :
    EIC.refl b (x - z • y) = EIC.refl b x - z • EIC.refl b y := by
  rw [EIC.refl, ip_sub_right, ip_smul_right, sub_smul, mul_smul, EIC.refl, EIC.refl,
    smul_sub]
  abel

private theorem reflect_cross {b : L} (hb : Rt b) (a c : L) :
    EIC.refl a (EIC.refl b c) = EIC.refl b (EIC.refl (EIC.refl b a) c) := by
  have he : ip (EIC.refl b a) c = ip a (EIC.refl b c) := by
    rw [EIC.refl, EIC.refl, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right,
      ip_comm a b, mul_comm]
  change EIC.refl a (EIC.refl b c) =
    EIC.refl b (c - ip (EIC.refl b a) c • EIC.refl b a)
  rw [reflect_sub_smul, reflect_twice hb, he]
  rfl

/-- A positive root sent to a negative root by the inverse word
allows deletion of one letter when its reflection is prepended. -/
theorem weyl_exchange (l : List I) {b : L} (hb : Rt b) (hp : 0 < ht b)
    (hn : ht (weyl l.reverse b) < 0) :
    ∃ m : List I, m.length < l.length ∧ ∀ a : L, EIC.refl b (weyl l a) = weyl m a := by
  induction l generalizing b with
  | nil => exact False.elim (hp.not_ge (le_of_lt hn))
  | cons i l ih =>
    rw [List.reverse_cons, weyl_append, weyl_cons, weyl_nil] at hn
    by_cases he : b = e i
    · subst b
      exact ⟨l, Nat.lt_succ_self _, fun a => reflect_twice (rt_e i) (weyl l a)⟩
    · have hpos : 0 < ht (EIC.refl (e i) b) := by
        have hs := bruhatRoots.stable i (-b) (rt_neg hb)
          (by rw [ht_neg]; omega) (fun h => he (neg_injective h))
        rw [reflect_neg, ht_neg] at hs
        omega
      obtain ⟨m, hm, heq⟩ := ih (rt_refl (rt_e i) hb) hpos hn
      refine ⟨i :: m, Nat.succ_lt_succ hm, fun a => ?_⟩
      rw [weyl_cons, reflect_cross (rt_e i), heq, weyl_cons]

theorem weyl_weight_nonneg (κ : I → ℕ) (l : List I)
    (h : ∀ i : I, 0 ≤ wt κ (weyl l (e i))) {a : L} (ha : Rt a) (hp : 0 < ht a) :
    0 ≤ wt κ (weyl l a) := by
  let f : L →+ ℤ := AddMonoidHom.mk' (fun x => wt κ (weyl l x))
    (fun x y => by rw [weyl_add, wt_add])
  have ha' : ∑ i, a i • e i = a := by
    funext j
    simp [Finset.sum_apply, e, mul_ite]
  change 0 ≤ f a
  conv_rhs => rw [← ha', map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  exact mul_nonneg (rt_pos ha hp i) (h i)

private theorem simple_self (i : I) : EIC.refl (e i) (e i) = -e i := by
  rw [EIC.refl, ip_self (rt_e i), two_smul]
  abel

/-- Two dominant weights in the same Weyl orbit agree. -/
theorem weyl_chamber (κ : I → ℕ) (l : List I) (h : ∀ i : I, 0 ≤ wt κ (weyl l (e i)))
    (a : L) : wt κ (weyl l a) = wt κ a := by
  suffices aux : ∀ n : ℕ, ∀ w : List I, w.length < n →
      (∀ i : I, 0 ≤ wt κ (weyl w (e i))) → wt κ (weyl w a) = wt κ a from
    aux _ l (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intro w hw; omega
  | succ n ih =>
    intro w hw hwpos
    cases w with
    | nil => rfl
    | cons i v =>
      rw [List.length_cons] at hw
      have hr := weyl_rt v.reverse (rt_e i)
      rcases lt_or_gt_of_ne (bruhatRoots.ht_ne _ hr) with hn | hp
      · obtain ⟨m, hm, he⟩ := weyl_exchange v (rt_e i) (by rw [ht_e]; omega) hn
        rw [weyl_cons, he a]
        refine ih m (by omega) (fun j => ?_)
        rw [← he (e j)]
        exact hwpos j
      · have hpos := weyl_weight_nonneg κ (i :: v) hwpos hr hp
        rw [weyl_cons, weyl_right_inv, simple_self, wt_neg, wt_e] at hpos
        have hz : (κ i : ℤ) = 0 := by omega
        have he (b : L) : wt κ (weyl (i :: v) b) = wt κ (weyl v b) := by
          rw [weyl_cons, EIC.refl, sub_eq_add_neg, wt_add, wt_neg, wt_smul, wt_e, hz]
          simp
        rw [he a]
        refine ih v (by omega) (fun j => ?_)
        rw [← he (e j)]
        exact hwpos j

end EIC
