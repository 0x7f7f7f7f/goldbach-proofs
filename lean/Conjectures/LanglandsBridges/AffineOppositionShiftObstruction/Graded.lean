import Mathlib.RingTheory.LaurentSeries

/-! Coefficients in a graded piece of the Laurent series field. -/
noncomputable section
namespace Shift
open HahnSeries
variable {k : Type} [Field k] {H d e : ℤ} {a b : k} {x y : LaurentSeries k}

structure Gr (H d : ℤ) (x : LaurentSeries k) (a : k) : Prop where
  low : ∀ n : ℤ, n * H < d → x.coeff n = 0
  atDeg : ∀ n : ℤ, n * H = d → x.coeff n = a
  supp : a ≠ 0 → ∃ n : ℤ, n * H = d

theorem Gr.zero (H d : ℤ) : Gr H d (0 : LaurentSeries k) 0 :=
  ⟨by simp, by simp, fun h => (h rfl).elim⟩

theorem Gr.lead (hH : 0 < H) (x : LaurentSeries k) :
    Gr H (x.order * H) x (x.coeff x.order) := by
  exact ⟨fun n h => coeff_eq_zero_of_lt_order ((mul_lt_mul_iff_left₀ hH).mp h),
    fun n h => congrArg x.coeff (mul_right_cancel₀ hH.ne' h), fun _ => ⟨_,rfl⟩⟩

theorem Gr.one (hH : 0 < H) : Gr H 0 (1 : LaurentSeries k) 1 := by
  simpa using Gr.lead hH (1 : LaurentSeries k)

theorem Gr.weaken (hx : Gr H d x a) (he : e < d) : Gr H e x 0 :=
  ⟨fun n h => hx.low n (h.trans he), fun n h => hx.low n (h.trans_lt he),
    fun h => (h rfl).elim⟩

theorem Gr.same (hx : Gr H d x a) (hy : Gr H d x b) : a = b := by
  by_cases h : ∃ n : ℤ, n * H = d
  · obtain ⟨n,hn⟩ := h
    exact (hx.atDeg n hn).symm.trans (hy.atDeg n hn)
  · exact (not_ne_iff.mp (mt hx.supp h)).trans (not_ne_iff.mp (mt hy.supp h)).symm

theorem Gr.notHigher (hx : Gr H d x a) (ha : a ≠ 0) (hy : Gr H e x b) : e ≤ d := by
  by_contra! h
  exact ha (hx.same (hy.weaken h))

theorem Gr.order (hx : Gr H d x a) (hne : x ≠ 0) : d ≤ x.order * H :=
  le_of_not_gt (fun h => hne (coeff_order_eq_zero.mp (hx.low _ h)))

theorem Gr.add (hx : Gr H d x a) (hy : Gr H d y b) : Gr H d (x + y) (a+b) := by
  refine ⟨fun n h => ?_,fun n h => ?_,fun h => ?_⟩
  · rw [coeff_add, hx.low n h, hy.low n h, zero_add]
  · rw [coeff_add, hx.atDeg n h, hy.atDeg n h]
  · by_cases h₀ : a = 0
    · exact hy.supp (by simpa [h₀] using h)
    · exact hx.supp h₀

theorem Gr.neg (hx : Gr H d x a) : Gr H d (-x) (-a) := by
  exact ⟨fun n h => by rw [coeff_neg, hx.low n h, neg_zero],
    fun n h => by rw [coeff_neg, hx.atDeg n h], fun h => hx.supp (neg_ne_zero.mp h)⟩

theorem Gr.sum {I : Type} (s : Finset I) {f : I → LaurentSeries k} {g : I → k}
    (h : ∀ i ∈ s, Gr H d (f i) (g i)) : Gr H d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Gr.zero (k:=k) H d)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem Gr.mul (hx : Gr H d x a) (hy : Gr H e y b) (hH : 0 < H) :
    Gr H (d + e) (x * y) (a*b) := by
  by_cases ha : a = 0
  · rw [ha, zero_mul]
    by_cases hz : x * y = 0
    · rw [hz]
      exact Gr.zero H _
    obtain ⟨h₁,h₂⟩ := ne_zero_and_ne_zero_of_mul hz
    have h₃ := (hx.order h₁).lt_of_ne (fun h => h₁
      (coeff_order_eq_zero.mp ((hx.atDeg _ h.symm).trans ha)))
    apply (Gr.lead hH (x*y)).weaken
    rw [order_mul h₁ h₂, add_mul]
    exact add_lt_add_of_lt_of_le h₃ (hy.order h₂)
  by_cases hb : b = 0
  · rw [hb, mul_zero]
    by_cases hz : x * y = 0
    · rw [hz]
      exact Gr.zero H _
    obtain ⟨h₁,h₂⟩ := ne_zero_and_ne_zero_of_mul hz
    have h₃ := (hy.order h₂).lt_of_ne (fun h => h₂
      (coeff_order_eq_zero.mp ((hy.atDeg _ h.symm).trans hb)))
    apply (Gr.lead hH (x*y)).weaken
    rw [order_mul h₁ h₂, add_mul]
    exact add_lt_add_of_le_of_lt (hx.order h₁) h₃
  have h₁ : x ≠ 0 := by rintro rfl; exact ha (hx.same (.zero _ _))
  have h₂ : y ≠ 0 := by rintro rfl; exact hb (hy.same (.zero _ _))
  have he₁ := le_antisymm (hx.order h₁) (hx.notHigher ha (.lead hH _))
  have he₂ := le_antisymm (hy.order h₂) (hy.notHigher hb (.lead hH _))
  have h := Gr.lead hH (x*y)
  rw [order_mul h₁ h₂, add_mul, ← he₁, ← he₂, coeff_mul_order_add_order, leadingCoeff_eq, leadingCoeff_eq,
    hx.atDeg _ he₁.symm, hy.atDeg _ he₂.symm] at h
  exact h

theorem Gr.mulEq {j : ℤ} (hx : Gr H d x a) (hy : Gr H e y b) (hH : 0 < H)
    (he : d + e = j) : Gr H j (x * y) (a*b) := he ▸ hx.mul hy hH

theorem Gr.cast (hH : 0 < H) (r : ℤ) :
    Gr H 0 (r : LaurentSeries k) (r : k) := by
  induction r using Int.induction_on with
  | zero => simpa using (Gr.zero (k := k) H 0)
  | succ i ih => simpa using ih.add (.one hH)
  | pred i ih => simpa [sub_eq_add_neg] using ih.add (Gr.one hH).neg

def term (H d : ℤ) (x : LaurentSeries k) : k :=
  if x.order * H = d then x.coeff x.order else 0

theorem Gr.term (hH : 0 < H) (h : x ≠ 0 → d ≤ x.order * H) :
    Gr H d x (Shift.term H d x) := by
  unfold Shift.term
  split
  · next he => exact he ▸ Gr.lead hH x
  · next he =>
    by_cases hn : x = 0
    · rw [hn]
      exact Gr.zero H _
    exact (Gr.lead hH x).weaken ((h hn).lt_of_ne (Ne.symm he))

variable {J : Type} {w : J → ℤ} {f g : J → LaurentSeries k}

def Generic (H d : ℤ) (w : J → ℤ) (f : J → LaurentSeries k) : Prop :=
  ∃ b : J → k, (∀ i, Gr H (d - w i) (f i) (b i)) ∧
    ∀ i, (b i ≠ 0 ↔ ∃ n : ℤ, n * H = d - w i)

theorem Generic.mk (hH : 0 < H)
    (h : ∀ i n, n * H ≤ d - w i → ((f i).coeff n ≠ 0 ↔ n * H = d - w i)) :
    Generic H d w f := by
  have lo (i : J) : f i ≠ 0 → d - w i ≤ (f i).order * H := by
    intro hi
    by_contra! hn
    exact hn.ne ((h i _ hn.le).mp (coeff_order_eq_zero.not.mpr hi))
  have hb (i : J) := Gr.term hH (lo i)
  refine ⟨_,hb,fun i => ⟨(hb i).supp,?_⟩⟩
  rintro ⟨n,hn⟩
  rw [← (hb i).atDeg n hn]
  exact (h i n hn.le).mpr hn

theorem Generic.smul (hf : Generic H d w f) (hH : 0 < H) (hx : x ≠ 0) :
    Generic H (d + x.order * H) w (fun i => x * f i) := by
  obtain ⟨b,hb,hne⟩ := hf
  have hm (i : J) := (Gr.lead hH x).mulEq (hb i) hH
    (j := d + x.order * H - w i) (by omega)
  refine ⟨_,hm,fun i => ⟨(hm i).supp,?_⟩⟩
  rintro ⟨n,hn⟩
  exact mul_ne_zero (coeff_order_eq_zero.not.mpr hx) ((hne i).mpr
    ⟨n - x.order,by rw [sub_mul]; omega⟩)

theorem Generic.reindex {I : Type} (hf : Generic H d w f) (σ : I → J) :
    Generic H d (fun i => w (σ i)) (fun i => f (σ i)) := by
  obtain ⟨b,hb,hne⟩ := hf
  exact ⟨fun i => b (σ i), fun i => hb (σ i), fun i => hne (σ i)⟩

theorem minimum {I : Type} [Fintype I] (w : I → ℤ) (x : I → LaurentSeries k)
    (hH : 0 < H) (hn : ∃ i, x i ≠ 0) :
    ∃ (d : ℤ) (b : I → k), (∀ i, Gr H (d + w i) (x i) (b i)) ∧ ∃ i, b i ≠ 0 := by
  classical
  let s := Finset.univ.filter (fun i => x i ≠ 0)
  have hs : s.Nonempty := by simpa [s, Finset.Nonempty] using hn
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s (fun i => (x i).order * H - w i) hs
  let d := (x j).order * H - w j
  have hb (i : I) : Gr H (d + w i) (x i) (term H (d + w i) (x i)) := by
    apply Gr.term hH
    intro hi
    exact (le_sub_iff_add_le.mp (hmin i (by simp [s,hi])))
  refine ⟨d,_,hb,j,?_⟩
  simpa [term,d,coeff_order_eq_zero] using (Finset.mem_filter.mp hj).2

end Shift
