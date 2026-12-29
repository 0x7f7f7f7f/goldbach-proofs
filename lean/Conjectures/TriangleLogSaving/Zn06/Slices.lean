import Conjectures.TriangleLogSaving.Zn06.Step

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace OneSide

def localized (x a j : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 2 ≤ t → f t ≠ 0 → ∃ p : ℝ, t ≤ p ∧ p ≤ t+j ∧ |x-Real.log p| ≤ 2/a

def altRow (f : ℝ → ℝ) (i : ℕ) := (-1:ℝ)^i * f (i+2)
def alt (f : ℝ → ℝ) := ∑' i : ℕ, altRow f i
def echo (v : ℝ → ℝ) (x : ℝ) := -alt (etaTerm v x)

variable {x a j : ℝ} {v f : ℝ → ℝ}

lemma Box.slice (hv : Box v (2/a)) (x : ℝ) : localized x a 0 (etaTerm v x) := by
  intro t _ ht
  exact ⟨t,le_rfl,by linarith,le_of_not_gt fun hh => ht (by simp [etaTerm,hv.supp _ hh])⟩

lemma localized.jump (h : localized x a j f) : localized x a (j+1) (jumpD f) := by
  intro t ht hf
  by_cases he : f t = 0
  · obtain ⟨p,hp,hp',hx⟩ := h (t+1) (by linarith) (by intro hz; exact hf (by simp [jumpD,he,hz]))
    exact ⟨p,by linarith,by linarith,hx⟩
  obtain ⟨p,hp,hp',hx⟩ := h t ht he
  exact ⟨p,hp,by linarith,hx⟩

lemma localized.finite (h : localized x a j f)
    {N : ℕ} (hn : Real.exp (x+2/a) ≤ N) (i : ℕ) (hi : i ∉ range N) : altRow f i = 0 := by
  have ht : (N:ℝ) ≤ i := by exact_mod_cast not_lt.mp (mt mem_range.mpr hi)
  by_cases he : f (i+2) = 0
  · simp [altRow,he]
  obtain ⟨p,hp,_,hx⟩ := h (i+2) (by simp) he
  have hx' : Real.log p ≤ x+2/a := by linarith [abs_le.mp hx]
  have hp' : 0 < p := by linarith
  have hh := Real.exp_le_exp.mpr hx'
  rw [Real.exp_log hp'] at hh
  linarith

lemma localized.sum (h : localized x a j f) : Summable (altRow f) := by
  let N := ⌈Real.exp (x+2/a)⌉₊
  exact summable_of_ne_finset_zero (h.finite (N := N) (Nat.le_ceil _))

lemma alt_step (h : localized x a j f) (hz : f 2 = 0) : alt (jumpD f) = -2*alt f := by
  have hs := h.sum
  have ht := (summable_nat_add_iff 1).mpr hs
  have he : altRow (jumpD f) = fun i => -altRow f (i+1) - altRow f i := by
    funext i
    simp only [altRow,jumpD,Nat.cast_add,Nat.cast_one,pow_succ]
    ring_nf
  have hz' : altRow f 0 = 0 := by simp [altRow,hz]
  unfold alt
  rw [he,ht.neg.tsum_sub hs,tsum_neg]
  have hh := hs.sum_add_tsum_nat_add 1
  rw [sum_range_one,hz',zero_add] at hh
  rw [hh]
  ring

lemma shell (ha : 2 ≤ a) {p : ℝ} (hp : 0 < p) (hx : |x-Real.log p| ≤ 2/a) :
    |p-Real.exp x| ≤ 4*Real.exp x/a := by
  have ha' : 0 < a := by linarith
  rw [abs_sub_comm] at hx
  have he := Real.abs_exp_sub_one_le (hx.trans ((div_le_one ha').mpr ha))
  rw [Real.exp_sub,Real.exp_log hp,div_sub_one (Real.exp_pos x).ne',abs_div,
    abs_of_pos (Real.exp_pos x),div_le_iff₀ (Real.exp_pos x)] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (by norm_num : (0:ℝ) ≤ 2)) (Real.exp_pos _).le).trans_eq
  ring

lemma localized.card (h : localized x a j f) (ha : 2 ≤ a) (hj : j ≤ 3) (s : Finset ℕ)
    (hs : ∀ i ∈ s, altRow f i ≠ 0) : (s.card:ℝ) ≤ 4+8*Real.exp x/a := by
  have ha' : 0 < a := by linarith
  rcases s.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero]; positivity
  let lo := s.min' he
  let hi := s.max' he
  have hl : lo ∈ s := s.min'_mem he
  have hr : hi ∈ s := s.max'_mem he
  have hc : s.card ≤ hi+1-lo := by
    rw [← Nat.card_Icc]
    exact card_le_card (fun i hi' => mem_Icc.mpr ⟨s.min'_le i hi',s.le_max' i hi'⟩)
  have hh : lo ≤ hi := s.min'_le _ hr
  have h₁ : (s.card:ℝ) ≤ (hi:ℝ)+1-lo := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show s.card+lo ≤ hi+1 by omega)
  obtain ⟨p,hp,hp',hx⟩ := h (lo+2) (by simp) (by
    intro hz; apply hs lo hl; simp [altRow,hz])
  obtain ⟨q,hq,hq',hy⟩ := h (hi+2) (by simp) (by
    intro hz; apply hs hi hr; simp [altRow,hz])
  rw [show 8*Real.exp x/a = 2*(4*Real.exp x/a) by ring]
  linarith [abs_le.mp (shell ha (by linarith : 0 < p) hx),
    abs_le.mp (shell ha (by linarith : 0 < q) hy)]

lemma localized.bound (h : localized x a j f) (ha : 2 ≤ a) (hj : j ≤ 3)
    {D : ℝ} (hd : 0 ≤ D) (hb : ∀ t : ℝ, 2 ≤ t → f t ≠ 0 → |f t| ≤ D) :
    |alt f| ≤ (4+8*Real.exp x/a)*D := by
  classical
  let N := ⌈Real.exp (x+2/a)⌉₊
  let s := (range N).filter (fun i => altRow f i ≠ 0)
  have he : alt f = ∑ i ∈ s, altRow f i := by
    apply tsum_eq_sum
    intro i hi
    by_cases hm : i ∈ range N
    · exact by_contra fun hh => hi (mem_filter.mpr ⟨hm,hh⟩)
    exact h.finite (Nat.le_ceil _) _ hm
  have hs (i : ℕ) (hi : i ∈ s) := (mem_filter.mp hi).2
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ s, D := by
      refine sum_le_sum fun i hi => ?_
      have hn : f (i+2) ≠ 0 := fun hh => hs i hi (by simp [altRow,hh])
      simpa [altRow,abs_mul] using hb (i+2) (by simp) hn
    _ = (s.card:ℝ)*D := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.card ha hj _ hs) hd

end OneSide
