import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Brackets

/-!
The lower unipotent group is recognized by its Cartan columns.
We work over an integral lift so distinct weights remain distinct.
-/

noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R : Type} [CommRing R]

structure Lower (g : D.Mat R) : Prop where
  pres : D.Pres g
  diag : ∀ i, g i i = 1
  cart : ∀ q b, 0 ≤ D.ht (D.root b) → g b (.inl q) = if b = .inl q then 1 else 0

lemma lower_one : D.Lower (1 : D.Mat R) :=
  ⟨D.pres_one,fun i => by simp,fun q b _ => Matrix.one_apply⟩

variable {D} {g f : D.Mat R}

lemma Lower.hEq (hg : D.Lower g) (q : D.H) (j s : D.J) :
    ((D.w (D.root j) q - D.w (D.root s) q : ℤ) : R) * g s j =
      ∑ b ∈ Finset.univ.filter (fun b => D.ht (D.root b) < 0),
        g b (.inl q) * ∑ t, (D.br b t s : R) * g t j := by
  rw [Int.cast_sub,sub_mul,D.pres_h hg.pres]
  let F := fun b => g b (.inl q) * ∑ t, (D.br b t s : R) * g t j
  have hi : (∑ b ∈ Finset.univ.filter (fun b => ¬ D.ht (D.root b) < 0), F b) =
      (D.w (D.root s) q : R) * g s j := by
    rw [Finset.sum_eq_single (.inl q)]
    · simp only [F,hg.diag,one_mul,D.br_h,apply_ite (Int.cast (R := R)),Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    · intro b hb he
      have hp := le_of_not_gt (Finset.mem_filter.mp hb).2
      simp only [F,hg.cart _ _ hp,ite_eq_right he,zero_mul]
    · simp
  rw [← hi]
  exact sub_eq_of_eq_add ((Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun b => D.ht (D.root b) < 0) F).symm)

variable [IsDomain R] [CharZero R]

lemma Lower.step (hg : D.Lower g) {j s : D.J} (he : g s j ≠ 0) (hne : s ≠ j) :
    ∃ b t : D.J, D.ht (D.root b) < 0 ∧ D.root s = D.root b + D.root t ∧ g t j ≠ 0 := by
  have hw : D.root j ≠ D.root s := by
    intro hw
    cases j with
    | inl i =>
      exact he (by rw [hg.cart _ _ (by rw [← hw];simp), ite_eq_right hne])
    | inr i => exact hne (D.root_unique hw.symm)
  obtain ⟨q,hq⟩ := not_forall.mp (mt D.w_inj hw)
  have hsum := mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hq) :
    ((D.w (D.root j) q - D.w (D.root s) q : ℤ) : R) ≠ 0) he
  rw [hg.hEq] at hsum
  obtain ⟨b,hb,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hn)
  exact ⟨b,t,(Finset.mem_filter.mp hb).2,D.br_ht _ _ _
    (Int.cast_ne_zero.mp (left_ne_zero_of_mul ht)),right_ne_zero_of_mul ht⟩

lemma Lower.support (hg : D.Lower g) (l : D.H → ℤ) (hl : ∀ i, 0 ≤ D.deg l (D.e i))
    (s j : D.J) (hs : g s j ≠ 0) :
    s = j ∨ D.ht (D.root s) < D.ht (D.root j) ∧ D.deg l (D.root s) ≤ D.deg l (D.root j) := by
  let ok := fun t => t = j ∨ D.ht (D.root t) < D.ht (D.root j) ∧
    D.deg l (D.root t) ≤ D.deg l (D.root j)
  let F := Finset.univ.filter fun t => g t j ≠ 0 ∧ ¬ ok t
  by_contra h
  have hF : F.Nonempty := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,h⟩⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image F (fun t => D.ht (D.root t)) hF
  obtain ⟨hu₁,hu₂⟩ := (Finset.mem_filter.mp hu).2
  obtain ⟨b,t,hb,he,ht⟩ := hg.step hu₁ (fun he => hu₂ (Or.inl he))
  have hlt : D.ht (D.root u) < D.ht (D.root t) := by rw [he,ht_add]; omega
  have ht' : ok t := by
    by_contra hn
    exact hlt.not_ge (hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hn⟩))
  have hn : D.deg l (D.root b) ≤ 0 := by
    cases b with
    | inl i => simp
    | inr i =>
      have hi := D.deg_pos l hl (D.rt_neg (D.rt_root i)) (by rw [ht_neg];omega)
      rwa [deg_neg,neg_nonneg] at hi
  apply hu₂
  right
  have hle : D.deg l (D.root u) ≤ D.deg l (D.root t) := by rw [he,deg_add];omega
  rcases ht' with rfl|⟨ht₁,ht₂⟩
  · exact ⟨hlt,hle⟩
  · exact ⟨hlt.trans ht₁,hle.trans ht₂⟩

lemma Lower.tri (hg : D.Lower g) {s j : D.J} (he : g s j ≠ 0) :
    s = j ∨ D.ht (D.root s) < D.ht (D.root j) :=
  (hg.support 0 (by simp [deg]) s j he).imp_right And.left

lemma Lower.mul (hg : D.Lower g) (hf : D.Lower f) : D.Lower (g*f) := by
  refine ⟨D.pres_mul hg.pres hf.pres,?_,?_⟩
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hg.diag,hf.diag,one_mul]
    · intro j _ hji
      by_contra h
      exact lt_asymm ((hg.tri (left_ne_zero_of_mul h)).resolve_left (Ne.symm hji))
        ((hf.tri (right_ne_zero_of_mul h)).resolve_left hji)
    · simp
  · intro q b hb
    rw [Matrix.mul_apply,Finset.sum_eq_single (.inl q)]
    · rw [hf.diag,mul_one,hg.cart _ _ hb]
    · intro j _ hj
      by_contra h
      have hn := (hf.tri (right_ne_zero_of_mul h)).resolve_left hj
      rw [root_cart,ht_zero] at hn
      rcases hg.tri (left_ne_zero_of_mul h) with rfl|hb'
      · exact hn.not_ge hb
      · exact (hb'.trans hn).not_ge hb
    · simp

lemma Lower.simple (hg : D.Lower g) (q : D.H) {i j : D.T}
    (hi : D.root (.inr i) = D.e q) (hj : D.root (.inr j) = -D.e q) (p : D.H) :
    g (.inr j) (.inl p) + (D.w (D.e q) p : R) * g (.inl q) (.inr i) = 0 := by
  have h := hg.hEq p (.inr i) (.inl q)
  rw [root_cart,w_zero,sub_zero,hi,Finset.sum_eq_single (.inr j)] at h
  · rw [Finset.sum_eq_single (.inr i)] at h
    · rw [D.br_opp (show D.root (.inr i) = -D.root (.inr j) by rw [hi,hj,neg_neg]),
        hj,D.cor_neg_e,ite_eq_left rfl,Int.cast_neg,Int.cast_one,hg.diag,mul_one,mul_neg_one] at h
      rw [h,add_neg_cancel]
    · intro t _ ht
      by_cases hb : D.br (.inr j) t (.inl q) = 0
      · simp [hb]
      have he := D.br_ht _ _ _ hb
      rw [root_cart,hj] at he
      exact False.elim (ht (D.root_unique (by rw [hi]; exact (neg_add_eq_zero.mp he.symm).symm)))
    · simp
  · intro b hb hne
    have hneg := (Finset.mem_filter.mp hb).2
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun t _ => ?_
    by_contra hbad
    have he := D.br_ht _ _ _ (Int.cast_ne_zero.mp (left_ne_zero_of_mul hbad))
    rw [root_cart] at he
    have he' := congrArg D.ht he
    rw [ht_zero,ht_add] at he'
    rcases hg.tri (right_ne_zero_of_mul hbad) with rfl|hlt
    · apply hne
      apply D.root_unique
      rw [hj]
      rw [hi] at he
      exact eq_neg_of_add_eq_zero_left he.symm
    · rw [hi,ht_e] at hlt
      omega
  · simp [hj]

end WJS.Data
