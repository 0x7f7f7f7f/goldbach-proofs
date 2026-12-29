import Conjectures.LanglandsBridges.WhittakerJetSphericalStratum.Lower

noncomputable section
open scoped Classical
namespace WJS.Data

variable (D : Data) {R : Type} [CommRing R]

structure Flip (q : D.H) (n : D.Mat R) : Prop where
  pres : D.Pres n
  cart : ∀ p s, n s (.inl p) = (if s = .inl p then 1 else 0)
    - (D.w (D.e q) p : R) * (if s = .inl q then 1 else 0)

variable {D} {q : D.H} {g n m : D.Mat R}

lemma Flip.prod_cart (hn : D.Flip q n) (f : D.Mat R) (p : D.H) (s : D.J) :
    (f * n) s (.inl p) = f s (.inl p) - (D.w (D.e q) p : R) * f s (.inl q) := by
  simp only [Matrix.mul_apply,hn.cart,mul_sub,Finset.sum_sub_distrib,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

variable [IsDomain R] [CharZero R]

lemma Flip.weight (hn : D.Flip q n) {s j : D.J} (he : n s j ≠ 0) :
    D.root j = D.refl q (D.root s) := by
  apply D.w_inj
  intro p
  rw [D.w_refl]
  apply (Int.cast_injective (α := R))
  rw [Int.cast_sub,Int.cast_mul]
  apply mul_right_cancel₀ he
  rw [D.pres_h hn.pres]
  simp only [hn.cart,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,
    mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,D.br_h,
    apply_ite (Int.cast (R := R)),Int.cast_zero,Finset.sum_ite_eq]
  ring

lemma Flip.monomial (hn : D.Flip q n) (hmn : m * n = 1) (i : D.T) :
    ∃ j : D.T, D.root (.inr j) = D.refl q (D.root (.inr i)) ∧ n (.inr j) (.inr i) ≠ 0 ∧
      ∀ s, s ≠ .inr j → n s (.inr i) = 0 := by
  obtain ⟨j,hj⟩ := D.root_exists (D.rt_refl q (D.rt_root i))
  have hz : ∀ s, s ≠ .inr j → n s (.inr i) = 0 := by
    intro s hs
    by_contra h
    exact hs (D.root_unique (by rw [hj,hn.weight h,refl_refl]))
  refine ⟨j,hj,?_,hz⟩
  have ho := congrArg (fun a : D.Mat R => a (.inr i) (.inr i)) hmn
  change (m * n) (.inr i) (.inr i) = _ at ho
  rw [Matrix.mul_apply,Finset.sum_eq_single (.inr j)] at ho
  · intro h
    simp [h] at ho
  · exact fun s _ hs => mul_eq_zero_of_right _ (hz s hs)
  · simp

lemma Flip.cross (hn : D.Flip q n) (hm : D.Flip q m) (hnm : n * m = 1)
    (hg : D.Lower g)
    (hg' : ∀ i : D.T, D.root (.inr i) = -D.e q → ∀ p, g (.inr i) (.inl p) = 0) :
    D.Lower (n * g * m) := by
  have he (s : D.J) (hs : 0 ≤ D.ht (D.root s)) (p : D.H) :
      (n * g) s (.inl p) = n s (.inl p) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (.inl p)]
    · rw [hg.diag,mul_one]
    · intro b _ hb
      by_contra h
      have h₁ := hn.weight (left_ne_zero_of_mul h)
      have h₂ := (hg.tri (right_ne_zero_of_mul h)).resolve_left hb
      rw [root_cart,ht_zero] at h₂
      cases s with
      | inl l => rw [root_cart,refl_zero] at h₁; rw [h₁,ht_zero] at h₂; omega
      | inr l =>
        have hpos := lt_of_le_of_ne hs (Ne.symm (D.ht_ne (D.rt_root l)))
        by_cases hl : D.root (.inr l) = D.e q
        · rw [hl,refl_e] at h₁
          cases b with
          | inl i => simp at h₂
          | inr i => exact (right_ne_zero_of_mul h) (hg' i h₁ p)
        · rw [h₁] at h₂
          exact (D.refl_positive q (D.rt_root l) hpos hl).not_ge h₂.le
    · simp
  have hc (p : D.H) (s : D.J) (hs : 0 ≤ D.ht (D.root s)) :
      (n * g * m) s (.inl p) = if s = .inl p then 1 else 0 := by
    rw [hm.prod_cart,he s hs,he s hs,← hm.prod_cart,hnm,Matrix.one_apply]
  refine ⟨D.pres_mul (D.pres_mul hn.pres hg.pres) hm.pres,?_,hc⟩
  rintro (p|i)
  · rw [hc p (.inl p) (by simp),ite_eq_left rfl]
  obtain ⟨j,hj,_,hz⟩ := hm.monomial hnm i
  have ha : (n*g) (.inr i) (.inr j) = n (.inr i) (.inr j) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (.inr j)]
    · rw [hg.diag,mul_one]
    · intro b _ hb
      by_contra h
      exact hb (D.root_unique ((hn.weight (left_ne_zero_of_mul h)).trans hj.symm))
    · simp
  calc
    _ = (n*m) (.inr i) (.inr i) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = .inr j
      · rw [hb,ha]
      · rw [hz b hb,mul_zero,mul_zero]
    _ = 1 := by rw [hnm]; simp

end WJS.Data
