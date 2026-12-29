import Conjectures.LanglandsBridges.TenParameterContactChart.Lower

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC

variable {I A : Type*} [CommRing A]

-- Recursion through earlier variables does not require any ordering of ties.
private theorem solve {B : Type*} [Zero B] (rank : I → ℕ) (T : I → (I → B) → B)
    (ht : ∀ i f g, (∀ j, rank j < rank i → f j = g j) → T i f = T i g) :
    ∃ f, ∀ i, f i = T i f := by
  let wf := (measure rank).wf
  let step : (i : I) → ((j : I) → (measure rank).rel j i → B) → B :=
    fun i rec => T i (fun j => if h : rank j < rank i then rec j h else 0)
  let f := wf.fix (C := fun _ => B) step
  refine ⟨f,fun i => ?_⟩
  change wf.fix step i = _
  rw [WellFounded.fix_eq]
  apply ht
  intro j hj
  dsimp only [step]
  rw [dite_eq_left hj]

theorem triangular_inverse (wt : I → ℕ) (S : Set I) (F : I → MvPolynomial I A)
    (hfix : ∀ j, j ∉ S → F j = X j)
    (htri : ∀ j ∈ S, ∃ (u : A) (p : MvPolynomial I A),
      IsUnit u ∧ F j = C u * X j + p ∧ Lower wt S (wt j) p) :
    ∃ G : I → MvPolynomial I A, ∀ j, bind₁ F (G j) = X j ∧ bind₁ G (F j) = X j := by
  have hdata : ∀ j, ∃ (u : Aˣ) (p : MvPolynomial I A), F j = C (u : A) * X j + p ∧
      Lower wt S (wt j) p ∧ (j ∉ S → p = 0) := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨_,p,⟨u,rfl⟩,he,hp⟩ := htri j hj
      exact ⟨u,p,he,hp,fun h => False.elim (h hj)⟩
    · exact ⟨1,0,by simp [hfix j hj],Lower.zero wt S _,fun _ => rfl⟩
  choose u p hf hp hz using hdata
  let rank := fun j => if j ∈ S then wt j + 1 else 0
  have hs (i : I) (f g : I → MvPolynomial I A) (he : ∀ j, rank j < rank i → f j = g j) :
      bind₁ f (p i) = bind₁ g (p i) := by
    by_cases hi : i ∈ S
    · apply (hp i).bind_eq
      intro j hj
      apply he
      simp only [rank,ite_eq_left hi]
      split <;> simp_all only [not_true_eq_false,false_or] <;> omega
    · simp only [hz i hi,map_zero]
  let T := fun i f => C (↑(u i)⁻¹ : A) * (X i - bind₁ f (p i))
  have ht : ∀ i f g, (∀ j, rank j < rank i → f j = g j) → T i f = T i g := by
    intro i f g he
    unfold T
    rw [hs i f g he]
  obtain ⟨G,hG⟩ := solve rank T ht
  have hg (i : I) : G i = C (↑(u i)⁻¹ : A) * (X i - bind₁ G (p i)) := hG i
  have hleft (i : I) : bind₁ F (G i) = X i := by
    induction i using (measure rank).wf.induction with
    | h i ih =>
      have he : bind₁ F (bind₁ G (p i)) = p i := by
        rw [bind₁_bind₁,hs i _ X ih,bind₁_X_left]
        rfl
      rw [hg i,map_mul,bind₁_C_right,map_sub,bind₁_X_right,he,hf i,add_sub_cancel_right,
        ← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  refine ⟨G,fun i => ⟨hleft i,?_⟩⟩
  rw [hf i,map_add,map_mul,bind₁_C_right,bind₁_X_right,hg i,← mul_assoc,← map_mul,
    Units.mul_inv,map_one,one_mul,sub_add_cancel]

variable [Fintype I]

theorem triangular_inverse_of_hom (wt : I → ℕ) (S : Set I) (F : I → MvPolynomial I A)
    (hpos : ∀ i, 0 < wt i) (hfix : ∀ j, j ∉ S → F j = X j)
    (hh : ∀ j ∈ S, Hom wt (F j) 0 (wt j))
    (hu : ∀ j ∈ S, IsUnit ((F j).coeff (Finsupp.single j 1)))
    (hz : ∀ j ∈ S, ∀ i ∈ S, i ≠ j → wt i = wt j → (F j).coeff (Finsupp.single i 1) = 0) :
    ∃ G : I → MvPolynomial I A, ∀ j, bind₁ F (G j) = X j ∧ bind₁ G (F j) = X j := by
  apply triangular_inverse wt S F hfix
  intro j hj
  let u := (F j).coeff (Finsupp.single j 1)
  refine ⟨u,F j - C u * X j,hu j hj,(add_sub_cancel _ _).symm,?_⟩
  have hp := (hh j hj).sub ((Hom.C wt u 0).trans (Hom.X wt j))
  rw [← Nat.sub_zero (wt j)]
  apply hp.lower_of_coeff hpos S
  intro i hi he
  rw [coeff_sub,coeff_C_mul]
  by_cases hij : i = j
  · subst i
    rw [coeff_X_same,mul_one]
    exact sub_self _
  have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := by
    intro h
    have := DFunLike.congr_fun h j
    simp [Finsupp.single_eq_of_ne (Ne.symm hij)] at this
  rw [hz j hj i hi hij he,coeff_X,ite_eq_right hne,mul_zero,sub_zero]

end TC
