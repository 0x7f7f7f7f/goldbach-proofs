import Conjectures.LanglandsBridges.TenParameterContactChart.Hessian

noncomputable section
open scoped Classical
open MvPolynomial

namespace TC.Split
variable {V J R : Type} [CommRing R]
variable {u : J → V}

def extend (u : J → V) (Z : J → MvPolynomial V R) (i : V) : MvPolynomial V R :=
  if h : i ∈ Set.range u then Z h.choose else X i

theorem extend_hit (hi : Function.Injective u) (Z : J → MvPolynomial V R) (j : J) :
    extend u Z (u j) = Z j := by
  have h : u j ∈ Set.range u := ⟨j,rfl⟩
  rw [extend,dite_eq_left h,hi h.choose_spec]

theorem extend_miss (Z : J → MvPolynomial V R) (i : V) (hi : i ∉ Set.range u) :
    extend u Z i = X i := by
  rw [extend,dite_eq_right hi]

def drop (u : J → V) (i : V) : MvPolynomial V R :=
  if i ∈ Set.range u then 0 else X i

theorem drop_hit (u : J → V) (j : J) : drop u (u j) = (0 : MvPolynomial V R) :=
  ite_eq_left (Set.mem_range_self j)

theorem drop_miss (i : V) (h : i ∉ Set.range u) : drop u i = (X i : MvPolynomial V R) :=
  ite_eq_right h

theorem diff_drop (u : J → V) (j : J) (p : MvPolynomial V R) :
    pderiv (u j) (bind₁ (drop u) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [bind₁_C_right,pderiv_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | mul_X p i hp =>
    rw [map_mul,bind₁_X_right,pderiv_mul,hp,zero_mul,zero_add]
    by_cases hi : i ∈ Set.range u
    · obtain ⟨k,rfl⟩ := hi
      rw [drop_hit,map_zero,mul_zero]
    rw [drop_miss i hi,pderiv_X_of_ne (show i ≠ u j from fun he => hi ⟨j,he.symm⟩),mul_zero]

variable [Fintype V] [Fintype J] [DecidableEq J]
variable {wt : V → ℕ} {H : MvPolynomial V R} {t : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem drop_hom (u : J → V) (wt : V → ℕ) (i : V) :
    Hom wt (drop u i : MvPolynomial V R) 0 (wt i) := by
  unfold drop
  split
  · exact Hom.zero _ _ _
  · exact Hom.X _ _

theorem vertical_inverse (hi : Function.Injective u) (hw : ∀ i, 0 < wt i)
    (Z : J → MvPolynomial V R) (hz : ∀ j, Hom wt (Z j) 0 (wt (u j)))
    (hl : ∀ i j, (Z i).coeff (Finsupp.single (u j) 1) = (1 : Matrix J J R) i j) :
    ∃ F G : V → MvPolynomial V R,
      (∀ j, F (u j) = Z j) ∧
      (∀ i, i ∉ Set.range u → F i = X i ∧ G i = X i) ∧
      (∀ i, Hom wt (F i) 0 (wt i)) ∧ (∀ i, Hom wt (G i) 0 (wt i)) ∧
      (∀ i, bind₁ F (G i) = X i ∧ bind₁ G (F i) = X i) := by
  let F := extend u Z
  have hh (i : V) : Hom wt (F i) 0 (wt i) := by
    by_cases he : i ∈ Set.range u
    · obtain ⟨j,rfl⟩ := he
      rw [show F (u j) = Z j from extend_hit hi Z j]
      exact hz j
    rw [show F i = X i from extend_miss Z i he]
    exact Hom.X _ _
  have hd (j : V) (hj : j ∈ Set.range u) :
      IsUnit ((F j).coeff (Finsupp.single j 1)) := by
    obtain ⟨k,rfl⟩ := hj
    rw [show F (u k) = Z k from extend_hit hi Z k,hl,Matrix.one_apply_eq]
    exact isUnit_one
  have hoff (j : V) (hj : j ∈ Set.range u) (i : V) (hmem : i ∈ Set.range u)
      (hne : i ≠ j) (_ : wt i = wt j) :
      (F j).coeff (Finsupp.single i 1) = 0 := by
    obtain ⟨l,rfl⟩ := hj
    obtain ⟨k,rfl⟩ := hmem
    rw [show F (u l) = Z l from extend_hit hi Z l,hl,Matrix.one_apply_ne
      (show l ≠ k from fun he => hne (congrArg u he.symm))]
  obtain ⟨G,hG⟩ := triangular_inverse_of_hom wt (Set.range u) F hw
    (extend_miss Z) (fun i _ => hh i) hd hoff
  refine ⟨F,G,extend_hit hi Z,?_,hh,inverse_hom hh hG,hG⟩
  intro i h
  have hf : F i = X i := extend_miss Z i h
  exact ⟨hf,by simpa only [hf,bind₁_X_right] using (hG i).2⟩

structure SectionData (wt : V → ℕ) (u : J → V) (H : MvPolynomial V R)
    (P : V → MvPolynomial V R) : Prop where
  fix : ∀ i, i ∉ Set.range u → P i = X i
  hom : ∀ i, Hom wt (P i) 0 (wt i)
  erase : ∀ i, bind₁ (drop u) (P i) = P i
  critical : ∀ j, bind₁ P (pderiv (u j) H) = 0
  unique : ∀ σ : V → MvPolynomial V R, (∀ j, bind₁ σ (pderiv (u j) H) = 0) →
    ∀ i, bind₁ σ (P i) = σ i

theorem section_exists (hi : Function.Injective u) (hw : ∀ i, 0 < wt i)
    (hh : Hom wt H 0 t) (hu : IsUnit (hess u H).det) :
    ∃ P : V → MvPolynomial V R, SectionData wt u H P := by
  obtain ⟨F,G,hf,hfix,_,hg,hfg⟩ := vertical_inverse hi hw
    (gradCoord u H) (grad_hom hh hu) (grad_coeff hu)
  let P (i : V) := bind₁ (drop u) (G i)
  have hsub (i : V) : bind₁ P (F i) = drop u i := by
    change bind₁ (fun j => bind₁ (drop u) (G j)) (F i) = _
    rw [← bind₁_bind₁,(hfg i).2,bind₁_X_right]
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro i hi'
    rw [show P i = bind₁ (drop u) (G i) from rfl,(hfix i hi').2,bind₁_X_right,
      drop_miss i hi']
  · exact fun i => (hg i).bind _ (drop_hom u wt)
  · intro i
    have hd : (fun j => bind₁ (drop u) (drop u j : MvPolynomial V R)) = drop u := by
      funext j
      by_cases h : j ∈ Set.range u
      · obtain ⟨k,rfl⟩ := h
        rw [drop_hit,map_zero]
      rw [drop_miss j h,bind₁_X_right,drop_miss j h]
    unfold P
    rw [bind₁_bind₁,hd]
  · intro j
    rw [← grad_recover hu j,map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_mul,← hf k,hsub,drop_hit,mul_zero]
  · intro σ hσ i
    have he : (fun k => bind₁ σ (drop u k)) = (fun k => bind₁ σ (F k)) := by
      funext k
      by_cases hk : k ∈ Set.range u
      · obtain ⟨j,rfl⟩ := hk
        rw [drop_hit,hf,map_zero,gradCoord,map_sum]
        exact (Finset.sum_eq_zero fun l _ => by rw [map_mul,hσ l,mul_zero]).symm
      rw [drop_miss k hk,(hfix k hk).1]
    unfold P
    rw [bind₁_bind₁,he,← bind₁_bind₁,(hfg i).1,bind₁_X_right]

end TC.Split
