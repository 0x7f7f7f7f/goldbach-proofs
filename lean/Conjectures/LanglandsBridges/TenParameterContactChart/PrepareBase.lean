import Conjectures.LanglandsBridges.TenParameterContactChart.PrepareDegree
import Conjectures.LanglandsBridges.TenParameterContactChart.Prepare
import Conjectures.LanglandsBridges.TenParameterContactChart.ChangeComp

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Prepare

variable {R : Type} [CommRing R] {wt : I → ℕ} {F G : I → A R}

theorem fixed_base {p : A R} (hp : ∀ i : Fin 57, Sum.inr i ∉ p.vars)
    (f : I → A R) (hf : ∀ i : Fin 128, f (.inl i) = X (.inl i)) : bind₁ f p = p := by
  have h : Lower (fun _ => 0) (Set.range (Sum.inr : Fin 57 → I)) 0 p := by
    apply Lower.of_vars
    intro j hj
    left
    rintro ⟨k,rfl⟩
    exact hp k hj
  rw [h.bind_eq (G := X) _,bind₁_X_left]
  · rfl
  rintro (i|i) hi
  · exact hf i
  · simp at hi

-- A parameter change fixing the moving variables commutes with their
-- zero section. The inverse therefore preserves the parameter ring.
private theorem inverse_base (hf : Change.Preserves wt wt F)
    (hfix : ∀ i : Fin 57, F (.inr i) = X (.inr i))
    (hfg : ∀ i, bind₁ F (G i) = X i ∧ bind₁ G (F i) = X i) :
    Change.Preserves wt wt G := by
  let D := Split.drop (R := R) (Sum.inr : Fin 57 → I)
  have hb (i : Fin 128) : D (.inl i) = X (.inl i) := Split.drop_miss _ (by simp)
  have hv (j : Fin 57) : D (.inr j) = 0 := Split.drop_hit _ _
  have hcomm : (fun i => bind₁ F (D i)) = (fun i => bind₁ D (F i)) := by
    funext i
    cases i with
    | inl i => rw [hb,bind₁_X_right,fixed_base (hf.2 i) D hb]
    | inr i => rw [hv,map_zero,hfix,bind₁_X_right,hv]
  have hinj : Function.Injective (bind₁ F) := by
    have he : Function.LeftInverse (bind₁ G) (bind₁ F) := by
      intro p
      rw [bind₁_bind₁,show (fun i => bind₁ G (F i)) = X from funext fun i => (hfg i).2,
        bind₁_X_left]
      rfl
    exact he.injective
  refine ⟨inverse_hom hf.1 hfg,?_⟩
  intro i j
  have he : bind₁ D (G (.inl i)) = G (.inl i) := by
    apply hinj
    rw [bind₁_bind₁,hcomm,← bind₁_bind₁,(hfg _).1,bind₁_X_right,hb]
  rw [← he]
  intro hj
  obtain ⟨k,_,hk⟩ := mem_vars_bind₁ _ _ hj
  cases k with
  | inl k =>
    rw [hb] at hk
    exact (Good.param (R := R) wt k).no_v j hk
  | inr k => simp [hv] at hk

theorem base_change (wt : I → ℕ) (hw : ∀ i, 0 < wt i)
    (c : Fin 10 → Fin 128) (hi : Function.Injective c)
    (hc : ∀ j, wt (.inl (c j)) + 6*a j + 10*b j = 30)
    (q : Fin 10 → A R) (hq : ∀ j, Hom wt (q j) (6*a j + 10*b j) 30)
    (hqf : ∀ j i, Sum.inr i ∉ (q j).vars)
    (hu : ∀ j, IsUnit ((q j).coeff (Finsupp.single (.inl (c j)) 1))) :
    ∃ F G : I → A R, Change.Preserves wt wt F ∧ Change.Preserves wt wt G ∧
      (∀ i, bind₁ F (G i) = X i ∧ bind₁ G (F i) = X i) ∧
      (∀ j, F (.inl (c j)) = q j) ∧ (∀ i : Fin 57, F (.inr i) = X (.inr i)) := by
  let Cj : Fin 10 → I := fun j => .inl (c j)
  have hi' : Function.Injective Cj := fun _ _ h => hi (Sum.inl.inj h)
  let F := Split.extend Cj q
  have hh (j : Fin 10) : F (Cj j) = q j := Split.extend_hit hi' q j
  have hfix (i : I) (h : i ∉ Set.range Cj) : F i = X i := Split.extend_miss q i h
  have hv (i : Fin 57) : F (.inr i) = X (.inr i) := hfix _ (by simp [Cj])
  have hf : Change.Preserves wt wt F := by
    constructor
    · intro i
      by_cases he : i ∈ Set.range Cj
      · obtain ⟨j,rfl⟩ := he
        rw [hh]
        apply (hq j).adjust
        change 30 + 0 = wt (.inl (c j)) + (6 * a j + 10 * b j)
        have := hc j
        omega
      rw [hfix i he]
      exact Hom.X _ _
    intro i k
    by_cases he : Sum.inl i ∈ Set.range Cj
    · obtain ⟨j,hj⟩ := he
      rw [← hj,hh]
      exact hqf j k
    rw [hfix _ he]
    exact (Good.param wt i).no_v k
  have hp (i : I) (h : i ∈ Set.range Cj) : IsUnit ((F i).coeff (Finsupp.single i 1)) := by
    obtain ⟨j,rfl⟩ := h
    rw [hh]
    exact hu j
  have hn (i : I) (h : i ∈ Set.range Cj) (k : I) (hk : k ∈ Set.range Cj)
      (hne : k ≠ i) (he : wt k = wt i) : (F i).coeff (Finsupp.single k 1) = 0 := by
    obtain ⟨j,rfl⟩ := h
    obtain ⟨l,rfl⟩ := hk
    apply False.elim
    apply hne
    apply congrArg Cj
    apply degree_inj
    change wt (.inl (c l)) = wt (.inl (c j)) at he
    have hl := hc l
    have hj := hc j
    omega
  obtain ⟨G,hG⟩ := triangular_inverse_of_hom wt (Set.range Cj) F hw hfix
    (fun i _ => hf.1 i) hp hn
  exact ⟨F,G,hf,inverse_base hf hv hG,hG,hh,hv⟩

end TC.Prepare
