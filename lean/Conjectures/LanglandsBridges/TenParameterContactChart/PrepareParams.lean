import Conjectures.LanglandsBridges.TenParameterContactChart.PrepareBase

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Prepare

variable {R : Type} [CommRing R] {wt : I → ℕ} {s : A R}

private def move (s : A R) (i : I) : A R := if i = xi then X xi + s else X i

private theorem move_base (s : A R) (i : Fin 128) : move s (.inl i) = X (.inl i) := by
  simp [move,xi]

private theorem move_preserves (hx : wt xi = 6) (hs : Hom wt s 0 6) :
    Change.Preserves wt wt (move s) := by
  apply Change.Preserves.of_inl _ id (move_base s)
  intro i
  by_cases hi : i = xi
  · subst i
    rw [move,ite_eq_left rfl]
    exact (Hom.X _ _).add (hx.symm ▸ hs)
  rw [move,ite_eq_right hi]
  exact Hom.X _ _

private theorem move_inv (hs : ∀ i, Sum.inr i ∉ s.vars) (i : I) :
    bind₁ (move s) (move (-s) i) = X i ∧ bind₁ (move (-s)) (move s i) = X i := by
  by_cases hi : i = xi
  · subst i
    have hp : move s xi = X xi + s := ite_eq_left rfl
    have hn : move (-s) xi = X xi + -s := ite_eq_left rfl
    simp only [hp,hn,map_add,map_neg,bind₁_X_right,fixed_base hs _ (move_base _),add_neg_cancel_right,
      neg_add_cancel_right,and_self]
  simp [move,hi]

private theorem compose_left {F G P Q : I → A R}
    (hfg : ∀ i, bind₁ F (G i) = X i) (hpq : ∀ i, bind₁ P (Q i) = X i) (i : I) :
    bind₁ (fun j => bind₁ P (F j)) (bind₁ G (Q i)) = X i := by
  rw [← bind₁_bind₁ F P,bind₁_bind₁ G F,funext hfg,bind₁_X_left]
  exact hpq i

theorem params (R : Type) [CommRing R] (wt : I → ℕ) (hw : ∀ i, 0 < wt i) (hx : wt xi = 6)
    (c : Fin 10 → Fin 128) (hi : Function.Injective c)
    (hc : ∀ j, wt (.inl (c j)) + 6*a j + 10*b j = 30)
    (s : A R) (q : Fin 10 → A R)
    (hs : Hom wt s 0 6) (hsf : ∀ i, Sum.inr i ∉ s.vars)
    (hq : ∀ j, Hom wt (q j) (6*a j + 10*b j) 30)
    (hqf : ∀ j i, Sum.inr i ∉ (q j).vars)
    (hu : ∀ j, IsUnit ((q j).coeff (Finsupp.single (.inl (c j)) 1))) :
    ∃ f g : I → A R, weight wt f ∧ weight wt g ∧
      (∀ i, bind₁ f (g i) = X i ∧ bind₁ g (f i) = X i) ∧
      (∀ j, f (.inl (c j)) = q j) ∧ f xi = X xi + s ∧ f yi = X yi ∧
      (∀ j, f (tail j) = X (tail j)) := by
  obtain ⟨F,G,hF,hG,hFG,hq',hv⟩ := base_change wt hw c hi hc q hq hqf hu
  refine ⟨fun j => bind₁ (move s) (F j),fun j => bind₁ G (move (-s) j),
    ((move_preserves hx hs).comp hF).weight,(hG.comp (move_preserves hx hs.neg)).weight,
    ?_,?_,?_,?_,?_⟩
  · intro i
    exact ⟨compose_left (fun j => (hFG j).1) (fun j => (move_inv hsf j).1) i,
      compose_left (fun j => (move_inv hsf j).2) (fun j => (hFG j).2) i⟩
  all_goals dsimp only
  · intro j
    rw [hq',fixed_base (hqf j) _ (move_base _)]
  · rw [show F xi = X xi from hv 0,bind₁_X_right,move,ite_eq_left rfl]
  · rw [show F yi = X yi from hv 1,bind₁_X_right,move,ite_eq_right (show yi ≠ xi by decide)]
  intro j
  rw [show F (tail j) = X (tail j) from hv _,bind₁_X_right,move,
    ite_eq_right (show tail j ≠ xi from fun e => xi_free ⟨j,e⟩)]

end TC.Prepare
