import Mathlib

theorem Conjectures.LanglandsBridges.DanusNormalizedTestTranspose : (by
  classical
  exact
    ∀ (A X : Type) [Group A] [MulAction A X]
      (μ : X → ℝ) (δ : A →* ℝˣ),
      let T := fun a (f : X → ℂ) (x : X) => ((δ a).val : ℂ) * f (a • x)
      let P := fun (f h : X → ℂ) => ∑ᶠ x, (μ x : ℂ) * f x * star (h x)
      let diff := fun (p : A × ℂ) (f : X → ℂ) => T p.1 f - p.2 • f
      let adj := fun (p : A × ℂ) (h : X → ℂ) => T p.1⁻¹ h - (star p.2) • h
      (∀ a x, μ (a • x) = (δ a).val ^ 2 * μ x) →
      ∀ (l : List (A × ℂ)) (f h : X → ℂ), (Function.support h).Finite →
        P (l.foldl (fun v p => diff p v) f) h =
        P f (l.foldr adj h)) := by
  classical
  intro A X _ _ μ δ T P diff adj hμ l f h hh
  have finite (a : A) (k : X → ℂ) (hk : (Function.support k).Finite) :
      (Function.support (T a k)).Finite := by
    apply (hk.preimage (MulAction.injective a).injOn).subset
    intro x hx
    exact fun e => hx (by simp [T,show k (a • x) = 0 from e])
  have summ (g k : X → ℂ) (hk : (Function.support k).Finite) :
      Function.HasFiniteSupport (fun x => (μ x : ℂ) * g x * star (k x)) := by
    unfold Function.HasFiniteSupport
    exact hk.subset (fun x hx e => hx (by simp [show k x = 0 from e]))
  have pair (a : A) (g k : X → ℂ) : P (T a g) k = P g (T a⁻¹ k) := by
    dsimp only [P]
    rw [← finsum_comp_equiv (MulAction.toPerm a) (f := fun x => (μ x : ℂ) * g x * star (T a⁻¹ k x))]
    apply finsum_congr
    intro x
    change _ = (μ (a • x) : ℂ) * g (a • x) * star (T a⁻¹ k (a • x))
    have e : ((δ a).val : ℂ) ≠ 0 := by exact_mod_cast (δ a).ne_zero
    simp [T,hμ,star_mul]
    field_simp
    <;> ring
  have step (a : A) (c : ℂ) (g k : X → ℂ) (hk : (Function.support k).Finite) :
      P (diff (a,c) g) k = P g (adj (a,c) k) := by
    have sc : Function.HasFiniteSupport (fun x => c * ((μ x : ℂ) * g x * star (k x))) :=
      hk.subset (fun x hx e => hx (by simp [show k x = 0 from e]))
    have factor : c * P g k = ∑ᶠ x, c * ((μ x : ℂ) * g x * star (k x)) := by
      exact smul_finsum' c (summ g k hk)
    have h1 := summ (T a g) k hk
    have h2 := summ g (T a⁻¹ k) (finite _ _ hk)
    calc
      _ = P (T a g) k - c * P g k := by
        rw [factor]
        unfold P
        rw [← finsum_sub_distrib h1 sc]
        apply finsum_congr
        intro x
        simp [diff]
        <;> ring
      _ = _ := by
        rw [pair]
        rw [factor]
        unfold P
        rw [← finsum_sub_distrib h2 sc]
        apply finsum_congr
        intro x
        simp [adj,star_mul]
        <;> ring
  have fin (m : List (A × ℂ)) : (Function.support (m.foldr adj h)).Finite := by
    induction m with
    | nil => exact hh
    | cons p m ih =>
      apply ((finite p.1⁻¹ _ ih).union ih).subset
      intro x hx
      by_contra hn
      have a := not_or.mp hn
      have z : T p.1⁻¹ (m.foldr adj h) x = 0 := not_not.mp a.1
      have y : m.foldr adj h x = 0 := not_not.mp a.2
      apply hx
      change T p.1⁻¹ (m.foldr adj h) x - star p.2 * (m.foldr adj h x) = 0
      rw [z,y,mul_zero,sub_zero]
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons,List.foldr_cons,ih]
    exact step p.1 p.2 _ _ (fin l)
