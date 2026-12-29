import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.V24Part1RationalEvenCanonicalDivisor : (by
  classical
  exact
    ∀ (F X : Type) [Field F] (C : X →₀ ℤ) (div : Fˣ → X →₀ ℤ),
      let goal := ∃ (u : Fˣ) (m : X →₀ ℤ), ∀ v, C v + div u v = 2*m v
      (∀ (L : Type) [Field L] [CharP L 2]
        (a : F → X → ℤ → L) (w : Fˣ → X → ℤ → L)
        (diff : F → F),
        (∃ f, diff f ≠ 0) →
        (∀ f (u : Fˣ), (u : F) = diff f → ∀ v i,
          w u v i = ((i + 1 : ℤ) : L) * a f v (i + 1)) →
        (∀ u v, w u v (C v + div u v) ≠ 0) → goal) ∧
      ∀ (P V : Type) [AddCommGroup P] [AddCommGroup V] [Module (ZMod 2) V]
        (cl : (X →₀ ℤ) →+ P) (φ : P ≃+ P) (T : V ≃ₗ[ZMod 2] V)
        (B : V → V → ZMod 2) (q : P → V → ZMod 2),
        let theta := fun x => x + x = cl C
        let refineQ := fun f : V → ZMod 2 =>
          ∀ a b, f (a+b) = f a + f b + B a b
        (∀ a b, B (T a) (T b) = B a b) →
        (∃ f, refineQ f) →
        (∀ f, refineQ f → ∃! x, theta x ∧ q x = f) →
        (∀ x, theta x → theta (φ x) ∧ ∀ v, q (φ x) (T v) = q x v) →
        (∀ x, φ x = x → ∃ D, cl D = x) →
        (∀ D, cl D = 0 → ∃ u, div u = D) →
        goal ∧ ∃ f, refineQ f ∧ ∀ v, f (T v) = f v) := by
  classical
  intro F X _ C div goal
  constructor
  · intro L _ _ a w diff hd hw hn
    obtain ⟨f,hf⟩ := hd
    let u := Units.mk0 (diff f) hf
    let D := C + div u
    refine ⟨u,D.mapRange (fun z => z / 2) (by decide),fun v => ?_⟩
    have h := hn u v
    rw [hw f u rfl] at h
    have hv : ¬ (2:ℤ) ∣ C v + div u v + 1 := by
      intro h2
      have e := (CharP.intCast_eq_zero_iff L 2 _).mpr (by simpa using h2 :
        ((2:ℕ):ℤ) ∣ C v + div u v + 1)
      rw [e,zero_mul] at h
      exact h rfl
    rw [Finsupp.mapRange_apply]
    change C v + div u v = 2 * ((C v + div u v) / 2)
    omega
  intro P V _ _ _ cl φ T B q theta refineQ hB hf hx hφ hcl hdiv
  obtain ⟨f,hf⟩ := hf
  let δ : V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => f (T v) - f v
      map_add' := by
        intro a b
        rw [map_add,hf,hf,hB]; abel
      map_smul' := by
        intro c v
        rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) c with rfl|rfl <;> simp }
  let p := T.toLinearMap - LinearMap.id
  obtain ⟨r,hr⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨l,hl⟩ := (δ.comp r).exists_extend
  have hL (v : V) : l (T v) - l v = f (T v) - f v := by
    have hp : p (r (p.rangeRestrict v)) = p v :=
      congrArg Subtype.val (LinearMap.congr_fun hr (p.rangeRestrict v))
    have hz : p (r (p.rangeRestrict v) - v) = 0 := by rw [map_sub,hp,sub_self]
    have ht : T (r (p.rangeRestrict v) - v) = r (p.rangeRestrict v) - v := sub_eq_zero.mp hz
    have hu : δ (r (p.rangeRestrict v) - v) = 0 := by
      change f (T _) - f _ = 0
      rw [ht,sub_self]
    rw [map_sub] at hu
    rw [←map_sub]
    exact (LinearMap.congr_fun hl (p.rangeRestrict v)).trans (sub_eq_zero.mp hu)
  let g := fun v => f v - l v
  have hg : refineQ g := by
    intro a b
    unfold g
    rw [hf,map_add];abel
  have hT (v : V) : g (T v) = g v := by
    unfold g
    linear_combination -hL v
  refine ⟨?_,g,hg,hT⟩
  obtain ⟨x,⟨ht,hq⟩,huniq⟩ := hx g hg
  have hfix : φ x = x := by
    refine huniq _ ⟨(hφ x ht).1,?_⟩
    funext v
    obtain ⟨v,rfl⟩ := T.surjective v
    rw [(hφ x ht).2,hq,hT]
  obtain ⟨D,hD⟩ := hcl x hfix
  obtain ⟨u,hu⟩ := hdiv (D+D-C) (by rw [map_sub,map_add,hD,ht,sub_self])
  refine ⟨u,D,fun v => ?_⟩
  rw [hu,Finsupp.sub_apply,Finsupp.add_apply]
  ring
