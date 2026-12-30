import Mathlib

theorem Conjectures.LanglandsBridges.DanusHeckeCornerLifting : (by
  classical
  exact
    ∀ (k R B V : Type) [Field k] [Ring R] [Algebra k R]
      [AddCommGroup B] [Module k B] [Module R B] [IsScalarTower k R B]
      [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
      [IsSimpleModule R V] (e : R) (U : Submodule k B) (q : U →ₗ[k] V),
      e * e = e →
      (∀ x : U, e • x.val = x.val) →
      (∃ x : U, q x ≠ 0) →
      (∀ x : U, e • q x = q x) →
      (∀ r : R, ∀ x : U, ∃ y : U,
        y.val = (e*r*e) • x.val ∧ q y = (e*r*e) • q x) →
      let S := Submodule.span R (U : Set B)
      ∃! p : S →ₗ[R] V, Function.Surjective p ∧
        ∀ (x : U) (y : S), y.val = x.val → p y = q x) := by
  classical
  intro k R B V _ _ _ _ _ _ _ _ _ _ _ _ e U q he hu hn hv hr S
  obtain ⟨x₀,h₀⟩ := hn
  let P (b : B) (v : V) := ∀ r : R, ∃ x : U, x.val = (e*r) • b ∧ q x = (e*r) • v
  have gen (x : U) : P x.val (q x) := by
    intro r
    simpa only [mul_smul, hu, hv] using hr r x
  have add {b c v w} (h : P b v) (g : P c w) : P (b+c) (v+w) := by
    intro r
    obtain ⟨x,hx,fx⟩ := h r
    obtain ⟨y,hy,fy⟩ := g r
    exact ⟨x+y, by rw [Submodule.coe_add,hx,hy,smul_add], by rw [map_add,fx,fy,smul_add]⟩
  have sm (r : R) {b v} (h : P b v) : P (r • b) (r • v) := by
    intro s
    simpa only [mul_smul] using h (s*r)
  have uniq {b v w} (h : P b v) (g : P b w) : v = w := by
    by_contra ne
    have ht : q x₀ ∈ Submodule.span R ({v-w} : Set V) := by
      rw [IsSimpleModule.span_singleton_eq_top R (sub_ne_zero.mpr ne)]
      exact Submodule.mem_top
    obtain ⟨r,hx⟩ := Submodule.mem_span_singleton.mp ht
    obtain ⟨x,h1,h2⟩ := h r
    obtain ⟨y,h3,h4⟩ := g r
    have eq : x = y := Subtype.ext (h1.trans h3.symm)
    apply h₀
    calc
      q x₀ = e • q x₀ := (hv _).symm
      _ = 0 := by rw [← hx, ← mul_smul, smul_sub, ← h2, ← h4, eq, sub_self]
  have ex (b : S) : ∃ v, P b.val v := by
    change ∃ v, P b.val v
    obtain ⟨b,hb⟩ := b
    change ∃ v, P b v
    induction hb using Submodule.span_induction with
    | mem b h => exact ⟨_,gen ⟨b,h⟩⟩
    | zero => exact ⟨0, fun r => ⟨0, by simp, by simp⟩⟩
    | add b c _ _ h g => exact ⟨_,add h.choose_spec g.choose_spec⟩
    | smul r b _ h => exact ⟨_,sm r h.choose_spec⟩
  let p : S →ₗ[R] V :=
    { toFun := fun b => (ex b).choose
      map_add' := fun b c => uniq (ex (b+c)).choose_spec (add (ex b).choose_spec (ex c).choose_spec)
      map_smul' := fun r b => uniq (ex (r • b)).choose_spec (sm r (ex b).choose_spec) }
  have hp (x : U) (y : S) (h : y.val = x.val) : p y = q x :=
    uniq (ex y).choose_spec (h.symm ▸ gen x : P y.val (q x))
  refine ⟨p,⟨LinearMap.surjective_of_ne_zero ?_,hp⟩,?_⟩
  · intro h
    apply h₀
    rw [← hp x₀ ⟨x₀.val, Submodule.subset_span x₀.property⟩ rfl,h]
    rfl
  · rintro f ⟨_,hf⟩
    apply LinearMap.ext
    rintro ⟨b,hb⟩
    induction hb using Submodule.span_induction with
    | mem b h => exact (hf ⟨b,h⟩ _ rfl).trans (hp ⟨b,h⟩ _ rfl).symm
    | zero => exact (map_zero f).trans (map_zero p).symm
    | add b c hb hc ih jh =>
      change f (⟨b,hb⟩ + ⟨c,hc⟩ : S) = p (⟨b,hb⟩ + ⟨c,hc⟩ : S)
      rw [map_add,map_add,ih,jh]
    | smul r b hb ih =>
      change f (r • (⟨b,hb⟩ : S)) = p (r • (⟨b,hb⟩ : S))
      rw [map_smul,map_smul,ih]
