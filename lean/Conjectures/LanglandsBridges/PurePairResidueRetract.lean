import Mathlib

theorem Conjectures.LanglandsBridges.PurePairResidueRetract : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (t u h : ℤ → ℕ),
      let V := fun n : ℕ => Fin n → k
      let L := fun i : ℤ => V (t i) × V (u i)
      let W := fun i : ℤ => V (h i) × L (i - 1)
      ∀ (C : ℤ → Type) [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]
        [∀ i, FiniteDimensional k (C i)]
        (Z B : ∀ i, Submodule k (C i))
        (low : ∀ i, L i →ₗ[k] V (h i))
        (hecke : ∀ i, V (h i) →ₗ[k] C i)
        (read : ∀ i, C i →ₗ[k] (V (h i) × V (h (i - 1)))),
        (∀ i, B i ≤ Z i) →
        (∀ i, Function.Injective (low i)) →
        (∀ i, B i ≤ LinearMap.ker (read i)) →
        (∀ i x, hecke i x ∈ Z i ∧ read i (hecke i x) = (x,0)) →
        (∀ i, ∀ y : L (i - 1), ∃ z ∈ Z i, read i z = (0,low (i - 1) y)) →
        ∃ (j : ∀ i, W i →ₗ[k] C i) (p : ∀ i, C i →ₗ[k] W i),
          ∀ i : ℤ,
            let H := ↥(Z i) ⧸ (B i).comap (Z i).subtype
            let P := (j i).comp (p i)
            (∀ x, j i (x,0) = hecke i x) ∧
            (∀ w, j i w ∈ Z i ∧ p i (j i w) = w ∧
              read i (j i w) = (w.1, low (i - 1) w.2)) ∧
            B i ≤ LinearMap.ker (p i) ∧ P.comp P = P ∧
            LinearMap.range P ≤ Z i ∧ B i ≤ LinearMap.ker P ∧
            h i + t (i - 1) + u (i - 1) ≤ Module.finrank k H ∧
            ((∀ a, u a = 133 * t a ∧ h a = 133 * u a) →
              133 ^ 2 * t i + 134 * t (i - 1) ≤ Module.finrank k H)) := by
  classical
  intro k _ _ t u h V L W C _ _ _ Z B low hecke read _ il br he hi
  have lift (i : ℤ) : ∃ a : L (i-1) →ₗ[k] C i, ∀ y,
      a y ∈ Z i ∧ read i (a y) = (0,low (i-1) y) := by
    let T := (read i).comp (Z i).subtype
    let F := (LinearMap.inr k (V (h i)) (V (h (i-1)))).comp (low (i-1))
    have hs (y) : F y ∈ LinearMap.range T := by
      obtain ⟨z,hz,he⟩ := hi i y
      exact ⟨⟨z,hz⟩,he⟩
    obtain ⟨b,hb⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (by rintro ⟨_,w,rfl⟩; exact ⟨w,rfl⟩))
    refine ⟨(Z i).subtype.comp (b.comp (F.codRestrict _ hs)),fun y => ⟨(b _).property,?_⟩⟩
    exact congrArg Subtype.val (DFunLike.congr_fun hb (F.codRestrict _ hs y))
  choose a ha using lift
  have lst (i : ℤ) := (low i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (il i))
  choose l hl using lst
  let j (i : ℤ) : W i →ₗ[k] C i := (hecke i).coprod (a i)
  let p (i : ℤ) : C i →ₗ[k] W i := ((LinearMap.id : Module.End k (V (h i))).prodMap
    (l (i-1))).comp (read i)
  refine ⟨j,p,?_⟩
  intro i H P
  have hj (w : W i) : j i w ∈ Z i :=
    (Z i).add_mem (he i w.1).1 (ha i w.2).1
  have hr (w : W i) : read i (j i w) = (w.1,low (i-1) w.2) := by
    change read i (hecke i w.1 + a i w.2) = _
    rw [map_add,(he _ _).2,(ha _ _).2]
    simp
  have pj (w : W i) : p i (j i w) = w := by
    rw [show p i (j i w) = _ from LinearMap.comp_apply _ _ _,hr]
    exact Prod.ext rfl (DFunLike.congr_fun (hl (i-1)) w.2)
  have bp (x) (hx : x ∈ B i) : p i x = 0 := by
    have h0 : read i x = 0 := br i hx
    simp [p,h0]; rfl
  let Q := (B i).comap (Z i).subtype
  let b := Q.mkQ.comp ((j i).codRestrict (Z i) hj)
  have inj : Function.Injective b := by
    intro x y e
    have q : j i x - j i y ∈ B i := (Submodule.Quotient.eq Q).mp e
    have hh := bp _ q
    rwa [map_sub,pj,pj,sub_eq_zero] at hh
  have rank : h i + t (i-1) + u (i-1) ≤ Module.finrank k H := by
    have hh := LinearMap.finrank_le_finrank_of_injective inj
    simpa [V,L,W,Module.finrank_prod,add_assoc,H,Q] using hh
  refine ⟨fun x => by change hecke i x + a i 0 = _; rw [map_zero,add_zero],fun w => ⟨hj w,pj w,hr w⟩,fun x hx => bp x hx,
    ?_,?_,?_,rank,?_⟩
  · apply LinearMap.ext
    intro x
    change j i (p i (j i (p i x))) = _
    rw [pj]
    rfl
  · rintro _ ⟨x,rfl⟩
    exact hj _
  · intro x hx
    change j i (p i x) = 0
    rw [bp x hx,map_zero]
  · intro eq
    rw [(eq i).2,(eq i).1,(eq (i-1)).1] at rank
    omega
