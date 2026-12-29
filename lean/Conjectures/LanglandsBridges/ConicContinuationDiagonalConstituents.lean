import Mathlib

private theorem conic73Five {E : Type} [Field E] [CharZero E] :
    (∀ (W : Type) (n : ℕ → Bool → W → ℤ → ℕ),
        let V := fun m b w j => Fin (n m b w j) → E
        ∀ u : ∀ m w j, V m false w j →ₗ[E] V m true w j,
          (∀ w j, Function.Bijective (u 0 w j)) →
          (∀ m w j, ∃ (r s : ℕ) (a : Fin r → W × ℤ) (b : Fin s → W × ℤ),
            let X := fun t => (i : Fin r) → V m t (a i).1 (a i).2
            let Y := fun t => (i : Fin s) → V m t (b i).1 (b i).2
            let ux := fun (z : X false) (i : Fin r) => u m (a i).1 (a i).2 (z i)
            let uy := fun (z : Y false) (i : Fin s) => u m (b i).1 (b i).2 (z i)
            ∃ (f : ∀ t, V m t w j →ₗ[E] X t)
              (g : ∀ t, X t →ₗ[E] V (m+1) t w j)
              (h : ∀ t, V (m+1) t w j →ₗ[E] V m t w (j+1))
              (l : ∀ t, V m t w (j+1) →ₗ[E] Y t),
              (∀ t, LinearMap.range (f t) = LinearMap.ker (g t) ∧
                LinearMap.range (g t) = LinearMap.ker (h t) ∧
                LinearMap.range (h t) = LinearMap.ker (l t)) ∧
              (∀ z, ux (f false z) = f true (u m w j z)) ∧
              (∀ z, u (m+1) w j (g false z) = g true (ux z)) ∧
              (∀ z, u m w (j+1) (h false z) = h true (u (m+1) w j z)) ∧
              (∀ z, uy (l false z) = l true (u m w (j+1) z))) →
          ∀ m w j, Function.Bijective (u m w j)) := by
  classical
  intro W n V u hzero hstep m
  induction m with
  | zero => exact hzero
  | succ m ih =>
    intro w j
    obtain ⟨r,s,a,b,f,g,h,l,hex,hf,hg,hh,hl⟩ := hstep m w j
    let X := fun t => (i : Fin r) → V m t (a i).1 (a i).2
    let ux := fun (z : X false) (i : Fin r) => u m (a i).1 (a i).2 (z i)
    have hx : Function.Bijective ux := by
      constructor
      · intro x y hxy
        exact funext fun i => (ih _ _).1 (congrFun hxy i)
      · intro y
        choose x hx using fun i => (ih (a i).1 (a i).2).2 (y i)
        exact ⟨x, funext hx⟩
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx0
      have hm : x ∈ LinearMap.range (g false) := by
        rw [(hex false).2.1, LinearMap.mem_ker]
        apply (ih w (j+1)).1
        rw [hh, hx0, map_zero, map_zero]
      obtain ⟨z, rfl⟩ := hm
      have hz : ux z ∈ LinearMap.range (f true) := by
        rw [(hex true).1, LinearMap.mem_ker]
        exact (hg z).symm.trans hx0
      obtain ⟨t, ht⟩ := hz
      obtain ⟨t', rfl⟩ := (ih w j).2 t
      apply LinearMap.mem_ker.mp
      rw [← (hex false).1]
      exact ⟨t', hx.1 ((hf t').trans ht)⟩
    · intro y
      obtain ⟨z, hz⟩ := (ih w (j+1)).2 (h true y)
      have hm : z ∈ LinearMap.range (h false) := by
        rw [(hex false).2.2, LinearMap.mem_ker]
        have hn : l true (h true y) = 0 := by
          apply LinearMap.mem_ker.mp
          rw [← (hex true).2.2]
          exact ⟨y, rfl⟩
        funext i
        apply (ih (b i).1 (b i).2).1
        rw [Pi.zero_apply, map_zero]
        exact congrFun ((hl z).trans (by rw [hz, hn])) i
      obtain ⟨x, rfl⟩ := hm
      have hd : y - u (m+1) w j x ∈ LinearMap.range (g true) := by
        rw [(hex true).2.1, LinearMap.mem_ker, map_sub, ← hh, hz, sub_self]
      obtain ⟨t, ht⟩ := hd
      obtain ⟨t', rfl⟩ := hx.2 t
      refine ⟨g false t' + x, ?_⟩
      rw [map_add, hg]
      exact eq_sub_iff_add_eq.mp ht

private theorem conic73Avg {E : Type} [Field E] [CharZero E] {G V D : Type}
    [Group G] [Fintype G] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [AddCommGroup D] [Module E D] [FiniteDimensional E D]
    (r : G →* Module.End E V) (a : G →* Module.End E D)
    (S : Submodule E V) (f : V →ₗ[E] D)
    (h : ∀ g, ∀ v ∈ S, r g v ∈ S ∧ f (r g v) = a g (f v))
    (hs : ∀ d, ∃ v ∈ S, f v = d) :
    ∃ j : D →ₗ[E] V, Function.Injective j ∧
      ∀ d, j d ∈ S ∧ f (j d) = d ∧ ∀ g, j (a g d) = r g (j d) := by
  classical
  have hs' : Function.Surjective (f.domRestrict S) := by
    intro d
    obtain ⟨v, hv, he⟩ := hs d
    exact ⟨⟨v, hv⟩, he⟩
  obtain ⟨b, hb⟩ := (f.domRestrict S).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs')
  have hb' (d : D) : f (b d) = d := LinearMap.congr_fun hb d
  let j : D →ₗ[E] V := (Fintype.card G : E)⁻¹ •
    ∑ g : G, (r g⁻¹).comp (S.subtype.comp (b.comp (a g)))
  have hj (d : D) : j d = (Fintype.card G : E)⁻¹ •
      ∑ g : G, r g⁻¹ (b (a g d)) := by
    simp [j, LinearMap.sum_apply]
  have hfj (d : D) : f (j d) = d := by
    rw [hj, map_smul, map_sum]
    have hm (g : G) : f (r g⁻¹ (b (a g d))) = d := by
      rw [(h _ _ (b (a g d)).property).2, hb', ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Module.End.one_apply]
    have hn : (Fintype.card G : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [hm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E,
      inv_smul_smul₀ hn]
  refine ⟨j, (show Function.LeftInverse f j from hfj).injective, fun d => ⟨?_, hfj d, ?_⟩⟩
  · rw [hj]
    exact S.smul_mem _ (S.sum_mem fun g _ => (h _ _ (b (a g d)).property).1)
  · intro g
    rw [hj, hj, map_smul, map_sum]
    apply congrArg ((Fintype.card G : E)⁻¹ • ·)
    apply Fintype.sum_equiv (Equiv.mulRight g)
    intro t
    change r t⁻¹ (b (a t (a g d))) = r g (r (t*g)⁻¹ (b (a (t*g) d)))
    rw [← Module.End.mul_apply (r g), ← map_mul, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel, one_mul, map_mul a, Module.End.mul_apply]

theorem Conjectures.LanglandsBridges.ConicContinuationDiagonalConstituents : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E],
      (∀ (W : Type) (n : ℕ → Bool → W → ℤ → ℕ),
        let V := fun m b w j => Fin (n m b w j) → E
        ∀ u : ∀ m w j, V m false w j →ₗ[E] V m true w j,
          (∀ w j, Function.Bijective (u 0 w j)) →
          (∀ m w j, ∃ (r s : ℕ) (a : Fin r → W × ℤ) (b : Fin s → W × ℤ),
            let X := fun t => (i : Fin r) → V m t (a i).1 (a i).2
            let Y := fun t => (i : Fin s) → V m t (b i).1 (b i).2
            let ux := fun (z : X false) (i : Fin r) => u m (a i).1 (a i).2 (z i)
            let uy := fun (z : Y false) (i : Fin s) => u m (b i).1 (b i).2 (z i)
            ∃ (f : ∀ t, V m t w j →ₗ[E] X t)
              (g : ∀ t, X t →ₗ[E] V (m+1) t w j)
              (h : ∀ t, V (m+1) t w j →ₗ[E] V m t w (j+1))
              (l : ∀ t, V m t w (j+1) →ₗ[E] Y t),
              (∀ t, LinearMap.range (f t) = LinearMap.ker (g t) ∧
                LinearMap.range (g t) = LinearMap.ker (h t) ∧
                LinearMap.range (h t) = LinearMap.ker (l t)) ∧
              (∀ z, ux (f false z) = f true (u m w j z)) ∧
              (∀ z, u (m+1) w j (g false z) = g true (ux z)) ∧
              (∀ z, u m w (j+1) (h false z) = h true (u (m+1) w j z)) ∧
              (∀ z, uy (l false z) = l true (u m w (j+1) z))) →
          ∀ m w j, Function.Bijective (u m w j)) ∧
      ∀ (m : ℕ) (P Q Γ V : Type) [Group P] [Group Q] [Group Γ]
        [AddCommGroup V] [Module E V] [FiniteDimensional E V],
        let G := Equiv.Perm (Fin m)
        ∀ (δ : P →* Q) (π : Q →* G) (sec : G →* Q)
          (i : Γ →* P) (τ : Γ →* G)
          (ρ : P →* Module.End E V) (σ : ↥(π.ker) →* Module.End E V),
          Function.Surjective δ → Function.Surjective τ →
          (∀ g, π (sec g) = g) → (∀ γ, δ (i γ) = sec (τ γ)) →
          (∀ p (q : ↥(π.ker)), (δ p = q.val → ρ p = σ q)) →
          ∃ R : Q →* Module.End E V,
            R.comp δ = ρ ∧ (∀ q : ↥(π.ker), R q.val = σ q) ∧
            (∀ R' : Q →* Module.End E V, (R'.comp δ = ρ → R' = R)) ∧
            (∀ γ, ρ (i γ) = R (sec (τ γ))) ∧
            ∀ (D : Type) [AddCommGroup D] [Module E D] [FiniteDimensional E D]
              (a : G →* Module.End E D) (S : Submodule E V) (f : V →ₗ[E] D),
              (∀ γ, ∀ v ∈ S,
                ρ (i γ) v ∈ S ∧ f (ρ (i γ) v) = a (τ γ) (f v)) →
              (∀ d, ∃ v ∈ S, f v = d) →
              ∃ j : D →ₗ[E] V, Function.Injective j ∧
                ∀ d, j d ∈ S ∧ f (j d) = d ∧ ∀ g, j (a g d) = R (sec g) (j d)) := by
  classical
  intro E _ _
  refine ⟨conic73Five,?_⟩
  intro m P Q Γ V _ _ _ _ _ _ G δ π sec i τ ρ σ hδ hτ hsec hi hσ
  have hker (p : P) (hp : δ p = 1) : ρ p = 1 :=
    (hσ p 1 hp).trans (map_one σ)
  have respect (p p' : P) (hp : δ p = δ p') : ρ p = ρ p' := by
    have he := hker (p * p'⁻¹) (by rw [map_mul,map_inv,hp,mul_inv_cancel])
    calc
      ρ p = ρ ((p * p'⁻¹) * p') := by rw [inv_mul_cancel_right]
      _ = ρ p' := by rw [map_mul,he,one_mul]
  have hsδ := hδ
  choose rep hrep using hsδ
  let R : Q →* Module.End E V :=
    { toFun := fun q => ρ (rep q)
      map_one' := hker _ (hrep _)
      map_mul' := by
        intro x y
        rw [← map_mul]
        exact respect _ _ (by rw [hrep,map_mul,hrep,hrep]) }
  have hR (p : P) : R (δ p) = ρ p := respect _ _ (hrep (δ p))
  have hγ (γ : Γ) : ρ (i γ) = R (sec (τ γ)) := by rw [← hi, hR]
  refine ⟨R,MonoidHom.ext hR,fun q => hσ _ q (hrep _),?_,hγ,?_⟩
  · intro R' he
    apply MonoidHom.ext
    intro q
    obtain ⟨p,rfl⟩ := hδ q
    exact (DFunLike.congr_fun he p).trans (hR p).symm
  · intro D _ _ _ a S f h hs
    refine conic73Avg (R.comp sec) a S f ?_ hs
    intro g v hv
    obtain ⟨γ,rfl⟩ := hτ g
    have he := h γ v hv
    rw [hγ] at he
    exact he

