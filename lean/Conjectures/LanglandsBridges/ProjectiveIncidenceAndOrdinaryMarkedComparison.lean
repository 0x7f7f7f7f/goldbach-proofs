import Mathlib

namespace Inc132

theorem first : (by
  classical
  exact
    ∀ (u v : ℕ),
      let U := Fin u
      let V := Fin v
      let W := Option (Option (U ⊕ V))
      (∀ (R : Type) [CommRing R] (ρ b p y e d : R)
        (a s t l : U → R) (r x m : V → R),
        let row := fun (z : R) (T : U → R) (X : V → R) (w : R) =>
          fun i : W => Option.elim i w (fun j => Option.elim j z (Sum.elim T X))
        let phase := fun Z : W → R =>
          Z (some none) + (∑ i : U, l i * Z (some (some (Sum.inl i)))) +
            (∑ j : V, m j * Z (some (some (Sum.inr j)))) + e*Z none
        let B := row (p+ρ*b) (fun i => s i - ρ*a i) r (ρ^2)
        let graph := fun Z : W → R => ∀ i j, B i * Z j = B j * Z i
        let Y := row y t x d
        let A := row y t x 1
        let prim := Ideal.span (Set.range Y) = ⊤
        (graph Y → prim → phase Y = 0 → phase B = 0) ∧
        (graph A ↔
          p = -ρ*b + ρ^2*y ∧ (∀ i, s i = ρ*(a i + ρ*t i)) ∧ (∀ j, r j = ρ^2*x j)) ∧
        (IsUnit ρ → (graph Y ↔ ∃! c : R, ∀ i, Y i = c * B i)) ∧
        (phase Y = 0 → prim → Ideal.span (({d} : Set R) ∪ Set.range t ∪ Set.range x) = ⊤) ∧
        (d = 0 → ∀ e' : R, phase Y =
          y + (∑ i, l i*t i) + (∑ j, m j*x j) + e'*d) ∧
        ((∀ i, l i = 0) → (∀ j, m j = 0) → (phase A = 0 ↔ e = -y)))) := by
  classical
  intro u v U V W R _ ρ b p y e d a s t l r x m row phase B graph Y A prim
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hp hy
    have hann : phase B ∈ (Submodule.span R (Set.range Y)).annihilator := by
      apply (Submodule.mem_annihilator_span _ _).mpr
      rintro ⟨_, j, rfl⟩
      change phase B * Y j = 0
      have hs (z : R) (i : W) : z * B i * Y j = B j * (z * Y i) := by
        rw [mul_assoc, h i j, mul_left_comm]
      calc
        phase B * Y j = B j * phase Y := by
          unfold phase
          simp only [add_mul, Finset.sum_mul, hs, h (some none) j, mul_add, Finset.mul_sum]
        _ = 0 := by rw [hy, mul_zero]
    change Submodule.span R (Set.range Y) = ⊤ at hp
    rw [hp] at hann
    simpa using (Submodule.mem_annihilator.mp hann) 1 (Submodule.mem_top)
  · constructor
    · intro h
      have hA (i : W) : B i = ρ^2 * A i := by
        simpa only [show A none = 1 from rfl, show B none = ρ^2 from rfl, mul_one] using h i none
      refine ⟨?_, ?_, ?_⟩
      · have hz : p + ρ*b = ρ^2*y := hA (some none)
        linear_combination hz
      · intro i
        have hi : s i - ρ*a i = ρ^2*t i := hA (some (some (Sum.inl i)))
        linear_combination hi
      · intro j
        exact hA (some (some (Sum.inr j)))
    · rintro ⟨hz, hs, hr⟩
      have he (i : W) : B i = ρ^2 * A i := by
        rcases i with _ | (_ | (i | j))
        · exact (mul_one _).symm
        · change p + ρ*b = ρ^2*y
          linear_combination hz
        · change s i - ρ*a i = ρ^2*t i
          linear_combination hs i
        · exact hr j
      intro i j
      rw [he i, he j]
      ring
  · intro hρ
    have hb : IsUnit (B none) := hρ.pow 2
    constructor
    · intro h
      obtain ⟨w, hw⟩ := show IsUnit (B none) from hρ.pow 2
      let c : R := Y none * ↑w⁻¹
      have hc (i : W) : Y i = c * B i := by
        apply hb.mul_left_injective
        calc
          Y i * B none = Y none * B i := by rw [mul_comm, h none i, mul_comm]
          _ = c * B i * B none := by
            unfold c
            rw [← hw, mul_right_comm, mul_assoc (Y none), Units.inv_mul, mul_one]
      exact ⟨c, hc, fun z hz => hb.mul_left_injective ((hz none).symm.trans (hc none))⟩
    · rintro ⟨c, hc, _⟩ i j
      rw [hc i, hc j]
      ring
  · intro hy hp
    let J := Ideal.span (({d} : Set R) ∪ Set.range t ∪ Set.range x)
    have hd : d ∈ J := Ideal.subset_span (.inl (.inl rfl))
    have ht (i : U) : t i ∈ J := Ideal.subset_span (.inl (.inr ⟨i, rfl⟩))
    have hx (j : V) : x j ∈ J := Ideal.subset_span (.inr ⟨j, rfl⟩)
    have hL : (∑ i, l i*t i) ∈ J := J.sum_mem fun i _ => J.mul_mem_left _ (ht i)
    have hM : (∑ j, m j*x j) ∈ J := J.sum_mem fun j _ => J.mul_mem_left _ (hx j)
    have hY : y ∈ J := by
      have he : y = -((∑ i, l i*t i) + (∑ j, m j*x j) + e*d) := by
        change y + (∑ i, l i*t i) + (∑ j, m j*x j) + e*d = 0 at hy
        linear_combination hy
      rw [he]
      exact J.neg_mem (J.add_mem (J.add_mem hL hM) (J.mul_mem_left _ hd))
    apply top_unique
    unfold prim at hp
    rw [← hp]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rcases i with _ | (_ | (i | j))
    · exact hd
    · exact hY
    · exact ht i
    · exact hx j
  · intro hd e'
    change y + (∑ i, l i*t i) + (∑ j, m j*x j) + e*d = _
    simp [hd]
  · intro hl hm
    change y + (∑ i, l i*t i) + (∑ j, m j*x j) + e*1 = 0 ↔ e = -y
    simp [hl, hm, add_comm y e, eq_neg_iff_add_eq_zero]

end Inc132

namespace Inv132

theorem first : (by
  classical
  exact
      (∀ (k R : Type) [Field k] [CharZero k] [Ring R] [Algebra k R]
        (p : Fin 5 → R) (a : Fin 4 → R)
        (E C : Fin 4 → Fin 2 → Type)
        [∀ i j, AddCommGroup (E i j)] [∀ i j, Module k (E i j)]
        [∀ i j, AddCommGroup (C i j)] [∀ i j, Module k (C i j)]
        (left : ∀ i, E i 0 →ₗ[k] R) (right : ∀ i, R →ₗ[k] E i 1)
        (embed : ∀ i j, E i j →ₗ[k] C i j)
        (deck : ∀ i j, C i j →ₗ[k] C i j) (ζ : k),
        let X := fun i : Fin 4 => if i = 0 then p 1 else p i.castSucc
        let Y := fun i : Fin 4 => if i = 0 then p 0 else p i.succ
        let inv := fun {B : Type} [Ring B] (x y f g : B) =>
          y*f*x = f ∧ x*g*y = g ∧ g*f = x ∧ f*g = y
        (∀ i, p i * p i = p i) → (∀ i, Y i * a i * X i = a i) →
        ζ^3 = 1 → ζ ≠ 1 →
        (∀ j, ∀ z : E 0 j, z = 0) →
        (∀ i j, (i ≠ 0 →
          Function.Injective (embed i j) ∧
          (∀ z, deck i j (embed i j z) = ζ • embed i j z) ∧
          (∀ z, deck i j (deck i j z - z) = deck i j z - z))) →
        (∀ i b, (X i * b = b → a i * b = 0 → ∃ z, left i z = b)) →
        (∀ i b, (Y i * b = b → right i b = 0 → ∃ c, X i * c = c ∧ a i * c = b)) →
        (∀ i j, ∀ z : E i j, z = 0) ∧
        ∃ b : Fin 4 → R,
          (∀ i, inv (X i) (Y i) (a i) (b i)))) := by
  classical
  intro k R _ _ _ _ p a E C _ _ _ _ left right embed deck ζ X Y inv hp ha _ hζ h0 he hl hr
  have hz (i : Fin 4) (j : Fin 2) (z : E i j) : z = 0 := by
    by_cases hi : i = 0
    · subst i
      exact h0 j z
    obtain ⟨hinj, hdec, hnil⟩ := he i j hi
    have vanish (v : C i j) (hv : ζ • v = v) : v = 0 := by
      have h : (ζ-1) • v = 0 := by rw [sub_smul, one_smul, hv, sub_self]
      exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hζ)
    have ht := hnil (embed i j z)
    rw [hdec z, map_sub, map_smul, hdec z] at ht
    have hv : ζ • embed i j z - embed i j z = 0 :=
      vanish _ (by rw [smul_sub]; exact ht)
    apply hinj
    rw [map_zero]
    exact vanish _ (sub_eq_zero.mp hv)
  refine ⟨hz, ?_⟩
  have h (i : Fin 4) : ∃ b : R, inv (X i) (Y i) (a i) b := by
    have hx : X i * X i = X i := by dsimp only [X]; split <;> exact hp _
    have hy : Y i * Y i = Y i := by dsimp only [Y]; split <;> exact hp _
    have hya : Y i * a i = a i := by
      calc
        _ = Y i * (Y i * a i * X i) := congrArg (Y i * ·) (ha i).symm
        _ = _ := by rw [← mul_assoc, ← mul_assoc, hy, ha]
    have hax : a i * X i = a i := by simpa only [hya] using ha i
    obtain ⟨c, hc, hca⟩ := hr i (Y i) hy (hz i 1 _)
    let b := c * Y i
    have hxb : X i * b = b := by dsimp only [b]; rw [← mul_assoc, hc]
    have hab : a i * b = Y i := by dsimp only [b]; rw [← mul_assoc, hca, hy]
    refine ⟨b, ha i, ?_, ?_, hab⟩
    · rw [hxb]
      dsimp only [b]
      rw [mul_assoc, hy]
    · have heq : X i * (b * a i - X i) = b * a i - X i := by
        rw [mul_sub, ← mul_assoc, hxb, hx]
      have hker : a i * (b * a i - X i) = 0 := by
        rw [mul_sub, ← mul_assoc, hab, hya, hax, sub_self]
      obtain ⟨z, hleft⟩ := hl i _ heq hker
      rw [hz i 0 z, map_zero] at hleft
      exact sub_eq_zero.mp hleft.symm
  choose b hb using h
  exact ⟨b, hb⟩

end Inv132

namespace Chain132

theorem chain (R : Type) [Ring R] (p : Fin 5 → R) (a b : Fin 4 → R) :
        let X := fun i : Fin 4 => if i = 0 then p 1 else p i.castSucc
        let Y := fun i : Fin 4 => if i = 0 then p 0 else p i.succ
        let inv := fun {B : Type} [Ring B] (x y f g : B) =>
          y*f*x = f ∧ x*g*y = g ∧ g*f = x ∧ f*g = y
        (∀ i, p i * p i = p i) → (∀ i, inv (X i) (Y i) (a i) (b i)) →
          let f := a 3 * a 2 * a 1 * b 0
          let g := a 0 * b 1 * b 2 * b 3
          inv (p 0) (p 4) f g ∧
          ∀ (S : Type) [Ring S] (pull : R →+* S),
            inv (pull (p 0)) (pull (p 4)) (pull f) (pull g) := by
  intro X Y inv hp h f g
  have corner (i j : Fin 5) (w : R) (hw : p j * w * p i = w) :
      p j * w = w ∧ w * p i = w := by
    constructor
    · calc
        _ = p j * (p j * w * p i) := by rw [hw]
        _ = p j * w * p i := by rw [← mul_assoc, ← mul_assoc, hp]
        _ = w := hw
    · calc
        _ = (p j * w * p i) * p i := by rw [hw]
        _ = p j * w * p i := by rw [mul_assoc, hp]
        _ = w := hw
  have comp (i j l : Fin 5) (u v w t : R)
      (h₁ : inv (p i) (p j) u v) (h₂ : inv (p j) (p l) w t) :
      inv (p i) (p l) (w*u) (v*t) := by
    obtain ⟨hu,hv,hvu,huv⟩ := h₁
    obtain ⟨hw,ht,htw,hwt⟩ := h₂
    obtain ⟨hju,hui⟩ := corner i j u hu
    obtain ⟨hiv,_⟩ := corner j i v hv
    obtain ⟨hlw,hwj⟩ := corner j l w hw
    obtain ⟨_,htl⟩ := corner l j t ht
    refine ⟨?_,?_,?_,?_⟩
    · rw [← mul_assoc, hlw, mul_assoc, hui]
    · rw [← mul_assoc, hiv, mul_assoc, htl]
    · rw [mul_assoc v t, ← mul_assoc t w, htw, hju, hvu]
    · rw [mul_assoc w u, ← mul_assoc u v, huv, ← mul_assoc, hwj, hwt]
  have h₀ : inv (p 0) (p 1) (b 0) (a 0) :=
    ⟨(h 0).2.1, (h 0).1, (h 0).2.2.2, (h 0).2.2.1⟩
  have h₁ := comp 0 1 2 (b 0) (a 0) (a 1) (b 1) h₀ (h 1)
  have h₂ := comp 0 2 3 _ _ (a 2) (b 2) h₁ (h 2)
  have h₃ := comp 0 3 4 _ _ (a 3) (b 3) h₂ (h 3)
  have hfg : inv (p 0) (p 4) f g := by
    simpa only [f, g, mul_assoc] using h₃
  refine ⟨hfg, ?_⟩
  intro S _ pull
  obtain ⟨hf,hg,hgf,hfg'⟩ := hfg
  unfold inv
  simp only [← map_mul, hf, hg, hgf, hfg', and_self]

end Chain132

theorem Conjectures.LanglandsBridges.ProjectiveIncidenceAndOrdinaryMarkedComparison : (by
  classical
  exact
    ∀ (u v : ℕ),
      let U := Fin u
      let V := Fin v
      let W := Option (Option (U ⊕ V))
      (∀ (R : Type) [CommRing R] (ρ b p y e d : R)
        (a s t l : U → R) (r x m : V → R),
        let row := fun (z : R) (T : U → R) (X : V → R) (w : R) =>
          fun i : W => Option.elim i w (fun j => Option.elim j z (Sum.elim T X))
        let phase := fun Z : W → R =>
          Z (some none) + (∑ i : U, l i * Z (some (some (Sum.inl i)))) +
            (∑ j : V, m j * Z (some (some (Sum.inr j)))) + e*Z none
        let B := row (p+ρ*b) (fun i => s i - ρ*a i) r (ρ^2)
        let graph := fun Z : W → R => ∀ i j, B i * Z j = B j * Z i
        let Y := row y t x d
        let A := row y t x 1
        let prim := Ideal.span (Set.range Y) = ⊤
        (graph Y → prim → phase Y = 0 → phase B = 0) ∧
        (graph A ↔
          p = -ρ*b + ρ^2*y ∧ (∀ i, s i = ρ*(a i + ρ*t i)) ∧ (∀ j, r j = ρ^2*x j)) ∧
        (IsUnit ρ → (graph Y ↔ ∃! c : R, ∀ i, Y i = c * B i)) ∧
        (phase Y = 0 → prim → Ideal.span (({d} : Set R) ∪ Set.range t ∪ Set.range x) = ⊤) ∧
        (d = 0 → ∀ e' : R, phase Y =
          y + (∑ i, l i*t i) + (∑ j, m j*x j) + e'*d) ∧
        ((∀ i, l i = 0) → (∀ j, m j = 0) → (phase A = 0 ↔ e = -y))) ∧
      (∀ (k R : Type) [Field k] [CharZero k] [Ring R] [Algebra k R]
        (p : Fin 5 → R) (a : Fin 4 → R)
        (E C : Fin 4 → Fin 2 → Type)
        [∀ i j, AddCommGroup (E i j)] [∀ i j, Module k (E i j)]
        [∀ i j, AddCommGroup (C i j)] [∀ i j, Module k (C i j)]
        (left : ∀ i, E i 0 →ₗ[k] R) (right : ∀ i, R →ₗ[k] E i 1)
        (embed : ∀ i j, E i j →ₗ[k] C i j)
        (deck : ∀ i j, C i j →ₗ[k] C i j) (ζ : k),
        let X := fun i : Fin 4 => if i = 0 then p 1 else p i.castSucc
        let Y := fun i : Fin 4 => if i = 0 then p 0 else p i.succ
        let inv := fun {B : Type} [Ring B] (x y f g : B) =>
          y*f*x = f ∧ x*g*y = g ∧ g*f = x ∧ f*g = y
        (∀ i, p i * p i = p i) → (∀ i, Y i * a i * X i = a i) →
        ζ^3 = 1 → ζ ≠ 1 →
        (∀ j, ∀ z : E 0 j, z = 0) →
        (∀ i j, (i ≠ 0 →
          Function.Injective (embed i j) ∧
          (∀ z, deck i j (embed i j z) = ζ • embed i j z) ∧
          (∀ z, deck i j (deck i j z - z) = deck i j z - z))) →
        (∀ i b, (X i * b = b → a i * b = 0 → ∃ z, left i z = b)) →
        (∀ i b, (Y i * b = b → right i b = 0 → ∃ c, X i * c = c ∧ a i * c = b)) →
        (∀ i j, ∀ z : E i j, z = 0) ∧
        ∃ b : Fin 4 → R,
          (∀ i, inv (X i) (Y i) (a i) (b i)) ∧
          let f := a 3 * a 2 * a 1 * b 0
          let g := a 0 * b 1 * b 2 * b 3
          inv (p 0) (p 4) f g ∧
          ∀ (S : Type) [Ring S] (pull : R →+* S),
            inv (pull (p 0)) (pull (p 4)) (pull f) (pull g))) := by
  classical
  intro u v U V W
  refine ⟨Inc132.first u v, ?_⟩
  intro k R _ _ _ _ p a E C _ _ _ _ left right embed deck ζ X Y inv
    hp ha hζ3 hζ h0 he hl hr
  obtain ⟨hz,b,hb⟩ := Inv132.first k R p a E C left right embed deck ζ hp ha hζ3 hζ h0 he hl hr
  exact ⟨hz,b,hb,Chain132.chain R p a b hp hb⟩
