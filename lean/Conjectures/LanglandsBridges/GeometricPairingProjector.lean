import Conjectures.LanglandsBridges.GeometricPairingProjector.Spread
import Conjectures.LanglandsBridges.GeometricPairingProjector.Indicator
import Conjectures.LanglandsBridges.GeometricPairingProjector.Char

theorem Conjectures.LanglandsBridges.GeometricPairingProjector : (by
  classical
  exact
    ∀ (k Ω S Γ B R H M N I : Type*) [Field k] [CharZero k] [IsAlgClosed k]
      [Fintype Ω] [Fintype S] [CommRing B] [Algebra k B]
      [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [CommRing H] [Algebra k H]
      [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
      (o : Ω) (n : ℕ) (d : S → ℕ) (m : Ω → S → ℕ)
      (U : Set (Ω → k)) (q : Ω → k) (s : Γ → Ω → k)
      (P : (Ω → k) →ₐ[k] Module.End k M) (p : (Ω → k) →ₐ[k] R)
      (act : R →ₐ[k] Module.End k N) (he : H →ₐ[k] R)
      (A : B →ₗ[k] Module.End k M) (e : B)
      (y : M) (z : N) (f : M →ₗ[k] k) (g : N →ₗ[k] k)
      (C : Submodule k M) (T : I → Module.End k M) (val : I → k),
      let t := fun w : Ω => if w = o then (1 : k) else 0
      let span := Submodule.span k (Set.range s)
      let pair := fun h => g (act (p h) z) / g z
      (∀ i, 0 < d i) →
      (∀ w, ∑ i, d i * m w i = n) →
      (∀ i, (fun w => (m w i : k)) ∈ Submodule.span k U) →
      (∀ w, (m w = m o → q w = t w)) →
      (∀ a : List (Ω → k), (a.length ≤ n → (∀ b, (b ∈ a → b ∈ U)) →
        q * a.prod ∈ span)) →
      (∀ b : B, (b * b = b → b = 0 ∨ b = 1)) →
      e * e = e → e ≠ 0 → A 1 = P t →
      f y ≠ 0 → g z ≠ 0 →
      (∀ a, f (P (s a) y) / f y = pair (s a)) →
      (∀ x, A e x ∈ C ∧ ∀ i, T i (A e x) = val i • A e x) →
      t ∈ span ∧ A e = P t ∧
      f (A e y) / f y = pair t ∧
      (pair t ≠ 0 → ∃ x : M, x = A e y ∧ x ≠ 0 ∧ x ∈ C ∧
        ∀ i, T i x = val i • x) ∧
      (∀ a : Ideal H,
        ((∀ h, (h ∈ a → ∀ v, g (act (he h) v) = 0)) →
          (∀ χ : R →ₐ[k] k, ((∀ h, (h ∈ a → χ (he h) = 0)) → χ (p t) = 1)) →
          (∀ v, g (act (p t) v) = g v) ∧ pair t = 1))) := by
  classical
  intro k Ω S Γ B R H M N I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o n d m U q s P p
    act he A e y z f g C T val t span pair hd hm hu hq ha hid hee he0 h1 _ hg hp ht
  have hx : t ∈ span := by
    obtain ⟨l,c,hl,hl',et⟩ := GeoProj.indicator k Ω S o n d m q t (fun _ => rfl) hd hm hq
    rw [et]
    exact span.smul_mem c (GeoProj.spread k Ω S n m U q span hu ha l hl' hl)
  have hA : A e = P t := by rw [(hid e hee).resolve_left he0,h1]
  have equal (v : Ω → k) (hv : v ∈ span) : f (P v y) / f y = pair v := by
    dsimp only [pair]
    induction hv using Submodule.span_induction with
    | mem x h => obtain ⟨i,rfl⟩ := h; exact hp i
    | zero => simp
    | add u v _ _ hu hv =>
      simp only [map_add, LinearMap.add_apply, add_div, hu, hv]
    | smul a u _ hu =>
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_div_assoc,hu]
  have hy : f (A e y) / f y = pair t := hA.symm ▸ equal t hx
  refine ⟨hx,hA,hy,fun h => ⟨A e y,rfl,?_,ht y⟩,?_⟩
  · intro he'
    apply h
    rw [← hy,he', map_zero,zero_div]
  intro a h0 hc
  have ht2 : t * t = t := by
    funext w
    by_cases h : w = o <;> simp [t,h]
  have hpt : p t * p t = p t := by rw [← map_mul,ht2]
  have heq := GeoProj.char k R H N act he g (p t) hpt a h0 hc
  exact ⟨heq,by dsimp only [pair]; rw [heq, div_self hg]⟩
