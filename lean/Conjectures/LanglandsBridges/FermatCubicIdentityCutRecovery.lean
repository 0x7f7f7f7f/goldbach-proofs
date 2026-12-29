import Mathlib

namespace Fer133

theorem cubic :
    (∀ (k : Type) [Field k] (r a b t x y v : k),
      (r ≠ 0 → a^3+b^3 = r*t^3 → x^3+y^3 = r*v^3 →
        (a ≠ 0 ∨ b ≠ 0 ∨ t ≠ 0) → (x ≠ 0 ∨ y ≠ 0 ∨ v ≠ 0) →
        (a ≠ 0 ∨ b ≠ 0) ∧
          (a*y = b*x ↔ ∃ (c z : k), c ≠ 0 ∧ z^3 = 1 ∧
            x = c*a ∧ y = c*b ∧ v = c*z*t))) := by
  intro k _ r a b t x y v hr ht hv habt hxyv
  have nz (u w s : k) (hs : u^3+w^3 = r*s^3) (hn : u ≠ 0 ∨ w ≠ 0 ∨ s ≠ 0) :
      u ≠ 0 ∨ w ≠ 0 := by
    by_contra! h
    have hz : s = 0 := by simpa [h.1, h.2, hr] using hs.symm
    simp [h.1, h.2, hz] at hn
  have hab := nz a b t ht habt
  have hxy := nz x y v hv hxyv
  refine ⟨hab, ?_, ?_⟩
  · intro h
    have hprop : ∃ c, x = c*a ∧ y = c*b := by
      rcases hab with ha | hb
      · refine ⟨x/a, (div_mul_cancel₀ x ha).symm, ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm y, h, mul_comm b]
      · refine ⟨y/b, ?_, (div_mul_cancel₀ y hb).symm⟩
        rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm x, ← h, mul_comm a]
    obtain ⟨c, hx, hy⟩ := hprop
    have hc : c ≠ 0 := by
      intro hc
      simp [hx, hy, hc] at hxy
    have hpow : v^3 = (c*t)^3 := by
      apply mul_left_cancel₀ hr
      rw [← hv, hx, hy, mul_pow, mul_pow, ← mul_add, ht, mul_pow]
      ring
    by_cases hct : c*t = 0
    · have hv0 : v = 0 := by simpa [hct] using hpow
      exact ⟨c, 1, hc, one_pow _, hx, hy, by rw [hv0, mul_one, hct]⟩
    · refine ⟨c, v/(c*t), hc, ?_, hx, hy, ?_⟩
      · rw [div_pow, hpow, div_self (pow_ne_zero _ hct)]
      · rw [mul_comm c, mul_assoc, div_mul_cancel₀ _ hct]
  · rintro ⟨c, z, _, _, hx, hy, _⟩
    rw [hx, hy]
    ring

end Fer133

namespace Line133

theorem rank : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (z : E),
      z^3 = 1 → z ≠ 1 →
      let J := ZMod 3
      let shift := fun (f : J → E) => fun i => f (i+1)
      let regular := fun f : J → E => ∀ i, shift f i = z * f i
      let line := Submodule.span E {f : J → E | regular f}
      Module.finrank E ↥line = 1) := by
  intro E _ _ z h3 _ J shift regular line
  let v : J → E := fun i => z ^ i.val
  have casesJ (i : J) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hv : regular v := by
    intro i
    rcases casesJ i with rfl|rfl|rfl
    · change z^1 = z*z^0
      ring
    · change z^2 = z*z^1
      ring
    · change z^0 = z*z^2
      rw [pow_zero, ← h3]
      ring
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    change z^0 = 0 at h0
    exact one_ne_zero ((pow_zero z).symm.trans h0)
  have he : line = Submodule.span E {v} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro f hf
      change regular f at hf
      have h1 : f 1 = z * f 0 := hf 0
      have h2 : f 2 = z * f 1 := hf 1
      apply Submodule.mem_span_singleton.mpr
      refine ⟨f 0, ?_⟩
      funext i
      rcases casesJ i with rfl|rfl|rfl
      · change f 0 * z^0 = f 0
        ring
      · change f 0 * z^1 = f 1
        rw [h1]
        ring
      · change f 0 * z^2 = f 2
        rw [h2, h1]
        ring
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span hv)
  rw [he]
  exact finrank_span_singleton hv0

end Line133

namespace Cut133

theorem main : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (z : E),
      z^3 = 1 → z ≠ 1 →
      let J := ZMod 3
      ∀ (V W C H : Type) [AddCommGroup V] [Module E V]
        [AddCommGroup W] [Module E W] [AddCommGroup C] [Module E C]
        [AddCommGroup H] [Module E H]
        (D : Module.End E W) (M : Module.End E C) (N : Module.End E H)
        (loc : W →ₗ[E] C) (mapQ : C →ₗ[E] H) (q : (J → V) →ₗ[E] H),
        let eig := LinearMap.ker (D - z • (1 : Module.End E W))
        let pick := fun f : J → V =>
          f 0 + z^2 • f 1 + z • f 2
        LinearMap.ker loc = ⊥ → LinearMap.range loc = ⊤ →
        LinearMap.ker mapQ = ⊥ → LinearMap.range mapQ = ⊤ →
        (∀ w, loc (D w) = M (loc w)) →
        (∀ x, mapQ (M x) = N (mapQ x)) →
        (∀ f, q (fun i => f (i+1)) = N (q f)) →
        (∀ f, (q f = 0 ↔ ∃ a, ∀ i, f i = a)) →
        Function.Surjective q →
        ∃! e : ↥eig ≃ₗ[E] V, ∀ (w : ↥eig) f,
          (q f = mapQ (loc w.val) → e w = pick f)) := by
  classical
  intro E _ _ z h3 hz J V W C H _ _ _ _ _ _ _ _ D M N loc mapQ q eig pick hl hL hm hM hD hN hs hq hsur
  have hp : 1 + z^2 + z = 0 := by
    apply (mul_eq_zero.mp (show (1 + z^2 + z) * (z - 1) = 0 by linear_combination h3)).resolve_right
    exact sub_ne_zero.mpr hz
  have hn : 1 - z^2 ≠ 0 := by
    intro h
    apply hz
    rw [show z = z * z^2 by rw [← sub_eq_zero.mp h, mul_one], ← pow_succ', h3]
  let L := mapQ.comp loc
  have hli : Function.Injective L :=
    (LinearMap.ker_eq_bot.mp hm).comp (LinearMap.ker_eq_bot.mp hl)
  have hls : Function.Surjective L :=
    (LinearMap.range_eq_top.mp hM).comp (LinearMap.range_eq_top.mp hL)
  have hLD (w : W) : L (D w) = N (L w) := by
    simp only [L, LinearMap.comp_apply, hD, hN]
  let P : (J → V) →ₗ[E] V :=
    { toFun := pick
      map_add' := by
        intro f g
        simp only [pick, Pi.add_apply, smul_add]
        abel
      map_smul' := by
        intro c f
        simp only [pick, Pi.smul_apply, RingHom.id_apply]
        module }
  have hpick (f g : J → V) (h : q f = q g) : P f = P g := by
    obtain ⟨a, ha⟩ := (hq (f - g)).mp (by rw [map_sub, h, sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub]
    change (f - g) 0 + z^2 • (f - g) 1 + z • (f - g) 2 = 0
    rw [ha, ha, ha]
    calc
      _ = (1 + z^2 + z) • a := by rw [add_smul, add_smul, one_smul]
      _ = 0 := by rw [hp, zero_smul]
  obtain ⟨g, hg⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  have hgg : Function.RightInverse g q := LinearMap.ext_iff.mp hg
  let e : ↥eig →ₗ[E] V := P.comp (g.comp (L.comp eig.subtype))
  have he (w : ↥eig) (f : J → V) (hf : q f = L w) : e w = pick f :=
    hpick _ _ ((hgg (L w)).trans hf.symm)
  have hi : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    intro w hw
    obtain ⟨f, hf⟩ := hsur (L w)
    have hE : D w = z • (w : W) := sub_eq_zero.mp (LinearMap.mem_ker.mp w.property)
    have hshift : q ((fun i => f (i+1)) - z • f) = 0 := by
      rw [map_sub, hs, map_smul, hf, ← hLD, hE, map_smul, sub_self]
    obtain ⟨a, ha⟩ := (hq _).mp hshift
    have hd : f 2 - z • f 1 = f 1 - z • f 0 := (ha 1).trans (ha 0).symm
    have hf2 : f 2 = f 1 - z • f 0 + z • f 1 := sub_eq_iff_eq_add.mp hd
    have h01 : f 0 = f 1 := by
      apply sub_eq_zero.mp
      apply (smul_eq_zero.mp (show (1 - z^2) • (f 0 - f 1) = (0:V) from ?_)).resolve_left hn
      calc
        _ = pick f - (1 + z^2 + z) • f 1 := by
          unfold pick
          rw [hf2]
          module
        _ = 0 := by rw [hp, zero_smul, sub_zero, ← he w f hf, hw]
    have h21 : f 2 = f 1 := by rw [hf2, h01, sub_add_cancel]
    have hq0 : q f = 0 := by
      apply (hq f).mpr
      refine ⟨f 1, ?_⟩
      intro i
      change ZMod 3 at i
      fin_cases i
      · exact h01
      · rfl
      · exact h21
    apply Subtype.ext
    apply hli
    change L w = L 0
    rw [← hf, hq0, map_zero]
  have hsu : Function.Surjective e := by
    intro b
    let a : V := (3:E)⁻¹ • b
    let f : J → V := ![a, z • a, z^2 • a]
    have hshift : (fun i => f (i+1)) = z • f := by
      funext i
      change ZMod 3 at i
      fin_cases i
      · rfl
      · change z^2 • a = z • z • a
        rw [pow_two, mul_smul]
      · change a = z • z^2 • a
        rw [← mul_smul, ← pow_succ', h3, one_smul]
    obtain ⟨w, hw⟩ := hls (q f)
    have hw' : w ∈ eig := by
      apply LinearMap.mem_ker.mpr
      apply sub_eq_zero.mpr
      apply hli
      change L (D w) = L (z • w)
      rw [hLD, map_smul, hw, ← hs, hshift, map_smul]
    refine ⟨⟨w, hw'⟩, ?_⟩
    rw [he _ f hw.symm]
    change a + z^2 • z • a + z • z^2 • a = b
    rw [← mul_smul (z^2) z a, ← mul_smul z (z^2) a, ← pow_succ, ← pow_succ', h3, one_smul]
    calc
      _ = (3:E) • a := by module
      _ = b := smul_inv_smul₀ (by norm_num : (3:E) ≠ 0) b
  refine ⟨LinearEquiv.ofBijective e ⟨hi, hsu⟩, he, ?_⟩
  intro e' he'
  apply LinearEquiv.ext
  intro w
  obtain ⟨f, hf⟩ := hsur (L w)
  exact (he' w f hf).trans (he w f hf).symm

end Cut133

theorem Conjectures.LanglandsBridges.FermatCubicIdentityCutRecovery : (by
  classical
  exact
    (∀ (k : Type) [Field k] (r a b t x y v : k),
      (r ≠ 0 → a^3+b^3 = r*t^3 → x^3+y^3 = r*v^3 →
        (a ≠ 0 ∨ b ≠ 0 ∨ t ≠ 0) → (x ≠ 0 ∨ y ≠ 0 ∨ v ≠ 0) →
        (a ≠ 0 ∨ b ≠ 0) ∧
          (a*y = b*x ↔ ∃ (c z : k), c ≠ 0 ∧ z^3 = 1 ∧
            x = c*a ∧ y = c*b ∧ v = c*z*t))) ∧
    ∀ (E : Type) [Field E] [CharZero E] (z : E),
      z^3 = 1 → z ≠ 1 →
      let J := ZMod 3
      let shift := fun (f : J → E) => fun i => f (i+1)
      let regular := fun f : J → E => ∀ i, shift f i = z * f i
      let line := Submodule.span E {f : J → E | regular f}
      Module.finrank E ↥line = 1 ∧
      ∀ (V W C H : Type) [AddCommGroup V] [Module E V]
        [AddCommGroup W] [Module E W] [AddCommGroup C] [Module E C]
        [AddCommGroup H] [Module E H]
        (D : Module.End E W) (M : Module.End E C) (N : Module.End E H)
        (loc : W →ₗ[E] C) (mapQ : C →ₗ[E] H) (q : (J → V) →ₗ[E] H),
        let eig := LinearMap.ker (D - z • (1 : Module.End E W))
        let pick := fun f : J → V =>
          f 0 + z^2 • f 1 + z • f 2
        LinearMap.ker loc = ⊥ → LinearMap.range loc = ⊤ →
        LinearMap.ker mapQ = ⊥ → LinearMap.range mapQ = ⊤ →
        (∀ w, loc (D w) = M (loc w)) →
        (∀ x, mapQ (M x) = N (mapQ x)) →
        (∀ f, q (fun i => f (i+1)) = N (q f)) →
        (∀ f, (q f = 0 ↔ ∃ a, ∀ i, f i = a)) →
        Function.Surjective q →
        ∃! e : ↥eig ≃ₗ[E] V, ∀ (w : ↥eig) f,
          (q f = mapQ (loc w.val) → e w = pick f)) := by
  refine ⟨Fer133.cubic, ?_⟩
  intro E _ _ z h3 hz J shift regular line
  exact ⟨Line133.rank E z h3 hz, Cut133.main E z h3 hz⟩
