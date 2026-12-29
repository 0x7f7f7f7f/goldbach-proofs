import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Module.Submodule.Lattice

theorem jetSquare (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2] [Field K]
    [Algebra k K] [CharP K 2] (T B : Submodule k K) [FiniteDimensional k T]
    (h : ∀ x : K, x ∈ B ↔ ∃ y ∈ T, y ^ 2 = x) :
    Module.finrank k B = Module.finrank k T := by
  let f : T →+ B := {
    toFun := fun t => ⟨(t.val)^2, (h _).mpr ⟨t.val, t.property, rfl⟩⟩
    map_zero' := Subtype.ext (map_zero (frobenius K 2))
    map_add' := fun t s => Subtype.ext (map_add (frobenius K 2) t.val s.val) }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (frobenius_inj K 2 (congrArg Subtype.val hxy))
    · intro x
      obtain ⟨y, hy, hyx⟩ := (h x.val).mp x.property
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  let e := AddEquiv.ofBijective f hf
  have hr : Module.rank k T = Module.rank k B := by
    refine rank_eq_of_equiv_equiv (frobeniusEquiv k 2) e (frobeniusEquiv k 2).bijective ?_
    intro c t
    apply Subtype.ext
    change (c • t.val)^2 = c^2 • t.val^2
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]
  exact congrArg Cardinal.toNat hr.symm

-- JETDIM

theorem jetDim : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [Field K] [Algebra k K] [CharP K 2]
      (P : Type) (ord : P → K → ℤ) (A : P → ℤ) (g l : ℕ)
      (V : ℕ → Submodule k K),
      0 < l →
      (∀ p : P, ∀ x : K, x ≠ 0 → ord p (x ^ 2) = 2 * ord p x) →
      (∀ j : ℕ, 1 ≤ j → (∀ x : K, x ∈ V j ↔
        x = 0 ∨ ∀ p : P, 0 ≤ ord p x + (j : ℤ) * A p)) →
      (∀ j : ℕ, 1 ≤ j → FiniteDimensional k ↥(V j)) →
      (∀ j : ℕ, 2 ≤ j → Module.finrank k ↥(V j) + g = j * l + 1) →
      let power := fun (e : ℕ) (T : Submodule k K) (B : Submodule k K) =>
        ∀ x : K, x ∈ B ↔ ∃ y ∈ T, y ^ e = x
      let residual := fun (h e : ℕ) (R : Submodule k K) =>
        ∃ B : Submodule k K, power e (V h) B ∧ Disjoint R B ∧ R ⊔ B = V (e * h)
      ∀ (R₂₄ R₂₀ R₁₈ R₃₀ : Submodule k K),
        residual 3 8 R₂₄ → residual 5 4 R₂₀ → residual 9 2 R₁₈ →
        residual 15 2 R₃₀ →
        ∃ (X Y Z U : Submodule k K),
          (∀ a : K, a ∈ X ↔ a ∈ R₂₄ ∧ ∃ x ∈ V 12, x ^ 2 = a) ∧
          (∀ b : K, b ∈ Y ↔ b ∈ R₂₀ ∧ ∃ y ∈ V 10, y ^ 2 = b) ∧
          (∀ a : K, a ∈ Z ↔ a ∈ R₂₄ ∧ ∃ x ∈ V 6, x ^ 4 = a) ∧
          (∀ u : K, u ∈ U ↔ u ∈ V 12 ∧ u ^ 2 ∈ Z) ∧
          FiniteDimensional k ↥U ∧
          Module.finrank k (↥X × ↥Y) = 14 * l ∧
          Module.finrank k (↥U × ↥Y × ↥R₁₈) = 17 * l ∧
          Module.finrank k (↥Z × ↥Y) = 8 * l) := by
  classical
  intro k K _ _ _ _ _ _ P ord A g l V _ ho hv hfin hd power residual R₂₄ R₂₀ R₁₈ R₃₀
    h24 h20 h18 _
  have hsm (a : k) (x : K) : (a • x)^2 = a^2 • x^2 := by
    rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]
  let σ := frobeniusEquiv k 2
  have hσ := RingHomInvPair.of_ringEquiv σ
  have hσ' := RingHomInvPair.of_ringEquiv_symm σ
  let Fr : K →ₛₗ[(σ : k →+* k)] K := {
    toFun := fun x => x ^ 2
    map_add' := fun x y => map_add (frobenius K 2) x y
    map_smul' := fun c x => hsm c x }
  let S : Submodule k K → Submodule k K := fun T => T.map Fr
  have h2 (T : Submodule k K) : power 2 T (S T) := fun _ => Iff.rfl
  have hdouble {e : ℕ} {T B : Submodule k K} (h : power e T B) :
      power (e*2) T (S B) := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (h y).mp hy
      exact ⟨z, hz, pow_mul z e 2⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y^e, (h _).mpr ⟨y,hy,rfl⟩, (pow_mul y e 2).symm⟩
  have hsmon {T B : Submodule k K} (h : T ≤ B) : S T ≤ S B := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y,h hy,rfl⟩
  have hsV (j : ℕ) (hj : 1 ≤ j) : S (V j) ≤ V (2*j) := by
    rintro x ⟨y, hy, rfl⟩
    change y^2 ∈ V (2*j)
    apply (hv _ (by omega) _).mpr
    by_cases h : y = 0
    · exact Or.inl (by rw [h, zero_pow (by decide : 2 ≠ 0)])
    right
    intro p
    have h' := ((hv j hj y).mp hy).resolve_left h p
    rw [ho p y h, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← mul_add]
    exact mul_nonneg (by decide) h'
  have cut {R B W T : Submodule k K} [FiniteDimensional k W]
      (hdj : Disjoint R B) (hsup : R ⊔ B = W) (hBT : B ≤ T) (hTW : T ≤ W) :
      Module.finrank k ↥(R ⊓ T) + Module.finrank k B = Module.finrank k T := by
    have : FiniteDimensional k ↥B := Submodule.finiteDimensional_of_le (hBT.trans hTW)
    have : FiniteDimensional k ↥T := Submodule.finiteDimensional_of_le hTW
    have hh : (R ⊓ T) ⊔ B = T := by
      rw [sup_comm, ← sup_inf_assoc_of_le R hBT, sup_comm B, hsup, inf_eq_right.mpr hTW]
    have dd : Disjoint (R ⊓ T) B := hdj.mono_left inf_le_left
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, hh, dd.eq_bot, finrank_bot, add_zero]
  obtain ⟨B24, hp24, hd24, hs24⟩ := h24
  obtain ⟨B20, hp20, hd20, hs20⟩ := h20
  obtain ⟨B18, hp18, hd18, hs18⟩ := h18
  have hb24 : B24 = S (S (S (V 3))) :=
    Submodule.ext fun x => (hp24 x).trans ((hdouble (hdouble (h2 (V 3)))) x).symm
  have hb20 : B20 = S (S (V 5)) :=
    Submodule.ext fun x => (hp20 x).trans ((hdouble (h2 (V 5))) x).symm
  subst B24 B20
  change R₂₄ ⊔ S (S (S (V 3))) = V 24 at hs24
  change R₂₀ ⊔ S (S (V 5)) = V 20 at hs20
  change R₁₈ ⊔ B18 = V 18 at hs18
  have h36 : S (V 3) ≤ V 6 := hsV 3 (by decide)
  have h510 : S (V 5) ≤ V 10 := hsV 5 (by decide)
  have h612 : S (V 6) ≤ V 12 := hsV 6 (by decide)
  have h1020 : S (V 10) ≤ V 20 := hsV 10 (by decide)
  have h1224 : S (V 12) ≤ V 24 := hsV 12 (by decide)
  let X := R₂₄ ⊓ S (V 12)
  let Y := R₂₀ ⊓ S (V 10)
  let Z := R₂₄ ⊓ S (S (V 6))
  let U : Submodule k K := V 12 ⊓ Z.comap Fr
  have hpU : power 2 U Z := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (h2 (V 12) x).mp (hsmon h612 hx.2)
      exact ⟨y,⟨hy,hx⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy.2
  have f3 := hfin 3 (by decide)
  have f5 := hfin 5 (by decide)
  have f6 := hfin 6 (by decide)
  have f9 := hfin 9 (by decide)
  have f10 := hfin 10 (by decide)
  have f12 := hfin 12 (by decide)
  have f18 := hfin 18 (by decide)
  have f20 := hfin 20 (by decide)
  have f24 := hfin 24 (by decide)
  have fs3 := Submodule.finiteDimensional_of_le h36
  have fs5 := Submodule.finiteDimensional_of_le h510
  have fs6 := Submodule.finiteDimensional_of_le h612
  have fss3 := Submodule.finiteDimensional_of_le ((hsmon h36).trans h612)
  have fs10 := Submodule.finiteDimensional_of_le h1020
  have fs12 := Submodule.finiteDimensional_of_le h1224
  have fss6 := Submodule.finiteDimensional_of_le ((hsmon h612).trans h1224)
  have fu : FiniteDimensional k ↥U :=
    Submodule.finiteDimensional_of_le (show U ≤ V 12 from fun _ hx => hx.1)
  have fr18 : FiniteDimensional k ↥R₁₈ :=
    Submodule.finiteDimensional_of_le (show R₁₈ ≤ V 18 from hs18 ▸ le_sup_left)
  have fb18 : FiniteDimensional k ↥B18 :=
    Submodule.finiteDimensional_of_le (show B18 ≤ V 18 from hs18 ▸ le_sup_right)
  have hX := cut hd24 hs24 ((hsmon (hsmon h36)).trans (hsmon h612)) h1224
  have hY := cut hd20 hs20 (hsmon h510) h1020
  have hZ := cut hd24 hs24 (hsmon (hsmon h36)) ((hsmon h612).trans h1224)
  have hR := Submodule.finrank_sup_add_finrank_inf_eq R₁₈ B18
  rw [hs18, hd18.eq_bot, finrank_bot, add_zero, jetSquare k K _ _ hp18] at hR
  have sr (T : Submodule k K) [FiniteDimensional k T] :
      Module.finrank k ↥(S T) = Module.finrank k T := jetSquare k K _ _ (h2 T)
  change Module.finrank k X + Module.finrank k ↥(S (S (S (V 3)))) =
    Module.finrank k ↥(S (V 12)) at hX
  change Module.finrank k Y + Module.finrank k ↥(S (S (V 5))) =
    Module.finrank k ↥(S (V 10)) at hY
  change Module.finrank k Z + Module.finrank k ↥(S (S (S (V 3)))) =
    Module.finrank k ↥(S (S (V 6))) at hZ
  rw [sr, sr, sr, sr] at hX
  rw [sr, sr, sr] at hY
  rw [sr, sr, sr, sr, sr] at hZ
  have hU := jetSquare k K U Z hpU
  have d3 := hd 3 (by decide)
  have d5 := hd 5 (by decide)
  have d6 := hd 6 (by decide)
  have d9 := hd 9 (by decide)
  have d10 := hd 10 (by decide)
  have d12 := hd 12 (by decide)
  have d18 := hd 18 (by decide)
  refine ⟨X,Y,Z,U, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, fun _ => Iff.rfl, fu, ?_⟩
  · intro a
    exact and_congr_right fun _ => hdouble (h2 (V 6)) a
  · simp only [Module.finrank_prod]
    omega

theorem jetConj (k K L : Type) [Field k] [IsAlgClosed k] [CharP k 2]
    [Field K] [Algebra k K] [CharP K 2] [Field L] [Algebra k L] [CharP L 2]
    (p : K →ₗ[k] L) : ∃ J : K →ₗ[k] L, ∀ x : K, J (x ^ 2) = (p x) ^ 2 := by
  let σ := frobeniusEquiv k 2
  have hσ := RingHomInvPair.of_ringEquiv σ
  have hσ' := RingHomInvPair.of_ringEquiv_symm σ
  let F : K →ₛₗ[(σ : k →+* k)] K := {
    toFun := fun x => x ^ 2
    map_add' := fun x y => map_add (frobenius K 2) x y
    map_smul' := fun c x => by
      change (c • x)^2 = c^2 • x^2
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow] }
  let G : K →ₛₗ[(σ : k →+* k)] L := {
    toFun := fun x => (p x) ^ 2
    map_add' := fun x y => by rw [map_add]; exact map_add (frobenius L 2) (p x) (p y)
    map_smul' := fun c x => by
      change (p (c • x))^2 = c^2 • (p x)^2
      rw [map_smul, Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow] }
  let e := LinearEquiv.ofInjective F (show Function.Injective F from frobenius_inj K 2)
  let g : LinearMap.range F →ₗ[k] L := G.comp e.symm.toLinearMap
  obtain ⟨J, hJ⟩ := g.exists_extend
  refine ⟨J, fun x => ?_⟩
  change (J.comp (LinearMap.range F).subtype) (e x) = G x
  rw [hJ]
  change G (e.symm (e x)) = G x
  rw [e.symm_apply_apply]

theorem jetDual (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2]
    [Field K] [Algebra k K] [CharP K 2] (U Y R : Submodule k K) (pr : K →ₗ[k] K) :
    let B := K × K × K × K
    let T := ↥U × ↥Y × ↥R
    let t := fun v : T =>
      ((v.1.val ^ 2, v.2.1.val, v.2.2.val, pr (v.1.val * v.2.2.val)) : B)
    ∀ f : T →ₗ[k] k, ∃ g h : B →ₗ[k] k,
      ∀ v : T, (f v) ^ 2 = g (t v) + (h (t v)) ^ 2 := by
  intro B T t f
  let p : K →ₗ[k] k := (f.comp (LinearMap.inl k U (↥Y × ↥R))).comp U.subtype.leftInverse
  obtain ⟨J, hJ⟩ := jetConj k K k p
  let g : B →ₗ[k] k := J.comp (LinearMap.fst k K (K × K × K))
  let r : B →ₗ[k] (↥Y × ↥R) :=
    (Y.subtype.leftInverse.prodMap (R.subtype.leftInverse.comp (LinearMap.fst k K K))).comp
      (LinearMap.snd k K (K × K × K))
  let h : B →ₗ[k] k := (f.comp (LinearMap.inr k U (↥Y × ↥R))).comp r
  refine ⟨g, h, fun v => ?_⟩
  have hg : g (t v) = (f (v.1, 0))^2 := by
    change J (v.1.val^2) = _
    rw [hJ]
    change (f (U.subtype.leftInverse (U.subtype v.1), 0))^2 = _
    rw [LinearMap.leftInverse_apply_of_inj U.ker_subtype]
  have hh : h (t v) = f (0, v.2) := by
    change f (0, Y.subtype.leftInverse (Y.subtype v.2.1),
      R.subtype.leftInverse (R.subtype v.2.2)) = _
    rw [LinearMap.leftInverse_apply_of_inj Y.ker_subtype,
      LinearMap.leftInverse_apply_of_inj R.ker_subtype]
  have hf : f v = f (v.1, 0) + f (0, v.2) := by
    rw [← map_add]
    apply congrArg f
    exact Prod.ext (add_zero v.1).symm (zero_add v.2).symm
  rw [hg, hh, hf]
  exact map_add (frobenius k 2) _ _

theorem jetRange : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [Field K] [Algebra k K] [CharP K 2]
      (P : Type) (ord : P → K → ℤ) (A : P → ℤ) (g l : ℕ)
      (V : ℕ → Submodule k K),
      0 < l →
      (∀ p : P, ∀ x : K, x ≠ 0 → ord p (x ^ 2) = 2 * ord p x) →
      (∀ j : ℕ, 1 ≤ j → (∀ x : K, x ∈ V j ↔
        x = 0 ∨ ∀ p : P, 0 ≤ ord p x + (j : ℤ) * A p)) →
      (∀ j : ℕ, 1 ≤ j → FiniteDimensional k ↥(V j)) →
      (∀ j : ℕ, 2 ≤ j → Module.finrank k ↥(V j) + g = j * l + 1) →
      let power := fun (e : ℕ) (T : Submodule k K) (B : Submodule k K) =>
        ∀ x : K, x ∈ B ↔ ∃ y ∈ T, y ^ e = x
      let residual := fun (h e : ℕ) (R : Submodule k K) =>
        ∃ B : Submodule k K, power e (V h) B ∧ Disjoint R B ∧ R ⊔ B = V (e * h)
      let sq := fun x : K => ∃ y : K, y ^ 2 = x
      let fourth := fun x : K => ∃ y : K, y ^ 4 = x
      let Q := fun a b c d : K => sq a ∧ sq b ∧ sq c ∧ sq d
      let L := fun a b c d : K =>
        fourth a ∧ sq b ∧ ∃ u : K, u ^ 2 = a ∧ sq (d + u * c)
      let F := fun a b c d : K => fourth a ∧ sq b ∧ sq c ∧ sq d
      let D := fun a b c d : K => fourth a ∧ fourth b ∧ sq c ∧ sq d
      let Bor := fun a b c d : K => (∃ x : K, x ^ 8 = a) ∧ fourth b ∧ sq c ∧ sq d
      let proper := fun a b c d : K =>
        Q a b c d ∨ L a b c d ∨ F a b c d ∨ D a b c d ∨ Bor a b c d
      ∀ (R₂₄ R₂₀ R₁₈ R₃₀ : Submodule k K) (pr : K →ₗ[k] K),
        residual 3 8 R₂₄ → residual 5 4 R₂₀ → residual 9 2 R₁₈ →
        residual 15 2 R₃₀ →
        (∀ x ∈ R₃₀, pr x = x) →
        (∀ x ∈ V 15, pr (x ^ 2) = 0) →
        (∀ x ∈ V 12, ∀ y ∈ V 18, x * y ∈ V 30) →
        ∀ (X Y Z U : Submodule k K) (J : K →ₗ[k] K),
          (∀ a : K, a ∈ X ↔ a ∈ R₂₄ ∧ ∃ x ∈ V 12, x ^ 2 = a) →
          (∀ b : K, b ∈ Y ↔ b ∈ R₂₀ ∧ ∃ y ∈ V 10, y ^ 2 = b) →
          (∀ a : K, a ∈ Z ↔ a ∈ R₂₄ ∧ ∃ x ∈ V 6, x ^ 4 = a) →
          (∀ u : K, u ∈ U ↔ u ∈ V 12 ∧ u ^ 2 ∈ Z) →
          (∀ x : K, J (x ^ 2) = (pr x) ^ 2) →
          let B := K × K × K × K
          let T := ↥U × ↥Y × ↥R₁₈
          let q := fun v : ↥X × ↥Y => ((v.1.val, v.2.val, 0, 0) : B)
          let t := fun v : T =>
            ((v.1.val ^ 2, v.2.1.val, v.2.2.val, pr (v.1.val * v.2.2.val)) : B)
          let C := fun a b c d : K => a ∈ R₂₄ ∧ b ∈ R₂₀ ∧ c ∈ R₁₈ ∧ d ∈ R₃₀
          (∀ a b c d : K,
            ((a, b, c, d) ∈ Set.range q ↔ a ∈ X ∧ b ∈ Y ∧ c = 0 ∧ d = 0) ∧
            ((a, b, c, d) ∈ Set.range t ↔
              a ∈ Z ∧ b ∈ Y ∧ c ∈ R₁₈ ∧ d ∈ R₃₀ ∧ d ^ 2 = J (a * c ^ 2)) ∧
            ((a, b, c, d) ∈ Set.range t ↔
              a ∈ Z ∧ b ∈ Y ∧ c ∈ R₁₈ ∧ ∃ u : K, u ^ 2 = a ∧ d = pr (u * c)))) := by
  classical
  intro k K _ _ _ _ _ _ P ord A g l V _ ho hv _ _
    power residual sq fourth Q L F D Bor proper R₂₄ R₂₀ R₁₈ R₃₀ pr
    _ _ h18 h30 hfix hkill hmul X Y Z U J _ _ hZ hU hJ B T q t C a b c d
  have sqinj {x y : K} (h : x^2 = y^2) : x = y := (frobenius K 2).injective h
  have hroot (a : K) (ha : a ∈ Z) : ∃ u ∈ U, u^2 = a := by
    obtain ⟨x, hx, hx4⟩ := ((hZ a).mp ha).2
    have hx2 : x^2 ∈ V 12 := by
      apply (hv 12 (by decide) _).mpr
      rcases (hv 6 (by decide) x).mp hx with hzero | hval
      · left
        rw [hzero, zero_pow (by decide : (2:ℕ) ≠ 0)]
      by_cases hzero : x = 0
      · left
        rw [hzero, zero_pow (by decide : (2:ℕ) ≠ 0)]
      right
      intro p
      have h := hval p
      rw [ho p x hzero]
      norm_num at h ⊢
      omega
    have hxx : (x^2)^2 = a := by rw [← pow_mul]; exact hx4
    exact ⟨x^2, (hU _).mpr ⟨hx2, hxx.symm ▸ ha⟩, hxx⟩
  have hpr (u c : K) (hu : u ∈ U) (hc : c ∈ R₁₈) : pr (u*c) ∈ R₃₀ := by
    obtain ⟨N, _, _, hN⟩ := h18
    obtain ⟨S, hS, _, hSS⟩ := h30
    have hc' : c ∈ V (2*9) := by
      rw [← hN]
      exact (show R₁₈ ≤ R₁₈ ⊔ N from le_sup_left) hc
    have huc : u*c ∈ R₃₀ ⊔ S := by
      rw [hSS]
      exact hmul u ((hU u).mp hu).1 c hc'
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp huc
    obtain ⟨x, hx, hxz⟩ := (hS z).mp hz
    rw [← he, map_add, hfix y hy, ← hxz, hkill x hx, add_zero]
    exact hy
  have ht : (a, b, c, d) ∈ Set.range t ↔
      b ∈ Y ∧ c ∈ R₁₈ ∧ ∃ u ∈ U, u^2 = a ∧ d = pr (u*c) := by
    constructor
    · rintro ⟨⟨u, v, w⟩, he⟩
      change ((u.val^2, v.val, w.val, pr (u.val*w.val)) : K × K × K × K) =
        (a, b, c, d) at he
      cases he
      exact ⟨v.property, w.property, u.val, u.property, rfl, rfl⟩
    · rintro ⟨hb, hc, u, hu, rfl, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨b, hb⟩, ⟨c, hc⟩), rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨⟨x, y⟩, he⟩
      change ((x.val, y.val, 0, 0) : K × K × K × K) = (a, b, c, d) at he
      cases he
      exact ⟨x.property, y.property, rfl, rfl⟩
    · rintro ⟨ha, hb, rfl, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  · rw [ht]
    constructor
    · rintro ⟨hb, hc, u, hu, rfl, rfl⟩
      refine ⟨((hU u).mp hu).2, hb, hc, hpr u c hu hc, ?_⟩
      rw [← mul_pow, hJ]
    · rintro ⟨ha, hb, hc, _, hd⟩
      obtain ⟨u, hu, rfl⟩ := hroot a ha
      rw [← mul_pow, hJ] at hd
      exact ⟨hb, hc, u, hu, rfl, sqinj hd⟩
  · rw [ht]
    constructor
    · rintro ⟨hb, hc, u, hu, rfl, hd⟩
      exact ⟨((hU u).mp hu).2, hb, hc, u, rfl, hd⟩
    · rintro ⟨ha, hb, hc, u, hu, hd⟩
      obtain ⟨v, hv, hv2⟩ := hroot a ha
      have huv := sqinj (hu.trans hv2.symm)
      exact ⟨hb, hc, u, huv.symm ▸ hv, hu, hd⟩

set_option maxHeartbeats 1600000 in
theorem jetClaims : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [Field K] [Algebra k K] [CharP K 2]
      (P : Type) (ord : P → K → ℤ) (A : P → ℤ) (g l : ℕ)
      (V : ℕ → Submodule k K),
      0 < l →
      (∀ p : P, ∀ x : K, x ≠ 0 → ord p (x ^ 2) = 2 * ord p x) →
      (∀ j : ℕ, 1 ≤ j → (∀ x : K, x ∈ V j ↔
        x = 0 ∨ ∀ p : P, 0 ≤ ord p x + (j : ℤ) * A p)) →
      (∀ j : ℕ, 1 ≤ j → FiniteDimensional k ↥(V j)) →
      (∀ j : ℕ, 2 ≤ j → Module.finrank k ↥(V j) + g = j * l + 1) →
      let power := fun (e : ℕ) (T : Submodule k K) (B : Submodule k K) =>
        ∀ x : K, x ∈ B ↔ ∃ y ∈ T, y ^ e = x
      let residual := fun (h e : ℕ) (R : Submodule k K) =>
        ∃ B : Submodule k K, power e (V h) B ∧ Disjoint R B ∧ R ⊔ B = V (e * h)
      let sq := fun x : K => ∃ y : K, y ^ 2 = x
      let fourth := fun x : K => ∃ y : K, y ^ 4 = x
      let Q := fun a b c d : K => sq a ∧ sq b ∧ sq c ∧ sq d
      let L := fun a b c d : K =>
        fourth a ∧ sq b ∧ ∃ u : K, u ^ 2 = a ∧ sq (d + u * c)
      let F := fun a b c d : K => fourth a ∧ sq b ∧ sq c ∧ sq d
      let D := fun a b c d : K => fourth a ∧ fourth b ∧ sq c ∧ sq d
      let Bor := fun a b c d : K => (∃ x : K, x ^ 8 = a) ∧ fourth b ∧ sq c ∧ sq d
      let proper := fun a b c d : K =>
        Q a b c d ∨ L a b c d ∨ F a b c d ∨ D a b c d ∨ Bor a b c d
      ∀ (R₂₄ R₂₀ R₁₈ R₃₀ : Submodule k K) (pr : K →ₗ[k] K),
        residual 3 8 R₂₄ → residual 5 4 R₂₀ → residual 9 2 R₁₈ →
        residual 15 2 R₃₀ →
        (∀ x ∈ R₃₀, pr x = x) →
        (∀ x ∈ V 15, pr (x ^ 2) = 0) →
        (∀ x ∈ V 12, ∀ y ∈ V 18, x * y ∈ V 30) →
        ∀ (X Y Z U : Submodule k K) (J : K →ₗ[k] K),
          (∀ a : K, a ∈ X ↔ a ∈ R₂₄ ∧ ∃ x ∈ V 12, x ^ 2 = a) →
          (∀ b : K, b ∈ Y ↔ b ∈ R₂₀ ∧ ∃ y ∈ V 10, y ^ 2 = b) →
          (∀ a : K, a ∈ Z ↔ a ∈ R₂₄ ∧ ∃ x ∈ V 6, x ^ 4 = a) →
          (∀ u : K, u ∈ U ↔ u ∈ V 12 ∧ u ^ 2 ∈ Z) →
          (∀ x : K, J (x ^ 2) = (pr x) ^ 2) →
          let B := K × K × K × K
          let T := ↥U × ↥Y × ↥R₁₈
          let q := fun v : ↥X × ↥Y => ((v.1.val, v.2.val, 0, 0) : B)
          let t := fun v : T =>
            ((v.1.val ^ 2, v.2.1.val, v.2.2.val, pr (v.1.val * v.2.2.val)) : B)
          let C := fun a b c d : K => a ∈ R₂₄ ∧ b ∈ R₂₀ ∧ c ∈ R₁₈ ∧ d ∈ R₃₀
          (∀ a b c d : K,
            ((a, b, c, d) ∈ Set.range q ↔ a ∈ X ∧ b ∈ Y ∧ c = 0 ∧ d = 0) →
            ((a, b, c, d) ∈ Set.range t ↔
              a ∈ Z ∧ b ∈ Y ∧ c ∈ R₁₈ ∧ d ∈ R₃₀ ∧ d ^ 2 = J (a * c ^ 2)) →
            ((a, b, c, d) ∈ Set.range t ↔
              a ∈ Z ∧ b ∈ Y ∧ c ∈ R₁₈ ∧ ∃ u : K, u ^ 2 = a ∧ d = pr (u * c)) →
            ((a, b, c, d) ∈ Set.range q ↔ C a b c d ∧ Q a b c d) ∧
            ((a, b, c, d) ∈ Set.range t ↔ C a b c d ∧ L a b c d) ∧
            ((a, b, c, d) ∈ Set.range q ∪ Set.range t ↔ C a b c d ∧ proper a b c d) ∧
            ((a, b, c, d) ∈ Set.range q ∩ Set.range t ↔ C a b c d ∧ F a b c d) ∧
            (C a b c d ∧ F a b c d ↔ a ∈ Z ∧ b ∈ Y ∧ c = 0 ∧ d = 0) ∧
            (C a b c d ∧ D a b c d ↔ a ∈ Z ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
            (C a b c d ∧ Bor a b c d ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0))) := by
  classical
  intro k K _ _ _ _ _ _ P ord A g l V hl ho hv hfin hr power residual sq fourth Q L F D Bor proper
    R₂₄ R₂₀ R₁₈ R₃₀ pr h24 h20 h18 h30 hpr hp0 hmul X Y Z U J hX hY hZ hU hJ
    B T q t C a b c d hq ht ht'
  obtain ⟨B24,hp24,hd24,hs24⟩ := h24
  obtain ⟨B20,hp20,hd20,hs20⟩ := h20
  obtain ⟨B18,hp18,hd18,hs18⟩ := h18
  obtain ⟨B30,hp30,hd30,hs30⟩ := h30
  have r24 : R₂₄ ≤ V 24 := hs24 ▸ (le_sup_left : R₂₄ ≤ R₂₄ ⊔ B24)
  have r20 : R₂₀ ≤ V 20 := hs20 ▸ (le_sup_left : R₂₀ ≤ R₂₀ ⊔ B20)
  have r18 : R₁₈ ≤ V 18 := hs18 ▸ (le_sup_left : R₁₈ ≤ R₁₈ ⊔ B18)
  have r30 : R₃₀ ≤ V 30 := hs30 ▸ (le_sup_left : R₃₀ ≤ R₃₀ ⊔ B30)
  have half (n : ℕ) (hn : 1 ≤ n) (x : K) (hx : x^2 ∈ V (2*n)) : x ∈ V n := by
    by_cases hz : x = 0
    · exact (hv n hn x).mpr (.inl hz)
    refine (hv n hn x).mpr (.inr fun p => ?_)
    have h := ((hv _ (show 1 ≤ 2*n by omega) _).mp hx).resolve_left (pow_ne_zero _ hz) p
    rw [ho p x hz,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at h
    omega
  have four (n : ℕ) (hn : 1 ≤ n) (x : K) (hx : x^4 ∈ V (4*n)) : x ∈ V n := by
    apply half n hn
    apply half (2*n) (by omega)
    simpa only [← pow_mul, show 2*2 = (4:ℕ) by rfl, ← Nat.mul_assoc] using hx
  have ha : a ∈ X ↔ a ∈ R₂₄ ∧ sq a := by
    rw [hX]
    refine ⟨fun ⟨m,x,_,h⟩ => ⟨m,x,h⟩,?_⟩
    rintro ⟨m,x,h⟩
    exact ⟨m,x,half 12 (by decide) x (h.symm ▸ r24 m),h⟩
  have hb : b ∈ Y ↔ b ∈ R₂₀ ∧ sq b := by
    rw [hY]
    refine ⟨fun ⟨m,x,_,h⟩ => ⟨m,x,h⟩,?_⟩
    rintro ⟨m,x,h⟩
    exact ⟨m,x,half 10 (by decide) x (h.symm ▸ r20 m),h⟩
  have hz : a ∈ Z ↔ a ∈ R₂₄ ∧ fourth a := by
    rw [hZ]
    refine ⟨fun ⟨m,x,_,h⟩ => ⟨m,x,h⟩,?_⟩
    rintro ⟨m,x,h⟩
    exact ⟨m,x,four 6 (by decide) x (h.symm ▸ r24 m),h⟩
  have hc : c ∈ R₁₈ ∧ sq c ↔ c = 0 := by
    refine ⟨fun ⟨m,x,h⟩ => Submodule.disjoint_def.mp hd18 c m
      ((hp18 _).mpr ⟨x,half 9 (by decide) x (h.symm ▸ r18 m),h⟩), ?_⟩
    rintro rfl
    exact ⟨R₁₈.zero_mem,0,by simp⟩
  have hd : d ∈ R₃₀ ∧ sq d ↔ d = 0 := by
    refine ⟨fun ⟨m,x,h⟩ => Submodule.disjoint_def.mp hd30 d m
      ((hp30 _).mpr ⟨x,half 15 (by decide) x (h.symm ▸ r30 m),h⟩), ?_⟩
    rintro rfl
    exact ⟨R₃₀.zero_mem,0,by simp⟩
  have hb4 : b ∈ R₂₀ ∧ fourth b ↔ b = 0 := by
    refine ⟨fun ⟨m,x,h⟩ => Submodule.disjoint_def.mp hd20 b m
      ((hp20 _).mpr ⟨x,four 5 (by decide) x (h.symm ▸ r20 m),h⟩), ?_⟩
    rintro rfl
    exact ⟨R₂₀.zero_mem,0,by simp⟩
  have ha8 : a ∈ R₂₄ ∧ (∃ x : K, x^8=a) ↔ a = 0 := by
    constructor
    · rintro ⟨m,x,h⟩
      have m4 := half 12 (by decide) (x^4) (by rw [← pow_mul,show 4*2=(8:ℕ) by rfl,h];exact r24 m)
      exact Submodule.disjoint_def.mp hd24 a m ((hp24 _).mpr ⟨x,four 3 (by decide) x m4,h⟩)
    · rintro rfl
      exact ⟨R₂₄.zero_mem,0,by simp⟩
  have pro (z : K) (m : z ∈ V 30) : pr z ∈ R₃₀ ∧ sq (pr z + z) := by
    obtain ⟨r,hm,t,ht,eq⟩ := Submodule.mem_sup.mp (show z ∈ R₃₀ ⊔ B30 by rw [hs30];exact m)
    obtain ⟨x,hx,rfl⟩ := (hp30 t).mp ht
    rw [← eq,map_add,hpr r hm,hp0 x hx,add_zero,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
    exact ⟨hm,x,rfl⟩
  have hQ : (a,b,c,d) ∈ Set.range q ↔ C a b c d ∧ Q a b c d := by
    rw [hq,ha,hb,← hc,← hd]
    simp only [C,Q,and_assoc,and_left_comm,and_comm]
  have hL : (a,b,c,d) ∈ Set.range t ↔ C a b c d ∧ L a b c d := by
    rw [ht',hz,hb]
    constructor
    · rintro ⟨⟨ma,hfa⟩,⟨mb,hfb⟩,mc,u,hu,hd'⟩
      have m := hmul u (half 12 (by decide) u (hu.symm ▸ r24 ma)) c (r18 mc)
      rw [hd']
      exact ⟨⟨ma,mb,mc,(pro _ m).1⟩,hfa,hfb,u,hu,(pro _ m).2⟩
    · rintro ⟨⟨ma,mb,mc,md⟩,hfa,hfb,u,hu,x,hx⟩
      refine ⟨⟨ma,hfa⟩,⟨mb,hfb⟩,mc,u,hu,?_⟩
      have m := hmul u (half 12 (by decide) u (hu.symm ▸ r24 ma)) c (r18 mc)
      have hn := half 15 (by decide) x (by rw [hx,← CharTwo.sub_eq_add]; exact (V 30).sub_mem (r30 md) m)
      have hh := hp0 x hn
      rw [hx,map_add,hpr d md] at hh
      calc
        d = d + (pr (u*c) + pr (u*c)) := by rw [CharTwo.add_self_eq_zero,add_zero]
        _ = pr (u*c) := by rw [← add_assoc,hh,zero_add]
  have hF : C a b c d ∧ F a b c d ↔ a ∈ Z ∧ b ∈ Y ∧ c = 0 ∧ d = 0 := by
    rw [hz,hb,← hc,← hd]
    simp only [C,F,and_assoc,and_left_comm,and_comm]
  have hD : C a b c d ∧ D a b c d ↔ a ∈ Z ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    rw [hz,← hb4,← hc,← hd]
    simp only [C,D,and_assoc,and_left_comm,and_comm]
  have hB : C a b c d ∧ Bor a b c d ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    rw [← ha8,← hb4,← hc,← hd]
    simp only [C,Bor,and_assoc,and_left_comm,and_comm]
  have fs {x : K} : fourth x → sq x := by
    rintro ⟨z,rfl⟩
    exact ⟨z^2,by rw [← pow_mul]⟩
  have fq : F a b c d → Q a b c d := fun ⟨e,h⟩ => ⟨fs e,h⟩
  refine ⟨hQ,hL,?_,?_,hF,hD,hB⟩
  · rw [Set.mem_union,hQ,hL]
    have dq : D a b c d → Q a b c d := fun ⟨e,f,h⟩ => ⟨fs e,fs f,h⟩
    have bq : Bor a b c d → Q a b c d := by
      rintro ⟨⟨z,rfl⟩,f,h⟩
      exact ⟨⟨z^4,by rw [← pow_mul]⟩,fs f,h⟩
    constructor
    · rintro (⟨m,q'⟩|⟨m,l'⟩)
      · exact ⟨m,Or.inl q'⟩
      · exact ⟨m,Or.inr (Or.inl l')⟩
    · rintro ⟨m,z⟩
      rcases z with z|z|z|z|z
      · exact .inl ⟨m,z⟩
      · exact .inr ⟨m,z⟩
      · exact .inl ⟨m,fq z⟩
      · exact .inl ⟨m,dq z⟩
      · exact .inl ⟨m,bq z⟩
  · change ((a,b,c,d) ∈ Set.range q ∧ (a,b,c,d) ∈ Set.range t) ↔ _
    rw [hQ]
    constructor
    · rintro ⟨⟨m,_,h⟩,h'⟩
      exact ⟨m,(hL.mp h').2.1,h⟩
    · intro h
      refine ⟨⟨h.1,fq h.2⟩,ht'.mpr ?_⟩
      obtain ⟨ha',hb',ec,ed⟩ := hF.mp h
      obtain ⟨x,hx⟩ := fs h.2.1
      exact ⟨ha',hb',h.1.2.2.1,x,hx,by rw [ec,ed,mul_zero,map_zero]⟩

theorem Conjectures.LanglandsBridges.E8ResidualGlobalJetPieces : (by
  classical
  exact
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [Field K] [Algebra k K] [CharP K 2]
      (P : Type) (ord : P → K → ℤ) (A : P → ℤ) (g l : ℕ)
      (V : ℕ → Submodule k K),
      0 < l →
      (∀ p : P, ∀ x : K, x ≠ 0 → ord p (x ^ 2) = 2 * ord p x) →
      (∀ j : ℕ, 1 ≤ j → (∀ x : K, x ∈ V j ↔
        x = 0 ∨ ∀ p : P, 0 ≤ ord p x + (j : ℤ) * A p)) →
      (∀ j : ℕ, 1 ≤ j → FiniteDimensional k ↥(V j)) →
      (∀ j : ℕ, 2 ≤ j → Module.finrank k ↥(V j) + g = j * l + 1) →
      let power := fun (e : ℕ) (T : Submodule k K) (B : Submodule k K) =>
        ∀ x : K, x ∈ B ↔ ∃ y ∈ T, y ^ e = x
      let residual := fun (h e : ℕ) (R : Submodule k K) =>
        ∃ B : Submodule k K, power e (V h) B ∧ Disjoint R B ∧ R ⊔ B = V (e * h)
      let sq := fun x : K => ∃ y : K, y ^ 2 = x
      let fourth := fun x : K => ∃ y : K, y ^ 4 = x
      let Q := fun a b c d : K => sq a ∧ sq b ∧ sq c ∧ sq d
      let L := fun a b c d : K =>
        fourth a ∧ sq b ∧ ∃ u : K, u ^ 2 = a ∧ sq (d + u * c)
      let F := fun a b c d : K => fourth a ∧ sq b ∧ sq c ∧ sq d
      let D := fun a b c d : K => fourth a ∧ fourth b ∧ sq c ∧ sq d
      let Bor := fun a b c d : K => (∃ x : K, x ^ 8 = a) ∧ fourth b ∧ sq c ∧ sq d
      let proper := fun a b c d : K =>
        Q a b c d ∨ L a b c d ∨ F a b c d ∨ D a b c d ∨ Bor a b c d
      ∀ (R₂₄ R₂₀ R₁₈ R₃₀ : Submodule k K) (pr : K →ₗ[k] K),
        residual 3 8 R₂₄ → residual 5 4 R₂₀ → residual 9 2 R₁₈ →
        residual 15 2 R₃₀ →
        (∀ x ∈ R₃₀, pr x = x) →
        (∀ x ∈ V 15, pr (x ^ 2) = 0) →
        (∀ x ∈ V 12, ∀ y ∈ V 18, x * y ∈ V 30) →
        ∃ (X Y Z U : Submodule k K) (J : K →ₗ[k] K),
          (∀ a : K, a ∈ X ↔ a ∈ R₂₄ ∧ ∃ x ∈ V 12, x ^ 2 = a) ∧
          (∀ b : K, b ∈ Y ↔ b ∈ R₂₀ ∧ ∃ y ∈ V 10, y ^ 2 = b) ∧
          (∀ a : K, a ∈ Z ↔ a ∈ R₂₄ ∧ ∃ x ∈ V 6, x ^ 4 = a) ∧
          (∀ u : K, u ∈ U ↔ u ∈ V 12 ∧ u ^ 2 ∈ Z) ∧
          (∀ x : K, J (x ^ 2) = (pr x) ^ 2) ∧
          FiniteDimensional k ↥U ∧
          Module.finrank k (↥X × ↥Y) = 14 * l ∧
          Module.finrank k (↥U × ↥Y × ↥R₁₈) = 17 * l ∧
          Module.finrank k (↥Z × ↥Y) = 8 * l ∧
          let B := K × K × K × K
          let T := ↥U × ↥Y × ↥R₁₈
          let q := fun v : ↥X × ↥Y => ((v.1.val, v.2.val, 0, 0) : B)
          let t := fun v : T =>
            ((v.1.val ^ 2, v.2.1.val, v.2.2.val, pr (v.1.val * v.2.2.val)) : B)
          let C := fun a b c d : K => a ∈ R₂₄ ∧ b ∈ R₂₀ ∧ c ∈ R₁₈ ∧ d ∈ R₃₀
          (∀ f : T →ₗ[k] k, ∃ g h : B →ₗ[k] k,
            ∀ v : T, (f v) ^ 2 = g (t v) + (h (t v)) ^ 2) ∧
          (∀ a b c d : K,
            ((a, b, c, d) ∈ Set.range q ↔ a ∈ X ∧ b ∈ Y ∧ c = 0 ∧ d = 0) ∧
            ((a, b, c, d) ∈ Set.range t ↔
              a ∈ Z ∧ b ∈ Y ∧ c ∈ R₁₈ ∧ d ∈ R₃₀ ∧ d ^ 2 = J (a * c ^ 2)) ∧
            ((a, b, c, d) ∈ Set.range t ↔
              a ∈ Z ∧ b ∈ Y ∧ c ∈ R₁₈ ∧ ∃ u : K, u ^ 2 = a ∧ d = pr (u * c)) ∧
            ((a, b, c, d) ∈ Set.range q ↔ C a b c d ∧ Q a b c d) ∧
            ((a, b, c, d) ∈ Set.range t ↔ C a b c d ∧ L a b c d) ∧
            ((a, b, c, d) ∈ Set.range q ∪ Set.range t ↔ C a b c d ∧ proper a b c d) ∧
            ((a, b, c, d) ∈ Set.range q ∩ Set.range t ↔ C a b c d ∧ F a b c d) ∧
            (C a b c d ∧ F a b c d ↔ a ∈ Z ∧ b ∈ Y ∧ c = 0 ∧ d = 0) ∧
            (C a b c d ∧ D a b c d ↔ a ∈ Z ∧ b = 0 ∧ c = 0 ∧ d = 0) ∧
            (C a b c d ∧ Bor a b c d ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0))) := by
  classical
  intro k K _ _ _ _ _ _ P ord A g l V hl ho hv hfin hr power residual sq fourth Q L F D Bor proper
    R₂₄ R₂₀ R₁₈ R₃₀ pr h24 h20 h18 h30 hpr hp0 hmul
  obtain ⟨X,Y,Z,U,hX,hY,hZ,hU,hfd,h1,h2,h3⟩ :=
    jetDim k K P ord A g l V hl ho hv hfin hr R₂₄ R₂₀ R₁₈ R₃₀ h24 h20 h18 h30
  obtain ⟨J,hJ⟩ := jetConj k K K pr
  refine ⟨X,Y,Z,U,J,hX,hY,hZ,hU,hJ,hfd,h1,h2,h3,jetDual k K U Y R₁₈ pr,?_⟩
  intro a b c d
  obtain ⟨ha,hb,hc⟩ := jetRange k K P ord A g l V hl ho hv hfin hr R₂₄ R₂₀ R₁₈ R₃₀
    pr h24 h20 h18 h30 hpr hp0 hmul X Y Z U J hX hY hZ hU hJ a b c d
  exact ⟨ha,hb,hc,jetClaims k K P ord A g l V hl ho hv hfin hr R₂₄ R₂₀ R₁₈ R₃₀
    pr h24 h20 h18 h30 hpr hp0 hmul X Y Z U J hX hY hZ hU hJ a b c d ha hb hc⟩
