import Mathlib

theorem Conjectures.LanglandsBridges.SpecialCoverDifferentAndConductor : (by
  classical
  exact
    ∀ (I W K L S S₀ T : Type) [Fintype I] [Fintype W] [Field K] [Field L]
      [CommRing S] [CommRing S₀] [CommRing T] [Algebra S₀ (W → L)]
      (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
      (j : W → I) (c : I → ℕ) (c' e d : W → ℕ)
      (A : Subring (I → K)) (O : Subring K) (P : Subring L)
      (M : Subalgebra S₀ (W → L)) [Module.Finite S₀ ↥M]
      (red : S →+* S₀) (v : S₀) (R : Subring T) (π : T)
      (D : Ideal S) (b : W → S) (a : W → T),
      let ι := algebraMap S₀ (W → L)
      let oneAt := fun (w : W) (x : L) => fun u : W => if u = w then x else 0
      let slot := fun (i : I) (x : K) => fun r : I => if r = i then x else 0
      (∀ z : S₀, (ι z = 0 → ∃ n : ℕ, v^n * z = 0)) →
      (∀ z : S₀, (v*z = 0 → z = 0)) →
      (∀ z, (z ∈ M ↔ ∀ w, z w ∈ P)) →
      (∀ (x : L) (f : Polynomial ↥P), (f.Monic → f.eval₂ P.subtype x = 0 → x ∈ P)) →
      π ∈ R → Function.Injective (fun y : T => π*y) →
      (∀ x ∈ R, ∀ y ∈ R, (x^2 = π*y → ∃ z ∈ R, x = π*z)) →
      (∀ x ∈ R, (x*x = x → x = 0 ∨ x = 1)) →
      (∀ w, a w ≠ 0 ∧ a w * a w = a w) →
      (∀ w, (b w ∈ D → ∃ n : ℕ, π^n * a w ∈ R)) →
      (∀ w, (a w = 1 → ∀ i, ∃ u, j u = i ∧ ι (red (b w)) u = 1)) →
      (∀ w z, (ι (red z) w = 1 → ∃ y : S, y*z = b w)) →
      ∀ (base : ↥A →+* S₀) (tr : (W → L) →+ (I → K)) (τ : W → L → K)
        (t : K) (inc : W → K →+* L) (ord : L → ℤ),
        t ≠ 0 → ord 1 = 0 →
        (∀ w x, tr (oneAt w x) = slot (j w) (τ w x)) →
        (∀ x y : W → L, ((∀ z : S₀, tr (x * ι z) = tr (y * ι z)) → x = y)) →
        (∀ x : ↥A, ∀ y : W → L, tr (ι (base x) * y) = (x : I → K) * tr y) →
        (∀ f : S₀ →+ ↥A, ((∀ x z, f (base x * z) = x * f z) →
          ∃ y ∈ D, ∀ z : S₀, (f z : I → K) = tr (ι (red y) * ι z))) →
        (∀ i, ∀ z ∈ O, slot i (t^(c i)*z) ∈ A) →
        (∀ w (n : ℕ) x, τ w ((inc w t)^n*x) = t^n * τ w x) →
        (∀ w (n : ℕ) (x : L), (x ≠ 0 →
          ord ((inc w t)^n*x) = (e w : ℤ)*n + ord x)) →
        (∀ w (x : L), (x ≠ 0 → -(d w : ℤ) ≤ ord x → ∀ y ∈ P, τ w (x*y) ∈ O)) →
        (∀ w (n : ℤ), ((c' w : ℤ) ≤ n ↔
          ∀ x : L, (x ≠ 0 → n ≤ ord x → ∃ y : S₀, ι y = oneAt w x))) →
        (∀ w, 0 < e w ∧ e w ≤ d w + 1 ∧ (d w + 1 = e w ↔ ¬ p ∣ e w)) →
        Function.Injective ι ∧ (∀ z : S₀, (IsNilpotent z → z = 0)) ∧
        (∀ x : W → L, (IsIntegral S₀ x ↔ ∀ w, x w ∈ P)) ∧
        (∀ w, d w + c' w ≤ e w * c (j w) ∧
          (2 ≤ Fintype.card I → d w < e w * c (j w))) ∧
        (Fintype.card I = 2 → (∀ i, c i = 1) →
          ∀ w, d w + 1 = e w ∧ ¬ p ∣ e w)) := by
  intro I W K L S S₀ T _ _ _ _ _ _ _ _ p _ _ _ j c c' e d A O P M _ red v R π D b a ι oneAt
    slot H1 H2 H3 H4 hπ H6 H7 H8 H9 H10 H11 H12 base tr τ t inc ord G1 G2 G3 G4 G5 G6 G7 G8
    G9 G10 G11 G12
  -- the structure map is injective
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, hn⟩ := H1 z hz
    clear hz
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      apply H2
      rw [← mul_assoc, ← pow_succ']
      exact hn
  -- reducedness
  have hred : ∀ z : S₀, IsNilpotent z → z = 0 := by
    intro z hz
    apply hinj
    rw [map_zero]
    obtain ⟨k, hk⟩ := hz
    funext w
    have hw : (ι z w) ^ k = 0 := by
      have h1 := congrFun (congrArg ι hk) w
      simpa [map_pow] using h1
    exact eq_zero_of_pow_eq_zero hw
  -- values of the structure map lie in P
  have hιP : ∀ (z : S₀) (w : W), ι z w ∈ P := fun z w =>
    (H3 (ι z)).mp (Subalgebra.algebraMap_mem M z) w
  -- integral closure
  have hint : ∀ x : W → L, (IsIntegral S₀ x ↔ ∀ w, x w ∈ P) := by
    intro x
    constructor
    · rintro ⟨f, hfm, hf⟩ w
      let φ : S₀ →+* ↥P :=
        ((Pi.evalRingHom (fun _ : W => L) w).comp (algebraMap S₀ (W → L))).codRestrict P
          (fun z => hιP z w)
      apply H4 (x w) (f.map φ) (hfm.map φ)
      rw [Polynomial.eval₂_map]
      have hcomp : P.subtype.comp φ =
          (Pi.evalRingHom (fun _ : W => L) w).comp (algebraMap S₀ (W → L)) := by
        ext z
        rfl
      rw [hcomp, show x w = Pi.evalRingHom (fun _ : W => L) w x from rfl,
        ← Polynomial.hom_eval₂, hf, map_zero]
    · intro hx
      have hxM : x ∈ M := (H3 x).mpr hx
      have h1 : IsIntegral S₀ (⟨x, hxM⟩ : ↥M) := IsIntegral.of_finite S₀ _
      simpa using h1.map M.val
  -- descent of pi-divisibility for an idempotent
  have hdesc : ∀ (n : ℕ) (x : T), x * x = x → π ^ n * x ∈ R → x ∈ R := by
    intro n
    induction n with
    | zero => intro x _ hx; simpa using hx
    | succ n ih =>
      intro x hxx hx
      apply ih x hxx
      have hy : π ^ n * (π ^ (n+1) * x) ∈ R := R.mul_mem (R.pow_mem hπ n) hx
      have hsq : (π ^ (n+1) * x) ^ 2 = π * (π ^ n * (π ^ (n+1) * x)) := by
        have h0 : (π ^ (n+1) * x) ^ 2 = π ^ (n+1) * π ^ (n+1) * (x * x) := by ring
        rw [h0, hxx]
        ring
      obtain ⟨z, hz, hzeq⟩ := H7 _ hx _ hy hsq
      have hz' : z = π ^ n * x := by
        apply H6
        show π * z = π * (π ^ n * x)
        rw [← hzeq]
        ring
      rw [← hz']
      exact hz
  -- every functional lift: a slot-supported function of high order comes from D
  have hkey : ∀ (w : W) (x' : L), x' ≠ 0 → ((e w * c (j w) : ℕ) : ℤ) - (d w : ℤ) ≤ ord x' →
      ∃ y ∈ D, ι (red y) = oneAt w x' := by
    intro w x' hx' hord
    obtain ⟨q, hq⟩ : ∃ q : L, q = (inc w t) ^ (c (j w)) := ⟨_, rfl⟩
    have hq0 : q ≠ 0 := by
      rw [hq]
      exact pow_ne_zero _ ((map_ne_zero (inc w)).mpr G1)
    obtain ⟨x'', hx''⟩ : ∃ x'' : L, x'' = q⁻¹ * x' := ⟨_, rfl⟩
    have hx''0 : x'' ≠ 0 := by
      rw [hx'']
      exact mul_ne_zero (inv_ne_zero hq0) hx'
    have hqx : q * x'' = x' := by rw [hx'', mul_inv_cancel_left₀ hq0]
    have hord'' : -(d w : ℤ) ≤ ord x'' := by
      have h1 := G9 w (c (j w)) x'' hx''0
      rw [← hq, hqx] at h1
      push_cast at hord
      linarith
    have hval : ∀ z : S₀, tr (oneAt w x' * ι z) ∈ A := by
      intro z
      have h1 : oneAt w x' * ι z = oneAt w (x' * ι z w) := by
        funext u
        simp only [oneAt, Pi.mul_apply]
        split_ifs with hu
        · rw [hu]
        · simp
      rw [h1, G3, ← hqx, mul_assoc, hq, G8]
      exact G7 (j w) _ (G10 w x'' hx''0 hord'' _ (hιP z w))
    let f : S₀ →+ ↥A := AddMonoidHom.mk' (fun z => ⟨tr (oneAt w x' * ι z), hval z⟩) (by
      intro z1 z2
      apply Subtype.ext
      simp [mul_add])
    have hflin : ∀ (x : ↥A) (z : S₀), f (base x * z) = x * f z := by
      intro x z
      apply Subtype.ext
      simp only [f, AddMonoidHom.mk'_apply, Subring.coe_mul, map_mul]
      rw [mul_left_comm, G5]
    obtain ⟨y, hyD, hy⟩ := G6 f hflin
    exact ⟨y, hyD, (G4 _ _ (fun z => hy z)).symm⟩
  have h4 : ∀ w, d w + c' w ≤ e w * c (j w) ∧ (2 ≤ Fintype.card I → d w < e w * c (j w)) := by
    intro w
    constructor
    · have hc' := (G11 w (((e w * c (j w) : ℕ) : ℤ) - (d w : ℤ))).mpr (fun x hx hn => by
        obtain ⟨y, -, hy⟩ := hkey w x hx hn
        exact ⟨red y, hy⟩)
      have h2 : (((d w + c' w : ℕ)) : ℤ) ≤ ((e w * c (j w) : ℕ) : ℤ) := by
        push_cast at hc' ⊢
        linarith
      exact_mod_cast h2
    · intro hI
      by_contra hlt
      push_neg at hlt
      have hle : (((e w * c (j w) : ℕ)) : ℤ) ≤ (d w : ℤ) := by exact_mod_cast hlt
      obtain ⟨y, hyD, hy⟩ := hkey w 1 one_ne_zero (by rw [G2]; linarith)
      have hyw : ι (red y) w = 1 := by
        rw [hy]
        simp [oneAt]
      obtain ⟨y', hy'⟩ := H12 w y hyw
      have hbD : b w ∈ D := by
        rw [← hy']
        exact D.mul_mem_left y' hyD
      obtain ⟨n, hn⟩ := H10 w hbD
      have haR : a w ∈ R := hdesc n (a w) (H9 w).2 hn
      have ha1 : a w = 1 := by
        rcases H8 (a w) haR (H9 w).2 with h | h
        · exact absurd h (H9 w).1
        · exact h
      have hall := H11 w ha1
      have hj : ∀ i, i = j w := by
        intro i
        obtain ⟨u, hu, hu1⟩ := hall i
        have huw : u = w := by
          by_contra hne
          rw [← hy', map_mul, map_mul, hy] at hu1
          simp [oneAt, hne] at hu1
        rw [← hu, huw]
      have hcard : Fintype.card I ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun x y => by rw [hj x, hj y])
      omega
  have h5 : Fintype.card I = 2 → (∀ i, c i = 1) → ∀ w, d w + 1 = e w ∧ ¬ p ∣ e w := by
    intro hI hc w
    have hlt := (h4 w).2 (by omega)
    rw [hc (j w), mul_one] at hlt
    obtain ⟨_, hle, hiff⟩ := G12 w
    have heq : d w + 1 = e w := by omega
    exact ⟨heq, hiff.mp heq⟩
  exact ⟨hinj, hred, hint, h4, h5⟩
