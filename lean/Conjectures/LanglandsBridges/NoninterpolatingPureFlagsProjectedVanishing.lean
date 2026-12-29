import Mathlib

theorem Conjectures.LanglandsBridges.NoninterpolatingPureFlagsProjectedVanishing : (by
  classical
  exact
    ∀ (k E R : Type) [Field k] [CharP k 3] [Field E] [CharZero E]
      [AddCommGroup R] [Module E R]
      (w m : ℕ), 0 < w → 30*w < m →
      let I := Fin m
      let K := I → k
      ∀ (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
        (v d : ∀ j, V j →ₗ[k] K) (mul : ∀ j, V j →ₗ[k] V (j+4))
        (a x y : K) (c : V 12) (b e : k),
        b ≠ 0 → e ≠ 0 →
        (∀ n, Function.Injective (mul n)) →
        (∀ n f i, v (n+4) (mul n f) i = a i * v n f i) →
        (∀ f : V 30, f ≠ 0 →
          (Finset.univ.filter (fun i : I => v 30 f i = 0)).card ≤ 30*w) →
        (∀ (s : V 18) (t : V 14) (z : V 24),
          (∀ i, v 18 s i * x i + v 14 t i * y i + v 24 z i = 0) →
          s = 0 ∧ t = 0 ∧ z = 0) →
        (¬ ∃ z : V 30, ∀ i,
          v 30 z i + b*y i^3 + e*v 12 c i*x i^3 = 0 ∧
          d 30 z i + e*d 12 c i*x i^3 = 0) →
        let exceptional := ∃ (f : V 30) (g : V 24) (h : V 20)
            (l : V 18) (p : V 14) (q : V 10) (z : k),
          (f ≠ 0 ∨ g ≠ 0 ∨ h ≠ 0 ∨ l ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 ∨ z ≠ 0) ∧
          ∀ i, v 30 f i + v 24 g i*x i + v 20 h i*y i +
            v 18 l i*x i^2 + v 14 p i*x i*y i + v 10 q i*y i^2 +
            z*(b*y i^3 + e*v 12 c i*x i^3) = 0 ∧
            v 24 g i + 2*v 18 l i*x i + v 14 p i*y i = 0 ∧
            v 20 h i + v 14 p i*x i + 2*v 10 q i*y i = 0 ∧
            d 30 f i + d 24 g i*x i + d 20 h i*y i +
              d 18 l i*x i^2 + d 14 p i*x i*y i + d 10 q i*y i^2 +
              z*e*d 12 c i*x i^3 = 0
        (¬ exceptional → Subsingleton R) →
        ¬ exceptional ∧ Subsingleton R ∧
          ∀ (r n : ℕ) (D : Fin (2^n) → Finset (Fin n))
            (T : ℕ → Type) [∀ j, AddCommGroup (T j)] [∀ j, Module E (T j)]
            (u : ∀ j : Fin (2^n), T j.val →ₗ[E] T (j.val+1))
            (p : ∀ j : Fin (2^n), T (j.val+1) →ₗ[E]
              ((↥((D j)ᶜ) → Fin r) → R)),
            Function.Bijective D → Subsingleton (T 0) →
            (∀ j, LinearMap.range (u j) = LinearMap.ker (p j)) →
            Subsingleton (T (2^n))) := by
  classical
  intro k E R _ _ _ _ _ _ w m hw hm
  dsimp only
  intro V _ _ v d mul a x y c b e hb he hmul hrel hzero hker hnoex hsub
  have hnot : ¬ (∃ (f : V 30) (g : V 24) (h : V 20)
        (l : V 18) (p : V 14) (q : V 10) (z : k),
      (f ≠ 0 ∨ g ≠ 0 ∨ h ≠ 0 ∨ l ≠ 0 ∨ p ≠ 0 ∨ q ≠ 0 ∨ z ≠ 0) ∧
      ∀ i, v 30 f i + v 24 g i*x i + v 20 h i*y i +
        v 18 l i*x i^2 + v 14 p i*x i*y i + v 10 q i*y i^2 +
        z*(b*y i^3 + e*v 12 c i*x i^3) = 0 ∧
        v 24 g i + 2*v 18 l i*x i + v 14 p i*y i = 0 ∧
        v 20 h i + v 14 p i*x i + 2*v 10 q i*y i = 0 ∧
        d 30 f i + d 24 g i*x i + d 20 h i*y i +
          d 18 l i*x i^2 + d 14 p i*x i*y i + d 10 q i*y i^2 +
          z*e*d 12 c i*x i^3 = 0) := by
    rintro ⟨f, g, h, l, p, q, z, hne, h1⟩
    have h1a : ∀ i, v 30 f i + v 24 g i*x i + v 20 h i*y i +
        v 18 l i*x i^2 + v 14 p i*x i*y i + v 10 q i*y i^2 +
        z*(b*y i^3 + e*v 12 c i*x i^3) = 0 := fun i => (h1 i).1
    have h1b : ∀ i, v 24 g i + 2*v 18 l i*x i + v 14 p i*y i = 0 :=
      fun i => (h1 i).2.1
    have h1c : ∀ i, v 20 h i + v 14 p i*x i + 2*v 10 q i*y i = 0 :=
      fun i => (h1 i).2.2.1
    have h1d : ∀ i, d 30 f i + d 24 g i*x i + d 20 h i*y i +
        d 18 l i*x i^2 + d 14 p i*x i*y i + d 10 q i*y i^2 +
        z*e*d 12 c i*x i^3 = 0 := fun i => (h1 i).2.2.2
    have h2' : ∀ i, v 18 ((2 : k) • l) i * x i + v 14 p i * y i + v 24 g i = 0 := by
      intro i
      have hh := h1b i
      rw [map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination hh
    obtain ⟨hl2, hp, hg⟩ := hker ((2 : k) • l) p g h2'
    have h2ne : (2 : k) ≠ 0 := by
      intro hzero2
      have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff k 3 2).mp hzero2
      norm_num at hdvd
    have hl : l = 0 := by
      rcases smul_eq_zero.mp hl2 with hz2 | hl0
      · exact absurd hz2 h2ne
      · exact hl0
    have h3' : ∀ i, v 18 (mul 14 p) i * x i + v 14 ((2 : k) • mul 10 q) i * y i
        + v 24 (mul 20 h) i = 0 := by
      intro i
      have hh := h1c i
      rw [map_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hrel 14 p i, hrel 10 q i, hrel 20 h i]
      linear_combination (a i) * hh
    obtain ⟨hsp, htq, hzh⟩ := hker (mul 14 p) ((2 : k) • mul 10 q) (mul 20 h) h3'
    have hq : q = 0 := by
      rcases smul_eq_zero.mp htq with hz2 | hq0
      · exact absurd hz2 h2ne
      · have h0 : mul 10 q = mul 10 0 := by simpa using hq0
        simpa using hmul 10 h0
    have hh0 : h = 0 := by
      have h0 : mul 20 h = mul 20 0 := by simpa using hzh
      simpa using hmul 20 h0
    have h1' : ∀ i, v 30 f i + z * (b * y i ^ 3 + e * v 12 c i * x i ^ 3) = 0 := by
      intro i
      have hh := h1a i
      simpa [hg, hh0, hl, hp, hq] using hh
    have h4' : ∀ i, d 30 f i + z * e * d 12 c i * x i ^ 3 = 0 := by
      intro i
      have hh := h1d i
      simpa [hg, hh0, hl, hp, hq] using hh
    by_cases hz0 : z = 0
    · have hv0 : ∀ i, v 30 f i = 0 := by
        intro i
        have hh := h1' i
        simpa [hz0] using hh
      have hf : f ≠ 0 := by
        rcases hne with hf | hg' | hh' | hl' | hp' | hq' | hz'
        · exact hf
        · exact absurd hg hg'
        · exact absurd hh0 hh'
        · exact absurd hl hl'
        · exact absurd hp hp'
        · exact absurd hq hq'
        · exact absurd hz0 hz'
      have hzf := hzero f hf
      have hfilter : (Finset.univ.filter (fun i : Fin m => v 30 f i = 0)) = Finset.univ := by
        exact Finset.filter_true_of_mem (fun i _ => hv0 i)
      rw [hfilter, Finset.card_univ, Fintype.card_fin] at hzf
      omega
    · let z' : V 30 := z⁻¹ • f
      have hv : ∀ i, v 30 z' i + b * y i ^ 3 + e * v 12 c i * x i ^ 3 = 0 := by
        intro i
        have hh := h1' i
        simp only [z', map_smul, Pi.smul_apply, smul_eq_mul]
        field_simp [hz0]
        linear_combination hh
      have hd : ∀ i, d 30 z' i + e * d 12 c i * x i ^ 3 = 0 := by
        intro i
        have hh := h4' i
        simp only [z', map_smul, Pi.smul_apply, smul_eq_mul]
        field_simp [hz0]
        linear_combination hh
      exact hnoex ⟨z', fun i => ⟨hv i, hd i⟩⟩
  refine ⟨hnot, hsub hnot, ?_⟩
  intro r n D T _ _ u p _ hT0 hrange
  have hR : Subsingleton R := hsub hnot
  have step : ∀ j : Fin (2^n), Subsingleton (T j.val) → Subsingleton (T (j.val+1)) := by
    intro j hj
    have hker : LinearMap.ker (p j) = ⊤ := by
      ext x
      rw [LinearMap.mem_ker]
      simp only [Submodule.mem_top]
      exact ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    have hrange_top : LinearMap.range (u j) = ⊤ := by
      rw [hrange j, hker]
    have hsurj : Function.Surjective (u j) := LinearMap.range_eq_top.mp hrange_top
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    rw [Subsingleton.elim a' b']
  have hall : ∀ m ≤ 2^n, Subsingleton (T m) := by
    intro m hm
    induction m with
    | zero => simpa using hT0
    | succ k ih =>
        have hk : k < 2^n := Nat.lt_of_succ_le hm
        let j : Fin (2^n) := ⟨k, hk⟩
        exact step j (ih (Nat.le_of_lt hk))
  exact hall (2^n) le_rfl
