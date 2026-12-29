import Mathlib

theorem Conjectures.LanglandsBridges.V210Part4BorelAndLatticeReduction : (by
  classical
  exact
    ∀ (k V B : Type) [Field k] [AddCommGroup V] [Module k V]
      (lie : B → Submodule k V) (simple : B → Set V),
      let ann := fun (f : V →ₗ[k] k) (b : B) => ∀ v ∈ lie b, f v = 0
      let reg := fun (f : V →ₗ[k] k) (b : B) =>
        ann f b ∧ ∀ v ∈ simple b, f v ≠ 0
      (∀ a b, a ≠ b → ∃ v ∈ simple a, v ∈ lie b) →
      (∀ (f : V →ₗ[k] k) (a b : B), reg f a → ann f b → a = b) ∧
      ∀ (X L J R H : Type) [Fintype J] [Fintype R]
        (x : L → X) (badChart : Set X) (δ : X → k) (q : ℕ)
        (b : B) (t : H → V) (neg pos : R → V) (s : J → R)
        (coeff : R → J → ℕ) (f : L → V →ₗ[k] k)
        (d vp vn : L → R → ℚ) (vt : L → H → ℚ),
        let ht := fun r => ∑ j, (coeff r j : ℚ)
        let zeroRed := fun l =>
          (∀ h, 1 ≤ vt l h) ∧
          (∀ r, 1 + d l r ≤ vn l r) ∧ (∀ r, 1 ≤ vp l r + d l r)
        badChart.Finite → 1 < q → (∀ y ∉ badChart, δ y ≠ 0) →
        (∀ r, 1 ≤ ht r) →
        (∀ l r, 0 ≤ d l r) →
        (∀ l r, d l r = ∑ j, (coeff r j : ℚ) * d l (s j)) →
        (∀ g, ann g b ↔ (∀ h, g (t h) = 0) ∧ (∀ r, g (neg r) = 0)) →
        (∀ j, pos (s j) ∈ simple b) →
        (∀ g, ann g b → (∀ j, g (pos (s j)) ≠ 0) → reg g b) →
        (∀ l, x l ∉ badChart →
          (∃ a, reg (f l) a) ∧
          (∀ h, 0 < vt l h → f l (t h) = 0) ∧
          (∀ r, 0 < vn l r → f l (neg r) = 0) ∧
          (∀ r, 0 < vp l r → f l (pos r) = 0) ∧
          (ann (f l) b →
            ∃ (A : Finset R) (v : R → ℚ) (c z : R → k),
              (∀ r ∈ A, 0 < v r) ∧
              δ (x l) = (∑ r ∈ A, c r * z r) ∧
              (∀ r ∈ A, 1 < (q : ℚ) * v r → z r = 0) ∧
              ∀ a : ℚ, 0 ≤ a → (∀ r ∈ A, a * ht r ≤ v r) →
                (∀ h, a ≤ vt l h) → (∀ r, a * (1 + ht r) ≤ vn l r) →
                ∃ (g : V →ₗ[k] k) (w : B), ann g w ∧
                  (w = b ↔ ∀ r ∈ A, a * ht r < v r) ∧
                  (∀ h, a < vt l h → g (t h) = 0) ∧
                  (∀ r, a * (1 + ht r) < vn l r → g (neg r) = 0) ∧
                  (∀ j, g (pos (s j)) = f l (pos (s j))))) →
        Set.Finite {y : X | ∃ l, x l = y ∧ zeroRed l}) := by
  classical
  intro k V B _ _ _ lie simple ann reg hsep
  have unique (f : V →ₗ[k] k) (a b : B) (ha : reg f a) (hb : ann f b) : a = b := by
    by_contra h
    obtain ⟨v, hv, hw⟩ := hsep a b h
    exact ha.2 v hv (hb v hw)
  refine ⟨unique, ?_⟩
  intro X L J R H _ _ x badChart δ q b t neg pos s coeff f d vp vn vt ht zeroRed
    hfin hq hδ hht hd hcoeff hann hsimple hreg hlocal
  apply hfin.subset
  rintro _ ⟨l, rfl, ht0, hn0, hp0⟩
  by_contra hout
  obtain ⟨⟨w, hw⟩, htv, hnv, hpv, hdata⟩ := hlocal l hout
  have hb : ann (f l) b := (hann _).mpr
    ⟨fun h => htv h (lt_of_lt_of_le zero_lt_one (ht0 h)),
      fun r => hnv r (lt_of_lt_of_le (by linarith [hd l r]) (hn0 r))⟩
  have hwb : w = b := unique (f l) w b hw hb
  subst w
  have hs (j : J) : f l (pos (s j)) ≠ 0 := hw.2 _ (hsimple j)
  have hds (j : J) : 1 ≤ d l (s j) := by
    have hn : vp l (s j) ≤ 0 := le_of_not_gt fun e => hs j (hpv _ e)
    linarith [hp0 (s j)]
  have hdr (r : R) : ht r ≤ d l r := by
    rw [hcoeff l r]
    exact Finset.sum_le_sum (fun j _ => le_mul_of_one_le_right (by positivity) (hds j))
  obtain ⟨A, v, c, z, hv, hz, hqv, hcut⟩ := hdata hb
  obtain ⟨i, hi, hzi⟩ : ∃ i ∈ A, z i ≠ 0 := by
    by_contra! he
    apply hδ _ hout
    rw [hz]
    exact Finset.sum_eq_zero fun r hr => by rw [he r hr, mul_zero]
  -- A nonzero summand makes the first critical ratio strictly less than one.
  have hvi : v i < 1 := by
    have hqi : (q : ℚ) * v i ≤ 1 := le_of_not_gt fun h => hzi (hqv i hi h)
    exact lt_of_lt_of_le (lt_mul_of_one_lt_left (hv i hi) (by exact_mod_cast hq)) hqi
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image A (fun j => v j / ht j) ⟨i, hi⟩
  let a := v r / ht r
  have hh (j : R) : 0 < ht j := lt_of_lt_of_le zero_lt_one (hht j)
  have ha : 0 ≤ a := (div_pos (hv r hr) (hh r)).le
  have hav (j) (hj : j ∈ A) : a * ht j ≤ v j := (le_div_iff₀ (hh j)).mp (hmin j hj)
  have ha1 : a < 1 :=
    lt_of_le_of_lt (hmin i hi) ((div_lt_iff₀ (hh i)).mpr (by linarith [hht i]))
  have hat (h : H) : a < vt l h := lt_of_lt_of_le ha1 (ht0 h)
  have han (j : R) : a * (1 + ht j) < vn l j := by
    have h1 := mul_lt_mul_of_pos_right ha1 (show 0 < 1 + ht j by linarith [hh j])
    linarith [hdr j, hn0 j]
  obtain ⟨g, w', hw', he, hgt, hgn, hgp⟩ :=
    hcut a ha hav (fun h => (hat h).le) (fun j => (han j).le)
  have hgb : ann g b := (hann g).mpr ⟨fun h => hgt h (hat h), fun j => hgn j (han j)⟩
  have hgr := hreg g hgb (fun j => by rw [hgp j]; exact hs j)
  have hstrict := he.mp (unique g b w' hgr hw').symm r hr
  exact (ne_of_lt hstrict) (div_mul_cancel₀ _ (hh r).ne')
