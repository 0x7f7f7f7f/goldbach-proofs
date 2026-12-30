import Mathlib

theorem Conjectures.LanglandsBridges.DanusFrobeniusSheetMap : (by
  classical
  exact
    ∀ (G H W X : Type) [Group G] [Group H] [Group W]
      (α : W →* MulAut G) (β : W →* MulAut H)
      (f : G →* H) (a : W → H) (I : X → Subgroup W)
      (Φ : X → W) (n : X → ℕ),
      (∀ w u, a (w*u) = a w * β w (a u)) →
      (∀ w x, f (α w x) = a w * β w (f x) * (a w)⁻¹) →
      (∀ v, I v ≤ α.ker ∧ I v ≤ β.ker ∧ ∀ i ∈ I v, a i = 1) →
      ∃ r : SemidirectProduct G W α →* SemidirectProduct H W β,
        (∀ x w, r ⟨x,w⟩ = ⟨f x * a w,w⟩) ∧
        ∀ v (x : G) (w : W) (y : G),
          let z := ((⟨x,Φ v⟩ : SemidirectProduct G W α) ^ n v).left
          (Φ v ^ n v)⁻¹ * w ∈ I v →
          (∃ g : G, y = g * z * (α (Φ v ^ n v) g)⁻¹) →
          ∃ h : H, f y * a w =
            h * ((r ⟨x,Φ v⟩) ^ n v).left * (β w h)⁻¹) := by
  intro G H W X _ _ _ α β f a I Φ n ha hf hI
  have ha1 : a 1 = 1 := by
    have := ha 1 1
    simp only [mul_one, map_one, MulAut.one_apply] at this
    exact (mul_eq_left.1 this.symm)
  let r : SemidirectProduct G W α →* SemidirectProduct H W β :=
    { toFun := fun z => ⟨f z.left * a z.right, z.right⟩
      map_one' := by ext <;> simp [ha1]
      map_mul' := fun z z' => by
        ext
        · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, ha, hf]
          group
        · rfl }
  refine ⟨r, fun _ _ => rfl, ?_⟩
  intro v x w y z hw ⟨g, hg⟩
  obtain ⟨hα, hβ, hai⟩ := hI v
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ I v, w = Φ v ^ n v * i := ⟨_, hw, by group⟩
  have hβi : β i = 1 := hβ hi
  have haw : a (Φ v ^ n v * i) = a (Φ v ^ n v) := by rw [ha, hai i hi, map_one, mul_one]
  have hβw : β (Φ v ^ n v * i) = β (Φ v ^ n v) := by rw [map_mul, hβi, mul_one]
  have hpow : r ⟨x, Φ v⟩ ^ n v = ⟨f z * a (Φ v ^ n v), Φ v ^ n v⟩ := by
    change r ⟨x, Φ v⟩ ^ n v = _
    rw [← map_pow]
    change (⟨f z * a ((⟨x, Φ v⟩ : SemidirectProduct G W α) ^ n v).right,
      ((⟨x, Φ v⟩ : SemidirectProduct G W α) ^ n v).right⟩ : SemidirectProduct H W β) = _
    have : ((⟨x, Φ v⟩ : SemidirectProduct G W α) ^ n v).right = Φ v ^ n v :=
      map_pow SemidirectProduct.rightHom _ _
    rw [this]
  refine ⟨f g, ?_⟩
  rw [hpow, haw, hβw, hg]
  simp only [map_mul, map_inv, hf]
  group
