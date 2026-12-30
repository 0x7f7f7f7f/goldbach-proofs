import Mathlib

theorem Conjectures.LanglandsBridges.DanusShapiroSheetConjugacy : (by
  classical
  exact
    ∀ (Γ T H : Type) [Group Γ] [Group H] [MulAction Γ T]
      (o : T) (r : T → Γ) (a : Γ → T → MulAut H)
      (c d : Γ → T → H),
      r o = 1 → (∀ t, r t • o = t) →
      (∀ g h t, a (g*h) t = a g t * a h (g⁻¹ • t)) →
      (∀ g h t, c (g*h) t = c g t * a g t (c h (g⁻¹ • t))) →
      (∀ g h t, d (g*h) t = d g t * a g t (d h (g⁻¹ • t))) →
      ∀ u : H,
        ((∀ h : Γ, h • o = o → d h o = u * c h o * (a h o u)⁻¹) ↔
        (∃! b : T → H, b o = u ∧
          ∀ g t, d g t = b t * c g t * (a g t (b (g⁻¹ • t)))⁻¹))) := by
  classical
  intro Γ T H _ _ _ o r a c d ro rr ha hc hd u
  let F (g : Γ) (t : T) (v : H) := d g t * a g t v * (c g t)⁻¹
  have law (g h : Γ) (t : T) (v : H) : F (g*h) t v = F g t (F h (g⁻¹ • t) v) := by
    unfold F
    rw [hd,ha,hc,MulAut.mul_apply,map_mul,map_mul,map_inv]
    group
  have inv (t : T) : (r t)⁻¹ • t = o := by
    exact inv_smul_eq_iff.mpr (rr t).symm
  constructor
  · intro fixed
    have fix (g : Γ) (hg : g • o = o) : F g o u = u := by
      unfold F
      rw [fixed _ hg]
      group
    let b := fun t => F (r t) t u
    have step (g : Γ) (t : T) : F g t (b (g⁻¹ • t)) = b t := by
      let h := (r t)⁻¹ * (g * r (g⁻¹ • t))
      have hh : h • o = o := by
        unfold h
        rw [mul_smul,mul_smul,rr,smul_inv_smul,inv]
      unfold b
      rw [← law,show g * r (g⁻¹ • t) = r t * h by unfold h;group, law,inv,fix h hh]
    refine ⟨b,⟨by unfold b;rw [ro];exact fix _ (one_smul _ _),fun g t => ?_⟩,?_⟩
    · have e := step g t
      unfold F at e
      rw [← e]
      group
    rintro b' ⟨be,hh⟩
    funext t
    change b' t = d (r t) t * a (r t) t u * (c (r t) t)⁻¹
    rw [hh,inv,be]
    group
  rintro ⟨b,⟨hb,h⟩,_⟩ g hg
  rw [h,hb,inv_smul_eq_iff.mpr hg.symm,hb]
