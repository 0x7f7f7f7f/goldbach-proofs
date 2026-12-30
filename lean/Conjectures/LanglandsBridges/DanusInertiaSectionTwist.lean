import Mathlib

theorem Conjectures.LanglandsBridges.DanusInertiaSectionTwist : (by
  classical
  exact
    ∀ (G Q : Type) [Group G] [Group Q] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace Q] (p : G →* Q) (s : Q →* G) (l : p.ker →* ℂˣ),
      Continuous p → Continuous s → Continuous l → Function.RightInverse s p →
      (Set.range l).Finite →
      (∀ (g : G) (x y : p.ker), y.val = g * x.val * g⁻¹ → l y = l x) →
      ∃! t : G →* ℂˣ, Continuous t ∧ (Set.range t).Finite ∧
        (∀ x : p.ker, t x.val = (l x)⁻¹) ∧ ∀ q, t (s q) = 1) := by
  classical
  intro G Q _ _ _ _ _ p s l hp hs hl hsp hfin hconj
  let k : G → p.ker := fun g =>
    ⟨g * (s (p g))⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hsp (p g), mul_inv_cancel]⟩
  have hk_cont : Continuous k :=
    Continuous.subtype_mk (continuous_id.mul (continuous_inv.comp (hs.comp hp))) _
  have hk_one : k 1 = 1 := by
    apply Subtype.ext
    change (1 : G) * (s (p 1))⁻¹ = 1
    simp
  have hk_mul : ∀ g₁ g₂ : G, l (k (g₁ * g₂)) = l (k g₁) * l (k g₂) := by
    intro g₁ g₂
    let c : p.ker :=
      ⟨s (p g₁) * (k g₂).val * (s (p g₁))⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hsp (p g₁),
          (MonoidHom.mem_ker.mp (k g₂).property), mul_one, mul_inv_cancel]⟩
    have hlc : l c = l (k g₂) := hconj (s (p g₁)) (k g₂) c rfl
    have hmul : k (g₁ * g₂) = k g₁ * c := by
      apply Subtype.ext
      change g₁ * g₂ * (s (p (g₁ * g₂)))⁻¹ =
        g₁ * (s (p g₁))⁻¹ * (s (p g₁) * (g₂ * (s (p g₂))⁻¹) * (s (p g₁))⁻¹)
      rw [map_mul, map_mul, mul_inv_rev]
      group
    rw [hmul, map_mul, hlc]
  let t : G →* ℂˣ :=
    { toFun := fun g => (l (k g))⁻¹
      map_one' := by rw [hk_one, map_one, inv_one]
      map_mul' := fun g₁ g₂ => by
        rw [hk_mul g₁ g₂, mul_inv_rev, mul_comm] }
  refine ⟨t, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact continuous_inv.comp (hl.comp hk_cont)
  · refine (hfin.image (fun z : ℂˣ => z⁻¹)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨l (k g), ⟨k g, rfl⟩, rfl⟩
  · intro x
    have hkx : k x.val = x := by
      apply Subtype.ext
      change x.val * (s (p x.val))⁻¹ = x.val
      rw [MonoidHom.mem_ker.mp x.property, map_one, inv_one, mul_one]
    change (l (k x.val))⁻¹ = (l x)⁻¹
    rw [hkx]
  · intro q
    have hks : k (s q) = 1 := by
      apply Subtype.ext
      change s q * (s (p (s q)))⁻¹ = 1
      rw [hsp q, mul_inv_cancel]
    change (l (k (s q)))⁻¹ = 1
    rw [hks, map_one, inv_one]
  · rintro t' ⟨_, _, ht'_ker, ht'_s⟩
    ext g
    have hfac : g = (k g).val * s (p g) := by
      change g = g * (s (p g))⁻¹ * s (p g)
      group
    conv_lhs => rw [hfac]
    rw [map_mul, ht'_ker (k g), ht'_s (p g), mul_one]
    rfl
