import Mathlib
namespace ResearchSupport.Defs.Ramanujan
noncomputable section

/-- Removing the diagonal part from the semisimple parameter gives a homomorphism
on the direct product. No quotient by inertia or replacement of the Weil group
by its cyclic quotient occurs. -/
theorem removeDiagonal {W S H : Type} [Group W] [Group S] [Group H]
    (r : W →* H) (φ : S →* H) (d : W →* S)
    (hc : ∀ w s, r w * φ s * (r w)⁻¹ = φ (d w * s * (d w)⁻¹)) :
    ∃! ψ : W × S →* H, (∀ s, ψ (1,s) = φ s) ∧ (∀ w, ψ (w,d w) = r w) := by
  let a := fun w => (φ (d w))⁻¹ * r w
  have ha (w : W) (s : S) : a w * φ s = φ s * a w := by
    have h := hc w s
    rw [map_mul,map_mul,map_inv] at h
    unfold a
    calc
      _ = (φ (d w))⁻¹ * (r w * φ s * (r w)⁻¹) * r w := by group
      _ = _ := by rw [h]; group
  have hr (w : W) : φ (d w) * a w = r w := by simp [a]
  have hm (w v : W) : a (w*v) = a w * a v := by
    apply mul_left_cancel (a := φ (d (w*v)))
    rw [hr, map_mul, map_mul, map_mul]
    calc
      _ = (φ (d w) * a w) * (φ (d v) * a v) := by rw [hr,hr]
      _ = _ := by
        rw [mul_assoc (φ (d w)) (a w) (φ (d v) * a v), ← mul_assoc (a w) (φ (d v)) (a v), ha w (d v)]
        simp only [mul_assoc]
  let ψ : W × S →* H :=
    { toFun := fun x => φ x.2 * a x.1
      map_one' := by simp [a]
      map_mul' := by
        rintro ⟨w,s⟩ ⟨v,t⟩
        simp only [Prod.fst_mul,Prod.snd_mul,hm,map_mul]
        rw [mul_assoc (φ s) (a w) (φ t * a v), ← mul_assoc (a w) (φ t) (a v), ha w t]
        simp only [mul_assoc] }
  refine ⟨ψ,⟨fun s => by simp [ψ,a],fun w => hr w⟩,?_⟩
  rintro θ ⟨hs,hw⟩
  apply MonoidHom.ext
  rintro ⟨w,s⟩
  change θ (w,s) = φ s * ((φ (d w))⁻¹ * r w)
  rw [show (w,s) = ((1 : W),s * (d w)⁻¹) * (w,d w) by simp,
    map_mul, hs, hw, map_mul, map_inv, mul_assoc]

end
end ResearchSupport.Defs.Ramanujan
