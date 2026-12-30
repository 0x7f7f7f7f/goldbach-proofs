import Mathlib

theorem Conjectures.LanglandsBridges.DanusFlagImageRetraction : (by
  classical
  exact
    ∀ (k A B C : Type) [Field k] [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
      (g : A →ₗ[k] B) (r : B →ₗ[k] C),
      let h := r.comp g
      ∃ (s : LinearMap.range h →ₗ[k] A) (q : C →ₗ[k] LinearMap.range h)
        (p : Module.End k B),
        (∀ x, h (s x) = x.val) ∧ (∀ x, q x.val = x) ∧
        (∀ b, p b = g (s (q (r b)))) ∧ p*p = p ∧
        LinearMap.range p = LinearMap.range (g.comp s) ∧
        LinearMap.ker p = LinearMap.ker (q.comp r)) := by
  classical
  intro k A B C _ _ _ _ _ _ _ g r h
  obtain ⟨s, hs⟩ := h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict
  obtain ⟨q, hq⟩ := h.range.subtype.exists_leftInverse_of_injective h.range.ker_subtype
  have sec (x : LinearMap.range h) : h (s x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs x)
  have ret (x : LinearMap.range h) : q x.val = x := LinearMap.congr_fun hq x
  have split (x : LinearMap.range h) : q (r (g (s x))) = x := by
    change q (h (s x)) = x
    rw [sec, ret]
  let p : Module.End k B := (g.comp s).comp (q.comp r)
  refine ⟨s, q, p, sec, ret, fun _ => rfl, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro b
    change g (s (q (r (g (s (q (r b))))))) = g (s (q (r b)))
    rw [split]
  · apply le_antisymm
    · rintro b ⟨y,rfl⟩
      exact ⟨q (r y),rfl⟩
    · rintro b ⟨x,rfl⟩
      refine ⟨g (s x), ?_⟩
      change g (s (q (r (g (s x))))) = g (s x)
      rw [split]
  · ext b
    change g (s (q (r b))) = 0 ↔ q (r b) = 0
    constructor
    · intro hb
      exact (split (q (r b))).symm.trans (by rw [hb,map_zero,map_zero])
    · intro hb
      rw [hb,map_zero,map_zero]
