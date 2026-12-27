import Mathlib



theorem scLines {p : ℕ} [Fact p.Prime]
    {U V : Submodule (ZMod p) (Fin 2 → ZMod p)}
    {v w : Fin 2 → ZMod p}
    (hUV : IsCompl U V) (hv : v ∈ U) (hv0 : v ≠ 0) (hw : w ∈ V) (hw0 : w ≠ 0) :
    U = Submodule.span (ZMod p) {v} ∧ V = Submodule.span (ZMod p) {w} := by
  have hsum : Module.finrank (ZMod p) U + Module.finrank (ZMod p) V = 2 := by
    rw [Submodule.finrank_add_eq_of_isCompl hUV]
    simp
  have hU : 1 ≤ Module.finrank (ZMod p) U := by
    rw [← finrank_span_singleton (K := ZMod p) hv0]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  have hV : 1 ≤ Module.finrank (ZMod p) V := by
    rw [← finrank_span_singleton (K := ZMod p) hw0]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
  exact ⟨eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hv hv0,
    eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hw hw0⟩



theorem scMap {K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    (v w : M) (hv : v ≠ 0) (hw : w ≠ 0)
    (f : M → M) (hn : ∀ x, x ≠ 0 → f x ≠ 0)
    (h : let sends (x y : M) := ∀ z ∈ Submodule.span K {x}, f z ∈ Submodule.span K {y}
         (sends v v ∧ sends w w) ∨ (sends v w ∧ sends w v)) :
    (∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ f v = a • v ∧ f w = b • w) ∨
    (∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ f v = a • w ∧ f w = b • v) := by
  have one {x y : M} (hx : x ≠ 0)
      (hs : ∀ z ∈ Submodule.span K {x}, f z ∈ Submodule.span K {y}) :
      ∃ a : K, a ≠ 0 ∧ f x = a • y := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hs x (Submodule.mem_span_singleton_self x))
    refine ⟨a, ?_, ha.symm⟩
    rintro rfl
    exact hn x hx (by rw [← ha, zero_smul])
  refine h.imp ?_ ?_ <;> rintro ⟨hs, ht⟩
  all_goals
    obtain ⟨a, ha, h₁⟩ := one hv hs
    obtain ⟨b, hb, h₂⟩ := one hw ht
    exact ⟨a, b, ha, hb, h₁, h₂⟩

theorem Conjectures.Goldbach.SplitCartanComplLinesSpanScalar : (∀ p : ℕ, p.Prime →
    ∀ U V : Submodule (ZMod p) (Fin 2 → ZMod p),
      U ≠ ⊥ → V ≠ ⊥ → IsCompl U V →
      ∃ v w : Fin 2 → ZMod p,
        v ∈ U ∧ v ≠ 0 ∧ w ∈ V ∧ w ≠ 0 ∧
        LinearIndependent (ZMod p) ![v, w] ∧
        U = Submodule.span (ZMod p) {v} ∧
        V = Submodule.span (ZMod p) {w} ∧
        ∀ f : (Fin 2 → ZMod p) → (Fin 2 → ZMod p),
          (∀ x : Fin 2 → ZMod p, x ≠ 0 → f x ≠ 0) →
          ((∀ x ∈ U, f x ∈ U) ∧ (∀ x ∈ V, f x ∈ V)) ∨
            ((∀ x ∈ U, f x ∈ V) ∧ (∀ x ∈ V, f x ∈ U)) →
          (∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧ f v = a • v ∧ f w = b • w) ∨
            (∃ a b : ZMod p, a ≠ 0 ∧ b ≠ 0 ∧ f v = a • w ∧ f w = b • v)) := by
  intro p hp U V hu hv h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hU, hne⟩ := (Submodule.ne_bot_iff U).mp hu
  obtain ⟨w, hV, hw⟩ := (Submodule.ne_bot_iff V).mp hv
  obtain ⟨su, sv⟩ := scLines h hU hne hV hw
  refine ⟨v,w,hU,hne,hV,hw,?_,su,sv,?_⟩
  case refine_2 =>
    rw [su, sv]
    exact fun f hn => scMap (K := ZMod p) v w hne hw f hn
  refine linearIndependent_fin2.mpr ⟨hw, ?_⟩
  intro a ha
  change a • w = v at ha
  have h' : v ∈ U ⊓ V := ⟨hU, ha ▸ V.smul_mem a hV⟩
  rw [h.disjoint.eq_bot] at h'
  exact hne h'

