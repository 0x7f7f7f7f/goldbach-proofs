import Mathlib

theorem Conjectures.LanglandsBridges.V215Part6ArtinAlternatingCompression : (by
  classical
  exact
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (n k : ℕ) (b : Fin n → Module.End ℂ W)
      (i : V →ₗ[ℂ] W) (p : W →ₗ[ℂ] V),
      let B := ((List.finRange n).map b).prod
      0 < k → (∀ j, (b j - 1)^k = 0) →
      (∀ j l, Commute (b j) (b l)) →
      p.comp i = LinearMap.id → Commute B (i.comp p) →
      (p.comp (B.comp i) - (1 : Module.End ℂ V)) ^ (n * (k-1) + 1) = 0) := by
  classical
  intro V W _ _ _ _ n k b i p B hk hb hc hpi hB
  have key : ∀ l : List (Fin n), ((l.map b).prod - 1) ^ (l.length * (k - 1) + 1) = 0 := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.prod_nil, sub_self, zero_pow (Nat.succ_ne_zero _)]
    | cons a l ih =>
      have h1 : Commute (b a) (l.map b).prod := by
        refine Commute.list_prod_right _ _ fun y hy => ?_
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        exact hc a j
      have h2 : Commute (b a - 1) (l.map b).prod := h1.sub_left (Commute.one_left _)
      have h3 : ((b a - 1) * (l.map b).prod) ^ k = 0 := by rw [h2.mul_pow, hb a, zero_mul]
      have h4 : Commute ((b a - 1) * (l.map b).prod) ((l.map b).prod - 1) :=
        (h2.mul_left (Commute.refl _)).sub_right (Commute.one_right _)
      have h5 : ((a :: l).map b).prod - 1 = (b a - 1) * (l.map b).prod + ((l.map b).prod - 1) := by
        rw [List.map_cons, List.prod_cons]; noncomm_ring
      rw [h5]
      refine h4.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero h3 ih ?_
      rw [List.length_cons, Nat.succ_mul]
      omega
  have h0 : (B - 1) ^ (n * (k - 1) + 1) = 0 := by
    have := key (List.finRange n)
    rwa [List.length_finRange] at this
  have hX : Commute (B - 1) (i.comp p) := hB.sub_left (Commute.one_left _)
  have h1 : ∀ m : ℕ, (p.comp (B.comp i) - (1 : Module.End ℂ V)) ^ m = p.comp (((B - 1) ^ m).comp i) := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]; exact hpi.symm
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      have h2 : p.comp (B.comp i) - (1 : Module.End ℂ V) = p.comp ((B - 1).comp i) := by
        ext v
        have := LinearMap.congr_fun hpi v
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
        simp [this]
      rw [h2]
      ext v
      have h3 := LinearMap.congr_fun hX.eq (i v)
      have h4 := LinearMap.congr_fun hpi v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Module.End.mul_apply] at h3 h4 ⊢
      rw [← h3, h4]
  rw [h1, h0, LinearMap.zero_comp, LinearMap.comp_zero]
