import Mathlib

theorem Conjectures.LanglandsBridges.DanusMissingLineExtension : (∀ (k A V W Z : Type) [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z] (f : A →ₗ[k] V)
    (q : V →ₗ[k] W) (r : W →ₗ[k] Z) (u : W) (l : V), Function.Injective f →
    LinearMap.ker q = LinearMap.range f → LinearMap.ker r = Submodule.span k {u} →
    q l = u → u ≠ 0 → ∃ e : (A × k) ≃ₗ[k] LinearMap.ker (r.comp q),
      ∀ x, (e x).val = f x.1 + x.2 • l) := by
  intro k A V W Z _ _ _ _ _ _ _ _ _ f q r u l hf hq hr hl hu
  have hqf : ∀ x, q (f x) = 0 := by
    intro x
    have : f x ∈ LinearMap.ker q := by rw [hq]; exact ⟨x, rfl⟩
    exact this
  have hru : r u = 0 := by
    have : u ∈ LinearMap.ker r := by rw [hr]; exact Submodule.mem_span_singleton_self u
    exact this
  obtain ⟨T, hT⟩ : ∃ T : (A × k) →ₗ[k] LinearMap.ker (r.comp q), ∀ x, (T x).val = f x.1 + x.2 • l :=
    ⟨((f.comp (LinearMap.fst k A k)) + (LinearMap.toSpanSingleton k V l).comp (LinearMap.snd k A k)).codRestrict _ (fun x => by
      change r (q (f x.1 + x.2 • l)) = 0
      rw [map_add, hqf, zero_add, map_smul, hl, map_smul, hru, smul_zero]), fun _ => rfl⟩
  refine ⟨LinearEquiv.ofBijective T ⟨?_, ?_⟩, hT⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : f x.1 + x.2 • l = 0 := by rw [← hT, hx]; rfl
    have h2 := congrArg q h1
    rw [map_add, hqf, zero_add, map_smul, hl, map_zero] at h2
    have h3 : x.2 = 0 := (smul_eq_zero.mp h2).resolve_right hu
    rw [h3, zero_smul, add_zero] at h1
    exact Prod.ext (hf (h1.trans (map_zero f).symm)) h3
  · rintro ⟨y, hy⟩
    have h1 : q y ∈ LinearMap.ker r := hy
    rw [hr] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    have h2 : y - c • l ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hl, hc, sub_self]
    rw [hq] at h2
    obtain ⟨x, hx⟩ := h2
    refine ⟨(x, c), Subtype.ext ?_⟩
    rw [hT]
    change f x + c • l = y
    rw [hx, sub_add_cancel]
