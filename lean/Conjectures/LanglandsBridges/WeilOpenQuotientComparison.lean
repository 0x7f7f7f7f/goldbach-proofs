import Mathlib

theorem Conjectures.LanglandsBridges.WeilOpenQuotientComparison : (by
  classical
  exact
    ∀ (W Γ P : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
      [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
      (j : W →* Γ) (d : W →* Multiplicative ℤ) (q : Γ →* P)
      (N : Subgroup W) [N.Normal],
      Continuous j → Function.Injective j → Continuous d →
      IsCompact (d.ker : Set W) → Continuous q → Function.Surjective q →
      N ≤ d.ker → N.map j = q.ker →
      let b := (q.comp j).prod d
      IsOpenMap (b.rangeRestrict) ∧
        ∃ e : (W ⧸ N) ≃ₜ* ↥b.range, ∀ w : W,
          (e (QuotientGroup.mk w)).val = (q (j w), d w)) := by
  intro W Γ P _ _ _ _ _ _ _ _ _ _ _ j d q N _ hj hi hd hk hq _ hn he b
  have hb : Continuous b.rangeRestrict :=
    ((hq.comp hj).prodMk hd).subtype_mk _
  have hker : N = b.ker := by
    ext x
    change x ∈ N ↔ (q (j x),d x) = (1,1)
    rw [Prod.mk.injEq]
    constructor
    · intro hx
      exact ⟨show j x ∈ q.ker by rw [← he]; exact ⟨x,hx,rfl⟩,hn hx⟩
    · rintro ⟨h,_⟩
      obtain ⟨y,hy,hyx⟩ := (show j x ∈ N.map j by rw [he];exact h)
      exact hi hyx ▸ hy
  let f := b.rangeRestrict
  have hop : IsOpenMap f := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨x,hx,rfl⟩
    let C := (fun y => x*y) '' (d.ker : Set W)
    have hC : IsCompact C := hk.image (by fun_prop)
    have hc (y) : y ∈ C ↔ d y = d x := by
      constructor
      · rintro ⟨z,hz,rfl⟩
        rw [map_mul,show d z = 1 from hz,mul_one]
      · intro h
        exact ⟨x⁻¹*y,by simp [MonoidHom.mem_ker,h],by simp⟩
    let V := {y : b.range | y.val.2 = d x}
    have hv : IsOpen V := (isOpen_discrete ({d x} : Set (Multiplicative ℤ))).preimage (continuous_snd.comp continuous_subtype_val)
    have hs : IsOpen (f ⁻¹' (f '' U)) := by
      rw [isOpen_iff_forall_mem_open]
      rintro y ⟨z,hz,heq⟩
      refine ⟨(fun t => z*y⁻¹*t) ⁻¹' U,?_,hU.preimage (by fun_prop),by simpa⟩
      intro t ht
      exact ⟨_,ht,by simp only [map_mul,map_inv,heq,mul_inv_cancel,one_mul]⟩
    let D := C ∩ (f ⁻¹' (f '' U))ᶜ
    have hd' : IsClosed (f '' D) := ((hC.inter_right hs.isClosed_compl).image hb).isClosed
    refine ⟨V ∩ (f '' D)ᶜ,?_,hv.inter hd'.isOpen_compl,rfl,?_⟩
    · rintro ⟨_,y,rfl⟩ ⟨hy,hny⟩
      by_contra hh
      exact hny ⟨y,⟨(hc y).mpr hy,hh⟩,rfl⟩
    · rintro ⟨z,hz,heq⟩
      exact hz.2 (show f z ∈ f '' U from heq.symm ▸ Set.mem_image_of_mem f hx)
  refine ⟨hop,?_⟩
  let e := (QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivRange b)
  have h1 : Continuous e := by rw [continuous_def]; intro U h; exact h.preimage hb
  have h2 : Continuous e.symm := by
    rw [continuous_def]
    intro U hU
    have eq : e.symm ⁻¹' U = f '' ((QuotientGroup.mk : W → W ⧸ N) ⁻¹' U) := by
      ext y
      obtain ⟨x,rfl⟩ := b.rangeRestrict_surjective y
      change e.symm (e (QuotientGroup.mk x)) ∈ U ↔ _
      rw [e.symm_apply_apply]
      constructor
      · exact fun h => ⟨x,h,rfl⟩
      · rintro ⟨t,ht,heq⟩
        exact e.injective (show e (QuotientGroup.mk t) = e (QuotientGroup.mk x) from heq) ▸ (show QuotientGroup.mk t ∈ U from ht)
    rw [eq]
    exact hop _ (hU.preimage continuous_quot_mk)
  exact ⟨{e with continuous_toFun := h1,continuous_invFun := h2}, fun _ => rfl⟩
