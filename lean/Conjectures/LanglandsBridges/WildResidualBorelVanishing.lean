import Mathlib

set_option maxHeartbeats 750000 in
theorem Conjectures.LanglandsBridges.WildResidualBorelVanishing : (by
  classical
  exact
    (∀ (k K E X : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [Field K] [CharP K 2] [Algebra k K] [Field E] [CharP E 2] [Algebra K E]
      (σ : E ≃ₐ[K] E) (O : X → Subring K) (a : X → K)
      (V W L R : Submodule k K)
      [FiniteDimensional k V] [FiniteDimensional k W]
      [FiniteDimensional k L] [FiniteDimensional k R]
      (l g : ℕ),
      let ι := algebraMap K E
      (∀ z : E, σ z = z → ∃ y : K, ι y = z) →
      (∀ x (z : K), z ^ 2 ∈ O x → z ∈ O x) →
      (∀ z, (z ∈ V ↔ ∀ x, a x * z ∈ O x)) →
      (∀ z, (z ∈ W ↔ ∀ x, (a x)^2 * z ∈ O x)) →
      (∀ z, (z ∈ L ↔ ∃ y ∈ V, z = y^2)) →
      W = L ⊔ R → Disjoint L R →
      Module.finrank k ↥V + g = 3*l+1 → Module.finrank k ↥W + g = 6*l+1 →
      let γ : Fin 3 → Fin 6 → ℕ :=
        ![![1,0,1,0,1,0], ![1,1,0,0,1,0], ![1,1,1,0,0,0]]
      let desc := fun (z : K) (I : Finset (Fin 6)) =>
        ∀ j, (∃ i, i ∉ I ∧ 0 < γ j i) → ∃ t : E, t^2 = ι z
      Module.finrank k ↥R = 3*l ∧
      (∀ z ∈ R, ((∃ t : E, t^2 = ι z) ↔ z = 0) ∧
        (∀ I, (desc z I ↔ z = 0 ∨ ({0,1,2,4} : Finset (Fin 6)) ⊆ I)))) ∧
    (∀ (k Y : Type) [Field k] [Zero Y] (n d r : ℕ),
      let shift := (n : ℤ) - 1 - d
      let eqn := fun w h : ℤ → ℕ =>
        ∀ j : ℤ, w (j-4-2*(n : ℤ)) + w (j-5-2*(n : ℤ)) = h (j-2*(d : ℤ)-1)
      ∀ (L : Y → ℤ → ℕ) (P : Fin r → Y → ℤ → ℕ)
        (w h : ℤ → ℕ) (b c : Fin r → ℤ → ℕ)
        (s t : ℤ → ℕ) (f : ∀ j, (Fin (s j) → k) →ₗ[k] (Fin (t j) → k)),
        ((∀ y, y ≠ 0 → ∀ j, L y j = 0) → ∀ i y, y ≠ 0 → ∀ j, P i y j = 0) →
        ((∀ i y j, P i y j = 0) → ∀ y j, L y j = 0) →
        ((∀ y j, L y j = 0) → ∀ j, h j = 0) →
        (∀ i, (∀ y, y ≠ 0 → ∀ j, P i y j = 0) →
          c i = P i 0 ∧ ∀ j, j ≠ shift → P i 0 j = 0) →
        eqn w h → (∀ i, eqn (b i) (c i)) →
        (∀ j, (w j = 0 ↔ Function.Surjective (f j) ∧ Function.Injective (f (j+1)))) →
        ((∀ j, Function.Bijective (f j)) ↔ ∀ j, h j = 0) ∧
        ((∀ y, y ≠ 0 → ∀ j, L y j = 0) →
          (∀ y j, L y j = 0) ∧ ∀ j, Function.Bijective (f j)))) := by
  classical
  constructor
  · intro k K E X _ _ _ _ _ _ _ _ _ σ O a V W L R _ _ _ _ l g ι hs ho hv hw hl hsup hd dv dw γ desc
    let f : V →+ L := {
      toFun := fun x => ⟨x.val ^ 2, (hl _).mpr ⟨x,x.property,rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := by
        intro x y
        apply Subtype.ext
        exact (frobenius K 2).map_add x y }
    have fi : Function.Injective f := by
      intro x y he
      exact Subtype.ext (frobenius_inj K 2 (congrArg Subtype.val he))
    have fc (r : k) (x : V) : f (r • x) = r^2 • f x := by
      apply Subtype.ext
      change (r • x.val)^2 = r^2 • (x.val^2)
      rw [Algebra.smul_def,Algebra.smul_def,mul_pow,map_pow]
    have dim : Module.finrank k L = Module.finrank k V := by
      let b := Module.finBasis k V
      have lin : LinearIndependent k (f ∘ ⇑b) := by
        apply b.linearIndependent.map_of_injective_injective (frobeniusEquiv k 2).symm f
        · intro r hh; exact (map_eq_zero_iff _ (frobeniusEquiv k 2).symm.injective).mp hh
        · exact fun x hx => fi (hx.trans f.map_zero.symm)
        · intro r x
          rw [fc, show ((frobeniusEquiv k 2).symm r)^2 = r from
            (frobeniusEquiv k 2).apply_symm_apply r]
      let S := Submodule.span k (Set.range (f ∘ ⇑b))
      have incl (x : V) : f x ∈ S := by
        have hx : x ∈ Submodule.span k (Set.range ⇑b) := by rw [b.span_eq]; trivial
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j,rfl⟩ := hx
          exact Submodule.subset_span (show f (b j) ∈ Set.range (f ∘ ⇑b) from ⟨j,rfl⟩)
        | zero => simp [S]
        | add x y _ _ u v => rw [map_add]; exact S.add_mem u v
        | smul r x _ u => rw [fc]; exact S.smul_mem _ u
      have span : ⊤ ≤ S := by
        intro y _
        obtain ⟨x,hx,he⟩ := (hl _).mp y.property
        rw [show y = f ⟨x,hx⟩ from Subtype.ext he]
        exact incl _
      exact (Module.finrank_eq_card_basis (Module.Basis.mk lin span)).trans (Fintype.card_fin _)
    constructor
    · have e := Submodule.finrank_sup_add_finrank_inf_eq L R
      rw [← hsup,hd.eq_bot] at e
      simp at e
      omega
    intro z hz
    have sq : (∃ t : E, t^2 = ι z) ↔ z = 0 := by
      constructor
      · rintro ⟨t,ht⟩
        have fx : σ t = t := by
          apply frobenius_inj E 2
          rw [frobenius_def,frobenius_def,← map_pow,ht]
          exact σ.commutes z
        obtain ⟨y,rfl⟩ := hs t fx
        have ey : y^2 = z := ι.injective (by rw [map_pow];exact ht)
        have zw : z ∈ W := hsup.symm ▸ Submodule.mem_sup_right hz
        have yv : y ∈ V := (hv y).mpr fun x => ho x _ (by
          rw [mul_pow,ey]; exact (hw z).mp zw x)
        exact (Submodule.disjoint_def.mp hd) _ ((hl z).mpr ⟨y,yv,ey.symm⟩) hz
      · rintro rfl; exact ⟨0,by simp⟩
    refine ⟨sq,fun I => ?_⟩
    constructor
    · intro h
      by_cases ez : z = 0
      · exact Or.inl ez
      have inc (j : Fin 3) (i : Fin 6) (hi : 0 < γ j i) : i ∈ I := by
        by_contra hn; exact ez (sq.mp (h j ⟨i,hn,hi⟩))
      right
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨inc 0 0 (by decide),inc 1 1 (by decide),inc 0 2 (by decide),inc 0 4 (by decide)⟩
    · rintro (e|h) j ⟨i,hi,hh⟩
      · exact sq.mpr e
      · exact (hi (h (by fin_cases j <;> fin_cases i <;> first | decide | simp [γ] at hh))).elim
  · intro k Y _ _ n d r shift eqn L P w h b c s t f hP hL hh hc hw hb hf
    have equiv : (∀ j, Function.Bijective (f j)) ↔ ∀ j, h j = 0 := by
      constructor
      · intro e j
        have zero (l : ℤ) := (hf l).mpr ⟨(e l).2,(e _).1⟩
        have u := hw (j+2*(d:ℤ)+1)
        rw [zero,zero,show j + 2*(d:ℤ) + 1 - 2*(d:ℤ) - 1 = j by ring] at u
        exact u.symm
      · intro e j
        have zero (l : ℤ) : w l = 0 := by
          have u := hw (l+4+2*(n:ℤ))
          rw [e,show l+4+2*(n:ℤ)-4-2*(n:ℤ) = l by ring] at u
          omega
        exact ⟨by have h1 := ((hf (j-1)).mp (zero _)).2; rw [sub_add_cancel] at h1; exact h1,((hf j).mp (zero _)).1⟩
    refine ⟨equiv,fun h0 => ?_⟩
    have all : ∀ y j, L y j = 0 := by
      apply hL
      intro i y j
      by_cases he : y = 0
      · subst y
        obtain ⟨ec,hzero⟩ := hc i (hP h0 i)
        by_cases ej : j = shift
        · have zb (u : ℤ) : b i u = 0 := by
            by_cases eu : u+4+2*(n:ℤ)-2*(d:ℤ)-1 = shift
            · have a := hb i (u+5+2*(n:ℤ))
              rw [ec,hzero _ (by omega),show u+5+2*(n:ℤ)-5-2*(n:ℤ) = u by ring] at a
              omega
            · have a := hb i (u+4+2*(n:ℤ))
              rw [ec,hzero _ eu,show u+4+2*(n:ℤ)-4-2*(n:ℤ) = u by ring] at a
              omega
          have e := hb i (j+2*(d:ℤ)+1)
          rw [ec,zb,zb,show j+2*(d:ℤ)+1-2*(d:ℤ)-1 = j by ring] at e
          exact e.symm
        exact hzero j ej
      exact hP h0 i y he j
    exact ⟨all,equiv.mpr (hh all)⟩
