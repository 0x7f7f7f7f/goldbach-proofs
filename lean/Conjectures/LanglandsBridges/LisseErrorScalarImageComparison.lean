import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace LisseErrorScalarAux

variable {C : Type} [Category.{0} C] [Abelian C]

theorem cepi_of_epi {X Y : C} (f : X ⟶ Y) [Epi f] :
    ∀ (Z : C) (g h : Y ⟶ Z), f ≫ g = f ≫ h → g = h :=
  fun _ g h hgh => (cancel_epi f).mp hgh

theorem epi_of_cepi {X Y : C} (f : X ⟶ Y)
    (hf : ∀ (Z : C) (g h : Y ⟶ Z), f ≫ g = f ≫ h → g = h) : Epi f :=
  ⟨fun g h hgh => hf _ g h hgh⟩

theorem cmono_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    ∀ (Z : C) (g h : Z ⟶ X), g ≫ f = h ≫ f → g = h :=
  fun _ g h hgh => (cancel_mono f).mp hgh

theorem mono_of_cmono {X Y : C} (f : X ⟶ Y)
    (hf : ∀ (Z : C) (g h : Z ⟶ X), g ≫ f = h ≫ f → g = h) : Mono f :=
  ⟨fun g h hgh => hf _ g h hgh⟩

/-- Exactness of a short complex, in the refinement form of the statement. -/
theorem cex_of_exact (S : ShortComplex C) (hS : S.Exact) :
    S.f ≫ S.g = 0 ∧ ∀ (U : C) (v : U ⟶ S.X₂), v ≫ S.g = 0 →
      ∃ V : C, ∃ (r : V ⟶ U) (u : V ⟶ S.X₁),
        (∀ (Z : C) (g h : U ⟶ Z), r ≫ g = r ≫ h → g = h) ∧ r ≫ v = u ≫ S.f := by
  refine ⟨S.zero, fun U v hv => ?_⟩
  obtain ⟨V, r, hr, u, h⟩ := (ShortComplex.exact_iff_exact_up_to_refinements S).mp hS v hv
  exact ⟨V, r, u, cepi_of_epi r, h⟩

theorem exact_of_cex {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : f ≫ g = 0 ∧ ∀ (U : C) (v : U ⟶ Y), v ≫ g = 0 →
      ∃ V : C, ∃ (r : V ⟶ U) (u : V ⟶ X),
        (∀ (Z' : C) (g' h' : U ⟶ Z'), r ≫ g' = r ≫ h' → g' = h') ∧ r ≫ v = u ≫ f) :
    (ShortComplex.mk f g h.1).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro U v hv
  obtain ⟨V, r, u, hr, h'⟩ := h.2 U v hv
  exact ⟨V, r, epi_of_cepi r hr, u, h'⟩

/-- Additivity of a count on short exact sequences, in the form of the statement. -/
def IsAdditiveCount (w : C → ℕ) : Prop :=
  ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
    (∀ (Z' : C) (g' h' : Z' ⟶ X), g' ≫ f = h' ≫ f → g' = h') →
    (∀ (Z' : C) (g' h' : Z ⟶ Z'), g ≫ g' = g ≫ h' → g' = h') →
    (f ≫ g = 0 ∧ ∀ (U : C) (v : U ⟶ Y), v ≫ g = 0 →
      ∃ V : C, ∃ (r : V ⟶ U) (u : V ⟶ X),
        (∀ (Z' : C) (g' h' : U ⟶ Z'), r ≫ g' = r ≫ h' → g' = h') ∧ r ≫ v = u ≫ f) →
    w Y = w X + w Z

theorem count_le_of_mono {w : C → ℕ} (hw : IsAdditiveCount w) {X Y : C} (f : X ⟶ Y)
    (hf : Mono f) : w X ≤ w Y := by
  have h := hw X Y (cokernel f) f (cokernel.π f) (cmono_of_mono f) (cepi_of_epi _)
    (cex_of_exact (ShortComplex.mk f (cokernel.π f) (cokernel.condition f))
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)))
  omega

theorem count_le_of_epi {w : C → ℕ} (hw : IsAdditiveCount w) {X Y : C} (g : X ⟶ Y)
    (hg : Epi g) : w Y ≤ w X := by
  have h := hw (kernel g) X Y (kernel.ι g) g (cmono_of_mono _) (cepi_of_epi g)
    (cex_of_exact (ShortComplex.mk (kernel.ι g) g (kernel.condition g))
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g)))
  omega

theorem count_four_term {w : C → ℕ} (hw : IsAdditiveCount w) {X Y : C} (f : X ⟶ Y) :
    w X + w (cokernel f) = w (kernel f) + w Y := by
  have hex1 : kernel.ι f ≫ Abelian.factorThruImage f = 0 ∧
      ∀ (U : C) (x : U ⟶ X), x ≫ Abelian.factorThruImage f = 0 →
        ∃ V : C, ∃ (r : V ⟶ U) (u : V ⟶ kernel f),
          (∀ (Z' : C) (g' h' : U ⟶ Z'), r ≫ g' = r ≫ h' → g' = h') ∧
            r ≫ x = u ≫ kernel.ι f := by
    refine ⟨?_, fun U x hx => ?_⟩
    · apply (cancel_mono (Abelian.image.ι f)).mp
      rw [Category.assoc, Abelian.image.fac, kernel.condition, zero_comp]
    · have hxf : x ≫ f = 0 := by
        rw [← Abelian.image.fac f, ← Category.assoc, hx, zero_comp]
      exact ⟨U, 𝟙 U, kernel.lift f x hxf, cepi_of_epi _, by rw [Category.id_comp, kernel.lift_ι]⟩
  have h1 := hw (kernel f) X (Abelian.image f) (kernel.ι f) (Abelian.factorThruImage f)
    (cmono_of_mono _) (cepi_of_epi _) hex1
  have h2 := hw (Abelian.image f) Y (cokernel f) (Abelian.image.ι f) (cokernel.π f)
    (cmono_of_mono _) (cepi_of_epi _)
    (cex_of_exact (ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f) (kernel.condition _))
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)))
  omega

/-- An exact functor turns a map with killed kernel and cokernel into an isomorphism. -/
theorem isIso_map_of_count_zero {D : Type} [Category.{0} D] [Abelian D] (F : C ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {X Y : C} (f : X ⟶ Y)
    (hK : 𝟙 (F.obj (kernel f)) = 0) (hQ : 𝟙 (F.obj (cokernel f)) = 0) : IsIso (F.map f) := by
  have hι : kernel.ι (F.map f) = 0 := by
    have e := PreservesKernel.iso F f
    have hid : 𝟙 (kernel (F.map f)) = 0 := by
      rw [← e.inv_hom_id, ← Category.id_comp e.hom, hK, zero_comp, comp_zero]
    rw [← Category.id_comp (kernel.ι (F.map f)), hid, zero_comp]
  have hπ : cokernel.π (F.map f) = 0 := by
    have e := PreservesCokernel.iso F f
    have hid : 𝟙 (cokernel (F.map f)) = 0 := by
      rw [← e.inv_hom_id, ← Category.id_comp e.hom, hQ, zero_comp, comp_zero]
    rw [← Category.comp_id (cokernel.π (F.map f)), hid, comp_zero]
  have hm := Preadditive.mono_of_kernel_zero hι
  have he := Preadditive.epi_of_cokernel_zero hπ
  exact isIso_of_mono_of_epi (F.map f)

end LisseErrorScalarAux

theorem Conjectures.LanglandsBridges.LisseErrorScalarImageComparison : (by
  classical
  exact
    ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Abelian C],
      let H : C → C → Type := fun X Y => Quiver.Hom X Y
      let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
        fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
      let mono := fun {X Y : C} (f : H X Y) =>
        ∀ (Z : C) (g h : H Z X), (c g f = c h f → g = h)
      let epi := fun {X Y : C} (f : H X Y) =>
        ∀ (Z : C) (g h : H Y Z), (c f g = c f h → g = h)
      let ex := fun {X Y Z : C} (f : H X Y) (g : H Y Z) =>
        c f g = 0 ∧ ∀ (U : C) (v : H U Y), (c v g = 0 →
          ∃ V : C, ∃ (r : H V U) (u : H V X), epi r ∧ c r v = c u f)
      let additive := fun w : C → ℕ => ∀ (X Y Z : C) (f : H X Y) (g : H Y Z),
        (mono f → epi g → ex f g → w Y = w X + w Z)
      ∀ (bad χ : C → ℕ),
        additive bad → additive χ → (∀ X, (bad X = 0 → χ X = 0)) →
        ∀ (D : Type) [CategoryTheory.Category.{0} D] [CategoryTheory.Abelian D]
          (F : CategoryTheory.Functor C D)
          [CategoryTheory.Limits.PreservesFiniteLimits F]
          [CategoryTheory.Limits.PreservesFiniteColimits F],
          (∀ X, (bad X = 0 → CategoryTheory.CategoryStruct.id (F.obj X) = 0)) →
          let clean := fun {X Y : C} (f : H X Y) =>
            bad (CategoryTheory.Limits.kernel f) = 0 ∧
            bad (CategoryTheory.Limits.cokernel f) = 0 ∧
            CategoryTheory.IsIso (F.map f) ∧ χ X = χ Y
          ∀ (A B X Y I J L M N : C)
            (a : H A X) (b : H B Y)
            (d : H A I) (j : H I B) (p : H X J) (k : H J Y)
            (l : H L B) (u : H Y M) (v : H M A) (r : H X N),
            bad L = 0 → bad M = 0 → bad N = 0 →
            ex l b → ex b u → ex u v → ex v a → ex a r →
            epi d → mono j → epi p → mono k → c d (c j b) = c a (c p k) →
            clean a ∧ clean b ∧
            (∃! i : H I J, c d i = c a p ∧ c i k = c j b ∧ clean i ∧
              ∀ (h : ℕ) (x y : ℝ),
                ((h : ℝ) * y ≤ h * x → h * x ≤ (χ J : ℝ) →
                  (h : ℝ) * y ≤ h * x ∧ h * x ≤ (χ I : ℝ)))) := by
  intro C _ _
  dsimp only
  intro bad χ hbad hχ hbχ D _ _ F _ _ hF A B X Y I J L M N a b d j p k l u v r hL hM hN
    hlb hbu huv hva har hd hj hp hk hcomm
  have hbad' : LisseErrorScalarAux.IsAdditiveCount bad := hbad
  have hχ' : LisseErrorScalarAux.IsAdditiveCount χ := hχ
  have hclean : ∀ {P Q : C} (f : P ⟶ Q), bad (kernel f) = 0 → bad (cokernel f) = 0 →
      (bad (kernel f) = 0 ∧ bad (cokernel f) = 0 ∧ IsIso (F.map f) ∧ χ P = χ Q) := by
    intro P Q f h1 h2
    refine ⟨h1, h2, LisseErrorScalarAux.isIso_map_of_count_zero F f (hF _ h1) (hF _ h2), ?_⟩
    have h4 := LisseErrorScalarAux.count_four_term hχ' f
    rw [hbχ _ h1, hbχ _ h2] at h4
    omega
  have hEa := LisseErrorScalarAux.exact_of_cex v a hva
  have hEa2 := LisseErrorScalarAux.exact_of_cex a r har
  have hEb := LisseErrorScalarAux.exact_of_cex l b hlb
  have hEb2 := LisseErrorScalarAux.exact_of_cex b u hbu
  have hka : bad (kernel a) = 0 := by
    have h0 : bad (kernel a) ≤ bad M :=
      LisseErrorScalarAux.count_le_of_epi hbad' _ hEa.epi_kernelLift
    omega
  have hqa : bad (cokernel a) = 0 := by
    have h0 : bad (cokernel a) ≤ bad N :=
      LisseErrorScalarAux.count_le_of_mono hbad' _ hEa2.mono_cokernelDesc
    omega
  have hkb : bad (kernel b) = 0 := by
    have h0 : bad (kernel b) ≤ bad L :=
      LisseErrorScalarAux.count_le_of_epi hbad' _ hEb.epi_kernelLift
    omega
  have hqb : bad (cokernel b) = 0 := by
    have h0 : bad (cokernel b) ≤ bad M :=
      LisseErrorScalarAux.count_le_of_mono hbad' _ hEb2.mono_cokernelDesc
    omega
  haveI hdE : Epi d := LisseErrorScalarAux.epi_of_cepi d hd
  haveI hpE : Epi p := LisseErrorScalarAux.epi_of_cepi p hp
  haveI hjM : Mono j := LisseErrorScalarAux.mono_of_cmono j hj
  haveI hkM : Mono k := LisseErrorScalarAux.mono_of_cmono k hk
  haveI : StrongEpi d := strongEpi_of_epi d
  have hsq : CommSq (a ≫ p) d k (j ≫ b) := ⟨by rw [Category.assoc, ← hcomm]⟩
  obtain ⟨i, hi1, hi2⟩ : ∃ i : I ⟶ J, d ≫ i = a ≫ p ∧ i ≫ k = j ≫ b :=
    ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
  have hki : bad (kernel i) = 0 := by
    have hw0 : (kernel.ι i ≫ j) ≫ b = 0 := by
      rw [Category.assoc, ← hi2, ← Category.assoc, kernel.condition, zero_comp]
    have hm : Mono (kernel.lift b (kernel.ι i ≫ j) hw0) :=
      mono_of_mono_fac (kernel.lift_ι _ _ _)
    have h0 : bad (kernel i) ≤ bad (kernel b) := LisseErrorScalarAux.count_le_of_mono hbad' _ hm
    omega
  have hqi : bad (cokernel i) = 0 := by
    have hw0 : a ≫ p ≫ cokernel.π i = 0 := by
      rw [← Category.assoc, ← hi1, Category.assoc, cokernel.condition, comp_zero]
    have he : Epi (cokernel.desc a (p ≫ cokernel.π i) hw0) :=
      epi_of_epi_fac (cokernel.π_desc _ _ _)
    have h0 : bad (cokernel i) ≤ bad (cokernel a) :=
      LisseErrorScalarAux.count_le_of_epi hbad' _ he
    omega
  have hci := hclean i hki hqi
  refine ⟨hclean a hka hqa, hclean b hkb hqb, ⟨i, ⟨hi1, hi2, hci, ?_⟩, ?_⟩⟩
  · intro h x y h1 h2
    refine ⟨h1, ?_⟩
    rw [hci.2.2.2]
    exact h2
  · rintro i' ⟨hi1', -, -, -⟩
    exact (cancel_epi d).mp (hi1'.trans hi1.symm)
