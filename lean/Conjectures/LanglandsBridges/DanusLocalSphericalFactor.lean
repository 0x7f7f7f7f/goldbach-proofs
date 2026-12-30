import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Basic.Complex.Basic

theorem Conjectures.LanglandsBridges.DanusLocalSphericalFactor : (by
  classical
  exact
    ∀ (A B V : Type) [Group A] [Group B] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (A × B) V) (v : V) (p : Module.End ℂ V),
      let L := fun x : V => Submodule.span ℂ (Set.range (fun a : A => ρ (a,1) x))
      let Y := Submodule.span ℂ (Set.range (fun b : B => ρ (1,b) v))
      v ≠ 0 → p v = v →
      (∀ x : V, x ≠ 0 → Submodule.span ℂ (Set.range (fun g => ρ g x)) = ⊤) →
      (∀ b : B, Commute p (ρ (1,b))) →
      (∀ a : A, ∃ c : ℂ, p (ρ (a,1) v) = c • v) →
      (∀ x, p x ∈ L x) →
      (∀ x ∈ L v, x ≠ 0 → L x = L v) ∧
      ∃ e : TensorProduct ℂ (↥(L v)) (↥Y) ≃ₗ[ℂ] V,
        ∀ (x : ↥(L v)) (y : ↥Y) (a : A) (b : B),
          x.val = ρ (a,1) v → y.val = ρ (1,b) v →
          e (TensorProduct.tmul ℂ x y) = ρ (a,b) v) := by
  classical
  intro A B V _ _ _ _ ρ v p
  dsimp only
  let L : V → Submodule ℂ V := fun x => Submodule.span ℂ (Set.range (fun a : A => ρ (a, 1) x))
  let Y : Submodule ℂ V := Submodule.span ℂ (Set.range (fun b : B => ρ (1, b) v))
  intro hv hpv hirr hcomm hcomp havg
  have hAB : ∀ (a : A) (b : B) (x : V), ρ (a, 1) (ρ (1, b) x) = ρ (a, b) x := by
    intro a b x
    rw [← mul_apply_eq_comp, ← map_mul]
    simp
  have hBA : ∀ (a : A) (b : B) (x : V), ρ (1, b) (ρ (a, 1) x) = ρ (a, b) x := by
    intro a b x
    rw [← mul_apply_eq_comp, ← map_mul]
    simp
  have hL_stab : ∀ (x : V) (a : A), ∀ u ∈ L x, ρ (a, 1) u ∈ L x := by
    intro x a u hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a', rfl⟩ := hw
      have heq : ρ (a, 1) (ρ (a', 1) x) = ρ (a * a', 1) x := by
        rw [← mul_apply_eq_comp, ← map_mul]
        simp
      rw [heq]
      exact Submodule.subset_span ⟨a * a', rfl⟩
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
  have hp_L : ∀ x ∈ L v, ∃ c : ℂ, p x = c • v := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      exact hcomp a
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨c1, h1⟩ := ih1
      obtain ⟨c2, h2⟩ := ih2
      exact ⟨c1 + c2, by rw [map_add, h1, h2, add_smul]⟩
    | smul r _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨r * c, by rw [map_smul, hc, smul_smul]⟩
  have hp_detect : ∀ x : V, x ≠ 0 → ∃ a : A, p (ρ (a, 1) x) ≠ 0 := by
    intro x hxne
    by_contra hall
    push Not at hall
    have htop : Submodule.span ℂ (Set.range (fun g => ρ g x)) ≤ LinearMap.ker p := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨a, b⟩, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hBA a b x]
      have hc := LinearMap.congr_fun (hcomm b).eq (ρ (a, 1) x)
      simp only [mul_apply_eq_comp] at hc
      rw [hc, hall a, map_zero]
    rw [hirr x hxne] at htop
    have hpv0 : p v = 0 := LinearMap.mem_ker.mp (htop Submodule.mem_top)
    exact hv (hpv.symm.trans hpv0)
  have hL_irr : ∀ x ∈ L v, x ≠ 0 → L x = L v := by
    intro x hx hxne
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact hL_stab v a x hx
    · obtain ⟨a, ha⟩ := hp_detect x hxne
      obtain ⟨c, hc⟩ := hp_L (ρ (a, 1) x) (hL_stab v a x hx)
      have hcne : c ≠ 0 := fun h0 => ha (by rw [hc, h0, zero_smul])
      have hcv : c • v ∈ L x := by
        rw [← hc]
        have h1 : p (ρ (a, 1) x) ∈ L (ρ (a, 1) x) := havg (ρ (a, 1) x)
        have hsub : L (ρ (a, 1) x) ≤ L x := by
          rw [Submodule.span_le]
          rintro _ ⟨a', rfl⟩
          have heq : ρ (a', 1) (ρ (a, 1) x) = ρ (a' * a, 1) x := by
            rw [← mul_apply_eq_comp, ← map_mul]
            simp
          dsimp only
          rw [heq]
          exact Submodule.subset_span ⟨a' * a, rfl⟩
        exact hsub h1
      have hvLx : v ∈ L x := by
        have hsm := Submodule.smul_mem (L x) c⁻¹ hcv
        rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at hsm
      rw [Submodule.span_le]
      rintro _ ⟨a', rfl⟩
      exact hL_stab x a' v hvLx
  -- Construct bilinear pairing (L v) →ₗ[ℂ] Y →ₗ[ℂ] V
  let evY : (B →₀ ℂ) →ₗ[ℂ] V :=
    Finsupp.linearCombination ℂ (fun b : B => ρ (1, b) v)
  have hevY_range : ∀ y : ↥Y, ∃ f : B →₀ ℂ, evY f = y.val := by
    intro y
    have hy : y.val ∈ Submodule.span ℂ (Set.range (fun b : B => ρ (1, b) v)) := y.property
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    obtain ⟨f, hf⟩ := hy
    exact ⟨f, by simpa [evY, Finsupp.linearCombination_apply] using hf⟩
  have hact_zero : ∀ (f : B →₀ ℂ), evY f = 0 → ∀ x ∈ L v,
      f.sum (fun b c => c • ρ (1, b) x) = 0 := by
    intro f hf x hx
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, rfl⟩ := hw
      have heq : f.sum (fun b c => c • ρ (1, b) (ρ (a, 1) v)) = ρ (a, 1) (evY f) := by
        simp only [evY, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
        apply Finset.sum_congr rfl
        intro b _
        rw [hBA, hAB]
      rw [heq, hf, map_zero]
    | zero => simp [Finsupp.sum]
    | add u1 u2 _ _ ih1 ih2 =>
      simp only [Finsupp.sum] at ih1 ih2 ⊢
      simp only [map_add, smul_add, Finset.sum_add_distrib, ih1, ih2, add_zero]
    | smul r u _ ih =>
      simp only [Finsupp.sum] at ih ⊢
      simp only [map_smul, smul_comm _ r, ← Finset.smul_sum, ih, smul_zero]
  have hact_well : ∀ (f1 f2 : B →₀ ℂ), evY f1 = evY f2 → ∀ x ∈ L v,
      f1.sum (fun b c => c • ρ (1, b) x) = f2.sum (fun b c => c • ρ (1, b) x) := by
    intro f1 f2 heq x hx
    have h0 : evY (f1 - f2) = 0 := by rw [map_sub, heq, sub_self]
    have hsub := hact_zero (f1 - f2) h0 x hx
    have hdiff : (f1 - f2).sum (fun b c => c • ρ (1, b) x) =
        f1.sum (fun b c => c • ρ (1, b) x) - f2.sum (fun b c => c • ρ (1, b) x) := by
      have hlin : ∀ g : B →₀ ℂ, g.sum (fun b c => c • ρ (1, b) x) =
          Finsupp.linearCombination ℂ (fun b : B => ρ (1, b) x) g := fun _ => rfl
      rw [hlin, hlin, hlin, map_sub]
    rw [hdiff, sub_eq_zero] at hsub
    exact hsub
  let repY (y : ↥Y) : B →₀ ℂ := (hevY_range y).choose
  have hrepY (y : ↥Y) : evY (repY y) = y.val := (hevY_range y).choose_spec
  let Bmap : (↥(L v)) →ₗ[ℂ] (↥Y) →ₗ[ℂ] V :=
    { toFun := fun x =>
        { toFun := fun y => (repY y).sum (fun b c => c • ρ (1, b) x.val)
          map_add' := fun y1 y2 => by
            have heq : evY (repY (y1 + y2)) = evY (repY y1 + repY y2) := by
              rw [hrepY, map_add, hrepY, hrepY]; rfl
            rw [hact_well _ _ heq x.val x.property]
            exact (Finsupp.linearCombination ℂ (fun b : B => ρ (1, b) x.val)).map_add _ _
          map_smul' := fun r y => by
            have heq : evY (repY (r • y)) = evY (r • repY y) := by
              rw [hrepY, map_smul, hrepY]; rfl
            change (repY (r • y)).sum (fun b c => c • ρ (1, b) x.val) =
              r • (repY y).sum (fun b c => c • ρ (1, b) x.val)
            rw [hact_well _ _ heq x.val x.property]
            exact (Finsupp.linearCombination ℂ (fun b : B => ρ (1, b) x.val)).map_smul r _ }
      map_add' := fun x1 x2 => by
        ext y
        change (repY y).sum (fun b c => c • ρ (1, b) (x1.val + x2.val)) =
          (repY y).sum (fun b c => c • ρ (1, b) x1.val) +
          (repY y).sum (fun b c => c • ρ (1, b) x2.val)
        simp only [Finsupp.sum, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext y
        change (repY y).sum (fun b c => c • ρ (1, b) (r • x.val)) =
          r • (repY y).sum (fun b c => c • ρ (1, b) x.val)
        simp only [Finsupp.sum, map_smul, smul_comm _ r, ← Finset.smul_sum] }
  have hBmap_single : ∀ (x : ↥(L v)) (y : ↥Y) (b : B), y.val = ρ (1, b) v →
      Bmap x y = ρ (1, b) x.val := by
    intro x y b hy
    have heq : evY (repY y) = evY (Finsupp.single b 1) := by
      rw [hrepY, hy]
      simp [evY]
    change (repY y).sum (fun b' c => c • ρ (1, b') x.val) = ρ (1, b) x.val
    rw [hact_well _ _ heq x.val x.property]
    simp
  have hBmap_eqA : ∀ (a : A) (x : ↥(L v)) (y : ↥Y),
      ρ (a, 1) (Bmap x y) = Bmap ⟨ρ (a, 1) x.val, hL_stab v a x.val x.property⟩ y := by
    intro a x y
    change ρ (a, 1) ((repY y).sum (fun b c => c • ρ (1, b) x.val)) =
      (repY y).sum (fun b c => c • ρ (1, b) (ρ (a, 1) x.val))
    simp only [Finsupp.sum, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro b _
    rw [hAB, hBA]
  have hBmap_p : ∀ (x : ↥(L v)) (c : ℂ), p x.val = c • v → ∀ (y : ↥Y),
      p (Bmap x y) = c • y.val := by
    intro x c hpx y
    change p ((repY y).sum (fun b d => d • ρ (1, b) x.val)) = c • y.val
    rw [← hrepY y]
    simp only [evY, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hc := LinearMap.congr_fun (hcomm b).eq x.val
    simp only [mul_apply_eq_comp] at hc
    rw [hc, hpx, map_smul, smul_comm]
  let eLin : TensorProduct ℂ (↥(L v)) (↥Y) →ₗ[ℂ] V := TensorProduct.lift Bmap
  have heLin_tmul : ∀ (x : ↥(L v)) (y : ↥Y) (a : A) (b : B),
      x.val = ρ (a, 1) v → y.val = ρ (1, b) v →
      eLin (TensorProduct.tmul ℂ x y) = ρ (a, b) v := by
    intro x y a b hx hy
    rw [TensorProduct.lift.tmul, hBmap_single x y b hy, hx, hBA]
  have heLin_surj : Function.Surjective eLin := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← hirr v hv, Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨TensorProduct.tmul ℂ ⟨ρ (a, 1) v, Submodule.subset_span ⟨a, rfl⟩⟩
      ⟨ρ (1, b) v, Submodule.subset_span ⟨b, rfl⟩⟩, ?_⟩
    exact heLin_tmul _ _ a b rfl rfl
  have heLin_inj : Function.Injective eLin := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    let bY := Module.Basis.ofVectorSpace ℂ (↥Y)
    have hdecomp : ∀ t : TensorProduct ℂ (↥(L v)) (↥Y),
        ∃ f : Module.Basis.ofVectorSpaceIndex ℂ (↥Y) →₀ ↥(L v),
          t = f.sum (fun i x => TensorProduct.tmul ℂ x (bY i)) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul x y =>
        refine ⟨(bY.repr y).mapRange (fun c => c • x) (zero_smul ℂ x), ?_⟩
        have hy : y = (bY.repr y).sum (fun i c => c • bY i) := by
          simpa [Finsupp.linearCombination_apply] using (bY.linearCombination_repr y).symm
        conv_lhs => rw [hy]
        rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
        rw [Finsupp.sum, Finsupp.sum, TensorProduct.tmul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [TensorProduct.smul_tmul]
      | add t1 t2 ih1 ih2 =>
        obtain ⟨f1, rfl⟩ := ih1
        obtain ⟨f2, rfl⟩ := ih2
        refine ⟨f1 + f2, ?_⟩
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => TensorProduct.add_tmul _ _ _)]
    obtain ⟨f, rfl⟩ := hdecomp z
    suffices hf0 : f = 0 by rw [hf0]; simp
    ext i
    by_contra hne
    have hvalne : (f i).val ≠ 0 := by simpa using hne
    have hfi_ne : f i ≠ 0 := fun h => hvalne (by rw [h]; rfl)
    obtain ⟨a, ha⟩ := hp_detect (f i).val hvalne
    have hzero : p (ρ (a, 1) (eLin (f.sum (fun j x => TensorProduct.tmul ℂ x (bY j))))) = 0 := by
      rw [hz, map_zero, map_zero]
    have hcoeff : ∀ j, ∃ c : ℂ, p (ρ (a, 1) (f j).val) = c • v := fun j =>
      hp_L (ρ (a, 1) (f j).val) (hL_stab v a (f j).val (f j).property)
    let c : Module.Basis.ofVectorSpaceIndex ℂ (↥Y) → ℂ := fun j => (hcoeff j).choose
    have hc : ∀ j, p (ρ (a, 1) (f j).val) = c j • v := fun j => (hcoeff j).choose_spec
    have hsum_val : (∑ j ∈ f.support, c j • bY j).val = 0 := by
      rw [Submodule.coe_sum]
      simp only [SetLike.val_smul]
      rw [← hzero, Finsupp.sum, map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [TensorProduct.lift.tmul, hBmap_eqA,
        hBmap_p ⟨ρ (a, 1) (f j).val, hL_stab v a (f j).val (f j).property⟩ (c j) (hc j)]
    have hsum0 : ∑ j ∈ f.support, c j • bY j = 0 := Subtype.ext hsum_val
    have hi : i ∈ f.support := Finsupp.mem_support_iff.mpr hfi_ne
    have hci0 : c i = 0 := linearIndependent_iff'.mp bY.linearIndependent f.support c hsum0 i hi
    exact ha (by rw [hc i, hci0, zero_smul])
  exact ⟨hL_irr, LinearEquiv.ofBijective eLin ⟨heLin_inj, heLin_surj⟩, heLin_tmul⟩
