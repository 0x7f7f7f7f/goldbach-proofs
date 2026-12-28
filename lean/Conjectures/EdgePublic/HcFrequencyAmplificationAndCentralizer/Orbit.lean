import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Ampl

private theorem span_lc {X : Type*} [NormedAddCommGroup X] {g : X → ℂ}
    (hg : g ∈ Submodule.span ℂ {f:X→ℂ | (∀ x,∃ S:Set X,IsOpen S∧x∈S∧∀ y∈S,f y=f x)∧IsCompact (tsupport f)}) :
    IsLocallyConstant g ∧ HasCompactSupport g := by
  induction hg using Submodule.span_induction with
  | mem f hf => exact ⟨(IsLocallyConstant.iff_exists_open f).2 hf.1, hf.2⟩
  | zero => exact ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  | add f g _ _ hf hg => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | smul a f _ hf =>
    exact ⟨hf.1.comp (fun z => a • z), HasCompactSupport.smul_left (f := fun _ => a) hf.2⟩

theorem normed {X:Type*} [NormedAddCommGroup X] :
  let DX:=Submodule.span ℂ {f:X→ℂ | (∀ x,∃ S:Set X,IsOpen S∧x∈S∧∀ y∈S,f y=f x)∧IsCompact (tsupport f)}
  (∀ f:DX,Continuous f.val) ∧
  ∀ (S:Set X) (W:DX →ₗ[ℂ] ℂ) (f:DX), tsupport f.val ⊆ S → W f ≠ 0 →
     ∃ h:DX, tsupport h.val ⊆ S ∧ (∀ x, ‖h.val x‖ ≤ 1) ∧ W h ≠ 0 := by
  intro DX
  refine ⟨fun f => (span_lc f.property).1.continuous, ?_⟩
  intro S W f hf hw
  obtain ⟨hl, hc⟩ := span_lc f.property
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuous hl.continuous
  let B := max 1 R
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(B : ℂ)⁻¹ • f, (tsupport_smul_subset_right (fun _ => (B : ℂ)⁻¹) f.val).trans hf, ?_, ?_⟩
  · intro x
    change ‖(B : ℂ)⁻¹ • f.val x‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb,
      inv_mul_le_iff₀ hb, mul_one]
    exact (hR x).trans (le_max_right _ _)
  · rw [map_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')) hw

theorem orbit {K X:Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [NormedAddCommGroup X] [LocallyCompactSpace X]
    [MulAction K X] [ContinuousSMul K X] :
  let DX:=Submodule.span ℂ {f:X→ℂ | (∀ x,∃ S:Set X,IsOpen S∧x∈S∧∀ y∈S,f y=f x)∧IsCompact (tsupport f)}
  ∀ (C:Set X),IsCompact C → (∀ (k:K) (x:X),k • x∈C ↔ x∈C) →
  ∀ f:DX,tsupport f.val ⊆ C →
  ∃ h:K→DX, IsLocallyConstant h ∧ ∀ k x,(h k).val x=f.val (k⁻¹ • x) := by
  intro DX C hc hi f hf
  have hl := (span_lc f.property).1
  let F : K → X → ℂ := fun k x => f.val (k⁻¹ • x)
  have outside (k : K) (x : X) (hx : x ∉ C) : F k x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := f.val) (x := k⁻¹ • x) (fun h => hx ((hi k⁻¹ x).mp (hf h)))
  have mem (k : K) : F k ∈ DX := by
    apply Submodule.subset_span
    constructor
    · apply (IsLocallyConstant.iff_exists_open (F k)).mp
      exact hl.comp_continuous (continuous_const.smul continuous_id)
    · apply hc.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ hc.isClosed
      intro x hx
      exact by_contra fun hn => hx (outside k x hn)
  let H : K → DX := fun k => ⟨F k, mem k⟩
  refine ⟨H, (IsLocallyConstant.iff_exists_open H).mpr ?_, fun _ _ => rfl⟩
  intro k
  have h₁ : IsLocallyConstant (fun p : K × X => F p.1 p.2) :=
    hl.comp_continuous (continuous_fst.inv.smul continuous_snd)
  have h₂ : IsLocallyConstant (fun p : K × X => F k p.2) :=
    hl.comp_continuous (continuous_const.smul continuous_snd)
  have ho : IsOpen {p : K × X | F p.1 p.2 - F k p.2 = 0} :=
    (h₁.comp₂ h₂ (fun a b => a - b)).isOpen_fiber 0
  have hin : ({k} : Set K) ×ˢ C ⊆ {p : K × X | F p.1 p.2 - F k p.2 = 0} := by
    rintro ⟨l,x⟩ ⟨(rfl : l = k), _⟩
    exact sub_self _
  obtain ⟨U, V, hu, _, hku, hcv, hrect⟩ :=
    generalized_tube_lemma isCompact_singleton hc ho hin
  refine ⟨U, hu, hku rfl, ?_⟩
  intro l hll
  apply Subtype.ext
  funext x
  change F l x = F k x
  by_cases hx : x ∈ C
  · exact sub_eq_zero.mp (hrect (show (l,x) ∈ U ×ˢ V from ⟨hll, hcv hx⟩))
  · rw [outside l x hx, outside k x hx]

end Ampl
