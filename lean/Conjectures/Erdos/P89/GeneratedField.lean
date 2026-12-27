import Mathlib
import Conjectures.Erdos.P89.WideField

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- GeneratedField -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem stable_inverse (M : Submodule ℚ L₀) (x : L₀) (h : ∀ y ∈ M, x*y ∈ M) :
    ∀ y ∈ M, x⁻¹*y ∈ M := by
  by_cases hz : x = 0
  · simp [hz]
  let f : M →ₗ[ℚ] M := (LinearMap.mulLeft ℚ x).restrict h
  have hi : Function.Injective f := by
    intro z w he
    exact Subtype.ext (mul_left_cancel₀ hz (congrArg Subtype.val he))
  intro y hy
  obtain ⟨z,hz'⟩ := LinearMap.surjective_of_injective hi ⟨y,hy⟩
  have hh : x*z.val = y := congrArg Subtype.val hz'
  rw [← hh,inv_mul_cancel_left₀ hz]
  exact z.property

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def scalars (M : Submodule ℚ L₀) : Subfield L₀ :=
  { add_mem' {x y} hx hy := fun z hz => by rw [add_mul]; exact M.add_mem (hx z hz) (hy z hz)
    carrier := {x | ∀ y ∈ M, x*y ∈ M}
    mul_mem' {x y} hx hy := fun z hz => by rw [mul_assoc]; exact hx _ (hy z hz)
    neg_mem' {x} hx := fun z hz => by rw [neg_mul]; exact M.neg_mem (hx z hz)
    inv_mem' {x} hx := stable_inverse M x hx
    zero_mem' := by simp
    one_mem' := by simp }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem plateau {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : ℕ → Submodule K V) (h : ∀ n, S n ≤ S (n+1)) :
    ∃ n ≤ Module.finrank K V, S n = S (n+1) := by
  by_contra! hn
  have hh : ∀ n ≤ Module.finrank K V + 1, n ≤ Module.finrank K (S n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro ht
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (h n) (hn n (by omega)))))
  exact (Nat.lt_succ_self _).not_ge ((hh _ le_rfl).trans (Submodule.finrank_le _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def block (F : StableField) (U : Finset ℂ) (n : ℕ) : Submodule ℚ F.K :=
  Submodule.span ℚ {z : F.K | (z:ℂ) ∈ U^n}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem block_mono (F : StableField) (h₁ : 1 ∈ U) (h : n ≤ m) :
    block F U n ≤ block F U m :=
  Submodule.span_mono fun _ hz => pow_subset_pow (Subset.refl _) h₁ h hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem block_scalar (h : block F U n = block F U (n+1))
    {z : F.K} (hz : (z:ℂ) ∈ U) : z ∈ scalars (block F U n) := by
  change ∀ x ∈ block F U n, z*x ∈ block F U n
  have ht : block F U n ≤ (block F U (n+1)).comap (LinearMap.mulLeft ℚ z) := by
    apply Submodule.span_le.mpr
    intro y hy
    apply Submodule.subset_span
    change ↑z * (y:ℂ) ∈ U^(n+1)
    rw [pow_succ']
    exact mem_mul.mpr ⟨_,hz,_,hy,rfl⟩
  exact fun _ hy => h.symm ▸ (show z*_ ∈ block F U (n+1) from ht hy)
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Generates (F : StableField) (U : Finset ℂ) : Prop :=
  (∀ u ∈ U, u ∈ F.K) ∧ ∀ E : Subfield ℂ, (∀ u ∈ U, u ∈ E) → F.K ≤ E

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Generates.full (h : Generates F U) (h₁ : 1 ∈ U) : ⊤ ≤ block F U F.degree := by
  obtain ⟨n,hn,he⟩ := plateau (block F U) fun n => block_mono _ h₁ (Nat.le_succ n)
  have hs : F.K ≤ (scalars (block F U n)).map F.K.subtype := by
    apply h.2
    intro u hu
    exact Subfield.mem_map.mpr ⟨⟨_,h.1 _ hu⟩,block_scalar he hu,rfl⟩
  have hi : (1:F.K) ∈ block F U n := by
    apply Submodule.subset_span
    change (1:ℂ) ∈ U^n
    exact pow_subset_pow (Subset.refl _) h₁ (Nat.zero_le n) (by simp)
  intro x _
  obtain ⟨y,hy,hy'⟩ := Subfield.mem_map.mp (hs x.property)
  have hx : y = x := Subtype.ext hy'
  subst y
  have h₀ : x*1 ∈ block F U n := hy 1 hi
  rw [mul_one] at h₀
  exact block_mono _ h₁ hn h₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Generates.basis (h : Generates F U) (h₁ : 1 ∈ U) :
    ∃ B : Module.Basis (Fin F.degree) ℚ F.K, ∀ i, (B i:ℂ) ∈ U^F.degree := by
  let e := Module.Basis.ofSpan (h.full h₁)
  let := FiniteDimensional.fintypeBasisIndex e
  let t := Fintype.equivFinOfCardEq (show _ = F.degree from (Module.finrank_eq_card_basis e).symm)
  refine ⟨e.reindex t,fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset (h.full h₁) ⟨_,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem powers_limited (h : ∀ u ∈ U, Limited F u b) (hu : u ∈ U^n) :
    Limited F u (n*b) := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hu
    rw [hu,Nat.cast_zero,zero_mul]
    exact Limited.one
  | succ n ih =>
    rw [pow_succ] at hu
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hu
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih hv).mul (h _ hw)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Generates.frame (h : Generates F U) (h₁ : 1 ∈ U) (ht : ∀ u ∈ U, Limited F u a) :
    ∃ (B : Frame F (F.degree*a)) (m : Idx F → ℕ), ∀ i, 0 < m i ∧ (m i:ℝ) ≤ exp (F.degree*a) ∧
      ∃ u ∈ U^F.degree, inc F (B.v i) = (m i:ℂ)*u := by
  obtain ⟨B,hB⟩ := h.basis h₁
  choose m hm hm' hv using fun i => powers_limited ht (hB i)
  choose v hv he using fun i => (whole_box ..).mp (hv i)
  have hi (i) : IsUnit (m i:ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (hm _).ne')
  have hn (i) : (v i:F.K) = B.isUnitSMul hi i := by
    rw [Module.Basis.isUnitSMul,Module.Basis.unitsSMul_apply]
    apply Subtype.ext
    change inc F (v i) = ↑((m i:ℚ) • B i)
    rw [he,Algebra.smul_def]
    simp
  exact ⟨⟨v,B.isUnitSMul hi,hn,hv⟩,m,fun i => ⟨hm i,hm' i,_,hB i,he i⟩⟩
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem update_det_bound {D : Matrix ι ι ℂ} (h : ∀ i j, ‖D i j‖ ≤ H)
    (hH : 0 ≤ H) (ht : 0 < T) {x : ι → ℂ} (hx : ∀ i, ‖x i‖ ≤ T*H) (j : ι) :
    ‖(D.updateCol j x).det‖ ≤ T*((Fintype.card ι:ℝ)*H)^Fintype.card ι := by
  let b : ι → ℂ := fun i => x i / (T:ℂ)
  have he : x = (T:ℂ) • b := by
    funext i
    exact (mul_div_cancel₀ _ (by exact_mod_cast ht.ne' : (T:ℂ) ≠ 0)).symm
  rw [he,Matrix.det_updateCol_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_left _ ht.le
  refine Elim.det_bound _ ?_ hH
  intro i l
  rw [Matrix.updateCol_apply]
  split
  · unfold b
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_iff₀ ht,mul_comm]
    exact hx i
  · exact h _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem int_det_eq (D : Matrix ι ι ℤ) : (D.det:ℂ) = ((Int.castRingHom ℂ).mapMatrix D).det :=
  RingHom.map_det (Int.castRingHom ℂ) D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem int_det {D : Matrix ι ι ℤ} (h : ∀ i j, |(D i j:ℝ)| ≤ H) (hH : 0 ≤ H) :
    |(D.det:ℝ)| ≤ ((Fintype.card ι:ℝ)*H)^Fintype.card ι := by
  rw [← Complex.norm_intCast,int_det_eq]
  refine Elim.det_bound _ (fun i j => ?_) hH
  simpa using h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem int_det_update {D : Matrix ι ι ℤ} (h : ∀ i j, |(D i j:ℝ)| ≤ H)
    (hH : 0 ≤ H) (ht : 0 < T) {x : ι → ℤ} (hx : ∀ i, |(x i:ℝ)| ≤ T*H) (j : ι) :
    |((D.updateCol j x).det:ℝ)| ≤ T*((Fintype.card ι:ℝ)*H)^Fintype.card ι := by
  rw [← Complex.norm_intCast,int_det_eq]
  have he : (Int.castRingHom ℂ).mapMatrix (D.updateCol j x) =
      ((Int.castRingHom ℂ).mapMatrix D).updateCol j (fun i => (x i:ℂ)) := by
    ext i l
    by_cases hl : l = j <;> simp [Matrix.updateCol_apply,hl]
  rw [he]
  exact update_det_bound (fun i l => by simpa using h i l) hH ht
    (fun i => by simpa using hx i) j
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trace_cast (x : 𝓞 L₀) : (Algebra.trace ℤ (𝓞 L₀) x:ℚ) = Algebra.trace ℚ L₀ (x:L₀) :=
  (Algebra.trace_localization (Rₘ := ℚ) (Sₘ := L₀) ℤ ℤ⁰ x).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trace_bound {x : 𝓞 L₀} (hx : ∀ σ, ‖emb σ x‖ ≤ H) :
    |(Algebra.trace ℤ (𝓞 L₀) x:ℝ)| ≤ Module.finrank ℚ L₀ * H := by
  have he : (Algebra.trace ℤ (𝓞 L₀) x:ℂ) = ∑ σ : L₀ →ₐ[ℚ] ℂ, σ (x:L₀) := by
    rw [← trace_eq_sum_embeddings,← trace_cast]
    simp
  rw [← Complex.norm_intCast,he]
  refine (norm_sum_le _ _).trans ?_
  simpa [AlgHom.card] using (sum_le_sum (s := univ) (f := fun σ : L₀ →ₐ[ℚ] ℂ => ‖σ (x:L₀)‖)
    (g := fun _ => H) (fun σ _ => hx σ.toRingHom))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trace_mul {x y : 𝓞 L₀} (hx : x ∈ Lattice.box L₀ H) (hy : y ∈ Lattice.box L₀ T) :
    |(Algebra.trace ℤ (𝓞 L₀) (x*y):ℝ)| ≤ Module.finrank ℚ L₀ * (H*T) := by
  apply trace_bound
  intro σ
  rw [map_mul,norm_mul]
  exact mul_le_mul (mem_box.mp hx σ) (mem_box.mp hy σ) (norm_nonneg _)
    ((norm_nonneg _).trans (mem_box.mp hx σ))

namespace Frame
variable (B₀ : Frame F a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def mat := Algebra.traceMatrix ℤ B₀.v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mat_eq (i j : Idx F) : B₀.mat i j = Algebra.trace ℤ (𝓞 F.K) (B₀.v i * B₀.v j) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mat_rat : (Int.castRingHom ℚ).mapMatrix B₀.mat = Algebra.traceMatrix ℚ B₀.basis := by
  ext i j
  change ((B₀.mat i j):ℚ) = _
  rw [B₀.mat_eq,trace_cast,Algebra.traceMatrix_apply,Algebra.traceForm_apply,← B₀.agrees,← B₀.agrees]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mat_ne : B₀.mat.det ≠ 0 := by
  have ht := Algebra.discr_not_zero_of_basis ℚ B₀.basis
  rw [Algebra.discr,← B₀.mat_rat,← RingHom.map_det] at ht
  exact fun h => ht (by rw [h,map_zero])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem divides : NumberField.discr F.K ∣ B₀.mat.det := by
  let b := (RingOfIntegers.basis F.K).reindex (Fintype.equivOfCardEq
    (show _ = Fintype.card (Idx F) by
      rw [Fintype.card_fin]
      exact (Module.finrank_eq_card_basis (NumberField.integralBasis F.K)).symm))
  have he := Algebra.discr_of_matrix_vecMul b (b.toMatrix B₀.v)
  rw [b.toMatrix_map_vecMul,NumberField.discr_eq_discr] at he
  change _ ∣ Algebra.discr ℤ B₀.v
  rw [he]
  exact dvd_mul_left _ _

end Frame
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

namespace Frame
variable (B₀ : Frame F a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def dual (x : 𝓞 F.K) (i : Idx F) := Algebra.trace ℤ (𝓞 F.K) (B₀.v i * x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rep (x : 𝓞 F.K) (i : Idx F) : ℤ := (B₀.mat.updateCol i (B₀.dual x)).det

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem dual_eq (x : 𝓞 F.K) (j : Idx F) :
    (B₀.dual x j:ℚ) = ∑ i, B₀.basis.repr (x:F.K) i • Algebra.traceMatrix ℚ B₀.basis j i := by
  simp only [dual,trace_cast,Algebra.traceMatrix_apply,← map_smul,← map_sum,Module.Basis.sum_repr]
  rw [Algebra.traceForm_apply,← B₀.agrees]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rep_eq (x : 𝓞 F.K) (i : Idx F) :
    (B₀.rep x i:ℚ) = B₀.basis.repr (x:F.K) i * B₀.mat.det := by
  have ht (A : Matrix (Idx F) (Idx F) ℤ) :
      (A.det:ℚ) = ((Int.castRingHom ℚ).mapMatrix A).det := RingHom.map_det (Int.castRingHom ℚ) A
  have he : (Int.castRingHom ℚ).mapMatrix (B₀.mat.updateCol i (B₀.dual x)) =
      (Algebra.traceMatrix ℚ B₀.basis).updateCol i
        (fun j => ∑ l, B₀.basis.repr (x:F.K) l • Algebra.traceMatrix ℚ B₀.basis j l) := by
    rw [← B₀.mat_rat]
    change (B₀.mat.updateCol i (B₀.dual x)).map (Int.castRingHom ℚ) = _
    rw [Matrix.map_updateCol,B₀.mat_rat]
    congr 1
    · exact B₀.mat_rat
    exact funext (B₀.dual_eq x)
  rw [rep,ht,ht,he,B₀.mat_rat,Matrix.det_updateCol_sum,smul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem expansion (x : 𝓞 F.K) :
    (B₀.mat.det:ℂ) * inc F x = ∑ i, (B₀.rep x i:ℂ) * inc F (B₀.v i) := by
  have he : ((B₀.mat.det:ℚ) • (x:F.K)) =
      ∑ i, (B₀.rep x i:ℚ) • (B₀.v i:F.K) := by
    simp_rw [B₀.rep_eq,B₀.agrees,mul_comm _ (B₀.mat.det:ℚ),mul_smul,← Finset.smul_sum,
      Module.Basis.sum_repr]
  have hh := congrArg F.K.subtype he
  simp only [Algebra.smul_def,map_sum,map_mul,map_intCast] at hh
  simpa using! hh

end Frame
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def frameCost (F : StableField) (a : ℝ) := 2*F.degree*(F.degree+a)

namespace Frame
variable (B₀ : Frame F a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mat_bound (i j : Idx F) :
    |(B₀.mat i j:ℝ)| ≤ F.degree * (exp a * exp a) :=
  trace_mul (B₀.size i) (B₀.size j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem det_price (F : StableField) (a : ℝ) :
    ((Fintype.card (Idx F):ℝ)*(F.degree * (exp a * exp a))) ^ Fintype.card (Idx F)
      ≤ exp (frameCost F a) := by
  rw [Fintype.card_fin]
  have hc : Cap (F.degree:ℝ) F.degree := basic_cap (by positivity) le_rfl
  unfold frameCost
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem det_bound : |(B₀.mat.det:ℝ)| ≤ exp (frameCost F a) :=
  (int_det B₀.mat_bound (by positivity)).trans (det_price F a)

include B₀ in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem discr_abs : |(NumberField.discr F.K:ℝ)| ≤ exp (frameCost F a) := by
  apply le_trans _ B₀.det_bound
  rw [← Int.cast_abs,← Int.cast_abs]
  exact_mod_cast Int.le_of_dvd (abs_pos.mpr B₀.mat_ne) (by simpa [abs_dvd,dvd_abs] using B₀.divides)

include B₀ in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem discr_bound : log |(NumberField.discr F.K:ℝ)| ≤ frameCost F a := by
  have hn := NumberField.discr_ne_zero F.K
  simpa using log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hn)) B₀.discr_abs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rep_bound (ha : 0 ≤ a) (hH : 0 < H) {x : 𝓞 F.K}
    (hx : x ∈ Lattice.box F.K H) (j : Idx F) :
    |(B₀.rep x j:ℝ)| ≤ H * exp (frameCost F a) := by
  have hv (i) : |(B₀.dual x i:ℝ)| ≤ H * (F.degree * (exp a * exp a)) := by
    apply (trace_mul (B₀.size i) hx).trans
    change F.degree * (exp a * H) ≤ _
    rw [mul_comm (exp a) H,← mul_assoc,mul_comm (F.degree:ℝ) H,mul_assoc]
    gcongr
    exact le_mul_of_one_le_right (exp_pos _).le (one_le_exp_iff.mpr ha)
  exact (int_det_update B₀.mat_bound (by positivity) hH hv j).trans
    (mul_le_mul_of_nonneg_left (det_price F a) hH.le)
end Frame
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem degree_le (h : G.K ≤ F.K) : G.degree ≤ F.degree := by
  let f : G.K →ₗ[ℚ] F.K := (Subfield.inclusion h).toRatAlgHom.toLinearMap
  have hi : Function.Injective f := (Subfield.inclusion h).injective
  exact LinearMap.finrank_le_finrank_of_injective hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem generate (hh : ∀ u ∈ U, u ∈ F.K) (h : ∀ u ∈ U, ‖u‖ = 1) :
    ∃ G : StableField, G.K ≤ F.K ∧ G.degree ≤ F.degree ∧ Generates G U := by
  let E := Subfield.closure (U : Set ℂ)
  have hs : E ≤ F.K := Subfield.closure_le.mpr fun _ hu => hh _ hu
  let f : E →ₗ[ℚ] F.K := (Subfield.inclusion hs).toRatAlgHom.toLinearMap
  have hi : Function.Injective f := (Subfield.inclusion hs).injective
  let : FiniteDimensional ℚ E := FiniteDimensional.of_injective f hi
  let : NumberField E := {}
  let G : StableField := ⟨E,stable_of_unit h⟩
  exact ⟨G,hs,degree_le (G:=G) hs,fun _ hu => Subfield.subset_closure hu,
    fun _ ht => Subfield.closure_le.mpr fun _ hu => ht _ hu⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cap_down (h : G.K ≤ F.K) (hx : x ∈ G.K) (hc : Capped F x H) : Capped G x H := by
  let : Algebra G.K F.K := (Subfield.inclusion h).toAlgebra
  let : Algebra.IsAlgebraic G.K F.K := Algebra.IsAlgebraic.tower_top (K := ℚ) G.K
  refine ⟨⟨x,hx⟩,rfl,fun σ => ?_⟩
  obtain ⟨τ,hτ⟩ := extend_to_complex (L := F.K) σ
  rw [← hτ]
  exact hc.bound (h hx) τ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem limited_down (h : G.K ≤ F.K) (hx : x ∈ G.K) (hc : Limited F x a) : Limited G x a := by
  obtain ⟨m,hm,hb,hi,ht⟩ := hc
  exact ⟨m,hm,hb,hi,cap_down h (G.K.mul_mem (by simp) hx) ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cap_up (h : G.K ≤ F.K) (hc : Capped G x H) : Capped F x H := by
  obtain ⟨z,rfl,hz⟩ := hc
  exact ⟨Subfield.inclusion h z,rfl,fun σ => hz (σ.comp (Subfield.inclusion h))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem whole_limited (h : Whole F x (exp a)) (ha : 0 ≤ a) : Limited F x a :=
  ⟨1,one_pos,by simpa using one_le_exp_iff.mpr ha,by simpa⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prepared_discr (p : Prepared P F Y) :
    log |(NumberField.discr F.K:ℝ)| ≤ frameCost F (F.degree*exp Y) := by
  have hh : ∀ x ∈ insert 1 P, Limited F x (exp Y) := by
    intro x hx
    obtain rfl|hx := mem_insert.mp hx
    · exact Limited.one.mono (exp_pos _).le
    exact whole_limited (p.whole _ hx) (exp_pos _).le
  have hg : Generates F (insert 1 P) := by
    refine ⟨fun _ hx => (hh _ hx).mem,fun E he => p.minimal E ⟨1,0,one_ne_zero,fun x hx => ?_⟩⟩
    simpa using he x (mem_insert_of_mem hx)
  obtain ⟨B,_,_⟩ := hg.frame (mem_insert_self ..) hh
  exact B.discr_bound
end Erdos89.Rotation

end
end


/- ValueCount -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Hit (P : Finset ℂ) (u : ℂ) (a : ℝ) :=
  ∃ v : ℂ, ∃ V ⊆ P, V ⊆ copy P u v ∧ (P.card:ℝ) ≤ exp a * V.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Close (P : Finset ℂ) (u : ℂ) (a : ℝ) := ((u • P-P).card:ℝ) ≤ exp a * P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem copy_sub (h : V ⊆ copy P u v) : (u • P - V).card ≤ (P-P).card := by
  apply le_trans _ (card_image_le (s := P-P) (f := fun x => u*x-v))
  apply card_le_card
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  obtain ⟨p,hp,rfl⟩ := mem_smul_finset.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp (h hb)
  exact mem_image.mpr ⟨_,mem_sub.mpr ⟨_,hp,_,hq,rfl⟩,by simp only [smul_eq_mul]; ring⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Hit.close (h : Hit P u a) (hp : Additive.Small P k) : Close P u (a + 2*k) := by
  obtain ⟨v,V,hv,ht,he⟩ := h
  have hn : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hp.nonempty
  have hb := (ruzsa_triangle_inequality_sub_sub_sub (u • P) V P).trans
    (Nat.mul_le_mul (copy_sub ht) (card_le_card (sub_subset_sub (Subset.refl _) hv)))
  have hl : ((u • P-P).card:ℝ) * V.card ≤ ((P-P).card:ℝ)^2 := by rw [sq]; exact_mod_cast hb
  apply le_of_mul_le_mul_right _ hn
  calc
    _ ≤ ((u • P-P).card:ℝ) * (exp a*V.card) := by gcongr
    _ = exp a * (((u • P-P).card:ℝ) * V.card) := by ring
    _ ≤ exp a * (exp k * P.card)^2 :=
      mul_le_mul_of_nonneg_left (hl.trans (pow_le_pow_left₀ (by positivity) hp.diff _)) (exp_pos _).le
    _ = _ := by rw [exp_add,two_mul,exp_add]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sub_swap (P Q : Finset ℂ) : (P-Q).card = (Q-P).card := by
  have h : P-Q = (Q-P).image Neg.neg := by
    ext x
    simp only [Finset.mem_sub,Finset.mem_image]
    constructor
    · rintro ⟨p,hp,q,hq,rfl⟩
      exact ⟨_,⟨_,hq,_,hp,rfl⟩,by ring⟩
    · rintro ⟨_,⟨q,hq,p,hp,rfl⟩,rfl⟩
      exact ⟨_,hp,_,hq,by ring⟩
  rw [h,card_image_of_injective _ neg_injective]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Close.mul (h : Close P u a) (h' : Close P v b) (hn : 0 < P.card) (hu : u ≠ 0) :
    Close P (u*v) (a+b) := by
  have h₀ : ((u*v) • P-u • P).card ≤ (v • P-P).card := by
    refine le_trans (b := (u • (v • P-P)).card) (card_le_card ?_) card_smul_finset_le
    intro x hx
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_smul_finset.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_smul_finset.mp hq
    exact mem_smul_finset.mpr ⟨_,mem_sub.mpr ⟨_,mem_smul_finset.mpr ⟨_,hz,rfl⟩,_,hy,rfl⟩,
      by simp only [smul_eq_mul]; ring⟩
  have hh := ruzsa_triangle_inequality_sub_sub_sub ((u*v) • P) (u • P) P
  rw [card_smul_finset₀ hu P,sub_swap P] at hh
  have ht := (Nat.cast_le (α := ℝ)).mpr (hh.trans (Nat.mul_le_mul_right _ h₀))
  rw [Nat.cast_mul,Nat.cast_mul] at ht
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  refine ht.trans ((mul_le_mul h' h (by positivity) (by positivity)).trans_eq ?_)
  rw [exp_add]
  ring
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Close.symm (h : Close P u a) :
    ((P-u • P).card:ℝ) ≤ exp a * P.card := by rw [sub_swap];exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Close.pair (h : Close P u a) (h' : Close P v b) (hn : 0 < P.card) :
    ((u • P-v • P).card:ℝ) ≤ exp (a+b) * P.card := by
  have ht := (Nat.cast_le (α := ℝ)).mpr (ruzsa_triangle_inequality_sub_sub_sub
    (u • P) P (v • P))
  rw [Nat.cast_mul,Nat.cast_mul] at ht
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  refine ht.trans ((mul_le_mul h h' (by positivity) (by positivity)).trans_eq ?_)
  rw [exp_add]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Hit.unit (P : Finset ℂ) (ha : 0 ≤ a) : Hit P 1 a := by
  refine ⟨0,P,Subset.refl _,?_,le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr ha)⟩
  intro x hx
  exact mem_image.mpr ⟨x,hx,by simp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem close_word (hp : Additive.Small P k)
    (hs : ∀ u ∈ U, u ≠ 0 ∧ Hit P u a) (hu : u ∈ U^n) :
    u ≠ 0 ∧ Close P u (k + n * (a+2*k)) := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero,Finset.mem_one] at hu
    rw [hu]
    exact ⟨one_ne_zero,by simpa [Close] using hp.diff⟩
  | succ n ih =>
    rw [pow_succ'] at hu
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hu
    obtain ⟨h₁,h₂⟩ := ih hw
    obtain ⟨hv',ht⟩ := hs v hv
    refine ⟨mul_ne_zero hv' h₁,?_⟩
    rw [Nat.cast_succ,show (k:ℝ) + (n+1)*(a+2*k) = (a+2*k)+(k+n*(a+2*k)) by ring]
    exact (ht.close hp).mul h₂ (card_pos.mpr hp.nonempty) hv'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cloud (P U : Finset ℂ) := U.biUnion fun u => u • P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cloud_sub (hu : u ∈ U) : u • P ⊆ cloud P U :=
  subset_biUnion_of_mem (fun u => u • P) hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cloud_diff (hc : ∀ u ∈ U, Close P u a) (hn : 0 < P.card) :
    ((cloud P U - cloud P U).card:ℝ) ≤ (U.card:ℝ)^2 * (exp (a+a)*P.card) := by
  let f := fun t : ℂ × ℂ => t.1 • P - t.2 • P
  have ht : cloud P U - cloud P U ⊆ (U ×ˢ U).biUnion f := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,mem_sub.mpr ⟨_,hx,_,hy,rfl⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card ht).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  have hh : ∑ t ∈ U ×ˢ U, ((f t).card:ℝ) ≤ ∑ _ ∈ U ×ˢ U, exp (a+a)*P.card :=
    sum_le_sum fun _ ht => (hc _ (mem_product.mp ht).1).pair (hc _ (mem_product.mp ht).2) hn
  simpa [sq] using hh
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cloud_le (h : (U.card:ℝ) ≤ exp d) : ((cloud P U).card:ℝ) ≤ exp d * P.card := by
  have hh := card_biUnion_le_card_mul U (fun u => u • P) P.card fun _ _ => card_smul_finset_le
  rw [cloud]
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; gcongr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cloud_small (h : (U.card:ℝ) ≤ exp d) (h₁ : 1 ∈ U) (hn : 0 < P.card)
    (hc : ∀ u ∈ U, Close P u a) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    Additive.Small (cloud P U) ⌈2*(a+d)+1⌉₊ := by
  have ht : P ⊆ cloud P U := by simpa using (cloud_sub (P := P) h₁)
  refine ⟨Nat.ceil_pos.mpr (by positivity),(card_pos.mp hn).mono ht,(cloud_diff hc hn).trans ?_⟩
  calc
    _ ≤ (exp d)^2 * (exp (a+a)*P.card) := by gcongr
    _ = exp (2*(a+d)) * P.card := by rw [sq,← exp_add,← mul_assoc,← exp_add]; congr 2;ring
    _ ≤ _ := mul_le_mul (exp_le_exp.mpr ((le_add_of_nonneg_right zero_le_one).trans
      (Nat.le_ceil _))) (Nat.cast_le.mpr (card_le_card ht)) (by positivity) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum_mem_smul {α : Type} (A : Finset α) {f : α → ℂ}
    (h : ∀ x ∈ A, f x ∈ P) : ∑ x ∈ A, f x ∈ A.card • P := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,succ_nsmul,add_comm _ P]
    exact mem_add.mpr ⟨_,h _ (mem_insert_self ..),_,ih (fun _ hz => h _ (mem_insert_of_mem hz)),rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mul_region (hu : u ∈ U) (hp : x ∈ region P j) : u*x ∈ region (cloud P U) j := by
  have ht : ∀ j : ℕ, ∀ x ∈ j • P, u*x ∈ j • cloud P U := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y hy
      rw [succ_nsmul] at hy ⊢
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
      exact mem_add.mpr ⟨_,ih _ ha,_,cloud_sub hu (mem_smul_finset.mpr ⟨_,hb,rfl⟩),
        by rw [mul_add];rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hp
  exact mem_sub.mpr ⟨_,ht _ _ ha,_,ht _ _ hb,(mul_sub ..).symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum_region {f : ι → ℂ} (h : ∀ i, f i ∈ region P j) :
    ∑ i, f i ∈ region P (Fintype.card ι * j) := by
  rw [region_eq,mul_smul,← card_univ]
  exact sum_mem_smul _ (fun i _ => (region_eq _ _) ▸ h i)
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def unionPrice (r k : ℕ) (a : ℝ) := k + r*(a+2*k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def wordPrice (r k : ℕ) (a : ℝ) := 8*r * (2*(unionPrice r k a+r+1)+2) + (r+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def wordSet (P : Finset ℂ) (w : ι → ℂ) :=
  region (cloud P (insert 1 (univ.image w))) (Fintype.card ι*4)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem word_count_aux (hp : Additive.Small P k) (ha : 0 ≤ a)
    (h₁ : 1 ∈ U) (ht : (U.card:ℝ) ≤ exp (r+1))
    (hc : ∀ u ∈ U, Close P u (unionPrice r k a)) :
    ((region (cloud P U) (r*4)).card:ℝ) ≤ exp (wordPrice r k a)*P.card := by
  have hz : 0 ≤ unionPrice r k a := by unfold unionPrice; positivity
  have hh := cloud_small ht h₁ (card_pos.mpr hp.nonempty) hc hz (by positivity)
  have he := Nat.ceil_lt_add_one
    (show 0 ≤ 2*(unionPrice r k a+(r+1))+1 by positivity)
  refine (hh.growth (r*4) (r*4)).trans ?_
  refine (mul_le_mul_of_nonneg_left (cloud_le ht) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
  unfold wordPrice
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg r)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem word_count (hp : Additive.Small P k) (ha : 0 ≤ a)
    (hs : ∀ u ∈ U, u ≠ 0 ∧ Hit P u a) {w : ι → ℂ} (hw : ∀ i, w i ∈ U^Fintype.card ι) :
    ((wordSet P w).card:ℝ) ≤ exp (wordPrice (Fintype.card ι) k a)*P.card := by
  apply word_count_aux hp ha (mem_insert_self ..)
  · have ht := (card_insert_le 1 (univ.image w)).trans (Nat.add_le_add_right card_image_le 1)
    rw [card_univ] at ht
    exact (Nat.cast_le.mpr ht).trans (by push_cast; linarith [add_one_le_exp (Fintype.card ι+1)])
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · unfold Close
    rw [one_smul]
    apply hp.diff.trans
    unfold unionPrice
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))) (by positivity)
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (close_word hp hs (hw i)).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem word_sum (p : Chart P ι) (w : κ → ℂ) (f : κ → ι → ℤ)
    (h : ∀ i, f i ∈ sides p.M) :
    ∑ i, w i * form p.β (f i) ∈ wordSet P w := by
  apply sum_region
  intro i
  apply mul_region (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  apply p.inside
  rw [← p.proper.image]
  exact mem_image_of_mem _ (h i)
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def breadth (a : ℝ) := ⌈exp a + 1⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem split_integer (hm : 0 < m) {z : ℤ} (hz : |(z:ℝ)| ≤ exp a * m) :
    ∃ q ∈ interval (breadth a), ∃ y ∈ interval m, q*m+y = z := by
  let q := z / (m:ℤ)
  let y := z % (m:ℤ)
  have hl : 0 ≤ y := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  have hu : y < m := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
  have he : q*m+y = z := Int.ediv_mul_add_emod ..
  refine ⟨q,mem_Icc.mpr ?_,y,mem_Icc.mpr ⟨by omega,hu.le⟩,he⟩
  have ht : (q:ℝ)*m+y = z := by exact_mod_cast he
  have hm' : (0:ℝ) < m := by positivity
  have hr := mul_le_mul_of_nonneg_right (show exp a + 1 ≤ (breadth a:ℝ) from Nat.le_ceil _) hm'.le
  have hl' : (0:ℝ) ≤ y := by exact_mod_cast hl
  have hu' : (y:ℝ) < m := by exact_mod_cast hu
  have hh := abs_le.mp hz
  have hk : -(breadth a:ℝ) ≤ q ∧ (q:ℝ) ≤ breadth a :=
    ⟨le_of_mul_le_mul_right (by linarith) hm',le_of_mul_le_mul_right (by linarith) hm'⟩
  exact_mod_cast hk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def offset (p : Chart P ι) (w : κ → ℂ) (q : κ × ι → ℤ) :=
  ∑ i, w i * form p.β (fun j => q (i,j)*p.M j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def larger (p : Chart P ι) (w : κ → ℂ) (a : ℝ) :=
  (sides (fun _ => breadth a)).image (offset p w) + wordSet P w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem larger_mem (p : Chart P ι) (w : κ → ℂ) (f : κ → ι → ℤ)
    (h : ∀ i j, |(f i j:ℝ)| ≤ exp a * p.M j) :
    ∑ i, w i * form p.β (f i) ∈ larger p w a := by
  choose q hq y hy he using fun i j => split_integer (p.proper.positive j) (h i j)
  let q' : κ × ι → ℤ := fun t => q t.1 t.2
  have hq' : q' ∈ sides (fun _ => breadth a) := Fintype.mem_piFinset.mpr fun t => hq _ _
  have hy' : ∀ i, y i ∈ sides p.M := fun _ => Fintype.mem_piFinset.mpr fun _ => hy _ _
  refine mem_add.mpr ⟨_,mem_image_of_mem _ hq',_,word_sum p w y hy',?_⟩
  rw [offset,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_add,← form_add]
  exact congrArg (fun l => w i * form p.β l) (funext (he i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem breadth_le (ha : 0 ≤ a) : 2*(breadth a:ℝ)+1 ≤ exp (a+3) := by
  have hn := Nat.ceil_lt_add_one (show 0 ≤ exp a + 1 by positivity)
  rw [show a+3 = a+1+1+1 by ring,exp_add,exp_add,exp_add]
  have ht (x : ℝ) (hx : 0 ≤ x) : 2*x ≤ x*exp 1 :=
    by nlinarith [add_one_le_exp 1]
  unfold breadth
  linarith [ht (exp a) (by positivity),ht (exp a * exp 1) (by positivity),
    ht (exp a * exp 1 * exp 1) (by positivity),one_le_exp_iff.mpr ha]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem larger_bound (p : Chart P ι) (w : κ → ℂ) (ha : 0 ≤ a) :
    ((larger p w a).card:ℝ) ≤ exp (Fintype.card κ * (Fintype.card ι:ℝ) * (a+3)) *
      (wordSet P w).card := by
  refine (Nat.cast_le.mpr (card_add_le.trans (Nat.mul_le_mul_right _ card_image_le))).trans ?_
  rw [Nat.cast_mul,card_sides,prod_const,card_univ,Fintype.card_prod,Nat.cast_pow]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (breadth_le ha) _).trans_eq ?_
  rw [← exp_nat_mul,Nat.cast_mul]
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def lin (F : StableField) (β : ι → ℂ) : (ι → F.K) →ₗ[F.K] ℂ where
  toFun x := ∑ i, (x i:ℂ) * β i
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' c x := by
    simp [Algebra.smul_def,mul_sum,mul_assoc]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cast (F : StableField) (x : ι → 𝓞 F.K) : ι → F.K := fun i => x i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def value (F : StableField) (β : ι → ℂ) (x : ι → 𝓞 F.K) := lin F β (cast F x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sized (F : StableField) (M : ι → ℕ) (a : ℝ) :=
  Fintype.piFinset fun i => Lattice.box F.K (exp a*M i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def values (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a : ℝ) :=
  (sized F M a).image (value F β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem value_eq (F : StableField) (β : ι → ℂ) (x : ι → 𝓞 F.K) :
    value F β x = ∑ i, inc F (x i)*β i := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mem_sized {x : ι → 𝓞 F.K} :
    x ∈ sized F M a ↔ ∀ i σ, ‖emb σ (x i)‖ ≤ exp a * M i := by
  simp [sized,mem_box]

namespace Frame
variable (B₀ : Frame F a) {w : Idx F → ℂ} {L : Idx F → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def entry (L : Idx F → ℕ) (x : ι → 𝓞 F.K) (j : Idx F) (i : ι) :=
  (L j:ℤ) * B₀.rep (x i) j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem form_expansion (hw : ∀ i, inc F (B₀.v i) = (L i:ℂ)*w i) (β : ι → ℂ)
    (x : ι → 𝓞 F.K) :
    (B₀.mat.det:ℂ)*value F β x = ∑ i, w i * form β (B₀.entry L x i) := by
  rw [value_eq,mul_sum]
  simp only [form,mul_sum]
  rw [sum_comm (f := fun j i => w j * ((B₀.entry L x j i:ℂ)*β i))]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,B₀.expansion,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [hw,entry,Int.cast_mul,Int.cast_natCast]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem entry_bound (ha : 0 ≤ a) (hl : ∀ i, (L i:ℝ) ≤ exp a) (hm : ∀ i, 0 < M i)
    {x : ι → 𝓞 F.K} (hx : x ∈ sized F M b) (j : Idx F) (i : ι) :
    |(B₀.entry L x j i:ℝ)| ≤ exp (a+b+frameCost F a) * M i := by
  rw [entry,Int.cast_mul,abs_mul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  have he := B₀.rep_bound ha (by have := hm i; positivity)
    (Fintype.mem_piFinset.mp hx i) j
  refine (mul_le_mul (hl j) he (by positivity) (by positivity)).trans_eq ?_
  rw [exp_add,exp_add]; ring

end Frame
end Erdos89.Rotation

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}

open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def enlargement (F : StableField) (a t : ℝ) := a+t+frameCost F a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Frame.value_count (p : Chart P ι) (B₀ : Frame F a)
    {w : Idx F → ℂ} {L : Idx F → ℕ} (hw : ∀ i, inc F (B₀.v i) = (L i:ℂ)*w i)
    (ha : 0 ≤ a) (hl : ∀ i, (L i:ℝ) ≤ exp a) (t : ℝ) :
    (values F p.β p.M t).card ≤ (larger p w (enlargement F a t)).card := by
  have hd : (B₀.mat.det:ℂ) ≠ 0 := Int.cast_ne_zero.mpr B₀.mat_ne
  refine card_le_card_of_injOn (fun x => (B₀.mat.det:ℂ)*x) ?_
    (fun _ _ _ _ he => mul_left_cancel₀ hd he)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  change (B₀.mat.det:ℂ)*value F p.β x ∈ _
  rw [B₀.form_expansion hw]
  exact larger_mem _ _ _ (B₀.entry_bound ha hl p.proper.positive hx)

structure Source (P U : Finset ℂ) (F : StableField) (a b : ℝ) : Prop where
  generates : Generates F U
  unit : 1 ∈ U
  nonzero : ∀ u ∈ U, u ≠ 0
  height : ∀ u ∈ U, Limited F u a
  hit : ∀ u ∈ U, Hit P u b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def volumePrice (F : StableField) (r k : ℕ) (a b t : ℝ) :=
  F.degree * (r:ℝ) * (enlargement F (F.degree*a) t + 3) + wordPrice F.degree k b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Source.value_count (h : Source P U F a b) (p : Chart P ι) (hp : Additive.Small P k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ T) :
    ((values F p.β p.M T).card:ℝ) ≤ exp (volumePrice F (Fintype.card ι) k a b T)*P.card := by
  obtain ⟨B,m,hm⟩ := h.generates.frame h.unit h.height
  choose w hw he using fun i => (hm i).2.2
  have hv := B.value_count p he (by positivity) (fun i => (hm i).2.1) T
  have hn : 0 ≤ enlargement F (F.degree*a) T := by unfold enlargement frameCost; positivity
  have hl := (Nat.cast_le.mpr hv).trans (larger_bound p w hn)
  have hw' : ∀ i, w i ∈ U^Fintype.card (Idx F) := by rwa [Fintype.card_fin]
  have hs := word_count hp hb (fun u hu => ⟨h.nonzero u hu,h.hit u hu⟩) hw'
  refine hl.trans ((mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← exp_add,Fintype.card_fin]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Source.discr (h : Source P U F a b) :
    log |(NumberField.discr F.K:ℝ)| ≤ frameCost F (F.degree*a) := by
  obtain ⟨B,_,_⟩ := h.generates.frame h.unit h.height
  exact B.discr_bound
end Erdos89.Rotation

end
end
