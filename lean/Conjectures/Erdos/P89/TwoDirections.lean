import Mathlib
import Conjectures.Erdos.P89.RayBox

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- TwoDirections -/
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

structure Detector (F : StableField) (β : ι → ℂ) (M : ι → ℕ) (a Z : ℝ) where
  f : (ι → F.K) →ₗ[F.K] F.K
  kill : space F β M a ≤ LinearMap.ker f
  sees : ∃ i, i ∉ short M Z ∧ f (single F i) ≠ 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem single_not (F : StableField) {o : ι} (hn : β o ≠ 0) :
    single F o ∉ space F β M a := by
  intro h
  apply hn
  have he := LinearMap.mem_ker.mp (space_le _ _ _ _ h)
  simpa [lin,single,Pi.single_apply,apply_ite,ite_mul] using he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem separate {o : ι} (ho : o ∉ short M Z) (hn : β o ≠ 0)
    (hr : ¬Ray F β M a Z o) (w : ι → F.K) :
    ∃ D : Detector F β M a Z, D.f w = 0 := by
  let S := space F β M a
  let T := S ⊔ Submodule.span F.K {w}
  have hex : ∃ i, i ∉ short M Z ∧ single F i ∉ T := by
    by_contra! hh
    apply hr
    obtain ⟨s,hs,y,hy,he⟩ := Submodule.mem_sup.mp (hh o ho)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hc : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at he
      exact single_not F hn (he ▸ hs : single F o ∈ S)
    let W := S ⊔ Submodule.span F.K {single F o}
    have hs' : s ∈ W := (show S ≤ W from le_sup_left) hs
    have hw : w ∈ W := by
      rw [← W.smul_mem_iff hc, eq_sub_of_add_eq' he]
      exact W.sub_mem ((show Submodule.span F.K {single F o} ≤ W from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton _))) hs'
    have ht : T ≤ W := sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw))
    exact fun i hi => ht (hh i hi)
  obtain ⟨i,hi,hi'⟩ := hex
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hi'
  exact ⟨⟨f,le_trans le_sup_left hk, i, hi, hf⟩,
    LinearMap.mem_ker.mp ((le_trans le_sup_right hk) (Submodule.subset_span (Set.mem_singleton w)))⟩

end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def gens := (fun i => D₁.f (single F i)) '' {i | i ∉ short M Z}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def grid := Submodule.span (𝓞 F.K) D₁.gens

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem basic {i : ι} (h : i ∉ short M Z) : D₁.f (single F i) ∈ D₁.grid :=
  Submodule.subset_span ⟨i,h,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fg : D₁.grid.FG :=
  Submodule.fg_span ((Set.toFinite _).image _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem nz : D₁.grid ≠ ⊥ := by
  intro he
  obtain ⟨i,hi,h⟩ := D₁.sees
  exact h (by simpa [he] using D₁.basic hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integral (h : ∀ i ∉ short M Z, c * D₁.f (single F i) ∈ D₁.grid) :
    ∃ r : 𝓞 F.K, (r:F.K) = c := by
  apply (IsIntegrallyClosed.isIntegral_iff (R := 𝓞 F.K)).mp
  apply isIntegral_of_smul_mem_submodule D₁.grid D₁.nz D₁.fg c
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact h i hi
  | zero => rw [smul_zero]; exact D₁.grid.zero_mem
  | add x y _ _ hx hy => rw [smul_add]; exact D₁.grid.add_mem hx hy
  | smul r x _ hx =>
    rw [smul_comm]
    exact D₁.grid.smul_mem r hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem f_long {x : ι → 𝓞 F.K} (hx : Long M Z x) : D₁.f (cast F x) ∈ D₁.grid := by
  rw [← (Pi.basisFun F.K ι).sum_repr (cast F x), map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Pi.basisFun_repr,Pi.basisFun_apply,map_smul]
  by_cases hi : i ∈ short M Z
  · rw [(mask_zero _).mp ((long_cast F _).mpr hx) i hi,zero_smul]
    exact D₁.grid.zero_mem
  exact D₁.grid.smul_mem (x i) (D₁.basic hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem f_int {x : ι → ℤ} (hx : Long M Z x) : D₁.f (ints F x) ∈ D₁.grid := by
  rw [← cast_integer]
  apply D₁.f_long
  apply (mask_zero _).mpr
  intro i hi
  simp [integer,(mask_zero _).mp hx i hi]

end Detector

end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Input (M : ι → ℕ) (Z : ℝ) := LinearMap.ker (mask ℤ (short M Z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def action (c : F.K) : Input M Z →+ (F.K ⧸ D₁.grid) where
  toFun x := D₁.grid.mkQ (c * D₁.f (ints F x.val))
  map_zero' := by
    change D₁.grid.mkQ (c * D₁.f (ints F (0:ι → ℤ))) = 0
    simp [show ints F (0:ι → ℤ) = 0 by ext i; simp [ints]]
  map_add' x y := by
    change D₁.grid.mkQ (c * D₁.f (ints F (x.val+y.val))) = _
    rw [ints_add, map_add, mul_add, map_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem zero_iff {x : Input M Z} :
    D₁.action c x = 0 ↔ c * D₁.f (ints F x.val) ∈ D₁.grid :=
  Submodule.Quotient.mk_eq_zero _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem period_iff :
    (∀ x : Input M Z, n • D₁.action c x = 0) ↔
      ∃ r : 𝓞 F.K, (r:F.K) = n*c := by
  have he : ∀ x : Input M Z, n • D₁.action c x =
      D₁.grid.mkQ (n*c*D₁.f (ints F x.val)) := by
    intro x
    change n • D₁.grid.mkQ (c * D₁.f (ints F x.val)) = _
    rw [← map_nsmul,nsmul_eq_mul,mul_assoc]
  simp only [he, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro h
    apply D₁.integral
    intro i hi
    have hz : Long M Z (Pi.single i (1:ℤ)) := by
      apply (mask_zero _).mpr
      intro j hj
      simp [show j ≠ i by rintro rfl; contradiction]
    have hh := h ⟨Pi.single i 1,hz⟩
    have hi' : ints F (Pi.single i 1) = single F i := by
      ext j
      simp [ints, single, Pi.single_apply, apply_ite]
    simpa only [hi'] using hh
  · rintro ⟨r,hr⟩ x
    rw [← hr]
    exact D₁.grid.smul_mem r (D₁.f_int x.property)

end Detector

end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cyclic_run {G₁ G₂ : Type} [AddCommGroup G₁] [AddCommGroup G₂] (f : G₁ →+ G₂)
    (hm : 0 < m) (h : ∀ x, m • f x = 0)
    (hh : ∀ n : ℕ, 0 < n → (∀ x, n • f x = 0) → l ≤ n) :
    ∃ x, Function.Injective (fun i : Fin l => i.val • f x) := by
  have he : AddMonoid.ExponentExists f.range := by
    refine ⟨m,hm,?_⟩
    rintro ⟨y,x,rfl⟩
    exact Subtype.ext (h x)
  obtain ⟨y,hy⟩ := AddMonoid.exists_addOrderOf_eq_exponent he
  obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective y
  have hn := he.addOrderOf_pos (f.rangeRestrict x)
  have hk := hh _ hn (by
    intro z
    rw [hy]
    have hz := AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp
      (dvd_refl (AddMonoid.exponent f.range)) (f.rangeRestrict z)
    exact congrArg (fun a : f.range => a.val) hz)
  refine ⟨x,?_⟩
  intro i j hij
  exact Fin.ext (nsmul_injOn_Iio_addOrderOf (x := f.rangeRestrict x)
    (lt_of_lt_of_le i.isLt hk) (lt_of_lt_of_le j.isLt hk) (Subtype.ext hij))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ClearsScalar (c : F.K) (m : ℕ) := ∃ r : 𝓞 F.K, (r:F.K) = m*c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sequence (hm : 0 < m) (hc : ClearsScalar c m)
    (hh : ∀ n, 0 < n → ClearsScalar c n → l ≤ n) :
    ∃ x, Function.Injective (fun i : Fin l => i.val • D₁.action c x) :=
  cyclic_run (D₁.action c) hm (D₁.period_iff.mpr hc)
    fun n hn h => hh n hn (D₁.period_iff.mp h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem double_sequence {o : ι} (ho : o ∉ short M Z) (hn : β o ≠ 0)
    (hr : ¬Ray F β M a Z o) (hm : 0 < m) (hc : ClearsScalar c m)
    (hh : ∀ n, 0 < n → ClearsScalar c n → l ≤ n) :
    ∃ v : Fin l × Fin l → Input M Z, ∀ i j,
      (∀ D : Detector F β M a Z, D.action c (v i) = D.action c (v j)) → i = j := by
  obtain ⟨D,_⟩ := separate ho hn hr 0
  obtain ⟨x,hx⟩ := D.sequence hm hc hh
  obtain ⟨E,he⟩ := separate ho hn hr (ints F x.val)
  obtain ⟨y,hy⟩ := E.sequence hm hc hh
  have hz : E.action c x = 0 := E.zero_iff.mpr (by rw [he,mul_zero]; exact E.grid.zero_mem)
  refine ⟨fun i => i.1.val • x + i.2.val • y,?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have h1 := h E
  simp only [map_add,map_nsmul,hz,smul_zero,zero_add] at h1
  have hj := hy h1
  subst l
  have h2 := h D
  simp only [map_add,map_nsmul,add_left_inj] at h2
  exact Prod.ext (hx h2) rfl

end Detector

end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem residue (x : Input M Z) (hm : 0 < m)
    (hw : ∀ i ∉ short M Z, m ≤ M i) :
    ∃ y : Input M Z, y.val ∈ rect M 1 ∧ ∃ z : Input M Z, x = y + m • z := by
  let r : ι → ℤ := fun i => x.val i % m
  let d : ι → ℤ := fun i => x.val i / m
  have hr : r ∈ Input M Z := by
    apply (mask_zero _).mpr
    intro i hi
    simp [r,(mask_zero _).mp x.property i hi]
  have hd : d ∈ Input M Z := by
    apply (mask_zero _).mpr
    intro i hi
    simp [d,(mask_zero _).mp x.property i hi]
  refine ⟨⟨r,hr⟩,?_,⟨d,hd⟩,?_⟩
  · apply rect_mem.mpr
    intro i
    change |(r i:ℝ)| ≤ _
    rw [Nat.cast_one, one_mul]
    by_cases hi : i ∈ short M Z
    · simp [(mask_zero _).mp hr i hi]
    rw [← Int.cast_abs]
    exact_mod_cast (show |r i| ≤ (M i:ℤ) by
      rw [abs_of_nonneg (Int.emod_nonneg _ (by omega : (m:ℤ) ≠ 0))]
      exact (Int.emod_lt_of_pos _ (by omega : (0:ℤ) < m)).le.trans (by exact_mod_cast hw i hi))
  · apply Subtype.ext
    change x.val = r + m • d
    ext i
    simp only [Pi.add_apply, nsmul_eq_mul, r, d]
    exact (Int.emod_add_mul_ediv _ _).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shifts {o : ι} (ho : o ∉ short M Z) (hn : β o ≠ 0)
    (hr : ¬Ray F β M a Z o) (hm : 0 < m) (hc : ClearsScalar c m)
    (hw : ∀ i ∉ short M Z, m ≤ M i) (hh : ∀ n, 0 < n → ClearsScalar c n → l ≤ n) :
    ∃ v : Fin l × Fin l → Input M Z, (∀ i, (v i).val ∈ rect M 1) ∧
      ∀ i j, (∀ D : Detector F β M a Z, D.action c (v i) = D.action c (v j)) → i = j := by
  obtain ⟨w,hw'⟩ := double_sequence ho hn hr hm hc hh
  choose v hv z hz using fun i => residue (w i) hm hw
  have he (D : Detector F β M a Z) (i) : D.action c (w i) = D.action c (v i) := by
    rw [hz i,map_add,map_nsmul,D.period_iff.mpr hc,add_zero]
  exact ⟨v,hv,fun i j h => hw' i j (fun D => by rw [he,he,h D])⟩

end Detector

end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Detector
variable (D₁ : Detector F β M a Z) {c : F.K} {x₁ y₁ : ι → ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lift_relation (p₀ : Model F β M a Z)
    {x : Input M Z} {y : ι → 𝓞 F.K}
    (h : cast F y - pick F u • ints F x.val ∈ space F β M a) :
    D₁.action (p₀.factor * pick F u) x = 0 := by
  have hp : p₀.project (ints F x.val) = 0 := by
    apply p₀.project_long
    apply (mask_zero _).mpr
    intro i hi
    simp [ints,(mask_zero _).mp x.property i hi]
  have hy := LinearMap.mem_ker.mp (p₀.vanish h)
  rw [map_sub,map_smul,hp,smul_zero,sub_zero] at hy
  have hf := D₁.f_long (p₀.to_long hy)
  have he := LinearMap.mem_ker.mp (D₁.kill h)
  rw [map_sub,map_smul,sub_eq_zero] at he
  have hl := LinearMap.mem_ker.mp (D₁.kill (p₀.same (cast F y)))
  rw [map_sub,map_smul,he,sub_eq_zero,smul_eq_mul,smul_eq_mul,← mul_assoc] at hl
  rw [D₁.zero_iff, hl]
  rwa [Pivot.lift_cast] at hf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem blocked (p₀ : Model F β M a Z) (hu : Limited F u H) (ha : H+9 ≤ a)
    {x : Input M Z} {y : ι → ℤ} (hx : x.val ∈ rect M 8) (hy : y ∈ rect M 8)
    (he : form β y = u * form β x.val) :
    D₁.action (p₀.factor * pick F u) x = 0 := by
  have ht : ((8:ℕ):ℝ) ≤ exp 8 := by norm_num; linarith [add_one_le_exp 8]
  have hh := lift_equation (β := β) hu (integer_size (rect_mem.mp hx) ht)
    (integer_size (rect_mem.mp hy) ht) (show H+8+1 ≤ a by linarith)
    (by rw [integer_value,integer_value,he])
  rw [cast_integer F x.val] at hh
  exact D₁.lift_relation p₀ hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem same (p₀ : Model F β M a Z) (hu : Limited F u H) (ha : H+9 ≤ a)
    {x y : Input M Z} (hx : x₁ ∈ rect M 4) (hy : y₁ ∈ rect M 4)
    (hx' : Rep β M t (u*(z+form β x₁))) (hy' : Rep β M t (u*(z+form β y₁)))
    (he : x₁ + x.val = y₁ + y.val) :
    D₁.action (p₀.factor * pick F u) x = D₁.action (p₀.factor * pick F u) y := by
  obtain ⟨v,hv,hv'⟩ := hx'
  obtain ⟨w,hw,hw'⟩ := hy'
  have hxy : (x-y).val = y₁-x₁ := by
    change x.val-y.val = y₁-x₁
    rw [sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using he
  rw [← sub_eq_zero, ← map_sub]
  refine D₁.blocked (y := w-v) p₀ hu ha ?_ ?_ ?_
  · rw [hxy]
    simpa only [Nat.reduceAdd] using rect_sub hy hx
  · simpa only [Nat.reduceAdd] using rect_sub (rect_four.mpr hw) (rect_four.mpr hv)
  · rw [hxy, form_sub, form_sub]
    linear_combination hv' - hw'

end Detector

end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

namespace Pivot
variable (p₀ : Project.Model F β M a Z) {x₀ : ι → 𝓞 F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clears_factor (hc : Clears F m u) :
    Detector.ClearsScalar (p₀.factor * pick F u) m := by
  obtain ⟨c,hc⟩ := hc
  refine ⟨c*p₀.A.det,?_⟩
  change (c:F.K) * p₀.factor = _
  rw [hc]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem packing {o : ι} (ho : o ∉ short M Z) (hn : β o ≠ 0)
    (hr : ¬Ray F β M a Z o) (hu : Limited F u H) (ha : H+9 ≤ a)
    (hm : 0 < m) (hc : Clears F m u) (hw : ∀ i ∉ short M Z, m ≤ M i)
    (hh : ∀ n, 0 < n → Detector.ClearsScalar (p₀.factor * pick F u) n → l ≤ n)
    (hv : ∀ v ∈ V, Rep β M z v ∧ Rep β M t (u*v)) :
    V.card * l^2 ≤ (rect M 5).card := by
  obtain ⟨w,hw',hi⟩ := Detector.shifts ho hn hr hm (p₀.clears_factor hc) hw hh
  choose! f hf he using fun v h => (hv v h).1
  have hsize : ∀ v ∈ V, f v ∈ rect M 4 := fun v h => rect_four.mpr (hf v h)
  have ht : ∀ v ∈ V, Rep β M t (u*(z + form β (f v))) :=
    fun v h => by rw [← he v h]; exact (hv v h).2
  have eq : V.card * l^2 = (V ×ˢ (univ : Finset (Fin l × Fin l))).card := by
    simp [sq]
  rw [eq]
  refine card_le_card_of_injOn (fun x => f x.1+(w x.2).val) ?_ ?_
  · intro x hx
    obtain ⟨hx,_⟩ := mem_product.mp hx
    simpa only [Nat.reduceAdd,Finset.mem_coe] using rect_add (hsize x.1 hx) (hw' x.2)
  intro x hx y hy heq
  obtain ⟨hx,_⟩ := mem_product.mp hx
  obtain ⟨hy,_⟩ := mem_product.mp hy
  have hj := hi x.2 y.2 fun D =>
    D.same p₀ hu ha (hsize _ hx) (hsize _ hy) (ht _ hx) (ht _ hy) heq
  change f x.1+(w x.2).val = f y.1+(w y.2).val at heq
  rw [hj] at heq
  have he' := add_right_cancel heq
  exact Prod.ext ((he x.1 hx).trans (by rw [he']; exact (he y.1 hy).symm)) hj

end Pivot

end Project
end Erdos89.Rotation

end
end


/- RosterPayment -/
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clears_iff (h : u ∈ F.K) : Clears F m u ↔ IsIntegral ℤ ((m:ℂ)*u) := by
  have he (x : F.K) : IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x :=
    isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
  have hh : (((m:F.K)*pick F u:F.K):ℂ) = m*u := by rw [Subfield.coe_mul,pick_spec h]; simp
  rw [← hh,he]
  constructor
  · rintro ⟨x,hx⟩
    rw [← hx]
    exact x.property
  exact fun h => ⟨⟨_,h⟩,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def den (u : ℂ) : ℕ :=
  if h : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m:ℂ)*u) then Nat.find h else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem den_pos (u : ℂ) : 0 < den u := by
  unfold den
  split
  · rename_i h; exact (Nat.find_spec h).1
  · exact one_pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem den_spec (h : Limited F u H) :
    IsIntegral ℤ ((den u:ℂ)*u) ∧ (den u:ℝ) ≤ exp H := by
  obtain ⟨m,hm,hu,hx,_⟩ := h
  have he : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m:ℂ)*u) := ⟨m,hm,hx⟩
  rw [den,dif_pos he]
  exact ⟨(Nat.find_spec he).2,(Nat.cast_le.mpr (Nat.find_min' he ⟨hm,hx⟩)).trans hu⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem den_clear (h : Limited F u H) : Clears F (den u) u :=
  (clears_iff h.mem).mpr (den_spec h).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem den_dvd (h : Limited F u H) (he : IsIntegral ℤ ((n:ℂ)*u)) : den u ∣ n := by
  have hx := (den_spec h).1
  have hr : IsIntegral ℤ (((n % den u:ℕ):ℂ) * u) := by
    have hh := he.sub (hx.nsmul (n / den u))
    rw [nsmul_eq_mul, ← mul_assoc, ← sub_mul] at hh
    rw [Nat.mod_eq_sub_mul_div,
      Nat.cast_sub (Nat.mul_div_le _ _), Nat.cast_mul, mul_comm (den u:ℂ)]
    exact hh
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have h₀ : ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m:ℂ)*u) := ⟨den u,den_pos u,hx⟩
  have hmin : den u ≤ n % den u := by
    conv => lhs; rw [den,dif_pos h₀]
    exact Nat.find_min' h₀ ⟨Nat.pos_of_ne_zero hn,hr⟩
  exact (Nat.mod_lt _ (den_pos u)).not_ge hmin

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem den_dvd_clear (h : Limited F u H) (hc : Clears F n u) : den u ∣ n :=
  den_dvd h ((clears_iff h.mem).mp hc)

end Project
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

namespace Project
variable {𝕜 𝕃 : Type} [CommRing 𝕜] [CommRing 𝕃] {I : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rest (m : ℕ) (u : ℂ) := den u / (den u).gcd m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rest_pos (m : ℕ) (u : ℂ) : 0 < rest m u :=
  Nat.div_pos (Nat.le_of_dvd (den_pos u) (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ (den_pos u))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rest_le (m : ℕ) (u : ℂ) : rest m u ≤ den u := Nat.div_le_self .. 

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rest_one (h : den u ∣ m) : rest m u = 1 := by
  rw [rest,Nat.gcd_eq_left h,Nat.div_self (den_pos u)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem den_dvd_rest (m : ℕ) (u : ℂ) : den u ∣ m * rest m u := by
  have hh := (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left (den u) m)
    (Nat.gcd_pos_of_pos_left m (den_pos u))).mp (dvd_refl (rest m u))
  exact hh.trans (mul_dvd_mul (Nat.gcd_dvd_right ..) (dvd_refl _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rest_dvd (h : den u ∣ m * n) : rest m u ∣ n := by
  have hg := Nat.gcd_pos_of_pos_left m (den_pos u)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left ..) hg, ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact h

namespace Pivot
variable (p₀ : Project.Model F β M a Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def badInteger := Ideal.absNorm (principal p₀.A.det)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bad_pos : 0 < p₀.badInteger := norm_pos p₀.nz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bad_bound (ha : 0 ≤ a) (hZ : 0 ≤ Z) :
    (p₀.badInteger:ℝ) ≤ exp (F.degree*pivotPrice (Fintype.card ι) a Z) := by
  rw [exp_nat_mul]
  exact principal_bound (p₀.det_bound ha hZ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem den_le (hu : Limited F u H) (hn : 0 < n)
    (hc : Detector.ClearsScalar (p₀.factor * pick F u) n) :
    rest p₀.badInteger u ≤ n := by
  obtain ⟨c,hc⟩ := hc
  have h : (p₀.badInteger:𝓞 F.K) ∈ Ideal.span {p₀.A.det} := Ideal.absNorm_mem _
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp h
  apply Nat.le_of_dvd hn
  apply rest_dvd
  apply den_dvd_clear hu
  refine ⟨v*c,?_⟩
  have he : (p₀.badInteger:F.K) = p₀.factor * (v:F.K) := by
    change (p₀.badInteger:F.K) = ((p₀.A.det*v:𝓞 F.K):F.K)
    rw [← hv]; simp
  change (v:F.K) * (c:F.K) = _
  rw [hc,Nat.cast_mul,he]
  ring

end Pivot

end Project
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

open Erdos89.FinitePlace
namespace PrimeCount
variable {p₀ : Place L₀} {I₀ : Finset (Place L₀)} {x₀ : 𝓞 L₀} {e₀ : L₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem int_le (p : Place L₀) (n : ℕ) : val p (n:L₀) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L₀) L₀)]
  exact FinitePlace.integer p _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem int_val (p : Place L₀) (n : ℕ) :
    val p (n:L₀) = p.intValuation (n:𝓞 L₀) := by
  rw [← map_natCast (algebraMap (𝓞 L₀) L₀)]
  exact p.valuation_of_algebraMap _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_dvd (p : Place L₀) (n : ℕ) :
    val p (n:L₀) < 1 ↔ p.asIdeal ∣ principal (n:𝓞 L₀) := by
  rw [int_val]
  exact p.intValuation_lt_one_iff_dvd _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cast_norm (L₀ : Type) [Field L₀] [NumberField L₀] (n : ℕ) :
    Ideal.absNorm (principal (n:𝓞 L₀)) = n^Module.finrank ℚ L₀ := by
  rw [Lattice.principal,Ideal.absNorm_span_natCast,RingOfIntegers.rank]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_support {I : Ideal (𝓞 L₀)} (hn : 0 < Ideal.absNorm I)
    (h : ∀ p ∈ I₀, p.asIdeal ∣ I) (hb : ∀ p ∈ I₀, exp b ≤ primeSize p) :
    (I₀.card:ℝ)*b ≤ log (Ideal.absNorm I) := by
  have he : ∏ p ∈ I₀, primeSize p ≤ (Ideal.absNorm I:ℝ) := by
    unfold primeSize
    exact_mod_cast Nat.le_of_dvd hn (support_product h)
  rw [← exp_le_exp, exp_nat_mul, exp_log (by exact_mod_cast hn), ← prod_const]
  exact (prod_le_prod₀ (fun _ _ => (exp_pos _).le) hb).trans he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem int_count (hn : 0 < n)
    (h : ∀ p ∈ I₀, val p (n:L₀) < 1) (hb : ∀ p ∈ I₀, exp b ≤ primeSize p) :
    (I₀.card:ℝ)*b ≤ (Module.finrank ℚ L₀:ℝ)*log n := by
  have he := count_support (I := principal (n:𝓞 L₀))
    (by rw [cast_norm]; positivity) (fun p hp => (val_dvd ..).mp (h p hp)) hb
  rwa [cast_norm, Nat.cast_pow, log_pow] at he

end PrimeCount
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

open Erdos89.FinitePlace
namespace PrimeCount
variable {p₀ : Place L₀} {I₀ : Finset (Place L₀)} {x₀ : 𝓞 L₀} {e₀ : L₀}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pool (L₀ : Type) [Field L₀] [NumberField L₀] (n : ℕ) :=
  (places L₀ ((n:ℝ)^Module.finrank ℚ L₀)).filter fun p => val p (n:L₀) < 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pool_mem (hn : 0 < n) : p₀ ∈ pool L₀ n ↔ val p₀ (n:L₀) < 1 := by
  rw [pool,mem_filter,mem_places, and_iff_right_iff_imp]
  intro h
  have hd := map_dvd Ideal.absNorm ((val_dvd ..).mp h)
  rw [cast_norm] at hd
  unfold primeSize
  exact_mod_cast Nat.le_of_dvd (pow_pos hn _) hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pool_size (L₀ : Type) [Field L₀] [NumberField L₀] (hn : 0 < n) :
    ((pool L₀ n).card:ℝ) ≤ 2*Module.finrank ℚ L₀*log n := by
  have ht (p : Place L₀) : exp (1/2) ≤ primeSize p :=
    (by rw [← le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]; linarith [log_two_gt_d9] :
      exp (1/2) ≤ 2).trans (two_le_primeSize p)
  have he := int_count (I₀ := pool L₀ n) hn
    (fun _ h => (pool_mem hn).mp h) (fun p _ => ht p)
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_down (h : m ∣ n) (p : Place L₀) : val p (n:L₀) ≤ val p (m:L₀) := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,map_mul]
  exact mul_le_of_le_one_right zero_le (int_le p _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_lower {I : Ideal (𝓞 L₀)} (hn : 0 < Ideal.absNorm I)
    (h : p₀.asIdeal ^ m ∣ I) :
    (m:ℝ) ≤ 2*log (Ideal.absNorm I) := by
  have hd := map_dvd Ideal.absNorm h
  rw [map_pow] at hd
  have he : primeSize p₀ ^ m ≤ (Ideal.absNorm I:ℝ) := by
    unfold primeSize
    exact_mod_cast Nat.le_of_dvd hn hd
  have hb := log_le_log (pow_pos (primeSize_pos p₀) m) he
  rw [log_pow] at hb
  have hh : 1/2 ≤ log (primeSize p₀) := by
    exact (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
      (log_le_log (by norm_num) (two_le_primeSize p₀))
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_log (hn : 0 < n) (p : Place L₀) :
    -(2*Module.finrank ℚ L₀*log n) ≤ ((val p (n:L₀)).log:ℝ) := by
  have hn' : val p (n:L₀) ≠ 0 := (val p).ne_zero_iff.mpr (by exact_mod_cast hn.ne')
  have h0 : (val p (n:L₀)).log ≤ 0 := by
    rw [← WithZero.log_one, WithZero.log_le_log hn' one_ne_zero]
    exact int_le p n
  set m := (-(val p (n:L₀)).log).toNat
  have hm : -(m:ℤ) = (val p (n:L₀)).log := by dsimp [m]; omega
  have hd : p.asIdeal ^ m ∣ principal (n:𝓞 L₀) := by
    rw [Lattice.principal, ← p.intValuation_le_pow_iff_dvd, ← int_val, hm,
      WithZero.exp_log hn']
  have he := log_lower (by rw [cast_norm]; positivity) hd
  rw [cast_norm, Nat.cast_pow,log_pow] at he
  rw [← hm, Int.cast_neg, Int.cast_natCast]; linarith

end PrimeCount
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem nz_of_unit (h : ‖u‖ = 1) : u ≠ 0 := fun e => by simp [e] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rates_ne (h : u ∈ F.K) (hu : u ≠ 0) (p : Place F.K) :
    rates F u p ≠ 0 := (val p).ne_zero_iff.mpr (pick_ne h hu)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rates_inv (h : u ∈ F.K) (p : Place F.K) :
    rates F u⁻¹ p = (rates F u p)⁻¹ := by
  have he : pick F u⁻¹ = (pick F u)⁻¹ := by
    apply Subtype.ext
    rw [pick_spec (F.K.inv_mem h),Subfield.coe_inv,pick_spec h]
  simp [rates,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inv_clear (h : Clears F m u) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    Clears F m u⁻¹ := by
  apply (clears_iff (F.K.inv_mem hu)).mpr
  have he := ((clears_iff hu).mp h).map (RingHom.toIntAlgHom (conj : ℂ →+* ℂ))
  rw [Complex.inv_eq_conj hn]
  simpa using he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clearance_le (h : Clears F m u) (p : Place F.K) :
    val p (m:F.K) * rates F u p ≤ 1 := by
  obtain ⟨x,hx⟩ := h
  rw [rates, ← map_mul, ← hx]
  exact FinitePlace.integer p x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clearance_log (h : Clears F m u) (hm : 0 < m) (hu : u ∈ F.K) (hn : u ≠ 0)
    (p : Place F.K) :
    ((rates F u p).log:ℝ) ≤ 2*F.degree*log m := by
  have h1 : val p (m:F.K) ≠ 0 := (val p).ne_zero_iff.mpr (by exact_mod_cast hm.ne')
  have h2 := rates_ne hu hn p
  have he := (WithZero.log_le_log (mul_ne_zero h1 h2) one_ne_zero).mpr (clearance_le h p)
  rw [WithZero.log_mul h1 h2,WithZero.log_one] at he
  have he' : ((val p (m:F.K)).log:ℝ) + ((rates F u p).log:ℝ) ≤ 0 := by exact_mod_cast he
  unfold StableField.degree
  linarith [val_log hm p]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clearance_abs (h : Clears F m u) (hm : 0 < m) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (p : Place F.K) :
    |((rates F u p).log:ℝ)| ≤ 2*F.degree*log m := by
  have he := clearance_log (inv_clear h hu hn) hm (F.K.inv_mem hu) (inv_ne_zero (nz_of_unit hn)) p
  rw [rates_inv hu, WithZero.log_inv,Int.cast_neg] at he
  exact abs_le.mpr ⟨neg_le.mp he,clearance_log h hm hu (nz_of_unit hn) p⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rate_support (h : Clears F m u) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (hp : rates F u p₀ ≠ 1) : val p₀ (m:F.K) < 1 := by
  have he := clearance_le h p₀
  have hi := clearance_le (inv_clear h hu hn) p₀
  rw [rates_inv hu] at hi
  refine lt_of_le_of_ne (int_le _ _) ?_
  intro hh
  rw [hh,one_mul] at he hi
  exact hp (le_antisymm he ((inv_le_one₀
    (lt_of_le_of_ne zero_le (rates_ne hu (nz_of_unit hn) p₀).symm)).mp hi))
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
def lists {α : Type} (A : Finset α) (k : ℕ) :=
  (range (k+1)).biUnion fun i => A.powersetCard i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lists_mem {α : Type} {A X : Finset α} (h : X ⊆ A) (h' : X.card ≤ k) :
    X ∈ lists A k :=
  mem_biUnion.mpr ⟨X.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨h,rfl⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem geom_le (n k : ℕ) : ∑ i ∈ range (k+1), n^i ≤ (n+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ',pow_succ,mul_add]
    simp only [pow_succ,pow_zero,← sum_mul]
    nlinarith [show 0 < (n+1)^k by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lists_card {α : Type} (A : Finset α) (k : ℕ) :
    (lists A k).card ≤ (A.card+1)^k := by
  refine card_biUnion_le.trans (le_trans (sum_le_sum ?_) (geom_le _ k))
  intro i _
  rw [card_powersetCard]; exact Nat.choose_le_pow .. 

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lists_bound {α : Type} (A : Finset α) (h : (A.card:ℝ)+1 ≤ exp a)
    (hx : 0 ≤ X) (ha : 0 ≤ a) :
    ((lists A ⌊X⌋₊).card:ℝ) ≤ exp (X*a) := by
  calc
    _ ≤ ((A.card:ℝ)+1)^⌊X⌋₊ := by exact_mod_cast lists_card A ⌊X⌋₊
    _ ≤ (exp a)^⌊X⌋₊ := by gcongr
    _ ≤ _ := by rw [← exp_nat_mul]; gcongr; exact Nat.floor_le hx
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def early (F : StableField) (J : ℝ) (u : ℂ) (p : Place F.K) :=
  if (Erdos89.FinitePlace.prime p:ℝ) ≤ exp J then rates F u p else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def support (F : StableField) (J : ℝ) (m : ℕ) (u : ℂ) :=
  (pool F.K m).filter fun p => exp J < (Erdos89.FinitePlace.prime p:ℝ) ∧ rates F u p ≠ 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def late (F : StableField) (J : ℝ) (m : ℕ) (u : ℂ) :=
  (support F J m u).image fun p => (p,(rates F u p).log)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem support_mem (hu : Limited F u H) (hn : ‖u‖ = 1) (hm : 0 < m)
    (hd : den u ∣ m) :
    p₀ ∈ support F J m u ↔ exp J < (Erdos89.FinitePlace.prime p₀:ℝ) ∧ rates F u p₀ ≠ 1 := by
  rw [support,mem_filter, and_iff_right_iff_imp]
  intro h
  exact (pool_mem hm).mpr ((val_down hd p₀).trans_lt
    (rate_support (den_clear hu) hu.mem hn h.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem late_eq (he : late F J m u = late F J m v) (hp : p₀ ∈ support F J m u)
    (hu : u ∈ F.K) (hv : v ∈ F.K) (hn : u ≠ 0) (hn' : v ≠ 0) :
    rates F u p₀ = rates F v p₀ := by
  have hh : (p₀,(rates F u p₀).log) ∈ late F J m v := he ▸ mem_image_of_mem _ hp
  obtain ⟨p,_,he⟩ := mem_image.mp hh
  obtain ⟨rfl,he⟩ := Prod.mk.inj he
  exact (WithZero.exp_log (rates_ne hu hn _)).symm.trans
    ((congrArg WithZero.exp he.symm).trans (WithZero.exp_log (rates_ne hv hn' _)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem recorded (hu : Limited F u H) (hv : Limited F v H) (hn : ‖u‖ = 1) (hn' : ‖v‖ = 1)
    (hm : 0 < m) (hd : den u ∣ m) (hd' : den v ∣ m)
    (he : early F J u = early F J v) (hl : late F J m u = late F J m v) :
    rates F u = rates F v := by
  funext p
  by_cases hp : (Erdos89.FinitePlace.prime p:ℝ) ≤ exp J
  · simpa [early,hp] using congrFun he p
  by_cases hi : rates F u p = 1
  · by_cases hi' : rates F v p = 1
    · exact hi.trans hi'.symm
    exact (late_eq hl.symm ((support_mem hv hn' hm hd').mpr ⟨not_le.mp hp,hi'⟩)
      hv.mem hu.mem (nz_of_unit hn') (nz_of_unit hn)).symm
  exact late_eq hl ((support_mem hu hn hm hd).mpr ⟨not_le.mp hp,hi⟩)
    hu.mem hv.mem (nz_of_unit hn) (nz_of_unit hn')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem support_bound (hu : Limited F u H) (hn : ‖u‖ = 1) (hJ : 0 < J)
    (m : ℕ) :
    ((late F J m u).card:ℝ) ≤ (F.degree:ℝ)*log (den u) / J := by
  refine (Nat.cast_le.mpr (card_image_le ..)).trans ((le_div_iff₀ hJ).mpr ?_)
  apply int_count (den_pos u)
  · intro p hp
    exact rate_support (den_clear hu) hu.mem hn (mem_filter.mp hp).2.2
  · intro p hp
    exact (mem_filter.mp hp).2.1.le.trans (by
      unfold primeSize
      exact_mod_cast Levels.prime_le_norm p)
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def alphabet (F : StableField) (m : ℕ) (H : ℝ) :=
  (pool F.K m) ×ˢ interval ⌈2*F.degree*H⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def alphLimit (F : StableField) (Y H : ℝ) :=
  2*F.degree*Y * (2*(2*F.degree*H+1)+1) + 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem interval_count (k : ℕ) : (interval k).card = 2*k+1 := by
  rw [interval,Int.card_Icc]; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem interval_of_abs {z : ℤ} (h : |(z:ℝ)| ≤ H) : z ∈ interval ⌈H⌉₊ := by
  rw [interval,mem_Icc,← abs_le]
  exact_mod_cast h.trans (Nat.le_ceil _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem late_sub (hu : Limited F u H) (hn : ‖u‖ = 1) :
    late F J m u ⊆ alphabet F m H := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  refine mem_product.mpr ⟨(mem_filter.mp hp).1,interval_of_abs ?_⟩
  have ht : log (den u) ≤ H :=
    (log_le_iff_le_exp (by exact_mod_cast den_pos u)).mpr (den_spec hu).2
  exact (clearance_abs (den_clear hu) (den_pos u) hu.mem hn p).trans (by gcongr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem alphabet_bound (F : StableField) (hm : 0 < m) (hy : log m ≤ Y) (hH : 0 ≤ H) :
    ((alphabet F m H).card:ℝ)+1 ≤ alphLimit F Y H := by
  rw [alphabet, card_product, interval_count, alphLimit]
  push_cast
  have he := pool_size F.K hm
  change ((pool F.K m).card:ℝ) ≤ 2*F.degree*log m at he
  have hy' := he.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hce := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(F.degree:ℝ)*H)
  gcongr
  exact (Nat.cast_nonneg _).trans hy'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem late_count (hU : ∀ u ∈ U, Limited F u H ∧ ‖u‖ = 1 ∧ log (den u) ≤ X)
    (hm : 0 < m) (hy : log m ≤ Y) (hH : 0 ≤ H) (hX : 0 ≤ X)
    (hJ : 0 < J) (hh : 0 ≤ h) (hl : alphLimit F Y H ≤ exp h)
    (hc : (F.degree:ℝ)*h*128 ≤ J) :
    ((U.image (late F J m)).card:ℝ) ≤ exp (X/128) := by
  have hs : U.image (late F J m) ⊆ lists (alphabet F m H) ⌊(F.degree:ℝ)*X/J⌋₊ := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hn,hx⟩ := hU _ hu
    refine lists_mem (late_sub hu hn) (Nat.le_floor ?_)
    exact (support_bound hu hn hJ _).trans (by gcongr)
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ((lists_bound _
    ((alphabet_bound F hm hy hH).trans hl) (by positivity) hh).trans (exp_le_exp.mpr ?_))
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hJ (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right hc hX]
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def weight (n : ℕ) := (n:ℝ)^(-(3/2):ℝ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def totalWeight := ∑' n, weight n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_sum (I : Finset ℕ) : ∑ n ∈ I, weight n ≤ totalWeight :=
  Summable.sum_le_tsum I (fun n _ => weight_nonneg n)
    (summable_nat_rpow.mpr (by norm_num))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weight_pos : 0 < totalWeight := by
  have h := weight_sum {1}
  simp [weight] at h
  exact zero_lt_one.trans_le h

structure Roster (F : StableField) (U : Finset ℂ) (H J K Y : ℝ) : Prop where
  height : ∀ u ∈ U, Limited F u H
  unit : ∀ u ∈ U, ‖u‖ = 1
  Hpos : 0 ≤ H
  Jpos : 0 < J
  Kpos : 0 ≤ K
  first : ((U.image (early F J)).card:ℝ) ≤ exp K
  last : ∃ h, 0 ≤ h ∧ alphLimit F (Y+H) H ≤ exp h ∧ (F.degree:ℝ)*h*128 ≤ J
  orders : orderLimit F H ≤ exp K
  series : (H+1)*totalWeight ≤ exp K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bin (u : ℂ) := ⌊log (den u)⌋₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_den_nonneg (u : ℂ) : 0 ≤ log (den u) :=
  log_nonneg (by exact_mod_cast den_pos u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem log_den_le (h : Limited F u H) : log (den u) ≤ H :=
  (log_le_iff_le_exp (by exact_mod_cast den_pos u)).mpr (den_spec h).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bin_le (u : ℂ) : (bin u:ℝ) ≤ log (den u) := Nat.floor_le (log_den_nonneg u)

namespace Roster

variable (r₀ : Roster F U H J K Y)

include r₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem counted (hv : V ⊆ U) (hm : 0 < m) (hy : log m ≤ Y)
    (hr : ∀ u ∈ V, rest m u = l) (hb : ∀ u ∈ V, bin u = i) :
    (V.card:ℝ) ≤ exp (2*K+((i:ℝ)+1)/128) := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨v,hv'⟩
  · simp; positivity
  have hl := hr v hv'
  have hp : 0 < l := hl ▸ rest_pos m v
  have hd : ∀ u ∈ V, den u ∣ m*l := fun u h => (hr u h) ▸ den_dvd_rest m u
  have he : log ((m*l:ℕ):ℝ) ≤ Y+H := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    refine add_le_add hy (le_trans ?_ (log_den_le (r₀.height v (hv hv'))))
    exact log_le_log (by positivity) (by exact_mod_cast hl ▸ rest_le m v)
  obtain ⟨h,hh,ha,hj⟩ := r₀.last
  have ht : ((V.image (late F J (m*l))).card:ℝ) ≤ exp (((i:ℝ)+1)/128) := by
    refine late_count ?_ (mul_pos hm hp) he r₀.Hpos (by positivity) r₀.Jpos hh ha hj
    intro u hu
    refine ⟨r₀.height _ (hv hu),r₀.unit _ (hv hu),?_⟩
    rw [← hb _ hu]
    exact (Nat.lt_floor_add_one _).le
  have hm' : (V.card:ℝ) ≤ exp K * (exp (((i:ℝ)+1)/128)*exp K) := by
    refine Spatial.count_by (f := early F J) (fun u hu => mem_image_of_mem _ (hv hu))
      r₀.first (by positivity) ?_
    intro B hB hf
    refine Spatial.count_by (f := late F J (m*l)) (fun u hu => mem_image_of_mem _ (hB hu))
      ht (exp_pos _).le ?_
    intro A hA hg
    have hu := Subset.trans hA (Subset.trans hB hv)
    apply le_trans _ r₀.orders
    apply order_size r₀.Hpos (fun u h => ⟨nz_of_unit (r₀.unit u (hu h)), r₀.height u (hu h)⟩)
    intro u h₁ w h₂
    exact recorded (r₀.height _ (hu h₁)) (r₀.height _ (hu h₂))
      (r₀.unit _ (hu h₁)) (r₀.unit _ (hu h₂)) (mul_pos hm hp)
      (hd _ (hB (hA h₁))) (hd _ (hB (hA h₂))) (hf u (hA h₁) w (hA h₂)) (hg u h₁ w h₂)
  exact hm'.trans (by rw [← exp_add, ← exp_add]; exact le_of_eq (congrArg exp (by ring)))

end Roster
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def fee (m : ℕ) (u : ℂ) := exp (-(bin u:ℝ)/64) * weight (rest m u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fee_nonneg (m : ℕ) (u : ℂ) : 0 ≤ fee m u :=
  mul_nonneg (exp_pos _).le (weight_nonneg _)

namespace Roster
variable (r₀ : Roster F U H J K Y)
include r₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bin_sum (hv : V ⊆ U) (hm : 0 < m) (hy : log m ≤ Y)
    (hr : ∀ u ∈ V, rest m u = l) (hb : ∀ u ∈ V, bin u = i) :
    ∑ u ∈ V, fee m u ≤ exp (2*K+1)*weight l := by
  calc
    _ = ∑ _ ∈ V, exp (-(i:ℝ)/64)*weight l :=
      sum_congr rfl fun u hu => by rw [fee,hr u hu,hb u hu]
    _ = V.card * exp (-(i:ℝ)/64)*weight l := by rw [sum_const,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (weight_nonneg _)
      refine (mul_le_mul_of_nonneg_right (r₀.counted hv hm hy hr hb) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) i]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rest_sum (hv : V ⊆ U) (hm : 0 < m) (hy : log m ≤ Y)
    (hr : ∀ u ∈ V, rest m u = l) :
    ∑ u ∈ V, fee m u ≤ (H+1)*exp (2*K+1)*weight l := by
  have hg : ∀ u ∈ V, bin u ∈ range (⌊H⌋₊+1) :=
    fun u hu => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((bin_le u).trans (log_den_le (r₀.height _ (hv hu))))))
  rw [← sum_fiberwise_of_maps_to hg]
  refine (sum_le_sum (g := fun _ => exp (2*K+1)*weight l) ?_).trans ?_
  · intro i _
    exact r₀.bin_sum ((filter_subset _ V).trans hv) hm hy
      (fun u h => hr u (mem_filter.mp h).1) (fun u h => (mem_filter.mp h).2)
  rw [sum_const,card_range,nsmul_eq_mul, ← mul_assoc,Nat.cast_add,Nat.cast_one]
  have := weight_nonneg l
  gcongr
  exact Nat.floor_le r₀.Hpos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem fee_sum (hm : 0 < m) (hy : log m ≤ Y) :
    ∑ u ∈ U, fee m u ≤ exp (3*K+1) := by
  have hg : ∀ u ∈ U, rest m u ∈ U.image (rest m) := fun u h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hg]
  refine (sum_le_sum (g := fun l => (H+1)*exp (2*K+1)*weight l) ?_).trans ?_
  · intro l _
    exact r₀.rest_sum (filter_subset _ U) hm hy fun u h => (mem_filter.mp h).2
  rw [← mul_sum]
  have := r₀.Hpos
  refine (mul_le_mul_of_nonneg_left (weight_sum _) (by positivity)).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right r₀.series (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end Roster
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

open Project Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Roster.pay (r₀ : Roster F U H J K Y)
    (hm : 0 < m) (hy : log m ≤ Y) (hd : 0 ≤ d)
    {A₀ : Finset (ℂ × ℂ)} (ha : ∀ x ∈ A₀, x.1 ∈ U)
    (h : ∀ u ∈ U, ∀ V : Finset ℂ, V.Nonempty → (∀ v ∈ V, (u,v) ∈ A₀) →
      (V.card:ℝ) ≤ d * fee m u) :
    (A₀.card:ℝ) ≤ d * exp (3*K+1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (r₀.fee_sum hm hy) hd)
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := U) (show Set.MapsTo Prod.fst ↑A₀ ↑U from
    fun ⦃x⦄ hx => ha x hx),Nat.cast_sum,mul_sum]
  refine sum_le_sum fun u hu => ?_
  let G := A₀.filter fun x => x.1 = u
  have hi : Set.InjOn Prod.snd (G : Set (ℂ × ℂ)) := by
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  change (G.card:ℝ) ≤ _
  rw [← card_image_of_injOn hi]
  rcases (G.image Prod.snd).eq_empty_or_nonempty with h0|hp
  · rw [h0,card_empty,Nat.cast_zero]; exact mul_nonneg hd (fee_nonneg ..)
  apply h u hu _ hp
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rwa [← he, Prod.mk.eta]

end Erdos89.Rotation

end
end
