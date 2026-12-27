import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup095MomScale

section zAdjSymmetry

/-! The kernel of the conjugation action consists precisely of scalar matrices. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {π : S →+* T} {ι : R →+* T} {τ : S →+* S} {ρ : T →+* T}
  {g : SL S} {u : SL T} {d : ℕ}
variable {K : Type} [Field K] {p : R →+* K} {j : K →+* R} {m : ℕ}

lemma central_of_action {g : SL R} (h : ∀ A : Arr R, conjugateBy g A=A) : Central g := by
  have he (A : Arr R) : mat g*A = A*mat g := by
    have hl := congrArg (· * mat g) (h A)
    rwa [conjugateBy,mul_assoc _ (mat g⁻¹),←mat_mul,inv_mul_cancel,mat_one,mul_one] at hl
  have ht := he ⟨0,1,0,0⟩
  have hb := he ⟨0,0,1,0⟩
  have h₁ : (mat g).b=0 := by simpa using congrArg Arr.a hb
  have h₂ : (mat g).c=0 := by simpa using congrArg Arr.d ht
  have h₃ : (mat g).a=(mat g).d := by simpa using congrArg Arr.b ht
  apply (central_units (C:=mat g) (by rw [mat_det]; exact isUnit_one)).mp
  exact ⟨(mat g).a,Arr.ext rfl h₁ h₂ h₃.symm⟩

def kernelGroup (p : R →+* K) : Subgroup (SL R) where
  carrier := {g | send p g = 1}
  one_mem' := send_one _
  mul_mem' {g h} hg hh := by change send p (g*h)=1;rw [send_mul,hg,hh,one_mul]
  inv_mem' {g} hg := by change send p g⁻¹=1;rw [send_inv,hg,inv_one]

scoped instance conjugation (p : R →+* K) : MulAction (kernelGroup p) (Arr R) where
  smul g A := conjugateBy g.val A
  one_smul := conj_one
  mul_smul g h := conj_mul g.val h.val

abbrev OrbitSet (p : R →+* K) (m : ℕ) :=
  Quotient (MulAction.orbitRel (kernelGroup p) (Fin m → Arr R))

variable [Fintype R]

lemma kernel_card (p : R →+* K) :
    Fintype.card (kernelGroup p) = #(based p) := by
  rw [←Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun g => by
    simp [kernelGroup,based])

def orbitNumber (p : R →+* K) (m : ℕ) := Fintype.card (OrbitSet p m)

end DSWBlock.Cover

end

end zAdjSymmetry
