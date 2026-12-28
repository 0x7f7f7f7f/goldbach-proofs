import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Ogp01Holomorphic.Local05
import Conjectures.Goldbach.Ogp01Holomorphic.Local06
import Conjectures.Goldbach.Ogp01Holomorphic.Local07
import Conjectures.Goldbach.Ogp01Holomorphic.Local08
import Conjectures.Goldbach.Ogp01Holomorphic.Local09
import Conjectures.Goldbach.Ogp01Holomorphic.Local10
import Conjectures.Goldbach.Ogp01Holomorphic.Local11
import Conjectures.Goldbach.Ogp01Holomorphic.Local12
import Conjectures.Goldbach.Ogp01Holomorphic.Local13
import Conjectures.Goldbach.Ogp01Holomorphic.Local14
import Conjectures.Goldbach.Ogp01Holomorphic.Local15
import Conjectures.Goldbach.Ogp01Holomorphic.Local16
import Conjectures.Goldbach.Ogp01Holomorphic.Local17
import Conjectures.Goldbach.Ogp01Holomorphic.Local18
import Conjectures.Goldbach.Ogp01Holomorphic.Local19
import Conjectures.Goldbach.Shimura1975CompletedVerticalDecay
import Conjectures.Goldbach.Shimura1975EntireQuotientGrowth
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Conjectures.NegMoments.ExpsumUniformGrhClosure
import Lib.ClassField.Global.ArtinReciprocity
import Lib.ClassField.Places.DecompositionCompletion
import Lib.GaloisRep.Main.LocalConditions
import Lib.General.Geometry.GaloisCovers
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.PadicHodge.PeriodRings.Ainf
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- MatrixImage.Basis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G] {a b c d : K} {ρ : G →* M₂ K} {u v : G}
variable {A : M₂ K} {x y : K}
lemma roots_distinct (hd : A.det ≠ 0) (hi : ¬IsIntegral ℤ (A.trace^2/A.det))
    (hs : x+y=A.trace) (hp : x*y=A.det) :
    x ≠ 0 ∧ y ≠ 0 ∧ ∀ n : ℕ, 0 < n → x^n ≠ y^n := by
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp (hp.trans_ne hd)
  refine ⟨hx,hy,?_⟩
  intro n hn he
  have h₁ : IsIntegral ℤ (x/y) := by
    apply IsIntegral.of_pow hn
    rw [div_pow,he,div_self (pow_ne_zero _ hy)]
    exact isIntegral_one
  have h₂ : IsIntegral ℤ (y/x) := by
    apply IsIntegral.of_pow hn
    rw [div_pow,← he,div_self (pow_ne_zero _ hx)]
    exact isIntegral_one
  apply hi
  rw [← hs,← hp,show (x+y)^2/(x*y) = x/y+y/x+1+1 by field_simp;ring]
  exact ((h₁.add h₂).add isIntegral_one).add isIntegral_one
lemma eigen_basis (hxy : x ≠ y) (hx : x+y = A.trace) (hy : x*y = A.det) :
    ∃ (U : (M₂ K)ˣ) (a d : K), A * U.val = U.val * !![a,0;0,d] ∧
      a+d=A.trace ∧ a*d=A.det := by
  rw [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.diag_apply] at hx
  rw [Matrix.det_fin_two] at hy
  have e (z : K) (hz : z=x ∨ z=y) :
      z^2 - (A 0 0+A 1 1)*z + (A 0 0*A 1 1-A 0 1*A 1 0) = 0 := by
    rw [← hx,← hy]
    rcases hz with rfl|rfl <;> ring
  have p := e x (Or.inl rfl)
  have q := e y (Or.inr rfl)
  by_cases hb : A 0 1 ≠ 0
  · let U : M₂ K := !![A 0 1,A 0 1;x-A 0 0,y-A 0 0]
    have hu : IsUnit U := by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_fin_two]
      convert mul_ne_zero hb (sub_ne_zero.mpr hxy.symm) using 1
      simp [U];ring
    refine ⟨hu.unit,x,y,?_,by simpa [Matrix.trace,Fin.sum_univ_two] using hx,
      by rw [Matrix.det_fin_two];exact hy⟩
    rw [hu.unit_spec]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two]
    · ring
    · ring
    · linear_combination -p
    · linear_combination -q
  by_cases hc : A 1 0 ≠ 0
  · let U : M₂ K := !![x-A 1 1,y-A 1 1;A 1 0,A 1 0]
    have hu : IsUnit U := by
      rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_fin_two]
      convert mul_ne_zero hc (sub_ne_zero.mpr hxy) using 1
      simp [U];ring
    refine ⟨hu.unit,x,y,?_,by simpa [Matrix.trace,Fin.sum_univ_two] using hx,
      by rw [Matrix.det_fin_two];exact hy⟩
    rw [hu.unit_spec]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination -p
    · linear_combination -q
    · ring
    · ring
  push Not at hb hc
  refine ⟨1,A 0 0,A 1 1,?_,by simp [Matrix.trace,Fin.sum_univ_two],
    by simp [Matrix.det_fin_two,hb]⟩
  simp only [Units.val_one,one_mul,mul_one]
  ext i j;fin_cases i <;> fin_cases j <;> simp [hb,hc]
lemma angled_basis [CharZero K] [IsAlgClosed K] (hd : A.det ≠ 0)
    (hi : ¬IsIntegral ℤ (A.trace^2/A.det)) :
    ∃ (U : (M₂ K)ˣ) (a d : K), A * U.val = U.val * !![a,0;0,d] ∧
      a ≠ 0 ∧ d ≠ 0 ∧ ∀ n : ℕ, 0 < n → a^n ≠ d^n := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (A.trace^2-4*A.det) (by decide : 0 < 2)
  let x := (A.trace+z)/2
  let y := (A.trace-z)/2
  have hx : x+y=A.trace := by unfold x y;ring
  have hy : x*y=A.det := by unfold x y;linear_combination -hz/4
  have he : x ≠ y := by simpa using (roots_distinct hd hi hx hy).2.2 1 one_pos
  obtain ⟨U,a,d,h,h₁,h₂⟩ := eigen_basis he hx hy
  exact ⟨U,a,d,h,roots_distinct hd hi h₁ h₂⟩
end GLPrime.Harmonic
end
end
-- MatrixImage.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G] {a b c d : K} {ρ : G →* M₂ K} {u v : G}
def stabilizer (ρ : G →* M₂ K) : Subgroup G where
  carrier := {g | ρ g 0 1 = 0}
  one_mem' := by simp
  mul_mem' {g h} (hg : ρ g 0 1 = 0) (hh : ρ h 0 1 = 0) := by
    simp [Matrix.mul_apply,Fin.sum_univ_two,hg,hh]
  inv_mem' {g} (hg : ρ g 0 1 = 0) := by
    have hh : ρ (g*g⁻¹) 0 1 = 0 := by simp
    rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,hg,zero_mul,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (endpoints (Or.inl hg)).1
lemma stab (h : ∀ g, Mixed ρ g → ρ g 1 1 = 0)
    (hv : Mixed ρ v) (g : G) (hg : g ∉ stabilizer ρ) : Mixed ρ g := by
  have hu := anti h hv
  change ρ g 0 1 ≠ 0 at hg
  refine ⟨hg,?_⟩
  intro he
  obtain ⟨ha,hd⟩ := endpoints (Or.inr he)
  have hm : Mixed ρ (v*g) := by
    simpa only [Mixed,map_mul,Matrix.mul_apply,Fin.sum_univ_two,hu.1,hu.2,mul_zero,zero_mul, add_zero,zero_add] using And.intro (mul_ne_zero hv.1 hd) (mul_ne_zero hv.2 ha)
  have hs := h _ hm
  rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,hu.2,zero_mul,add_zero] at hs
  exact mul_ne_zero hv.2 hg hs
lemma index_two (h : ∀ g, Mixed ρ g → ρ g 1 1 = 0) (hv : Mixed ρ v) :
    (stabilizer ρ).index = 2 := by
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨v,hv.1,fun g => or_iff_not_imp_right.mpr ?_⟩
  intro hn
  change ρ (g*v) 0 1 = 0
  rw [map_mul,Matrix.mul_apply,Fin.sum_univ_two,(anti h (stab h hv g hn)).1,
    (anti h hv).2,zero_mul,mul_zero,add_zero]
lemma off_stab (h : ∀ g, Mixed ρ g → ρ g 1 1 = 0) (hv : Mixed ρ v)
    (g : G) (hg : g ∉ stabilizer ρ) : (ρ g).trace = 0 := by
  obtain ⟨ha,hd⟩ := anti h (stab h hv g hg)
  simp [Matrix.trace,Fin.sum_univ_two,ha,hd]
def NoPair (ρ : G →* M₂ K) [TopologicalSpace G] :=
  ∀ H : Subgroup G, IsOpen (H:Set G) → H.index = 2 → ∃ g ∉ H, (ρ g).trace ≠ 0
theorem large_of_split [TopologicalSpace G] [IsTopologicalGroup G] [CharZero K]
    (ho : IsOpen {g | (ρ g).trace ≠ 0}) (hc : ¬Commuting ρ) (hp : NoPair ρ)
    (he : ρ u = !![a,0;0,d]) (ha : a ≠ 0) (hd : d ≠ 0)
    (hs : ∀ n : ℕ, 0 < n → a^n ≠ d^n) : Large ρ := by
  by_contra hn
  have h (g : G) (hg : Mixed ρ g) : ρ g 1 1 = 0 := by
    by_contra hv
    exact hn ⟨u,g,a,d,he,ha,hd,hs,hg.1,hg.2,hv⟩
  obtain ⟨v,hv⟩ := mixed_exists hc
  have hu : IsOpen (stabilizer ρ : Set G) := by
    apply (stabilizer ρ).isOpen_of_mem_nhds
    refine mem_of_superset (ho.mem_nhds (x:=(1:G)) (by simp)) fun g hg => ?_
    · by_contra he'
      exact hg (off_stab h hv _ he')
  obtain ⟨g,hg,hg'⟩ := hp _ hu (index_two h hv)
  exact hg' (off_stab h hv g hg)
end GLPrime.Harmonic
end
end
-- MatrixImage.Transport
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G] {a b c d : K} {ρ : G →* M₂ K} {u v : G}
def transport (ρ : G →* M₂ K) (j : K →+* L) (U : (M₂ L)ˣ) : G →* M₂ L where
  toFun x := (U⁻¹).val * j.mapMatrix (ρ x) * U.val
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul,map_mul]
    simp [mul_assoc]
lemma transport_trace (ρ : G →* M₂ K) (j : K →+* L) (U : (M₂ L)ˣ) (x : G) :
    (transport ρ j U x).trace = j (ρ x).trace := by
  change ((U⁻¹).val * j.mapMatrix (ρ x) * U.val).trace = _
  rw [mul_assoc,Matrix.trace_mul_comm,mul_assoc,Units.mul_inv,mul_one]
  simp [Matrix.trace,Fin.sum_univ_two]
lemma transport_det (ρ : G →* M₂ K) (j : K →+* L) (U : (M₂ L)ˣ) (x : G) :
    (transport ρ j U x).det = j (ρ x).det := by
  change ((U⁻¹).val * j.mapMatrix (ρ x) * U.val).det = _
  rw [Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,Units.inv_mul,Matrix.det_one,
    one_mul]
  simp [Matrix.det_fin_two]
lemma transport_non [TopologicalSpace G] (j : K →+* L) (U : (M₂ L)ˣ) (hc : ¬Commuting ρ)
    (hp : NoPair ρ) : ¬Commuting (transport ρ j U) ∧ NoPair (transport ρ j U) := by
  constructor
  · intro h
    apply hc
    intro g h' y
    have e := h g h' y
    rw [transport_trace,transport_trace] at e
    exact j.injective e
  intro H hH hi
  obtain ⟨g,hg,he⟩ := hp H hH hi
  exact ⟨g,hg,by rw [transport_trace];exact (map_ne_zero _).mpr he⟩
theorem exists_large [CharZero L] [IsAlgClosed L] [TopologicalSpace G] [IsTopologicalGroup G]
    (j : K →+* L) (ho : IsOpen {g | (ρ g).trace ≠ 0}) (hc : ¬Commuting ρ) (hp : NoPair ρ)
    (hi : ¬IsIntegral ℤ ((ρ u).trace^2/(ρ u).det)) :
    ∃ U : (M₂ L)ˣ, Large (transport ρ j U) := by
  let A := j.mapMatrix (ρ u)
  have hd : A.det = j (ρ u).det := by simp [A,Matrix.det_fin_two]
  have ht : A.trace = j (ρ u).trace := by simp [A,Matrix.trace,Fin.sum_univ_two]
  have h₁ : A.det ≠ 0 := hd.trans_ne ((map_ne_zero j).mpr (det_ne _ _))
  have h₂ : ¬IsIntegral ℤ (A.trace^2/A.det) := by
    rw [ht,hd,← map_pow,← map_div₀]
    exact fun h => hi ((isIntegral_algHom_iff j.toIntAlgHom j.injective).mp h)
  obtain ⟨U,a,d,he,ha,hd',hs⟩ := angled_basis h₁ h₂
  obtain ⟨hc',hp'⟩ := transport_non j U hc hp
  refine ⟨U,large_of_split (u:=u) ?_ hc' hp' ?_ ha hd' hs⟩
  · simpa only [transport_trace,map_ne_zero] using ho
  change (U⁻¹).val * A * U.val = _
  rw [mul_assoc,he,← mul_assoc,Units.inv_mul,one_mul]
end GLPrime.Harmonic
end
end
-- Image.Even
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.GalChar GLPrime.CubicTrace GLPrime.Growth
open OGP GLPrime.Local
variable {p N k q m ℓ : ℕ} [Fact ℓ.Prime] {a b : ℕ → ℂ}
  {c g : GQ} {χ : DirichletCharacter ℂ N}
open GLPrime.Eisen.Coeff
variable {E K : Type} [Field E] [Field K] {x y z : ℂ}
lemma avoid (hf : Form N k χ a) (hk : Even k) (z : ℂ) (hz : z ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → (a p)^2 ≠ z * (χ p * (p:ℂ)^(k-1)) := by
  let _ : NeZero N := ⟨hf.level.ne'⟩
  choose r hr using fun i : ZMod N => IsAlgClosed.exists_pow_nat_eq (z * χ i)⁻¹ (by decide : 0 < 2)
  obtain ⟨A,hA,ha⟩ := form_collected hf
  let S := (univ : Finset (ZMod N)).image r
  let B := A ⊔ Algebra.adjoin ℚ (S : Set ℂ)
  obtain ⟨M,hM⟩ := (finite_bag (hA.sup (Subalgebra.fg_adjoin_finset S))).bddAbove
  obtain ⟨d,hd⟩ : ∃ d, k-1 = 2*d+1 := by
    obtain ⟨i,hi⟩ := hk
    have := hf.weight
    exact ⟨i-1,by omega⟩
  filter_upwards [eventually_gt_atTop M,eventually_gt_atTop N] with p hm hN hp h
  have he := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf.level hN)
  haveI : Fact p.Prime := ⟨hp⟩
  have hχ : χ p ≠ 0 := norm_ne_zero_iff.mp
    ((OGP.Form.char_p he χ).trans_ne one_ne_zero)
  have h₀ : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hv : (a p*r p/((p^d:ℕ):ℂ))^2 = (p:ℂ) := by
    rw [div_pow,mul_pow,hr,h,hd,pow_succ,pow_mul,Nat.cast_pow]
    field_simp
    ring
  have hh : r p ∈ B := (show Algebra.adjoin ℚ (S:Set ℂ) ≤ B from le_sup_right)
    (Algebra.subset_adjoin (mem_image_of_mem r (mem_univ (p:ZMod N))))
  exact hm.not_ge (hM (show p ∈ {p : ℕ | p.Prime ∧ ∃ z : ℂ, z ∈ B ∧ z^2 = (p:ℂ)} from
    ⟨hp,_,divide_bag B (mul_mem ((show A ≤ B from le_sup_left) (ha p)) hh) (p^d),hv⟩))
lemma bounded (h : Growth.Pair p k x y) (σ : ℂ ≃+* ℂ) (hp : p.Prime) :
    ‖σ (x^2/y)‖ ≤ 4 := by
  obtain ⟨u,v,rfl,rfl,hu,hv⟩ := h
  have hn (z : ℂ) (hz : Pure p k z) : ‖σ z‖ = root k p := by
    rw [root,← hz σ,Real.sqrt_sq (norm_nonneg _)]
  have he := norm_add_le (σ u) (σ v)
  rw [hn u hu,hn v hv] at he
  rw [map_div₀,map_pow,map_add,map_mul,norm_div,norm_pow,norm_mul,hn u hu,hn v hv]
  refine (div_le_iff₀ (mul_pos (root_pos k hp) (root_pos k hp))).mpr ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by ring_nf;exact le_rfl)
lemma remove_int {u : E} (i : E →+* K) (h : IsIntegral ℤ (i u)) : IsIntegral ℤ u :=
  (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp h
def Q (A : M₂ K) := A.trace^2/A.det
def UnboundedRatio (ρ : GQ →* M₂ K) := ∃ g, ¬IsIntegral ℤ (Q (ρ g))
lemma remove_finite (hf : Form N k χ a) (hk : Even k) {s : Set ℂ} (hs : s.Finite) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z ∈ s, (a p)^2 = z * (χ p * (p:ℂ)^(k-1)) → a p = 0 := by
  have h : ∀ᶠ p : ℕ in atTop, ∀ z ∈ s,
      p.Prime → (a p)^2 = z * (χ p * (p:ℂ)^(k-1)) → a p = 0 := by
    apply hs.eventually_all.mpr
    intro z hz
    by_cases he : z = 0
    · filter_upwards with p _ hh
      rw [he,zero_mul] at hh
      exact (sq_eq_zero_iff.mp hh)
    filter_upwards [avoid hf hk z he] with p ht hp hh using (ht hp hh).elim
  filter_upwards [h] with p hp ht z hz using hp z hz ht
end GLPrime.Harmonic
end
end
-- Image.Scalar
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Harmonic
open New GLPrime.PlaceTheory GLPrime.GalChar GLPrime.CubicTrace GLPrime.Growth
open OGP GLPrime.Local
variable {p N k q m ℓ : ℕ} [Fact ℓ.Prime] {a b : ℕ → ℂ}
  {c g : GQ} {χ : DirichletCharacter ℂ N}
open GLPrime.Eisen.Coeff
variable {E K : Type} [Field E] [Field K] {x y z : ℂ}
lemma angle [NumberField E] (i : E →+* ℂ) (j : E →+* ℚ_[ℓ])
    (hf : Form N k χ a) (hk : Even k) (ρ : GQ →* M₂ ℚ_[ℓ]) (hr : Continuous ρ)
    (hv : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ x y : E, i x = a p ∧
      i y = χ p*(p:ℂ)^(k-1) ∧
      ∀ g : GQ, Arithmetic p g → (ρ g).trace = j x ∧ (ρ g).det = j y) :
    UnboundedRatio ρ := by
  by_contra h
  have hh (g : GQ) : IsIntegral ℤ (Q (ρ g)) := by
    by_contra hg
    exact h ⟨g,hg⟩
  let T := {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ 4}
  have hT : T.Finite := NumberField.Embeddings.finite_of_norm_le E ℂ 4
  have hd : Dense {g | (ρ g).trace = 0} := by
    apply dense_arithmetic
    filter_upwards [hv,pure_pairs hf,remove_finite hf hk (hT.image i),
      eventually_gt_atTop N] with p ht hq he hp hpt g hg
    obtain ⟨x,y,hx,hy,hs⟩ := ht
    obtain ⟨hs₁,hs₂⟩ := hs g hg
    have hu : x^2/y ∈ T := by
      refine ⟨remove_int j ?_,fun φ => ?_⟩
      · rw [map_div₀,map_pow,← hs₁,← hs₂]
        exact hh _
      obtain ⟨σ,hσ⟩ := Growth.move i φ
      rw [← hσ,map_div₀ i,map_pow,hx,hy]
      exact bounded hq σ hpt.out
    have hn : (ρ g).det ≠ 0 := isUnit_iff_ne_zero.mp (((Group.isUnit g).map ρ).map Matrix.detMonoidHom)
    rw [hs₂] at hn
    have hy' := (map_ne_zero j).mp hn
    have hz : a p = 0 := by
      refine he hpt.out _ (Set.mem_image_of_mem i hu) ?_
      rw [map_div₀,map_pow,hx,← hy,div_mul_cancel₀ _ ((map_ne_zero i).mpr hy')]
    have hx' : x = 0 := i.injective (by rw [hx,hz,map_zero])
    rw [hs₁,hx',map_zero]
  have hc : Continuous fun g => (ρ g).trace := by
    have he (i : Fin 2) : Continuous (fun x => ρ x i i) :=
      (continuous_apply i).comp ((continuous_apply i).comp hr)
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
    exact (he 0).add (he 1)
  have hz : (ρ 1).trace = 0 := (isClosed_eq hc continuous_const).closure_subset_iff.mpr
    (Set.Subset.refl _) (hd 1)
  simp [Matrix.trace,Fin.sum_univ_two] at hz
end GLPrime.Harmonic
end
end
-- IndexSign.Root
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
def Switch (H : Subgroup GQ) (a : Ω) := ∀ g : GQ, g a = if g ∈ H then a else -a
lemma switched (ho : IsOpen (H:Set GQ)) (h : H.index = 2) :
    ∃ a : Ω, a ≠ 0 ∧ Switch H a := by
  letI : Fact (IsOpen (H:Set GQ)) := ⟨ho⟩
  obtain ⟨x,hx⟩ := Subgroup.index_eq_two_iff_exists_notMem_and'.mp h
  obtain ⟨hx,ht⟩ := hx
  have hv := mt (fixed_subgroup H x).mpr hx
  push Not at hv
  obtain ⟨z,hz⟩ := hv
  let a := algebraMap (fixed H) Ω z
  have he (g : GQ) (hg : g ∈ H) : g a = a := (fixed_subgroup H g).mp hg z
  have hh (g : GQ) (hg : g ∉ H) : g a = x a := by
    apply x.injective
    exact (he (x*g) ((ht g).resolve_right hg)).trans (he (x*x) ((ht x).resolve_right hx)).symm
  refine ⟨a - x a,sub_ne_zero.mpr (Ne.symm hz),fun g => ?_⟩
  rw [map_sub,← AlgEquiv.mul_apply]
  by_cases hg : g ∈ H
  · have hn : g*x ∉ H := fun e => hx ((H.mul_mem_cancel_left hg).mp e)
    rw [if_pos hg,he _ hg,hh _ hn]
  have hn : g*x ∈ H := by
    have hm : x*g ∈ H := (ht g).resolve_right hg
    letI := Subgroup.normal_of_index_eq_two h
    simpa [mul_assoc] using (inferInstance : H.Normal).conj_mem _ hm g
  rw [if_neg hg,hh _ hg,he _ hn,neg_sub]
lemma rational_square {a : Ω} (h : Switch H a) :
    ∃ r : ℚ, algebraMap ℚ Ω r = a^2 := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) _).mpr
  intro g
  rw [map_pow,h g]
  split <;> simp
lemma square_root (ho : IsOpen (H:Set GQ)) (hi : H.index = 2) :
    ∃ (d : ℤ) (x : Ω), d ≠ 0 ∧ x^2 = (d:Ω) ∧ Switch H x := by
  obtain ⟨a,ha,hs⟩ := switched ho hi
  obtain ⟨r,hr⟩ := rational_square hs
  let x := a * r.den
  have hz : x ≠ 0 := mul_ne_zero ha (Nat.cast_ne_zero.mpr r.den_ne_zero)
  have he : x^2 = ((r.num * r.den:ℤ):Ω) := by
    rw [Int.cast_mul,Int.cast_natCast,show x = a*r.den from rfl,mul_pow,← hr,
      show algebraMap ℚ Ω r = (r:Ω) from rfl,Rat.cast_def]
    have hu : (r.den:Ω) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
    field_simp
  refine ⟨r.num*r.den,x,?_,he,fun g => ?_⟩
  · intro h
    rw [h,Int.cast_zero] at he
    exact pow_ne_zero _ hz he
  unfold x
  rw [map_mul,map_natCast,hs g]
  split <;> simp
end GLPrime.IndexSign
end
end
-- IndexSign.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
open IsLocalRing
variable [Fact p.Prime]
lemma euler {R : Type*} [Field R] [CharP R p] {z : R} (h : z^2 = (d:R))
    (hp : Odd p) : z^p = (legendreSym p d:R)*z := by
  have hv := congrArg (ZMod.castHom (dvd_refl p) R) (legendreSym.eq_pow p d)
  rw [map_intCast,map_pow,map_intCast] at hv
  rw [hv,← h,← pow_mul,← pow_succ]
  congr 1
  have ht := Nat.mod_add_div p 2
  rw [Nat.odd_iff.mp hp] at ht
  omega
lemma residue_test {R : Type*} [Field R] [CharP R p] (ht : 2 < p) :
    (legendreSym p d:R) = 1 ↔ legendreSym p d = 1 := by
  refine ⟨?_,fun h => by rw [h,Int.cast_one]⟩
  have hu : (2:R) ≠ 0 := by
    norm_cast
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) ht)
      ((CharP.cast_eq_zero_iff R p 2).mp h)
  have he : legendreSym p d = 0 ∨ legendreSym p d = 1 ∨ legendreSym p d = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact jacobiSym.trichotomy _ _
  intro hh
  rcases he with h|h|h
  · simp [h] at hh
  · exact h
  rw [h,Int.cast_neg,Int.cast_one] at hh
  exact (hu (by linear_combination -hh)).elim
lemma frob {x : Ω} (hd : d ≠ 0) (he : x^2=(d:Ω)) (hs : Switch H x)
    (ht : 2 < p) (hv : d.natAbs < p) (hg : Arithmetic p g) :
    g ∈ H ↔ legendreSym p d = 1 := by
  obtain ⟨A,ha,hf⟩ := hg
  haveI : CharP (ResidueField A) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),← map_natCast (residue A),
      residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
    simpa using ha
  have hx : x ∈ A := by
    rw [← A.valuation_le_one_iff]
    by_contra! h
    have hu := one_lt_pow₀ h (by decide : (2:ℕ) ≠ 0)
    rw [← map_pow,he] at hu
    exact hu.not_ge ((A.valuation_le_one_iff _).mpr (intCast_mem A d))
  let y : A := ⟨x,hx⟩
  let f := residue A
  have hh : f y ^ 2 = (d:ResidueField A) := by
    rw [← map_pow,← map_intCast f]
    exact congrArg f (Subtype.ext he)
  have hn : f y ≠ 0 := by
    intro h
    rw [h,zero_pow two_ne_zero] at hh
    have hu := (CharP.intCast_eq_zero_iff (ResidueField A) p d).mp hh.symm
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hd) hv (by simpa using Int.natAbs_dvd_natAbs.mpr hu)
  let r : ℤ := if g ∈ H then 1 else -1
  have hu : (r:Ω)*x = g x := by rw [hs g];unfold r;split <;> simp
  have hh' : f ((r:A)*y) = f y ^ p := by
    rw [← map_pow,← sub_eq_zero,← map_sub,residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation ((r:Ω)*x-x^p) < 1
    rw [hu]
    exact hf.valuation_sub_pow_lt_one ((A.valuation_le_one_iff _).mpr hx)
  have po := (Fact.out : p.Prime).odd_of_ne_two ht.ne'
  rw [map_mul,map_intCast,euler hh po] at hh'
  have hl := mul_right_cancel₀ hn hh'
  rw [← residue_test (R:=ResidueField A) ht,← hl]
  by_cases h : g ∈ H
  · simp [r,h]
  simp only [r,h,if_false,Int.cast_neg,Int.cast_one,false_iff]
  intro he'
  have he₂ : ((2:ℕ):ResidueField A) = 0 := by push_cast;linear_combination -he'
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) ht
    ((CharP.cast_eq_zero_iff (ResidueField A) p 2).mp he₂)
end GLPrime.IndexSign
end
end
-- IndexSign.Jacobi
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
variable [NeZero N]
lemma odd_unit (hN : N = 4*d.natAbs) (x : (ZMod N)ˣ) : Odd (x:ZMod N).val := by
  apply Nat.coprime_two_right.mp
  refine (ZMod.val_coe_unit_coprime x).of_dvd_right ?_
  omega
def value (d : ℤ) (x : (ZMod N)ˣ) : ℂ := jacobiSym d (x:ZMod N).val
lemma value_power (hN : N = 4*d.natAbs) (x : (ZMod N)ˣ) : value d x ^ 2 = 1 := by
  have ht : d.natAbs.Coprime (x:ZMod N).val :=
    ((ZMod.val_coe_unit_coprime x).of_dvd_right (show d.natAbs ∣ N by
      rw [hN];exact dvd_mul_left _ _)).symm
  have he : Int.gcd d ((x:ZMod N).val:ℤ) = 1 := by
    simpa only [Int.gcd,Int.natAbs_natCast] using ht.gcd_eq_one
  rw [value,← Int.cast_pow,jacobiSym.sq_one he,Int.cast_one]
lemma value_at (hN : N = 4*d.natAbs) (x : (ZMod N)ˣ) (hn : Odd n)
    (he : (n:ZMod N) = x) : value d x = (jacobiSym d n:ℂ) := by
  rw [value,← he,ZMod.val_natCast,hN,jacobiSym.mod_right d hn]
lemma value_product (hN : N = 4*d.natAbs) (x y : (ZMod N)ˣ) :
    value d (x*y) = value d x * value d y := by
  have hx := odd_unit hN x
  have hy := odd_unit hN y
  rw [value_at hN _ (hx.mul hy) (by simp),jacobiSym.mul_right' _ hx.pos.ne' hy.pos.ne',
    Int.cast_mul]
  rfl
def hom (hN : N = 4*d.natAbs) : (ZMod N)ˣ →* ℂˣ where
  toFun x := ⟨value d x,value d x,by rw [← sq,value_power hN],
    by rw [← sq,value_power hN]⟩
  map_one' := by
    apply Units.ext
    change value d (1:(ZMod N)ˣ) = 1
    rw [value_at hN _ (by decide : Odd 1) (by simp),jacobiSym.one_right,Int.cast_one]
  map_mul' x y := Units.ext (value_product hN x y)
def symbol (hN : N = 4*d.natAbs) : DirichletCharacter ℂ N := MulChar.ofUnitHom (hom hN)
lemma symbol_square (hN : N = 4*d.natAbs) : symbol hN ^ 2 = 1 := by
  apply MulChar.ext
  intro x
  rw [MulChar.pow_apply_coe,MulChar.one_apply_coe,symbol,MulChar.ofUnitHom_coe]
  exact value_power hN x
lemma symbol_at (hN : N = 4*d.natAbs) (hn : n.Coprime N) (ho : Odd n) :
    symbol hN n = (jacobiSym d n:ℂ) := by
  let x := ZMod.unitOfCoprime n hn
  have he : (n:ZMod N) = x := by simp [x]
  rw [symbol,he,MulChar.ofUnitHom_coe]
  exact value_at hN x ho he
end GLPrime.IndexSign
end
end
-- IndexSign.Character
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
open NumberField
theorem arithmetic_exists (hp : p.Prime) : ∃ g, Arithmetic p g := by
  have he := (ratPlace hp).isPlaceOver_placeOver
  obtain ⟨g,hg⟩ := he.exists_isFrob GQ
  have ht := he.valuation_q_lt_one
  rw [q_ratPlace] at hg ht
  exact ⟨g,_,ht,hg⟩
theorem attached (ho : IsOpen (H:Set GQ)) (hi : H.index = 2) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ g : GQ, Arithmetic p g →
        (g ∈ H ↔ ψ p = 1) := by
  obtain ⟨d,x,hd,he,hs⟩ := square_root ho hi
  let q := 4 * d.natAbs
  have hq : 0 < q := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hd)
  letI : NeZero q := ⟨hq.ne'⟩
  let ψ : DirichletCharacter ℂ q := symbol (d:=d) (N:=q) rfl
  have hv : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ g : GQ, Arithmetic p g →
      (g ∈ H ↔ ψ p = 1) := by
    filter_upwards [eventually_gt_atTop q,eventually_gt_atTop 2,
      eventually_gt_atTop d.natAbs] with p hp ht hu h g hg
    have hn := h.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hp)
    have hm : ψ p = (legendreSym p d:ℂ) := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      exact symbol_at _ hn (h.out.odd_of_ne_two ht.ne')
    rw [hm,frob hd he hs ht hu hg]
    norm_cast
  refine ⟨q,hq,ψ,?_,symbol_square _,hv⟩
  intro h
  have ht : Dense (H:Set GQ) := by
    apply dense_arithmetic (P:=fun g => g ∈ H)
    filter_upwards [hv,eventually_gt_atTop q] with p hp ht hP g hg
    refine (hp g hg).mpr ?_
    rw [h]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr
      (hP.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq ht)))
  obtain ⟨y,hy,_⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hi
  exact hy ((H.isClosed_of_isOpen ho).closure_subset_iff.mpr (Set.Subset.refl _) (ht y))
end GLPrime.IndexSign
end
end
-- IndexSign.CM
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.IndexSign
open New GLPrime.PlaceTheory GLPrime.QuarticField
variable {H : Subgroup GQ} {g y : GQ} {d : ℤ} {p n N : ℕ}
open GLPrime.Harmonic
variable {ℓ k : ℕ} [Fact ℓ.Prime] {a : ℕ → ℂ} {ρ : GQ →* M₂ ℚ_[ℓ]}
theorem no_pair (hn : ¬HolShift.HasCM a)
    (hb : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ g : GQ, Arithmetic p g →
      (ρ g).trace = 0 → a p = 0) : NoPair ρ := by
  intro H ho hi
  by_contra! he
  obtain ⟨q,hq,ψ,hψ,hv,ha⟩ := attached ho hi
  apply hn
  refine ⟨q,hq,ψ,hψ,hv,eventually_atTop.mp ?_⟩
  filter_upwards [hb,ha] with p hp h hp'
  letI : Fact p.Prime := ⟨hp'⟩
  obtain ⟨g,hg⟩ := arithmetic_exists hp'
  by_cases hu : g ∈ H
  · rw [(h g hg).mp hu,mul_one]
  rw [hp g hg (he g hu),zero_mul]
theorem table_no_pair (T : Table ℓ g k a) (hn : ¬HolShift.HasCM a) : NoPair T.ρ := by
  letI := T.field
  refine no_pair hn ?_
  filter_upwards [T.primes] with p h _ y hy hz
  obtain ⟨x,_,hx,ht,_⟩ := h.2 1
  have he : T.localMap x = 0 := (ht y hy).symm.trans hz
  have hx' : x=0 := T.localMap.injective (by rw [he,map_zero])
  simpa [hx'] using hx.symm
end GLPrime.IndexSign
end
end
-- Exponents.Digits
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
lemma digit_zero : toZModPow k x = 0 ↔ ((p:ℤ_[p]))^k ∣ x := by
  rw [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton]
lemma digit_eq : toZModPow k x = toZModPow k y ↔ ((p:ℤ_[p]))^k ∣ x - y := by
  rw [← digit_zero,map_sub,sub_eq_zero]
lemma lower (h : toZModPow k x = toZModPow k y) (hb : b ≤ k) :
    toZModPow b x = toZModPow b y :=
  digit_eq.mpr ((pow_dvd_pow _ hb).trans (digit_eq.mp h))
lemma opposite (h : ¬ ((p:ℤ_[p]))^(k+1) ∣ x) : x ∣ ((p:ℤ_[p]))^k := by
  have hn : x ≠ 0 := by rintro rfl;exact h (dvd_zero _)
  have hv : x.valuation ≤ k := by
    by_contra! ht
    exact h (Ideal.mem_span_singleton.mp ((mem_span_pow_iff_le_valuation x hn _).mpr ht))
  nth_rw 1 [unitCoeff_spec hn]
  simpa [Units.isUnit,IsUnit.dvd_mul_left] using pow_dvd_pow ((p:ℤ_[p])) hv
lemma cancel (hx : ¬((p:ℤ_[p]))^(b+1) ∣ x) (h : ((p:ℤ_[p]))^(b+k) ∣ x*y) : ((p:ℤ_[p]))^k ∣ y := by
  have ht := h.trans (mul_dvd_mul_right (opposite hx) y)
  rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))] at ht
  exact ht
lemma digit_distinct (hn : x ≠ y) :
    ∀ᶠ b : ℕ in atTop, toZModPow b x ≠ toZModPow b y := by
  obtain ⟨a,ha⟩ : ∃ a, toZModPow a x ≠ toZModPow a y := by
    by_contra! h
    exact hn (ext_of_toZModPow.mp h)
  filter_upwards [eventually_ge_atTop a] with b hb h using ha (lower h hb)
end GLPrime.LinearGrowth
end
end
-- Exponents.Newton
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
lemma factorial_bound (n : ℕ) : (n.factorial : (ℤ_[p])) ∣ ((p:ℤ_[p]))^n := by
  apply opposite
  have ht : FiniteMultiplicity p n.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,Nat.factorial_pos n⟩
  have h := ht.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_of_le (multiplicity_factorial_le p n))
  rw [← Int.cast_natCast n.factorial,PadicInt.pow_p_dvd_int_iff]
  exact_mod_cast h
def smallFalling (p j : ℕ) [Fact p.Prime] : (ℤ_[p])[X] :=
  ∏ i ∈ range j, (X - C ((p:ℤ_[p]) * i))
lemma falling_at (n j : ℕ) :
    (smallFalling p j).eval (((p:ℤ_[p]))*(n:(ℤ_[p]))) = ((p:ℤ_[p]))^j * (n.descFactorial j:(ℤ_[p])) := by
  rw [← descPochhammer_eval_eq_descFactorial,descPochhammer_eval_eq_prod_range]
  simp [smallFalling,eval_prod,← mul_sub,Finset.prod_mul_distrib]
lemma binomial_piece (h : ((p:ℤ_[p]))^2 ∣ x) (j : ℕ) : ∃ P : (ℤ_[p])[X],
    ∀ n : ℕ, P.eval (((p:ℤ_[p]))*(n:(ℤ_[p]))) = x^j * (n.choose j:(ℤ_[p])) := by
  obtain ⟨b,hb⟩ := factorial_bound (p:=p) j
  obtain ⟨a,ha⟩ := h
  refine ⟨C (b*a^j) * smallFalling p j,fun n => ?_⟩
  rw [eval_mul,eval_C,falling_at,ha,mul_pow,← pow_mul,mul_comm 2,pow_mul,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [hb]
  ring
lemma truncate (h : ((p:ℤ_[p])) ∣ x) (n k : ℕ) :
    toZModPow k ((1+x)^n) =
      toZModPow k (∑ j ∈ range k, x^j * (n.choose j:(ℤ_[p]))) := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one,map_sum]
  by_cases hn : n+1 ≤ k
  · apply Finset.sum_subset (range_mono hn)
    intro j _ hj
    simp only [mem_range,not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]
  symm
  apply Finset.sum_subset (range_mono (by omega : k ≤ n+1))
  intro j _ hj
  have he := (pow_dvd_pow ((p:ℤ_[p])) (show k ≤ j by simpa using hj)).trans (pow_dvd_pow_of_dvd h j)
  exact digit_zero.mpr (he.trans (dvd_mul_right _ _))
lemma approximate (hx : ((p:ℤ_[p]))^2 ∣ x-1) (k : ℕ) :
    ∃ P : (ℤ_[p])[X], ∀ n : ℕ, toZModPow k (P.eval (((p:ℤ_[p]))*(n:(ℤ_[p])))) = toZModPow k (x^n) := by
  choose P hP using binomial_piece hx
  have h : ((p:ℤ_[p])) ∣ x-1 := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hx
  refine ⟨∑ j ∈ range k, P j,fun n => ?_⟩
  rw [eval_finsetSum]
  simp only [hP]
  simpa only [show (1:(ℤ_[p]))+(x-1)=x by ring] using (truncate h n k).symm
end GLPrime.LinearGrowth
end
end
-- Exponents.Schwarz
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {ι : Type*} {s : Finset ι}
lemma separation (P : (ℤ_[p])[X]) {a c : (ℤ_[p])} (h : toZModPow b (P.eval a) ≠ toZModPow b (P.eval c)) :
    toZModPow b a ≠ toZModPow b c :=
  fun he => h (digit_eq.mpr ((digit_eq.mp he).trans (sub_dvd_eval_sub a c P)))
lemma division (P : (ℤ_[p])[X]) (a : (ℤ_[p])) :
    ∃ Q : (ℤ_[p])[X], ∀ x : (ℤ_[p]), P.eval x = P.eval a + (x-a)*Q.eval x := by
  obtain ⟨Q,hQ⟩ := X_sub_C_dvd_sub_C_eval (a:=a) (p:=P)
  refine ⟨Q,fun x => ?_⟩
  have he := congrArg (Polynomial.eval x) hQ
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at he
  exact (sub_eq_iff_eq_add'.mp he)
lemma schwarz {w : ι → (ℤ_[p])} (P : (ℤ_[p])[X]) (hs : ∀ i ∈ s, ((p:ℤ_[p])) ∣ w i)
    (he : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → toZModPow (p:=p) (b+1) (w i) ≠ toZModPow (p:=p) (b+1) (w j))
    (hz : ∀ i ∈ s, ((p:ℤ_[p]))^((b+1)*s.card) ∣ P.eval (w i)) (hx : ((p:ℤ_[p])) ∣ x) :
    ((p:ℤ_[p]))^s.card ∣ P.eval x := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    have ht := hz a (mem_insert_self _ _)
    obtain ⟨Q,hQ⟩ := division P (w a)
    have hq : ((p:ℤ_[p]))^s.card ∣ Q.eval x := by
      refine ih Q (fun i hi => hs i (mem_insert_of_mem hi))
        (fun i hi j hj => he i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) ?_
      intro i hi
      have ht' := hz i (mem_insert_of_mem hi)
      have he' := he i (mem_insert_of_mem hi) a (mem_insert_self _ _)
        (fun e => ha (e ▸ hi))
      have hu := dvd_sub ht' ht
      rw [hQ (w i),add_sub_cancel_left] at hu
      apply cancel (b:=b) (x:=w i-w a) (mt digit_eq.mpr he')
      refine (pow_dvd_pow _ ?_).trans hu
      rw [card_insert_of_notMem ha,mul_add,mul_one]
      omega
    rw [hQ,card_insert_of_notMem ha]
    apply dvd_add
    · apply Dvd.dvd.trans _ ht
      rw [card_insert_of_notMem ha]
      exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
    rw [pow_succ']
    exact mul_dvd_mul (dvd_sub hx (hs a (mem_insert_self _ _))) hq
end GLPrime.LinearGrowth
end
end
-- Exponents.Curve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {ι : Type*} {L : ℕ}
def Coherent (f g : ι → (ℤ_[p])) : Prop :=
  ∀ k : ℕ, ∃ X Y : (ℤ_[p]), ((p:ℤ_[p]))^2 ∣ X-1 ∧ ((p:ℤ_[p]))^2 ∣ Y-1 ∧
    ∀ i, ∃ t : ℕ, toZModPow k (f i) = toZModPow k (X^t) ∧
      toZModPow k (g i) = toZModPow k (Y^t)
abbrev Slot (L : ℕ) := Fin (L+1) × Fin (L+1)
def mon {A : Type*} [CommRing A] (i : Slot L) (x y : A) :=
  x^i.1.val * y^i.2.val
def form {A : Type*} [CommRing A] (c : Slot L → ℤ) (x y : A) :=
  ∑ i, (c i : A) * mon i x y
lemma mon_power {A : Type*} [CommRing A] (i : Slot L) (x y : A) (t : ℕ) :
    mon i (x^t) (y^t) = (mon i x y)^t := by
  simp only [mon,mul_pow,← pow_mul,mul_comm t]
lemma form_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (c : Slot L → ℤ) (x y : A) :
    φ (form c x y) = form c (φ x) (φ y) := by
  simp only [form,mon,map_sum,map_mul,map_pow,map_intCast]
lemma form_eval (c : Slot L → ℤ) (P Q : (ℤ_[p])[X]) (w : (ℤ_[p])) :
    (form c P Q).eval w = form c (P.eval w) (Q.eval w) :=
  form_map (evalRingHom w) c P Q
lemma sep_index (s : Finset ι) {f : ι → (ℤ_[p])} (ho : Set.InjOn f (s : Set ι)) :
    ∃ b : ℕ, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      toZModPow (p:=p) (b+1) (f i) ≠ toZModPow (p:=p) (b+1) (f j) := by
  have hv : ∀ᶠ b : ℕ in atTop, ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      toZModPow (p:=p) b (f i) ≠ toZModPow (p:=p) b (f j) := by
    apply (eventually_all_finset s).mpr
    intro i hi
    apply (eventually_all_finset s).mpr
    intro j hj
    by_cases h : i = j
    · exact Eventually.of_forall (fun b hn => (hn h).elim)
    filter_upwards [digit_distinct (show f i ≠ f j from mt (ho hi hj) h)] with b hb _ using hb
  obtain ⟨b,hb⟩ := hv.exists
  exact ⟨b, fun i hi j hj hij h => hb i hi j hj hij (lower h (Nat.le_succ b))⟩
end GLPrime.LinearGrowth
end
end
-- Exponents.Auxiliary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {L D H : ℕ}
lemma slot_size (L : ℕ) : Fintype.card (Slot L) = (L+1)^2 := by
  simp [Slot,sq]
lemma count_arrays (h : D*D < H*(L+1)^2) :
    Fintype.card (Fin D → ZMod (p^D)) < Fintype.card (Slot L → Fin (p^H)) := by
  have : NeZero (p^D) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,slot_size,← pow_mul]
  exact Nat.pow_lt_pow_right hp.out.one_lt h
lemma auxiliary (h : D*D < H*(L+1)^2) (e : Slot L → ZMod (p^D)) :
    ∃ c : Slot L → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ (p:ℤ)^H) ∧
      ∀ r : ℕ, r < D → ∑ i, (c i : ZMod (p^D)) * e i ^ r = 0 := by
  let a (v : Slot L → Fin (p^H)) (r : Fin D) :=
    ∑ i, ((v i).val : ZMod (p^D)) * e i ^ r.val
  obtain ⟨v,w,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt a (count_arrays h)
  refine ⟨fun i => (v i).val - (w i).val,?_,?_,?_⟩
  · intro hu
    apply hne
    funext i
    have he' := congrFun hu i
    change ((v i).val:ℤ) - (w i).val = 0 at he'
    exact Fin.ext (Int.ofNat_injective (sub_eq_zero.mp he'))
  · intro i
    have hv : ((v i).val:ℤ) < (p:ℤ)^H := by exact_mod_cast (v i).isLt
    have hw : ((w i).val:ℤ) < (p:ℤ)^H := by exact_mod_cast (w i).isLt
    dsimp only
    exact abs_le.mpr ⟨by omega,by omega⟩
  · intro r hr
    simp only [Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
    exact congrFun he ⟨r,hr⟩
end GLPrime.LinearGrowth
end
end
-- Exponents.Transport
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {ι : Type*} {L : ℕ}
lemma extrapolate {f g : ι → (ℤ_[p])} (hc : Coherent f g)
    (s : Finset ι) (ho : Set.InjOn f (s : Set ι)) (c : Slot L → ℤ)
    (hz : ∀ i ∈ s, form c (f i) (g i) = 0) (j : ι) :
    ((p:ℤ_[p]))^s.card ∣ form c (f j) (g j) := by
  obtain ⟨b,hb⟩ := sep_index s ho
  let k := (b+1)*(s.card+1)
  have hbk : b+1 ≤ k := Nat.le_mul_of_pos_right _ (by omega)
  have hsk : (b+1)*s.card ≤ k := Nat.mul_le_mul_left _ (by omega)
  have hck : s.card ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hsk
  obtain ⟨X,Y,hX,hY,ht⟩ := hc k
  choose t ht ht' using ht
  obtain ⟨P,hP⟩ := approximate hX k
  obtain ⟨Q,hQ⟩ := approximate hY k
  let w := fun i => ((p:ℤ_[p]))*(t i:(ℤ_[p]))
  have hw (i : ι) : ((p:ℤ_[p])) ∣ w i := dvd_mul_right _ _
  have he (i : ι) :
      toZModPow k ((form c P Q).eval (w i)) = toZModPow k (form c (f i) (g i)) := by
    rw [form_eval,form_map,form_map,ht i,ht' i,hP (t i),hQ (t i)]
  have hs (i) (hi : i ∈ s) (a) (ha : a ∈ s) (hia : i ≠ a) :
      toZModPow (p:=p) (b+1) (w i) ≠ toZModPow (p:=p) (b+1) (w a) := by
    apply separation P
    rw [lower (hP (t i)) hbk,lower (hP (t a)) hbk,← lower (ht i) hbk,← lower (ht a) hbk]
    exact hb i hi a ha hia
  have hu (i) (hi : i ∈ s) : ((p:ℤ_[p]))^((b+1)*s.card) ∣ (form c P Q).eval (w i) := by
    apply digit_zero.mp
    rw [lower (he i) hsk,hz i hi,map_zero]
  apply digit_zero.mp
  rw [← lower (he j) hck]
  exact digit_zero.mpr (schwarz (form c P Q) (fun i _ => hw i) hs hu (hw j))
end GLPrime.LinearGrowth
end
end
-- Exponents.Existence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {ι : Type*} {L D H : ℕ}
lemma mon_principal (hx : ((p:ℤ_[p]))^2 ∣ x-1) (hy : ((p:ℤ_[p]))^2 ∣ y-1) (i : Slot L) :
    ((p:ℤ_[p])) ∣ mon i x y - 1 := by
  have hx' := lower (digit_eq.mpr hx) (by decide : (1:ℕ) ≤ 2)
  have hy' := lower (digit_eq.mpr hy) (by decide : (1:ℕ) ≤ 2)
  rw [← pow_one ((p:ℤ_[p])),← digit_eq,mon,map_mul,map_pow,map_pow,hx',hy',map_one,one_pow,one_pow,one_mul]
lemma moment_to_zero (hx : ((p:ℤ_[p]))^2 ∣ x-1) (hy : ((p:ℤ_[p]))^2 ∣ y-1) (c : Slot L → ℤ)
    (he : ∀ r : ℕ, r < D →
      ∑ i, (c i : ZMod (p^D)) * (toZModPow D (mon i x y - 1)) ^ r = 0)
    (t : ℕ) : toZModPow D (form c (x^t) (y^t)) = 0 := by
  have hu (i : Slot L) : toZModPow D ((mon i x y)^t) =
      ∑ r ∈ range D, (toZModPow D (mon i x y - 1)) ^ r * (t.choose r : ZMod (p^D)) := by
    simpa only [show 1 + (mon i x y - 1) = mon i x y by ring,map_sum,map_mul,map_pow,map_natCast]
      using truncate (mon_principal hx hy i) t D
  unfold form
  rw [map_sum]
  simp only [map_mul,map_intCast,mon_power,hu,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r hr => by rw [← Finset.sum_mul,he r (mem_range.mp hr),zero_mul]
lemma construct {f g : ι → (ℤ_[p])} (hc : Coherent f g) (h : D*D < H*(L+1)^2) :
    ∃ c : Slot L → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ (p:ℤ)^H) ∧
      ∀ j, ((p:ℤ_[p]))^D ∣ form c (f j) (g j) := by
  obtain ⟨x,y,hx,hy,ht⟩ := hc D
  obtain ⟨c,hn,hc',he⟩ := auxiliary h (fun i => toZModPow D (mon i x y - 1))
  refine ⟨c,hn,hc',?_⟩
  intro j
  obtain ⟨t,hu,hv⟩ := ht j
  rw [← digit_zero,form_map,hu,hv,← form_map]
  exact moment_to_zero hx hy c he t
end GLPrime.LinearGrowth
end
end
-- Exponents.Parameters
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
lemma cost (C b t : ℕ) (hb : 1 ≤ b) (ht : b^3 ≤ t) :
    C*(b^7 + (b^4+1)*(t+1) + 1) < (6*C+1)*b^4*t := by
  have hb' : 1 ≤ b^4 := one_le_pow₀ hb
  have ht' : 1 ≤ t := (one_le_pow₀ hb).trans ht
  have hb7 : b^7 ≤ b^4*t := by
    rw [show (7:ℕ)=4+3 by rfl,pow_add]
    gcongr
  calc
    C*(b^7 + (b^4+1)*(t+1) + 1) ≤ C*(b^4*t+(b^4+b^4)*(t+t)+b^4*t) := by
      have hu : 1 ≤ b^4*t := one_le_mul_of_one_le_of_one_le hb' ht'
      gcongr
    _ = 6*C*b^4*t := by ring
    _ < (6*C+1)*b^4*t := by gcongr;omega
lemma parameters (C : ℕ) : ∃ L H D T : ℕ,
    D*D < H*(L+1)^2 ∧
    C*(H+(L+1)*(T+1)+1) < D ∧
    ∀ t : ℕ, T ≤ t → C*(H+(L+1)*((t+1)+1)+1) < (t+1)^3 := by
  let A := 6*C+1
  let b := A^2+1
  have hb : 1 ≤ b := Nat.succ_pos _
  have ha : A ≤ b := Nat.le_succ_of_le (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) A)
  refine ⟨b^4,b^7,A*b^7,b^3,?_,?_,?_⟩
  · calc
      A*b^7*(A*b^7) = A^2*(b^7)^2 := by ring
      _ < b*(b^7)^2 := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
      _ = b^7*(b^4)^2 := by ring
      _ ≤ b^7*(b^4+1)^2 := by gcongr;omega
  · calc
      _ < A*b^4*b^3 := cost C b _ hb le_rfl
      _ = _ := by ring
  intro t ht
  have ht' : b^3 ≤ t+1 := Nat.le_succ_of_le ht
  calc
    _ < A*b^4*(t+1) := cost C b _ hb ht'
    _ ≤ (b^2)*b^4*(t+1) := by
      have hv : A ≤ b^2 := ha.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) b)
      gcongr
    _ = (b^3)^2*(t+1) := by ring
    _ ≤ (t+1)^2*(t+1) := by gcongr
    _ = (t+1)^3 := by ring
end GLPrime.LinearGrowth
end
end
-- Exponents.Box
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
abbrev Triple := Fin 3 → ℕ
def box (t : ℕ) : Finset Triple := Fintype.piFinset fun _ => range (t+1)
lemma mem_box {t : ℕ} {e : Triple} : e ∈ box t ↔ ∀ i, e i ≤ t := by
  simp [box,Fintype.mem_piFinset,Nat.lt_succ_iff]
lemma size_box (t : ℕ) : (box t).card = (t+1)^3 := by
  simp [box]
def Linear (f g : Triple → (ℤ_[p])) : Prop :=
  ∃ C : ℕ, ∀ (L H t m : ℕ) (c : Slot L → ℤ) (_ : ∀ i, |c i| ≤ (p:ℤ)^H)
    (e : Triple) (_ : e ∈ box t), ((p:ℤ_[p]))^m ∣ form c (f e) (g e) →
      C*(H+(L+1)*(t+1)+1) < m → form c (f e) (g e) = 0
lemma all_zero {f g : Triple → (ℤ_[p])} (hc : Coherent f g) (hf : Function.Injective f)
    (hg : Linear f g) :
    ∃ (L : ℕ) (c : Slot L → ℤ), c ≠ 0 ∧ ∀ e, form c (f e) (g e) = 0 := by
  obtain ⟨C,hC⟩ := hg
  obtain ⟨L,H,D,T,hd,hi,hstep⟩ := parameters C
  obtain ⟨c,hn,hc',ha⟩ := construct hc hd
  have h (t : ℕ) (ht : T ≤ t) : ∀ e ∈ box t, form c (f e) (g e) = 0 := by
    induction t,ht using Nat.le_induction with
    | base => exact fun e he => hC L H T D c hc' e he (ha e) hi
    | succ t ht ih =>
      intro e he
      have hu := extrapolate hc (box t) hf.injOn c ih e
      rw [size_box] at hu
      exact hC L H (t+1) _ c hc' e he hu (hstep t ht)
  refine ⟨L,c,hn,fun e => h (T + ∑ i, e i) (Nat.le_add_right _ _) e ?_⟩
  apply mem_box.mpr
  intro i
  exact le_trans (Finset.single_le_sum (f:=e) (fun _ _ => Nat.zero_le _) (mem_univ i))
    (Nat.le_add_left _ _)
end GLPrime.LinearGrowth
end
end
-- Exponents.Six
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
def combination {A : Type*} [CommMonoid A] (x : Fin 3 → A) (e : Triple) :=
  ∏ i, x i ^ e i
lemma combination_single {A : Type*} [CommMonoid A] (x : Fin 3 → A) (n : ℕ) :
    combination x (fun i => if i = 0 then n else 0) = x 0 ^ n := by
  rw [combination,Finset.prod_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · simp
lemma distinct_powers {L : ℕ} (h : Function.Injective (fun i : Slot L => mon i x y))
    (c : Slot L → ℤ) (hz : ∀ n : ℕ, form c (x^n) (y^n) = 0) :
    c = 0 := by
  let e := (Fintype.equivFin (Slot L)).symm
  have he := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (h.comp e.injective)
    (v:=fun i => (c (e i) : (ℤ_[p]))) (by
      intro i
      have hv := hz i.val
      simp only [form,mon_power] at hv
      exact (e.sum_comp (fun j => (c j:(ℤ_[p])) * mon j x y ^ i.val)).trans hv)
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  have hv : (c (e j):(ℤ_[p])) = 0 := congrFun he j
  simpa using hv
lemma six (x y : Fin 3 → (ℤ_[p])) (hc : Coherent (combination x) (combination y))
    (hf : Function.Injective (combination x)) (hg : Linear (combination x) (combination y)) :
    ∃ (L : ℕ) (i j : Slot L), i ≠ j ∧ mon i (x 0) (y 0) = mon j (x 0) (y 0) := by
  obtain ⟨L,c,hn,hz⟩ := all_zero hc hf hg
  by_contra! h
  apply hn
  apply distinct_powers (x:=x 0) (y:=y 0) (fun i j he => by_contra fun hn' => h L i j hn' he) c
  intro n
  simpa only [combination_single] using hz (fun i => if i = 0 then n else 0)
end GLPrime.LinearGrowth
end
end
-- Exponents.Norm
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
open IntermediateField
variable {E : Type} [Field E] [NumberField E]
lemma norm_integer {z : E} (hz : IsIntegral ℤ z) :
    ∃ a : ℤ, (a:ℚ) = Algebra.norm ℚ z ∧ (minpoly ℤ z).coeff 0 ∣ a := by
  let r := Module.finrank (adjoin ℚ ({z} : Set E)) E
  let d := (adjoin.powerBasis (hz.tower_top (A:=ℚ))).dim
  refine ⟨((-1)^d * (minpoly ℤ z).coeff 0)^r,?_,
    dvd_pow (dvd_mul_left _ _) (show r ≠ 0 from Module.finrank_pos.ne')⟩
  rw [Algebra.norm_eq_norm_adjoin ℚ z,← adjoin.powerBasis_gen (hz.tower_top (A:=ℚ)),
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,adjoin.powerBasis_gen,minpoly_gen,
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz,coeff_map]
  simp [d,r]
lemma coeff_divides (σ : E →+* ℚ_[p]) {z : E} (he : σ z = (x : ℚ_[p])) :
    x ∣ (((minpoly ℤ z).coeff 0 : ℤ) : (ℤ_[p])) := by
  have hu : ((minpoly ℤ z).map (algebraMap ℤ (ℤ_[p]))).IsRoot x := by
    rw [IsRoot,eval_map_algebraMap]
    apply (show Function.Injective (PadicInt.Coe.ringHom (p:=p)) from fun _ _ h => Subtype.ext h)
    let σ' : E →ₐ[ℤ] ℚ_[p] := σ.toIntAlgHom
    let φ := (PadicInt.Coe.ringHom (p:=p)).toIntAlgHom
    change φ (aeval x (minpoly ℤ z)) = φ 0
    rw [← aeval_algHom_apply,show φ x = σ' z from he.symm,aeval_algHom_apply,minpoly.aeval,
      map_zero,map_zero]
  simpa [coeff_map] using hu.dvd_coeff_zero
lemma digits_le_norm (σ : E →+* ℚ_[p]) {z : E} (hz : IsIntegral ℤ z)
    (he : σ z = (x : ℚ_[p])) (hd : ((p:ℤ_[p]))^m ∣ x) (hn : z ≠ 0) :
    (p:ℝ)^m ≤ ∏ τ : E →ₐ[ℚ] ℂ, ‖τ z‖ := by
  obtain ⟨a,ha,hd'⟩ := norm_integer hz
  have h : (p:ℤ)^m ∣ a := by
    rw [← PadicInt.pow_p_dvd_int_iff]
    exact (hd.trans (coeff_divides σ he)).trans (map_dvd (Int.castRingHom (ℤ_[p])) hd')
  have hne : a ≠ 0 := by
    intro ht
    exact Algebra.norm_ne_zero_iff.mpr hn (ha.symm.trans (by simp [ht]))
  have hu := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h)
  rw [← norm_prod,← Algebra.norm_eq_prod_embeddings ℚ ℂ,← ha,map_intCast,Complex.norm_intCast]
  exact_mod_cast hu
end GLPrime.LinearGrowth
end
end
-- Exponents.Magnitude
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
open IntermediateField
variable {E : Type} [Field E] [NumberField E]
variable {L t H B : ℕ} {a b' : Fin 3 → E}
lemma input_bound (a b : Fin 3 → E) (p : ℕ) [hp : Fact p.Prime] :
    ∃ B : ℕ, ∀ τ : E →ₐ[ℚ] ℂ, ∀ i, ‖τ (a i)‖ ≤ (p:ℝ)^B ∧ ‖τ (b i)‖ ≤ (p:ℝ)^B := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < p by exact_mod_cast hp.out.one_lt)
  suffices ∀ᶠ B : ℕ in atTop, ∀ τ : E →ₐ[ℚ] ℂ, ∀ i, ‖τ (a i)‖ ≤ (p:ℝ)^B ∧
      ‖τ (b i)‖ ≤ (p:ℝ)^B from this.exists
  apply eventually_all.mpr
  intro τ
  apply eventually_all.mpr
  intro i
  exact (ht.eventually (eventually_ge_atTop _)).and (ht.eventually (eventually_ge_atTop _))
lemma bound_combination (τ : E →ₐ[ℚ] ℂ) (ha : ∀ i, ‖τ (a i)‖ ≤ (p:ℝ)^B)
    {e : Triple} (he : e ∈ box t) : ‖τ (combination a e)‖ ≤ (p:ℝ)^(B*t*3) := by
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  rw [combination,map_prod,norm_prod]
  calc
    _ ≤ ∏ _i : Fin 3, (p:ℝ)^(B*t) := by
      apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      intro i _
      rw [map_pow,norm_pow,pow_mul]
      exact (pow_le_pow_left₀ (norm_nonneg _) (ha i) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hp') (mem_box.mp he i))
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul (p:ℝ) (B*t) 3]
lemma bound_slots (L : ℕ) (p : ℕ) [hp : Fact p.Prime] :
    (Fintype.card (Slot L):ℝ) ≤ (p:ℝ)^(L*2) := by
  rw [slot_size,pow_mul]
  have h : L+1 ≤ p^L := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left hp.out.two_le L)
  exact_mod_cast Nat.pow_le_pow_left h 2
lemma bound_form (τ : E →ₐ[ℚ] ℂ) (ha : ∀ i, ‖τ (a i)‖ ≤ (p:ℝ)^B)
    (hb : ∀ i, ‖τ (b' i)‖ ≤ (p:ℝ)^B) {e : Triple} (he : e ∈ box t)
    (c : Slot L → ℤ) (hc : ∀ i, |c i| ≤ (p:ℤ)^H) :
    ‖τ (form c (combination a e) (combination b' e))‖ ≤
      (p:ℝ)^((6*B+3)*(H+(L+1)*(t+1)+1)) := by
  let D := B*t*3
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hm (i : Slot L) :
      ‖τ ((c i : E) * mon i (combination a e) (combination b' e))‖ ≤
      (p:ℝ)^H * ((p:ℝ)^(D*L) * (p:ℝ)^(D*L)) := by
    rw [map_mul,norm_mul,map_intCast,Complex.norm_intCast,mon,map_mul,norm_mul,
      map_pow,map_pow,norm_pow,norm_pow,pow_mul]
    have hh : |(c i : ℝ)| ≤ (p:ℝ)^H := by exact_mod_cast hc i
    gcongr
    · exact (pow_le_pow_left₀ (norm_nonneg _) (bound_combination τ ha he) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hp') (Nat.le_of_lt_succ i.1.isLt))
    · exact (pow_le_pow_left₀ (norm_nonneg _) (bound_combination τ hb he) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hp') (Nat.le_of_lt_succ i.2.isLt))
  rw [form,map_sum]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (Finset.sum_le_sum (fun i _ => hm i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (bound_slots L p) (by positivity))
  simp only [← pow_add]
  apply pow_le_pow_right₀ hp'
  dsimp [D]
  nlinarith [Nat.zero_le (B*L),Nat.zero_le (B*t),Nat.zero_le (B*H)]
end GLPrime.LinearGrowth
end
end
-- Exponents.Height
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
open IntermediateField
variable {E : Type} [Field E] [NumberField E]
variable {L t H B : ℕ} {a b' : Fin 3 → E} {f g : Fin 3 → ℤ_[p]}
lemma integral_combination (ha : ∀ i, IsIntegral ℤ (a i)) (e : Triple) :
    IsIntegral ℤ (combination a e) :=
  IsIntegral.prod _ (fun i _ => (ha i).pow _)
lemma integral_form (ha : ∀ i, IsIntegral ℤ (a i)) (hb : ∀ i, IsIntegral ℤ (b' i))
    (c : Slot L → ℤ) (e : Triple) :
    IsIntegral ℤ (form c (combination a e) (combination b' e)) :=
  IsIntegral.sum _ (fun i _ => (isIntegral_intCast (c i)).mul
    (((integral_combination ha e).pow _).mul ((integral_combination hb e).pow _)))
lemma height (σ : E →+* ℚ_[p]) (ha : ∀ i, IsIntegral ℤ (a i)) (hb : ∀ i, IsIntegral ℤ (b' i))
    (hf : ∀ i, σ (a i) = (f i:ℚ_[p])) (hg : ∀ i, σ (b' i) = (g i:ℚ_[p])) :
    Linear (combination f) (combination g) := by
  obtain ⟨B,hB⟩ := input_bound a b' p
  let l := Fintype.card (E →ₐ[ℚ] ℂ)
  refine ⟨(6*B+3)*l,?_⟩
  intro L H t m c hc e he hd hm
  let z := form c (combination a e) (combination b' e)
  let w := form c (combination f e) (combination g e)
  have hw : σ z = (w:ℚ_[p]) := by
    change _ = PadicInt.Coe.ringHom w
    simp only [z,w,form_map,combination,map_prod,map_pow,hf,hg,PadicInt.Coe.ringHom_apply]
  by_contra h
  have hn : z ≠ 0 := fun ht => h (show w = 0 from Subtype.ext (hw.symm.trans (by rw [ht,map_zero];rfl)))
  let M := (6*B+3)*(H+(L+1)*(t+1)+1)
  have hu : (p:ℝ)^m ≤ (p:ℝ)^(M*l) := by
    apply le_trans (digits_le_norm σ (integral_form ha hb c e) hw hd hn)
    calc
      _ ≤ ∏ _τ : E →ₐ[ℚ] ℂ, (p:ℝ)^M := by
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        exact fun τ _ => bound_form τ (fun i => (hB τ i).1) (fun i => (hB τ i).2) he c hc
      _ = _ := by rw [prod_const,card_univ,pow_mul (p:ℝ) M l]
  have ht : M*l < m := by dsimp [M];rwa [mul_right_comm]
  exact (pow_lt_pow_right₀ (show (1:ℝ) < p by exact_mod_cast hp.out.one_lt) ht).not_ge hu
lemma linear_of_integral (hf : ∀ i, IsIntegral ℤ (f i:ℚ_[p]))
    (hg : ∀ i, IsIntegral ℤ (g i:ℚ_[p])) :
    Linear (combination f) (combination g) := by
  let S := Set.range (fun i => (f i:ℚ_[p])) ∪ Set.range (fun i => (g i:ℚ_[p]))
  have hs : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hi (x) (hx : x ∈ S) : IsIntegral ℤ x := by
    rcases hx with (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact hf i
    · exact hg i
  let E := adjoin ℚ S
  have : Finite S := hs.to_subtype
  have : FiniteDimensional ℚ E := finiteDimensional_adjoin (fun x hx => (hi x hx).tower_top)
  have : NumberField E := {}
  let σ := E.val.toRingHom
  let a (i) : E := ⟨(f i:ℚ_[p]),subset_adjoin ℚ S (Or.inl ⟨i,rfl⟩)⟩
  let b (i) : E := ⟨(g i:ℚ_[p]),subset_adjoin ℚ S (Or.inr ⟨i,rfl⟩)⟩
  refine height (a:=a) (b':=b) σ ?_ ?_ (fun i => rfl) (fun i => rfl)
  · exact fun i => (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hf i)
  · exact fun i => (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hg i)
end GLPrime.LinearGrowth
end
end
-- Exponents.Three
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.LinearGrowth
open Polynomial PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {n k j m b : ℕ} {x y z u v : ℤ_[p]}
variable {f g : Fin 3 → ℤ_[p]} {a : Fin 3 → ℕ}
lemma Coherent.combine (hc : Coherent f g) :
    Coherent (combination f) (combination g) := by
  intro k
  obtain ⟨x,y,hx,hy,ht⟩ := hc k
  choose t ht ht' using ht
  refine ⟨x,y,hx,hy,fun e => ⟨∑ i, t i * e i,?_,?_⟩⟩
  · simp only [combination,map_prod,map_pow,ht,← prod_pow_eq_pow_sum,pow_mul]
  · simp only [combination,map_prod,map_pow,ht',← prod_pow_eq_pow_sum,pow_mul]
lemma read_coordinate (ha : ∀ i, (a i).Prime) (hi : Function.Injective a) (e : Triple)
    (i : Fin 3) :
    (∏ j, a j^(k*e j)).factorization (a i) = k*e i := by
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (ha j).ne_zero),Finsupp.finsetSum_apply,
    Finset.sum_eq_single i]
  · rw [(ha i).factorization_pow,Finsupp.single_eq_same]
  · intro j _ hj
    rw [(ha j).factorization_pow,Finsupp.single_eq_of_ne (hi.ne hj.symm)]
  · simp
lemma prime_injective (ha : ∀ i, (a i).Prime) (hi : Function.Injective a) (hk : 0 < k) :
    Function.Injective (combination (fun i => (a i : (ℤ_[p]))^k)) := by
  intro e e' h
  have he : (∏ j, a j^(k*e j)) = ∏ j, a j^(k*e' j) := by
    apply (Nat.cast_injective (R:=ℤ_[p]))
    simpa only [combination,Nat.cast_prod,Nat.cast_pow,pow_mul] using h
  funext i
  apply Nat.eq_of_mul_eq_mul_left hk
  rw [← read_coordinate ha hi e i,← read_coordinate ha hi e' i,he]
lemma three (ha : ∀ i, (a i).Prime) (hi : Function.Injective a) (hk : 0 < k)
    (hg : ∀ i, IsIntegral ℤ (g i:ℚ_[p]))
    (hc : Coherent (fun i => (a i:(ℤ_[p]))^k) g) :
    ∃ (L : ℕ) (i j : Slot L), i ≠ j ∧
      mon i ((a 0:ℚ_[p])^k) (g 0:ℚ_[p]) = mon j ((a 0:ℚ_[p])^k) (g 0:ℚ_[p]) := by
  have hf (i) : IsIntegral ℤ (((a i:(ℤ_[p]))^k):ℚ_[p]) := by
    exact (show IsIntegral ℤ (a i : ℚ_[p]) from isIntegral_natCast _).pow _
  obtain ⟨L,i,j,hne,h⟩ := six _ _ hc.combine (prime_injective ha hi hk) (linear_of_integral hf hg)
  refine ⟨L,i,j,hne,?_⟩
  simpa only [mon,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast] using
    congrArg (fun x : (ℤ_[p]) => (x:ℚ_[p])) h
end GLPrime.LinearGrowth
end
end
-- AbTrace.Dependence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open GLPrime.LinearGrowth GLPrime.Growth
variable {K E : Type} [Field K] [CharZero K] [Field E] [NumberField E]
  {x y a b u v : K} {L n k p : ℕ}
lemma power_collision {i j : ℕ} (hx : x ≠ 0) (he : x ^ i = x ^ j) (hn : i ≠ j) :
    ∃ k : ℕ, 0 < k ∧ x^k = 1 := by
  have h (i j : ℕ) (hlt : i < j) (he : x ^ i = x ^ j) :
      ∃ k : ℕ, 0 < k ∧ x^k = 1 := by
    refine ⟨j-i,by omega,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero i hx)
    rw [mul_one,← pow_add,Nat.add_sub_of_le hlt.le,he]
  exact (lt_or_gt_of_ne hn).elim (fun e => h i j e he) (fun e => h j i e he.symm)
lemma dependence (φ : K →+* ℂ) (ha : ‖φ x‖ = ‖φ y‖) (hb : 1 < ‖φ y‖)
    {i j : Slot L} (hne : i ≠ j) (he : mon i x y = mon j x y) :
    ∃ n : ℕ, 0 < n ∧ (x/y)^n = 1 := by
  have hx : x ≠ 0 := fun h => by simp [h] at ha;linarith
  have hy : y ≠ 0 := fun h => by simp [h] at hb;linarith
  have hs : i.1.val + i.2.val = j.1.val + j.2.val := by
    have hv := congrArg (fun a => ‖φ a‖) he
    simp only [mon,map_mul,map_pow,norm_mul,norm_pow,ha,← pow_add] at hv
    exact (pow_right_strictMono₀ hb).injective hv
  have hm (i : Slot L) : mon i x y = (x/y)^i.1.val * y^(i.1.val + i.2.val) := by
    rw [mon,pow_add,← mul_assoc,← mul_pow,div_mul_cancel₀ _ hy]
  rw [hm,hm,hs] at he
  apply power_collision (div_ne_zero hx hy) (mul_right_cancel₀ (pow_ne_zero _ hy) he)
  intro h
  exact hne (Prod.ext (Fin.ext h) (Fin.ext (by omega)))
lemma integral_ratio (hu : u ≠ 0) (hv : v ≠ 0) (hn : 0 < n)
    (he : ((u*v)^n/u^(2*n))^k = 1) (hk : 0 < k) :
    IsIntegral ℤ ((u+v)^2 / (u*v)) := by
  have h : (v/u)^(n*k) = 1 := by
    rw [pow_mul,show v/u = (u*v)/u^2 by field_simp,div_pow,← pow_mul]
    exact he
  have h' : (u/v)^(n*k) = 1 := by rw [← inv_div,inv_pow,h,inv_one]
  have h₁ : IsIntegral ℤ (v/u) := IsIntegral.of_pow (Nat.mul_pos hn hk) (by rw [h];exact isIntegral_one)
  have h₂ : IsIntegral ℤ (u/v) := IsIntegral.of_pow (Nat.mul_pos hn hk) (by rw [h'];exact isIntegral_one)
  rw [show (u+v)^2 / (u*v) = v/u + u/v + ((2:ℕ):K) by push_cast;field_simp;ring]
  exact (h₁.add h₂).add (isIntegral_natCast _)
end GLPrime.AbTrace
end
end
-- AbTrace.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open GLPrime.LinearGrowth GLPrime.Growth
variable {K E : Type} [Field K] [CharZero K] [Field E] [NumberField E]
  {x y a b u v : K} {L n k p : ℕ}
open Polynomial
lemma integral_root (ht : IsIntegral ℤ (u+v)) (hd : IsIntegral ℤ (u*v)) :
    IsIntegral ℤ u := by
  let A := integralClosure ℤ K
  let t : A := ⟨u+v,ht⟩
  let d : A := ⟨u*v,hd⟩
  apply isIntegral_trans (A:=A)
  refine ⟨X^2 - (C t * X - C d),monic_X_pow_sub ?_,?_⟩
  · apply lt_of_le_of_lt (degree_sub_le _ _)
    refine max_lt ?_ ?_
    · have hh : degree (C t * X) ≤ 1 := by
        apply le_trans (degree_mul_le _ _)
        rw [degree_X]
        exact (add_le_add_left degree_C_le _).trans (by simp)
      exact lt_of_le_of_lt hh (by norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  change aeval u (X^2 - (C t * X - C d)) = 0
  rw [map_sub,map_pow,aeval_X,map_sub,map_mul,aeval_C,aeval_C,aeval_X]
  change u^2 - ((u+v)*u-u*v) = 0
  ring
lemma algebraic_field (j : E →+* K) :
    ∃ f : E →+* algebraicClosure ℚ K, ∀ x, (f x:K) = j x := by
  exact ⟨j.codRestrict (algebraicClosure ℚ K) (fun x => mem_algebraicClosure_iff'.mpr
    ((Algebra.IsIntegral.isIntegral (R:=ℚ) x).map j.toRatAlgHom)),fun _ => rfl⟩
end GLPrime.AbTrace
end
end
-- AbTrace.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open GLPrime.LinearGrowth GLPrime.Growth
variable {K E : Type} [Field K] [CharZero K] [Field E] [NumberField E]
  {x y a b u v : K} {L n k p : ℕ}
lemma two_roots {x y z w : ℂ} (ht : x+y=z+w) (hd : x*y=z*w) :
    x = z ∨ x = w := by
  have he : (x-z)*(x-w) = 0 := by linear_combination x*ht - hd
  simpa only [mul_eq_zero,sub_eq_zero] using he
lemma pair_norm {x y : ℂ} (h : Pair p k x y) (σ : ℂ ≃+* ℂ) (φ : K →+* ℂ)
    (ht : φ (u+v) = σ x) (hd : φ (u*v) = σ y) : ‖φ u‖^2 = (p:ℝ)^(k-1) := by
  obtain ⟨z,w,rfl,rfl,hz,hw⟩ := h
  rw [map_add,map_add] at ht
  rw [map_mul,map_mul] at hd
  rcases two_roots ht hd with h|h
  · rw [h];exact hz σ
  · rw [h];exact hw σ
lemma equal_magnitude (φ : K →+* ℂ) (hu : ‖φ u‖^2 = (p:ℝ)^(k-1))
    (hv : ‖φ v‖^2 = (p:ℝ)^(k-1)) (hp : p.Prime) (hk : 2 ≤ k) (hn : 0 < n)
    {i j : Slot L} (hne : i ≠ j)
    (he : mon i ((u*v)^n) (u^(2*n)) = mon j ((u*v)^n) (u^(2*n))) :
    IsIntegral ℤ ((u+v)^2/(u*v)) := by
  have hr : 1 < (p:ℝ)^(k-1) :=
    one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by omega)
  have hu' : u ≠ 0 := fun h => by simp [h] at hu;linarith
  have hv' : v ≠ 0 := fun h => by simp [h] at hv;linarith
  have ha : ‖φ ((u*v)^n)‖ = ‖φ (u^(2*n))‖ := by
    rw [map_pow,map_mul,norm_pow,norm_mul,map_pow,norm_pow,pow_mul]
    have hvu : ‖φ v‖ = ‖φ u‖ := by nlinarith [norm_nonneg (φ v),norm_nonneg (φ u)]
    rw [hvu,sq]
  have hb : 1 < ‖φ (u^(2*n))‖ := by
    rw [map_pow,norm_pow,pow_mul,hu]
    exact one_lt_pow₀ hr hn.ne'
  obtain ⟨m,hm,he'⟩ := dependence φ ha hb hne he
  exact integral_ratio hu' hv' hn he' hm
lemma pair_integral (ι : E →+* ℂ) (j : E →+* K)
    {t d : E} (ht : IsIntegral ℤ t) (hd : IsIntegral ℤ d) (hp : p.Prime)
    (hk : 2 ≤ k) (h : Pair p k (ι t) (ι d))
    (hs : u+v=j t) (hm : u*v=j d)
    (hn : 0 < n) {i l : Slot L} (hne : i ≠ l)
    (he : mon i ((u*v)^n) (u^(2*n)) = mon l ((u*v)^n) (u^(2*n))) :
    IsIntegral ℤ ((u+v)^2/(u*v)) := by
  have hs' : IsIntegral ℤ (u+v) := hs.symm ▸ (ht.map j.toIntAlgHom)
  have hm' : IsIntegral ℤ (u*v) := hm.symm ▸ (hd.map j.toIntAlgHom)
  let A := algebraicClosure ℚ K
  let u' : A := ⟨u,mem_algebraicClosure_iff'.mpr ((integral_root hs' hm').tower_top)⟩
  let v' : A := ⟨v,mem_algebraicClosure_iff'.mpr ((integral_root
    (show IsIntegral ℤ (v+u) by rwa [add_comm]) (show IsIntegral ℤ (v*u) by rwa [mul_comm])).tower_top)⟩
  obtain ⟨f,hf⟩ := algebraic_field j
  let φ := (IsAlgClosed.lift (R:=ℚ) (S:=A) (M:=ℂ)).toRingHom
  obtain ⟨σ,hσ⟩ := move ι (φ.comp f)
  have hs₁ : φ (u'+v') = σ (ι t) := by
    rw [hσ]
    exact congrArg φ (show u'+v' = f t from Subtype.ext (hs.trans (hf t).symm))
  have hm₁ : φ (u'*v') = σ (ι d) := by
    rw [hσ]
    exact congrArg φ (show u'*v' = f d from Subtype.ext (hm.trans (hf d).symm))
  have hu := pair_norm h σ φ hs₁ hm₁
  have hv := pair_norm (u:=v') (v:=u') h σ φ (by rwa [add_comm]) (by rwa [mul_comm])
  have he' : mon i ((u'*v')^n) (u'^(2*n)) = mon l ((u'*v')^n) (u'^(2*n)) :=
    Subtype.ext he
  exact (equal_magnitude φ hu hv hp hk hn hne he').map A.val.toRingHom.toIntAlgHom
end GLPrime.AbTrace
end
end
-- AbTrace.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open scoped Matrix
variable {K G : Type*} [Field K] [CharZero K] [Group G] {ρ : G →* M₂ K} {c : G}
def t (ρ : G →* M₂ K) (g : G) := (ρ g).trace
def d (ρ : G →* M₂ K) : G →* K := Matrix.detMonoidHom.comp ρ
lemma quadratic (A B : M₂ K) :
    (A*B).trace * B.trace = (A*B*B).trace + B.det * A.trace := by
  simp [Matrix.trace,Fin.sum_univ_two,Matrix.mul_apply,Matrix.det_fin_two]
  ring
lemma odd (hc : c^2 = 1) (hd : (ρ c).det = -1) :
    OddLaw (t ρ) (d ρ) c := by
  refine ⟨⟨isUnit_iff_ne_zero.mpr (by norm_num),?_,?_,?_⟩,hc,hd⟩
  · simp [t,Matrix.trace,Fin.sum_univ_two]
  · intro g h
    simp only [t,map_mul]
    exact Matrix.trace_mul_comm _ _
  intro g h
  have he := quadratic (ρ (g*h⁻¹)) (ρ h)
  rw [← map_mul,inv_mul_cancel_right,← map_mul] at he
  exact he
lemma vanish_link (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ) (x y : G) :
    link c (t ρ) x y = 0 := by
  have e (x y z : G) : t ρ (x*y*z) = t ρ (y*x*z) := h x y z
  have ha : up c (t ρ) (x*c*y) = up c (t ρ) (x*y) := by
    rw [up,up,e x c y,mul_assoc x c y,← mul_assoc c x,e c x (c*y),
      mul_assoc x c,← mul_assoc c c,← sq,hl.invol,one_mul,mul_assoc c x,add_comm]
  have hu := hl.insert_plus x y
  rw [ha] at hu
  unfold link
  linear_combination hu / 2
def upper (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ) : G →* K where
  toFun := up c (t ρ)
  map_one' := hl.up_one
  map_mul' x y := sub_eq_zero.mp (vanish_link hl h x y)
lemma upper_spec (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ) (x : G) :
    upper hl h x + down c (t ρ) x = (ρ x).trace ∧
    upper hl h x * down c (t ρ) x = (ρ x).det := by
  constructor
  · change up c (t ρ) x + down c (t ρ) x = t ρ x
    rw [up,down];ring
  have he := hl.determinant x
  rw [vanish_link hl h,sub_zero] at he
  exact he
end GLPrime.AbTrace
end
end
-- AbTrace.Continuous
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.AbTrace
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar
open scoped Matrix
variable {ℓ k N p : ℕ} [Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c x : GQ}
lemma integral_char (f : GQ →* ℚ_[ℓ]) (hf : Continuous f) :
    ∃ u : GQ →* ℤ_[ℓ], Continuous u ∧ ∀ x, (u x:ℚ_[ℓ]) = f x := by
  have hb (x : GQ) : ‖f x‖ ≤ 1 := by
    obtain ⟨M,hM⟩ := (isCompact_range hf.norm).bddAbove
    by_contra! ht
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M ht
    rw [← norm_pow,← map_pow] at hn
    exact hn.not_ge (hM (Set.mem_range_self _))
  let u : GQ →* ℤ_[ℓ] :=
    { toFun := fun x => ⟨f x,hb x⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x y) }
  exact ⟨u,hf.subtype_mk hb,fun _ => rfl⟩
lemma upper_cont (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ)
    (hr : Continuous ρ) : Continuous (upper hl h) := by
  have ht : Continuous (t ρ) := Harmonic.continuous hr 1
  exact (ht.add (ht.comp (continuous_const.mul continuous_id))).div_const 2
lemma det_cont (hr : Continuous ρ) : Continuous (d ρ) := by
  have h (i j : Fin 2) : Continuous fun g => ρ g i j :=
    (continuous_apply j).comp ((continuous_apply i).comp hr)
  change Continuous fun g => (ρ g).det
  simp only [Matrix.det_fin_two]
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
lemma upper_one (hl : OddLaw (t ρ) (d ρ) c) (h : Commuting ρ) (hx : ρ x = 1) :
    upper hl h x = 1 := by
  rw [← map_one (upper hl h)]
  change up c (t ρ) x = up c (t ρ) 1
  simp only [up,t,map_mul,map_one,hx]
end GLPrime.AbTrace
end
end
-- AdicLine.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
def embed (C : Type) [CommGroup C] [Finite C] [IsCyclic C] : C →* Multiplicative QZ :=
  (QZ.ofZMod (Nat.card C)).toMultiplicative.comp (zmodCyclicMulEquiv inferInstance).symm.toMonoidHom
lemma embed_injective (C : Type) [CommGroup C] [Finite C] [IsCyclic C] :
    Function.Injective (embed C) := by
  intro x y h
  apply (zmodCyclicMulEquiv (G:=C) inferInstance).symm.injective
  exact Multiplicative.toAdd.injective (QZ.ofZMod_injective
    (congrArg Multiplicative.toAdd h))
def residue (f : GQ →* ℤ_[ℓ]) (k : ℕ) : GQ →* (ZMod (ℓ^k))ˣ :=
  ((toZModPow k).toMonoidHom.comp f).toHomUnits
lemma residue_kill (k : ℕ) (hk : 0 < k) (x : (ZMod (ℓ^k))ˣ) :
    x^(ℓ^(k-1)*(ℓ-1)) = 1 := by
  have : NeZero (ℓ^k) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  rw [← Nat.totient_prime_pow hl.out hk,← ZMod.card_units_eq_totient]
  exact pow_card_eq_one
lemma record (hℓ : ℓ ≠ 2) (f : GQ →* ℤ_[ℓ]) (hf : Continuous f) (k : ℕ) (hk : 0 < k) :
    ∃ χ : QZChar GQ, (∀ g h : GQ, toHom χ g = toHom χ h ↔
        toZModPow k (f g) = toZModPow k (f h)) ∧
      ∀ a : (TopologicalAbelianization GQ), (abelianLift χ a)^(ℓ^(k-1)*(ℓ-1)) = 1 := by
  let C := (ZMod (ℓ^k))ˣ
  have : NeZero (ℓ^k) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  have : IsCyclic C := ZMod.isCyclic_units_of_prime_pow ℓ hl.out hℓ k
  let ψ := (embed C).comp (residue f k)
  have hc : Continuous ψ := by
    apply continuous_iff_continuousAt.mpr
    intro g
    apply ContinuousAt.congr_of_eventuallyEq (f:=fun _ => ψ g) continuousAt_const
    filter_upwards [(hf.continuousAt (x:=g)).eventually (precision_near k (f g))] with x hx
    exact congrArg (embed C) (Units.ext hx)
  let χ : QZChar GQ := ⟨fun g => (ψ g).toAdd,continuous_toAdd.comp hc,by simp⟩
  refine ⟨χ,?_,?_⟩
  · intro g h
    change embed C (residue f k g) = embed C (residue f k h) ↔ _
    rw [(embed_injective C).eq_iff]
    exact Units.ext_iff
  · intro a
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    change embed C (residue f k g) ^ _ = 1
    rw [← map_pow,residue_kill k hk,map_one]
end GLPrime.ReciprocityLine
end
end
-- AdicLine.Place
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
open WithZero
lemma place_surj (w : (FinPlace ℚ)) : ∃ p : ℕ, ∃ hp : p.Prime, w = ratPlace hp := by
  by_contra! h
  have hv : w.valuation ℚ (w.q:ℚ) = 1 := by
    have e : ∀ n ∈ w.q.primeFactorsList, w.valuation ℚ (n:ℚ) = 1 := fun n hn =>
      valuation_eq_one_of_ne_ratPlace (Nat.prime_of_mem_primeFactorsList hn) (h n _)
    rw [← Nat.prod_primeFactorsList w.q_ne_zero,Nat.cast_list_prod,map_list_prod]
    simp only [List.map_map]
    exact List.prod_eq_one fun a ha => by
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ha
      exact e n hn
  have ha := w.isPlaceOver_placeOver.valuation_q_lt_one
  have hb := w.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.mp ha
  apply (w.valuation_eq_one_iff_notMem (K:=ℚ)).mp _ hb
  simpa using hv
lemma prime_q (w : (FinPlace ℚ)) : w.q.Prime := by
  obtain ⟨p,hp,rfl⟩ := place_surj w
  rw [q_ratPlace];exact hp
lemma q_inj : Function.Injective (fun w : (FinPlace ℚ) => w.q) := by
  intro v w e
  obtain ⟨p,hp,rfl⟩ := place_surj v
  obtain ⟨q,hq,rfl⟩ := place_surj w
  simp only [q_ratPlace] at e
  subst q
  rfl
lemma loc_nat (w : (FinPlace ℚ)) (n : ℕ) :
    Valued.v (n:LocField w) = w.valuation ℚ (n:ℚ) := by
  simpa only [map_natCast] using v_algebraMap_eq_valuation (w:=w) (n:ℚ)
lemma loc_q (w : (FinPlace ℚ)) : Valued.v (w.q:LocField w) = exp (-1) := by
  obtain ⟨p,hp,rfl⟩ := place_surj w
  rw [q_ratPlace,loc_nat,valuation_ratPlace]
lemma loc_co (w : (FinPlace ℚ)) (hn : n.Coprime w.q) :
    Valued.v (n:LocField w) = 1 := by
  have hn' : n ≠ 0 := by
    intro h
    rw [h,Nat.coprime_zero_left] at hn
    exact w.one_lt_q.ne' hn
  rw [loc_nat,← Nat.prod_primeFactorsList hn',Nat.cast_list_prod,map_list_prod]
  simp only [List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  have hp := Nat.prime_of_mem_primeFactorsList hr
  apply valuation_eq_one_of_ne_ratPlace hp
  intro he
  rw [he,q_ratPlace] at hn
  exact hp.coprime_iff_not_dvd.mp hn.symm (Nat.dvd_of_mem_primeFactorsList hr)
end GLPrime.ReciprocityLine
end
end
-- AdicLine.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
open WithZero
lemma open_ball (w : (FinPlace ℚ)) (χ : QZChar GQ) :
    ∃ b : ℕ, ∀ x : (LocField w)ˣ, Valued.v (x.val-1) ≤ Valued.v (w.q:LocField w)^b →
      abelianLift χ (artinAt GQ w x) = 1 := by
  let f := (abelianLift χ).comp (artinAt GQ w)
  have hf : Continuous f := (continuous_abelianLift χ).comp (continuous_hom_locField_units _)
  have hs : f ⁻¹' ({1} : Set (Multiplicative QZ)) ∈ 𝓝 (1 : (LocField w)ˣ) :=
    (hf.isOpen_preimage _ (isOpen_discrete _)).mem_nhds (by simp)
  rw [Units.isEmbedding_val₀.toIsInducing.nhds_eq_comap,Units.val_one] at hs
  obtain ⟨s,hs,he⟩ := Filter.mem_comap.mp hs
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hs
  let v : Valuation (LocField w) ℤᵐ⁰ := Valued.v
  have hv : v (w.q:LocField w) < 1 := by
    change Valued.v _ < _
    rw [loc_q,← exp_zero,exp_lt_exp];norm_num
  obtain ⟨b,hb⟩ := exists_pow_lt₀ hv
    (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding (f:=(v : LocField w →*₀ ℤᵐ⁰))) γ)
  refine ⟨b,fun x hx => he (hγ ?_)⟩
  change v.restrict (x.val-1) < _
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact hx.trans_lt hb
def rational (n : ℕ) (hn : 0 < n) : ℚˣ :=
  Units.mk0 (n:ℚ) (Nat.cast_ne_zero.mpr hn.ne')
def symbol (w : (FinPlace ℚ)) : ℚˣ →* (TopologicalAbelianization GQ) := (artinAt GQ w).comp ((ideleAt w).comp principalIdele)
lemma local_valued (w : (FinPlace ℚ)) (hn : 0 < n) :
    (ideleAt w (principalIdele (rational n hn))).val = (n:LocField w) := by
  simp [ideleAt,principalIdele,rational]
lemma val_int (w : (FinPlace ℚ)) (z : ℤ) : Valued.v (z:LocField w) ≤ 1 :=
  (Valuation.mem_valuationSubring_iff _ _).mp (intCast_mem _ z)
end GLPrime.ReciprocityLine
end
end
-- AdicLine.Conductor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
variable {m : ℕ}
lemma local_conductor (w : (FinPlace ℚ)) (χ : QZChar GQ) :
    ∃ b : ℕ, ∀ n m : ℕ, ∀ hn : 0 < n, ∀ hm : 0 < m,
      m.Coprime w.q → n ≡ m [MOD w.q^b] →
      abelianLift χ (symbol w (rational n hn)) = abelianLift χ (symbol w (rational m hm)) := by
  obtain ⟨b,hb⟩ := open_ball w χ
  refine ⟨b,?_⟩
  intro n m hn hm hu he
  rw [← div_eq_one,← map_div,← map_div]
  apply hb
  rw [map_div,MonoidHom.comp_apply,MonoidHom.comp_apply,Units.val_div_eq_div_val,local_valued,local_valued,
    div_sub_one (Nat.cast_ne_zero.mpr hm.ne'),Valuation.map_div,loc_co w hu,div_one]
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp he.symm
  have h : (n:LocField w) - m = (w.q:LocField w)^b * z := by exact_mod_cast hz
  rw [h,map_mul,map_pow]
  exact mul_le_of_le_one_right' (val_int w z)
lemma rational_pow (hn : 0 < n) (r : ℕ) :
    rational n hn ^ r = rational (n^r) (pow_pos hn _) := by
  apply Units.ext
  simp [rational]
lemma local_order (w : (FinPlace ℚ)) (χ : QZChar GQ) (hn : 0 < n) (hu : n.Coprime w.q) :
    ∃ b : ℕ, (abelianLift χ (symbol w (rational n hn)))^(w.q^b*(w.q-1)) = 1 := by
  obtain ⟨b,hb⟩ := local_conductor w χ
  have hv := Nat.ModEq.pow_totient (hu.pow_right (b+1))
  rw [Nat.totient_prime_pow (prime_q w) (Nat.succ_pos _),Nat.succ_sub_one] at hv
  have he := hv.of_dvd (pow_dvd_pow _ (Nat.le_succ b))
  refine ⟨b,?_⟩
  rw [← map_pow,← map_pow,rational_pow,hb _ 1 _ (by decide) (Nat.coprime_one_left _) he]
  simp [show rational 1 (by decide) = 1 from Units.ext (Nat.cast_one (R:=ℚ))]
end GLPrime.ReciprocityLine
end
end
-- AdicLine.Global
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
variable {S : Finset (FinPlace ℚ)}
def clean (S : Finset (FinPlace ℚ)) (χ : QZChar GQ) : Prop :=
  ∀ v : (FinPlace ℚ), v ∉ S → ∀ A : ClosurePlace, IsPlaceOver A v → inertiaGroup GQ A ≤ ker χ
lemma unsplit (hp : p.Prime) (h : clean S χ) (hw : ratPlace hp ∉ S) (hg : Arithmetic p g) :
    abelianLift χ (symbol (ratPlace hp) (rational p hp.pos)) = (toHom χ g)⁻¹ := by
  obtain ⟨A,hA,hg⟩ := hg
  have ha := isPlaceOver_ratPlace_of_valuation_lt_one hp hA
  rw [symbol,MonoidHom.comp_apply,MonoidHom.comp_apply,
    ha.abelianLift_artinAt_of_inertiaGroup_le_ker χ (h _ hw _ ha)
      (show IsFrob A (ratPlace hp).q g by rwa [q_ratPlace])]
  simp only [rational,Units.val_mk0,valuation_ratPlace,WithZero.log_exp,neg_smul,one_smul]
  rfl
lemma unramified (hp : p.Prime) (h : clean S χ) {w : (FinPlace ℚ)} (hw : w ∉ S)
    (hwp : w ≠ ratPlace hp) :
    abelianLift χ (symbol w (rational p hp.pos)) = 1 := by
  have ha := w.isPlaceOver_placeOver
  apply (ha.artinAt_units_trivial_iff_inertiaGroup_le χ).mpr (h w hw _ ha)
  rw [MonoidHom.comp_apply,local_valued,loc_nat,valuation_eq_one_of_ne_ratPlace hp hwp]
lemma global_product (hp : p.Prime) (h : clean S χ) (hw : ratPlace hp ∉ S) (hg : Arithmetic p g) :
    toHom χ g = ∏ v ∈ S, abelianLift χ (symbol v (rational p hp.pos)) := by
  let x := rational p hp.pos
  let F (v : (FinPlace ℚ)) := abelianLift χ (symbol v x)
  have he : ∏ᶠ v : (FinPlace ℚ), F v = 1 := by
    have ht : IsTotallyPositive (x:ℚ) := by
      intro φ
      change 0 < φ (p:ℚ)
      rw [map_natCast]
      exact_mod_cast hp.pos
    unfold F
    simp only [symbol,MonoidHom.comp_apply]
    rw [← abelianLift_artinMap_eq_finprod,artinMap_principalIdele_eq_one_of_isTotallyPositive ht,map_one]
  have hs : Function.mulSupport F ⊆ (↑(insert (ratPlace hp) S) : Set (FinPlace ℚ)) := by
    intro w hn
    by_contra hx
    simp only [Finset.coe_insert,Set.mem_insert_iff,Finset.mem_coe,not_or] at hx
    exact hn (unramified hp h hx.2 hx.1)
  rw [finprod_eq_prod_of_mulSupport_subset _ hs,Finset.prod_insert hw,
    show F (ratPlace hp) = _ from unsplit hp h hw hg,inv_mul_eq_one] at he
  exact he
end GLPrime.ReciprocityLine
end
end
-- AdicLine.Tame
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
variable {S : Finset (FinPlace ℚ)}
def taper (S : Finset (FinPlace ℚ)) := ∏ v ∈ S, (v.q-1)
lemma taper_pos (S : Finset (FinPlace ℚ)) : 0 < taper S :=
  Finset.prod_pos fun v _ => Nat.sub_pos_of_lt v.one_lt_q
lemma taper_dvd {v : (FinPlace ℚ)} (hv : v ∈ S) : v.q-1 ∣ taper S :=
  Finset.dvd_prod_of_mem (fun w : (FinPlace ℚ) => w.q-1) hv
lemma power_raise {A : Type*} [Monoid A] {a : A} {r s : ℕ} (h : a^r = 1) (hd : r ∣ s) :
    a^s = 1 := by obtain ⟨l,rfl⟩ := hd;rw [pow_mul,h,one_pow]
lemma tame {v : (FinPlace ℚ)} (hv : v ∈ S) (hℓ : ratPlace hl.out ∈ S) (hvl : v ≠ ratPlace hl.out)
    (hk : ∀ a : (TopologicalAbelianization GQ), (abelianLift χ a)^(ℓ^(k-1)*(ℓ-1)) = 1)
    (hp : p.Prime) (hw : ratPlace hp ∉ S) :
    abelianLift χ (symbol v (rational p hp.pos)) ^ taper S = 1 := by
  have hne : v.q ≠ ℓ := fun he => hvl (q_inj (he.trans (q_ratPlace hl.out).symm))
  have hne' : v.q ≠ p := fun he => hw ((q_inj (he.trans (q_ratPlace hp).symm)) ▸ hv)
  have hc := (Nat.coprime_primes (prime_q v) hl.out).mpr hne
  have hc' := (Nat.coprime_primes (prime_q v) hp).mpr hne'
  obtain ⟨b,hb⟩ := local_order v χ hp.pos hc'.symm
  apply (pow_eq_one_iff_of_coprime ((hc.pow_left b).pow_right (k-1))).mp
  constructor
  · rw [← pow_mul,mul_comm]
    exact power_raise hb (Nat.mul_dvd_mul_left _ (taper_dvd hv))
  · rw [← pow_mul,mul_comm]
    have hd := taper_dvd hℓ
    rw [q_ratPlace] at hd
    exact power_raise (hk _) (Nat.mul_dvd_mul_left _ hd)
lemma retained (hp : p.Prime) (h : clean S χ) (hw : ratPlace hp ∉ S)
    (hg : Arithmetic p g) (hℓ : ratPlace hl.out ∈ S)
    (hk : ∀ a : (TopologicalAbelianization GQ), (abelianLift χ a)^(ℓ^(k-1)*(ℓ-1)) = 1) :
    toHom χ g ^ taper S = abelianLift χ (symbol (ratPlace hl.out) (rational p hp.pos)) ^ taper S := by
  rw [global_product hp h hw hg,← Finset.prod_pow]
  exact Finset.prod_eq_single_of_mem _ hℓ (fun v hv hvl => tame hv hℓ hvl hk hp hw)
end GLPrime.ReciprocityLine
end
end
-- AdicLine.Generate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
variable {S : Finset (FinPlace ℚ)}
lemma cyclic (hℓ : ℓ ≠ 2) (b : ℕ) (hb : 0 < b) :
    ∃ n : ℕ, 0 < n ∧ ∀ p : ℕ, p.Coprime ℓ → ∃ t : ℕ, n^t ≡ p [MOD ℓ^b] := by
  let N := ℓ^b
  have : NeZero N := ⟨pow_ne_zero _ hl.out.ne_zero⟩
  have : IsCyclic (ZMod N)ˣ := ZMod.isCyclic_units_of_prime_pow ℓ hl.out hℓ b
  obtain ⟨u,hu⟩ := IsCyclic.exists_monoid_generator (α:=(ZMod N)ˣ)
  let n := u.val.val
  have hn : (n:ZMod N) = u.val := ZMod.natCast_zmod_val _
  have hc : n.Coprime N := (ZMod.isUnit_iff_coprime n N).mp (by rw [hn];exact u.isUnit)
  have hn' : 0 < n := by
    by_contra! he
    have hN : 1 < N := one_lt_pow₀ hl.out.one_lt hb.ne'
    rw [Nat.eq_zero_of_le_zero he,Nat.coprime_zero_left] at hc
    exact hN.ne' hc
  refine ⟨n,hn',fun p hp => ?_⟩
  obtain ⟨t,ht⟩ := hu (ZMod.unitOfCoprime p (hp.pow_right b))
  refine ⟨t,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_pow,hn]
  exact congrArg Units.val ht
def capped (χ : QZChar GQ) (ℓ k : ℕ) :=
  ∀ a : (TopologicalAbelianization GQ), (abelianLift χ a)^(ℓ^(k-1)*(ℓ-1)) = 1
lemma powered {p n : ℕ} (hp : p.Prime) (hw : ratPlace hp ∉ S)
    (hg : Arithmetic p g) (hℓ : ratPlace hl.out ∈ S) (hk : capped χ ℓ k)
    (h : clean S χ) (hn : 0 < n)
    (he : abelianLift χ (symbol (ratPlace hl.out) (rational n hn)) =
      abelianLift χ (symbol (ratPlace hl.out) (rational p hp.pos))) :
    toHom χ (g^(taper S)) =
      abelianLift χ (symbol (ratPlace hl.out) (rational n hn)) ^ taper S := by
  rw [map_pow,retained hp h hw hg hℓ hk,he]
lemma generate (hℓ : ℓ ≠ 2) (hs : ratPlace hl.out ∈ S) (χ ψ : QZChar GQ)
    (hχ : clean S χ) (hψ : clean S ψ) (hc : capped χ ℓ k) (hd : capped ψ ℓ k) :
    ∃ h : GQ, ∀ p : ℕ, ∀ hp : p.Prime, ratPlace hp ∉ S → ∀ g : GQ, Arithmetic p g →
      ∃ t : ℕ, toHom χ (g^taper S) = toHom χ ((h^t)^taper S) ∧
        toHom ψ (g^taper S) = toHom ψ ((h^t)^taper S) := by
  let w := ratPlace hl.out
  obtain ⟨b,hb⟩ := local_conductor w χ
  obtain ⟨c,hc'⟩ := local_conductor w ψ
  have hw : w.q = ℓ := q_ratPlace _
  rw [hw] at hb hc'
  obtain ⟨n,hn,hgen⟩ := cyclic hℓ (b+c+1) (Nat.succ_pos _)
  obtain ⟨h,he⟩ := QuotientGroup.mk_surjective (symbol w (rational n hn))
  refine ⟨h,?_⟩
  intro p hp hps g hg
  have hco : p.Coprime ℓ := (Nat.coprime_primes hp hl.out).mpr (by rintro rfl;exact hps hs)
  obtain ⟨t,ht⟩ := hgen p hco
  have hu (φ : QZChar GQ) :
      toHom φ ((h^t)^taper S) =
        abelianLift φ (symbol w (rational (n^t) (pow_pos hn _))) ^ taper S := by
    rw [map_pow,map_pow,← rational_pow hn,map_pow,map_pow,← he]
    rfl
  exact ⟨t,(powered hp hps hg hs hc hχ (pow_pos hn t)
    (hb _ _ _ _ hco (ht.of_dvd (pow_dvd_pow _ (by omega))))).trans (hu χ).symm,
    (powered hp hps hg hs hd hψ (pow_pos hn t)
    (hc' _ _ _ _ hco (ht.of_dvd (pow_dvd_pow _ (by omega))))).trans (hu ψ).symm⟩
end GLPrime.ReciprocityLine
end
end
-- AdicLine.Coherent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.ReciprocityLine
open New New.QZChar GLPrime.PlaceTheory GLPrime.GalChar
open PadicInt (toZModPow)
variable {p ℓ k b n : ℕ} [hl : Fact ℓ.Prime] {g h : GQ} {χ : QZChar GQ}
open LinearGrowth
variable {S : Finset (FinPlace ℚ)} {ι : Type*}
def unram (S : Finset (FinPlace ℚ)) (f : GQ →* ℤ_[ℓ]) :=
  ∀ v : (FinPlace ℚ), v ∉ S → ∀ A : ClosurePlace, IsPlaceOver A v →
    ∀ g ∈ inertiaGroup GQ A, f g = 1
def common (S : Finset (FinPlace ℚ)) (ℓ m : ℕ) := taper S * (ℓ*(ℓ-1)*m)
lemma common_pos (S : Finset (FinPlace ℚ)) (hm : 0 < n) : 0 < common S ℓ n :=
  Nat.mul_pos (taper_pos _) (Nat.mul_pos
    (Nat.mul_pos hl.out.pos (Nat.sub_pos_of_lt hl.out.one_lt)) hm)
lemma depth (f : GQ →* ℤ_[ℓ]) (h : GQ) (S : Finset (FinPlace ℚ)) (n : ℕ) :
    (ℓ : ℤ_[ℓ])^2 ∣ f h ^ common S ℓ n - 1 := by
  have hu := residue_kill 2 (by decide) (residue f 2 h)
  have hd : ℓ^(2-1)*(ℓ-1) ∣ common S ℓ n := by
    rw [show 2-1 = (1:ℕ) by rfl,pow_one,common]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  apply digit_eq.mp
  rw [map_pow,map_one]
  exact congrArg Units.val (power_raise hu hd)
lemma clean_of_record {f : GQ →* ℤ_[ℓ]} (hf : unram S f)
    (hχ : ∀ g h, toHom χ g = toHom χ h ↔ toZModPow k (f g) = toZModPow k (f h)) :
    clean S χ := by
  intro v hv A hA g hg
  change toHom χ g = 1
  rw [← map_one (toHom χ),hχ,hf v hv A hA g hg,map_one f]
lemma digits_power {f : GQ →* ℤ_[ℓ]} (t n : ℕ)
    (hχ : ∀ g h, toHom χ g = toHom χ h ↔
      toZModPow (k+1) (f g) = toZModPow (k+1) (f h))
    (hpow : toHom χ (g^taper S) = toHom χ ((h^t)^taper S)) :
    toZModPow k (f g ^ common S ℓ n) = toZModPow k ((f h ^ common S ℓ n)^t) := by
  have hd := lower ((hχ _ _).mp hpow) (Nat.le_succ k)
  simp only [map_pow] at hd
  rw [← pow_mul,mul_comm (common S ℓ n) t,pow_mul (f h) t,common]
  simp only [map_pow,pow_mul _ (taper S),hd]
theorem coherent (hℓ : ℓ ≠ 2) (hs : ratPlace hl.out ∈ S) (f u : GQ →* ℤ_[ℓ])
    (hf : Continuous f) (hu : Continuous u) (hfr : unram S f) (hur : unram S u)
    (a : ι → ℕ) (x : ι → GQ) (ha : ∀ i, (a i).Prime)
    (he : ∀ i, ratPlace (ha i) ∉ S) (hx : ∀ i, Arithmetic (a i) (x i)) (n : ℕ) :
    Coherent (fun i => f (x i)^common S ℓ n) (fun i => u (x i)^common S ℓ n) := by
  intro k
  obtain ⟨χ,hχ,hr⟩ := record hℓ f hf (k+1) (Nat.succ_pos _)
  obtain ⟨ψ,hψ,hr'⟩ := record hℓ u hu (k+1) (Nat.succ_pos _)
  obtain ⟨h,hh⟩ := generate hℓ hs χ ψ (clean_of_record hfr hχ) (clean_of_record hur hψ) hr hr'
  refine ⟨_,_,depth f h S n,depth u h S n,?_⟩
  intro i
  obtain ⟨t,ht,ht'⟩ := hh _ (ha i) (he i) (x i) (hx i)
  exact ⟨t,digits_power t n hχ ht,digits_power t n hψ ht'⟩
end GLPrime.ReciprocityLine
end
end
-- BigImage.Table
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
def DataAt (T : Table ℓ c k a) (χ : DirichletCharacter ℂ N) (p : ℕ) : Prop :=
  ∃ x y : T.E, IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
    T.arch x = a p ∧ T.arch y = χ p * (p:ℂ)^(k-1) ∧
    ∀ g : GQ, Arithmetic p g → (T.ρ g).trace = T.localMap x ∧ (T.ρ g).det = T.localMap y
lemma data (hf : OGP.Form N k χ a) (T : Table ℓ c k a) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], DataAt T χ p := by
  filter_upwards [T.primes] with p hp hfp
  obtain ⟨x,hx,he,hu,_⟩ := hp.2 1
  obtain ⟨z,hz,ha,hv,_⟩ := hp.2 2
  rw [pow_one] at he
  refine ⟨x,x*x-z,hx,(hx.mul hx).sub hz,he,?_,?_⟩
  · rw [map_sub,map_mul,he,ha,← power hf hfp.out]
    simp [H]
  intro g hg
  have ht : (T.ρ g).trace = T.localMap x := hu g hg
  refine ⟨ht,?_⟩
  rw [map_sub,map_mul,← ht,← hv g hg]
  simp [character,H]
lemma finite_bad (T : Table ℓ c k a) :
    ∃ S : Finset (FinPlace ℚ), ratPlace hl.out ∈ S ∧
      ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v →
        ∀ x ∈ inertiaGroup GQ A, T.ρ x = 1 := by
  let P := fun v : FinPlace ℚ => ∀ A : ClosurePlace, IsPlaceOver A v →
    ∀ x ∈ inertiaGroup GQ A, T.ρ x = 1
  have he : ∀ᶠ v : FinPlace ℚ in cofinite, P v := by
    filter_upwards [q_tends.eventually T.primes] with w hw A hA
    have : Fact w.q.Prime := ⟨prime_q w⟩
    exact hw.1 A hA.valuation_q_lt_one
  have h := eventually_cofinite.mp he
  refine ⟨insert (ratPlace hl.out) h.toFinset,mem_insert_self _ _,?_⟩
  intro v hv
  by_contra ht
  exact hv (mem_insert_of_mem (h.mem_toFinset.mpr ht))
lemma det_power (T : Table ℓ c k a) (h : DataAt T χ p)
    (hco : p.Coprime N) (hg : Arithmetic p g) :
    (T.ρ g).det ^ Nat.card (ZMod N)ˣ =
      (p:ℚ_[ℓ]) ^ ((k-1)*Nat.card (ZMod N)ˣ) := by
  obtain ⟨x,y,_,_,_,hy,he⟩ := h
  have hχ : χ p ^ Nat.card (ZMod N)ˣ = 1 := by
    have hu := (ZMod.isUnit_iff_coprime p N).mpr hco
    rw [← map_pow,show (p:ZMod N)^Nat.card (ZMod N)ˣ = 1 from
      congrArg Units.val (pow_card_eq_one' (x:=hu.unit)),map_one]
  have ht : y^Nat.card (ZMod N)ˣ = (p:T.E)^((k-1)*Nat.card (ZMod N)ˣ) := by
    apply T.arch.injective
    rw [map_pow,map_pow,map_natCast,hy,mul_pow,hχ,one_mul,pow_mul]
  rw [(he g hg).2,← map_pow,ht,map_pow,map_natCast]
end GLPrime.Projective
end
end
-- BigImage.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
lemma split (hℓ : ℓ ≠ 2) (h : Commuting ρ) (hr : Continuous ρ)
    (ho : OddLaw (t ρ) (d ρ) c)
    (hs : ratPlace hl.out ∈ S)
    (hu : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v →
        ∀ x ∈ inertiaGroup GQ A, ρ x = 1)
    (P : Fin 3 → ℕ) (G : Fin 3 → GQ) (hp : ∀ i, (P i).Prime)
    (he : ∀ i, ratPlace (hp i) ∉ S) (hg : ∀ i, Arithmetic (P i) (G i))
    (hm : 0 < m) (k : ℕ)
    (hd : ∀ i, (ρ (G i)).det ^ m = (P i:ℚ_[ℓ])^((k-1)*m)) :
    ∃ (n : ℕ) (Y : Fin 3 → ℤ_[ℓ]), 0 < n ∧
      (∀ i, (P i:ℚ_[ℓ])^((k-1)*n) = (ρ (G i)).det ^ n) ∧
      (∀ i, (Y i:ℚ_[ℓ]) = upper ho h (G i) ^ (2*n)) ∧
      Coherent (fun i => (P i:ℤ_[ℓ])^((k-1)*n)) Y := by
  obtain ⟨u,hc,hf⟩ := integral_char (d ρ) (det_cont hr)
  obtain ⟨z,hz,hi⟩ := integral_char (upper ho h) (upper_cont ho h hr)
  have hf' : unram S u := by
    intro v hv A hA x hx
    apply Subtype.ext
    rw [hf]
    change (ρ x).det = 1
    rw [hu v hv A hA x hx,Matrix.det_one]
  have hi' : unram S (z^2) := by
    intro v hv A hA x hx
    rw [MonoidHom.pow_apply]
    have hh : z x = 1 := by
      apply Subtype.ext
      rw [hi,upper_one ho h (hu v hv A hA x hx)]
      rfl
    rw [hh,one_pow]
  let n := common S ℓ m
  have ha := coherent hℓ hs u (z^2) hc (hz.pow 2) hf' hi' P G hp he hg m
  have hnm : m ∣ n := by
    dsimp [n,common]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ht (i) : (P i:ℚ_[ℓ])^((k-1)*n) = (ρ (G i)).det ^ n := by
    obtain ⟨a,he⟩ := hnm
    rw [he,← mul_assoc,pow_mul,pow_mul _ m,hd i]
  refine ⟨n,fun i => (z^2) (G i) ^ n,common_pos _ hm,ht,?_,?_⟩
  · intro i
    dsimp only
    rw [MonoidHom.pow_apply,PadicInt.coe_pow,PadicInt.coe_pow,hi,pow_mul]
  have hem : (fun i => (P i:ℤ_[ℓ])^((k-1)*n)) = (fun i => u (G i) ^ n) := by
    funext i
    apply Subtype.ext
    rw [PadicInt.coe_pow,PadicInt.coe_natCast,ht,PadicInt.coe_pow,hf]
    rfl
  rw [hem]
  exact ha
end GLPrime.Projective
end
end
-- BigImage.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
lemma upper_integral (T : Table ℓ c k a) (ho : OddLaw (t T.ρ) (d T.ρ) c)
    (h : Commuting T.ρ) (hu : DataAt T χ p) (hg : Arithmetic p g) :
    IsIntegral ℤ (upper ho h g) := by
  obtain ⟨x,y,hx,hy,_,_,hf⟩ := hu
  obtain ⟨h₁,h₂⟩ := upper_spec ho h g
  apply integral_root (v:=down c (t T.ρ) g)
  · rw [h₁,(hf g hg).1]
    exact hx.map T.localMap.toIntAlgHom
  · rw [h₂,(hf g hg).2]
    exact hy.map T.localMap.toIntAlgHom
lemma trio (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (ho : OddLaw (t T.ρ) (d T.ρ) c)
    (h : Commuting T.ρ) (hs : ratPlace hl.out ∈ S)
    (hu : ∀ v ∉ S, ∀ A : ClosurePlace, IsPlaceOver A v →
        ∀ x ∈ inertiaGroup GQ A, T.ρ x = 1)
    (P : Fin 3 → ℕ) (G : Fin 3 → GQ) (hp : ∀ i, (P i).Prime)
    (he : ∀ i, ratPlace (hp i) ∉ S) (hg : ∀ i, Arithmetic (P i) (G i)) (hinj : Function.Injective P)
    (hd : ∀ i, DataAt T χ (P i)) (hm : ∀ i, (P i).Coprime N)
    (hw : Pair (P 0) k (a (P 0)) (χ (P 0) * (P 0:ℂ)^(k-1))) :
    IsIntegral ℤ (Q (T.ρ (G 0))) := by
  have : NeZero N := ⟨hf.level.ne'⟩
  obtain ⟨n,Y,hn,ht,hY,hcur⟩ := split hℓ h T.cont ho hs hu P G hp he hg
    (Nat.card_pos (α:=(ZMod N)ˣ)) k (fun i => det_power T (hd i) (hm i) (hg i))
  have hi (i) : IsIntegral ℤ (Y i:ℚ_[ℓ]) := by
    rw [hY]
    exact (upper_integral T ho h (hd i) (hg i)).pow _
  have hw' := hf.weight
  obtain ⟨L,i,j,hne,hmon⟩ := three hp hinj (Nat.mul_pos (by omega : 0 < k-1) hn) hi hcur
  obtain ⟨x,y,hx,hy,h₁,h₂,h₃⟩ := hd 0
  obtain ⟨hs₀,hm₀⟩ := upper_spec ho h (G 0)
  rw [ht,hY,← hm₀] at hmon
  rw [Q,← hs₀,← hm₀]
  rw [← h₁,← h₂] at hw
  exact pair_integral T.arch T.localMap hx hy (hp 0) hw' hw (hs₀.trans (h₃ _ (hg 0)).1)
    (hm₀.trans (h₃ _ (hg 0)).2) hn hne hmon
end GLPrime.Projective
end
end
-- BigImage.AtPrimes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
lemma three_primes (hp : p.Prime) (hg : Arithmetic p g) :
    ∃ (P : Fin 3 → ℕ) (G : Fin 3 → GQ), P 0 = p ∧ G 0 = g ∧
      Function.Injective P ∧ (∀ i, p ≤ P i) ∧ (∀ i, (P i).Prime) ∧ ∀ i, Arithmetic (P i) (G i) := by
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨r,hr,hr'⟩ := Nat.exists_infinite_primes (q+1)
  obtain ⟨u,hu⟩ := IndexSign.arithmetic_exists hq'
  obtain ⟨v,hv⟩ := IndexSign.arithmetic_exists hr'
  refine ⟨![p,q,r],![g,u,v],rfl,rfl,?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · intro i
    fin_cases i <;> simp <;> omega
  · intro i
    fin_cases i <;> first | exact hp | exact hq' | exact hr'
  · intro i
    fin_cases i <;> first | exact hg | exact hu | exact hv
lemma excluded (S : Finset (FinPlace ℚ)) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ratPlace hp ∉ S := by
  filter_upwards [eventually_gt_atTop (S.sup FinPlace.q)] with p h hp hn
  exact h.not_ge ((q_ratPlace hp).symm.le.trans (Finset.le_sup hn))
theorem frobenius (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (hc : IsComplexConj c) (h : Commuting T.ρ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : GQ), Arithmetic p g → IsIntegral ℤ (Q (T.ρ g)) := by
  obtain ⟨S,hs,hu⟩ := finite_bad T
  have ho := odd (ρ:=T.ρ) (c:=c) (by rw [sq,hc.mul_self (K:=ℚ)]) T.odd
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((data hf T).and ((excluded S).and
    ((eventually_gt_atTop N).and (pure_pairs hf))))
  filter_upwards [eventually_ge_atTop M] with p hp hfp g hg
  obtain ⟨P,G,he,he',hi,hp',hP,hG⟩ := three_primes hfp.out hg
  have hv (i) := hM _ (hp.trans (hp' i))
  rw [← he']
  refine trio hℓ hf T ho h hs hu P G hP (fun i => (hv i).2.1 (hP i)) hG hi ?_ ?_ ?_
  · intro i
    have : Fact (P i).Prime := ⟨hP i⟩
    exact (hv i).1
  · exact fun i => (hP i).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf.level (hv i).2.2.1)
  · rw [he];exact (hM _ hp).2.2.2
end GLPrime.Projective
end
end
-- BigImage.Northcott
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
lemma cont_q (hr : Continuous ρ) : Continuous fun x => Q (ρ x) := by
  have ht : Continuous (t ρ) := Harmonic.continuous hr 1
  exact (ht.pow 2).div (det_cont hr) (fun x => det_ne ρ x)
theorem finite_range (hf : OGP.Form N k χ a) (T : Table ℓ c k a)
    (hi : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : GQ),
      Arithmetic p g → IsIntegral ℤ (Q (T.ρ g))) :
    (Set.range fun g => Q (T.ρ g)).Finite ∧ ¬UnboundedRatio T.ρ := by
  let s := {x : T.E | IsIntegral ℤ x ∧ ∀ φ : T.E →+* ℂ, ‖φ x‖ ≤ 4}
  have hs : s.Finite := NumberField.Embeddings.finite_of_norm_le T.E ℂ 4
  have hd : Dense {g | Q (T.ρ g) ∈ T.localMap '' s} := by
    apply dense_arithmetic
    filter_upwards [data hf T,pure_pairs hf,hi] with p h hq he hp g hg
    obtain ⟨x,y,_,_,hx,hy,ht⟩ := h
    obtain ⟨hm,hn⟩ := ht g hg
    have hu : T.localMap (x^2/y) = Q (T.ρ g) := by rw [Q,hm,hn,map_div₀,map_pow]
    refine ⟨x^2/y,⟨remove_int T.localMap (hu.symm ▸ he g hg),?_⟩,hu⟩
    intro φ
    obtain ⟨σ,hσ⟩ := move T.arch φ
    rw [← hσ,map_div₀,map_pow,hx,hy]
    exact bounded hq σ hp.out
  have hsub : Set.range (fun g => Q (T.ρ g)) ⊆ T.localMap '' s := by
    rintro _ ⟨g,rfl⟩
    exact ((hs.image T.localMap).isClosed.preimage (cont_q T.cont)).closure_subset_iff.mpr
      (Set.Subset.refl _) (hd g)
  refine ⟨(hs.image _).subset hsub,?_⟩
  rintro ⟨g,hg⟩
  obtain ⟨x,hx,he⟩ := hsub ⟨g,rfl⟩
  dsimp only at he
  apply hg
  rw [← he]
  exact hx.1.map T.localMap.toIntAlgHom
theorem nonabelian (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (hc : IsComplexConj c) (hi : UnboundedRatio T.ρ) :
    ¬Commuting T.ρ :=
  fun h => (finite_range hf T (frobenius hℓ hf T hc h)).2 hi
end GLPrime.Projective
end
end
-- BigImage.Large
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Projective
open New GLPrime.Harmonic GLPrime.Pseudo GLPrime.Pseudo.OddLaw GLPrime.CubicTrace
open GLPrime.PlaceTheory GLPrime.GalChar GLPrime.AbTrace GLPrime.Growth GLPrime.ReciprocityLine
open GLPrime.LinearGrowth
open scoped Matrix
variable {ℓ k N p m : ℕ} [hl : Fact ℓ.Prime] {ρ : GQ →* M₂ ℚ_[ℓ]} {c g : GQ}
  {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {S : Finset (FinPlace ℚ)}
variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
lemma large (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (hc : IsComplexConj c) (hn : ¬HolShift.HasCM a)
    (hi : UnboundedRatio T.ρ) (j : ℚ_[ℓ] →+* L) :
    ∃ U : (M₂ L)ˣ, Large (transport T.ρ j U) := by
  have ho : IsOpen {g | (T.ρ g).trace ≠ 0} :=
    isOpen_ne_fun (Harmonic.continuous T.cont 1) continuous_const
  obtain ⟨u,hu⟩ := hi
  exact exists_large (ρ:=T.ρ) (u:=u) j ho (nonabelian hℓ hf T hc ⟨u,hu⟩)
    (IndexSign.table_no_pair T hn) hu
omit [CharZero L] [IsAlgClosed L] in
lemma extend {f : GQ → ℚ_[ℓ]} (j : ℚ_[ℓ] →+* L) (U : (M₂ L)ˣ)
    (h : f ∈ translates (character ρ m)) :
    (fun g => j (f g)) ∈ translates (character (transport ρ j U) m) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    refine Submodule.subset_span ⟨x,?_⟩
    funext g
    simp only [character,transport_trace,transport_det,H_map]
  | zero =>
    simp only [Pi.zero_apply,map_zero]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply,map_add]
    exact Submodule.add_mem _ hf hg
  | smul t f _ hf =>
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact Submodule.smul_mem _ (j t) hf
theorem excludes (hℓ : ℓ ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table ℓ c k a) (hc : IsComplexConj c) (hn : ¬HolShift.HasCM a)
    (hi : UnboundedRatio T.ρ) (hm : 0 < m) (ψ : GQ →* ℚ_[ℓ]) :
    (ψ : GQ → ℚ_[ℓ]) ∉ translates (character T.ρ m) := by
  let j := algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
  obtain ⟨U,hU⟩ := large hℓ hf T hc hn hi j
  exact fun h => hU.excludes hm (j.toMonoidHom.comp ψ) (extend j U h)
theorem even_unbounded (hf : OGP.Form N k χ a) (T : Table ℓ c k a) (hk : Even k) :
    UnboundedRatio T.ρ := by
  refine angle T.arch T.localMap hf hk T.ρ T.cont ?_
  filter_upwards [data hf T] with p h hp
  obtain ⟨x,y,_,_,he⟩ := h
  exact ⟨x,y,he⟩
end GLPrime.Projective
end
end
-- AuxEis.Lattice
section
namespace GLPrime.BaseAuxEisLattice
alias zpow_negBase := zpow_neg
end GLPrime.BaseAuxEisLattice
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
abbrev Cell := Fin 2 → ℤ
def piece (u : ℕ) (t : ZMod 3) (τ : ℍ) (r : Cell) : ℂ :=
  if (r 0:ZMod 3) = t then eisSummand (↑(u+1:ℕ)) r τ else 0
def gridSum (u : ℕ) (t : ZMod 3) (τ : ℍ) := ∑' r, piece u t τ r
def horizontal (u : ℕ) (t : ZMod 3) (τ : ℍ) (m : ℤ) :=
  ∑' y : ℤ, piece u t τ ![m,y]
lemma summed (hu : 2 ≤ u) (t : ZMod 3) (τ : ℍ) : Summable (piece u t τ) := by
  apply ((summable_eisSummand (k:=↑(u+1:ℕ)) (by omega) τ).indicator {r | (r 0:ZMod 3) = t}).congr
  intro r
  simp [Set.indicator,piece]
lemma negated (u : ℕ) (t : ZMod 3) (τ : ℍ) (r : Cell) :
    piece u t τ (-r) = (-1:ℂ)^(u+1) * piece u (-t) τ r := by
  simp only [piece,Pi.neg_apply,Int.cast_neg,neg_eq_iff_eq_neg]
  split
  · simp only [eisSummand,Pi.neg_apply,Int.cast_neg,neg_mul,← neg_add,
      GLPrime.BaseAuxEisLattice.zpow_negBase,zpow_natCast]
    rw [neg_eq_neg_one_mul (_ + _),mul_pow,mul_inv,← inv_pow]
    simp
  simp
lemma minus (u : ℕ) (t : ZMod 3) (τ : ℍ) :
    gridSum u t τ = (-1:ℂ)^(u+1) * gridSum u (-t) τ := by
  rw [gridSum,gridSum,← tsum_comp_neg,← tsum_mul_left]
  exact tsum_congr (negated _ _ _)
lemma split (hu : 2 ≤ u) (τ : ℍ) :
    gridSum u 1 τ = (∑' m : ℕ+, horizontal u 1 τ m) +
        (-1:ℂ)^(u+1) * ∑' m : ℕ+, horizontal u (-1) τ m := by
  have hs : Summable fun p : ℤ × ℤ => piece u 1 τ ![p.1,p.2] :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summed hu 1 τ)
  have h : gridSum u 1 τ = ∑' m, horizontal u 1 τ m := by
    rw [gridSum,← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    exact hs.tsum_prod
  have ht : Summable (horizontal u 1 τ) := hs.prod
  have h₀ : horizontal u 1 τ 0 = 0 := by simp [horizontal,piece]
  rw [h,tsum_int_eq_zero_add_tsum_pnat ht,h₀,zero_add,← tsum_mul_left]
  congr 1
  exact tsum_congr fun m => by
    rw [horizontal,horizontal,← tsum_comp_neg,← tsum_mul_left]
    exact tsum_congr fun y => by
      rw [show ![-(m:ℤ),-y] = -![(m:ℤ),y] from by funext i;fin_cases i <;> rfl,negated]
end GLPrime.Complement
end
end
-- AuxEis.Expansion
section
namespace GLPrime.BaseAuxEisExpansion
alias zpow_negBase := zpow_neg
end GLPrime.BaseAuxEisExpansion
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
def scale (u : ℕ) := ((-2 * π * Complex.I) ^ (u+1) / (u.factorial:ℂ))
lemma scale_ne (u : ℕ) : scale u ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero))
    (by exact_mod_cast Nat.factorial_ne_zero _)
def leg (u : ℕ) (t : ZMod 3) (m d : ℕ) : ℂ :=
  if (m:ZMod 3) = t then (d:ℂ)^u else 0
def charge (u : ℕ) (t : ZMod 3) (n : ℕ) :=
  ∑ r ∈ n.divisorsAntidiagonal, leg u t r.1 r.2
def tile (u : ℕ) (t : ZMod 3) (z : ℂ) (p : ℕ+ × ℕ+) :=
  leg u t p.1 p.2 * z ^ (p.1 * p.2 : ℕ)
lemma sum_tile (u : ℕ) (t : ZMod 3) (hz : ‖z‖ < 1) : Summable (tile u t z) := by
  refine Summable.of_norm_bounded (summable_prod_mul_pow u hz).norm (fun p => ?_)
  simp only [tile,leg,norm_mul,norm_pow]
  split
  · rw [norm_pow]
  simp only [norm_zero,zero_mul]
  positivity
lemma sum_charge (u : ℕ) (t : ZMod 3) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => charge u t n * z ^ n)
      (∑' m : ℕ+, ∑' d : ℕ+, tile u t z (m,d)) := by
  have hs := sum_tile u t hz
  rw [← hs.tsum_prod]
  have h : Summable (tile u t z ∘ sigmaAntidiagonalEquivProd) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  have hh : HasSum (fun n : ℕ+ => charge u t n * z ^ (n:ℕ))
      (∑' p, tile u t z p) := by
    rw [← sigmaAntidiagonalEquivProd.tsum_eq (tile u t z)]
    apply h.hasSum.sigma
    intro n
    convert hasSum_fintype _ using 1
    rw [charge,sum_mul,← sum_attach]
    symm
    exact sum_congr rfl fun r _ => by
      change leg u t r.val.1 r.val.2 * z^(r.val.1*r.val.2) = _
      rw [(Nat.mem_divisorsAntidiagonal.mp r.property).1]
  simpa [charge] using (hasSum_pnat_iff (f:=fun n => charge u t n * z ^ n)).mp hh
def atMultiple (m : ℕ+) (τ : ℍ) : ℍ := ⟨(m:ℕ)*(τ:ℂ),by
  simpa using τ.im_pos⟩
lemma at_multiple (m : ℕ+) (τ : ℍ) :
    Complex.exp (2 * π * Complex.I * atMultiple m τ) = Registry.qt 1 τ ^ (m:ℕ) := by
  unfold Registry.qt Function.Periodic.qParam atMultiple
  rw [← Complex.exp_nat_mul]
  congr 1;push_cast;ring
lemma fourier (hu : 2 ≤ u) (t : ZMod 3) (τ : ℍ) (m : ℕ+) :
    horizontal u t τ m = scale u * ∑' d : ℕ+, tile u t (qt 1 τ) (m,d) := by
  by_cases h : ((m:ℕ):ZMod 3) = t
  · have he : horizontal u t τ m =
        ∑' d : ℤ, 1 / ((atMultiple m τ:ℂ) + d) ^ (u+1) := by
      exact tsum_congr fun i => by
        simp only [piece,cons_val_zero,Int.cast_natCast,h,ite_true,eisSummand,
          cons_val_one,GLPrime.BaseAuxEisExpansion.zpow_negBase,zpow_natCast,atMultiple,one_div]
    rw [he,qExpansion_identity_pnat (k:=u) (by omega),at_multiple]
    simp only [scale,tile,leg,h,ite_true,← pow_mul]
  have h0 (y : ℤ) : piece u t τ ![(m:ℤ),y] = 0 := by simp [piece,h]
  simp [horizontal,h0,tile,leg,h]
end GLPrime.Complement
end
end
-- AuxEis.Normalized
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
open GLPrime.Eisen.Coeff
def coeff (u n : ℕ) := charge u 1 n + (-1:ℂ)^(u+1) * charge u (-1) n
def aux (u : ℕ) (τ : ℍ) := gridSum u 1 τ / scale u
lemma fixed (σ : ℂ ≃+* ℂ) (u n : ℕ) : σ (coeff u n) = coeff u n := by
  simp only [coeff,charge,leg,map_add,map_mul,map_pow,map_neg,map_one,map_sum,
    apply_ite σ,map_natCast,map_zero]
lemma first (u : ℕ) : coeff u 1 = 1 := by
  have he : (1:ZMod 3) ≠ -1 := by decide
  simp [coeff,charge,leg,he]
lemma disk (u : ℕ) : InDisk (coeff u) := by
  intro z hz
  simp only [coeff,add_mul,mul_assoc]
  exact (sum_charge u 1 hz).summable.add
    ((sum_charge u (-1) hz).summable.mul_left _)
lemma expansion (hu : 2 ≤ u) : SeriesAt (aux u) (PowerSeries.mk (coeff u)) 1 := by
  intro τ
  have h := (sum_charge u 1 (qt_inside (N:=1) τ)).add
    ((sum_charge u (-1) (qt_inside (N:=1) τ)).mul_left ((-1:ℂ)^(u+1)))
  have ha (t : ZMod 3) : (∑' m : ℕ+, horizontal u t τ m) / scale u =
      ∑' m : ℕ+, ∑' d : ℕ+, tile u t (qt 1 τ) (m,d) := by
    simp_rw [fourier hu,tsum_mul_left]
    rw [mul_div_cancel_left₀ _ (scale_ne u)]
  simp only [aux,split hu,add_div,mul_div_assoc,ha]
  simpa only [coeff,PowerSeries.coeff_mk,smul_eq_mul,add_mul,mul_assoc,Registry.qt] using h
lemma hol (hu : 2 ≤ u) : MDiff (aux u) := by
  have ha : aux u = fun τ => diskSum (coeff u) (qt 1 τ) := by
    funext τ
    simpa only [diskSum,PowerSeries.coeff_mk,smul_eq_mul,Registry.qt] using
      ((expansion hu) τ).tsum_eq.symm
  rw [ha];exact (disk u).hol 1
end GLPrime.Complement
end
end
-- AuxEis.Allowance
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
def volume (u : ℕ) (τ : ℍ) : ℝ :=
  ∑' r : Cell, ‖eisSummand (↑(u+1:ℕ)) r τ‖
lemma volume_move (u : ℕ) (A : DM.SL) (τ : ℍ) :
    volume u (A • τ) = ‖Registry.top (↑(u+1:ℕ)) A τ‖ * volume u τ := by
  rw [volume,volume,← (pairChange A).tsum_eq (fun r => ‖eisSummand (↑(u+1:ℕ)) r τ‖),← tsum_mul_left]
  exact tsum_congr fun r => by
    rw [eisSummand_SL2_apply,norm_mul];rfl
lemma volume_normal (hu : 2 ≤ u) (τ : ℍ) :
    ‖aux u τ‖ ≤ volume u τ / ‖scale u‖ := by
  rw [aux,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply le_trans (norm_tsum_le_tsum_norm (summed hu 1 τ).norm)
  exact (summed hu 1 τ).norm.tsum_le_tsum (fun r => by
    unfold piece;split;exact le_rfl;rw [norm_zero];exact norm_nonneg _)
    (summable_norm_eisSummand (by omega) τ)
lemma volume_bound (hu : 2 ≤ u) : ∃ C : ℝ, ∀ τ : ℍ, 1 ≤ τ.im → volume u τ ≤ C := by
  let k : ℤ := (↑(u+1:ℕ))
  let a : ℍ := ⟨⟨1,1⟩,one_pos⟩
  refine ⟨∑' x : Cell, r a ^ (-k) * ‖x‖ ^ (-k),?_⟩
  intro τ ht
  obtain ⟨n,hn⟩ := ModularGroup_T_zpow_mem_verticalStrip τ (show 0 < (1:ℕ) by decide)
  simp only [Nat.cast_one,one_mul] at hn
  have h : trans n • τ ∈ verticalStrip 1 1 := verticalStrip_anti_right 1 ht hn
  have he : Registry.top k (trans n) τ = 1 := by
    rw [Registry.top,ModularGroup.denom_apply,DM.trans_eq];simp
  have hv : volume u (trans n • τ) = volume u τ := by
    rw [volume_move,he,norm_one,one_mul]
  rw [← hv]
  have hk : (3:ℤ) ≤ k := by unfold k;omega
  have hk' : (2:ℝ) < k := by norm_cast
  apply (summable_norm_eisSummand hk _).tsum_le_tsum
  · intro x
    simp_rw [eisSummand,norm_zpow]
    exact mod_cast summand_bound_of_mem_verticalStrip (lt_trans two_pos hk').le x one_pos h
  exact mod_cast (summable_one_div_norm_rpow hk').mul_left (r a ^ (-k))
end GLPrime.Complement
end
end
-- AuxEis.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Complement
open UpperHalfPlane ModularForm CongruenceSubgroup GLPrime.ModularField
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm Matrix
open Matrix EisensteinSeries
open DM (label Label trans)
open Registry (Leading qt invariant)
variable {τ : ℍ} {A B : DM.SL} {N M n m d k u : ℕ} {i l : ℤ}
  {f g : ℍ → ℂ} {x y z : ℂ} {ι : Type*}
lemma first_coord (hc : (A 1 0:ZMod 3) = 0) : (A 0 0:ZMod 3) ≠ 0 := by
  have h := A.property
  change Matrix.det A.val = 1 at h
  rw [Matrix.det_fin_two] at h
  have hz := congrArg (Int.cast (R:=ZMod 3)) h
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,hc,mul_zero,sub_zero,Int.cast_one] at hz
  exact left_ne_zero_of_mul (hz.trans_ne one_ne_zero)
lemma grid_law (u : ℕ) (τ : ℍ) (hc : (A 1 0:ZMod 3) = 0) :
    gridSum u 1 (A • τ) = Registry.top (↑(u+1:ℕ)) A τ * gridSum u (A 0 0) τ := by
  rw [gridSum,gridSum,← (pairChange A).tsum_eq (piece u (A 0 0) τ),← tsum_mul_left]
  exact tsum_congr fun r => by
    change piece u 1 (A • τ) r = _ * piece u (A 0 0) τ (r ᵥ* A.val)
    have he : (((r ᵥ* A.val) 0 : ℤ):ZMod 3) = (r 0:ZMod 3) * A 0 0 := by
      simp [vecMul,dotProduct,Fin.sum_univ_two,hc]
    simp only [piece,he,mul_eq_right₀ (first_coord hc),eisSummand_SL2_apply,Registry.top]
    split <;> simp
lemma signs (u : ℕ) (hc : (A 1 0:ZMod 3) = 0) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ τ : ℍ,
      aux u (A • τ) = Registry.top (↑(u+1:ℕ)) A τ * ε * aux u τ := by
  have h : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = -1 := by decide
  rcases h _ (first_coord hc) with he|he
  · refine ⟨1,Or.inl rfl,fun τ => ?_⟩
    rw [aux,grid_law _ _ hc,he,mul_one,aux,mul_div_assoc]
  refine ⟨(-1)^(u+1),?_,fun τ => ?_⟩
  · exact neg_one_pow_eq_or ℂ _
  rw [aux,grid_law _ _ hc,he,minus _ (-1),neg_neg,aux,mul_assoc,mul_div_assoc,mul_div_assoc]
end GLPrime.Complement
end
end
