import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TorsionLines
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalReciprocity
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalParameters
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.IntegralNorm
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TorsionSpecialization
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ColemanLogarithms

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.TestProducts in the Goldbach archive (Apache-2.0).

section TraceOrbits

/-!
Partition a finite Galois-stable set of quotient invariants by the
minimal polynomial over the base number field. Each factor is the norm
over one simple extension. Neither extension is assumed to be normal.
-/

open MazurLine IntermediateField
open scoped Classical
noncomputable section

namespace MazurQuotient

variable {F : Type} [Field F] [NumberField F] [Algebra F L]

def pointOf (F : Type) [Field F] [Algebra F L] (b : L) : F⟮b⟯ :=
  ⟨b,mem_adjoin_simple_self F b⟩

theorem pointOf_injective (b : L) :
    Function.Injective (fun ρ : F⟮b⟯ →ₐ[F] L => ρ (pointOf F b)) := by
  intro ρ τ h
  apply adjoin_algHom_ext F
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst y
  exact h

theorem fiber_prod (S : Finset L) (hs : ∀ σ : L ≃ₐ[F] L, ∀ y ∈ S, σ y ∈ S)
    {b : L} (hb : b ∈ S) (f : L → L) (a : F⟮b⟯)
    (hf : ∀ ρ : F⟮b⟯ →ₐ[F] L, ρ a = f (ρ (pointOf F b))) :
    (∏ y ∈ S.filter (fun y => minpoly F y = minpoly F b), f y) =
      algebraMap F L (Algebra.norm F a) := by
  have hInt : IsIntegral F b := (Algebra.IsIntegral.isIntegral (R := ℚ) b).tower_top
  have := adjoin.finiteDimensional hInt
  rw [Algebra.norm_eq_prod_embeddings F L a]
  symm
  refine Finset.prod_bij (fun ρ _ => ρ (pointOf F b)) ?_ ?_ ?_ ?_
  · intro ρ _
    obtain ⟨σ,hσ⟩ := IntermediateField.exists_algEquiv_extend_of_isAlgebraic ρ
    have he : σ b = ρ (pointOf F b) := hσ (pointOf F b)
    rw [←he,Finset.mem_filter]
    exact ⟨hs σ _ hb,minpoly.algEquiv_eq σ _⟩
  · intro ρ _ τ _ h
    exact pointOf_injective (F := F) b h
  · intro y hy
    have hy' : IsConjRoot F b y := (Finset.mem_filter.mp hy).2.symm
    obtain ⟨σ,hσ⟩ := hy'.exists_algEquiv_apply_eq
    exact ⟨σ.toAlgHom.comp (F⟮b⟯).val,Finset.mem_univ _,hσ⟩
  · exact fun ρ _ => hf ρ

variable {p : ℕ} [Fact p.Prime]

theorem orbit_prod
    (ext : (F →ₐ[ℚ] ℂ_[p]) → (L →ₐ[ℚ] ℂ_[p]))
    (hext : ∀ σ y, ext σ (algebraMap F L y) = σ y)
    (S : Finset L) (hs : ∀ σ : L ≃ₐ[F] L, ∀ y ∈ S, σ y ∈ S)
    {b : L} (hb : b ∈ S) (f : L → L) (a : F⟮b⟯)
    (hf : ∀ ρ : F⟮b⟯ →ₐ[F] L, ρ a = f (ρ (pointOf F b))) :
    (∏ σ : F →ₐ[ℚ] ℂ_[p], ∏ y ∈ S.filter (fun y => minpoly F y = minpoly F b),
      ext σ (f y)) = algebraMap ℚ ℂ_[p] (Algebra.norm ℚ a) := by
  have hInt : IsIntegral F b := (Algebra.IsIntegral.isIntegral (R := ℚ) b).tower_top
  have := adjoin.finiteDimensional hInt
  calc
    _ = ∏ σ : F →ₐ[ℚ] ℂ_[p], σ (Algebra.norm F a) := by
      refine Finset.prod_congr rfl fun σ _ => ?_
      rw [←map_prod,fiber_prod S hs hb f a hf,hext]
    _ = _ := by rw [←Algebra.norm_eq_prod_embeddings ℚ ℂ_[p],Algebra.norm_norm]

theorem combine_orbits
    (ext : (F →ₐ[ℚ] ℂ_[p]) → (L →ₐ[ℚ] ℂ_[p]))
    (hext : ∀ σ y, ext σ (algebraMap F L y) = σ y)
    (S : Finset L) (hs : ∀ σ : L ≃ₐ[F] L, ∀ y ∈ S, σ y ∈ S)
    (f : L → L) (n : ℕ)
    (h : ∀ b ∈ S, ∃ a : F⟮b⟯, (∀ ρ : F⟮b⟯ →ₐ[F] L, ρ a = f (ρ (pointOf F b))) ∧
      ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ a) - 1‖ ≤ ‖(p : ℂ_[p])‖^n) :
    ‖(∏ σ : F →ₐ[ℚ] ℂ_[p], ∏ y ∈ S, ext σ (f y)) - 1‖ ≤ ‖(p : ℂ_[p])‖^n := by
  let V := S.image (minpoly F)
  have hV : ∀ i ∈ S, minpoly F i ∈ V := fun i hi => Finset.mem_image_of_mem _ hi
  have step (σ : F →ₐ[ℚ] ℂ_[p]) := Finset.prod_fiberwise_of_maps_to hV (fun y => ext σ (f y))
  simp_rw [←step]
  rw [Finset.prod_comm]
  apply ArtinProduct.norm_prod_sub_one_le
  intro g hg
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨a,ha,he⟩ := h b hb
  rw [orbit_prod ext hext S hs hb f a ha]
  exact he

end MazurQuotient

end
end TraceOrbits

section CuspProducts

/-!
From a field-norm estimate on each individual branch to the product
law for the Coleman unit, for an arbitrary number field and an arbitrary
degree. The orbit decomposition keeps all extensions inside one fixed
algebraic closure of the rationals.
-/

open MazurLine MazurTate TateCurvesTheta IntermediateField
open scoped Classical
noncomputable section

namespace MazurQuotient

variable {p : ℕ} [hp : Fact p.Prime]

structure Test (p : ℕ) [Fact p.Prime] where
  fn : {K : Type} → [Field K] → K → K
  map : ∀ {K M : Type} [Field K] [Field M] (ρ : K →+* M) (z : K),
    ρ (fn z) = fn (ρ z)
  series : PowerSeries ℤ_[p]
  eval : ∀ z : ℂ_[p], z ≠ 0 → ‖z‖ < 1 → fn (TateUnit.j z) = YapNorm.value series z

def cubicTest (p : ℕ) [Fact p.Prime] : Test p where
  fn z := 1 - 54000 / z
  map ρ z := by rw [map_sub,map_one,map_div₀,map_ofNat]
  series := TateUnit.F p
  eval _ _ hz := (TateUnit.value_F hz).symm

namespace DiskFamily

variable {F : Type} [Field F] [NumberField F] [Algebra F L]
  {d : DiskFamily F p} {P : Points d.curve}

theorem FixedLine.layer (hP : d.FixedLine P) (r : ℕ) (σ : F →ₐ[ℚ] ℂ_[p])
    (H : Test p) (S : Finset L) (hS : (S : Set L) = values p r P) :
    (∏ b ∈ S, extRat σ (H.fn b)) =
      ∏ z ∈ Polynomial.nthRootsFinset (p^r) ((d.s σ).q : ℂ_[p]),
        YapNorm.value H.series z := by
  calc
    _ = ∏ b ∈ S, H.fn (extRat σ b) :=
      Finset.prod_congr rfl fun b _ => H.map (extRat σ).toRingHom b
    _ = _ := by
      rw [hP.prod r σ H.fn S hS]
      apply Finset.prod_congr rfl
      intro z hz
      exact H.eval z (Polynomial.ne_zero_of_mem_nthRootsFinset (d.s σ).q.ne_zero hz)
        (YapNorm.root_lt_one (d.s σ).norm_lt_one (pow_pos hp.out.pos _) hz)

def NormBound (F : Type) [Field F] [NumberField F] [Algebra F L]
    (H : Test p) (r : ℕ) (b : L) : Prop :=
  ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ (H.fn (pointOf F b))) - 1‖ ≤ ‖(p : ℂ_[p])‖^r

theorem FixedLine.prod_one (hP : d.FixedLine P) (H : Test p) (k : ℕ)
    (hn : ∀ r : ℕ, ∀ b ∈ values p (r+k) P, NormBound F H r b) :
    (∏ σ : F →ₐ[ℚ] ℂ_[p], YapNorm.value (YapNorm.coleman H.series) ((d.s σ).q : ℂ_[p])) = 1 := by
  apply YapNorm.prod_eq_one Finset.univ (fun σ => ((d.s σ).q : ℂ_[p]))
    (fun σ _ => (d.s σ).norm_lt_one) (fun σ _ => (d.s σ).q.ne_zero) H.series k
  intro r
  let S := (hP.finite (r+k)).toFinset
  have hS : (S : Set L) = values p (r+k) P := Set.Finite.coe_toFinset _
  have hs : ∀ σ : L ≃ₐ[F] L, ∀ b ∈ S, σ b ∈ S := by
    intro σ b hb
    change b ∈ (S : Set L) at hb
    change σ b ∈ (S : Set L)
    rw [hS] at hb ⊢
    exact values_invariant _ σ (hP.stable σ) hb
  suffices he : (∏ σ : F →ₐ[ℚ] ℂ_[p], ∏ y ∈ S, extRat σ (H.fn y)) =
      ∏ σ : F →ₐ[ℚ] ℂ_[p], ∏ z ∈ Polynomial.nthRootsFinset (p^(r+k)) ((d.s σ).q : ℂ_[p]),
        YapNorm.value H.series z by
    rw [←he]
    apply combine_orbits extRat extRat_map S hs H.fn r
    intro b hb
    change b ∈ (S : Set L) at hb
    rw [hS] at hb
    exact ⟨H.fn (pointOf F b),fun ρ => H.map ρ.toRingHom _,hn r b hb⟩
  exact Finset.prod_congr rfl fun σ _ => hP.layer (r+k) σ H S hS

theorem prod_one (d : DiskFamily F p) (H : Test p)
    (hn : ∀ P : Points d.curve, d.FixedLine P → ∃ k : ℕ, ∀ r : ℕ,
      ∀ (D : Points d.curve) (b : L), Branch p (r+k) P D b → NormBound F H r b) :
    (∏ σ : F →ₐ[ℚ] ℂ_[p], YapNorm.value (YapNorm.coleman H.series) ((d.s σ).q : ℂ_[p])) = 1 := by
  obtain ⟨P,hP⟩ := d.line_exists
  obtain ⟨k,hk⟩ := hn P hP
  apply hP.prod_one H k
  rintro r b ⟨D,hD⟩
  exact hk r D b hD

end DiskFamily
end MazurQuotient

end
end CuspProducts

section TestSupport

/-!
A monic test of degree zero at infinity.  Off the test divisor it is a
unit, and it is a principal unit at every pole of its argument. We use a
single index type for the two multisets, retaining all multiplicities.
-/

open MazurLine MazurTate TateCurvesTheta
open scoped Classical
noncomputable section
namespace MazurQuotient.Test

variable {p : ℕ} [Fact p.Prime] {H : Test p} {S : Finset L}

def Supported (H : Test p) (S : Finset L) : Prop :=
  ∃ n : ℕ, ∃ a b : Fin n → L, (∀ i, a i ∈ S ∧ b i ∈ S) ∧
    ∀ z : L, H.fn z = ∏ i, (z - a i) / (z - b i)

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
    {x y z : L}

private theorem principal_norm (hx : v (x-1) < 1) : v x = 1 := by
  rw [show x = (x-1)+1 by ring,v.map_add_eq_of_lt_right (by rwa [map_one]),map_one]

private theorem principal_mul (hx : v (x-1) < 1) (hy : v (y-1) < 1) : v (x*y-1) < 1 := by
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ hy)
  rwa [map_mul,principal_norm v hy,mul_one]

private theorem principal_factor (hx : v x ≤ 1) (hy : v y ≤ 1) (hz : 1 < v z) :
    v ((z-x)/(z-y)-1) < 1 := by
  have he : v (z-y) = v z := v.map_sub_eq_of_lt_left (hy.trans_lt hz)
  have hn : z-y ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact (zero_lt_one.trans hz).ne he
  rw [div_sub_one hn,sub_sub_sub_cancel_left,map_div₀,he,
    div_lt_one₀ (zero_lt_one.trans hz)]
  exact (v.map_sub_le hy hx).trans_lt hz

theorem Supported.principal (hs : H.Supported S) (hi : ∀ x ∈ S, IsIntegral ℤ x)
    (hz : 1 < v z) : v (H.fn z - 1) < 1 := by
  obtain ⟨n,a,b,hm,he⟩ := hs
  have hb (x : L) (hx : x ∈ S) : v x ≤ 1 :=
    ArtinProduct.valuation_integer_le_one v ⟨x,hi x hx⟩
  rw [he]
  let f (i : Fin n) := (z-a i)/(z-b i)
  have ok (s : Finset (Fin n)) : v ((∏ i ∈ s, f i)-1) < 1 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty,sub_self,map_zero];exact zero_lt_one
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact principal_mul v (principal_factor v (hb _ (hm i).1) (hb _ (hm i).2) hz) ih
  exact ok Finset.univ

theorem Supported.near (hs : H.Supported S) (hi : ∀ x ∈ S, IsIntegral ℤ x)
    (hz : v z ≤ 1) (hu : v (H.fn z) ≠ 1) : ∃ x ∈ S, v (z-x) < 1 := by
  by_contra! h
  have hb (x : L) (hx : x ∈ S) : v (z-x) = 1 := by
    have h' : v x ≤ 1 := ArtinProduct.valuation_integer_le_one v ⟨x,hi x hx⟩
    exact le_antisymm (v.map_sub_le hz h') (h x hx)
  obtain ⟨n,a,b,hm,he⟩ := hs
  apply hu
  rw [he,map_prod]
  exact Finset.prod_eq_one fun i _ => by rw [map_div₀,hb _ (hm i).1,hb _ (hm i).2,div_one]

theorem eval_principal (hc : PowerSeries.constantCoeff H.series = 1)
    (s : TateParameter ℂ_[p]) : ‖H.fn s.tateJ - 1‖ < 1 := by
  rw [←specialize_j,H.eval _ s.q.ne_zero s.norm_lt_one]
  change ‖YapNorm.evalHom s.norm_lt_one H.series - 1‖ < 1
  obtain ⟨G,hG⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (H.series-1) = 0 by rw [map_sub,hc,map_one,sub_self])
  rw [←map_one (YapNorm.evalHom s.norm_lt_one),←map_sub,hG,map_mul,YapNorm.evalHom_X,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (YapNorm.norm_evalHom_le_one _ G)).trans_lt
    s.norm_lt_one

end MazurQuotient.Test

end
end TestSupport

section ArtinOff

/-!
The away-from-p hypotheses in terms of the support of a CM test.
The level lost in the projection depends only on the test, including
all singular moduli obtained by a fixed finite sequence of Hecke moves.
-/

open MazurLine MazurTate MazurLocal.GoodInertia ArtinProduct WeierstrassCurve
open IsDedekindDomain
open scoped Classical NumberField
noncomputable section
namespace MazurQuotient

variable {p : ℕ} [hp : Fact p.Prime] {H : Test p}

structure CMTest (H : Test p) : Prop where
  constant : PowerSeries.constantCoeff H.series = 1
  support : ∃ S : Finset L, H.Supported S ∧ ∀ x ∈ S, IsIntegral ℤ x ∧ CMValue p x

structure CMTestLevel (H : Test p) (k : ℕ) : Prop where
  constant : PowerSeries.constantCoeff H.series = 1
  support : ∃ S : Finset L, H.Supported S ∧ ∀ x ∈ S, IsIntegral ℤ x ∧
    ∃ a : ℕ, 0 < a ∧ a < p^(k+1) ∧ RatioBound p x a

theorem CMTest.level (h : CMTest H) (hl : 11 ≤ p) : ∃ k, CMTestLevel H k := by
  obtain ⟨S,hS,hs⟩ := h.support
  have hb (x : L) (hx : x ∈ S) := (hs x hx).2.ratio_bound hp.out hl
  choose! a hpos hbd using hb
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (S.sup a) hp.out.one_lt
  refine ⟨k,h.constant,S,hS,fun x hx => ⟨(hs x hx).1,a x,hpos x hx,?_,hbd x hx⟩⟩
  exact (Finset.le_sup (f := a) hx).trans_lt (hk.trans_le
    (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ k)))

variable {F : Type} [Field F] [NumberField F] [Algebra F L] {k r : ℕ}
    {b : F} {R T : Points (ofJ b)}
    (basis : LineBasis (p^(r+k+1)) R T) (χ : Characters (p^(r+k+1)) R)

include basis in
theorem inertia_project (hl : 11 ≤ p) {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation L Γ} {ℓ : ℕ} (hlp : ℓ.Prime) (hne : ℓ ≠ p)
    (hu : v (p:L) = 1) (hv : v (ℓ:L) < 1) (hb : v (algebraMap F L b) ≤ 1)
    (σ : L ≃ₐ[F] L) (hσ : ∀ y, v y ≤ 1 → v (σ y - y) < 1) :
    precisionChar p r k χ.ratio σ = 1 := by
  have hcp : Nat.Coprime (12*ℓ) p := by
    apply Nat.Coprime.mul_left
    · apply (Nat.coprime_comm.mp (hp.out.coprime_iff_not_dvd.mpr ?_))
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 12) h
      have hpp := hp.out
      interval_cases p <;> norm_num at hpp <;> norm_num at h
    · exact (Nat.coprime_primes hlp hp.out).mpr hne
  have hpow : χ.ratio σ ^ (p-1) = 1 := by
    apply χ.ratio_pow_of_power hp.out rfl hcp
    have : NeZero (p^(r+k+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have hfix := good_inertia hp.out hl hu hv hb basis hσ
    have he := χ.ratio_eq_one basis (σ^(12*ℓ))
      (hfix R (basis.order ▸ addOrderOf_nsmul_eq_zero R)) (hfix T basis.killed)
    rw [he,one_pow]
  rw [precisionChar_apply,MonoidHom.pow_apply,hpow,map_one]

include basis in
theorem away_of_support (hl : 11 ≤ p) (h : CMTestLevel H k) (a : Fˣ) (ha : (a:F) = H.fn b)
    (v : HeightOneSpectrum (𝓞 F)) (hv : (residuePrime v).1 ≠ p) :
    AbsoluteAwayAt (precisionChar p r k χ.ratio) a v := by
  let w := valuationAt v
  have hu := w.other_prime_unit hp.out hv
  obtain ⟨S,hS,hs⟩ := h.support
  have hi (x : L) (hx : x ∈ S) := (hs x hx).1
  have he : algebraMap F L (a:F) = H.fn (algebraMap F L b) := by rw [ha,H.map]
  by_cases hb : w.u (algebraMap F L b) ≤ 1
  · apply AbsoluteAwayAt.of_valuation w
    · exact fun σ _ hσ => inertia_project basis χ hl (residuePrime v).2 hv
        hu w.residue_lt_one hb σ hσ
    intro hn σ hiso hσ
    rw [he] at hn
    obtain ⟨x,hx,hnear⟩ := hS.near w.u hi hb hn
    obtain ⟨hx',j,hj,hjl,hbound⟩ := hs x hx
    have hxi : w.u x ≤ 1 := valuation_integer_le_one w.u ⟨x,hx'⟩
    have hf := hbound (ofJ b) basis χ w.u hu (by rw [ofJ_j];exact hb)
      hxi (by rw [ofJ_j];exact hnear) σ hiso (q := Ideal.absNorm v.asIdeal) hσ
    apply precisionChar_eq_one p r k χ.ratio (by omega) σ hj hjl
    rw [MonoidHom.pow_apply,pow_right_comm,←map_pow,hf,one_pow]
  · apply AbsoluteAwayAt.of_valuation_principal w
    rw [he]
    exact hS.principal w.u hi (lt_of_not_ge hb)

end MazurQuotient

end
end ArtinOff

section ColemanLogCusp

/-!
Equation (9) for the conjugate points of a disk family and integer
combinations of closed points, allowing different residue fields.
-/

open MazurLine MazurTate TateCurvesTheta IntermediateField ColemanLog
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]

namespace MazurQuotient.DiskFamily

variable {F : Type} [Field F] [NumberField F]

/-- Use the product identity over the embeddings of F directly. -/
theorem sum_zero_of_prod_one (d : DiskFamily F p) (G : PowerSeries ℤ_[p])
    (hG : PowerSeries.constantCoeff G = 1)
    (hprod : (∏ σ : F →ₐ[ℚ] ℂ_[p], YapNorm.value G ((d.s σ).q : ℂ_[p])) = 1) :
    (∑ σ : F →ₐ[ℚ] ℂ_[p], logPrimitive G ((d.s σ).q : ℂ_[p])) = 0 :=
  sum_eq_zero_of_prod_eq_one hG Finset.univ (fun σ => ((d.s σ).q : ℂ_[p]))
    (fun σ _ => (d.s σ).norm_lt_one) hprod

variable [Algebra F L]

/-- The branch estimates in CuspProducts imply the vanishing of the
primitive on the associated closed point. -/
theorem sum_zero (d : DiskFamily F p) (H : Test p)
    (hH : PowerSeries.constantCoeff H.series = 1)
    (hn : ∀ P : Points d.curve, d.FixedLine P → ∃ k : ℕ, ∀ r : ℕ,
      ∀ (D : Points d.curve) (b : L), Branch p (r+k) P D b → NormBound F H r b) :
    (∑ σ : F →ₐ[ℚ] ℂ_[p], logPrimitive (YapNorm.coleman H.series)
      ((d.s σ).q : ℂ_[p])) = 0 :=
  d.sum_zero_of_prod_one _ (YapNorm.constant_coleman hH) (d.prod_one H hn)

end MazurQuotient.DiskFamily

namespace ColemanLog

/-- Signed sums of closed points. Each inner index type can be the set
of embeddings of a different number field. -/
theorem sum_closed_points {ι : Type*} {κ : ι → Type*}
    {G : PowerSeries ℤ_[p]} (hG : PowerSeries.constantCoeff G = 1)
    (s : Finset ι) (m : ι → ℤ) (u : ∀ i, Finset (κ i)) (z : ∀ i, κ i → ℂ_[p])
    (hz : ∀ i ∈ s, ∀ j ∈ u i, ‖z i j‖ < 1)
    (hprod : ∀ i ∈ s, (∏ j ∈ u i, YapNorm.value G (z i j)) = 1) :
    (∑ i ∈ s, m i • ∑ j ∈ u i, logPrimitive G (z i j)) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [sum_eq_zero_of_prod_eq_one hG (u i) (z i) (hz i hi) (hprod i hi), smul_zero]

end ColemanLog

end
end ColemanLogCusp
