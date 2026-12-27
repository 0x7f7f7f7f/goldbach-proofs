import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PiecesCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.Decomposition

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SignedBlocks and Decomposition in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Recentering a signed cell of the primary unit pool. -/
namespace NineCM.Fock
open Finset Filter Fejer Cubic81.Rank
open Cubic81.Fejer (logPlace)
open Real (log)
open scoped Classical BigOperators
noncomputable section

variable {t η θ : ℝ}

theorem short_from_logs (r : Root t) (hθ : 0 < θ) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ u : Expo, (∀ i, |logPlace t u i| ≤ θ/2 * log T) →
      ‖prod (unitVec u) z‖ ≤ (T:ℝ)^θ := by
  filter_upwards [Cubic81.Fock.short_from_logs r hθ z.1,Cubic81.Fock.short_from_logs r hθ z.2]
    with T h₁ h₂ u hu
  rw [unitVec,prod_incl,Prod.norm_def]
  exact max_le (h₁ u hu) (h₂ u hu)

def recentered (S : Finset Expo) (c : Expo) : Finset Expo :=
  S.image (fun u => c⁻¹ * u)

theorem recentered_card (S : Finset Expo) (c : Expo) :
    ((recentered S c).image unitVec).card = S.card := by
  rw [card_image_of_injective _ unitVec_inj, recentered, card_image_of_injective _
    (show Function.Injective (fun u => c⁻¹ * u) from mul_right_injective _)]

theorem recentered_neg {S : Finset Expo} (hs : ∀ u, Fejer.flip * u ∈ S ↔ u ∈ S) (c : Expo) :
    ∀ u ∈ (recentered S c).image unitVec, -u ∈ (recentered S c).image unitVec := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  rw [← unitVec_neg, mul_left_comm]
  exact mem_image_of_mem _ (mem_image_of_mem _ ((hs w).mpr hw))

theorem recentered_eq (S : Finset Expo) (c : Expo) :
    Piece.shift (unitVec c) ((recentered S c).image unitVec) = S.image unitVec := by
  rw [Piece.shift,recentered,image_image,image_image]
  exact image_congr fun u _ => by simp only [Function.comp_apply, ← unitVec_mul, mul_inv_cancel_left]

theorem pieces (r : Root t) (hη : regular η) (hθ : 0 < θ)
    (hsmall : θ ≤ 1/10000000) (z : Triple) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ q : ℕ, Cubic81.Word.scaleGood t q → log T ≤ (q:ℝ) → (q:ℝ) ≤ 20 * log T →
      ∀ S ⊆ primary t η T, S.Nonempty → (∀ u, Fejer.flip * u ∈ S ↔ u ∈ S) →
      (∀ u ∈ S, ∀ v ∈ S, ∀ i, |logPlace t u i - logPlace t v i| ≤ (θ/6) * logSize T) →
      ∀ b : ℝ, b * (logSize T)^2 ≤ (S.card:ℝ) →
      ∃ γ U, Piece t (9*b) C η θ z T q γ U ∧ Piece.shift γ U = S.image unitVec := by
  obtain ⟨B,hB,hsource⟩ := Cubic81.Fock.source_size r
  let C := B + 2*(2*B+1)^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [Cubic81.Blend.log_lim.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2,
    Root.primary_physical r hη, Root.primary_short r hη z, short_from_logs r hθ z]
    with T hlog hT hcent hmove hshort q hq hlo hhi S hsub hnon hsym hd b hsize
  obtain ⟨c,hc⟩ := hnon
  let V := recentered S c
  let U := V.image unitVec
  have hcard : U.card = S.card := recentered_card S c
  have hshift : Piece.shift (unitVec c) U = S.image unitVec := recentered_eq S c
  have hlog' : 0 ≤ log T := zero_le_one.trans hlog
  have hbase : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hexp : (T:ℝ)^(1-2*η) ≤ (T:ℝ)^(1-η) :=
    Real.rpow_le_rpow_of_exponent_le hbase (by linarith only [hη.1])
  have hsour (u : Expo) (hu : u ∈ V) (i : Axis) : |logPlace t u i| ≤ θ/2 * log T := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [Cubic81.Fock.log_recenter r]
    exact (hd _ hv _ hc i).trans_eq (by unfold logSize; ring)
  have hlogs (i : Axis) (x : Triple) (hx : x ∈ U) : |Cubic81.Word.logAt t i x.1| ≤ θ/2 * log T := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hsour u hu i
  have hcoords (u : Expo) (hu : u ∈ V) :
      |(u.toAdd.1:ℝ)| ≤ B * log T ∧ |(u.toAdd.2.1:ℝ)| ≤ B * log T := by
    have hθ' : θ/2 ≤ 1 := by linarith only [hsmall]
    exact hsource _ hlog' u fun i => (hsour u hu i).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ' hlog')
  have hunit : ∀ x ∈ U, (normForm x).natAbs = 1 := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact unitVec_norm _
  refine ⟨unitVec c,U,⟨recentered_neg hsym c,?_,?_,?_,hq,hhi,hunit,?_,?_,unitVec_norm _,
    (hcent c (hsub hc)).trans hexp,?_,V,rfl,?_⟩,hshift⟩
  · rw [hcard]
    exact (show 9*b*(log T)^2 = b*(logSize T)^2 by unfold logSize; ring).trans_le hsize
  · rw [show U.card = V.card from card_image_of_injective _ unitVec_inj]
    have h := Cubic81.Blend.card_exponents (mul_nonneg hB.le hlog') hcoords
    have hh : 2*(B*log T)+1 ≤ (2*B+1)*log T := by nlinarith only [hlog]
    refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
      zero_le_two).trans ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (sq_nonneg _)
  · have hu (x : U) : x.val = incl x.val.1 := by
      obtain ⟨v,_,he⟩ := mem_image.mp x.property
      rw [← he]; rfl
    refine ⟨r.cubic,?_,?_,?_⟩
    · intro x y h
      exact Subtype.ext ((hu x).trans ((congrArg incl h).trans (hu y).symm))
    · intro x
      obtain ⟨v,_,he⟩ := mem_image.mp x.property
      rw [← he]
      exact Cubic81.Fejer.unitVec_norm v
    intro i u
    have ht := mul_le_mul_of_nonneg_right (show θ ≤ 1 by linarith only [hsmall]) hlog'
    linarith only [ht,hlo,hlogs i u u.property]
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact hshort u (hsour u hu)
  · intro i u hu
    exact (hlogs i u hu).trans (mul_le_mul_of_nonneg_right (half_le_self hθ.le) hlog')
  · rw [hshift]
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (hmove u (hsub hu)).trans hexp
  · intro u hu
    have h := hcoords u hu
    have hc' : B*log T ≤ C*log T :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hlog'
    exact ⟨h.1.trans hc', h.2.trans hc'⟩

end
end NineCM.Fock

end

section

/-!
Exact disintegration of the finite signed unit pool into its cells.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Blend

open Fejer Supply Edge

abbrev Index := Finset Expo

def block (_t : ℝ) (i : Index) := i.image unitVec

def weight (t η : ℝ) (T : ℕ) (i : Index) : ℝ :=
  (block t i).card / ((pool3 t η T).card:ℝ)

def Distribution (t b C η θ D : ℝ) (z : Triple) (T : ℕ) (I : Finset Index) : Prop :=
  (I.card:ℝ) ≤ D ∧
  ∑ i ∈ I, weight t η T i = 1 ∧
  (∀ (N : ℕ) [NeZero N] (ξ : Freq N), symbol z (pool3 t η T) ξ =
    ∑ i ∈ I, weight t η T i * symbol z (block t i) ξ) ∧
  ∀ i ∈ I, ∃ (q : ℕ) (γ : Triple) (U : Finset Triple),
    Piece t b C η θ z T q γ U ∧ Piece.shift γ U = block t i

def Scale (t : ℝ) (T : ℕ) : Prop :=
  ∃ q : ℕ, Cubic81.Word.scaleGood t q ∧ log T ≤ (q:ℝ) ∧ (q:ℝ) ≤ 20 * log T

theorem scales {t : ℝ} (r : Root t) : ∃ᶠ T : ℕ in atTop, Scale t T :=
  Cubic81.Fock.scales r

def Blocks (t b C η θ D : ℝ) (z : Triple) :=
  ∀ᶠ T : ℕ in atTop, Scale t T → ∃ I, Distribution t b C η θ D z T I

lemma weight_nonneg (t η : ℝ) (T : ℕ) (i : Index) : 0 ≤ weight t η T i := by
  unfold weight
  positivity

variable {t η : ℝ} {T : ℕ} {I : Finset Index}

lemma join_sum (hi : I.biUnion id = primary t η T)
    (hi' : Set.PairwiseDisjoint (↑I : Set Index) id)
    (f : Triple → ℝ) :
    (∑ v ∈ pool3 t η T, f v) = ∑ i ∈ I, ∑ v ∈ block t i, f v := by
  unfold pool3 block
  simp_rw [sum_map, sum_image unitVec_inj.injOn]
  rw [← hi, sum_biUnion hi']
  rfl

lemma weights_join (r : Root t) (hη : regular η) (hT : 2 ≤ T)
    (hi : I.biUnion id = primary t η T)
    (hi' : Set.PairwiseDisjoint (↑I : Set Index) id) :
    ∑ i ∈ I, weight t η T i = 1 := by
  have he := join_sum hi hi' (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have hp := card_pos.mpr (pool3_nonempty r hη hT)
  unfold weight
  rw [← sum_div,← he,div_self (by positivity)]

lemma join_wave (hi : I.biUnion id = primary t η T)
    (hi' : Set.PairwiseDisjoint (↑I : Set Index) id)
    (z : Triple) (N : ℕ) [NeZero N] (ξ : Freq N) :
    symbol z (pool3 t η T) ξ = ∑ i ∈ I, weight t η T i * symbol z (block t i) ξ := by
  unfold weight Edge.symbol
  rw [expect_eq_sum_div_card, join_sum hi hi', sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [div_mul_eq_mul_div,card_mul_expect]

end NineCM.Blend

end
end

section

/-!
A simultaneous decomposition into small blocks along unbounded integer scales.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Blend

open Fejer Supply Edge

theorem blocks_exist {t η θ : ℝ} (r : Root t) (hη : regular η) (hθ : 0 < θ)
    (_hsep : θ ≤ η/10) (hsmall : θ ≤ 1/10000000) (z : Triple) :
    ∃ b C D : ℝ, 0 < b ∧ 0 < C ∧ 0 < D ∧ Blocks t b C η θ D z := by
  obtain ⟨C,hC,hp⟩ := Fock.pieces r hη hθ hsmall z
  obtain ⟨b,D,hb,hD,hcells⟩ := r.primary_cells hη (θ/6) (by positivity)
  refine ⟨9*b,C,D,by positivity,hC,hD,?_⟩
  filter_upwards [hp,hcells,eventually_ge_atTop 2] with T hP hcell hT hscale
  obtain ⟨I,hi,hi',hI,hcell⟩ := hcell
  obtain ⟨q,hq,hl,hu⟩ := hscale
  refine ⟨I,hI,weights_join r hη hT hi hi',join_wave hi hi' z,?_⟩
  intro S hS
  obtain ⟨hsym,hcard,hdiam⟩ := hcell S hS
  have hsub : S ⊆ primary t η T := by
    intro u hu
    rw [← hi]
    exact mem_biUnion.mpr ⟨S,hS,hu⟩
  have hnon : S.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ).mp
    ((mul_pos hb (pow_pos (logSize_pos hT) 2)).trans_le hcard))
  obtain ⟨γ,U,hpiece,hshift⟩ := hP q hq hl hu S hsub hnon hsym hdiam b hcard
  exact ⟨q,γ,U,hpiece,hshift⟩

end NineCM.Blend

end
end
