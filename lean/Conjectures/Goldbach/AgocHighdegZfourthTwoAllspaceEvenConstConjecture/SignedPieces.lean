import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.WordRelations
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.EmpiricalPass
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.BandHaar

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from SignedBlocks and Decomposition in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Choose physical scales on the simultaneous separation subsequence. -/
namespace Qrt2.Fock
open Filter
open Real (log exp exp_pos exp_log exp_le_exp)

theorem scales {t : ℝ} (r : Fejer.Root t) :
    ∃ᶠ T : ℕ in atTop, ∃ q : ℕ, Word.scaleGood t q ∧
      log T ≤ (q:ℝ) ∧ (q:ℝ) ≤ 20 * log T := by
  rw [frequently_atTop]
  intro m
  obtain ⟨q,hq,hgood⟩ := Word.scaleGood_exists r.cubic (10*m+9)
  have hq' : 10*(m:ℝ) + 10 ≤ q := by exact_mod_cast (by omega : 10*m + 10 ≤ q)
  have hq0 : 10 ≤ (q:ℝ) := by linarith only [hq',show 0 ≤ (m:ℝ) from Nat.cast_nonneg _]
  let T := ⌈exp (q/10)⌉₊
  have h1 : exp (q/10) ≤ T := Nat.le_ceil _
  have h2 : (T:ℝ) < exp (q/10) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have h3 := Real.add_one_le_exp ((q:ℝ)/10)
  have hp := (exp_pos _).trans_le h1
  refine ⟨T,?_,q,hgood,?_,?_⟩
  · exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [h1,h3,hq'])
  · rw [← exp_le_exp,exp_log hp]
    have he : 2 ≤ exp (q - q/10) := by linarith only [Real.add_one_le_exp ((q:ℝ)-q/10),hq0]
    have hh := mul_le_mul_of_nonneg_right he (exp_pos (q/10)).le
    rw [← Real.exp_add,sub_add_cancel] at hh
    linarith only [h2,h3,hq0,hh]
  have he : (q:ℝ)/10 ≤ log T := by rw [← exp_le_exp,exp_log hp]; exact h1
  linarith only [he,hq0]

end Qrt2.Fock

end

section

namespace Qrt2.Fock
open Finset Filter Fejer Rank
open Real (exp log exp_pos log_pos)
open scoped Classical BigOperators Topology
noncomputable section

/-! Recentering in logarithmic coordinates and the inverse lattice bound. -/

variable {t θ : ℝ}

theorem log_recenter (r : Root t) (u c : Expo) (i : Axis) :
    logPlace t (c⁻¹*u) i = logPlace t u i - logPlace t c i := by
  have h := r.log_mul c (c⁻¹*u) i
  rw [mul_inv_cancel_left] at h
  linarith

theorem source_size (r : Root t) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 ≤ L → ∀ u : Expo,
      (∀ i, |logPlace t u i| ≤ L) →
      |(u.toAdd.1:ℝ)| ≤ C * L ∧ |(u.toAdd.2.1:ℝ)| ≤ C * L := by
  have hs := r.step_pos
  have hd := r.depth_pos
  let g := logPlace t grow 2 / Fejer.step t
  let B := (1 + |g|) / depth t
  let A := (1 + B * |logPlace t turn 0|) / Fejer.step t
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro L hL u hu
  obtain ⟨a,b,s,rfl⟩ := expo_split u
  change |(a:ℝ)| ≤ (A+B) * L ∧ |(b:ℝ)| ≤ (A+B) * L
  have heb : (b:ℝ)*depth t =
      logPlace t (expo a b s) 2 - logPlace t (expo a b s) 0 * g := by
    rw [r.log_expo, r.log_expo, depth, cross, Fejer.slope]
    change (b:ℝ)*(logPlace t turn 2 - logPlace t turn 0 / Fejer.step t * logPlace t grow 2) =
      a * logPlace t grow 2 + b * logPlace t turn 2 -
        (a * Fejer.step t + b * logPlace t turn 0) * (logPlace t grow 2 / Fejer.step t)
    field_simp
    ring
  have hb : |(b:ℝ)| ≤ B * L := by
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, heb]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (hu 2) (mul_le_mul_of_nonneg_right (hu 0) (abs_nonneg g))).trans ?_
    unfold B
    rw [mul_right_comm, div_mul_cancel₀ _ hd.ne']
    exact le_of_eq (by ring)
  have hea : (a:ℝ)*Fejer.step t =
      logPlace t (expo a b s) 0 - b * logPlace t turn 0 := by
    rw [r.log_expo,add_sub_cancel_right]
    rfl
  have ha : |(a:ℝ)| ≤ A * L := by
    apply (mul_le_mul_iff_left₀ hs).mp
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, hea]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (hu 0) (mul_le_mul_of_nonneg_right hb (abs_nonneg _))).trans ?_
    unfold A
    rw [mul_right_comm (_ / _) L (Fejer.step t), div_mul_cancel₀ _ hs.ne']
    exact le_of_eq (by ring)
  exact ⟨ha.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hL),
    hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hL)⟩

theorem short_from_logs (r : Root t) (hθ : 0 < θ) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ u : Expo, (∀ i, |logPlace t u i| ≤ θ/2 * log T) →
      ‖prod (unitVec u) z‖ ≤ (T:ℝ)^θ := by
  let C := ∑ i : Axis, ‖arch t i z‖
  have hC : 0 ≤ C := by unfold C; positivity
  have he := ((tendsto_rpow_atTop (half_pos hθ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (distortion t * C))
  filter_upwards [he,eventually_ge_atTop 2] with T hb hT u hu
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hp (i : Axis) : ‖arch t i (unitVec u)‖ ≤ (T:ℝ)^(θ/2) := by
    refine mag_bound hT'.le ?_
    rw [Real.rpow_def_of_pos hT']
    apply (Real.log_le_iff_le_exp (abs_pos.mpr (r.place_ne _ _))).mp
    refine ((le_abs_self _).trans (hu i)).trans ?_
    have hlog := Real.log_nonneg (show 1 ≤ (T:ℝ) by exact_mod_cast (show 1 ≤ T by omega))
    unfold wt
    split <;> nlinarith
  have hi (i : Axis) : ‖arch t i (act u z)‖ ≤ C * (T:ℝ)^(θ/2) := by
    rw [r.act_arch, norm_mul, mul_comm]
    exact mul_le_mul (single_le_sum (f := fun j => ‖arch t j z‖)
      (fun _ _ => by positivity) (mem_univ i)) (hp i) (norm_nonneg _) hC
  apply (r.physical_size (by positivity) hi).trans
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (T:ℝ)^(θ/2))).trans_eq
    (by change (T:ℝ)^(θ/2) * (T:ℝ)^(θ/2) = _; rw [← Real.rpow_add hT', add_halves])

end
end Qrt2.Fock

end

section

/-!
Count the exponents of units in a bounded rectangle.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Blend

open Fejer

lemma log_lim : Tendsto (fun T : ℕ => log T) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma card_exponents {V : Finset Expo} {x : ℝ} (hx : 0 ≤ x)
    (hV : ∀ u ∈ V, |(u.toAdd.1:ℝ)| ≤ x ∧ |(u.toAdd.2.1:ℝ)| ≤ x) :
    (V.card:ℝ) ≤ 2*(2*x+1)^2 := by
  let J := slab x x
  have hcard : V.card ≤ (J ×ˢ (J ×ˢ (univ : Finset (ZMod 2)))).card := by
    apply card_le_card_of_injOn (fun u : Expo => u.toAdd)
    · intro u hu
      obtain ⟨ha,hb⟩ := hV u hu
      exact mem_product.mpr ⟨mem_slab.mpr (abs_le.mp ha),
        mem_product.mpr ⟨mem_slab.mpr (abs_le.mp hb), mem_univ _⟩⟩
    · intro u _ v _ h
      exact h
  have hJ : (J.card:ℝ) ≤ 2*x+1 := by
    linarith only [(abs_le.mp (slab_error hx hx)).2]
  simp only [card_product, card_univ, ZMod.card] at hcard
  have h := (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) J.card) hJ 2)
  have hc : (V.card:ℝ) ≤ (J.card:ℝ) * ((J.card:ℝ) * 2) := by exact_mod_cast hcard
  calc
    _ ≤ 2*(J.card:ℝ)^2 := hc.trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left h zero_le_two

end Qrt2.Blend

end
end

section

/-! Recentering a signed cell of the primary unit pool. -/
namespace Qrt2.Fock
open Finset Filter Fejer Rank
open Real (log)
open scoped Classical BigOperators
noncomputable section

variable {t η θ : ℝ}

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
      ∀ q : ℕ, Word.scaleGood t q → log T ≤ (q:ℝ) → (q:ℝ) ≤ 20 * log T →
      ∀ S ⊆ primary t η T, S.Nonempty → (∀ u, Fejer.flip * u ∈ S ↔ u ∈ S) →
      (∀ u ∈ S, ∀ v ∈ S, ∀ i, |logPlace t u i - logPlace t v i| ≤ (θ/8) * logSize T) →
      ∀ b : ℝ, b * (logSize T)^2 ≤ (S.card:ℝ) →
      ∃ γ U, Piece t (16*b) C η θ z T q γ U ∧ Piece.shift γ U = S.image unitVec := by
  obtain ⟨B,hB,hsource⟩ := source_size r
  let C := B + 2*(2*B+1)^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [Blend.log_lim.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2,
    r.primary_physical hη, r.primary_short hη z, short_from_logs r hθ z]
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
    rw [log_recenter r]
    exact (hd _ hv _ hc i).trans_eq (by unfold logSize; ring)
  have hlogs (i : Fin 2) (x : Triple) (hx : x ∈ U) : |Word.logAt t i x| ≤ θ/2 * log T := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    fin_cases i
    · exact hsour u hu 0
    · exact hsour u hu 1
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
    exact (show 16*b*(log T)^2 = b*(logSize T)^2 by unfold logSize; ring).trans_le hsize
  · rw [show U.card = V.card from card_image_of_injective _ unitVec_inj]
    have h := Blend.card_exponents (mul_nonneg hB.le hlog') hcoords
    have hh : 2*(B*log T)+1 ≤ (2*B+1)*log T := by nlinarith only [hlog]
    refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
      zero_le_two).trans ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (sq_nonneg _)
  · refine ⟨r.cubic,Subtype.val_injective,fun u => hunit u u.property,?_⟩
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
end Qrt2.Fock

end
section

/-!
Exact disintegration of the finite signed unit pool into its cells.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Blend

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

def Blocks (t b C η θ D : ℝ) (z : Triple) :=
  ∃ᶠ T : ℕ in atTop, ∃ I, Distribution t b C η θ D z T I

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

end Qrt2.Blend

end
end

section

/-!
A simultaneous decomposition into small blocks along unbounded integer scales.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.Blend

open Fejer Supply Edge

theorem blocks_exist {t η θ : ℝ} (r : Root t) (hη : regular η) (hθ : 0 < θ)
    (_hsep : θ ≤ η/10) (hsmall : θ ≤ 1/10000000) (z : Triple) :
    ∃ b C D : ℝ, 0 < b ∧ 0 < C ∧ 0 < D ∧ Blocks t b C η θ D z := by
  obtain ⟨C,hC,hp⟩ := Fock.pieces r hη hθ hsmall z
  obtain ⟨b,D,hb,hD,hcells⟩ := r.primary_cells hη (θ/8) (by positivity)
  refine ⟨16*b,C,D,by positivity,hC,hD,?_⟩
  refine ((Fock.scales r).and_eventually (hp.and (hcells.and (eventually_ge_atTop 2)))).mono ?_
  rintro T ⟨⟨q,hq,hl,hu⟩,hP,⟨I,hi,hi',hI,hcell⟩,hT⟩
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

end Qrt2.Blend

end
end
