import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.WaveCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.OrderTails
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.WindowStatistics

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from BoxControl and WindowStatistics in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
A normalized signed piece of the unit pool valid for both low and middle estimates.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Piece

open Fejer Real

def shift (γ : Triple) (U : Finset Triple) := U.image (fun u => prod γ u)

end NineCM.Piece

namespace NineCM
open Fejer Real

structure Piece (t b C η θ : ℝ) (z : Triple) (T q : ℕ) (γ : Triple)
    (U : Finset Triple) : Prop where
  neg : ∀ u ∈ U, -u ∈ U
  lower : b * (log T)^2 ≤ (U.card:ℝ)
  upper : (U.card:ℝ) ≤ C * (log T)^2
  window : Cubic81.Word.Window t q (fun u : U => u.val.1)
  scale : Cubic81.Word.scaleGood t q
  q_le : (q:ℝ) ≤ 20 * log T
  unit : ∀ u ∈ U, (normForm u).natAbs = 1
  small : ∀ u ∈ U, ‖prod u z‖ ≤ (T:ℝ)^θ
  logs : ∀ i u, u ∈ U → |Cubic81.Word.logAt t i u.1| ≤ θ * log T
  center : (normForm γ).natAbs = 1
  bound : ‖γ‖ ≤ (T:ℝ)^(1-η)
  moved : ∀ u ∈ Piece.shift γ U, ‖prod u z‖ ≤ (T:ℝ)^(1-η)
  source : ∃ V : Finset Expo, U = V.image unitVec ∧
    ∀ v ∈ V, |(v.toAdd.1:ℝ)| ≤ C * log T ∧ |(v.toAdd.2.1:ℝ)| ≤ C * log T

end NineCM

end
end

noncomputable def NineCM.Fejer.fromPair (x y : NineCM.Triple) (h : NineCM.prod x y = NineCM.one) : NineCM.Field.Oˣ :=
  Units.mkOfMulEqOne (NineCM.Field.ofTriple x) (NineCM.Field.ofTriple y) (by
    rw [←NineCM.Field.ofTriple_mul, h, NineCM.Field.ofTriple_one])

variable (Ω : Set NineCM.Triple)

section

/-!
The middle range for a localized unit block, with a fixed upper cutoff.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Supply Edge

def slice (N : ℕ) [NeZero N] (P U : Finset Triple) (z : Triple) (a r : ℝ) : ℝ :=
  𝔼 ξ : Freq N, if a ≤ |symbol z U ξ| ∧ |symbol z U ξ| < r then
    |symbol z U ξ| * ‖wave P ξ‖^2 else 0

def Estimate (b C η θ : ℝ) (z : Triple) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧
  ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ K : ℝ, 0 < K ∧
  ∀ᶠ T : ℕ in atTop, ∀ {t : ℝ} {q : ℕ} {γ : Triple} {U : Finset Triple},
    Piece t b C η θ z T q γ U →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
    slice N (pruned Ω T) (Piece.shift γ U) z ((log (log T))^3 / log T) r ≤ ε * mass T ∧
    tail N (pruned Ω T) (Piece.shift γ U) z r ≤ K * mass T

end NineCM.Mid

end
end

section

/-!
Translations by the central unit on the primal and dual grids.
-/

open Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge

variable {t b C η θ : ℝ} {z γ : Triple} {T q N : ℕ} {U : Finset Triple}

lemma unit_ne (hγ : (normForm γ).natAbs = 1) : γ ≠ 0 := by
  intro he
  rw [he] at hγ
  exact (by simp [normForm] : (normForm 0).natAbs ≠ 1) hγ

lemma left_mul_injective (hγ : (normForm γ).natAbs = 1) :
    Function.Injective (prod γ) := by
  intro x y he
  apply prod_injective (unit_ne hγ)
  change prod x γ = prod y γ
  rw [prod_comm x,prod_comm y,he]

lemma shift_card (hγ : (normForm γ).natAbs = 1) (U : Finset Triple) :
    (Piece.shift γ U).card = U.card := card_image_of_injective _ (left_mul_injective hγ)

lemma shift_sym (γ : Triple) (hs : Symmetric U) : Symmetric (Piece.shift γ U) := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  refine mem_image.mpr ⟨-x,hs x hx,?_⟩
  rw [prod_comm,prod_negative,prod_comm]

lemma log_size_late (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ {t C θ : ℝ} {z γ : Triple} {q : ℕ} {U : Finset Triple},
      Piece t b C η θ z T q γ U →
      log T ≤ ((Piece.shift γ U).card:ℝ) ∧
      (∀ u : Piece.shift γ U, ‖moveBy z (Piece.shift γ U) u‖ ≤ T / log T) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp := ((isLittleO_log_rpow_atTop hη).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).def (by norm_num : (0:ℝ)<1)
  filter_upwards [ht.eventually (eventually_ge_atTop (1/b)),hp,eventually_gt_atTop 0]
    with T hl hs hT t C θ z γ q U h
  change 1/b ≤ log T at hl
  change ‖log T‖ ≤ 1*‖(T:ℝ)^η‖ at hs
  have hl' : 0 < log T := lt_of_lt_of_le (by positivity) hl
  rw [Real.norm_of_nonneg hl'.le,Real.norm_of_nonneg (by positivity),one_mul] at hs
  constructor
  · rw [shift_card h.center]
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hl) hl'.le
    exact le_trans (by nlinarith only [h₁] : log T ≤ b*(log T)^2) h.lower
  intro u
  refine (h.moved _ u.property).trans ?_
  rw [le_div_iff₀ hl']
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  rw [← rpow_add (by positivity : 0 < (T:ℝ)),sub_add_cancel,rpow_one]

variable [NeZero N]

def pull (ρ : Grid N ≃+ Grid N) : Freq N ≃+ Freq N where
  toFun ξ := ξ.compAddMonoidHom ρ.toAddMonoidHom
  invFun ξ := ξ.compAddMonoidHom ρ.symm.toAddMonoidHom
  left_inv ξ := by
    ext x
    change ξ (ρ (ρ.symm x)) = _
    rw [ρ.apply_symm_apply]
  right_inv ξ := by
    ext x
    change ξ (ρ.symm (ρ x)) = _
    rw [ρ.symm_apply_apply]
  map_add' ξ ψ := by ext x; rfl

lemma pull_symbol (hγ : (normForm γ).natAbs = 1) (U : Finset Triple)
    (z : Triple) (ξ : Freq N) :
    symbol z U (pull (Residue.unitAction N hγ) ξ) = symbol z (Piece.shift γ U) ξ := by
  rw [symbol,symbol,Piece.shift,expect_eq_sum_div_card,expect_eq_sum_div_card,
    sum_image (left_mul_injective hγ).injOn,card_image_of_injective _ (left_mul_injective hγ)]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  change (ξ (Residue.unitAction N hγ (reduce N (prod u z)))).re = _
  rw [Residue.unitAction_reduce,prod_assoc]

lemma pull_sub (hγ : (normForm γ).natAbs = 1) (U : Finset Triple)
    (z : Triple) (ξ ψ : Freq N) :
    symbol z U (pull (Residue.unitAction N hγ) ξ - pull (Residue.unitAction N hγ) ψ) =
      symbol z (Piece.shift γ U) (ξ-ψ) := by
  rw [← map_sub,pull_symbol]

lemma unit_inverse (hγ : (normForm γ).natAbs = 1) (x : Triple) :
    ∃ y : Triple, prod γ y = x := by
  obtain ⟨δ,hδ,_⟩ := inverse_exists hγ
  refine ⟨prod δ x,?_⟩
  rw [← prod_assoc,prod_comm γ,hδ]
  exact ofTriple_inj (by rw [ofTriple_mul,ofTriple_one,one_mul])

lemma shift_avoid (hn : T.factorial ∣ N) (hγ : (normForm γ).natAbs = 1)
    {P : Label} (hp : Prime P) (ht : P.absNorm ≤ T)
    (x : Triple) (hx : x ∈ pruned Ω T) :
    gridMap N P ((Residue.unitAction N hγ).symm (reduce N x)) ≠ 0 := by
  obtain ⟨y,rfl⟩ := unit_inverse hγ x
  rw [← Residue.unitAction_reduce N hγ,AddEquiv.symm_apply_apply,gridMap_small hn hp ht]
  obtain ⟨_,hg,hh⟩ := pruned_mem hx
  intro he
  apply localMap_ne hp _ hg (ht.trans_lt ((Nat.le_self_pow (by decide : 4 ≠ 0) T).trans_lt hh))
  rw [localMap_zero hp,ofTriple_mul]
  exact P.mul_mem_left _ ((localMap_zero hp y).mp he)

end NineCM.Mid

end
end

section

/-!
Individual residue counts for the translated patch. Exceptional ideals have
uniformly bounded reciprocal mass, including those dividing the fixed target.
-/

open Finset Real Filter
open Seven (oneDegreePrimes mem_oneDegreePrimes prime_of_prime_norm)
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Mid
open NineCM.Field Supply Edge Fejer Orders

variable {t b C η θ : ℝ} {z γ : Triple} {T q : ℕ} {U : Finset Triple}

def rejected (z : Triple) (T : ℕ) :=
  primeDivisors (ofTriple z) ∪ ((oneDegreePrimes K (log T)).filter fun P =>
    (orderOf (residueUnit P turn):ℝ) ≤ (P.absNorm:ℝ)^(1/4:ℝ))

lemma rejected_bound (z : Triple) : ∃ B : ℝ, ∀ T, stepMass (rejected z T) ≤ B := by
  let γ : ℝ := 1/4
  let C₀ := 18 * (2:ℝ)^(2*γ) * (1:ℝ)^(-(1-2*γ)) / (1-(2:ℝ)^(-(1-2*γ)))
  refine ⟨stepMass (primeDivisors (ofTriple z)) + C₀, fun T => ?_⟩
  let s := (oneDegreePrimes K (log T)).filter fun P =>
    (orderOf (residueUnit P turn):ℝ) ≤ (P.absNorm:ℝ)^γ
  have hp (P : Label) (hP : P ∈ s) := prime_of_prime_norm K
    ((mem_oneDegreePrimes K).mp (mem_filter.mp hP).1).1
  refine (Sieve.inv_union_le (primeDivisors (ofTriple z)) s).trans (add_le_add le_rfl ?_)
  exact smallOrder_tail (s:=s) (fun P hP =>
    ⟨Ideal.isPrime_of_prime (hp P hP),(hp P hP).ne_zero⟩)
    zero_lt_one (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    (fun P hP => Sieve.norm_one (hp P hP)) (fun _ hP => (mem_filter.mp hP).2)

lemma spread_bound {d L X P M R : ℝ} (hb : 0 < b) (hl : 1 ≤ L) (hd : 1 ≤ d)
    (hp : 0 < P) (hR : P ≤ R) (hm : 0 ≤ M) (hM : M+1 ≤ d*L)
    (hx : b*L^2 ≤ X) :
    2 * (M+1) * (1+M/R) ≤ 2*d^2/b * (P⁻¹ + 1/L) * X := by
  have hr := hp.trans_le hR
  have hd' : 0 < d := by linarith
  have hl' : 0 < L := by linarith
  calc
    _ ≤ 2 * (d*L) * (d+d*L/P) := by
      gcongr
      linarith
    _ = 2*d^2/b * (P⁻¹ + 1/L) * (b*L^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

lemma absolute_interval {x : ℤ} {X : ℝ} (h : |(x:ℝ)| ≤ X) :
    - (⌈X⌉₊:ℤ) ≤ x ∧ x ≤ -(⌈X⌉₊:ℤ) + ((2*⌈X⌉₊:ℕ):ℤ) := by
  have he := abs_le.mp (h.trans (Nat.le_ceil X))
  have h₁ : -(⌈X⌉₊:ℤ) ≤ x := by exact_mod_cast he.1
  have h₂ : x ≤ (⌈X⌉₊:ℤ) := by exact_mod_cast he.2
  omega

lemma shape_fibre_le (h : Piece t b C η θ z T q γ U) {P : Label}
    (hp : Prime P) (hz : ofTriple z ∉ P) (r : O ⧸ P) :
    (((shape z (Piece.shift γ U)).filter fun x =>
      Ideal.Quotient.mk P (ofTriple x) = r).card:ℝ) ≤
      2 * (((2*⌈C*log T⌉₊:ℕ):ℝ)+1) * (1+((2*⌈C*log T⌉₊:ℕ):ℝ) /
        (orderOf (residueUnit P turn):ℝ)) := by
  obtain ⟨V,hV,hbox⟩ := h.source
  obtain ⟨δ,hδ,_⟩ := inverse_exists h.center
  let g := fromPair γ δ ((prod_comm _ _).trans hδ)
  have hc := unit_fiber_card_le V (2*⌈C*log T⌉₊) (-(⌈C*log T⌉₊:ℤ)) (-(⌈C*log T⌉₊:ℤ))
    (fun u hu => ⟨absolute_interval (hbox u hu).1,absolute_interval (hbox u hu).2⟩)
    P (Ideal.isPrime_of_prime hp) hp.ne_zero (ofTriple z) hz g r
  let f := fun u => prod (prod γ (unitVec u)) z
  let V' := V.filter fun u =>
    Ideal.Quotient.mk P (ofTriple z * (g:O) * (unitMap u:O)) = r
  refine le_trans (b:=((V'.image f).card:ℝ)) ?_ ((Nat.cast_le.mpr card_image_le).trans hc)
  refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  rw [hV] at hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  refine mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,?_⟩,rfl⟩
  rw [ofTriple_mul,ofTriple_mul,unitVec_eval] at hx'
  change Ideal.Quotient.mk P (ofTriple z * ofTriple γ * (unitMap u:O)) = r
  rwa [mul_assoc,mul_comm (ofTriple z)]

theorem piece_dispersion (hb : 0 < b) (hc : 0 < C) (hz : z ≠ 0)
    (hl : 1 ≤ log T) (hT : 0 < (T:ℝ)) (h : Piece t b C η θ z T q γ U) :
    Dispersion T (2*(2*C+3)^2/b) (rejected z T) (shape z (Piece.shift γ U)) := by
  intro P he hn ht r
  have hp := prime_of_prime_norm K hn
  have hz' : ofTriple z ≠ 0 := fun hx => hz (ofTriple_inj (by rw [hx,map_zero]))
  have hf : ofTriple z ∉ P := fun hx => he (mem_union_left _
    ((mem_primeDivisors hz').mpr ⟨Ideal.isPrime_of_prime hp,hx⟩))
  have ho : (P.absNorm:ℝ)^(1/4:ℝ) ≤ (orderOf (residueUnit P turn):ℝ) := by
    by_contra! hu
    exact he (mem_union_right _ (mem_filter.mpr ⟨(mem_oneDegreePrimes K).mpr
      ⟨hn,by rw [exp_log hT];exact_mod_cast ht⟩,hu.le⟩))
  rw [rpow_neg (by positivity : 0 ≤ (P.absNorm:ℝ))]
  refine (shape_fibre_le h hp hf r).trans
    (spread_bound hb hl (by linarith) (rpow_pos_of_pos (Sieve.norm_pos hp) _)
      ho (by positivity) ?_ ?_)
  · push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ C*log T by positivity),hl]
  rw [shape_card hz,shift_card h.center]
  exact h.lower



theorem pre_piece_late (hb : 0 < b) (hc : 0 < C) (hη : 0 < η) (hz : z ≠ 0)
    {Z : ℝ} (hZ : 0 < Z) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ T : ℕ in atTop,
      ∀ {t θ : ℝ} {q : ℕ} {γ : Triple} {U : Finset Triple}, Piece t b C η θ z T q γ U →
      ∀ {N : ℕ} [NeZero N], 6*T < N → T.factorial ∣ N →
      ∀ a : ℝ, 1/(log (log T))^400/10 ≤ a → a ≤ 1 →
        WaveWide N (pruned Ω T) (Piece.shift γ U) z a ((log (log T))^2)
          (Z*(log (log T))^2/sqrt a*mass T) →
        a * tail N (pruned Ω T) (Piece.shift γ U) z a ≤
          X * mass T * Seven.Aux.fourthRoot a := by
  obtain ⟨B,hB⟩ := rejected_bound z
  obtain ⟨X,hX,h⟩ := pre_wave_late Ω B (by positivity : 0 < 2*(2*C+3)^2/b) hZ
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨X,hX,?_⟩
  filter_upwards [h,log_size_late hb hη,ht.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with T hT hs hl hp t θ q γ U hU N inst hN hn
  obtain ⟨hu,hu'⟩ := hs hU
  exact hT _ (hB T) hN hn _ hu (shift_sym γ hU.neg) z hz hu'
    (piece_dispersion hb hc hz hl (by positivity) hU)

end NineCM.Mid

end
end
