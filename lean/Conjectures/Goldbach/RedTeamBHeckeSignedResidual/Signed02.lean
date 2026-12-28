import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Signed01
-- SPDX-License-Identifier: Apache-2.0

@[local simp] private theorem modulusCastSigned02 (n : ℕ) : (n : ZMod n) = 0 := ZMod.natCast_self n

/- Source module RedTeamBHeckeSignedResidual.Eight. -/
namespace SignedDelta
/-!
Only the first eight *fixed* Chebyshev moments on short moduli enter
this route. The moments can be controlled in mean square over all classes.
-/

namespace HeckeSigned

open Finset Filter GoldbachProjectionBDH

noncomputable section

theorem lowMass_nn (f : ℕ → ℝ) (n T : ℕ) : 0 ≤ lowMass f n T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem lowMass_add (f g : ℕ → ℝ) (n T : ℕ) :
    lowMass (fun k => f k + g k) n T ≤ 2 * (lowMass f n T + lowMass g n T) := by
  unfold lowMass classEnergy
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [sum_add_distrib]
  linarith only [sq_nonneg ((∑ k ∈ F n d r, f k) - ∑ k ∈ F n d r, g k)]

theorem lowMass_scale (c : ℝ) (f : ℕ → ℝ) (n T : ℕ) :
    lowMass (fun k => c * f k) n T = c^2 * lowMass f n T := by
  unfold lowMass classEnergy
  simp_rw [← mul_sum,mul_pow,← mul_sum]

theorem MeanAP.add {f g : ℕ → ℝ} (hf : MeanAP f) (hg : MeanAP g) :
    MeanAP (fun k => f k + g k) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨2*(C+D),by positivity,?_⟩
  filter_upwards [hf,hg] with n hf' hg' he
  exact (lowMass_add _ _ _ _).trans ((mul_le_mul_of_nonneg_left (add_le_add (hf' he) (hg' he))
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring)))

theorem MeanAP.scale (c : ℝ) {f : ℕ → ℝ} (hf : MeanAP f) :
    MeanAP (fun k => c * f k) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨(c^2+1)*C,by positivity,?_⟩
  filter_upwards [hf] with n hn he
  rw [lowMass_scale]
  exact (mul_le_mul (show c^2 ≤ c^2+1 by linarith) (hn he) (lowMass_nn _ _ _)
    (by positivity)).trans (le_of_eq (by ring))

theorem MeanAP.zero : MeanAP (fun _ => 0) := by
  refine ⟨1,zero_lt_one,Eventually.of_forall fun n _ => ?_⟩
  simp only [lowMass,classEnergy,sum_const_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow]
  positivity

theorem MeanAP.sum (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (h : ∀ j ∈ S, MeanAP (f j)) :
    MeanAP (fun k => ∑ j ∈ S, f j k) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using MeanAP.zero
  | @insert i S hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

def firstEight : Prop := ∀ j : ℕ, 1 ≤ j → j ≤ 8 → MeanAP (heckeWt j)
def firstEightUniform : Prop := ∀ j : ℕ, 1 ≤ j → j ≤ 8 → SmallAP (heckeWt j)

theorem firstEightUniform.toMean (h : firstEightUniform) : firstEight :=
  fun j hj hj' => (h j hj hj').meanAP

theorem firstEight.fluct_mean (h : firstEight) (s : Bool) : MeanAP (fluct s) := by
  rw [show fluct s = fun p => ∑ j ∈ range 9, coeff j * sign s ^ j * heckeWt j p from
    funext (fluct_decomposition s)]
  refine MeanAP.sum _ (fun j p => coeff j * sign s ^ j * heckeWt j p) ?_
  intro j hj
  rw [mem_range] at hj
  rcases j.eq_zero_or_pos with h0|h1
  · subst j
    simp only [coeff,zero_mul]
    exact MeanAP.zero
  exact (h j h1 (by omega)).scale _

theorem firstEight.rates (h : firstEight) (s : Bool) : Rate (fluct s) :=
  rate_of_mean (h.fluct_mean s) (fluct_l2 s)

open scoped Classical in
theorem firstEight.positive (h : firstEight) :
    ∀ᶠ n : ℕ in atTop, Even n →
    (((block n).filter (fun q => ¬ goodAt n q)).card:ℝ) ≤
      (base n:ℝ) / Real.log (Real.log n) :=
  eventual_lower h.rates

end

end HeckeSigned
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Index. -/
namespace SignedDelta
/-! Index all primitive twists up to a level. A character at any
intermediate level maps injectively to its primitive representative. -/

namespace HeckeSigned.Small

open Finset DirichletCharacter
open scoped Classical ComplexConjugate

noncomputable section

abbrev Core (d : ℕ) := {χ : DirichletCharacter ℂ d // χ.IsPrimitive}
abbrev Idx (T : ℕ) := (j : Fin T) × Core (j.val+1)

theorem card_level (d : ℕ) [NeZero d] :
    Fintype.card (DirichletCharacter ℂ d) = d.totient := by
  rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]

theorem card_core (d : ℕ) [NeZero d] : Fintype.card (Core d) ≤ d :=
  (Fintype.card_subtype_le _).trans ((card_level d).le.trans (Nat.totient_le d))

theorem card_idx (T : ℕ) : Fintype.card (Idx T) ≤ T^2 := by
  rw [Fintype.card_sigma]
  apply le_trans (b := ∑ _j : Fin T, T)
  · exact sum_le_sum fun j _ => (card_core _).trans j.isLt
  simp [sq]

variable {T d : ℕ}

def lev (i : Idx T) := i.1.val+1
def rep (i : Idx T) : DirichletCharacter ℂ (lev i) := i.2.val
theorem lev_pos (i : Idx T) : 0 < lev i := Nat.succ_pos _
theorem lev_le (i : Idx T) : lev i ≤ T := i.1.isLt
theorem rep_cond (i : Idx T) : (rep i).conductor = lev i := i.2.property

theorem lift_injective [NeZero d] {i j : Idx T} (hi : lev i ∣ d) (hj : lev j ∣ d)
    (h : changeLevel hi (rep i) = changeLevel hj (rep j)) : i = j := by
  have he := congrArg conductor h
  rw [conductor_changeLevel,conductor_changeLevel,rep_cond,rep_cond] at he
  rcases i with ⟨a,χ⟩
  rcases j with ⟨b,ψ⟩
  have heq : a = b := Fin.ext (Nat.succ.inj he)
  subst b
  have hc := changeLevel_injective hi h
  exact congrArg (Sigma.mk a) (Subtype.ext hc)

variable [NeZero d]

def index (h : d ≤ T) (χ : DirichletCharacter ℂ d) : Idx T :=
  let a : Fin T := ⟨χ.conductor - 1,by
    have := χ.conductor_ne_zero
    have := (Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level).trans h
    omega⟩
  have ha : χ.conductor = a.val+1 :=
    (Nat.sub_add_cancel (Nat.pos_of_ne_zero χ.conductor_ne_zero)).symm
  ⟨a,ha ▸ (⟨χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive⟩ : Core χ.conductor)⟩

theorem index_lev (h : d ≤ T) (χ : DirichletCharacter ℂ d) :
    lev (index h χ) = χ.conductor := Nat.sub_add_cancel (Nat.pos_of_ne_zero χ.conductor_ne_zero)

theorem index_dvd (h : d ≤ T) (χ : DirichletCharacter ℂ d) :
    lev (index h χ) ∣ d := (index_lev h χ).symm ▸ χ.conductor_dvd_level

theorem index_lift (h : d ≤ T) (χ : DirichletCharacter ℂ d) :
    changeLevel (index_dvd h χ) (rep (index h χ)) = χ := by
  have aux {a b : ℕ} (ha : a ∣ d) (hb : b ∣ d) (e : a = b) (c : Core a) :
      changeLevel hb ((e ▸ c : Core b).val) = changeLevel ha c.val := by
    subst b
    rfl
  exact (aux χ.conductor_dvd_level (index_dvd h χ) (index_lev h χ).symm
    ⟨χ.primitiveCharacter,χ.primitiveCharacter_isPrimitive⟩).trans χ.changeLevel_primitiveCharacter

theorem index_injective (h : d ≤ T) : Function.Injective (index h) := by
  intro χ ψ he
  have aux {i j : Idx T} (hi : lev i ∣ d) (hj : lev j ∣ d) (e : i = j) :
      changeLevel hi (rep i) = changeLevel hj (rep j) := by subst j; rfl
  exact (index_lift h χ).symm.trans ((aux _ _ he).trans (index_lift h ψ))

theorem rep_apply (h : d ≤ T) (χ : DirichletCharacter ℂ d) (p : ℕ)
    (hp : p.Coprime d) :
    rep (index h χ) (p:ZMod (lev (index h χ))) = χ (p:ZMod d) := by
  have he := changeLevel_eq_cast_of_dvd' (rep (index h χ)) (index_dvd h χ) hp.isCoprime
  simpa only [Int.cast_natCast,index_lift] using he.symm

end

end HeckeSigned.Small
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.CharacterMass. -/
namespace SignedDelta
namespace HeckeSigned.Small

open Finset DirichletCharacter GoldbachProjectionBDH
open scoped Classical ComplexConjugate

noncomputable section

variable {d T : ℕ}

def tw (n : ℕ) (f : ℕ → ℝ) (χ : DirichletCharacter ℂ d) :=
  ∑ k ∈ range (n+1), χ (k:ZMod d) * (f k:ℂ)

theorem conjugate [NeZero d] (χ : DirichletCharacter ℂ d) (a : ZMod d) :
    conj (χ a) = χ⁻¹ a := by
  rw [← MulChar.star_eq_inv]
  rfl

theorem conjugate_unit [NeZero d] (χ : DirichletCharacter ℂ d) {a : ZMod d}
    (ha : IsUnit a) : conj (χ a) = χ a⁻¹ := by
  rw [conjugate,MulChar.inv_apply]
  congr 1
  exact (ZMod.inv_eq_of_mul_eq_one d _ _ (Ring.mul_inverse_cancel _ ha)).symm

theorem expand_one [NeZero d] (n : ℕ) (f : ℕ → ℝ) (k : ℕ) (hk : k.Coprime d) :
    (∑ χ : DirichletCharacter ℂ d, conj (χ (k:ZMod d))*tw n f χ) =
      (d.totient:ℂ) * (∑ i ∈ F n d (k % d), (f i:ℂ)) := by
  have hu := (ZMod.isUnit_iff_coprime k d).mpr hk
  have he (i : ℕ) : (k:ZMod d) = (i:ZMod d) ↔ i % d = k % d := by
    rw [ZMod.natCast_eq_natCast_iff',eq_comm (a := i % d)]
  simp_rw [conjugate_unit _ hu,tw,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,sum_char_inv_mul_char_eq ℂ hu,he]
  rw [F,sum_filter]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem parseval_tw [NeZero d] (n : ℕ) (f : ℕ → ℝ) (h : ∀ i, f i ≠ 0 → i.Coprime d) :
    (∑ χ : DirichletCharacter ℂ d, ‖tw n f χ‖^2) = (d.totient:ℝ) * classEnergy f n d := by
  have hp := NeZero.pos d
  apply Complex.ofReal_injective
  push_cast
  have hs (χ : DirichletCharacter ℂ d) :
      (‖tw n f χ‖:ℂ)^2 =
        ∑ i ∈ range (n+1), (f i:ℂ) * (conj (χ (i:ZMod d)) * tw n f χ) := by
    rw [← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,mul_comm]
    conv_lhs => lhs; unfold tw
    rw [map_sum,sum_mul]
    exact sum_congr rfl fun i _ => by rw [map_mul,Complex.conj_ofReal]; ring
  simp_rw [hs]
  rw [sum_comm,← sum_fiberwise_of_maps_to (t := range d)
    (fun i (_ : i ∈ range (n+1)) => mem_range.mpr (Nat.mod_lt i hp))]
  unfold classEnergy
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [sq,← mul_assoc,mul_comm (d.totient:ℂ),sum_mul,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum]
  by_cases h0 : f i = 0
  · simp [h0]
  rw [expand_one n f i (h i h0),(mem_filter.mp hi).2,mul_assoc]

theorem group_tw [NeZero d] (n : ℕ) (f : ℕ → ℝ) (h : ∀ i, f i ≠ 0 → i.Coprime d)
    (hd : d ≤ T) :
    classEnergy f n d ≤
      ∑ j : Idx T, if lev j ∣ d then ‖tw n f (rep j)‖^2 / (d.totient:ℝ) else 0 := by
  have hp : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [← mul_le_mul_iff_right₀ hp,← parseval_tw n f h,mul_sum]
  refine sum_le_sum_of_injOn (index hd) (index_injective hd).injOn (subset_univ _) ?_ ?_
  · intro χ _
    have he : tw n f (rep (index hd χ)) = tw n f χ := by
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : f k = 0
      · simp [hk]
      rw [rep_apply hd χ k (h k hk)]
    rw [ite_eq_left (index_dvd hd χ),he,mul_div_cancel₀ _ hp.ne']
  intro j _ _
  split <;> positivity

end

end HeckeSigned.Small
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.TotientCost. -/
namespace SignedDelta
/-! Bound the aggregated weight of a fixed primitive conductor. -/

namespace HeckeSigned.Small

open Finset

noncomputable section

def H (T : ℕ) := 1 + Real.log T

theorem H_pos (T : ℕ) : 0 < H T := by
  unfold H
  linarith [Real.log_natCast_nonneg T]

theorem harmonic_bound (T : ℕ) : ∑ i ∈ Icc 1 T, (i:ℝ)⁻¹ ≤ H T := by
  simpa only [H,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_le_one_add_log T

theorem prime_product_le {d T : ℕ} (hd : 0 < d) (ht : d ≤ T) :
    ∏ p ∈ d.primeFactors, (1 + (p:ℝ)⁻¹) ≤ H T := by
  let k (s : Finset ℕ) := ∏ p ∈ s, p
  have hfac (s) (hs : s ∈ d.primeFactors.powerset) : (k s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  rw [prod_one_add]
  refine le_trans ?_ (harmonic_bound T)
  apply sum_le_sum_of_injOn k
  · intro s hs t ht' he
    exact (hfac s hs).symm.trans ((congrArg Nat.primeFactors he).trans (hfac t ht'))
  · intro m hm
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    have hpos : 0 < k s := prod_pos fun p hp =>
      Nat.pos_of_mem_primeFactors (mem_powerset.mp hs hp)
    have hdiv : k s ∣ d := (prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) (mem_powerset.mp hs)).trans
      (Nat.prod_primeFactors_dvd _)
    exact mem_Icc.mpr ⟨hpos,(Nat.le_of_dvd hd hdiv).trans ht⟩
  · intro s _
    simp only [k,Nat.cast_prod,prod_inv_distrib,le_refl]
  exact fun _ _ _ => by positivity

theorem totient_lower {d T : ℕ} (hd : 0 < d) (ht : d ≤ T) :
    (d:ℝ) ≤ d.totient * H T ^ 2 := by
  have he : (d.totient:ℝ) = d * ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have hh := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at hh
    exact hh
  have hle : (1:ℝ) ≤ (∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹)) *
      (∏ p ∈ d.primeFactors, (1 + (p:ℝ)⁻¹))^2 := by
    rw [← prod_pow,← prod_mul_distrib]
    apply one_le_prod₀
    intro p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (0:ℝ) < p := by linarith
    field_simp
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  have hb := prime_product_le hd ht
  have hl : (d:ℝ) ≤ d.totient * (∏ p ∈ d.primeFactors, (1 + (p:ℝ)⁻¹))^2 := by
    rw [he,mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hle
  exact hl.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (prod_nonneg fun p _ => by positivity) hb 2) (Nat.cast_nonneg _))

theorem many_levels (T c : ℕ) (hc : 0 < c) (r : ℝ) (hr : 0 ≤ r) :
    (∑ d ∈ Icc 1 T, if c ∣ d then r / (d.totient:ℝ) else 0) ≤ H T ^ 3 * (r / c) := by
  have hH := H_pos T
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hm (d) (hd : d ∈ (Icc 1 T).filter (fun i => c ∣ i)) : 0 < d / c :=
    Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2) hc
  rw [← sum_filter]
  calc
    _ ≤ ∑ m ∈ Icc 1 T, H T ^ 2 * (r / c) * (m:ℝ)⁻¹ := by
      apply sum_le_sum_of_injOn (fun d => d/c)
      · intro i hi j hj he
        change i/c = j/c at he
        rw [← Nat.mul_div_cancel' (mem_filter.mp hi).2,
          ← Nat.mul_div_cancel' (mem_filter.mp hj).2,he]
      · intro m hmem
        obtain ⟨d,hd,rfl⟩ := mem_image.mp hmem
        exact mem_Icc.mpr ⟨hm d hd,(Nat.div_le_self _ _).trans (mem_Icc.mp (mem_filter.mp hd).1).2⟩
      · intro d hd
        obtain ⟨hd,hdv⟩ := mem_filter.mp hd
        obtain ⟨hp,ht⟩ := mem_Icc.mp hd
        have hp' : (0:ℝ) < d := by exact_mod_cast hp
        have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hp
        have he : (c:ℝ)*↑(d/c:ℕ) = d := by exact_mod_cast Nat.mul_div_cancel' hdv
        rw [show H T ^ 2 * (r / c) * (↑(d/c:ℕ):ℝ)⁻¹ = H T ^ 2 * r / d by
          rw [← mul_div_assoc,← div_eq_mul_inv,div_div,he]]
        rw [div_le_div_iff₀ hφ hp']
        nlinarith only [mul_le_mul_of_nonneg_left (totient_lower hp ht) hr]
      exact fun _ _ _ => by positivity
    _ = H T ^ 2 * (r / c) * (∑ m ∈ Icc 1 T, (m:ℝ)⁻¹) := by rw [mul_sum]
    _ ≤ H T ^ 2 * (r / c) * H T :=
      mul_le_mul_of_nonneg_left (harmonic_bound T) (by positivity)
    _ = _ := by ring

end

end HeckeSigned.Small
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.NearOrthogonal. -/
namespace SignedDelta
/-! A weighted Bessel inequality for a finite family with small cross terms. -/

namespace HeckeSigned.Small

open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι κ : Type*} [Fintype ι] {S : Finset κ}

def pairing (S : Finset κ) (w : κ → ℝ) (b : ι → κ → ℂ) (i j : ι) :=
  ∑ k ∈ S, (w k:ℂ) * b i k * conj (b j k)

def lin (b : ι → κ → ℂ) (c : ι → ℂ) (k : κ) :=
  ∑ i, c i * b i k

theorem lin_sq (w : κ → ℝ) (b : ι → κ → ℂ) (c : ι → ℂ) :
    (∑ k ∈ S, w k * ‖lin b c k‖^2 : ℝ) =
      (∑ i, ∑ j, c i * conj (c j) * pairing S w b i j : ℂ).re := by
  have he : ((∑ k ∈ S, w k * ‖lin b c k‖^2:ℝ):ℂ) =
      ∑ i, ∑ j, c i * conj (c j) * pairing S w b i j := by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj,
      lin,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    unfold pairing
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  exact congrArg Complex.re he

theorem row_bound (w : κ → ℝ) (b : ι → κ → ℂ) {C : ℝ}
    (h : ∀ i, ∑ j, ‖pairing S w b i j‖ ≤ C)
    (h' : ∀ j, ∑ i, ‖pairing S w b i j‖ ≤ C)
    (c : ι → ℂ) :
    (∑ k ∈ S, w k * ‖lin b c k‖^2) ≤ C * ∑ i, ‖c i‖^2 := by
  rw [lin_sq]
  have ht (i j : ι) : (c i * conj (c j) * pairing S w b i j).re ≤
      (‖c i‖^2 * ‖pairing S w b i j‖ + ‖c j‖^2 * ‖pairing S w b i j‖)/2 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    linarith only [mul_nonneg (sq_nonneg (‖c i‖-‖c j‖)) (norm_nonneg (pairing S w b i j))]
  have hx :
      ∑ i, ∑ j, ‖c i‖^2 * ‖pairing S w b i j‖ ≤ (∑ i, ‖c i‖^2) * C := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
  have hy :
      ∑ i, ∑ j, ‖c j‖^2 * ‖pairing S w b i j‖ ≤ (∑ i, ‖c i‖^2) * C := by
    rw [sum_comm,sum_mul]
    apply sum_le_sum
    intro j _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h' j) (sq_nonneg _)
  simp only [Complex.re_sum]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ht i j) ?_
  simp only [← sum_div,sum_add_distrib]
  linarith only [hx,hy]

theorem row_pair [DecidableEq ι] (w : κ → ℝ) (b : ι → κ → ℂ) {B E : ℝ}
    (hE : 0 ≤ E)
    (h : ∀ i, ‖pairing S w b i i‖ ≤ B)
    (h' : ∀ i j, i ≠ j → ‖pairing S w b i j‖ ≤ E) (i : ι) :
    (∑ j, ‖pairing S w b i j‖) ≤ B + Fintype.card ι * E ∧
    (∑ j, ‖pairing S w b j i‖) ≤ B + Fintype.card ι * E := by
  have aux (f : ι → ℝ) (hi : f i ≤ B) (hj : ∀ j, i ≠ j → f j ≤ E) :
      ∑ j, f j ≤ B + Fintype.card ι * E := by
    apply le_trans (b := ∑ j, ((if i = j then B else 0) + E))
    · apply sum_le_sum
      intro j _
      split
      next he => subst j; linarith
      next he => rw [zero_add]; exact hj j he
    simp [sum_add_distrib]
  exact ⟨aux _ (h i) (h' i),aux _ (h i) fun j he => h' j i he.symm⟩

theorem weighted_bessel (w f : κ → ℝ) (b : ι → κ → ℂ) {C K : ℝ}
    (hC : 0 < C) (hw : ∀ k ∈ S, 0 ≤ w k) (hf : ∀ k ∈ S, |f k| ≤ K*w k)
    (h : ∀ i, ∑ j, ‖pairing S w b i j‖ ≤ C)
    (h' : ∀ j, ∑ i, ‖pairing S w b i j‖ ≤ C) :
    ∑ i, ‖∑ k ∈ S, b i k * (f k:ℂ)‖^2 ≤ C*K^2 * ∑ k ∈ S, w k := by
  let F (i) := ∑ k ∈ S, b i k * (f k:ℂ)
  let c (i) := conj (F i)
  let A := ∑ i, ‖F i‖^2
  have he : (A:ℂ) = ∑ k ∈ S, (f k:ℂ) * lin b c k := by
    unfold A
    rw [Complex.ofReal_sum]
    simp only [Complex.sq_norm,← Complex.mul_conj,lin,mul_sum]
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun i _ => ?_
    change F i * c i = _
    unfold F
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  have hu : 2*C*A ≤ ∑ k ∈ S, ((C^2*K^2)*w k + w k * ‖lin b c k‖^2) := by
    have hA : A ≤ ∑ k ∈ S, ‖(f k:ℂ) * lin b c k‖ := calc
      _ = (A:ℂ).re := rfl
      _ ≤ ‖(A:ℂ)‖ := Complex.re_le_norm _
      _ ≤ _ := he ▸ norm_sum_le _ _
    refine (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2*C)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have ha := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hf k hk) (norm_nonneg (lin b c k))) hC.le
    linarith only [ha,mul_nonneg (hw k hk) (sq_nonneg (C*K - ‖lin b c k‖))]
  have hb := row_bound w b h h' c
  have hc : ∑ i, ‖c i‖^2 = A := by simp only [c,A,RCLike.norm_conj]
  rw [hc] at hb
  rw [sum_add_distrib,← mul_sum] at hu
  change A ≤ _
  apply le_of_mul_le_mul_left _ hC
  linarith only [hu,hb]

end

end HeckeSigned.Small
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.PrimeBessel. -/
namespace SignedDelta
/-! Primitive character orthogonality in the von Mangoldt measure. -/

namespace HeckeSigned.Small

open Finset Filter DirichletCharacter ArithmeticFunction OAI.LargePrimeGaps GoldbachMajorArc
open scoped Classical ComplexConjugate

noncomputable section

theorem sw_small :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) [NeZero d], (d:ℝ) ≤ (Real.log n)^6 →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖primeCharacterPrefix n χ‖ ≤ (n:ℝ)/(Real.log n)^6 := by
  obtain ⟨M,hM,x₀,_,hs⟩ := siegelWalfisz 7 6 (by norm_num) (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hL := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually_ge_atTop x₀,hL.eventually_ge_atTop (2*M+1),
    GoldbachBDH.logs32,eventually_ge_atTop (1:ℕ)] with n hn hl hg hn1 d inst hd χ hχ
  change 2*M+1 ≤ Real.log n at hl
  have hl' : 1 ≤ Real.log n := by linarith
  have hp : 0 < Real.log n := by linarith
  have hq := NeZero.pos d
  have hcd := Nat.le_of_dvd hq χ.conductor_dvd_level
  have hδ := hs n hn χ.conductor (Nat.pos_of_ne_zero χ.conductor_ne_zero)
    (by simpa only [Real.rpow_ofNat] using (Nat.cast_le.mpr hcd).trans hd)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  have hc := (primeCharacterError_le_primitive n hq χ).trans
    (add_le_add hδ le_rfl)
  conv_lhs at hc => rw [primeCharacterError,ite_eq_right hχ,sub_zero]
  rw [Nat.floor_natCast,Real.rpow_neg hp.le] at hc
  norm_num [Real.rpow_ofNat] at hc
  refine hc.trans ?_
  have h6 : (Real.log n)^6 ≤ (Real.log n)^32 := pow_le_pow_right₀ hl' (by decide)
  have hd' : (d:ℝ) ≤ n := by linarith only [h6,hg,hd,Nat.cast_nonneg (α:=ℝ) n]
  have hlog := Real.log_le_log (by exact_mod_cast hq : (0:ℝ) < d) hd'
  have ha : (Nat.log 2 n:ℝ) * Real.log d ≤ 2 * (Real.log n)^2 := by
    rw [sq,← mul_assoc]
    exact mul_le_mul (log₂_upper hn1) hlog (Real.log_natCast_nonneg _) (by positivity)
  apply le_trans (add_le_add le_rfl ha)
  have h8 : 4 * (Real.log n)^8 ≤ (n:ℝ) := by
    linarith only [hg,pow_le_pow_right₀ hl' (by decide : 8 ≤ 32),Nat.cast_nonneg (α:=ℝ) n]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left h8 hp.le,Nat.cast_nonneg (α:=ℝ) n]

theorem mangoldt_mass (n : ℕ) :
    ∑ k ∈ range (n+1), vonMangoldt k ≤ 8 * (n:ℝ) := by
  have hψ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) n)
  rw [Chebyshev.psi,Nat.floor_natCast] at hψ
  have he : range (n+1) = insert 0 (Ioc 0 n) := by ext; simp
  rw [he,sum_insert (by simp),show vonMangoldt 0 = 0 by simp,zero_add]
  exact hψ.trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) (Nat.cast_nonneg _))

variable {T : ℕ}

def value (i : Idx T) (k : ℕ) := rep i (k:ZMod (lev i))

theorem main_pair (n : ℕ) (i : Idx T) :
    ‖pairing (range (n+1)) vonMangoldt value i i‖ ≤ 8 * (n:ℝ) := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mangoldt_mass n))
  refine sum_le_sum fun k _ => ?_
  have hv : ‖value i k‖ ≤ 1 := (rep i).norm_le_one _
  rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg]
  exact (mul_le_of_le_one_right (by positivity) hv).trans
    (mul_le_of_le_one_right vonMangoldt_nonneg hv)

theorem mixed_pair (n : ℕ) (i j : Idx T) :
    pairing (range (n+1)) vonMangoldt value i j =
      primeCharacterPrefix n (productCharacter (rep i) (rep j)⁻¹) := by
  have : NeZero (lev j) := ⟨(lev_pos j).ne'⟩
  have he : range (n+1) = insert 0 (Ioc 0 n) := by ext; simp
  rw [primeCharacterPrefix,Nat.floor_natCast,pairing,he,sum_insert (by simp),show vonMangoldt 0 = 0 by simp,
    Complex.ofReal_zero,zero_mul,zero_mul,zero_add]
  refine sum_congr rfl fun k _ => ?_
  rw [productCharacter_apply,value,value,conjugate]
  ring

theorem mixed_nonprincipal {i j : Idx T} (h : i ≠ j) :
    productCharacter (rep i) (rep j)⁻¹ ≠ 1 := by
  have : NeZero (lev i * lev j) := ⟨(Nat.mul_pos (lev_pos i) (lev_pos j)).ne'⟩
  intro he
  rw [productCharacter,map_inv,mul_inv_eq_one] at he
  exact h (lift_injective _ _ he)

theorem prime_bessel :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, ∀ K : ℝ, (∀ k, |f k| ≤ K * vonMangoldt k) →
      (∑ i : Idx (cutoff n), ‖tw n f (rep i)‖^2) ≤ 72*K^2 * (n:ℝ)^2 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [sw_small,hl.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with n h hl hn f K hf
  change 1 ≤ Real.log n at hl
  have hp : 0 < Real.log n := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (cutoff n:ℝ)^2 ≤ (Real.log n)^6 := by
    rw [show 6 = 3*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (cutoff_le _) _
  let E := (n:ℝ)/(Real.log n)^6
  have hm (i j : Idx (cutoff n)) (he : i ≠ j) :
      ‖pairing (range (n+1)) vonMangoldt value i j‖ ≤ E := by
    have : NeZero (lev i * lev j) := ⟨(Nat.mul_pos (lev_pos i) (lev_pos j)).ne'⟩
    rw [mixed_pair]
    exact h _ (le_trans (by exact_mod_cast (show lev i * lev j ≤ (cutoff n)^2 by
      rw [sq]; exact Nat.mul_le_mul (lev_le i) (lev_le j))) ht) _ (mixed_nonprincipal he)
  have hc : 8*(n:ℝ) + Fintype.card (Idx (cutoff n)) * E ≤ 9*n := by
    have hcard : (Fintype.card (Idx (cutoff n)):ℝ) ≤ (Real.log n)^6 :=
      le_trans (by exact_mod_cast card_idx _) ht
    have hu := mul_le_mul_of_nonneg_right hcard (show 0 ≤ E by unfold E; positivity)
    unfold E at hu
    rw [mul_div_cancel₀ _ (by positivity)] at hu
    linarith
  have hr := row_pair vonMangoldt value (show 0 ≤ E by unfold E; positivity)
    (main_pair n) hm
  have hb := weighted_bessel vonMangoldt f value (show 0 < 9*(n:ℝ) by positivity)
    (fun _ _ => vonMangoldt_nonneg) (fun i _ => hf i) (fun i => (hr i).1.trans hc)
    (fun i => (hr i).2.trans hc)
  exact hb.trans ((mul_le_mul_of_nonneg_left (mangoldt_mass n) (by positivity :
    0 ≤ 9*(n:ℝ)*K^2)).trans_eq (by ring))

end

end HeckeSigned.Small
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.LowConductor. -/
namespace SignedDelta
namespace HeckeSigned.Small

open Finset Filter DirichletCharacter ArithmeticFunction
open scoped Classical

noncomputable section

theorem count_small (T : ℕ) (D : ℝ) (hD : 0 < D) :
    (∑ i : Idx T, if (lev i:ℝ) ≤ D then (lev i:ℝ)⁻¹ else 0) ≤ D := by
  rw [Fintype.sum_sigma]
  apply le_trans (b := ∑ j : Fin T, if j.val < ⌊D⌋₊ then (1:ℝ) else 0)
  · refine sum_le_sum fun j _ => ?_
    have hj : (0:ℝ) < (j.val+1:ℕ) := by positivity
    change (∑ _y : Core (j.val+1), if (↑(j.val+1:ℕ):ℝ) ≤ D then (↑(j.val+1:ℕ):ℝ)⁻¹ else 0) ≤ _
    rw [sum_const,card_univ,nsmul_eq_mul]
    have hh : ((j.val+1:ℕ):ℝ) ≤ D ↔ j.val < ⌊D⌋₊ := (Nat.le_floor_iff hD.le).symm
    simp only [hh]
    split
    · rw [← div_eq_mul_inv,div_le_one hj]
      exact_mod_cast card_core _
    simp
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < ⌊D⌋₊ then (1:ℝ) else 0),← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]
  have hs : (range T).filter (fun j => j < ⌊D⌋₊) ⊆ range ⌊D⌋₊ :=
    fun j hj => mem_range.mpr (mem_filter.mp hj).2
  exact (Nat.cast_le.mpr ((card_le_card hs).trans_eq (card_range _))).trans (Nat.floor_le hD.le)

theorem split_mass {T : ℕ} {D R : ℝ} (hD : 0 < D) (a : Idx T → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∀ i, (lev i:ℝ) ≤ D → a i ≤ (R/D)^2)
    (hb : (∑ i, a i) ≤ 72 * R^2) :
    ∑ i, a i / (lev i:ℝ) ≤ 73 * R^2 / D := by
  calc
    _ ≤ ∑ i, ((if (lev i:ℝ) ≤ D then (lev i:ℝ)⁻¹ else 0) * (R/D)^2 + a i / D) := by
      refine sum_le_sum fun i _ => ?_
      have hp : (0:ℝ) < lev i := by exact_mod_cast lev_pos i
      split
      next h =>
        apply le_add_of_le_of_nonneg _ (div_nonneg (ha i) hD.le)
        rw [mul_comm,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hs i h) hp.le
      next h =>
        rw [zero_mul,zero_add]
        exact div_le_div_of_nonneg_left (ha i) hD (le_of_not_ge h)
    _ ≤ D * (R/D)^2 + 72 * R^2 / D := by
      rw [sum_add_distrib,← sum_mul,← sum_div]
      exact add_le_add (mul_le_mul_of_nonneg_right (count_small T D hD) (sq_nonneg _))
        (div_le_div_of_nonneg_right hb hD.le)
    _ = _ := by field_simp; ring

def twists (n : ℕ) (f : ℕ → ℝ) (D R : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], (d:ℝ) ≤ D → ∀ χ : DirichletCharacter ℂ d,
    χ.IsPrimitive → ‖tw n f χ‖ ≤ R / D

theorem aggregate_low {T n : ℕ} {D R : ℝ} (hD : 0 < D)
    {f : ℕ → ℝ} (h : ∀ d ∈ Icc 1 T, ∀ i, f i ≠ 0 → i.Coprime d)
    (hs : twists n f D R) (hb : ∑ i : Idx T, ‖tw n f (rep i)‖^2 ≤ 72 * R^2) :
    lowMass f n T ≤ H T ^ 3 * (73 * R^2 / D) := by
  have hH := H_pos T
  let a (i : Idx T) := ‖tw n f (rep i)‖^2
  have hsmall (i : Idx T) (hi : (lev i:ℝ) ≤ D) : a i ≤ (R/D)^2 := by
    have : NeZero (lev i) := ⟨(lev_pos i).ne'⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hs _ hi (rep i) i.2.property) 2
  calc
    _ ≤ ∑ d ∈ Icc 1 T, ∑ i : Idx T, if lev i ∣ d then a i / (d.totient:ℝ) else 0 := by
      refine sum_le_sum fun d hd => ?_
      have : NeZero d := ⟨(show 0 < d from (mem_Icc.mp hd).1).ne'⟩
      exact group_tw n f (h d hd) (mem_Icc.mp hd).2
    _ ≤ ∑ i : Idx T, H T ^ 3 * (a i / (lev i:ℝ)) := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => many_levels T (lev i) (lev_pos i) (a i) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (split_mass hD a (fun i => sq_nonneg _) hsmall hb)
        (by positivity)

end

end HeckeSigned.Small
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Discard. -/
namespace SignedDelta
namespace HeckeSigned.Small

open Finset Filter ArithmeticFunction GoldbachProjectionBDH GoldbachMajorArc

noncomputable section

def drop (T : ℕ) (f : ℕ → ℝ) (k : ℕ) := if T < k then f k else 0

theorem prime_le_Λ (k : ℕ) : primeWeight k ≤ vonMangoldt k := by
  rw [primeWeight]
  split
  next h => exact (vonMangoldt_apply_prime h).ge
  exact vonMangoldt_nonneg

variable {K : ℝ} {f : ℕ → ℝ}

theorem cut_weight (T : ℕ) (hK : 0 < K) (hf : ∀ i, |f i| ≤ K * primeWeight i) :
    ∀ i, |drop T f i| ≤ K * vonMangoldt i := by
  intro i
  rw [drop]
  split
  · exact (hf i).trans (mul_le_mul_of_nonneg_left (prime_le_Λ _) hK.le)
  rw [abs_zero]
  exact mul_nonneg hK.le vonMangoldt_nonneg

theorem cut_unit (T : ℕ) (hf : ∀ i, |f i| ≤ K * primeWeight i) :
    ∀ d ∈ Icc 1 T, ∀ i, drop T f i ≠ 0 → i.Coprime d := by
  intro d hd i hi
  obtain ⟨hd,ht⟩ := mem_Icc.mp hd
  obtain ⟨hl,hne⟩ : T < i ∧ f i ≠ 0 := by
    unfold drop at hi
    split at hi
    next h => exact ⟨h,hi⟩
    exact (hi rfl).elim
  have hp : i.Prime := by
    by_contra h
    have h0 := hf i
    rw [primeWeight,ite_eq_right h,mul_zero] at h0
    exact hne (abs_nonpos_iff.mp h0)
  exact hp.coprime_iff_not_dvd.mpr (fun h => (ht.trans_lt hl).not_ge (Nat.le_of_dvd hd h))

theorem drop_total (T : ℕ) (hK : 0 < K) (hf : ∀ i, |f i| ≤ K * primeWeight i)
    (S : Finset ℕ) : (∑ i ∈ S, |f i - drop T f i|) ≤ 8*K*T := by
  have he : (∑ i ∈ S, |f i - drop T f i|) =
      ∑ i ∈ S.filter (fun k => k ≤ T), |f i| := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by unfold drop; split_ifs <;> first | omega | simp
  rw [he]
  calc
    _ ≤ ∑ i ∈ S.filter (fun k => k ≤ T), K * vonMangoldt i :=
      sum_le_sum fun i _ => (hf i).trans (mul_le_mul_of_nonneg_left (prime_le_Λ _) hK.le)
    _ ≤ ∑ i ∈ range (T+1), K * vonMangoldt i :=
      sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2))
        (fun _ _ _ => mul_nonneg hK.le vonMangoldt_nonneg)
    _ ≤ 8*K*T := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (mangoldt_mass T) hK.le).trans_eq (by ring)

theorem drop_tw {n T : ℕ} {D : ℝ} (hD : 0 < D)
    (hK : 0 < K) (hf : ∀ i, |f i| ≤ K * primeWeight i)
    (ht : 8*(T:ℝ)*D ≤ n) (hs : twists n f D (K*n)) :
    twists n (drop T f) D (2*K*n) := by
  intro d inst hd χ hχ
  have hdiff : ‖tw n f χ - tw n (drop T f) χ‖ ≤ 8*K*T := by
    rw [tw,tw,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ (drop_total T hK hf (range (n+1))))
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)
  have ht' : 8*K*T ≤ K*n/D := by
    rw [le_div_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_left ht hK.le]
  rw [show 2*K*n/D = K*n/D + K*n/D by ring]
  have hab := norm_sub_le (tw n f χ) (tw n f χ - tw n (drop T f) χ)
  rw [sub_sub_cancel] at hab
  exact hab.trans (add_le_add (hs d hd χ hχ) (hdiff.trans ht'))

theorem drop_low (n T : ℕ) (hK : 0 < K) (hf : ∀ i, |f i| ≤ K * primeWeight i) :
    lowMass f n T ≤ 2 * lowMass (drop T f) n T + 128*K^2*(T:ℝ)^4 := by
  have hr (S : Finset ℕ) :
      (∑ i ∈ S, f i)^2 ≤ 2*(∑ i ∈ S, drop T f i)^2 + 128*K^2*(T:ℝ)^2 := by
    have hh := (abs_sum_le_sum_abs _ _).trans (drop_total T hK hf S)
    rw [sum_sub_distrib] at hh
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hsq
    linarith only [hsq,sq_nonneg ((∑ i ∈ S, f i) - 2*(∑ i ∈ S, drop T f i))]
  have hd (d : ℕ) (ht : d ≤ T) :
      classEnergy f n d ≤ 2 * classEnergy (drop T f) n d + T*(128*K^2*(T:ℝ)^2) := by
    apply le_trans (sum_le_sum (s := range d) fun r _ => hr (F n d r))
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))
  apply le_trans (sum_le_sum (s := Icc 1 T) fun d h => hd d (mem_Icc.mp h).2)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,show (Icc 1 T).card = T by
    simp [Nat.card_Icc]]
  unfold lowMass
  exact le_of_eq (by ring)

end

end HeckeSigned.Small
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.Tiny. -/
namespace SignedDelta
namespace HeckeSigned.Small

open Finset Filter GoldbachMajorArc GoldbachProjectionBDH

noncomputable section

def L (n : ℕ) := Real.log (Real.log n)
def D (n : ℕ) := (L n)^5

theorem L_top : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem calibrate :
    ∀ᶠ n : ℕ in atTop, 1 ≤ L n ∧ L n ≤ Real.log n ∧ H (cutoff n) ≤ 4*L n ∧
      8*(cutoff n:ℝ)*D n ≤ n ∧ (cutoff n:ℝ)^4 * (L n)^2 ≤ (n:ℝ)^2 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 1,L_top.eventually_ge_atTop 1,GoldbachBDH.logs32,
    eventually_ge_atTop (1:ℕ)] with n hl hL hg hn
  change 1 ≤ Real.log n at hl
  have hp : 0 < Real.log n := by linarith
  have hL' : 0 < L n := by linarith
  have hr : L n ≤ Real.log n := by unfold L; linarith [Real.log_le_sub_one_of_pos hp]
  have hc := cutoff_le n
  refine ⟨hL,hr,?_,?_,?_⟩
  · have hpos : (0:ℝ) < cutoff n := by exact_mod_cast cutoff_pos hl
    have h := Real.log_le_log hpos hc
    rw [Real.log_pow] at h
    norm_num at h
    unfold H L at *
    linarith
  · calc
      _ ≤ 8 * (Real.log n)^3 * (Real.log n)^5 := by unfold D; gcongr
      _ = 8*(Real.log n)^8 := by ring
      _ ≤ _ := by linarith only [hg,pow_le_pow_right₀ hl (by decide : 8 ≤ 32),
        Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ ≤ ((Real.log n)^3)^4 * (Real.log n)^2 := by gcongr
    _ = (Real.log n)^14 := by ring
    _ ≤ n := by linarith only [hg,pow_le_pow_right₀ hl (by decide : 14 ≤ 32),
      Nat.cast_nonneg (α:=ℝ) n]
    _ ≤ _ := le_self_pow₀ (by exact_mod_cast hn) (by decide)

theorem tiny_low :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, 0 < K → ∀ f : ℕ → ℝ,
      (∀ i, |f i| ≤ K * primeWeight i) → twists n f (D n) (K*n) →
      lowMass f n (cutoff n) ≤ 38000*K^2*n^2 / (L n)^2 := by
  filter_upwards [calibrate,prime_bessel] with n hc hb K hK f hf hs
  obtain ⟨h₁,_,h₂,h₃,h₄⟩ := hc
  have hp : 0 < L n := by linarith
  have hD : 0 < D n := by unfold D; positivity
  have ha := hb (drop (cutoff n) f) K (cut_weight _ hK hf)
  have hb' : 72*K^2*(n:ℝ)^2 ≤ 72*(2*K*n)^2 := by
    linarith only [sq_nonneg (K*(n:ℝ))]
  have ht := aggregate_low hD (cut_unit (cutoff n) hf) (drop_tw hD hK hf h₃ hs) (ha.trans hb')
  have ht' : lowMass (drop (cutoff n) f) n (cutoff n) ≤ 18688*K^2*(n:ℝ)^2/(L n)^2 := by
    refine ht.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (H_pos _).le h₂ 3) (by positivity : 0 ≤ 73*(2*K*n)^2/D n)).trans_eq ?_)
    unfold D
    field_simp
    ring
  refine (drop_low _ _ hK hf).trans ?_
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  rw [← mul_div_assoc]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (L n)^2)
  rw [add_mul,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg K),sq_nonneg (K*(n:ℝ))]

theorem point_l2 {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℝ} {K : ℝ}
    (hf : ∀ p : ℕ, |f p| ≤ K * primeWeight p) :
    l2 f n ≤ 8*K^2*(n:ℝ)*Real.log n := by
  calc
    _ ≤ ∑ p ∈ range (n+1), K^2 * (primeWeight p)^2 := by
      refine sum_le_sum fun p _ => ?_
      rw [← mul_pow,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf p) 2
    _ = K^2 * GoldbachBDH.weightEnergy n := by rw [← mul_sum]; rfl
    _ ≤ K^2 * (Real.log 4 * n * Real.log n) :=
      mul_le_mul_of_nonneg_left (GoldbachBDH.energy_bound n hn) (sq_nonneg _)
    _ ≤ _ := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      have hl := Real.log_natCast_nonneg n
      linarith only [mul_le_mul_of_nonneg_right (show Real.log 4 ≤ 8 by linarith)
        (show 0 ≤ K^2*(n:ℝ)*Real.log n by positivity)]

theorem tiny_projection :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℝ, 0 < K → ∀ f : ℕ → ℝ,
      (∀ i, |f i| ≤ K * primeWeight i) → twists n f (D n) (K*n) →
      (∑ q ∈ block n, projEnergy f n q) ≤ 400000*K^2*n*base n / (L n)^2 := by
  filter_upwards [tiny_low,calibrate,GoldbachBDH.logs32,eventually_ge_atTop (4:ℕ)]
    with n hl hc hg hn K hK f hf hs
  obtain ⟨h₁,h₂,_⟩ := hc
  have hp : 0 < L n := by linarith
  have hp' : 0 < Real.log n := by linarith
  have hd := h₁.trans h₂
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := cutoff_base hn hd hg
  apply le_of_mul_le_mul_left _ hn0
  refine (block_project f n (cutoff n) hn (cutoff_pos hd) (by omega)).trans ?_
  have hh := mul_le_mul (high_scale hn hd) (point_l2 (by omega : 1 ≤ n) hf)
    (l2_nn _ _) (by positivity)
  have he : (((n:ℝ)+1)/cutoff n + 4*base n) * l2 f n ≤
      8224*K^2*(n:ℝ)^2/(L n)^2 := by
    refine hh.trans ?_
    rw [show 1028*(n:ℝ)/(Real.log n)^3 * (8*K^2*n*Real.log n) =
      8224*K^2*(n:ℝ)^2/(Real.log n)^2 by field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hp.le h₂ 2)
  refine (mul_le_mul_of_nonneg_left (add_le_add (hl K hK f hf hs) he)
    (show 0 ≤ 8*(base n:ℝ) by positivity)).trans ?_
  field_simp
  nlinarith [show 0 ≤ (base n:ℝ)*K^2*(n:ℝ)^2 by positivity]

end

end HeckeSigned.Small
end SignedDelta

/- Source module RedTeamBHeckeSignedResidual.TinyTransfer. -/
namespace SignedDelta
namespace HeckeSigned.Small

open Finset Filter GoldbachProjectionBDH GoldbachMajorArc

noncomputable section

def Estimate (f : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, Even n → twists n f (D n) (K*n)

theorem Estimate.add {f g : ℕ → ℝ} (hf : Estimate f) (hg : Estimate g) :
    Estimate (fun k => f k + g k) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb] with n ha hb he d inst hd χ hχ
  have heq : tw n (fun k => f k + g k) χ = tw n f χ + tw n g χ := by
    simp only [tw,Complex.ofReal_add,mul_add,sum_add_distrib]
  rw [heq,add_mul,add_div]
  exact (norm_add_le _ _).trans (add_le_add (ha he d hd χ hχ) (hb he d hd χ hχ))

theorem Estimate.scale (c : ℝ) {f : ℕ → ℝ} (hf : Estimate f) :
    Estimate (fun k => c * f k) := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨(|c|+1)*A,by positivity,?_⟩
  filter_upwards [ha,L_top.eventually_gt_atTop 0] with n ha hL he d inst hd χ hχ
  have hD : 0 < D n := by unfold D; positivity
  have heq : tw n (fun k => c * f k) χ = (c:ℂ) * tw n f χ := by
    rw [tw,tw,mul_sum]
    exact sum_congr rfl fun k _ => by rw [Complex.ofReal_mul]; ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (ha he d hd χ hχ) (abs_nonneg _)).trans
    (by rw [← mul_div_assoc,← mul_assoc]; gcongr; linarith)

theorem Estimate.zero : Estimate (fun _ => 0) := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [L_top.eventually_gt_atTop 0] with n hL he d inst hd χ hχ
  simp only [tw,Complex.ofReal_zero,mul_zero,sum_const_zero,norm_zero,D]
  positivity

theorem Estimate.sum (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (h : ∀ j ∈ S, Estimate (f j)) :
    Estimate (fun k => ∑ j ∈ S, f j k) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using Estimate.zero
  | @insert i S hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem pay :
    ∀ K : ℝ, 0 < K → ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ,
      (∀ i, |f i| ≤ K * primeWeight i) → twists n f (D n) (K*n) →
      46875 * (∑ q ∈ block n, projEnergy f n q) ≤ quota n := by
  intro K hK
  filter_upwards [tiny_projection,L_top.eventually_ge_atTop (2400000000000*K^2),
    L_top.eventually_gt_atTop 0] with n hn hl hL f hf hs
  refine (mul_le_mul_of_nonneg_left (hn K hK f hf hs) (by norm_num : (0:ℝ) ≤ 46875)).trans ?_
  change _ ≤ (n:ℝ)*base n / (128*L n)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ n*(base n:ℝ)*L n by positivity)]

theorem Estimate.pay {f : ℕ → ℝ} (hf : Estimate f) {C : ℝ} (hC : 0 < C)
    (hb : ∀ i, |f i| ≤ C * primeWeight i) :
    ∀ᶠ n : ℕ in atTop, Even n → 46875 * (∑ q ∈ block n, projEnergy f n q) ≤ quota n := by
  obtain ⟨K,hK,h⟩ := hf
  filter_upwards [h,Small.pay (K+C) (by positivity),L_top.eventually_gt_atTop 0] with n ht hp hl he
  apply hp f (fun i => (hb i).trans (mul_le_mul_of_nonneg_right
    (by linarith : C ≤ K+C) (prime_nonneg _)))
  intro d inst hd χ hχ
  exact (ht he d hd χ hχ).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+C) (Nat.cast_nonneg _)) (by unfold D; positivity))

def EightTwists : Prop := ∀ j : ℕ, 1 ≤ j → j ≤ 8 → Estimate (heckeWt j)

theorem EightTwists.minorants (h : EightTwists) (s : Bool) : Estimate (fluct s) := by
  rw [show fluct s = fun p => ∑ j ∈ range 9, coeff j * sign s ^ j * heckeWt j p from
    funext (fluct_decomposition s)]
  refine Estimate.sum _ (fun j p => coeff j * sign s ^ j * heckeWt j p) ?_
  intro j hj
  rw [mem_range] at hj
  rcases j.eq_zero_or_pos with h0|h1
  · subst j
    simp only [coeff,zero_mul]
    exact Estimate.zero
  exact (h j h1 (by omega)).scale _

theorem pay_fluct (s : Bool) (hs : Estimate (fluct s)) :
    ∀ᶠ n : ℕ in atTop, Even n → 46875 * (∑ q ∈ block n, projEnergy (fluct s) n q) ≤ quota n := by
  obtain ⟨C,hC,h⟩ := prime_continuous_bound (fun x => minor (sign s*x)-mean)
    (by unfold minor; fun_prop)
  apply hs.pay hC
  intro p
  rw [fluct,lowerWt,mul_comm mean,← mul_sub]
  exact h p

open scoped Classical in
theorem positive (h : ∀ s, Estimate (fluct s)) :
    ∀ᶠ n : ℕ in atTop, Even n →
    (((block n).filter (fun q => ¬ goodAt n q)).card:ℝ) ≤
      (base n:ℝ) / Real.log (Real.log n) := by
  filter_upwards [eventually_ge_atTop (8:ℕ),lower_unsigned,pay_fluct false (h false),
    pay_fluct true (h true)] with n hn hu hf ht he
  exact lower_exceptional hn he hu (fun s => by cases s; exact hf he; exact ht he)

end

end HeckeSigned.Small
end SignedDelta

