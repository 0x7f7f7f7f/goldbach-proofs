import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.UnitOrders
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.GraphTransfer

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from MarkTheory, Separation and GraphTransfer in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace NineCM.Fejer

export Cubic81.Fejer (primary pool normal enlargement logSize logSize_lim logSize_pos logSize_mul
  raw_ratio)
variable {t η : ℝ} {H : Type} [CommGroup H] {q : Expo →* H}
def pool3 (t η : ℝ) (T : ℕ) : Finset Triple :=
  (primary t η T).map ⟨unitVec, unitVec_inj⟩

def poolLabel (q : Expo →* H) (v : Triple) := q (Function.invFun unitVec v)

theorem poolLabel_eq (q : Expo →* H) (u : Expo) :
    poolLabel q (unitVec u) = q u := by
  rw [poolLabel, Function.leftInverse_invFun unitVec_inj u]

theorem pool3_card (t η : ℝ) (T : ℕ) : (pool3 t η T).card = (primary t η T).card := card_map _

theorem mem_pool3 {T : ℕ} {x : Triple} :
    x ∈ pool3 t η T ↔ ∃ g ∈ primary t η T, unitVec g = x := mem_map

theorem packet_eq [DecidableEq H] (q : Expo →* H) (h : H) (t η : ℝ) (T : ℕ) :
    Cell.packet (poolLabel q) (pool3 t η T) h =
      ((primary t η T).filter (fun g => q g = h)).map ⟨unitVec,unitVec_inj⟩ := by
  rw [Cell.packet,pool3,filter_map]
  congr 1
  apply filter_congr
  intro a _
  exact iff_of_eq (congrArg (fun x => x = h) (poolLabel_eq q a))

theorem packet_card [DecidableEq H] (q : Expo →* H) (h : H) (t η : ℝ) (T : ℕ) :
    (Cell.packet (poolLabel q) (pool3 t η T) h).card =
      ((primary t η T).filter fun u => q u = h).card := by
  rw [packet_eq, card_map]


variable [DecidableEq H] [Fintype H]

theorem Root.packet_ratio (r : Root t) (hη : regular η) (hq : Function.Surjective q)
    (a : H) : Tendsto (fun T => Cell.ratio (poolLabel q) (pool3 t η T) a) atTop (𝓝 1) := by
  simpa only [Cell.ratio,packet_card,pool3_card] using
    raw_ratio (U := primary t η) (r.primary_folner hη) (fun h => r.primary_pos hη h) hq a

theorem Root.packet_balanced (r : Root t) (hη : regular η) (hq : Function.Surjective q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ a : H, |Cell.ratio (poolLabel q) (pool3 t η T) a - 1| < ε := by
  apply eventually_all.mpr
  intro a
  exact (Metric.tendsto_nhds.mp (Root.packet_ratio r hη hq a) ε hε).mono fun _ h => by
    rwa [Real.dist_eq] at h

theorem Root.packet_pos (r : Root t) (hη : regular η) (hq : Function.Surjective q) :
    ∀ᶠ T : ℕ in atTop, ∀ a : H,
      0 < (Cell.packet (poolLabel q) (pool3 t η T) a).card := by
  filter_upwards [Root.packet_balanced r hη hq (by norm_num : (0:ℝ)<1)] with T ht a
  by_contra ha
  have hh := ht a
  simp [Cell.ratio, Nat.eq_zero_of_not_pos ha] at hh

def act (u : Expo) : Triple →+ Triple where
  toFun := prod (unitVec u)
  map_zero' := by
    have h := prod_sub (unitVec u) 0 0
    simpa using h
  map_add' := by
    intro a b
    have h := prod_sub (unitVec u) (a+b) b
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm

theorem act_apply (u : Expo) (x : Triple) : act u x = prod (unitVec u) x := rfl

theorem act_mul (u v : Expo) (x : Triple) : act (u*v) x = act u (act v x) := by
  simp only [act_apply, unitVec_mul, prod_assoc]

theorem act_one (x : Triple) : act 1 x = x := by
  rw [act_apply, unitVec_one, one_prod]

theorem act_inj (u : Expo) : Function.Injective (act u) := by
  intro x y h
  have he := congrArg (act u⁻¹) h
  rwa [←act_mul, ←act_mul, inv_mul_cancel, act_one, act_one] at he


theorem act_neg (u : Expo) (x : Triple) : act (flip*u) x = -act u x := by
  apply Field.ofTriple_inj
  rw [act_apply,act_apply,unitVec_neg,Field.ofTriple_mul,map_neg,map_neg,Field.ofTriple_mul,neg_mul]

theorem Root.primary_short (h : Root t) (hη : regular η) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ primary t η T, ‖act u z‖ ≤ (T:ℝ)^(1-2*η) := by
  filter_upwards [h.primary_short hη z.1, h.primary_short hη z.2] with T h1 h2 u hu
  rw [act_apply,unitVec,prod_incl,Prod.norm_def]
  exact max_le (h1 u hu) (h2 u hu)

theorem Root.primary_physical (h : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ primary t η T, ‖unitVec u‖ ≤ (T:ℝ)^(1-2*η) := by
  filter_upwards [h.primary_physical hη] with T ht u hu
  rw [unitVec,norm_incl]
  exact ht u hu

end NineCM.Fejer
end

section

/-! Packing of the powered residue fibres by a fixed dilation of the sampling pool. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace NineCM.Fejer

open NineCM.Field Orders

variable {t η : ℝ} {H : Type} [CommGroup H] [DecidableEq H] {q : Expo →* H}
  {E : ℕ} {B : Type} [Group B]

theorem Root.fibre_estimate (r : Root t) (hη : regular η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℕ) [NeZero E], 2 ∣ E →
    ∀ᶠ T : ℕ in atTop, ∀ (a : Orders.Label E) (I : Ideal O), I.IsPrime → I ≠ ⊥ →
      ∀ ζ : ℝ, (I.absNorm:ℝ)^ζ ≤ poweredOrder E I →
      ∀ A : Finset Expo, (∀ u ∈ A, u ∈ primary t η T ∧ labelMap E u = a) →
        (∀ u ∈ A, ∀ v ∈ A, residueUnit I u = residueUnit I v) →
      (A.card : ℝ) ≤ C * ((I.absNorm:ℝ)^(-(ζ/2)) + E/logSize T) *
        ((primary t η T).filter fun u => labelMap E u = a).card := by
  obtain ⟨C,hC,hc⟩ := r.fibre_for hη grow
  obtain ⟨D,hD,hd⟩ := r.fibre_for hη turn
  refine ⟨max C D, lt_max_of_lt_left hC,?_⟩
  intro E hE he
  have hq := labelMap_surjective E
  have hv (g : Expo) : labelMap E (g^E) = 1 :=
    (labelMap_eq_one_iff E he _).mpr ⟨_,rfl⟩
  filter_upwards [hc _ _ hq E (NeZero.pos E) (hv grow),hd _ _ hq E (NeZero.pos E) (hv turn),
    eventually_ge_atTop 2] with T hg hw hT a I hI hI₀ ζ hζ A ha hf
  have hp : 0 < (I.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    ((Ideal.absNorm_ne_zero_iff I).mpr (Ideal.finiteQuotientOfFreeOfNeBot I hI₀)))
  have ht := logSize_pos hT
  rcases poweredOrder_pow_le_one_generator E he I hI hI₀ ζ hζ with hg'|hw'
  · exact (hg a _ (residueUnit I) _ _ hp hg' A ha hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity))
  · exact (hw a _ (residueUnit I) _ _ hp hw' A ha hf).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity))

theorem act_param_inj {z : Triple} (hz : z ≠ 0) :
    Function.Injective (fun u => act u z) := by

  intro u v huv
  have hn : ofTriple z ≠ 0 := fun h => hz (ofTriple_inj (h.trans (map_zero _).symm))
  have he := congrArg ofTriple huv
  simp only [act_apply,ofTriple_mul] at he
  exact unitVec_inj (ofTriple_inj (mul_right_cancel₀ hn he))

def satellites (t η : ℝ) (T : ℕ) (E : ℕ) (a : Orders.Label E) (z : Triple) : Finset Triple :=
  ((primary t η T).filter fun u => labelMap E u = a).image fun u => act u z

theorem satellites_eq (t η : ℝ) (T E : ℕ) (a : Orders.Label E) (z : Triple) :
    satellites t η T E a z =
      (Cell.packet (poolLabel (labelMap E)) (pool3 t η T) a).image (fun u => prod u z) := by
  rw [packet_eq,map_eq_image,image_image]
  rfl

theorem satellites_card (t η : ℝ) (T E : ℕ) (a : Orders.Label E) {z : Triple} (hz : z ≠ 0) :
    (satellites t η T E a z).card = ((primary t η T).filter fun u => labelMap E u = a).card :=
  card_image_of_injective _ (act_param_inj hz)

theorem satellites_mem {T : ℕ} {a : Orders.Label E} {z x : Triple} :
    x ∈ satellites t η T E a z ↔
    ∃ g ∈ primary t η T, labelMap E g = a ∧ act g z = x := by
  simp [satellites,and_assoc]

theorem act_res (I : Ideal O) (z : Triple) (u : Expo) :
    Ideal.Quotient.mk I (ofTriple (act u z)) =
      (residueUnit I u : O ⧸ I) * Ideal.Quotient.mk I (ofTriple z) := by
  rw [act_apply,ofTriple_mul,unitVec_eval,map_mul,residueUnit_val]

theorem Root.satellites_fibre (r : Root t) (hη : regular η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℕ) [NeZero E], 2 ∣ E →
    ∀ᶠ T : ℕ in atTop, ∀ (a : Orders.Label E) (I : Ideal O), I.IsPrime → I ≠ ⊥ →
      ∀ ζ : ℝ, (I.absNorm:ℝ)^ζ ≤ poweredOrder E I →
      ∀ z : Triple, ofTriple z ∉ I → ∀ v : O ⧸ I,
      (((satellites t η T E a z).filter fun x => Ideal.Quotient.mk I (ofTriple x) = v).card : ℝ)
       ≤ C * ((I.absNorm:ℝ)^(-(ζ/2)) + E/logSize T) * (satellites t η T E a z).card := by
  obtain ⟨C,hC,hc⟩ := Root.fibre_estimate r hη
  refine ⟨C,hC,fun E _ he => ?_⟩
  filter_upwards [hc E he] with T ht a I hI hI₀ ζ hζ z hz v
  let _ := hI
  have hz₀ : z ≠ 0 := by intro he; apply hz; simp [he]
  have hz' : Ideal.Quotient.mk I (ofTriple z) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw [satellites_card _ _ _ _ _ hz₀,satellites,filter_image,
    card_image_of_injective _ (act_param_inj hz₀)]
  apply ht a I hI hI₀ ζ hζ
  · exact fun _ hu => mem_filter.mp (mem_filter.mp hu).1
  · intro u hu w hw
    have hh := (mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm
    rw [act_res,act_res] at hh
    exact Units.ext (mul_right_cancel₀ hz' hh)


theorem Root.satellites_many (r : Root t) (hη : regular η) (E : ℕ) [NeZero E] (K : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ (a : Orders.Label E) (z : Triple), z ≠ 0 →
    K * Real.log T ≤ (satellites t η T E a z).card := by
  let c := normal r η hη
  have hc : 0 < c := (r.primary_log_lower hη).choose_spec.1
  let m := (Fintype.card (Orders.Label E):ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  apply eventually_all.mpr
  intro a
  have he := r.packet_floor hη (labelMap_surjective E)
  have hl := logSize_lim.eventually (eventually_ge_atTop (m * K / 3 / (c/2)))
  filter_upwards [he,hl,eventually_ge_atTop 2] with T ht hv hT z hz
  have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hc)).mp hv)
    (logSize_pos hT).le
  have hx := ht a
  rw [satellites_card _ _ _ _ _ hz]
  apply le_of_mul_le_mul_left _ hm
  unfold logSize at hu hx
  unfold m c at hu
  unfold m at hm
  linarith only [hu,hx]

theorem Root.satellites_short (r : Root t) (hη : regular η) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ (E : ℕ) (a : Orders.Label E) (x : Triple),
    x ∈ satellites t η T E a z → ‖x‖ ≤ (T:ℝ) ^ (1-2*η) := by
  filter_upwards [Root.primary_short r hη z] with T ht E a x hx
  obtain ⟨g,hg,_,rfl⟩ := satellites_mem.mp hx
  exact ht g hg

theorem satellites_class (t η : ℝ) (T E : ℕ) (he : 2 ∣ E) (a : Orders.Label E)
    (z : Triple) (I : Ideal O) (hI : ∀ g : Expo, residueUnit I (g^E) = 1) :
    ∃ y : O, ∀ x ∈ satellites t η T E a z, Ideal.Quotient.mk I (ofTriple x) =
      Ideal.Quotient.mk I y := by
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective
    ((labelUnit E he I hI a : O ⧸ I) * Ideal.Quotient.mk I (ofTriple z))
  refine ⟨y,?_⟩
  intro x hx
  obtain ⟨u,_,hu,rfl⟩ := satellites_mem.mp hx
  rw [hy,act_res,←hu,labelUnit_apply]

theorem delta_cost {σ : ℝ} (hσ : σ < 2) (D : ℝ) (E : ℕ) :
    ∀ᶠ T : ℕ in atTop, D * ((E:ℝ)/logSize T) * (Real.log T)^(σ/2) ≤ 1 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := ((tendsto_rpow_atTop (by linarith : 0 < 1-σ/2)).comp hl).eventually
    (eventually_ge_atTop (D*E/3))
  filter_upwards [he,hl.eventually (eventually_gt_atTop 0)] with T ht hT
  change 0 < Real.log T at hT
  change D*E/3 ≤ (Real.log T)^(1-σ/2) at ht
  rw [Real.rpow_sub hT,Real.rpow_one,le_div_iff₀ (by positivity)] at ht
  rw [logSize, ←mul_div_assoc,div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith


/-- A packet of the actual physical shifts, with constants fixed before the exponent E.
The finite power cutoff of the sampling domain contributes the error term δ. -/
theorem Root.satellites_uniform (r : Root t) (hη : regular η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℕ) [NeZero E], 2 ∣ E →
    ∀ (ζ : ℝ), ζ < 4 → ∀ (z : Triple), z ≠ 0 → ∀ K : ℝ,
    ∀ᶠ T : ℕ in atTop, ∃ δ : ℝ, 0 ≤ δ ∧ δ*(Real.log T)^((ζ/2)/2) ≤ 1 ∧
      ∀ a : Orders.Label E,
      K * Real.log T ≤ (satellites t η T E a z).card ∧
      (∀ x ∈ satellites t η T E a z, ‖x‖ ≤ (T:ℝ)) ∧
      ∀ I : Ideal O, I.IsPrime → I ≠ ⊥ → ofTriple z ∉ I →
        (I.absNorm:ℝ)^ζ ≤ poweredOrder E I → ∀ v : O ⧸ I,
      (((satellites t η T E a z).filter fun x => Ideal.Quotient.mk I (ofTriple x) = v).card : ℝ)
       ≤ (C * (I.absNorm:ℝ)^(-(ζ/2)) + δ) * (satellites t η T E a z).card := by
  obtain ⟨C,hC,hc⟩ := Root.satellites_fibre r hη
  refine ⟨C,hC,?_⟩
  intro E hE he ζ hζ z hz K
  filter_upwards [hc E he,delta_cost (by linarith : ζ/2 < 2) C E,
    Root.satellites_short r hη z,Root.satellites_many r hη E K,eventually_ge_atTop 2]
    with T ht hd hu hk hT
  have hL := logSize_pos hT
  refine ⟨C * ((E:ℝ)/logSize T),by positivity,hd, fun a => ⟨hk a z hz,?_,?_⟩⟩
  · intro x hx
    refine (hu E a x hx).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ T by omega) : (1:ℝ) ≤ T)
      (by linarith [hη.1] : 1-2*η ≤ 1)).trans_eq (Real.rpow_one _)
  · intro I hp hi hzi hpow v
    have hh := ht a I hp hi ζ hpow z hzi v
    rwa [mul_add] at hh

end NineCM.Fejer
end
end
