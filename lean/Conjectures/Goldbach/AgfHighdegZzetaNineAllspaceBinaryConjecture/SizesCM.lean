import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.RoomCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SectorCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.LevelsCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SignedBound

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SignedBound in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! The common small-prime modulus for the three low-frequency levels. -/
namespace NineCM.Fock
open Filter Finset Real NineCM.Field Fejer Mid Orders
open Seven (oneDegreeBand mem_oneDegreeBand mertens_oneDegreeBand)
open scoped Classical BigOperators Topology
noncomputable section


theorem small_band (z : Triple) :
    ∀ᶠ j : ℕ in atTop, 0 < (j:ℝ) ∧ 12 ≤ (j:ℝ)^20/10 ∧
      ∃ J : Finset (Ideal O),
        (∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ exp ((j:ℝ)^20/10) ∧ P ∉ small_forbidden z j) ∧
        (∑ P ∈ J, 1/(P.absNorm:ℝ)) ≤ 2*((j:ℝ)^20/10) ∧
        19 * log j ≤ ∑ P ∈ J, 1/(P.absNorm:ℝ) := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht' := Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 20000) ht
  filter_upwards [ht'.eventually h, small_forbidden_le z,
    ht.eventually (eventually_ge_atTop (2*(C + log 2 + log 10 + log 20000 + 2))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 200000)]
    with j hmer hdel hlarge hj
  change 2*(C + log 2 + log 10 + log 20000 + 2) ≤ log j at hlarge
  have hj1 : 1 ≤ (j:ℝ) := by linarith only [hj]
  have hj0 : 0 < (j:ℝ) := zero_lt_one.trans_le hj1
  have hl : C+1 ≤ log j := by
    linarith only [hlarge,hC,log_nonneg (show (1:ℝ) ≤ 2 by norm_num),
      log_nonneg (show (1:ℝ) ≤ 10 by norm_num),log_nonneg (show (1:ℝ) ≤ 20000 by norm_num)]
  have hlog : 0 < log j := by linarith only [hl,hC]
  let r := 20000 * log j
  let s := (j:ℝ)^20/10
  have hr : 1 ≤ r := by unfold r; linarith only [hl,hC]
  have hr0 := zero_lt_one.trans_le hr
  have hs : 12 ≤ s := by
    have h1 := pow_le_pow_right₀ hj1 (show 1 ≤ 20 by decide)
    rw [pow_one] at h1
    unfold s
    linarith only [h1,hj]
  have hrs : r ≤ s := by
    have h1 := pow_le_pow_right₀ hj1 (show 2 ≤ 20 by decide)
    unfold r s
    linarith only [h1,log_le_sub_one_of_pos hj0,mul_le_mul_of_nonneg_right hj hj0.le]
  have hc : C ≤ s := by unfold r at hrs; linarith only [hl,hrs,hC]
  have he : log (s/r) = 20*log j - log 10 - (log 20000 + log (log j)) := by
    unfold s r
    rw [log_div (by positivity) (by positivity), log_div (by positivity) (by norm_num),
      log_mul (by norm_num) hlog.ne',log_pow]
    norm_num
  have ht1 : 19 * log j + C + 1 ≤ log (s/r) := by
    have hlog' := log_le_sub_one_of_pos (half_pos hlog)
    rw [log_div hlog.ne' (by norm_num)] at hlog'
    linarith only [he,hlog',hlarge]
  have ht2 : log (s/r) + C ≤ 2*s := by
    have hs0 := hr0.trans_le hrs
    have hd := div_le_self hs0.le hr
    linarith only [hc,hd,log_le_sub_one_of_pos (div_pos hs0 hr0)]
  let J := oneDegreeBand K r s \ small_forbidden z j
  have hb := abs_le.mp (hmer s hrs)
  change -(C) ≤ (∑ P ∈ oneDegreeBand K r s, 1/(P.absNorm:ℝ)) - log (s/r) ∧
    (∑ P ∈ oneDegreeBand K r s, 1/(P.absNorm:ℝ)) - log (s/r) ≤ C at hb
  refine ⟨hj0,hs,J,?_,?_,?_⟩
  · intro P hP
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hP
    exact ⟨Sieve.band_prime h1, ((mem_oneDegreeBand K).mp h1).2.2, h2⟩
  · have hjb : J ⊆ oneDegreeBand K r s := sdiff_subset
    refine (sum_le_sum_of_subset_of_nonneg hjb (fun _ _ _ => by positivity)).trans ?_
    change _ ≤ 2*s
    linarith only [hb,ht2]
  · have hx : (∑ P ∈ oneDegreeBand K r s, 1/(P.absNorm:ℝ)) ≤
        (∑ P ∈ J, 1/(P.absNorm:ℝ)) + 1 := remove_band _ hdel
    linarith only [hx,ht1,hb]

theorem small_moduli (z : Triple) (hz : z ≠ 0) :
    ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → (j:ℝ)^20 ≤ log (log T) →
      ∃ J : Finset (Ideal O), (∀ P ∈ J, Prime P ∧ P.absNorm ≤ T) ∧
        (Fintype.card (LabelSpace J):ℝ) ≤ exp (√(√(log T))) ∧
        exp (-(∑ P ∈ J, 1/(P.absNorm:ℝ))) ≤ ((j:ℝ)^19)⁻¹ ∧
        ∀ P ∈ J, ∀ hp : Prime P, let _ := wordField P hp
          (wordResidue P hp).map z ≠ 0 ∧
          j^1000 ≤ orderOf ((wordResidue P hp).map (unitVec turn)) := by
  filter_upwards [small_band z] with j hh T hT hlog
  obtain ⟨hj,hs,J,hp,hu,hl⟩ := hh
  have hT' := show 1 < (T:ℝ) by exact_mod_cast (show 1 < T by omega)
  have hL := log_pos hT'
  have hbig : exp ((j:ℝ)^20/10) ≤ T :=
    (le_log_iff_exp_le (zero_lt_one.trans hT')).mp
      (by linarith only [log_le_sub_one_of_pos hL,hlog,hs])
  refine ⟨J, fun P hP => ⟨(hp P hP).1,Nat.cast_le.mp ((hp P hP).2.1.trans hbig)⟩,?_,?_,
    fun P hP h => small_avoid hz h (hp P hP).2.2⟩
  · apply (label_volume hs (fun P hP => ⟨(hp P hP).1,(hp P hP).2.1⟩) hu).trans
    rw [exp_le_exp,← le_log_iff_exp_le (by positivity),log_sqrt (by positivity),log_sqrt hL.le]
    linarith only [hlog,hs]
  · rw [exp_neg,← one_div,← one_div ((j:ℝ)^19)]
    apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < (j:ℝ)^19)
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat]
    exact hl

end
end NineCM.Fock

end

section

/-! An integer scale covering the full range of large box sizes. -/

open Filter Real
namespace NineCM.Low

theorem index_late (j₀ : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∃ j : ℕ, j₀ ≤ j ∧
      (j:ℝ)^20 ≤ log (log T) ∧ log (log T) ≤ 2*(j:ℝ)^20 := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hr := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 0),
    hr.eventually (eventually_ge_atTop ((max j₀ 100:ℕ):ℝ))]
    with T hT hj
  simp only [Function.comp_apply] at hT hj
  let x := log (log T)^(1/20:ℝ)
  let j := ⌊x⌋₊
  have h₁ : max j₀ 100 ≤ j := Nat.le_floor hj
  have h₂ : 100 ≤ (j:ℝ) := by exact_mod_cast (le_max_right j₀ 100).trans h₁
  have he : x^20 = log (log T) := by
    unfold x
    rw [← Real.rpow_mul_natCast hT]
    norm_num
  have hl : (j:ℝ) ≤ x := Nat.floor_le (by unfold x; positivity)
  have hu : x ≤ 101/100*(j:ℝ) := by
    have : x < (j:ℝ)+1 := Nat.lt_floor_add_one x
    linarith only [h₂,this]
  refine ⟨j,(le_max_left _ _).trans h₁,?_,?_⟩
  · rw [← he]
    gcongr
  · calc
      _ = x^20 := he.symm
      _ ≤ (101/100*(j:ℝ))^20 := by gcongr
      _ = (101/100:ℝ)^20*(j:ℝ)^20 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end NineCM.Low

end
section

/-! A common threshold for the six moment estimates. -/

open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Low

variable {b v : ℝ}

private lemma uniform_log (D : ℝ) :
    ∀ᶠ j : ℕ in atTop, D*(log j)^2 ≤ j := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp ht).eventually
      ((tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop D))]
    with j hj h
  have hl := log_pos hj
  simp only [Function.comp_apply] at h
  rwa [exp_log (by positivity),le_div_iff₀ (by positivity)] at h

theorem uniform_late (hb : 0 < b) (hv : 0 < v) :
    ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T →
      (j:ℝ)^20 ≤ log (log T) → log (log T) ≤ 2*(j:ℝ)^20 →
      ∀ (U : Finset Triple), b*(log T)^2 ≤ U.card →
      ∀ τ : ℝ, τ ≤ ((j:ℝ)^19)⁻¹ →
      Uniform (j:ℝ) ((log (log T))^3) v (log T / U.card) τ (Fintype.card U) := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop (exp 20020)),
    ht.eventually (eventually_ge_atTop 64), ht.eventually (eventually_ge_atTop ((v^2)⁻¹)),
    ht.eventually (eventually_ge_atTop (12992/b)), uniform_log (4096000000/b/v^2)]
    with j hj h64 hi hd hl T hT hlow hhigh U hu τ hτ
  have hT' : 0 < log T := log_pos (by exact_mod_cast (show 1 < T by omega))
  have hU : 0 < (U.card:ℝ) := lt_of_lt_of_le (by positivity) hu
  have hc : 0 < log (log T) := lt_of_lt_of_le (by positivity) hlow
  have hm : (log T / U.card)^2 * (U.card:ℝ) ≤ 1/b := by
    calc
      _ = (log T)^2/U.card := by field_simp
      _ ≤ _ := (div_le_div_iff₀ hU hb).mpr (by linarith only [hu])
  rw [Fintype.card_coe]
  refine ⟨hj,?_,?_,by positivity,hv,hi,hτ,?_,?_⟩
  · calc
      _ = (((j:ℝ)^20)^3)^2 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ((2*(j:ℝ)^20)^3)^2 := by gcongr
      _ = 64*(j:ℝ)^120 := by ring
      _ ≤ j*(j:ℝ)^120 := by gcongr
      _ = _ := by ring
  · rw [one_div] at hm
    exact le_trans (by rw [div_eq_mul_inv (12992:ℝ)]; linarith only [hm]) hd
  · calc
      _ = ((log T / U.card)^2 * (U.card:ℝ)) * (4096000000*(log j)^2) := by ring
      _ ≤ (1/b) * (4096000000*(log j)^2) := by gcongr
      _ = (4096000000/b/v^2 * (log j)^2) * v^2 := by field_simp
      _ ≤ _ := by gcongr

end NineCM.Low

end
end

section

/-!
The two ideal bands. All six choices use the same elementary scale
inequalities. S denotes the logarithm of the upper endpoint.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open NineCM.Field
open Mid (Label family residues)

structure Size (j : ℕ) (L : ℝ) : Prop where
  large : exp 20020 ≤ (j:ℝ)
  balance : 10020+128*log j ≤ (j:ℝ)
  budget : 1000000*(j:ℝ)^110 ≤ L
  bound : log L ≤ 3*(j:ℝ)^20

structure Series (j T : ℕ) (i : Fin 3) (S : ℝ) (J : Finset Label) : Prop where
  labels : ∀ P ∈ J, Prime P ∧ P.absNorm ≤ T
  charge : ∀ P ∈ J, (j:ℝ)^22 ≤ log P.absNorm ∧ log P.absNorm ≤ S
  low : gainPow i * log j ≤ sieveB (family J)
  high : sieveB (family J) ≤ (gainPow i + 2) * log j
  left : (j:ℝ)^22 ≤ S
  right : S ≤ (j:ℝ)^105

variable {j T : ℕ} {i : Fin 3} {L S : ℝ} {J : Finset Label}
  (h : Size j L) (a : Series j T i S J)

include h

theorem Size.x : 20020 ≤ (j:ℝ) := by linarith only [h.large,add_one_le_exp 20020]

theorem Size.one : 1 ≤ (j:ℝ) := by linarith only [h.x]

theorem Size.pos : 0 < (j:ℝ) := zero_lt_one.trans_le h.one

theorem Size.lx : 20020 ≤ log j :=
  (le_log_iff_exp_le h.pos).mpr h.large

theorem Size.largeL : 1000000 ≤ L :=
  le_trans (by linarith only [one_le_pow₀ (n:=110) h.one]) h.budget

theorem Size.leL : (j:ℝ) ≤ L / 1000000 := by
  have hn := le_self_pow₀ h.one (by decide : 110 ≠ 0)
  linarith only [hn,h.budget]

theorem Size.le22 : 1000 * log L ≤ (j:ℝ)^22 := by
  have h2 : (3000:ℝ) ≤ (j:ℝ)^2 := by nlinarith only [h.x]
  have hv := mul_le_mul_of_nonneg_right h2 (pow_nonneg h.pos.le 20)
  rw [← pow_add,show 2 + 20 = (22:ℕ) by decide] at hv
  linarith only [h.bound,hv]

theorem Size.inverse : 2 * exp (-((j:ℝ)^22)) ≤ delta L j := by
  have hl : 0 < L := by linarith only [h.largeL]
  have ht : (j:ℝ)*log L ≤ 3*(j:ℝ)^21 := by
    rw [pow_succ' _ 20,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.bound h.pos.le
  have hj : 1+120*(j:ℝ)^21 ≤ (j:ℝ)^22 := by
    rw [pow_succ _ 21]
    linarith only [one_le_pow₀ (n:=21) h.one,
      mul_le_mul_of_nonneg_left h.x (pow_nonneg h.pos.le 21)]
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith [exp_one_gt_d9])
    (exp_pos _).le).trans
  rw [← exp_add,delta,depth,← exp_log (pow_pos (pow_pos hl j) 40),← exp_neg,exp_le_exp,
    log_pow,log_pow]
  push_cast
  linarith only [ht,hj]

theorem Size.divisor : 10020 + 115 * log j ≤ (j:ℝ) :=
  by linarith only [h.balance,h.lx]

omit h

include a

theorem Series.prime : ∀ P ∈ J, Prime P := fun P hP => (a.labels P hP).1

theorem Series.active (p : J) : Nontrivial (family J p) :=
  Mid.family_nontrivial a.prime p

theorem Series.weight (p : J) : sieveW (family J) p ≤ 2 * exp (-((j:ℝ)^22)) := by
  rw [Mid.family_weight a.prime,exp_neg,← div_eq_mul_inv]
  apply (Sieve.cost_le_twice (a.prime _ p.property)).trans
  exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _)
    ((le_log_iff_exp_le (Sieve.norm_pos (a.prime _ p.property))).mp (a.charge _ p.property).1)

include h

theorem Series.width : S ≤ L/1000000 :=
  a.right.trans ((pow_le_pow_right₀ h.one (by decide : 105 ≤ 110)).trans
    (by linarith only [h.budget]))

theorem Series.lower : 1 ≤ sieveB (family J) := by
  have hh : (12:ℝ) ≤ gainPow i := by exact_mod_cast (gain_bounds i).1
  apply le_trans _ a.low
  nlinarith only [hh,h.lx]

theorem Series.upper : 2 * sieveB (family J) ≤ (j:ℝ) := by
  have hh : (gainPow i:ℝ) ≤ 62 := by exact_mod_cast (gain_bounds i).2.1
  have hp : 0 ≤ log j := log_nonneg h.one
  linarith only [a.high,h.balance,mul_le_mul_of_nonneg_right hh hp]

theorem Series.gain : (j:ℝ)^(gainPow i) ≤ exp (sieveB (family J)) := by
  have hx := exp_le_exp.mpr a.low
  rwa [exp_nat_mul,exp_log h.pos] at hx

theorem Series.exp_hi : exp (sieveB (family J)) ≤ L := by
  have hh : (gainPow i:ℝ) ≤ 62 := by exact_mod_cast (gain_bounds i).2.1
  have hp : 0 ≤ log j := log_nonneg h.one
  have hs : sieveB (family J) ≤ ((64:ℕ):ℝ)*log j := by
    push_cast
    linarith only [a.high,mul_le_mul_of_nonneg_right hh hp]
  apply (exp_le_exp.mpr hs).trans
  rw [exp_nat_mul,exp_log h.pos]
  exact (pow_le_pow_right₀ h.one (by decide : 64 ≤ 110)).trans
    (by linarith only [h.budget,h.largeL])

theorem Series.ready : Auxiliary (family J) L (L/1000) S j := by
  have h₁ := h.largeL
  have h₂ := a.upper h
  have hu : sieveB (family J) ≤ L/1000000 := by linarith only [h.leL,h₂,h₁]
  have hb : Band (family J) L j :=
    ⟨by linarith,by exact_mod_cast h.one,by linarith only [h.leL,h₁],
      by linarith,by linarith,a.exp_hi h,fun p => (a.weight p).trans h.inverse⟩
  have hm := a.lower h
  refine ⟨hb,?_,by linarith⟩
  let _ := a.active
  apply (show Cubic81.Fock.Scale (family J) L (L/1000) S (sieveSaving (sieveB (family J)))
      (sievePenalty (sieveB (family J)) j) → _ from fun ⟨a,b,c,d,e,f,g,k,l,m,n⟩ => ⟨a,b,c,d,e,f,g,k,l,m,n⟩)
  refine Band.scale _ hb h₁ le_rfl (by linarith) (h.le22.trans a.left)
    (by linarith only [a.width h]) ?_ (by linarith) (by linarith) ?_
  · intro p
    rw [Mid.family_charge a.prime]
    exact ⟨h.le22.trans (a.charge _ p.property).1,(a.charge _ p.property).2⟩
  apply le_trans _ (a.gain h)
  apply le_trans _ (le_self_pow₀ h.one (by have := (gain_bounds i).1; omega :
    gainPow i ≠ 0))
  linarith only [h.x]


end
end NineCM.Low

end

section

/-! Uniform growth for the three polynomial levels and the spectral window. -/

namespace NineCM.Low
open Real Filter
noncomputable section

lemma balance_growth {x : ℝ} (hx : 1000000 ≤ x) :
    10020 + 128 * log x ≤ x := by
  have h0 : 0 ≤ x := by linarith only [hx]
  have h := log_le_self (sqrt_nonneg x)
  rw [log_sqrt h0] at h
  nlinarith only [h,hx,sq_nonneg (sqrt x - 256),sq_sqrt h0]

lemma scale_growth {x L : ℝ} (hx : 1000000 ≤ x) (hL : 0 < L) (h : x^20 ≤ log L) :
    x^110 ≤ sqrt (sqrt L) ∧ 1000000 * sqrt (sqrt L)^2 ≤ L := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hq : x^110 ≤ sqrt (sqrt L) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_sqrt (sqrt_nonneg _),log_sqrt hL.le]
    push_cast
    linarith only [h,log_le_self hx0.le,pow_le_pow_right₀ hx1 (show 2 ≤ 20 by decide),
      mul_le_mul_of_nonneg_right hx hx0.le, hx0]
  refine ⟨hq, ?_⟩
  rw [sq_sqrt (sqrt_nonneg L)]
  have hu : x ≤ sqrt (sqrt L) := (le_self_pow₀ hx1 (by decide : 110 ≠ 0)).trans hq
  have hv := le_self_pow₀ (hx1.trans hu) (by decide : 2 ≠ 0)
  rw [sq_sqrt (sqrt_nonneg L)] at hv
  have hr := hx.trans (hu.trans hv)
  exact (mul_le_mul_of_nonneg_right hr (sqrt_nonneg _)).trans
    (by rw [← sq,sq_sqrt hL.le])

theorem growth_late {θ : ℝ} (hθ : θ ≤ 1/10000000) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T →
      (j:ℝ)^20 ≤ log (log T) → log (log T) ≤ 2*(j:ℝ)^20 →
      let L := log T
      let K := exp (sqrt (sqrt L))
      Size j (3*L) ∧ (j:ℝ)^110 * (T:ℝ)^θ ≤ T ∧ exp ((j:ℝ)^110) ≤ K ∧
        K ≤ exp ((3*L/1000)/1000) ∧ C ≤ L ∧ L^3 ≤ K ∧
        K^(j^25) * (2*Real.pi * (T:ℝ)^θ) ≤ exp ((3*L/1000)/1000) := by
  have hnat : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop (exp 20020)),
    hnat.eventually (eventually_ge_atTop 1000000),
    hnat.eventually (eventually_ge_atTop C)] with j hj hj' hjC
  intro T hT hlo hhi
  have ht : 1 < (T:ℝ) := by exact_mod_cast (show 1 < T by omega)
  have ht0 := zero_lt_one.trans ht
  let L := log T
  let Q := sqrt (sqrt L)
  have hL : 0 < L := log_pos ht
  have h1 : 1 ≤ (j:ℝ) := by linarith only [hj']
  obtain ⟨hq,hb⟩ : (j:ℝ)^110 ≤ Q ∧ 1000000*Q^2 ≤ L := scale_growth hj' hL hlo
  have hjq : (j:ℝ) ≤ Q := (le_self_pow₀ h1 (by decide : 110 ≠ 0)).trans hq
  have hqs : Q ≤ Q^2 := le_self_pow₀ (h1.trans hjq) (by decide : 2 ≠ 0)
  have hpow : θ * L ≤ L/10000000 := by
    linarith only [mul_le_mul_of_nonneg_right hθ hL.le]
  refine ⟨⟨hj,balance_growth hj',?_,?_⟩,?_,exp_le_exp.mpr hq,
    exp_le_exp.mpr ?_,?_,?_,?_⟩
  · linarith only [hq,hqs,hb,hL]
  · rw [log_mul (by norm_num) hL.ne']
    have ha : 3 ≤ (j:ℝ)^20 := by
      linarith only [hj',le_self_pow₀ h1 (by decide : 20 ≠ 0)]
    linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 3),ha,hhi]
  · apply (log_le_log_iff (by positivity) ht0).mp
    rw [log_mul (by positivity) (by positivity),log_rpow ht0]
    change log ((j:ℝ)^110) + θ * L ≤ L
    linarith only [log_le_self (by positivity : 0 ≤ (j:ℝ)^110),hq,hqs,hb,hpow,hL]
  · linarith only [hb,hqs,hL]
  · linarith only [hjC,hjq,hqs,hb,hL]
  · apply (log_le_iff_le_exp (by positivity : 0 < L^3)).mp
    rw [log_pow]
    push_cast
    have hs : 6*(j:ℝ)^20 ≤ (j:ℝ)^110 := by
      have hmul := mul_le_mul_of_nonneg_right (show 6 ≤ (j:ℝ) by linarith only [hj'])
        (by positivity : 0 ≤ (j:ℝ)^20)
      rw [← pow_succ'] at hmul
      exact hmul.trans (pow_le_pow_right₀ h1 (by decide))
    linarith only [hs,hq,hhi]
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp,
    log_mul (by positivity) (by positivity),log_rpow ht0,Nat.cast_pow]
  have hmul := mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ h1 (by decide : 25 ≤ 110)).trans hq)
    (show 0 ≤ Q by unfold Q; positivity)
  rw [← sq] at hmul
  have hπ : log (2*Real.pi) ≤ Q^2 := by
    linarith only [log_le_self (by positivity : 0 ≤ 2*Real.pi),pi_lt_four,hj',hjq,hqs]
  linarith only [hmul,hπ,hpow,hb,hL]

end
end NineCM.Low

end

section

/-!
Both bands are cut from the degree-one prime ideals. Removing every
prime divisor of a short nonzero displacement costs at most two in
the second Mertens sum.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open NineCM.Field
open Mid (Label family residues)

def strip (j r : ℕ) (i : Fin 3) (D : Finset Label) :=
  oneDegreeBand NineCM.Field.K ((j:ℝ)^r) ((j:ℝ)^(r+1+gainPow i)) \ D

def Bands (j T : ℕ) :=
  (∀ i, Series j T i (mainSize j i) (strip j 22 i ∅)) ∧
    ∀ i (D : Finset Label), (D.card:ℝ) ≤ exp ((j:ℝ)^42) →
      Series j T i (auxSize j i) (strip j 42 i D)

variable {j T r : ℕ} {C R : ℝ}

theorem strip_series (hT : 2 ≤ T) (h : Size j (3*log T))
    (hC : C + 2 ≤ log j)
    (hr : ∀ s, (j:ℝ)^r ≤ s →
      |(∑ P ∈ oneDegreeBand NineCM.Field.K ((j:ℝ)^r) s, 1 / ((P.absNorm:ℝ)-1)) -
        log (s/(j:ℝ)^r)| ≤ C)
    (h₁ : 22 ≤ r) (h₂ : r ≤ 42)
    (i : Fin 3) (D : Finset Label) (hd : (D.card:ℝ) ≤ exp ((j:ℝ)^r)) :
    Series j T i ((j:ℝ)^(r+1+gainPow i)) (strip j r i D) := by
  let a := (j:ℝ)^r
  let b := (j:ℝ)^(r+1+gainPow i)
  let A := oneDegreeBand NineCM.Field.K a b
  have ht : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hl : (j:ℝ)^22 ≤ a := pow_le_pow_right₀ h.one h₁
  have hm : a ≤ b := pow_le_pow_right₀ h.one (by omega)
  have hu : b ≤ (j:ℝ)^105 := pow_le_pow_right₀ h.one (by have := gain_bounds i; omega)
  have hh : b ≤ log T := by
    have hh' := hu.trans (pow_le_pow_right₀ h.one (show 105 ≤ 110 by decide))
    have hp : 0 ≤ (j:ℝ)^110 := by positivity
    linarith only [hh',h.budget,hp]
  have hs : strip j r i D ⊆ A := sdiff_subset
  have hp : ∀ P ∈ strip j r i D, Prime P := fun P hP => Sieve.band_prime (hs hP)
  have hcost := abs_le.mp (hr b hm)
  have he : log (b/(j:ℝ)^r) = ((gainPow i:ℝ)+1) * log j := by
    have hx := h.pos
    unfold b
    rw [log_div (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    ring
  rw [he] at hcost
  have hhi : sieveB (family (strip j r i D)) ≤
      ∑ P ∈ A, 1/((P.absNorm:ℝ)-1) := by
    rw [Mid.family_mass hp]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ hP _ =>
      (one_div_pos.mpr (sub_pos.mpr (Sieve.norm_one (Sieve.band_prime hP)))).le)
  have hlo : (∑ P ∈ A, 1/((P.absNorm:ℝ)-1)) ≤ sieveB (family (strip j r i D))+2 := by
    rw [Mid.family_mass hp]
    exact Fock.remove_band_weight D hd
  refine ⟨?_,?_,?_,?_,hl.trans hm,hu⟩
  · intro P hP
    have hh' := ((mem_oneDegreeBand NineCM.Field.K).mp (hs hP)).2.2
    exact ⟨hp P hP,Nat.cast_le.mp (hh'.trans ((exp_le_exp.mpr hh).trans_eq (exp_log ht)))⟩
  · intro P hP
    obtain ⟨_,h₃,h₄⟩ := (mem_oneDegreeBand NineCM.Field.K).mp (hs hP)
    have hpos := Sieve.norm_pos (hp _ hP)
    exact ⟨hl.trans ((le_log_iff_exp_le hpos).mpr h₃.le),(log_le_iff_le_exp hpos).mpr h₄⟩
  · unfold A a at hlo
    linarith only [hlo,hcost.1,hC]
  · unfold A a at hhi
    linarith only [hhi,hcost.2,hC]

theorem bands_late : ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → Size j (3*log T) → Bands j T := by
  obtain ⟨C,_,h⟩ := Sieve.mertens_selCost
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (eventually_ge_atTop R),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (C+2))] with j hj hj' T hT hL
  have ha (r : ℕ) (h₁ : 22 ≤ r) (h₂ : r ≤ 42) :=
    strip_series (r:=r) hT hL hj' (hR _ (hj.trans (le_self_pow₀ hL.one (by omega :
      r ≠ 0)))) h₁ h₂
  exact ⟨fun i => ha 22 le_rfl (by decide) i ∅ (by simp [exp_pos _ |>.le]),
    ha 42 (by decide) le_rfl⟩


end
end NineCM.Low

end

section

/-!
The union of ideal divisors is taken over all short words, not only
over a fixed even moment. The reciprocal weight lost is negligible
already at the bottom endpoint of the second band.
-/

namespace NineCM.Low
open Finset Real Seven Cubic81.Small Cubic81.Creation NineCM.Edge
open scoped Classical BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
open Filter
open NineCM.Field
open Mid (Label family residues)
open Orders
open Mid (avoidWords wordVal word_eq)

variable {T N n j : ℕ} {L R : ℝ} {U : Finset Triple} {z : Triple}

def allDivisors (z : Triple) (U : Finset Triple) (j : ℕ) :=
  (range (202*j^21+1)).biUnion (avoidWords z U)

theorem short_charge (h : Size j L) :
    ((202*j^21+1:ℕ):ℝ) * (L^3)^(202*j^21) * L^2 ≤ exp ((j:ℝ)^42) := by
  have hl : 1 ≤ L := by linarith only [h.largeL]
  have hs := log_nonneg hl
  have hp : 0 < L := by linarith
  push_cast
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_one_le_exp (202*(j:ℝ)^21)) (by positivity : 0 ≤ (L^3)^(202*j^21)))
    (by positivity : 0 ≤ L^2)).trans
  have eh (n : ℕ) : L^n = exp (n*log L) := by rw [exp_nat_mul,exp_log hp]
  rw [eh 3,eh 2,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  push_cast
  have hh : log L ≤ 3*(j:ℝ)^41 :=
    h.bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 20 ≤ 41))
      (by norm_num))
  have h₁ : (j:ℝ)^21 * log L ≤ 3*(j:ℝ)^41 := by
    apply (mul_le_mul_of_nonneg_left h.bound (by positivity : 0 ≤ (j:ℝ)^21)).trans
    rw [mul_left_comm,← pow_add]
  have h₂ := pow_le_pow_right₀ h.one (by decide : 21 ≤ 41)
  rw [pow_succ (j:ℝ) 41]
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_left h.x (pow_nonneg h.pos.le 41),
    pow_nonneg h.pos.le 41]

theorem word_length (h : Size j L) : 202*j^21 ≤ j^110 := by
  have hx : 202 ≤ j := by exact_mod_cast (by linarith only [h.x] : (202:ℝ) ≤ j)
  apply (Nat.mul_le_mul_right _ hx).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem word_fits (h : Size j L) (hr : 0 ≤ R) (hR : (j:ℝ)^110 * R ≤ T)
    (hn : n ≤ 202*j^21) : (n:ℝ)*R ≤ T := by
  apply le_trans _ hR
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn.trans (word_length h)) hr

def Few (T : ℕ) :=
  ∀ x : Triple, x ≠ 0 → ‖x‖ ≤ T →
    ((primeDivisors (ofTriple x)).card:ℝ) ≤ (3*log T)^2

theorem all_divisors_le (h : Size j (3*log T)) (hU : (U.card:ℝ) ≤ (3*log T)^3)
    (hu : ∀ u ∈ U, ‖NineCM.prod u z‖ ≤ R)
    (hr : 0 ≤ R) (hR : (j:ℝ)^110 * R ≤ T) (hf : Few T) :
    ((allDivisors z U j).card:ℝ) ≤ exp ((j:ℝ)^42) := by
  unfold allDivisors
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply le_trans _ (short_charge h)
  rw [mul_assoc]
  let f := ((3*log T)^3)^(202*j^21) * (3*log T)^2
  apply le_trans (b:=∑ _ ∈ range (202*j^21+1), f)
  · refine sum_le_sum fun n hn => ?_
    have hk : n ≤ 202*j^21 := Nat.le_of_lt_succ (mem_range.mp hn)
    apply (Mid.avoid_card z hu (word_fits h hr hR hk) hf).trans
    have hs : 1 ≤ 3 * log T := by linarith only [h.largeL]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hU n).trans
      (pow_le_pow_right₀ (one_le_pow₀ hs) hk)) (sq_nonneg _)
  rw [sum_const,card_range,nsmul_eq_mul]

theorem clean_of_strip (i : Fin 3) {P : Label}
    (h : P ∈ strip j 42 i (allDivisors z U j)) (hn : n ≤ 202*j^21) :
    P ∉ avoidWords z U n := by
  intro he
  exact (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨n,mem_range.mpr (Nat.lt_succ_of_le hn),he⟩)


end
end NineCM.Low

end
