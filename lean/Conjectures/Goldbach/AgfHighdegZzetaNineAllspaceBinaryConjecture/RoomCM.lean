import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.OrderTails
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.LabelsCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PiecesCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.ScalarTransfer

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from ScalarTransfer in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

namespace NineCM.Fock
open Filter Finset Real NineCM.Field Fejer Mid Orders
open Seven (oneDegreeBand mem_oneDegreeBand mertens_oneDegreeBand)
open scoped Classical BigOperators Topology
noncomputable section

/-! Prime labels of large order and the cost of deleting a thin set. -/

theorem remove_band_cost {r s : ℝ} {c : ℝ} (hc : 0 ≤ c)
    (g : Ideal O → ℝ) (hg : ∀ P, Prime P → g P ≤ c/(P.absNorm:ℝ))
    (D : Finset (Ideal O)) (h : (D.card:ℝ) ≤ exp r) :
    (∑ P ∈ oneDegreeBand K r s, g P) ≤ (∑ P ∈ oneDegreeBand K r s \ D, g P) + c := by
  let A := oneDegreeBand K r s
  have hh := sum_sdiff (f := g) (show A ∩ D ⊆ A from inter_subset_left)
  rw [sdiff_inter_self_left] at hh
  have hu : (∑ P ∈ A ∩ D, g P) ≤ c := by
    calc
      _ ≤ ∑ _P ∈ A ∩ D, c/exp r := sum_le_sum fun P hP =>
        (hg P (Sieve.band_prime (mem_inter.mp hP).1)).trans
          (div_le_div_of_nonneg_left hc (exp_pos r)
            ((mem_oneDegreeBand K).mp (mem_inter.mp hP).1).2.1.le)
      _ = ((A ∩ D).card:ℝ)/exp r * c := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right ((div_le_one (exp_pos _)).mpr
        ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans h)) hc
      _ = _ := one_mul _
  exact hh.symm.le.trans (add_le_add le_rfl hu)

theorem remove_band_weight {r s : ℝ} (D : Finset (Ideal O)) (h : (D.card:ℝ) ≤ exp r) :
    (∑ P ∈ oneDegreeBand K r s, 1/((P.absNorm:ℝ)-1)) ≤
      (∑ P ∈ oneDegreeBand K r s \ D, 1/((P.absNorm:ℝ)-1)) + 2 :=
  remove_band_cost (by norm_num : (0:ℝ) ≤ 2) _ (fun _ hp => Sieve.cost_le_twice hp) D h

theorem remove_band {r s : ℝ} (D : Finset (Ideal O)) (h : (D.card:ℝ) ≤ exp r) :
    (∑ P ∈ oneDegreeBand K r s, 1/(P.absNorm:ℝ)) ≤
      (∑ P ∈ oneDegreeBand K r s \ D, 1/(P.absNorm:ℝ)) + 1 :=
  remove_band_cost zero_le_one _ (fun _ _ => le_rfl) D h

theorem label_volume {J : Finset (Ideal O)} {s : ℝ} (hs : 12 ≤ s)
    (hp : ∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ exp s)
    (hm : (∑ P ∈ J, 1/(P.absNorm:ℝ)) ≤ 2 * s) :
    (Fintype.card (LabelSpace J):ℝ) ≤ exp (exp (2*s)) := by
  have hs' : 0 < s := by linarith
  have hc : (J.card:ℝ) ≤ 2*s*exp s := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hm (exp_pos s).le)
    rw [sum_mul,show (J.card:ℝ) = J.card • (1:ℝ) by rw [nsmul_eq_mul,mul_one]]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    rw [one_div,inv_mul_eq_div]
    exact (one_le_div (Sieve.norm_pos (hp P hP).1)).mpr (hp P hP).2
  have h2 : 2*s^2 ≤ exp s := by
    have h := pow_div_factorial_le_exp s hs'.le 3
    norm_num [Nat.factorial] at h
    linarith only [h,mul_le_mul_of_nonneg_right hs (sq_nonneg s)]
  rw [label_card (fun P hP => (hp P hP).1),Nat.cast_prod]
  calc
    _ ≤ ∏ _P ∈ J, exp s := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => (hp P hP).2)
    _ = exp ((J.card:ℝ) * s) := by rw [prod_const,exp_nat_mul]
    _ ≤ exp (exp (2*s)) := by
      rw [exp_le_exp,two_mul,exp_add]
      apply (mul_le_mul_of_nonneg_right hc hs'.le).trans
      rw [show 2*s*exp s*s = 2*s^2 * exp s by ring]
      exact mul_le_mul_of_nonneg_right h2 (exp_pos s).le

theorem order_turn {P : Ideal O} (hp : Prime P) :
    let _ := wordField P hp
    orderOf ((wordResidue P hp).map (unitVec turn)) = orderOf (residueUnit P turn) := by
  change orderOf (Ideal.Quotient.mk (checked P) (ofTriple (unitVec turn))) = _
  rw [checked_eq hp,unitVec_eval,← residueUnit_val,orderOf_units]

def small_forbidden (z : Triple) (j : ℕ) :=
  primeDivisors (ofTriple z) ∪ smallOrderPrimes (j^1000)

theorem small_avoid {z : Triple} (hz : z ≠ 0) {P : Ideal O} {j : ℕ}
    (hp : Prime P) (hP : P ∉ small_forbidden z j) :
    let _ := wordField P hp
    (wordResidue P hp).map z ≠ 0 ∧ j^1000 ≤ orderOf ((wordResidue P hp).map (unitVec turn)) := by
  let _ := wordField P hp
  have hx : ofTriple z ≠ 0 := fun he => hz (ofTriple_inj (he.trans (map_zero ofTriple).symm))
  have hpi := Ideal.isPrime_of_prime hp
  constructor
  · change localMap P z ≠ 0
    intro he
    exact hP (mem_union_left _ ((mem_primeDivisors hx).mpr ⟨hpi,(localMap_zero hp z).mp he⟩))
  rw [order_turn hp]
  exact le_of_not_ge fun ho => hP (mem_union_right _ (mem_smallOrderPrimes hpi hp.ne_zero ho))

theorem small_forbidden_le (z : Triple) :
    ∀ᶠ j : ℕ in atTop, ((small_forbidden z j).card:ℝ) ≤ exp (20000*log j) := by
  let B := (primeDivisors (ofTriple z)).card
  filter_upwards [eventually_ge_atTop (B+18)] with j hj
  have hj' : 1 ≤ j := by omega
  have hj'' : 0 < (j:ℝ) := by exact_mod_cast hj'
  have hc : (small_forbidden z j).card ≤ B + 18 * (j^1000)^2 :=
    (card_union_le _ _).trans (Nat.add_le_add_left (smallOrderPrimes_card _) _)
  rw [← pow_mul,show (1000:ℕ)*2=2000 by decide] at hc
  have h1 : 1 ≤ j^2000 := one_le_pow₀ hj'
  have h2 : (small_forbidden z j).card ≤ j^20000 := by
    calc
      _ ≤ B + 18 * j^2000 := hc
      _ ≤ (B + 18) * j^2000 := by
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h1) _
      _ ≤ j * j^2000 := Nat.mul_le_mul_right _ hj
      _ = j^(2000+1) := (pow_succ' j 2000).symm
      _ ≤ j^20000 := pow_le_pow_right₀ hj' (show (2000+1:ℕ) ≤ 20000 by decide)
  rw [show (20000:ℝ) = ((20000:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hj'',← Nat.cast_pow]
  exact Nat.cast_le.mpr h2

end
end NineCM.Fock

end

section

/-!
The logarithmic window admits the low-frequency word and fibre lengths.
The constants below are uniform in the choice of a piece at this scale.
-/

open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Low

variable {L b : ℝ} {A j q N : ℕ}

private lemma room_poly (d : ℕ) (D : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ L : ℝ, 0 < L → (j:ℝ)^20 ≤ log L → D*(j:ℝ)^d ≤ L := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop (R := ℝ)
    |>.eventually ((tendsto_exp_div_pow_atTop d).eventually (eventually_ge_atTop D))]
    with j hj h L hL hl
  have h₁ : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₂ : (j:ℝ) ≤ (j:ℝ)^20 := le_self_pow₀ h₁ (by decide)
  rw [le_div_iff₀ (by positivity)] at h
  exact h.trans ((exp_le_exp.mpr (h₂.trans hl)).trans_eq (exp_log hL))

private lemma room_gap (hj : 3 ≤ (j:ℝ)) (hL : 20000001 ≤ L)
    (hn : 12*(j:ℝ)^110 ≤ L) (hl : log L ≤ 2*(j:ℝ)^20)
    (hq : (q:ℝ) ≤ 20*L) :
    log (Cubic81.Word.gapSize (j^110) q) ≤ ((j^22:ℕ):ℝ) := by
  have h₁ : 4*((j^110:ℕ):ℝ)+8 ≤ L := by
    push_cast
    linarith only [hL,hn]
  have h₂ : Cubic81.Word.ratio q ≤ L^2 := by
    unfold Cubic81.Word.ratio
    nlinarith only [hq,hL]
  have hh : Cubic81.Word.gapSize (j^110) q ≤ L^3 :=
    (mul_le_mul h₁ h₂ (by unfold Cubic81.Word.ratio; positivity) (by positivity)).trans_eq (by ring)
  refine (log_le_log (Cubic81.Word.gapScale _ _).pos hh).trans ?_
  rw [log_pow]
  push_cast
  calc
    _ ≤ 6*(j:ℝ)^20 := by linarith only [hl]
    _ ≤ (j:ℝ)^2*(j:ℝ)^20 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hj]) (by positivity)
    _ = _ := by ring

private lemma room_population (hA : 400 ≤ (A:ℝ)*b)
    (hu : (q:ℝ) ≤ 20*L) (hl : b*L^2 ≤ (N:ℝ)) :
    q^2 ≤ A*N := by
  have h : (q:ℝ)^2 ≤ (A:ℝ)*N := by
    calc
      _ ≤ (20*L)^2 := by gcongr
      _ = 400 * L^2 := by ring
      _ ≤ A*b * L^2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
      _ = A*(b * L^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  exact_mod_cast h

private lemma room_diameter (hb : 0 < b) (hl : b*L^2 ≤ (N:ℝ))
    (hu : N ≤ Cubic81.Word.width 0 * q^2) : (√b/110)*L ≤ q := by
  have hN : (N:ℝ) ≤ 11979*(q:ℝ)^2 := by
    change N ≤ 11979*q^2 at hu
    exact_mod_cast hu
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hb.le]
  linarith only [hl,hN,sq_nonneg (q:ℝ)]

private lemma room_price (hj : 36000 ≤ j) (ha : A ≤ j) :
    (Cubic81.Word.width (j^22))^30 * (2*(j^110+1))^20 * (j^110+2)^5 * A^5 ≤ j^6110 := by
  have hj' : 1 ≤ j := by omega
  have hx : 1 ≤ j^110 := Nat.one_le_pow 110 j (by omega)
  have hw : Cubic81.Word.width (j^22) ≤ j^111 := by
    unfold Cubic81.Word.width
    have hy : j^22 ≤ j^110 := Nat.pow_le_pow_right hj' (by decide)
    rw [pow_succ]
    exact le_trans (by omega : 11979*(2*j^22+1) ≤ j^110*36000) (Nat.mul_le_mul_left _ hj)
  have hn : 2*(j^110+1) ≤ j^111 := by
    rw [pow_succ]
    exact le_trans (by omega : 2*(j^110+1) ≤ j^110*36000) (Nat.mul_le_mul_left _ hj)
  have hm : j^110+2 ≤ j^111 := by omega
  calc
    _ ≤ (j^111)^30 * (j^111)^20 * (j^111)^5 * j^5 := by gcongr
    _ = _ := by ring

private lemma room_fibre (hj : 1 ≤ j) (ha : 33275*A*3^6 ≤ j) :
    33275*A*(j^110+2)^6 ≤ j^1000 := by
  have hx : 1 ≤ j^110 := Nat.one_le_pow 110 j (by omega)
  calc
    _ ≤ 33275*A*(3*j^110)^6 := by gcongr; omega
    _ = (33275*A*3^6)*j^660 := by ring
    _ ≤ j*j^660 := by gcongr
    _ = j^661 := by rw [mul_comm, ← pow_succ]
    _ ≤ _ := pow_le_pow_right₀ hj (by decide : 661 ≤ 1000)

theorem room_late (hb : 0 < b) (t : ℝ) (u : Cubic81.Triple) :
    ∀ᶠ j : ℕ in atTop, ∀ T : ℕ, 2 ≤ T →
      (j:ℝ)^20 ≤ log (log T) → log (log T) ≤ 2*(j:ℝ)^20 →
      ∀ {C η θ : ℝ} {z γ : Triple} {q : ℕ} {U : Finset Triple},
        Piece t b C η θ z T q γ U →
        Cubic81.Word.Budget (j^110) q (j^22) (Fintype.card U) ∧
        (j^110+2)^6 * (33275*q^2) ≤ Fintype.card U * j^1000 ∧
        ∀ i, 2*((j^1000:ℕ):ℝ)*|Cubic81.Word.logAt t i u| ≤ q := by
  let A := ⌈400/b⌉₊
  let c := √b / 110
  have hc : 0 < c := by unfold c; positivity
  have hA : 400 ≤ (A:ℝ)*b := (div_le_iff₀ hb).mp (Nat.le_ceil _)
  have hu := eventually_all.mpr fun i => room_poly 1000 (2*|Cubic81.Word.logAt t i u|/c)
  filter_upwards [eventually_ge_atTop 36000, eventually_ge_atTop A,
    eventually_ge_atTop (33275*A*3^6), room_poly 0 20000001, room_poly 110 12,
    room_poly 6110 (1/c), hu]
    with j hj ha ha' hL hn hp hshift T hT hlo hhi C η θ z γ q U H
  have hL' : 0 < log T := log_pos (by exact_mod_cast (show 1 < T by omega))
  have h₁ : 3 ≤ (j:ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
  have h₂ : 20000001 ≤ log T := by simpa using hL _ hL' hlo
  have hx : b*(log T)^2 ≤ (Fintype.card U:ℝ) := by simpa using H.lower
  have hN := room_population hA H.q_le hx
  have hq : c*log T ≤ (q:ℝ) :=
    room_diameter hb hx (H.window.total_bound (s:=0) H.scale.1)
  have hs := hp _ hL' hlo
  rw [div_mul_eq_mul_div,div_le_iff₀ hc,one_mul,mul_comm (log _)] at hs
  have hq' : j^6110 ≤ q := by exact_mod_cast (hs.trans hq)
  refine ⟨Cubic81.Word.Budget.of_size H.scale.1 (room_gap h₁ h₂ (hn _ hL' hlo) hhi H.q_le)
      hN ((room_price hj ha).trans hq'),
    Cubic81.Word.fiber_room hN (room_fibre (by omega) ha'), ?_⟩
  intro i
  have hh := hshift i _ hL' hlo
  rw [div_mul_eq_mul_div, div_le_iff₀ hc,mul_comm (log _)] at hh
  push_cast
  exact le_trans (by ring_nf; exact le_rfl) (hh.trans hq)

end NineCM.Low

end
end
