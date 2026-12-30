import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Fiber
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Gcd

-- We use the Sun24ExceptionalSet11Part16 occurrence formula and divisor
-- estimate by allezgavin.
open Finset S24
open scoped Classical
namespace HalfSun
noncomputable section

variable {q : ℕ} [NeZero q]

private def pulse (e : ZMod q → ℂ) (x : ZMod q) : EuclideanSpace ℂ (ZMod q) :=
  WithLp.toLp 2 (fun y => ∑ c ∈ (Finset.univ : Finset (ZMod q)ˣ).filter
    (fun c : (ZMod q)ˣ => (c:ZMod q)^4 * x = y), e c)

private lemma pulse_sq (hc : q.Coprime (6*577)) (e : ZMod q → ℂ) (x : ZMod q) :
    ‖pulse e x‖^2 ≤ ((x.val.gcd q : ℕ):ℝ) * (q.divisors.card:ℝ)^2 * mass e := by
  let U := (Finset.univ : Finset (ZMod q)ˣ)
  let f (c : (ZMod q)ˣ) := (c:ZMod q)^4 * x
  let K := ((x.val.gcd q : ℕ):ℝ) * (q.divisors.card:ℝ)^2
  have hu : (∑ c ∈ U, ‖e c‖^2) ≤ mass e := by
    let v (c : (ZMod q)ˣ) := (c:ZMod q)
    calc
      _ = ∑ t ∈ U.image v, ‖e t‖^2 := (sum_image (f := fun t => ‖e t‖^2)
        (show Set.InjOn v U from fun _ _ _ _ h => Units.ext h)).symm
      _ ≤ mass e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  rw [EuclideanSpace.norm_sq_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (show 0 ≤ K by unfold K; positivity))
  have hm : (U : Set (ZMod q)ˣ).MapsTo f (univ : Finset (ZMod q)) := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  apply sum_le_sum
  intro y _
  let F := U.filter (fun c => f c = y)
  have hF : (F.card:ℝ) ≤ K := by
    unfold K
    exact_mod_cast fiber_units q hc x y
  change ‖∑ c ∈ F, e c‖^2 ≤ _
  calc
    _ ≤ (∑ c ∈ F, ‖e c‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
    _ ≤ (F.card:ℝ) * ∑ c ∈ F, ‖e c‖^2 :=
      sq_sum_le_card_mul_sum_sq (s := F) (f := fun c => ‖e c‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right hF (by positivity)

private lemma pulse_bound (hc : q.Coprime (6*577)) (e : ZMod q → ℂ) (n : ℕ) :
    ‖pulse e (n:ZMod q)‖ ≤ Real.sqrt (Nat.gcd n q) *
      ((q.divisors.card:ℝ) * Real.sqrt (mass e)) := by
  have hg : Nat.gcd (n:ZMod q).val q = Nat.gcd n q := by
    rw [ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
  have hm : 0 ≤ mass e := by unfold mass; positivity
  have hh := pulse_sq hc e (n:ZMod q)
  rw [hg] at hh
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,mul_pow,
    Real.sq_sqrt (by positivity),Real.sq_sqrt hm,← mul_assoc]
  exact hh

private def pulseSum (e : ZMod q → ℂ) (B : Finset (ℕ × ℕ)) : EuclideanSpace ℂ (ZMod q) :=
  ∑ z ∈ B, pulse e (F0 z.1 z.2)

private lemma pulseSum_bound (hc : q.Coprime (6*577)) (e : ZMod q → ℂ) (Y : ℕ)
    (B : Finset (ℕ × ℕ)) (hB : B ⊆ range (Y+1) ×ˢ range (Y+1)) :
    ‖pulseSum e B‖ ≤
      (∑ z ∈ range (Y+1) ×ˢ range (Y+1), Real.sqrt (Nat.gcd (F0 z.1 z.2) q)) *
      ((q.divisors.card:ℝ) * Real.sqrt (mass e)) := by
  rw [sum_mul]
  refine le_trans (norm_sum_le ..) ?_
  exact le_trans (sum_le_sum fun z _ => pulse_bound hc e (F0 z.1 z.2))
    (sum_le_sum_of_subset_of_nonneg hB (by intros; positivity))

private lemma shift_iff (c : (ZMod q)ˣ) (n : ℕ) (y : ZMod q) :
    (c:ZMod q)^4 * n = y ↔ n % q =
      (((↑c⁻¹ : ZMod q)^4 * y).val % q) := by
  rw [← ZMod.natCast_eq_natCast_iff',ZMod.natCast_zmod_val]
  constructor
  · intro h
    rw [← h,← mul_assoc,← mul_pow,Units.inv_mul,one_pow,one_mul]
  · intro h
    rw [h,← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]

private lemma pulseSum_eval (e : ZMod q → ℂ) (B : Finset (ℕ × ℕ)) (y : ZMod q) :
    pulseSum e B y = ∑ c : (ZMod q)ˣ,
      e c * (occur B q (((↑c⁻¹ : ZMod q)^4 * y).val) : ℂ) := by
  unfold pulseSum
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp only [pulse,WithLp.ofLp_toLp,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp_rw [shift_iff]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

private lemma mass_eq (e : ZMod q → ℂ) (B : Finset (ℕ × ℕ)) :
    mass (mix e (raw q B)) =
      ‖pulseSum e B - ((B.card:ℂ)/(q:ℂ)^2) • pulseSum e (range q ×ˢ range q)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,mass]
  apply sum_congr rfl
  intro y _
  rw [PiLp.sub_apply,PiLp.smul_apply,pulseSum_eval,pulseSum_eval,smul_eq_mul,
    mul_sum,← sum_sub_distrib,mix]
  congr 2
  apply sum_congr rfl
  intro c _
  rw [raw,V_eq]
  unfold rho occur
  ring

private lemma sizeB {Y : ℕ} (hY : 1 ≤ Y) {B : Finset (ℕ × ℕ)}
    (hB : B ⊆ range (Y+1) ×ˢ range (Y+1)) :
    (B.card:ℝ) ≤ 4*(Y:ℝ)^2 := by
  have hh := card_le_card hB
  rw [card_product,card_range] at hh
  exact_mod_cast (show B.card ≤ 4*Y^2 from hh.trans (by nlinarith))

private lemma pulse_control {Y : ℕ} (hY : 1 ≤ Y) (hc : q.Coprime (6*577))
    (hqY : q ≤ Y^2) {B : Finset (ℕ × ℕ)} (hB : B ⊆ range (Y+1) ×ˢ range (Y+1))
    (e : ZMod q → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ Z : ℕ, 1 ≤ Z → q ≤ Z^2 →
      (∑ z ∈ range (Z+1) ×ˢ range (Z+1), Real.sqrt (Nat.gcd (F0 z.1 z.2) q)) ≤
        R * (Z:ℝ)^2) :
    mass (mix e (raw q B)) ≤
      (5 * R * (q.divisors.card:ℝ) * (Y:ℝ)^2 * Real.sqrt (mass e))^2 := by
  let K := (q.divisors.card:ℝ) * Real.sqrt (mass e)
  have hK : 0 ≤ K := by unfold K; positivity
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 := (pulseSum_bound hc e Y B hB).trans
    (mul_le_mul_of_nonneg_right (hb Y hY hqY) hK)
  have hs : range q ⊆ range (q+1) := range_mono (by omega)
  have h2 := (pulseSum_bound hc e q _ (product_subset_product hs hs)).trans
    (mul_le_mul_of_nonneg_right (hb q hq (by nlinarith)) hK)
  have h3 : ‖(B.card:ℂ)/(q:ℂ)^2‖ * ‖pulseSum e (range q ×ˢ range q)‖ ≤
      4*(Y:ℝ)^2 * (R*K) := by
    rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) ?_
    rw [show (B.card:ℝ) / (q:ℝ)^2 * (R * (q:ℝ)^2 * K) = (B.card:ℝ) * (R*K)
      by field_simp]
    exact mul_le_mul_of_nonneg_right (sizeB hY hB) (by positivity)
  rw [mass_eq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul]
  refine (add_le_add h1 h3).trans ?_
  unfold K
  exact le_of_eq (by ring)

theorem high (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (q Y : ℕ) [NeZero q], 1 ≤ Y → q.Coprime (6*577) → q ≤ Y^2 →
    ∀ (B : Finset (ℕ×ℕ)), B ⊆ range (Y+1) ×ˢ range (Y+1) →
    ∀ e : ZMod q → ℂ, mass (mix e (raw q B)) ≤ C*(q:ℝ)^ε*(Y:ℝ)^4 * mass e := by
  obtain ⟨A,hA,hb⟩ := gcd_weight (ε/4) (by positivity)
  obtain ⟨D,hD,hd⟩ := S24Cone.bxDivisorBound (show 0 < ε/4 by positivity)
  refine ⟨(5*A*D)^2,by positivity,fun q Y _ hY hc hqY B hB e => ?_⟩
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hm : 0 ≤ mass e := by unfold mass; positivity
  have h := pulse_control hY hc hqY hB e (A*(q:ℝ)^(ε/4)) (by positivity)
    (fun Z hZ hh => hb q Z hZ hq hh hc)
  refine h.trans ?_
  calc
    _ ≤ (5 * (A*(q:ℝ)^(ε/4)) * (D*(q:ℝ)^(ε/4)) * (Y:ℝ)^2 *
          Real.sqrt (mass e))^2 := by
      gcongr
      exact hd q (NeZero.ne q)
    _ = (5*A*D)^2 * ((q:ℝ)^(ε/4))^4 * (Y:ℝ)^4 * (Real.sqrt (mass e))^2 := by ring
    _ = _ := by
      rw [Real.sq_sqrt hm,← Real.rpow_mul_natCast (by positivity)]
      norm_num

end
end HalfSun
