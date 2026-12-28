import Mathlib

import Conjectures.EdgePublic.HcShellIntegralsAndStrongTruncation

open MeasureTheory
open scoped ENNReal


namespace Shell148

theorem shellPowerGeomSummable (q a r : ℝ) (hq : 1 < q) (hr : 0 < r) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ a * q ^ (-r * (n : ℝ))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let t : ℝ := q ^ (-r)
  have ht : 0 < t := Real.rpow_pos_of_pos hq0 _
  have hlt : ‖t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos ht]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hr)
  have hs := summable_pow_mul_geometric_of_norm_lt_one ⌈a⌉₊ hlt
  have hh := ((summable_nat_add_iff 1).2 hs).mul_right t⁻¹
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hh
  change (1 + (n : ℝ)) ^ a * q ^ (-r * (n : ℝ)) ≤
    ((↑(n + 1) : ℝ) ^ ⌈a⌉₊ * t ^ (n + 1)) * t⁻¹
  rw [Nat.cast_add_one, add_comm (n : ℝ) 1, pow_succ, ← mul_assoc, mul_inv_cancel_right₀ ht.ne',
    Real.rpow_mul_natCast hq0.le]
  have hp := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ 1 + (n : ℝ) by simp) (Nat.le_ceil a)
  rw [Real.rpow_natCast] at hp
  exact mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le _)

theorem shellPowerGeomPos (q a r : ℝ) (hq : 1 < q) (hr : 0 < r) :
    0 < ∑' n : ℕ, (1 + (n : ℝ)) ^ a * q ^ (-r * (n : ℝ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hs := shellPowerGeomSummable q a r hq hr
  apply lt_of_lt_of_le _ (hs.le_tsum 0 (fun j _ => by positivity))
  simp

theorem tailSeries (D q a r : ℝ) (hD : 0 < D) (hq : 1 < q) (ha : 0 ≤ a) (hr : 0 < r) :
    ∃ T : ℝ, 0 < T ∧ ∀ n : ℕ,
      (∑' j : ℕ, ENNReal.ofReal (D * (1 + ((n+j : ℕ):ℝ))^a * q^(-r*((n+j : ℕ):ℝ)))) ≤
      ENNReal.ofReal (T * (1+(n:ℝ))^a * q^(-r*(n:ℝ))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let f : ℕ → ℝ := fun j => (1 + (j : ℝ)) ^ a * q ^ (-r * (j : ℝ))
  have hf : Summable f := shellPowerGeomSummable q a r hq hr
  have hp : 0 < ∑' j, f j := shellPowerGeomPos q a r hq hr
  refine ⟨D * ∑' j, f j, mul_pos hD hp, ?_⟩
  intro n
  let A := D * (1 + (n : ℝ)) ^ a * q ^ (-r * (n : ℝ))
  have hA : 0 < A := by unfold A; positivity
  have hb (j : ℕ) :
      D * (1 + ((n+j : ℕ):ℝ))^a * q^(-r*((n+j : ℕ):ℝ)) ≤ A * f j := by
    have hbase : 1 + ((n+j : ℕ):ℝ) ≤ (1+(n:ℝ))*(1+(j:ℝ)) := by
      rw [Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) j)]
    calc
      _ ≤ D * ((1+(n:ℝ))*(1+(j:ℝ)))^a * q^(-r*((n+j : ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase ha) hD.le)
          (Real.rpow_nonneg hq0.le _)
      _ = A * f j := by
        unfold A f
        rw [Real.mul_rpow (by positivity) (by positivity), Nat.cast_add, mul_add,
          Real.rpow_add hq0]
        ring
  refine (tsum_le_tsum (fun j => ENNReal.ofReal_le_ofReal (hb j))).trans ?_
  have hfn (j : ℕ) : 0 ≤ A * f j := by unfold f; positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hfn (hf.mul_left A), hf.tsum_mul_left]
  apply le_of_eq
  congr 1
  unfold A
  ring

theorem lowerRate (T q a r e : ℝ) (hT : 0 < T) (hq : 1 < q) (_ha : 0 ≤ a) (he : e < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      T * (1+(n:ℝ))^a * q^(-r*(n:ℝ)) ≤ C * q^(-e*(n:ℝ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr : 0 < r - e := sub_pos.mpr he
  let f : ℕ → ℝ := fun n => (1 + (n : ℝ)) ^ a * q ^ (-(r-e) * (n : ℝ))
  have hf : Summable f := shellPowerGeomSummable q a (r-e) hq hr
  have hp : 0 < ∑' j, f j := shellPowerGeomPos q a (r-e) hq hr
  refine ⟨T * ∑' j, f j, mul_pos hT hp, ?_⟩
  intro n
  have hb : f n ≤ ∑' j, f j := hf.le_tsum n (fun j _ => by unfold f; positivity)
  calc
    _ = T * f n * q ^ (-e * (n : ℝ)) := by
      unfold f
      rw [show -r * (n : ℝ) = -(r-e) * n + (-e) * n by ring, Real.rpow_add hq0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hT.le)
      (Real.rpow_nonneg hq0.le _)

end Shell148

namespace Shell148

theorem weightedLevels {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (v : X → WithTop ℤ) (sing : X → ENNReal) (d : ℕ) (q κ σ B L δ ε : ℝ)
    (f : X → ℂ) (hq : 1 < q) (hB : 0 < B) (hL : 0 < L) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hf : Measurable f)
    (hs : ∀ (n : ℕ) x, v x ≤ ((n:ℤ):WithTop ℤ) →
      ‖f x‖ ≤ B * (1+(n:ℝ))^d * q^(σ*(n:ℝ)))
    (hl : ∀ n : ℕ, (∫⁻ x in {x:X | v x=((n:ℤ):WithTop ℤ)}, ENNReal.ofReal ‖f x‖ ∂μ) ≤
      ENNReal.ofReal (L*(1+(n:ℝ))^d*q^(-κ*(n:ℝ)))) :
    let w := fun x => if v x = ⊤ then sing x else ENNReal.ofReal (q^(δ*(((v x).untopD (0:ℤ):ℤ):ℝ)))
    let P := fun x => (ENNReal.ofReal ‖f x‖)^(1+ε) * w x
    (∀ n:ℕ, (∫⁻ x in {x:X | v x=((n:ℤ):WithTop ℤ)}, P x ∂μ) ≤
      ENNReal.ofReal (L * B^ε * (1+(n:ℝ))^((d:ℝ)*(1+ε)) * q^(-(κ-δ-σ*ε)*(n:ℝ)))) ∧
    (∫⁻ x in {x:X | v x≤((0:ℤ):WithTop ℤ)}, P x ∂μ) ≤
      ENNReal.ofReal (B^(1+ε) * (μ {x:X | v x≤((0:ℤ):WithTop ℤ)}).toReal) := by
  intro w P
  have hqp : 0 < q := lt_trans zero_lt_one hq
  have hpow : 0 ≤ 1 + ε := by positivity
  constructor
  · intro n
    let U : ℝ := B * (1+(n:ℝ))^d * q^(σ*(n:ℝ))
    have hu : 0 ≤ U := by unfold U; positivity
    let K : ENNReal := (ENNReal.ofReal U)^ε * ENNReal.ofReal (q^(δ*(n:ℝ)))
    calc
      _ ≤ ∫⁻ x in {x:X | v x=((n:ℤ):WithTop ℤ)}, ENNReal.ofReal ‖f x‖ * K ∂μ := by
        apply setLIntegral_mono (hf.norm.ennreal_ofReal.mul measurable_const)
        intro x hx
        have he : v x = ((n:ℤ):WithTop ℤ) := hx
        have hw : w x = ENNReal.ofReal (q^(δ*(n:ℝ))) := by
          simp only [w, he, WithTop.coe_ne_top, ite_false, WithTop.untopD_coe, Int.cast_natCast]
        change P x ≤ ENNReal.ofReal ‖f x‖ * K
        unfold P K
        rw [hw, ENNReal.rpow_add_of_nonneg 1 ε (by norm_num) hε, ENNReal.rpow_one,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hs n x he.le)) hε) bot_le) bot_le
      _ ≤ ENNReal.ofReal (L*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))) * K := by
        rw [lintegral_mul_const (f := fun x => ENNReal.ofReal ‖f x‖) _ hf.norm.ennreal_ofReal]
        exact mul_le_mul_of_nonneg_right (hl n) bot_le
      _ = _ := by
        unfold K
        rw [ENNReal.ofReal_rpow_of_nonneg hu hε,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hu ε),
          ← ENNReal.ofReal_mul (by positivity)]
        have hn : 0 < 1+(n:ℝ) := by positivity
        have hp : (1+(n:ℝ))^((d:ℝ)*(1+ε)) =
            (1+(n:ℝ))^d * ((1+(n:ℝ))^d)^ε := by
          rw [mul_add, mul_one, Real.rpow_add hn,
            Real.rpow_natCast, Real.rpow_natCast_mul hn.le]
        have hq' : q^(-(κ-δ-σ*ε)*(n:ℝ)) =
            q^(-κ*(n:ℝ)) * (q^(σ*(n:ℝ)))^ε * q^(δ*(n:ℝ)) := by
          rw [← Real.rpow_mul hqp.le, ← Real.rpow_add hqp, ← Real.rpow_add hqp]
          congr 1
          ring
        unfold U
        rw [hp, hq', Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hB.le (by positivity)]
        congr 1
        ring
  · let low := {x:X | v x≤((0:ℤ):WithTop ℤ)}
    calc
      _ ≤ ∫⁻ _x in low, (ENNReal.ofReal B)^(1+ε) ∂μ := by
        apply setLIntegral_mono measurable_const
        intro x hx
        have hx0 : v x ≤ ((0:ℤ):WithTop ℤ) := hx
        have hne : v x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hx0 (WithTop.coe_lt_top _))
        have hv : (v x).untopD (0:ℤ) ≤ 0 := by
          rcases WithTop.le_def.mp hx0 with htop | ⟨a,b,hab,ha,hb⟩
          · simp at htop
          have hb' : (0:ℤ) = b := WithTop.coe_eq_coe.mp hb
          rw [ha, WithTop.untopD_coe, hb']
          exact hab
        have hw : w x ≤ 1 := by
          have hv' : (((v x).untopD (0:ℤ):ℤ):ℝ) ≤ 0 := by exact_mod_cast hv
          have h := Real.rpow_le_one_of_one_le_of_nonpos hq.le
            (mul_nonpos_of_nonneg_of_nonpos hδ hv')
          simpa [w, hne] using ENNReal.ofReal_le_ofReal h
        have hnorm : ‖f x‖ ≤ B := by
          simpa using hs 0 x (by simpa using hx0)
        unfold P
        exact (mul_le_of_le_one_right bot_le hw).trans
          (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnorm) hpow)
      _ = _ := by
        rw [setLIntegral_const, ENNReal.ofReal_rpow_of_nonneg hB.le hpow,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (measure_ne_top μ _)]

end Shell148

namespace Shell148

theorem cutoffRate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : X → WithTop ℤ) (q b r K : ℝ) (W : NNReal → X → ENNReal)
    (hq : 1 < q) (hb : 0 < b) (hr : 0 < r) (hK : 0 < K)
    (hall : ∀ H, (∫⁻ x, W H x ∂μ) ≤ ENNReal.ofReal K)
    (ht : ∀ H (n:ℕ), (∫⁻ x in {x:X | ((n:ℤ):WithTop ℤ) ≤ v x}, W H x ∂μ) ≤
      ENNReal.ofReal (K*q^(-(r/2)*(n:ℝ))))
    (hs : ∀ (H:NNReal) (n:ℕ), b*((n:ℝ)+1) ≤ (H:ℝ) →
      ∀ x, v x ≤ ((n:ℤ):WithTop ℤ) → W H x = 0) :
    ∃ C:ℝ, 0<C ∧ ∀ H:NNReal, (∫⁻ x, W H x ∂μ) ≤ ENNReal.ofReal (C*q^(-(r/(2*b))*(H:ℝ))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨K * q ^ (r/2), by positivity, ?_⟩
  intro H
  let N := ⌊(H:ℝ) / b⌋₊
  have hN : (N:ℝ) ≤ (H:ℝ) / b := Nat.floor_le (div_nonneg H.coe_nonneg hb.le)
  have hnext : (H:ℝ) / b < (N:ℝ) + 1 := Nat.lt_floor_add_one _
  have hbound : (∫⁻ x, W H x ∂μ) ≤ ENNReal.ofReal (K * q ^ (-(r/2)*(N:ℝ))) := by
    cases hcase : N with
    | zero => simpa using hall H
    | succ n =>
      rw [hcase, Nat.cast_succ] at hN
      have hcut : b*((n:ℝ)+1) ≤ (H:ℝ) := by
        rw [mul_comm]
        exact (le_div_iff₀ hb).mp hN
      have hsupport : Function.support (W H) ⊆ {x : X | ((n.succ:ℤ):WithTop ℤ) ≤ v x} := by
        apply Function.support_subset_iff'.mpr
        intro x hx
        apply hs H n hcut
        have hlt : v x < ((n.succ:ℤ):WithTop ℤ) := lt_of_not_ge hx
        obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hlt.trans (WithTop.coe_lt_top _)))
        rw [← hz] at hlt ⊢
        have hz' := WithTop.coe_lt_coe.mp hlt
        exact WithTop.coe_le_coe.mpr (by omega)
      exact (setLIntegral_eq_of_support_subset (μ := μ) hsupport).symm.le.trans (ht H n.succ)
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc K, ← Real.rpow_add hq0]
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  have he : -(r/(2*b))*(H:ℝ) = -(r/2)*((H:ℝ)/b) := by ring
  rw [he]
  nlinarith [mul_pos hr (sub_pos.mpr hnext)]

end Shell148

namespace Shell148

theorem envelope (B q σ : ℝ) (d : ℕ) (hB : 0 < B) (hq : 1 < q) (hσ : 0 ≤ σ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ,
      B * (1+(n:ℝ))^d * q^(σ*(n:ℝ)) ≤ B * q^(c*((n:ℝ)+1)) := by
  have qp : 0 < q := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2:ℝ) hq
  have hkd : 0 ≤ (k:ℝ)*d := by positivity
  refine ⟨1+(k:ℝ)*d+σ, by linarith, ?_⟩
  intro n
  have a : 1+(n:ℝ) ≤ 2^n := by
    rw [add_comm]
    exact_mod_cast (Nat.lt_two_pow_self (n:=n))
  have hpow : (1+(n:ℝ))^d ≤ ((q^k)^n)^d := by
    exact pow_le_pow_left₀ (by positivity)
      (a.trans (pow_le_pow_left₀ (by norm_num) hk.le n)) d
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB.le
  refine (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ q^(σ*(n:ℝ)))).trans ?_
  rw [← Real.rpow_natCast q k, ← Real.rpow_mul_natCast qp.le, ← Real.rpow_mul_natCast qp.le,
      ← Real.rpow_add qp]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem upperLevels {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : X → WithTop ℤ) (hz : μ {x | v x=⊤}=0) (P : X → ENNReal) (n : ℕ) :
    (∫⁻ x in {x | ((n:ℤ):WithTop ℤ) ≤ v x}, P x ∂μ) ≤
      ∑' j : ℕ, ∫⁻ x in {x | v x=(((n+j:ℕ):ℤ):WithTop ℤ)}, P x ∂μ := by
  let S := fun j : ℕ => {x | v x=(((n+j:ℕ):ℤ):WithTop ℤ)}
  have cover : {x | ((n:ℤ):WithTop ℤ) ≤ v x} ⊆ {x | v x=⊤} ∪ ⋃ j, S j := by
    intro x hx
    by_cases h : v x = ⊤
    · exact Or.inl h
    obtain ⟨z,hz'⟩ := WithTop.ne_top_iff_exists.mp h
    have zn : (n:ℤ) ≤ z := by
      change ((n:ℤ):WithTop ℤ) ≤ v x at hx
      rwa [← hz', WithTop.coe_le_coe] at hx
    refine Or.inr (Set.mem_iUnion.mpr ⟨z.toNat-n,?_⟩)
    change v x = _
    rw [← hz', WithTop.coe_eq_coe]
    omega
  refine (lintegral_mono_set cover).trans ((lintegral_union_le P _ _).trans ?_)
  rw [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure, zero_add]
  exact lintegral_iUnion_le S P

end Shell148

open Shell148

set_option maxHeartbeats 2400000 in

theorem Central15.weighted : (by
  classical
  exact ((∀ (D Q : ℕ) (ε : ℝ), 0 < D → 0 < Q → 0 < ε →
      (ε < 1/(2*(D:ℝ)*(1+Q)) → (1+(Q:ℝ))*ε < 1/(2*(D:ℝ))) ∧
      (ε < 1/(2*(D:ℝ)*Q) → (Q:ℝ)*ε < 1/(2*(D:ℝ)))) ∧
    (∀ (X : Type) (I : Finset ℕ) (g : ℕ → X → ℂ) (B : ℝ),
      0 ≤ B → (∀ i ∈ I, ∀ x, ‖g i x‖ ≤ B) →
      ∀ J : Finset ℕ, J ⊆ I → ∀ x, ‖∑ i ∈ J, g i x‖ ≤ I.card*B) ∧
    ∀ (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
      (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
      (η : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure η]
      (v : X → WithTop ℤ) (d : ℕ)
      (q κ σ b B δ ε : ℝ)
      (F : Option NNReal → X → ℂ)
      (A : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
      (g : Option NNReal → ℕ → ℕ → Y × X → ℂ),
    1 < q → 0 < κ → 0 ≤ σ → 0 ≤ δ → 0 ≤ ε → δ+σ*ε<κ → 0 < b → 0 < B →
    (∀ n : ℤ, MeasurableSet {x : X | v x ≤ (n : WithTop ℤ)}) →
    (∀ τ, Measurable (F τ)) →
    (∀ τ n a, Measurable (g τ n a)) →
    (∀ n : ℕ,
      μ {x : X | ((n : ℤ) : WithTop ℤ) ≤ v x} ≤
        ENNReal.ofReal (B * q ^ (-κ * (n : ℝ)))) →
    (∀ n : ℕ, ((A n).card : ℝ) ≤ B * (1 + (n : ℝ)) ^ d) →
    (∀ n a, a ∈ A n → 0 < w n a) →
    (∀ τ n a, a ∈ A n → ∀ y x,
      v x = ((n : ℤ) : WithTop ℤ) → ‖g τ n a (y,x)‖ ≤ B / w n a) →
    (∀ τ n a, a ∈ A n → ∀ y,
      μ {x : X | v x = ((n : ℤ) : WithTop ℤ) ∧ g τ n a (y,x) ≠ 0} ≤
        ENNReal.ofReal (B * q ^ (-κ * (n : ℝ)) * w n a)) →
    (∀ τ (n : ℕ) x, v x = ((n : ℤ) : WithTop ℤ) →
      ENNReal.ofReal ‖F τ x‖ ≤
        ∑ a ∈ A n, MeasureTheory.lintegral η (fun y => ENNReal.ofReal ‖g τ n a (y,x)‖)) →
    (∀ τ (n : ℕ) x, v x ≤ ((n : ℤ) : WithTop ℤ) →
      ‖F τ x‖ ≤ B * (1+(n:ℝ))^d * q ^ (σ*(n:ℝ))) →
    (∀ (H : NNReal) (n : ℕ), b * ((n : ℝ) + 1) ≤ (H : ℝ) →
      ∀ x, v x ≤ ((n : ℤ) : WithTop ℤ) → F (some H) x = F none x) →
    ∀ (sing : X → ENNReal),
    let weight := fun x => if v x = ⊤ then sing x else
      ENNReal.ofReal (q^(δ*(((v x).untopD (0:ℤ):ℤ):ℝ)))
    let p := 1+ε
    let gap := κ-δ-σ*ε
    let shell := fun n:ℕ => {x:X | ((n:ℤ):WithTop ℤ) ≤ v x}
    let tail := fun τ n => MeasureTheory.lintegral (μ.restrict (shell n))
      (fun x => (ENNReal.ofReal ‖F τ x‖)^p * weight x)
    μ {x:X | v x=⊤}=0 ∧
    ∃ C : ℝ, 0<C ∧
      (∀ τ (n:ℕ),
        MeasureTheory.lintegral (μ.restrict {x:X | v x=((n:ℤ):WithTop ℤ)})
          (fun x => ENNReal.ofReal ‖F τ x‖) ≤
          ENNReal.ofReal (C*(1+(n:ℝ))^d*q^(-κ*(n:ℝ)))) ∧
      (∀ τ (n:ℕ), tail τ n ≤
        ENNReal.ofReal (C*(1+(n:ℝ))^((d:ℝ)*p)*q^(-gap*(n:ℝ)))) ∧
      (∀ τ, MeasureTheory.lintegral μ
        (fun x => (ENNReal.ofReal ‖F τ x‖)^p * weight x) < ⊤) ∧
      (∀ H : NNReal, MeasureTheory.lintegral μ
        (fun x => (ENNReal.ofReal ‖F (some H) x-F none x‖)^p * weight x) ≤
          ENNReal.ofReal (C*q^(-(gap/(2*b))*(H:ℝ)))) ∧
      (δ=0 → (1+σ)*ε<κ → ∀ n:ℕ, ∀ H:NNReal,
        tail (some H) n + tail none n ≤ ENNReal.ofReal (C*q^(-ε*(n:ℝ)))))) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro D Q ε hD hQ hε
    have d0 : (0:ℝ)<D := by exact_mod_cast hD
    have q0 : (0:ℝ)<Q := by exact_mod_cast hQ
    constructor
    · intro ht
      rw [lt_div_iff₀ (by positivity)] at ht ⊢
      linarith
    · intro ht
      rw [lt_div_iff₀ (by positivity)] at ht ⊢
      linarith
  · intro X I g B hB hg J hJ x
    calc
      _ ≤ ∑ _i ∈ J, B := norm_sum_le_of_le J (fun i hi => hg i (hJ hi) x)
      _ = (J.card:ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hJ) hB
  intro X Y _ _ μ _ η _ v d q κ σ b B δ ε F A w g hq hκ hσ hδ hε he hb hB
    hv hF hg hMass hA hw hgB hgS hdom hpoint hstab sing weight p gap shell tail
  have qp : 0 < q := by linarith
  have hgap : 0 < gap := by unfold gap; linarith
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨c,hc,henv⟩ := envelope B q σ d hB hq hσ
  obtain ⟨_,L,_,_,hL,hfirst,⟨hz,_,_⟩,_⟩ :=
    Conjectures.EdgePublic.HcShellIntegralsAndStrongTruncation
      X Y μ η v d q κ c b B F A w g hq hκ hc hb hB hv hF hg hMass hA hw hgB hgS hdom
      (fun τ n x hx => (hpoint τ n x hx).trans (henv n)) hstab
  refine ⟨hz, ?_⟩
  let a := (d:ℝ)*p
  have ha : 0 ≤ a := by unfold a; positivity
  let D := 2*L*(2*B)^ε
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨T,hT,hseries⟩ := tailSeries D q a gap hD hq ha hgap
  let P := fun (f:X → ℂ) x => (ENNReal.ofReal ‖f x‖)^p * weight x
  let M := (2*B)^p * (μ {x:X | v x ≤ ((0:ℤ):WithTop ℤ)}).toReal
  have hM : 0 ≤ M := by unfold M; positivity
  let G := fun f:X → ℂ => Measurable f ∧
    (∀ (n:ℕ) x, v x ≤ ((n:ℤ):WithTop ℤ) →
      ‖f x‖ ≤ 2*B * (1+(n:ℝ))^d * q^(σ*(n:ℝ))) ∧
    (∀ n : ℕ, (∫⁻ x in {x:X | v x=((n:ℤ):WithTop ℤ)}, ENNReal.ofReal ‖f x‖ ∂μ) ≤
      ENNReal.ofReal (2*L*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))))
  have GF (τ) : G (F τ) := by
    refine ⟨hF τ, ?_, ?_⟩
    · intro n x hx
      refine (hpoint τ n x hx).trans ?_
      gcongr
      linarith
    · intro n
      refine (hfirst τ n).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      linarith
  let E := fun (H:NNReal) x => F (some H) x - F none x
  have GE (H) : G (E H) := by
    refine ⟨(hF _).sub (hF _), ?_, ?_⟩
    · intro n x hx
      refine (norm_sub_le _ _).trans ((add_le_add (hpoint _ _ x hx) (hpoint _ _ x hx)).trans ?_)
      exact le_of_eq (by ring)
    · intro n
      let S := {x:X | v x=((n:ℤ):WithTop ℤ)}
      let f := fun τ x => ENNReal.ofReal ‖F τ x‖
      calc
        _ ≤ ∫⁻ x in S, f (some H) x + f none x ∂μ := by
          apply lintegral_mono
          intro x
          dsimp only [f]
          rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
        _ ≤ _ := by
          rw [lintegral_add_left (f := f (some H)) (hF _).norm.ennreal_ofReal]
          refine (add_le_add (hfirst (some H) n) (hfirst none n)).trans ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have est (f : X → ℂ) (h : G f) :
      (∀ n : ℕ, (∫⁻ x in shell n, P f x ∂μ) ≤
        ENNReal.ofReal (T*(1+(n:ℝ))^a*q^(-gap*(n:ℝ)))) ∧
      (∫⁻ x, P f x ∂μ) ≤ ENNReal.ofReal (M+T) := by
    obtain ⟨hu,hd⟩ := weightedLevels μ v sing d q κ σ (2*B) (2*L) δ ε f
      hq (by positivity) (by positivity) hδ hε h.1 h.2.1 h.2.2
    have high (n:ℕ) : (∫⁻ x in shell n, P f x ∂μ) ≤
        ENNReal.ofReal (T*(1+(n:ℝ))^a*q^(-gap*(n:ℝ))) :=
      (upperLevels μ v hz (P f) n).trans
        ((tsum_le_tsum (fun j => hu (n+j))).trans (hseries n))
    refine ⟨high, ?_⟩
    let U := {x:X | v x ≤ ((0:ℤ):WithTop ℤ)}
    have cover : Set.univ ⊆ U ∪ shell 0 := by
      intro x _
      simpa only [shell, U, Set.mem_union, Set.mem_ofPred_eq, Nat.cast_zero] using
        le_total (v x) ((0:ℤ):WithTop ℤ)
    have h0 : (∫⁻ x in shell 0, P f x ∂μ) ≤ ENNReal.ofReal T := by
      simpa using high 0
    rw [← setLIntegral_univ, ENNReal.ofReal_add hM hT.le]
    exact (lintegral_mono_set cover).trans
      ((lintegral_union_le (P f) _ _).trans (add_le_add hd h0))
  obtain ⟨J,hJ,hhalf⟩ := lowerRate T q a gap (gap/2) hT hq ha (by linarith)
  let K := M+T+J
  have hK : 0 < K := by unfold K; positivity
  have whole (H) : (∫⁻ x, P (E H) x ∂μ) ≤ ENNReal.ofReal K :=
    (est _ (GE H)).2.trans (ENNReal.ofReal_le_ofReal (by unfold K; linarith))
  have trunc (H) (n:ℕ) : (∫⁻ x in shell n, P (E H) x ∂μ) ≤
      ENNReal.ofReal (K*q^(-(gap/2)*(n:ℝ))) := by
    refine ((est _ (GE H)).1 n).trans (ENNReal.ofReal_le_ofReal ((hhalf n).trans ?_))
    exact mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)
  have vanish (H:NNReal) (n:ℕ) (hn : b*((n:ℝ)+1) ≤ (H:ℝ))
      (x:X) (hx : v x ≤ ((n:ℤ):WithTop ℤ)) : P (E H) x = 0 := by
    unfold P E
    rw [hstab H n hn x hx, sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, zero_mul]
  obtain ⟨R,hR,hcut⟩ := cutoffRate μ v q b gap K (fun H => P (E H)) hq hb hgap hK whole trunc vanish
  obtain ⟨S,hS,hbetter⟩ : ∃ S : ℝ, 0 < S ∧ (ε < gap → ∀ n:ℕ,
        T*(1+(n:ℝ))^a*q^(-gap*(n:ℝ)) ≤ S*q^(-ε*(n:ℝ))) := by
    by_cases h : ε < gap
    · obtain ⟨S,hS,hb'⟩ := lowerRate T q a gap ε hT hq ha h
      exact ⟨S,hS,fun _ => hb'⟩
    · exact ⟨1, by norm_num, fun h' => False.elim (h h')⟩
  let C := L+T+R+2*S
  refine ⟨C, by unfold C; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ n
    refine (hfirst τ n).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)) (by positivity)
  · intro τ n
    refine ((est _ (GF τ)).1 n).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)) (by positivity)
  · intro τ
    exact lt_of_le_of_lt (est _ (GF τ)).2 ENNReal.ofReal_lt_top
  · intro H
    refine (hcut H).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  · intro hzero hsmall n H
    have hh : ε < gap := by unfold gap; linarith
    have pair (τ) : tail τ n ≤ ENNReal.ofReal (S*q^(-ε*(n:ℝ))) :=
      ((est _ (GF τ)).1 n).trans (ENNReal.ofReal_le_ofReal (hbetter hh n))
    refine (add_le_add (pair (some H)) (pair none)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))

namespace Central15

theorem partOne : (∀ (A:Type) [NonUnitalRing A] (P:ℕ → A →+ A) (T:ℕ → ℕ → A)
      (rev:A → A) (J:ℕ → A),
      (∀ x y, ∃ e:A, x*e=x ∧ y*e=y) →
      (∀ m a b, P m (a*b)=a*P m b ∧ P m (a*b)=P m a*b) →
      (∀ m a, ∃ h, ∀ k≥h, T m k*a=P m a ∧ ∀ l≥h, a*T m k=a*T m l) →
      (∀ x y, rev (x*y)=rev y*rev x) → (∀ m k, rev (T m k)=T m k) →
      (∀ m n, m≤n → ∀ a, P n (P m a)=P m a ∧ (P n a=0 → P m a=0)) →
      (∀ m, P m (J m)=J m) → (∀ a, ∃ d, ∀ m≥d, J m*a=a) →
      (∀ m a, (∃ h, ∀ k≥h, T m k*a=P m a ∧ a*T m k=P m a) ∧
        P m (rev a)=rev (P m a)) ∧ (∀ m n a, P m (P n a)=P (min m n) a) ∧
      ∀ a, ∃ d, ∀ m≥d, P m a=a) := by
  intro A _ P T rev J hunit hmul hstab hrev hfix hnest hj hsoon
  have hboth (m : ℕ) (a : A) :
      ∃ h, ∀ k ≥ h, T m k * a = P m a ∧ a * T m k = P m a := by
    obtain ⟨h, hh⟩ := hstab m a
    refine ⟨h, fun k hk => ⟨(hh k hk).1, ?_⟩⟩
    obtain ⟨e, he, hp⟩ := hunit (a * T m k) (P m a)
    obtain ⟨l, hl⟩ := hstab m e
    calc
      a * T m k = a * T m k * e := he.symm
      _ = a * T m (max h l) * e := congrArg (· * e) ((hh k hk).2 _ (le_max_left h l))
      _ = a * (T m (max h l) * e) := mul_assoc _ _ _
      _ = a * P m e := by rw [(hl _ (le_max_right h l)).1]
      _ = P m (a * e) := (hmul m a e).1.symm
      _ = P m a * e := (hmul m a e).2
      _ = P m a := hp
  refine ⟨?_, ?_, ?_⟩
  · intro m a
    refine ⟨hboth m a, ?_⟩
    obtain ⟨h, hh⟩ := hboth m a
    obtain ⟨l, hl⟩ := hboth m (rev a)
    calc
      P m (rev a) = rev a * T m (max h l) := (hl _ (le_max_right h l)).2.symm
      _ = rev (T m (max h l) * a) := by rw [hrev, hfix]
      _ = rev (P m a) := congrArg rev (hh _ (le_max_left h l)).1
  · intro m n a
    rcases le_total m n with h | h
    · rw [min_eq_left h]
      have hz : P n (P n a - a) = 0 := by
        rw [map_sub, (hnest n n le_rfl a).1, sub_self]
      have he := (hnest m n h (P n a - a)).2 hz
      rw [map_sub, sub_eq_zero] at he
      exact he
    · rw [min_eq_right h]
      exact (hnest n m h a).1
  · intro a
    obtain ⟨d, hd⟩ := hsoon a
    refine ⟨d, fun m hm => ?_⟩
    calc
      P m a = P m (J m * a) := congrArg (P m) (hd m hm).symm
      _ = P m (J m) * a := (hmul m (J m) a).2
      _ = a := by rw [hj m, hd m hm]

end Central15

namespace Central15

theorem partTwo : (∀ (G A:Type) [Group G] [NonUnitalRing A] [Module ℂ A]
      (L R:G → A → A) (W:A →ₗ[ℂ] ℂ),
      (∀ g a, R g⁻¹ (R g a)=a) → (∀ g a, W (L g (R g⁻¹ a))=W a) →
      (∀ a b, ∃ s:Finset G, ∃ c:G → ℂ, a*b=∑ g ∈ s, c g • L g b ∧
        b*a=∑ g ∈ s, c g • R g b) →
      (∀ b (s:Finset G) (c:G → ℂ), W (∑ g ∈ s, c g • L g b)=W (∑ g ∈ s, c g • R g b)) ∧
      (∀ a b, W (a*b)=W (b*a)) ∧
      ∀ (Q:A) (g:G), Q*Q=Q → (∀ a b, L g (a*b)=L g a*b) →
        W (L g Q)=W (Q*L g Q) ∧ (W (L g Q)≠0 → Q*L g Q≠0) ∧
        (∀ (s:Finset G) (c:G → ℂ), (∑ i ∈ s, c i • L i Q)=0 →
          ∑ i ∈ s, c i * W (L i Q)=0) ∧
        ∀ a b, L a Q=Q → R b Q=Q → R b (L g Q)=L g (R b Q) →
          W (R b (L g (L a Q)))=W (L g Q)) := by
  intro G A _ _ _ L R W hR hW hdec
  have hLR (g : G) (a : A) : W (L g a) = W (R g a) := by
    simpa only [hR] using hW g (R g a)
  have hsum (b : A) (s : Finset G) (c : G → ℂ) :
      W (∑ g ∈ s, c g • L g b) = W (∑ g ∈ s, c g • R g b) := by
    simp only [map_sum, map_smul, hLR]
  have htrace (a b : A) : W (a*b) = W (b*a) := by
    obtain ⟨s, c, ha, hb⟩ := hdec a b
    rw [ha, hb]
    exact hsum b s c
  refine ⟨hsum, htrace, ?_⟩
  intro Q g hQ hL
  have hproj : W (L g Q) = W (Q * L g Q) := by
    rw [htrace Q (L g Q), ← hL Q Q, hQ]
  refine ⟨hproj, ?_, ?_, ?_⟩
  · intro hn he
    exact hn (hproj.trans ((congrArg W he).trans (map_zero W)))
  · intro s c h
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg W h
  · intro a b ha hb hab
    rw [ha, hab, hb]

end Central15

namespace Central15

theorem partThree : ∀ (A X:Type) [AddCommGroup A] [Module ℂ A] [MeasurableSpace X]
      (μ:MeasureTheory.Measure X) (D:Set (A →ₗ[ℂ] ℂ)) (B:Set A)
      (u:ℕ → X → A) (f:(A →ₗ[ℂ] ℂ) → X → ℂ) (φ:A → X → ℂ)
      (P:A → A) (T:ℕ → A → A) (reg:Set X)
      (I J:Type) (parts:ℕ → Finset I) (tab:J → Set A) (S:Finset J)
      (term:I → X → A) (level:X → ℕ),
      (∀ j ∈ S, (tab j).Finite) →
      (∀ n x, u n x=∑ i ∈ parts n, term i x) →
      (∀ i x, (∀ W ∈ D, W (term i x)=0) ∨ ∃ j ∈ S, ∃ a ∈ tab j, ∀ W ∈ D, W (term i x)=W a) →
      (∀ W ∈ D, ∀ x, (x ∈ reg → W (u (level x) x)=f W x) ∧ (x ∉ reg → f W x=0)) →
      (∀ b ∈ B, ∃ h, ∀ n≥h, T n b=P b) →
      (∀ W ∈ D, ∀ b ∈ B, ∀ n, (∫ x, φ b x*W (u n x) ∂μ)=W (T n b)) →
      (∀ W ∈ D, ∀ b ∈ B, Filter.Tendsto (fun n => ∫ x, φ b x*W (u n x) ∂μ)
        Filter.atTop (nhds (∫ x, φ b x*f W x ∂μ))) →
      (∀ b ∈ B, ∃ h, ∀ n≥h, ∀ W ∈ D,
        (∫ x, φ b x*W (u n x) ∂μ)=W (P b) ∧ (∫ x, φ b x*f W x ∂μ)=W (P b)) ∧
      ∃ s:Finset A, ∀ W ∈ D, ∀ V ∈ D, (∀ a ∈ s, W a=V a) →
        (∀ n x, W (u n x)=V (u n x)) ∧ f W=f V ∧ ∀ b ∈ B, W (P b)=V (P b) := by
  classical
  intro A X _ _ _ μ D B u f φ P T reg I J parts tab S term level
    htab hu hterm hreg hstable hIntegral hLimit
  have hfinal (W) (hW : W ∈ D) (b) (hb : b ∈ B) :
      (∫ x, φ b x * f W x ∂μ) = W (P b) := by
    obtain ⟨h, hh⟩ := hstable b hb
    apply tendsto_nhds_unique (hLimit W hW b hb)
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop h] with n hn
    exact ((hIntegral W hW b hb n).trans (congrArg W (hh n hn))).symm
  constructor
  · intro b hb
    obtain ⟨h, hh⟩ := hstable b hb
    refine ⟨h, ?_⟩
    intro n hn W hW
    exact ⟨(hIntegral W hW b hb n).trans (congrArg W (hh n hn)), hfinal W hW b hb⟩
  · have hfin : (⋃ j ∈ (↑S : Set J), tab j).Finite := S.finite_toSet.biUnion htab
    refine ⟨hfin.toFinset, ?_⟩
    intro W hW V hV hagree
    have heq (n : ℕ) (x : X) : W (u n x) = V (u n x) := by
      rw [hu n x, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases hterm i x with hz | ⟨j, hj, a, ha, hval⟩
      · exact (hz W hW).trans (hz V hV).symm
      · have hmem : a ∈ hfin.toFinset := hfin.mem_toFinset.mpr
          (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, ha⟩⟩)
        exact (hval W hW).trans ((hagree a hmem).trans (hval V hV).symm)
    have hfv : f W = f V := by
      funext x
      by_cases hx : x ∈ reg
      · exact ((hreg W hW x).1 hx).symm.trans
          ((heq (level x) x).trans ((hreg V hV x).1 hx))
      · exact ((hreg W hW x).2 hx).trans ((hreg V hV x).2 hx).symm
    refine ⟨heq, hfv, ?_⟩
    intro b hb
    rw [← hfinal W hW b hb, ← hfinal V hV b hb, hfv]

end Central15

set_option maxHeartbeats 1400000 in

theorem Conjectures.EdgePublic.HcCentralMultipliersAndFiniteTraceData : (by
  classical
  exact ((∀ (A:Type) [NonUnitalRing A] (P:ℕ → A →+ A) (T:ℕ → ℕ → A)
      (rev:A → A) (J:ℕ → A),
      (∀ x y, ∃ e:A, x*e=x ∧ y*e=y) →
      (∀ m a b, P m (a*b)=a*P m b ∧ P m (a*b)=P m a*b) →
      (∀ m a, ∃ h, ∀ k≥h, T m k*a=P m a ∧ ∀ l≥h, a*T m k=a*T m l) →
      (∀ x y, rev (x*y)=rev y*rev x) → (∀ m k, rev (T m k)=T m k) →
      (∀ m n, m≤n → ∀ a, P n (P m a)=P m a ∧ (P n a=0 → P m a=0)) →
      (∀ m, P m (J m)=J m) → (∀ a, ∃ d, ∀ m≥d, J m*a=a) →
      (∀ m a, (∃ h, ∀ k≥h, T m k*a=P m a ∧ a*T m k=P m a) ∧
        P m (rev a)=rev (P m a)) ∧ (∀ m n a, P m (P n a)=P (min m n) a) ∧
      ∀ a, ∃ d, ∀ m≥d, P m a=a) ∧
    (∀ (G A:Type) [Group G] [NonUnitalRing A] [Module ℂ A]
      (L R:G → A → A) (W:A →ₗ[ℂ] ℂ),
      (∀ g a, R g⁻¹ (R g a)=a) → (∀ g a, W (L g (R g⁻¹ a))=W a) →
      (∀ a b, ∃ s:Finset G, ∃ c:G → ℂ, a*b=∑ g ∈ s, c g • L g b ∧
        b*a=∑ g ∈ s, c g • R g b) →
      (∀ b (s:Finset G) (c:G → ℂ), W (∑ g ∈ s, c g • L g b)=W (∑ g ∈ s, c g • R g b)) ∧
      (∀ a b, W (a*b)=W (b*a)) ∧
      ∀ (Q:A) (g:G), Q*Q=Q → (∀ a b, L g (a*b)=L g a*b) →
        W (L g Q)=W (Q*L g Q) ∧ (W (L g Q)≠0 → Q*L g Q≠0) ∧
        (∀ (s:Finset G) (c:G → ℂ), (∑ i ∈ s, c i • L i Q)=0 →
          ∑ i ∈ s, c i * W (L i Q)=0) ∧
        ∀ a b, L a Q=Q → R b Q=Q → R b (L g Q)=L g (R b Q) →
          W (R b (L g (L a Q)))=W (L g Q)) ∧
    (∀ (A X:Type) [AddCommGroup A] [Module ℂ A] [MeasurableSpace X]
      (μ:MeasureTheory.Measure X) (D:Set (A →ₗ[ℂ] ℂ)) (B:Set A)
      (u:ℕ → X → A) (f:(A →ₗ[ℂ] ℂ) → X → ℂ) (φ:A → X → ℂ)
      (P:A → A) (T:ℕ → A → A) (reg:Set X)
      (I J:Type) (parts:ℕ → Finset I) (tab:J → Set A) (S:Finset J)
      (term:I → X → A) (level:X → ℕ),
      (∀ j ∈ S, (tab j).Finite) →
      (∀ n x, u n x=∑ i ∈ parts n, term i x) →
      (∀ i x, (∀ W ∈ D, W (term i x)=0) ∨ ∃ j ∈ S, ∃ a ∈ tab j, ∀ W ∈ D, W (term i x)=W a) →
      (∀ W ∈ D, ∀ x, (x ∈ reg → W (u (level x) x)=f W x) ∧ (x ∉ reg → f W x=0)) →
      (∀ b ∈ B, ∃ h, ∀ n≥h, T n b=P b) →
      (∀ W ∈ D, ∀ b ∈ B, ∀ n, (∫ x, φ b x*W (u n x) ∂μ)=W (T n b)) →
      (∀ W ∈ D, ∀ b ∈ B, Filter.Tendsto (fun n => ∫ x, φ b x*W (u n x) ∂μ)
        Filter.atTop (nhds (∫ x, φ b x*f W x ∂μ))) →
      (∀ b ∈ B, ∃ h, ∀ n≥h, ∀ W ∈ D,
        (∫ x, φ b x*W (u n x) ∂μ)=W (P b) ∧ (∫ x, φ b x*f W x ∂μ)=W (P b)) ∧
      ∃ s:Finset A, ∀ W ∈ D, ∀ V ∈ D, (∀ a ∈ s, W a=V a) →
        (∀ n x, W (u n x)=V (u n x)) ∧ f W=f V ∧ ∀ b ∈ B, W (P b)=V (P b)) ∧
    ∀ (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
      (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
      (η : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure η]
      (v : X → WithTop ℤ) (d : ℕ)
      (q κ σ b B δ ε : ℝ)
      (E:Type) [AddCommGroup E] [Module ℂ E] (W:E →ₗ[ℂ] ℂ)
      (F : Option NNReal → X → ℂ) (P:NNReal → X → E) (cut:NNReal → Finset ℕ)
      (avg:ℕ → X → ℂ) (l:X → ℕ)
      (A : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
      (g : Option NNReal → ℕ → ℕ → Y × X → ℂ),
    1 < q → 0 < κ → 0 ≤ σ → 0 ≤ δ → 0 ≤ ε → δ+σ*ε<κ → 0 < b → 0 < B →
    (∀ n : ℤ, MeasurableSet {x : X | v x ≤ (n : WithTop ℤ)}) →
    (∀ τ, Measurable (F τ)) →
    (∀ τ n a, Measurable (g τ n a)) →
    (∀ n : ℕ,
      μ {x : X | ((n : ℤ) : WithTop ℤ) ≤ v x} ≤
        ENNReal.ofReal (B * q ^ (-κ * (n : ℝ)))) →
    (∀ n : ℕ, ((A n).card : ℝ) ≤ B * (1 + (n : ℝ)) ^ d) →
    (∀ n a, a ∈ A n → 0 < w n a) →
    (∀ τ n a, a ∈ A n → ∀ y x,
      v x = ((n : ℤ) : WithTop ℤ) → ‖g τ n a (y,x)‖ ≤ B / w n a) →
    (∀ τ n a, a ∈ A n → ∀ y,
      μ {x : X | v x = ((n : ℤ) : WithTop ℤ) ∧ g τ n a (y,x) ≠ 0} ≤
        ENNReal.ofReal (B * q ^ (-κ * (n : ℝ)) * w n a)) →
    (∀ τ (n : ℕ) x, v x = ((n : ℤ) : WithTop ℤ) →
      ENNReal.ofReal ‖F τ x‖ ≤
        ∑ a ∈ A n, MeasureTheory.lintegral η (fun y => ENNReal.ofReal ‖g τ n a (y,x)‖)) →
    (∀ τ (n : ℕ) x, v x ≤ ((n : ℤ) : WithTop ℤ) →
      ‖F τ x‖ ≤ B * (1+(n:ℝ))^d * q ^ (σ*(n:ℝ))) →
    let stop:=fun n:ℕ => Real.toNNReal (b*((n:ℝ)+1))
    Monotone cut →
    (∀ H x, F (some H) x=W (P H x) ∧ W (P H x)=∑ i∈cut H, avg i x) →
    (∀ x, v x≠⊤ → v x≤(((l x):ℤ):WithTop ℤ) ∧ F none x=W (P (stop (l x)) x)) →
    (∀ (n:ℕ) x, v x≤((n:ℤ):WithTop ℤ) → ∀ i, i∉cut (stop n) →
      ∃ (s:Finset ℕ) (a:ℕ → ℂ) (U:ℕ → Finset ℕ) (t:ℕ → ℕ → E) (c:ℕ → ℕ → ℂ),
        avg i x=∑ j∈s, a j*(∑ k∈U j, c j k*W (t j k)) ∧
        ∀ j∈s, (∑ k∈U j, c j k • t j k)=0) →
    ∀ (sing : X → ENNReal),
    let weight := fun x => if v x = ⊤ then sing x else
      ENNReal.ofReal (q^(δ*(((v x).untopD (0:ℤ):ℤ):ℝ)))
    let p := 1+ε
    let gap := κ-δ-σ*ε
    let shell := fun n:ℕ => {x:X | ((n:ℤ):WithTop ℤ) ≤ v x}
    let tail := fun τ n => MeasureTheory.lintegral (μ.restrict (shell n))
      (fun x => (ENNReal.ofReal ‖F τ x‖)^p * weight x)
    (∀ (n:ℕ) x, v x≤((n:ℤ):WithTop ℤ) →
      (∀ i, i∉cut (stop n) → avg i x=0) ∧
      ∀ H≥stop n, W (P H x)=F none x ∧ F (some H) x=F none x) ∧
    μ {x:X | v x=⊤}=0 ∧
    ∃ C : ℝ, 0<C ∧
      (∀ τ (n:ℕ),
        MeasureTheory.lintegral (μ.restrict {x:X | v x=((n:ℤ):WithTop ℤ)})
          (fun x => ENNReal.ofReal ‖F τ x‖) ≤
          ENNReal.ofReal (C*(1+(n:ℝ))^d*q^(-κ*(n:ℝ)))) ∧
      (∀ τ (n:ℕ), tail τ n ≤
        ENNReal.ofReal (C*(1+(n:ℝ))^((d:ℝ)*p)*q^(-gap*(n:ℝ)))) ∧
      (∀ τ, MeasureTheory.lintegral μ
        (fun x => (ENNReal.ofReal ‖F τ x‖)^p * weight x) < ⊤) ∧
      (∀ H : NNReal, MeasureTheory.lintegral μ
        (fun x => (ENNReal.ofReal ‖F (some H) x-F none x‖)^p * weight x) ≤
          ENNReal.ofReal (C*q^(-(gap/(2*b))*(H:ℝ)))) ∧
      (δ=0 → (1+σ)*ε<κ → ∀ n:ℕ, ∀ H:NNReal,
        tail (some H) n + tail none n ≤ ENNReal.ofReal (C*q^(-ε*(n:ℝ)))))) := by
  classical
  refine ⟨Central15.partOne, Central15.partTwo, Central15.partThree, ?_⟩
  intro X Y _ _ μ _ η _ v d q κ σ b B δ ε E _ _ W F P cut avg l A w g
    hq hκ hσ hδ hε he hb hB hv hF hg hMass hA hw hgB hgS hdom hpoint stop
    hcut hP hl hcancel sing weight p gap shell tail
  have zero (n:ℕ) (x:X) (hx : v x ≤ ((n:ℤ):WithTop ℤ)) (i:ℕ)
      (hi : i ∉ cut (stop n)) : avg i x = 0 := by
    obtain ⟨s,a,U,t,c,hform,hzij⟩ := hcancel n x hx i hi
    rw [hform]
    apply Finset.sum_eq_zero
    intro j hj
    have h := congrArg W (hzij j hj)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    rw [h, mul_zero]
  have same (n:ℕ) (x:X) (hx : v x ≤ ((n:ℤ):WithTop ℤ)) (H H':NNReal)
      (hs : stop n ≤ H) (hh : H ≤ H') : W (P H x) = W (P H' x) := by
    rw [(hP H x).2, (hP H' x).2]
    apply Finset.sum_subset (hcut hh)
    intro i _ hi
    exact zero n x hx i (fun hi' => hi (hcut hs hi'))
  have stab (n:ℕ) (x:X) (hx : v x ≤ ((n:ℤ):WithTop ℤ)) (H:NNReal) (hs : stop n ≤ H) :
      W (P H x)=F none x ∧ F (some H) x=F none x := by
    obtain ⟨hx',hab⟩ := hl x (ne_of_lt (hx.trans_lt (WithTop.coe_lt_top _)))
    have h : W (P H x) = F none x := by
      rw [hab]
      exact (same n x hx H (max H (stop (l x))) hs (le_max_left _ _)).trans
        (same (l x) x hx' _ _ le_rfl (le_max_right _ _)).symm
    exact ⟨h, (hP H x).1.trans h⟩
  refine ⟨fun n x hx => ⟨zero n x hx, stab n x hx⟩, ?_⟩
  have hs (H:NNReal) (n:ℕ) (hs : b*((n:ℝ)+1) ≤ (H:ℝ))
      (x:X) (hx : v x ≤ ((n:ℤ):WithTop ℤ)) : F (some H) x = F none x := by
    exact (stab n x hx H (Real.toNNReal_le_iff_le_coe.mpr hs)).2
  exact Central15.weighted.2.2 X Y μ η v d q κ σ b B δ ε F A w g
    hq hκ hσ hδ hε he hb hB hv hF hg hMass hA hw hgB hgS hdom hpoint hs sing
