import Mathlib

open MeasureTheory
open scoped ENNReal


namespace VertexEst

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

end VertexEst

namespace VertexEst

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

end VertexEst

namespace VertexEst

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

end VertexEst

namespace VertexEst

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

end VertexEst

open VertexEst

namespace Vertex145

set_option maxHeartbeats 1600000 in
theorem fastTail {X:Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (v : X → WithTop ℤ)
    (d:ℕ) (q κ σ b B L ε : ℝ) (F : Option NNReal → X → ℂ)
    (hq : 1 < q) (hb : 0 < b) (hB : 0 < B) (hL : 0 < L)
    (hε : 0 < ε) (he : (σ+1)*ε < κ)
    (hF : ∀ τ, Measurable (F τ)) (hz : μ {x | v x=⊤} = 0)
    (hfirst : ∀ τ (n:ℕ), (∫⁻ x in {x:X | v x=((n:ℤ):WithTop ℤ)}, ENNReal.ofReal ‖F τ x‖ ∂μ) ≤
        ENNReal.ofReal (L*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))))
    (hpoint : ∀ τ (n:ℕ) x, v x ≤ ((n:ℤ):WithTop ℤ) →
      ‖F τ x‖ ≤ B * (1+(n:ℝ))^d * q^(σ*(n:ℝ)))
    (hstab : ∀ (H:NNReal) (n:ℕ), b*((n:ℝ)+1) ≤ (H:ℝ) →
      ∀ x, v x ≤ ((n:ℤ):WithTop ℤ) → F (some H) x = F none x) :
    ∃ C:ℝ, 1 ≤ C ∧
      (∀ τ (n:ℕ), (∫⁻ x in {x:X | ((n:ℤ):WithTop ℤ) ≤ v x},
         ENNReal.ofReal ‖F τ x‖ ^ (1+ε) ∂μ) ≤ ENNReal.ofReal (C*q^(-ε*(n:ℝ)))) ∧
      (∀ τ, (∫⁻ x, ENNReal.ofReal ‖F τ x‖ ^ (1+ε) ∂μ) < ⊤) ∧
      ∀ H:NNReal, (∫⁻ x, ENNReal.ofReal ‖F (some H) x-F none x‖ ^ (1+ε) ∂μ) ≤
        ENNReal.ofReal (C*q^(-ε*(H:ℝ)/(2*b))) := by
  classical
  let p := 1+ε
  let δ := (0:ℝ)
  let gap := κ-δ-σ*ε
  let sing := fun _x:X => (1:ENNReal)
  let weight := fun x => if v x = ⊤ then sing x else
    ENNReal.ofReal (q^(δ*(((v x).untopD (0:ℤ):ℤ):ℝ)))
  let shell := fun n:ℕ => {x:X | ((n:ℤ):WithTop ℤ) ≤ v x}
  have hδ : 0 ≤ δ := le_rfl
  have qp : 0 < q := by linarith
  have hbetter : ε < gap := by unfold gap δ; linarith
  have hgap : 0 < gap := hε.trans hbetter
  have hp : 0 < p := by unfold p; positivity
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
      hq (by positivity) (by positivity) hδ hε.le h.1 h.2.1 h.2.2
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
  obtain ⟨J,hJ,hhalf⟩ := lowerRate T q a gap (ε/2) hT hq ha (by linarith)
  let K := M+T+J
  have hK : 0 < K := by unfold K; positivity
  have whole (H) : (∫⁻ x, P (E H) x ∂μ) ≤ ENNReal.ofReal K :=
    (est _ (GE H)).2.trans (ENNReal.ofReal_le_ofReal (by unfold K; linarith))
  have trunc (H) (n:ℕ) : (∫⁻ x in shell n, P (E H) x ∂μ) ≤
      ENNReal.ofReal (K*q^(-(ε/2)*(n:ℝ))) := by
    refine ((est _ (GE H)).1 n).trans (ENNReal.ofReal_le_ofReal ((hhalf n).trans ?_))
    exact mul_le_mul_of_nonneg_right (by unfold K; linarith) (by positivity)
  have vanish (H:NNReal) (n:ℕ) (hn : b*((n:ℝ)+1) ≤ (H:ℝ))
      (x:X) (hx : v x ≤ ((n:ℤ):WithTop ℤ)) : P (E H) x = 0 := by
    unfold P E
    rw [hstab H n hn x hx, sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, zero_mul]
  obtain ⟨R,hR,hcut⟩ := cutoffRate μ v q b ε K (fun H => P (E H)) hq hb hε hK whole trunc vanish
  obtain ⟨S,hS,hbest⟩ := lowerRate T q a gap ε hT hq ha hbetter
  let C := 1+S+R
  have normP (f:X → ℂ) : P f = fun x => ENNReal.ofReal ‖f x‖ ^ (1+ε) := by
    funext x
    simp [P, p, weight, sing, δ]
  refine ⟨C, by unfold C; linarith, ?_, ?_, ?_⟩
  · intro τ n
    rw [← normP (F τ)]
    refine ((est _ (GF τ)).1 n).trans (ENNReal.ofReal_le_ofReal ((hbest n).trans ?_))
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  · intro τ
    rw [← normP (F τ)]
    exact lt_of_le_of_lt (est _ (GF τ)).2 ENNReal.ofReal_lt_top
  · intro H
    have hout := hcut H
    rw [normP (E H)] at hout
    rw [show -ε*(H:ℝ)/(2*b) = -(ε/(2*b))*(H:ℝ) by ring]
    refine hout.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)

end Vertex145

namespace Vertex145

theorem partThree : (∀ (G V : Type*) [Group G] [AddCommGroup V] [Module ℂ V]
      (R : G →* (V ≃ₗ[ℂ] V)) (K : Subgroup G) (r : ℕ), 0 < r →
      let fixed := fun H : Subgroup G =>
        ⨅ g : H, LinearMap.ker ((R g.val).toLinearMap-LinearMap.id)
      Submodule.span ℂ {v : V | ∃ g : G, ∃ w ∈ fixed K, v=R g w}=⊤ →
      ∀ (J : Fin r → ℕ → Subgroup G) (Q : ℕ → V →ₗ[ℂ] V),
      (∀ i, ∃ m : ℕ, ∀ l, m ≤ l → J i l ≤ K) →
      (∀ m, (Q m).comp (Q m)=Q m) →
      (∀ m g v, v ∈ LinearMap.range (Q m) → R g v ∈ LinearMap.range (Q m)) →
      (∀ m i, fixed (J i m) ≤ LinearMap.range (Q m)) →
      ∃ m : ℕ, ∀ l, m ≤ l →
        (∀ i, fixed K ≤ fixed (J i l)) ∧ Q l=LinearMap.id ∧
        ∀ P : NNReal → V →ₗ[ℂ] V,
          (∀ v ∈ LinearMap.range (Q l), ∃ H : NNReal, ∀ H', H ≤ H' → P H' v=v) →
          ∀ U : Subgroup G, FiniteDimensional ℂ (fixed U) →
          ∃ H : NNReal, ∀ H', H ≤ H' → ∀ v ∈ fixed U, P H' v=v) := by
  classical
  intro G V _ _ _ R K r hr fixed hspan J Q hJ hQ hstable hincl
  choose cut hcut using hJ
  refine ⟨Finset.univ.sup cut, ?_⟩
  intro l hl
  have hfix (i : Fin r) : fixed K ≤ fixed (J i l) := by
    have hsub := hcut i l ((Finset.le_sup (f := cut) (Finset.mem_univ i)).trans hl)
    intro v hv
    exact (Submodule.mem_iInf _).mpr fun g =>
      (Submodule.mem_iInf _).mp hv ⟨g.val, hsub g.property⟩
  have hall : ∀ v : V, v ∈ LinearMap.range (Q l) := by
    have hle : ⊤ ≤ LinearMap.range (Q l) := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro v ⟨g, w, hw, rfl⟩
      let i : Fin r := ⟨0, hr⟩
      exact hstable l g w (hincl l i (hfix i hw))
    exact fun v => hle (Submodule.mem_top (x := v))
  have hid : Q l = LinearMap.id := by
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := hall v
    exact congrArg (fun f : V →ₗ[ℂ] V => f w) (hQ l)
  refine ⟨hfix, hid, ?_⟩
  intro P hp U hU
  let b := Module.finBasis ℂ (fixed U)
  choose H hH using fun i => hp (b i).val (hall _)
  refine ⟨Finset.univ.sup H, ?_⟩
  intro T hT v hv
  have he : (P T).comp (fixed U).subtype = (fixed U).subtype := by
    apply b.ext
    intro i
    exact hH i T ((Finset.le_sup (f := H) (Finset.mem_univ i)).trans hT)
  exact congrArg (fun f : (fixed U) →ₗ[ℂ] V => f ⟨v,hv⟩) he

end Vertex145

namespace Vertex145
open MeasureTheory

theorem partOne : (∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G] [MulAction G X]
      (I J : OpenSubgroup G) (Y : X) (t : G)
      (m : MeasureTheory.Measure G) [m.IsHaarMeasure],
      IsCompact (I : Set G) → J ≤ I → (∀ j ∈ J, j • Y = Y) →
      let A := {g : G | g ∈ I ∧ t⁻¹*g*t ∈ J}
      let B := {g : G | g ∈ I ∧ t⁻¹*g*t ∈ I}
      let S := {x : X | ∃ i ∈ I, x=i • (t • Y)}
      let k := (J.toSubgroup.comap I.toSubgroup.subtype).index
      S.Finite ∧ 0 < m A ∧ m A < ⊤ ∧
      m B ≤ (k:ENNReal)*m A ∧
      (S.ncard:ENNReal)*m A ≤ m (I:Set G) ∧
      (S.ncard:ENNReal)*m B ≤ (k:ENNReal)*m (I:Set G)) := by
  classical
  intro G X _ _ _ _ _ _ _ I J Y t m _ hI _hJI hfix A B S k
  have hA : IsOpen A := by
    change IsOpen ((I : Set G) ∩ (fun g : G => t⁻¹*g*t) ⁻¹' (J : Set G))
    exact I.isOpen.inter (J.isOpen.preimage (by fun_prop))
  have h1 : (1 : G) ∈ A := ⟨I.one_mem, by simp⟩
  have hAI : A ⊆ (I : Set G) := fun _ h => h.1
  let C (i : G) := (fun x : G => i⁻¹ * x) ⁻¹' A
  have hC (i : G) : IsOpen (C i) := hA.preimage (by fun_prop)
  have hm (i : G) : m (C i) = m A := measure_preimage_mul m i⁻¹ A
  have hact (i x : G) (h : x ∈ C i) : x • (t • Y) = i • (t • Y) := by
    have he := hfix (t⁻¹ * (i⁻¹*x) * t) h.2
    have hh := congrArg (fun y : X => i • (t • y)) he
    simpa only [mul_smul, smul_inv_smul] using hh
  have hS : S.Finite := by
    have hcover : (I : Set G) ⊆ ⋃ i : G, C i := by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, by change x⁻¹ * x ∈ A; simpa using h1⟩
    obtain ⟨F, hF⟩ := hI.elim_finite_subcover C hC hcover
    refine (F.finite_toSet.image (fun i => i • (t • Y))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hF hx)
    exact ⟨i, hi, (hact i x hxi).symm⟩
  have horbit : (S.ncard:ENNReal)*m A ≤ m (I:Set G) := by
    let : Fintype S := hS.fintype
    have hex (s : S) : ∃ i ∈ I, s.val = i • (t • Y) := s.property
    choose u hu hval using hex
    have hdis : Pairwise (Function.onFun Disjoint (fun s : S => C (u s))) := by
      intro s s' hne
      apply Set.disjoint_left.mpr
      intro x hx hx'
      apply hne
      exact Subtype.ext ((hval s).trans ((hact _ _ hx).symm.trans
        ((hact _ _ hx').trans (hval s').symm)))
    have hunion : (⋃ s : S, C (u s)) ⊆ (I : Set G) := by
      intro x hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
      have hxs : (u s)⁻¹ * x ∈ I := hAI hs
      simpa using I.mul_mem (hu s) hxs
    have hle := measure_mono (μ := m) hunion
    rw [measure_iUnion hdis (fun s => (hC (u s)).measurableSet), tsum_fintype] at hle
    simpa [hm, nsmul_eq_mul] using hle
  have hB : m B ≤ (k:ENNReal)*m A := by
    let L := J.toSubgroup.comap I.toSubgroup.subtype
    let : CompactSpace I.toSubgroup := isCompact_iff_compactSpace.mp hI
    have hL : IsOpen (L : Set I.toSubgroup) := J.isOpen.preimage continuous_subtype_val
    let : Finite (I.toSubgroup ⧸ L) := L.quotient_finite_of_isOpen hL
    let : Fintype (I.toSubgroup ⧸ L) := Fintype.ofFinite _
    let g (x : B) : I.toSubgroup := ⟨t⁻¹*x.val*t, x.property.2⟩
    let D (q : I.toSubgroup ⧸ L) := {x : G | ∃ b : B, b.val = x ∧ (g b : I.toSubgroup ⧸ L) = q}
    have hsub : B ⊆ ⋃ q, D q := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨_, ⟨x,hx⟩, rfl, rfl⟩
    have hmass (q : I.toSubgroup ⧸ L) : m (D q) ≤ m A := by
      rcases (D q).eq_empty_or_nonempty with he | ⟨_, b, rfl, hb⟩
      · simp [he]
      refine (measure_mono (μ := m) (t := C b.val) ?_).trans_eq (hm _)
      rintro _ ⟨c, rfl, hc⟩
      have hbc : (g b)⁻¹ * g c ∈ L := QuotientGroup.eq.mp (hb.trans hc.symm)
      change (t⁻¹*b.val*t)⁻¹ * (t⁻¹*c.val*t) ∈ J at hbc
      refine ⟨I.mul_mem (I.inv_mem b.property.1) c.property.1, ?_⟩
      change t⁻¹ * (b.val⁻¹ * c.val) * t ∈ J
      rw [show t⁻¹ * (b.val⁻¹ * c.val) * t = (t⁻¹*b.val*t)⁻¹ * (t⁻¹*c.val*t) by group]
      exact hbc
    calc
      m B ≤ m (⋃ q, D q) := measure_mono hsub
      _ ≤ ∑ q, m (D q) := measure_iUnion_fintype_le m D
      _ ≤ ∑ _q : I.toSubgroup ⧸ L, m A := Finset.sum_le_sum fun q _ => hmass q
      _ = (k:ENNReal)*m A := by
        change _ = (L.index:ENNReal)*m A
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
        simp [nsmul_eq_mul]
  refine ⟨hS, hA.measure_pos m ⟨1, h1⟩, (measure_mono hAI).trans_lt hI.measure_lt_top,
    hB, horbit, ?_⟩
  calc
    _ ≤ (S.ncard:ENNReal)*((k:ENNReal)*m A) := mul_le_mul_right hB _
    _ = (k:ENNReal)*((S.ncard:ENNReal)*m A) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right horbit _

end Vertex145

namespace Vertex145

open MeasureTheory Filter
open scoped ENNReal Topology

theorem partFour :
(∀ (X V W : Type*) [MeasurableSpace X]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ W]
      (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
      (P : NNReal → V →ₗ[ℂ] V) (i : W →ₗ[ℂ] V) (A : V →ₗ[ℂ] W)
      (F : NNReal → X → ℂ) (f z : X → ℂ) (e : ℝ),
      0 < e → Measurable f → (∀ H, Measurable (F H)) → Measurable z →
      (∃ C : ℝ, ∀ x, ‖z x‖ ≤ C) →
      MeasureTheory.Integrable (fun x => ‖f x‖^(1+e)) m →
      Filter.Tendsto
        (fun H => MeasureTheory.lintegral m (fun x => ENNReal.ofReal ‖F H x-f x‖^(1+e)))
        Filter.atTop (nhds 0) →
      (∃ H : NNReal, ∀ H', H ≤ H' → ∀ w, P H' (i w)=i w) →
      (∀ H, (∫ x, z x*F H x ∂m)=LinearMap.trace ℂ W (A.comp ((P H).comp i))) →
      (∃ H : NNReal, ∀ H', H ≤ H' →
        (∫ x, z x*F H' x ∂m)=LinearMap.trace ℂ W (A.comp i)) ∧
      (∫ x, z x*f x ∂m)=LinearMap.trace ℂ W (A.comp i)) := by
  classical
  intro X V W _ _ _ _ _ _ m _ P i A F f z e he hf hF hz hzbd hfi hlim hP htrace
  obtain ⟨H₀, hP⟩ := hP
  have hconst (H : NNReal) (h : H₀ ≤ H) :
      (∫ x, z x * F H x ∂m) = LinearMap.trace ℂ W (A.comp i) := by
    have hPi : (P H).comp i = i := LinearMap.ext (hP H h)
    rw [htrace, hPi]
  refine ⟨⟨H₀, hconst⟩, ?_⟩
  obtain ⟨C, hC⟩ := hzbd
  let p := ENNReal.ofReal (1 + e)
  have he1 : 0 < 1 + e := by positivity
  have hp : (1 : ℝ≥0∞) ≤ p := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1 + e by linarith)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpfin : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpR : p.toReal = 1 + e := ENNReal.toReal_ofReal he1.le
  have hfp : MemLp f p m := by
    rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable hp0 hpfin, hpR]
    exact hfi
  have hzf : Integrable (z * f) m :=
    (hfp.integrable hp).bdd_mul hz.aestronglyMeasurable (Eventually.of_forall hC)
  have hmeas (H : NNReal) : AEStronglyMeasurable (F H - f) m :=
    ((hF H).sub hf).aestronglyMeasurable
  have hLp : Tendsto (fun H => eLpNorm (F H - f) p m) atTop (𝓝 0) := by
    have hl := hlim.ennrpow_const (1 / (1 + e))
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr he1)] at hl
    apply hl.congr'
    refine Eventually.of_forall fun H => ?_
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpfin (hmeas H), hpR,
      ofReal_norm, Pi.sub_apply]
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rw [ENNReal.toReal_one, hpR]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (by linarith))
  have hmfin := ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top m Set.univ)
  have hmul := ENNReal.Tendsto.mul_const hLp (Or.inr hmfin)
  rw [zero_mul] at hmul
  have hL1 : Tendsto (fun H => eLpNorm (F H - f) 1 m) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ => zero_le) (fun H => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hmeas H))
  have hcmul := ENNReal.Tendsto.const_mul hL1 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at hcmul
  have hzm (H : NNReal) : AEStronglyMeasurable (z * F H - z * f) m :=
    ((hz.mul (hF H)).sub (hz.mul hf)).aestronglyMeasurable
  have hzw : Tendsto (fun H => eLpNorm (z * F H - z * f) 1 m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcmul
      (fun _ => zero_le) ?_
    intro H
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hzm H)
    apply Eventually.of_forall
    intro x
    simp only [Pi.sub_apply, Pi.mul_apply, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have hi : ∀ᶠ H in atTop, Integrable (z * F H) m := by
    filter_upwards [hzw.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ from ENNReal.zero_lt_top))]
      with H hH
    have hd : MemLp (z * F H - z * f) 1 m := hH
    simpa only [sub_add_cancel] using (memLp_one_iff_integrable.mp hd).add hzf
  have ht := tendsto_integral_of_L1' (z * f) (F := fun H => z * F H) hi hzw
  apply tendsto_nhds_unique ht
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop H₀).mono fun H h => (hconst H h).symm)

end Vertex145

namespace Vertex145

open MeasureTheory Filter
open scoped ENNReal Topology

theorem finiteEst : (∀ (X P Y : Type*) [MeasurableSpace X] [DecidableEq P] [DecidableEq Y]
      (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
      (v : X → WithTop ℤ) (d : ℕ) (q k C a b h : ℝ),
      1 < q → 0 < k → 1 ≤ C → 0 ≤ a → 0 ≤ b → 1 ≤ h →
      (∀ n : ℤ, MeasurableSet {x | v x ≤ (n:WithTop ℤ)}) →
      (∀ n : ℕ, m {x | (n:WithTop ℤ) ≤ v x} ≤ ENNReal.ofReal (C*q^(-k*(n:ℝ)))) →
      ∀ (F : Option NNReal → X → ℂ) (T : P → Y → X → ℂ)
        (A : ℕ → Finset P) (V : Option NNReal → ℕ → P → Finset Y)
        (w : ℕ → P → ℝ) (ball : ℕ → X → Set X) (l : ℕ),
      (∀ z, Measurable (F z)) → (∀ p y, Measurable (T p y)) →
      (∀ n, ((A n).card:ℝ) ≤ C*(1+(n:ℝ))^d) →
      (∀ (n : ℕ) p, p ∈ A n → 0 < w n p) →
      (∀ z (n : ℕ) p, p ∈ A n → ((V z n p).card:ℝ)*w n p ≤ C) →
      (∀ z (n : ℕ), ((∑ p ∈ A n, (V z n p).card):ℝ) ≤ C*q^(a*((n:ℝ)+1))) →
      (∀ z (n : ℕ) p y, p ∈ A n → y ∈ V z n p →
        MeasureTheory.lintegral (m.restrict {x | v x=(n:WithTop ℤ)})
          (fun x => ENNReal.ofReal ‖T p y x‖) ≤
          ENNReal.ofReal (C*q^(-k*(n:ℝ))*w n p)) →
      (∀ z (n : ℕ) x, v x ≤ (n:WithTop ℤ) →
        F z x = ∑ p ∈ A n, ∑ y ∈ V z n p, T p y x) →
      (∀ z (n : ℕ) x p y, v x ≤ (n:WithTop ℤ) → p ∈ A n → y ∈ V z n p →
        ‖T p y x‖ ≤ C*q^(b*((n:ℝ)+1))) →
      (∀ (H : NNReal) (n : ℕ) p, h*((n:ℝ)+1) ≤ H → p ∈ A n → V (some H) n p = V none n p) →
      (∀ z (n : ℕ) x x', v x ≤ (n:WithTop ℤ) → x' ∈ ball (l*(n+1)) x →
        v x' ≤ (n:WithTop ℤ) ∧ ∀ p ∈ A n, ∀ y ∈ V z n p, T p y x'=T p y x) →
      m {x | v x=⊤}=0 ∧
      (∀ z (n : ℕ), MeasureTheory.lintegral (m.restrict {x | v x=(n:WithTop ℤ)})
        (fun x => ENNReal.ofReal ‖F z x‖) ≤
        ENNReal.ofReal (C^3*(1+(n:ℝ))^d*q^(-k*(n:ℝ)))) ∧
      (∀ z (n : ℕ) x, v x ≤ (n:WithTop ℤ) → ‖F z x‖ ≤ C^2*q^((a+b)*((n:ℝ)+1))) ∧
      (∀ (H : NNReal) (n : ℕ) x, h*((n:ℝ)+1) ≤ H → v x ≤ (n:WithTop ℤ) → F (some H) x=F none x) ∧
      (∀ z (n : ℕ) x x', v x ≤ (n:WithTop ℤ) → x' ∈ ball (l*(n+1)) x → F z x'=F z x)) := by
  classical
  intro X P Y _ _ _ m _ v d q k C a b h hq hk hc ha hb hh hv hm
    F T A V w ball l hF hT hA hw hwC hV hInt hExp hPt hStable hLoc
  have qp : 0 < q := by linarith
  have cp : 0 < C := by linarith
  have hDom (z) (n : ℕ) (x : X) (hx : v x ≤ (n : WithTop ℤ)) :
      ‖F z x‖ ≤ ∑ p ∈ A n, ∑ y ∈ V z n p, ‖T p y x‖ := by
    rw [hExp z n x hx]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ q ^ (-k)) (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hk))).const_mul C
    apply le_antisymm _ bot_le
    have lim' := (ENNReal.continuous_ofReal.tendsto _).comp lim
    simp only [mul_zero, ENNReal.ofReal_zero] at lim'
    apply ge_of_tendsto lim'
    filter_upwards with n
    refine (measure_mono (show {x | v x = ⊤} ⊆ {x | (n : WithTop ℤ) ≤ v x} from
      fun x hx => by simp [show v x = ⊤ from hx])).trans ?_
    simpa only [Function.comp_apply, Real.rpow_mul_natCast qp.le] using hm n
  · intro z n
    let S := {x | v x = (n : WithTop ℤ)}
    let G := fun p y x => ENNReal.ofReal ‖T p y x‖
    have mg (p) (y) : Measurable (G p y) := (hT p y).norm.ennreal_ofReal
    have ms (p) : Measurable (fun x => ∑ y ∈ V z n p, G p y x) :=
      Finset.measurable_fun_sum _ fun y _ => mg p y
    refine le_trans (b := ∫⁻ x in S, ∑ p ∈ A n, ∑ y ∈ V z n p, G p y x ∂m) ?_ ?_
    · apply setLIntegral_mono (Finset.measurable_fun_sum _ fun p _ => ms p)
      intro x hx
      refine (ENNReal.ofReal_le_ofReal (hDom z n x (le_of_eq hx))).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _)]
      apply Finset.sum_le_sum
      intro p _
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
    rw [lintegral_finsetSum (A n) (f := fun p x => ∑ y ∈ V z n p, G p y x) (fun p _ => ms p)]
    calc
      _ ≤ ∑ _p ∈ A n, ENNReal.ofReal (C^2 * q^(-k * (n : ℝ))) := by
        apply Finset.sum_le_sum
        intro p hp
        have wp := hw n p hp
        rw [lintegral_finsetSum (V z n p) (f := G p) (fun y _ => mg p y)]
        refine le_trans (b := ∑ _y ∈ V z n p, ENNReal.ofReal (C*q^(-k*(n:ℝ))*w n p))
          (Finset.sum_le_sum fun y hy => hInt z n p y hp hy) ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (((V z n p).card : ℝ) * w n p) * (C * q^(-k*(n:ℝ))) := by ring
          _ ≤ C * (C * q^(-k*(n:ℝ))) := mul_le_mul_of_nonneg_right (hwC z n p hp) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_right (hA n) (by positivity : 0 ≤ C^2*q^(-k*(n:ℝ)))).trans
          (le_of_eq (by ring))
  · intro z n x hx
    refine (hDom z n x hx).trans ?_
    calc
      _ ≤ ∑ p ∈ A n, ∑ _y ∈ V z n p, C*q^(b*((n:ℝ)+1)) := by
        exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun y hy => hPt z n x p y hx hp hy
      _ = ((∑ p ∈ A n, (V z n p).card) : ℝ) * (C*q^(b*((n:ℝ)+1))) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
      _ ≤ (C*q^(a*((n:ℝ)+1))) * (C*q^(b*((n:ℝ)+1))) :=
        mul_le_mul_of_nonneg_right (hV z n) (by positivity)
      _ = _ := by rw [add_mul a b, Real.rpow_add qp]; ring
  · intro H n x hH hx
    rw [hExp (some H) n x hx, hExp none n x hx]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hStable H n p hH hp]
  · intro z n x x' hx hx'
    obtain ⟨hle, he⟩ := hLoc z n x x' hx hx'
    rw [hExp z n x' hle, hExp z n x hx]
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun y hy => he p hp y hy

end Vertex145

namespace Vertex145

set_option maxHeartbeats 1000000 in
theorem partTwo : (∀ (X P Y : Type*) [MeasurableSpace X] [DecidableEq P] [DecidableEq Y]
      (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
      (v : X → WithTop ℤ) (d : ℕ) (q k C a b h : ℝ),
      1 < q → 0 < k → 1 ≤ C → 0 ≤ a → 0 ≤ b → 1 ≤ h →
      (∀ n : ℤ, MeasurableSet {x | v x ≤ (n:WithTop ℤ)}) →
      (∀ n : ℕ, m {x | (n:WithTop ℤ) ≤ v x} ≤ ENNReal.ofReal (C*q^(-k*(n:ℝ)))) →
      ∀ (F : Option NNReal → X → ℂ) (T : P → Y → X → ℂ)
        (A : ℕ → Finset P) (V : Option NNReal → ℕ → P → Finset Y)
        (w : ℕ → P → ℝ) (ball : ℕ → X → Set X) (l : ℕ),
      (∀ z, Measurable (F z)) → (∀ p y, Measurable (T p y)) →
      (∀ n, ((A n).card:ℝ) ≤ C*(1+(n:ℝ))^d) →
      (∀ (n : ℕ) p, p ∈ A n → 0 < w n p) →
      (∀ z (n : ℕ) p, p ∈ A n → ((V z n p).card:ℝ)*w n p ≤ C) →
      (∀ z (n : ℕ), ((∑ p ∈ A n, (V z n p).card):ℝ) ≤ C*q^(a*((n:ℝ)+1))) →
      (∀ z (n : ℕ) p y, p ∈ A n → y ∈ V z n p →
        MeasureTheory.lintegral (m.restrict {x | v x=(n:WithTop ℤ)})
          (fun x => ENNReal.ofReal ‖T p y x‖) ≤
          ENNReal.ofReal (C*q^(-k*(n:ℝ))*w n p)) →
      (∀ z (n : ℕ) x, v x ≤ (n:WithTop ℤ) →
        F z x = ∑ p ∈ A n, ∑ y ∈ V z n p, T p y x) →
      (∀ z (n : ℕ) x p y, v x ≤ (n:WithTop ℤ) → p ∈ A n → y ∈ V z n p →
        ‖T p y x‖ ≤ C*q^(b*((n:ℝ)+1))) →
      (∀ (H : NNReal) (n : ℕ) p, h*((n:ℝ)+1) ≤ H → p ∈ A n → V (some H) n p = V none n p) →
      (∀ z (n : ℕ) x x', v x ≤ (n:WithTop ℤ) → x' ∈ ball (l*(n+1)) x →
        v x' ≤ (n:WithTop ℤ) ∧ ∀ p ∈ A n, ∀ y ∈ V z n p, T p y x'=T p y x) →
      ∃ e B : ℝ, 0 < e ∧ (a+b+1)*e < k ∧ 1 ≤ B ∧
      m {x | v x=⊤}=0 ∧
      (∀ z (n : ℕ), MeasureTheory.lintegral (m.restrict {x | v x=(n:WithTop ℤ)})
        (fun x => ENNReal.ofReal ‖F z x‖) ≤
        ENNReal.ofReal (C^3*(1+(n:ℝ))^d*q^(-k*(n:ℝ)))) ∧
      (∀ z (n : ℕ) x, v x ≤ (n:WithTop ℤ) → ‖F z x‖ ≤ C^2*q^((a+b)*((n:ℝ)+1))) ∧
      (∀ (H : NNReal) (n : ℕ) x, h*((n:ℝ)+1) ≤ H → v x ≤ (n:WithTop ℤ) → F (some H) x=F none x) ∧
      (∀ z (n : ℕ) x x', v x ≤ (n:WithTop ℤ) → x' ∈ ball (l*(n+1)) x → F z x'=F z x) ∧
      (∀ z (n : ℕ), MeasureTheory.lintegral (m.restrict {x | (n:WithTop ℤ) ≤ v x})
        (fun x => ENNReal.ofReal ‖F z x‖ ^ (1+e)) ≤ ENNReal.ofReal (B*q^(-e*(n:ℝ)))) ∧
      (∀ z, MeasureTheory.lintegral m (fun x => ENNReal.ofReal ‖F z x‖ ^ (1+e)) < ⊤) ∧
      ∀ H : NNReal, MeasureTheory.lintegral m
        (fun x => ENNReal.ofReal ‖F (some H) x-F none x‖ ^ (1+e)) ≤
        ENNReal.ofReal (B*q^(-e*(H:ℝ)/(2*h)))) := by
  classical
  intro X P Y _ _ _ m _ v d q k C a b h hq hk hC ha hb hh hv hm F T A V w ball l
    hF hT hA hw hVW hV hI hsum hpoint hstable hconst
  obtain ⟨hz,hfirst,hsize,hstab,hball⟩ := finiteEst X P Y m v d q k C a b h
    hq hk hC ha hb hh hv hm F T A V w ball l hF hT hA hw hVW hV hI hsum hpoint hstable hconst
  let e := k/(2*(a+b+1))
  have hcp : 0 < C := by linarith
  have hqp : 0 < q := by linarith
  have he : 0 < e := by unfold e; positivity
  have hexp : (a+b+1)*e < k := by
    have hpos : 0 < a+b+1 := by positivity
    have heq : (a+b+1)*e = k/2 := by unfold e; field_simp
    linarith
  let D := C^2*q^(a+b)
  have hD : 0 < D := by unfold D; positivity
  have hp (z) (n:ℕ) x (hx : v x ≤ ((n:ℤ):WithTop ℤ)) :
      ‖F z x‖ ≤ D * (1+(n:ℝ))^d * q^((a+b)*(n:ℝ)) := by
    calc
      _ ≤ C^2*q^((a+b)*((n:ℝ)+1)) := hsize z n x hx
      _ = D * q^((a+b)*(n:ℝ)) := by
        unfold D
        rw [mul_add, mul_one, Real.rpow_add hqp]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hD.le (one_le_pow₀ (by simp))) (by positivity)
  obtain ⟨B,hB,ht,hfin,hd⟩ :=
    fastTail m v d q k (a+b) h D (C^3) e F hq (by linarith) hD (by positivity)
      he hexp hF hz hfirst hp (fun H n hn x hx => hstab H n x hn hx)
  exact ⟨e,B,he,hexp,hB,hz,hfirst,hsize,hstab,hball,ht,hfin,hd⟩

end Vertex145

open Vertex145

theorem Conjectures.EdgePublic.HcVertexMultiplicityAndDistributionLimit : (by
  classical
  exact ((∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G] [MulAction G X]
      (I J : OpenSubgroup G) (Y : X) (t : G)
      (m : MeasureTheory.Measure G) [m.IsHaarMeasure],
      IsCompact (I : Set G) → J ≤ I → (∀ j ∈ J, j • Y = Y) →
      let A := {g : G | g ∈ I ∧ t⁻¹*g*t ∈ J}
      let B := {g : G | g ∈ I ∧ t⁻¹*g*t ∈ I}
      let S := {x : X | ∃ i ∈ I, x=i • (t • Y)}
      let k := (J.toSubgroup.comap I.toSubgroup.subtype).index
      S.Finite ∧ 0 < m A ∧ m A < ⊤ ∧
      m B ≤ (k:ENNReal)*m A ∧
      (S.ncard:ENNReal)*m A ≤ m (I:Set G) ∧
      (S.ncard:ENNReal)*m B ≤ (k:ENNReal)*m (I:Set G)) ∧
    (∀ (X P Y : Type*) [MeasurableSpace X] [DecidableEq P] [DecidableEq Y]
      (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
      (v : X → WithTop ℤ) (d : ℕ) (q k C a b h : ℝ),
      1 < q → 0 < k → 1 ≤ C → 0 ≤ a → 0 ≤ b → 1 ≤ h →
      (∀ n : ℤ, MeasurableSet {x | v x ≤ (n:WithTop ℤ)}) →
      (∀ n : ℕ, m {x | (n:WithTop ℤ) ≤ v x} ≤ ENNReal.ofReal (C*q^(-k*(n:ℝ)))) →
      ∀ (F : Option NNReal → X → ℂ) (T : P → Y → X → ℂ)
        (A : ℕ → Finset P) (V : Option NNReal → ℕ → P → Finset Y)
        (w : ℕ → P → ℝ) (ball : ℕ → X → Set X) (l : ℕ),
      (∀ z, Measurable (F z)) → (∀ p y, Measurable (T p y)) →
      (∀ n, ((A n).card:ℝ) ≤ C*(1+(n:ℝ))^d) →
      (∀ (n : ℕ) p, p ∈ A n → 0 < w n p) →
      (∀ z (n : ℕ) p, p ∈ A n → ((V z n p).card:ℝ)*w n p ≤ C) →
      (∀ z (n : ℕ), ((∑ p ∈ A n, (V z n p).card):ℝ) ≤ C*q^(a*((n:ℝ)+1))) →
      (∀ z (n : ℕ) p y, p ∈ A n → y ∈ V z n p →
        MeasureTheory.lintegral (m.restrict {x | v x=(n:WithTop ℤ)})
          (fun x => ENNReal.ofReal ‖T p y x‖) ≤
          ENNReal.ofReal (C*q^(-k*(n:ℝ))*w n p)) →
      (∀ z (n : ℕ) x, v x ≤ (n:WithTop ℤ) →
        F z x = ∑ p ∈ A n, ∑ y ∈ V z n p, T p y x) →
      (∀ z (n : ℕ) x p y, v x ≤ (n:WithTop ℤ) → p ∈ A n → y ∈ V z n p →
        ‖T p y x‖ ≤ C*q^(b*((n:ℝ)+1))) →
      (∀ (H : NNReal) (n : ℕ) p, h*((n:ℝ)+1) ≤ H → p ∈ A n → V (some H) n p = V none n p) →
      (∀ z (n : ℕ) x x', v x ≤ (n:WithTop ℤ) → x' ∈ ball (l*(n+1)) x →
        v x' ≤ (n:WithTop ℤ) ∧ ∀ p ∈ A n, ∀ y ∈ V z n p, T p y x'=T p y x) →
      ∃ e B : ℝ, 0 < e ∧ (a+b+1)*e < k ∧ 1 ≤ B ∧
      m {x | v x=⊤}=0 ∧
      (∀ z (n : ℕ), MeasureTheory.lintegral (m.restrict {x | v x=(n:WithTop ℤ)})
        (fun x => ENNReal.ofReal ‖F z x‖) ≤
        ENNReal.ofReal (C^3*(1+(n:ℝ))^d*q^(-k*(n:ℝ)))) ∧
      (∀ z (n : ℕ) x, v x ≤ (n:WithTop ℤ) → ‖F z x‖ ≤ C^2*q^((a+b)*((n:ℝ)+1))) ∧
      (∀ (H : NNReal) (n : ℕ) x, h*((n:ℝ)+1) ≤ H → v x ≤ (n:WithTop ℤ) → F (some H) x=F none x) ∧
      (∀ z (n : ℕ) x x', v x ≤ (n:WithTop ℤ) → x' ∈ ball (l*(n+1)) x → F z x'=F z x) ∧
      (∀ z (n : ℕ), MeasureTheory.lintegral (m.restrict {x | (n:WithTop ℤ) ≤ v x})
        (fun x => ENNReal.ofReal ‖F z x‖ ^ (1+e)) ≤ ENNReal.ofReal (B*q^(-e*(n:ℝ)))) ∧
      (∀ z, MeasureTheory.lintegral m (fun x => ENNReal.ofReal ‖F z x‖ ^ (1+e)) < ⊤) ∧
      ∀ H : NNReal, MeasureTheory.lintegral m
        (fun x => ENNReal.ofReal ‖F (some H) x-F none x‖ ^ (1+e)) ≤
        ENNReal.ofReal (B*q^(-e*(H:ℝ)/(2*h)))) ∧
    (∀ (G V : Type*) [Group G] [AddCommGroup V] [Module ℂ V]
      (R : G →* (V ≃ₗ[ℂ] V)) (K : Subgroup G) (r : ℕ), 0 < r →
      let fixed := fun H : Subgroup G =>
        ⨅ g : H, LinearMap.ker ((R g.val).toLinearMap-LinearMap.id)
      Submodule.span ℂ {v : V | ∃ g : G, ∃ w ∈ fixed K, v=R g w}=⊤ →
      ∀ (J : Fin r → ℕ → Subgroup G) (Q : ℕ → V →ₗ[ℂ] V),
      (∀ i, ∃ m : ℕ, ∀ l, m ≤ l → J i l ≤ K) →
      (∀ m, (Q m).comp (Q m)=Q m) →
      (∀ m g v, v ∈ LinearMap.range (Q m) → R g v ∈ LinearMap.range (Q m)) →
      (∀ m i, fixed (J i m) ≤ LinearMap.range (Q m)) →
      ∃ m : ℕ, ∀ l, m ≤ l →
        (∀ i, fixed K ≤ fixed (J i l)) ∧ Q l=LinearMap.id ∧
        ∀ P : NNReal → V →ₗ[ℂ] V,
          (∀ v ∈ LinearMap.range (Q l), ∃ H : NNReal, ∀ H', H ≤ H' → P H' v=v) →
          ∀ U : Subgroup G, FiniteDimensional ℂ (fixed U) →
          ∃ H : NNReal, ∀ H', H ≤ H' → ∀ v ∈ fixed U, P H' v=v) ∧
    (∀ (X V W : Type*) [MeasurableSpace X]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [FiniteDimensional ℂ W]
      (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
      (P : NNReal → V →ₗ[ℂ] V) (i : W →ₗ[ℂ] V) (A : V →ₗ[ℂ] W)
      (F : NNReal → X → ℂ) (f z : X → ℂ) (e : ℝ),
      0 < e → Measurable f → (∀ H, Measurable (F H)) → Measurable z →
      (∃ C : ℝ, ∀ x, ‖z x‖ ≤ C) →
      MeasureTheory.Integrable (fun x => ‖f x‖^(1+e)) m →
      Filter.Tendsto
        (fun H => MeasureTheory.lintegral m (fun x => ENNReal.ofReal ‖F H x-f x‖^(1+e)))
        Filter.atTop (nhds 0) →
      (∃ H : NNReal, ∀ H', H ≤ H' → ∀ w, P H' (i w)=i w) →
      (∀ H, (∫ x, z x*F H x ∂m)=LinearMap.trace ℂ W (A.comp ((P H).comp i))) →
      (∃ H : NNReal, ∀ H', H ≤ H' →
        (∫ x, z x*F H' x ∂m)=LinearMap.trace ℂ W (A.comp i)) ∧
      (∫ x, z x*f x ∂m)=LinearMap.trace ℂ W (A.comp i)))) := by
  exact ⟨partOne, partTwo, partThree, partFour⟩
