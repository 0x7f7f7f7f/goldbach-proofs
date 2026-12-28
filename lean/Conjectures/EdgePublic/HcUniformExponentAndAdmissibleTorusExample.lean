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
    (v : X → WithTop ℤ) (q b r K A : ℝ) (W : NNReal → X → ENNReal)
    (hq : 1 < q) (hb : 0 < b) (hr : 0 < r) (hK : 0 < K)
    (hall : ∀ H, (∫⁻ x, W H x ∂μ) ≤ ENNReal.ofReal K)
    (ht : ∀ H (n:ℕ), (∫⁻ x in {x:X | ((n:ℤ):WithTop ℤ) ≤ v x}, W H x ∂μ) ≤
      ENNReal.ofReal (K*q^(-(r/2)*(n:ℝ))))
    (hs : ∀ (H:NNReal) (n:ℕ), b*((n:ℝ)+1) + A ≤ (H:ℝ) →
      ∀ x, v x ≤ ((n:ℤ):WithTop ℤ) → W H x = 0) :
    ∃ C:ℝ, 0<C ∧ ∀ H:NNReal, (∫⁻ x, W H x ∂μ) ≤ ENNReal.ofReal (C*q^(-(r/(2*b))*(H:ℝ))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨K * q ^ (r/2 + r/2 * (A/b)), by positivity, ?_⟩
  intro H
  let N := ⌊((H:ℝ)-A) / b⌋₊
  have hnext : (H:ℝ) / b - A/b < (N:ℝ) + 1 := by rw [← sub_div]; exact Nat.lt_floor_add_one _
  have hbound : (∫⁻ x, W H x ∂μ) ≤ ENNReal.ofReal (K * q ^ (-(r/2)*(N:ℝ))) := by
    cases hcase : N with
    | zero => simpa using hall H
    | succ n =>
      have hN : (n.succ:ℝ) ≤ ((H:ℝ)-A) / b :=
        (Nat.le_floor_iff' (Nat.succ_ne_zero n)).mp (le_of_eq hcase.symm)
      rw [Nat.cast_succ] at hN
      have hcut : b*((n:ℝ)+1) + A ≤ (H:ℝ) := by
        rw [mul_comm, ← le_sub_iff_add_le]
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
    (d:ℕ) (q κ σ b B L ε A : ℝ) (F : Option NNReal → X → ℂ)
    (hq : 1 < q) (hb : 0 < b) (hB : 0 < B) (hL : 0 < L)
    (hε : 0 < ε) (he : (σ+1)*ε < κ)
    (hF : ∀ τ, Measurable (F τ)) (hz : μ {x | v x=⊤} = 0)
    (hfirst : ∀ τ (n:ℕ), (∫⁻ x in {x:X | v x=((n:ℤ):WithTop ℤ)}, ENNReal.ofReal ‖F τ x‖ ∂μ) ≤
        ENNReal.ofReal (L*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))))
    (hpoint : ∀ τ (n:ℕ) x, v x ≤ ((n:ℤ):WithTop ℤ) →
      ‖F τ x‖ ≤ B * (1+(n:ℝ))^d * q^(σ*(n:ℝ)))
    (hstab : ∀ (H:NNReal) (n:ℕ), b*((n:ℝ)+1) + A ≤ (H:ℝ) →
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
  have vanish (H:NNReal) (n:ℕ) (hn : b*((n:ℝ)+1) + A ≤ (H:ℝ))
      (x:X) (hx : v x ≤ ((n:ℤ):WithTop ℤ)) : P (E H) x = 0 := by
    unfold P E
    rw [hstab H n hn x hx, sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, zero_mul]
  obtain ⟨R,hR,hcut⟩ := cutoffRate μ v q b ε K A (fun H => P (E H)) hq hb hε hK whole trunc vanish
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

namespace Torus135

theorem charTwo : (∀ (U : Type*) [CommGroup U] [TopologicalSpace U] [IsTopologicalGroup U]
      [CompactSpace U] [T2Space U] [Infinite U] [MeasurableSpace U] [BorelSpace U]
      (B : ℕ → OpenSubgroup U), Antitone B →
      (∀ O : Set U, IsOpen O → 1 ∈ O → ∃ n, (B n:Set U) ⊆ O) →
      ∀ (m : MeasureTheory.Measure U) [m.IsHaarMeasure]
        [MeasureTheory.IsProbabilityMeasure m],
      let C := {f : U →* ℂˣ // IsLocallyConstant (fun u => (f u:ℂ))}
      Infinite C → (∀ K : OpenSubgroup U, Set.Finite {x : C | ∀ u ∈ K, (x.val u:ℂ)=1}) →
      letI : DecidableEq C := Classical.decEq C
      let G := Multiplicative ℤ × U
      let act := fun (g : G) (f : C →₀ ℂ) =>
        f.sum (fun x a => Finsupp.single x ((x.val g.2:ℂ)*a))
      let fixed := fun K : OpenSubgroup G =>
        Finsupp.supported ℂ ℂ {x : C | ∀ g ∈ K, (x.val g.2:ℂ)=1}
      (∀ f : C →₀ ℂ, act 1 f=f) ∧
      (∀ g h f, act (g*h) f=act g (act h f)) ∧
      (∀ g f h, act g (f+h)=act g f+act g h) ∧
      (∀ g (a : ℂ) f, act g (a • f)=a • act g f) ∧
      (∀ (z : ℤ) f, act (Multiplicative.ofAdd z,1) f=f) ∧
      (∀ f : C →₀ ℂ, ∃ K : OpenSubgroup G, ∀ g ∈ K, act g f=f) ∧
      (∀ K : OpenSubgroup G,
        (∀ f : C →₀ ℂ, (f ∈ fixed K ↔ ∀ g ∈ K, act g f=f)) ∧
        FiniteDimensional ℂ (fixed K) ∧
        Submodule.span ℂ {v : C →₀ ℂ | ∃ g : G, ∃ w ∈ fixed K, v=act g w} ≠ ⊤)) := by
  classical
  intro U _ _ _ _ _ _ _ _ B hB hb m _ _ C hInf hfin G act fixed
  have hact (g : G) (f : C →₀ ℂ) (x : C) : act g f x = (x.val g.2 : ℂ) * f x := by
    dsimp only [act]
    rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single x]
    · exact Finsupp.single_eq_same
    · intro y _ hy
      exact Finsupp.single_eq_of_ne (Ne.symm hy)
    · intro hx
      rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hx, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    ext x
    simp [hact]
  · intro g h f
    ext x
    simp [hact, show (g*h).2 = g.2 * h.2 from rfl, mul_assoc]
  · intro g f h
    ext x
    simp [hact, mul_add]
  · intro g a f
    ext x
    simp only [hact, Finsupp.smul_apply, smul_eq_mul]
    ring
  · intro z f
    ext x
    simp [hact]
  · intro f
    let O := ⋂ x ∈ f.support, {u : U | (x.val u : ℂ) = 1}
    have ho : IsOpen O := isOpen_biInter_finset fun x _ => x.property {1}
    have hone : (1 : U) ∈ O := by simp [O]
    obtain ⟨n, hn⟩ := hb O ho hone
    refine ⟨(⊤ : OpenSubgroup (Multiplicative ℤ)).prod (B n), ?_⟩
    intro g hg
    ext x
    rw [hact]
    by_cases hx : x ∈ f.support
    · have h : (x.val g.2 : ℂ) = 1 := Set.mem_iInter₂.mp (hn hg.2) x hx
      rw [h, one_mul]
    · rw [Finsupp.notMem_support_iff.mp hx, mul_zero]
  · intro K
    let S := {x : C | ∀ g ∈ K, (x.val g.2 : ℂ) = 1}
    let j : U →* G :=
      { toFun := fun u => (1, u)
        map_one' := rfl
        map_mul' := by intro u v; exact Prod.ext (one_mul _).symm rfl }
    have hj : Continuous j := continuous_const.prodMk continuous_id
    have hs : S.Finite := by
      apply (hfin (K.comap j hj)).subset
      intro x hx u hu
      exact hx (j u) hu
    refine ⟨?_, ?_, ?_⟩
    · intro f
      change f ∈ Finsupp.supported ℂ ℂ S ↔ _
      rw [Finsupp.mem_supported]
      constructor
      · intro hf g hg
        ext x
        rw [hact]
        by_cases hx : x ∈ f.support
        · rw [hf hx g hg, one_mul]
        · rw [Finsupp.notMem_support_iff.mp hx, mul_zero]
      · intro hf x hx g hg
        apply mul_right_cancel₀ (Finsupp.mem_support_iff.mp hx)
        rw [one_mul, ← hact, hf g hg]
    · change FiniteDimensional ℂ (Finsupp.supported ℂ ℂ S)
      rw [Finsupp.supported_eq_span_single, ← Submodule.fg_iff_finiteDimensional]
      exact Submodule.fg_span (hs.image _)
    · intro he
      have hle : ⊤ ≤ Finsupp.supported ℂ ℂ S := by
        rw [← he]
        apply Submodule.span_le.mpr
        rintro v ⟨g, w, hw, rfl⟩
        change act g w ∈ Finsupp.supported ℂ ℂ S
        rw [Finsupp.mem_supported']
        intro x hx
        have hw' : w ∈ Finsupp.supported ℂ ℂ S := hw
        rw [hact, (Finsupp.mem_supported' ℂ w).mp hw' x hx, mul_zero]
      apply Set.infinite_univ (α := C)
      apply hs.subset
      intro x _
      have hx := hle (Submodule.mem_top (x := Finsupp.single x (1 : ℂ)))
      exact (Finsupp.mem_supported ℂ _).mp hx (Finsupp.mem_support_iff.mpr (by simp))

end Torus135

namespace Torus135

theorem charOne : (∀ (U : Type*) [CommGroup U] [TopologicalSpace U] [IsTopologicalGroup U]
      [CompactSpace U] [T2Space U] [Infinite U] [MeasurableSpace U] [BorelSpace U]
      (B : ℕ → OpenSubgroup U), Antitone B →
      (∀ O : Set U, IsOpen O → 1 ∈ O → ∃ n, (B n:Set U) ⊆ O) →
      ∀ (m : MeasureTheory.Measure U) [m.IsHaarMeasure]
        [MeasureTheory.IsProbabilityMeasure m],
      let C := {f : U →* ℂˣ // IsLocallyConstant (fun u => (f u:ℂ))}
      Infinite C ∧ (∀ K : OpenSubgroup U, Set.Finite {x : C | ∀ u ∈ K, (x.val u:ℂ)=1}) ∧
      (∀ K : OpenSubgroup U, ∀ u : U, u ∉ K → ∃ x : C, (∀ v ∈ K, (x.val v:ℂ)=1) ∧ (x.val u:ℂ) ≠ 1)) := by
  classical
  intro U _ _ _ _ _ _ _ _ B _hanti hbase m _ _ C
  have hsep (K : OpenSubgroup U) (u : U) (hu : u ∉ K) :
      ∃ x : C, (∀ v ∈ K, (x.val v:ℂ) = 1) ∧ (x.val u:ℂ) ≠ 1 := by
    let Q := U ⧸ K.toSubgroup
    let π : U →* Q := QuotientGroup.mk' K.toSubgroup
    have hne : Additive.ofMul (π u) ≠ 0 := by
      intro he
      change π u = 1 at he
      exact hu ((QuotientGroup.eq_one_iff u).mp he)
    obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hne
    let f : U →* ℂˣ :=
      { toFun := fun v => (ψ.val_isUnit (Additive.ofMul (π v))).unit
        map_one' := by
          apply Units.ext
          change ψ (Additive.ofMul (π 1)) = 1
          rw [map_one]
          exact ψ.map_zero_eq_one
        map_mul' := by
          intro x y
          apply Units.ext
          change ψ (Additive.ofMul (π (x*y))) =
            ψ (Additive.ofMul (π x)) * ψ (Additive.ofMul (π y))
          rw [map_mul]
          exact ψ.map_add_eq_mul _ _ }
    have hcont : Continuous π := QuotientGroup.continuous_mk
    have hlc : IsLocallyConstant (fun v => (f v : ℂ)) :=
      ((IsLocallyConstant.iff_continuous π).mpr hcont).comp
        (fun a => ψ (Additive.ofMul a))
    refine ⟨⟨f, hlc⟩, ?_, hψ⟩
    intro v hv
    change ψ (Additive.ofMul (π v)) = 1
    rw [show π v = 1 from (QuotientGroup.eq_one_iff v).mpr hv]
    exact ψ.map_zero_eq_one
  refine ⟨?_, ?_, hsep⟩
  · rw [← not_finite_iff_infinite]
    intro hC
    have he : ({1} : Set U) = ⋂ x : C, {u : U | (x.val u:ℂ) = 1} := by
      ext u
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro rfl x
        simp
      · intro h
        by_contra hne
        obtain ⟨n, hn⟩ := hbase ({u}ᶜ) isClosed_singleton.isOpen_compl
          (by simpa using Ne.symm hne)
        have hnot : u ∉ B n := fun hu => hn hu (Set.mem_singleton u)
        obtain ⟨x, _, hx⟩ := hsep (B n) u hnot
        exact hx (h x)
    have hd : DiscreteTopology U := discreteTopology_iff_isOpen_singleton_one.mpr (by
      rw [he]
      exact isOpen_iInter_of_finite fun x => x.property.isOpen_fiber 1)
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite U)) finite_of_compact_of_discrete
  · intro K
    let Q := U ⧸ K.toSubgroup
    let D := {x : C | ∀ u ∈ K, (x.val u:ℂ) = 1}
    let descend (x : D) : Q →* ℂˣ :=
      QuotientGroup.lift K.toSubgroup x.val.val (by
        intro u hu
        exact Units.ext (x.property u hu))
    let χ (x : D) : AddChar (Additive Q) ℂ :=
      { toFun := fun q => (descend x q.toMul : ℂ)
        map_zero_eq_one' := by
          change (descend x 1 : ℂ) = 1
          simp
        map_add_eq_mul' := by
          intro p q
          change (descend x (p.toMul * q.toMul) : ℂ) =
            (descend x p.toMul : ℂ) * (descend x q.toMul : ℂ)
          rw [map_mul, Units.val_mul] }
    refine Set.finite_coe_iff.mp (Finite.of_injective χ ?_)
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply MonoidHom.ext
    intro u
    apply Units.ext
    exact DFunLike.congr_fun hxy (Additive.ofMul (QuotientGroup.mk u))

theorem partOne : (∀ (I : Type*) (q A c C8 C9 C19 : ℝ) (r : ℕ),
      1 < q → 0 ≤ c → 0 ≤ C8 → 0 ≤ C9 → 0 ≤ C19 → C8+1 ≤ A →
      ∀ (z z' B : I → ℝ) (R : I → ℕ → ℕ → ℝ) (N : I → ℕ → ℝ),
      (∀ i, 0 ≤ z i ∧ z i+C9+C19 ≤ z' i ∧ 0 < B i) →
      (∀ i n, R i n 0=(n:ℝ)+1) →
      (∀ i n k, R i n (k+1) ≤ A*R i n k+z i) →
      (∀ i n, N i n ≤ B i*q^(c*R i n r)) →
      (∀ i (n s : ℕ) L, A*((n:ℝ)+s+1)+z' i < L →
        C8*((n:ℝ)+s+1)+z i+n+C9 < L-C19) ∧
      ∃ b c0 : ℝ, 1 ≤ b ∧ 0 ≤ c0 ∧
        ∃ D M : I → ℝ, (∀ i, 0 ≤ D i ∧ 0 < M i) ∧
        ∀ i n, R i n r ≤ b*((n:ℝ)+1)+D i ∧ N i n ≤ M i*q^(c0*(n:ℝ))) := by
  intro I q A c C8 C9 C19 r hq hc h8 _h9 _h19 hA
    z z' B R N hz hzero hstep hN
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have hq0 : 0 < q := zero_lt_one.trans hq
  constructor
  · intro i n s L hL
    have hmul := mul_le_mul_of_nonneg_right hA
      (show (0 : ℝ) ≤ (n : ℝ) + s + 1 by positivity)
    linarith [(hz i).2.1, Nat.cast_nonneg (α := ℝ) s]
  have haff (k : ℕ) : ∃ (b : ℝ) (D : I → ℝ), 1 ≤ b ∧ (∀ i, 0 ≤ D i) ∧
      ∀ i n, R i n k ≤ b * ((n:ℝ)+1) + D i := by
    induction k with
    | zero =>
      refine ⟨1, fun _ => 0, le_rfl, fun _ => le_rfl, ?_⟩
      intro i n
      simp [hzero]
    | succ k ih =>
      obtain ⟨b, D, hb, hD, hle⟩ := ih
      refine ⟨A*b, fun i => A*D i+z i, one_le_mul_of_one_le_of_one_le hA1 hb,
        fun i => add_nonneg (mul_nonneg hA0 (hD i)) (hz i).1, ?_⟩
      intro i n
      apply (hstep i n k).trans
      calc
        _ ≤ A * (b * ((n:ℝ)+1) + D i) + z i :=
          by gcongr; exact hle i n
        _ = _ := by ring
  obtain ⟨b, D, hb, hD, hR⟩ := haff r
  refine ⟨b, c*b, hb, mul_nonneg hc (zero_le_one.trans hb), D,
    fun i => B i * q^(c*(b+D i)), ?_, ?_⟩
  · intro i
    exact ⟨hD i, mul_pos (hz i).2.2 (Real.rpow_pos_of_pos hq0 _)⟩
  · intro i n
    refine ⟨hR i n, (hN i n).trans ?_⟩
    rw [mul_assoc, ← Real.rpow_add hq0]
    apply mul_le_mul_of_nonneg_left _ (hz i).2.2.le
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    calc
      _ ≤ c * (b * ((n:ℝ) + 1) + D i) := mul_le_mul_of_nonneg_left (hR i n) hc
      _ = _ := by ring

end Torus135

namespace Torus135

open MeasureTheory

theorem charThree :
(∀ (U : Type*) [CommGroup U] [TopologicalSpace U] [IsTopologicalGroup U]
      [CompactSpace U] [T2Space U] [Infinite U] [MeasurableSpace U] [BorelSpace U]
      (B : ℕ → OpenSubgroup U), Antitone B →
      (∀ O : Set U, IsOpen O → 1 ∈ O → ∃ n, (B n:Set U) ⊆ O) →
      ∀ (m : MeasureTheory.Measure U) [m.IsHaarMeasure]
        [MeasureTheory.IsProbabilityMeasure m],
      let C := {f : U →* ℂˣ // IsLocallyConstant (fun u => (f u:ℂ))}
      (∀ K : OpenSubgroup U, Set.Finite {x : C | ∀ u ∈ K, (x.val u:ℂ)=1}) →
      (∀ K : OpenSubgroup U, ∀ u : U, u ∉ K → ∃ x : C, (∀ v ∈ K, (x.val v:ℂ)=1) ∧ (x.val u:ℂ) ≠ 1) →
      (∀ f : U → ℂ, IsLocallyConstant f →
        let a := fun x : C => ∫ u, f u*(x.val u:ℂ) ∂m
        Set.Finite {x : C | a x ≠ 0} ∧ HasSum a (f 1))) := by
  classical
  intro U _ _ _ _ _ _ _ _ B _ hB m _ _ C hfin hsep f hf a
  let E := {p : U × U | f (p.1 * p.2) = f p.2}
  have hE : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have h₁ := (hf.comp_continuous (continuous_mul (M := U))).eventually_eq p
    have h₂ := (hf.comp_continuous continuous_snd).eventually_eq p
    filter_upwards [h₁, h₂] with q hq hq'
    exact hq.trans (Eq.trans hp hq'.symm)
  have hsub : ({1} : Set U) ×ˢ (Set.univ : Set U) ⊆ E := by
    rintro ⟨u, v⟩ ⟨hu, _⟩
    change u = 1 at hu
    change f (u * v) = f v
    rw [hu, one_mul]
  obtain ⟨O, T, hO, _, h1, hT, hOT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hE hsub
  obtain ⟨n, hn⟩ := hB O hO (h1 rfl)
  let H := B n
  have hfix (u : U) (hu : u ∈ H) (v : U) : f (u * v) = f v :=
    hOT (a := (u, v)) ⟨hn hu, hT (Set.mem_univ v)⟩
  let S : Finset C := (hfin H).toFinset
  have hS (x : C) : x ∈ S ↔ ∀ u ∈ H, (x.val u : ℂ) = 1 :=
    (hfin H).mem_toFinset
  have hcoef (g : U → ℂ) (x : C) (u : U) (hu : ∀ v, g (u*v) = g v)
      (hnz : (∫ v, g v * (x.val v : ℂ) ∂m) ≠ 0) : (x.val u : ℂ) = 1 := by
    apply (mul_eq_right₀ hnz).mp
    rw [← integral_const_mul]
    calc
      _ = ∫ v, g (u*v) * (x.val (u*v) : ℂ) ∂m := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro v
        simp only [hu, map_mul, Units.val_mul]
        ring
      _ = _ := integral_mul_left_eq_self (μ := m) (fun v => g v * (x.val v : ℂ)) u
  have hsupp (x : C) (hx : a x ≠ 0) : x ∈ S :=
    (hS x).mpr fun u hu => hcoef f x u (hfix u hu) hx
  refine ⟨S.finite_toSet.subset (fun x hx => hsupp x hx), ?_⟩
  have hsum : HasSum a (∑ x ∈ S, a x) :=
    hasSum_sum_of_ne_finset_zero (fun x hx => by_contra fun h => hx (hsupp x h))
  have hvanish (u : U) (hu : u ∉ H) : ∑ x ∈ S, (x.val u : ℂ) = 0 := by
    obtain ⟨y, hy, hyu⟩ := hsep H u hu
    let tr : C → C := fun x => ⟨y.val * x.val, y.property.mul x.property⟩
    have htr (x : C) (v : U) : ((tr x).val v : ℂ) = (y.val v : ℂ) * (x.val v : ℂ) := rfl
    have hmap : Set.MapsTo tr (S : Set C) (S : Set C) := by
      intro x hx
      apply (hS (tr x)).mpr
      intro v hv
      rw [htr, hy v hv, (hS x).mp hx v hv, one_mul]
    have hinj : Function.Injective tr := by
      intro x x' he
      exact Subtype.ext (mul_left_cancel (show y.val * x.val = y.val * x'.val from
        congrArg Subtype.val he))
    have hbij := (S.finite_toSet.injOn_iff_bijOn_of_mapsTo hmap).mp hinj.injOn
    by_contra hne
    apply hyu
    apply (mul_eq_right₀ hne).mp
    rw [Finset.mul_sum]
    exact Finset.sum_nbij tr (fun _ hx => hmap hx) hinj.injOn hbij.surjOn
      (fun x _ => (htr x u).symm)
  let t : C := ⟨1, IsLocallyConstant.const (1 : ℂ)⟩
  have ht : t ∈ S := (hS t).mpr fun _ _ => rfl
  have hnorm : (∑ x ∈ S, ∫ u, (x.val u : ℂ) ∂m) = 1 := by
    rw [Finset.sum_eq_single_of_mem t ht]
    · change (∫ _ : U, (1 : ℂ) ∂m) = 1
      simp
    intro x _ hxt
    by_contra hnz
    apply hxt
    apply Subtype.ext
    apply MonoidHom.ext
    intro u
    apply Units.ext
    exact hcoef (fun _ => 1) x u (fun _ => rfl) (by simpa only [one_mul] using hnz)
  have htot : ∑ x ∈ S, a x = f 1 := by
    calc
      _ = ∫ u, ∑ x ∈ S, f u * (x.val u : ℂ) ∂m :=
        (integral_finsetSum S (f := fun x u => f u * (x.val u : ℂ))
          (fun x _ => (hf.continuous.mul x.property.continuous).integrable_of_hasCompactSupport
            (.of_compactSpace _))).symm
      _ = ∫ u, f 1 * ∑ x ∈ S, (x.val u : ℂ) ∂m := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro u
        simp only [← Finset.mul_sum]
        by_cases hu : u ∈ H
        · have he : f u = f 1 := by simpa only [mul_one] using hfix u hu 1
          rw [he]
        · rw [hvanish u hu, mul_zero, mul_zero]
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum S (f := fun x u => (x.val u : ℂ))
          (fun x _ => x.property.continuous.integrable_of_hasCompactSupport
            (.of_compactSpace _)), hnorm, mul_one]
  rwa [htot] at hsum

end Torus135

namespace Torus135
open MeasureTheory Filter
open scoped Topology ENNReal

theorem partTwo : (∀ (I X : Type*) [MeasurableSpace X]
      (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
      (v : X → WithTop ℤ) (q k c b : ℝ) (d : ℕ),
      1 < q → 0 < k → 0 ≤ c → 1 ≤ b →
      (∀ n : ℤ, MeasurableSet {x | v x ≤ (n:WithTop ℤ)}) →
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        m {x | (n:WithTop ℤ) ≤ v x} ≤ ENNReal.ofReal (C*q^(-k*(n:ℝ)))) →
      ∀ (B D A : I → ℝ) (F : I → Option NNReal → X → ℂ),
      (∀ i, 1 ≤ B i ∧ 0 ≤ D i ∧ 0 ≤ A i) →
      (∀ i z, Measurable (F i z)) →
      (∀ i z (n : ℕ), MeasureTheory.lintegral (m.restrict {x | v x=(n:WithTop ℤ)})
        (fun x => ENNReal.ofReal ‖F i z x‖) ≤
        ENNReal.ofReal (B i*(1+(n:ℝ))^d*q^(-k*(n:ℝ)))) →
      (∀ i z (n : ℕ) x, v x ≤ (n:WithTop ℤ) →
        ‖F i z x‖ ≤ B i*q^(c*((n:ℝ)+1)+D i)) →
      (∀ i (H : NNReal) (n : ℕ) x, b*((n:ℝ)+1)+A i ≤ H →
        v x ≤ (n:WithTop ℤ) → F i (some H) x=F i none x) →
      ∃ e : ℝ, 0 < e ∧ (c+1)*e < k ∧
        ∀ i, ∃ C : ℝ, 1 ≤ C ∧
        (∀ z (n : ℕ), MeasureTheory.lintegral (m.restrict {x | (n:WithTop ℤ) ≤ v x})
          (fun x => ENNReal.ofReal ‖F i z x‖^(1+e)) ≤
          ENNReal.ofReal (C*q^(-e*(n:ℝ)))) ∧
        (∀ z, MeasureTheory.lintegral m (fun x => ENNReal.ofReal ‖F i z x‖^(1+e)) < ⊤) ∧
        ∀ H : NNReal, MeasureTheory.lintegral m
          (fun x => ENNReal.ofReal ‖F i (some H) x-F i none x‖^(1+e)) ≤
          ENNReal.ofReal (C*q^(-e*(H:ℝ)/(2*b)))) := by
  classical
  intro I X _ m _ v q k c b d hq hk hc hb _ hm B D A F hB hF hs hp hstab
  have qp : 0 < q := zero_lt_one.trans hq
  have bp : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨C,_,hm⟩ := hm
  have hz : m {x | v x = ⊤} = 0 := by
    have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ q ^ (-k)) (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hk))).const_mul C
    apply le_antisymm _ bot_le
    have lim' := (ENNReal.continuous_ofReal.tendsto _).comp lim
    simp only [mul_zero, ENNReal.ofReal_zero] at lim'
    apply ge_of_tendsto lim'
    filter_upwards with n
    refine (measure_mono (show {x | v x = ⊤} ⊆ {x | (n : WithTop ℤ) ≤ v x} from
      fun x hx => by simp [show v x = ⊤ from hx])).trans ?_
    simpa only [Function.comp_apply, Real.rpow_mul_natCast qp.le] using hm n
  obtain ⟨e,he,he'⟩ := exists_between (show (0:ℝ) < k/(c+1) by positivity)
  have hec : (c+1)*e < k := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp he'
  refine ⟨e,he,hec,?_⟩
  intro i
  have Bi : 0 < B i := zero_lt_one.trans_le (hB i).1
  refine Vertex145.fastTail m v d q k c b (B i*q^(c+D i)) (B i) e (A i) (F i)
    hq bp (by positivity) Bi he hec (hF i) hz (hs i) ?_ (fun H n hn x => hstab i H n x hn)
  intro z n x hx
  refine (hp i z n x hx).trans ?_
  rw [show c*((n:ℝ)+1)+D i = (c+D i) + c*(n:ℝ) by ring, Real.rpow_add qp,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by simp))) (by positivity)

end Torus135

namespace Torus135
open MeasureTheory Filter
open scoped Topology ENNReal

theorem charFour : (∀ (U : Type*) [CommGroup U] [TopologicalSpace U] [IsTopologicalGroup U]
      [CompactSpace U] [T2Space U] [Infinite U] [MeasurableSpace U] [BorelSpace U]
      (B : ℕ → OpenSubgroup U), Antitone B →
      (∀ O : Set U, IsOpen O → 1 ∈ O → ∃ n, (B n:Set U) ⊆ O) →
      ∀ (m : MeasureTheory.Measure U) [m.IsHaarMeasure]
        [MeasureTheory.IsProbabilityMeasure m],
      m ({1}:Set U)=0 ∧
      ∀ K : OpenSubgroup U,
        ¬∃ f : U → ℂ, MeasureTheory.Integrable f (m.restrict (K:Set U)) ∧
          ∀ z : U → ℂ, IsLocallyConstant z → Function.support z ⊆ (K:Set U) →
            (∫ u in (K:Set U), f u*z u ∂m)=z 1) := by
  classical
  intro U _ _ _ _ _ _ _ _ B hanti hbase m _ _
  have hzero : m ({1} : Set U) = 0 := by
    by_contra hn
    exact (measure_ne_top m Set.univ)
      (Set.infinite_univ.meas_eq_top ⟨_, hn, fun x _ => (Measure.haar_singleton _ _).ge⟩)
  refine ⟨hzero, ?_⟩
  intro K hex
  obtain ⟨f,hf,hrep⟩ := hex
  obtain ⟨N,hN⟩ := hbase K K.isOpen K.one_mem
  have hlim := tendsto_setIntegral_of_antitone (μ := m) (f := f) (s := fun n => (B n : Set U))
    (fun n => (B n).isOpen.measurableSet) (fun _ _ h => hanti h)
    ⟨N, IntegrableOn.mono_set hf hN⟩
  have hset : (⋂ n, (B n : Set U)) = {1} := by
    ext x
    rw [Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun h => ?_, fun hx n => hx.symm ▸ (B n).one_mem⟩
    by_contra hn
    obtain ⟨n,hn'⟩ := hbase {x}ᶜ isClosed_singleton.isOpen_compl
      (show (1 : U) ≠ x from Ne.symm hn)
    exact hn' (h n) rfl
  have heq : ∀ᶠ n in atTop, (∫ u in (B n : Set U), f u ∂m) = 1 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hsub : (B n : Set U) ⊆ K := fun _ h => hN (hanti hn h)
    let z := LocallyConstant.charFn ℂ (B n).isClopen
    have hs : Function.support z ⊆ (K : Set U) := by
      intro x hx
      apply hsub
      by_contra h
      exact hx ((LocallyConstant.charFn_eq_zero ℂ x _).mpr h)
    have hz := hrep z z.isLocallyConstant hs
    have he : (fun u => f u * z u) = (B n : Set U).indicator f := by
      funext x
      by_cases h : x ∈ (B n : Set U)
      · rw [Set.indicator_of_mem h, show z x = 1 from
          (LocallyConstant.charFn_eq_one ℂ x _).mpr h, mul_one]
      · rw [Set.indicator_of_notMem h, show z x = 0 from
          (LocallyConstant.charFn_eq_zero ℂ x _).mpr h, mul_zero]
    rw [he, setIntegral_indicator (B n).isOpen.measurableSet, Set.inter_eq_self_of_subset_right hsub,
      show z 1 = 1 from (LocallyConstant.charFn_eq_one ℂ 1 _).mpr (B n).one_mem] at hz
    exact hz
  rw [hset, setIntegral_measure_zero _ hzero] at hlim
  exact zero_ne_one (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm heq)))

end Torus135

namespace Torus135
theorem partThree : (∀ (U : Type*) [CommGroup U] [TopologicalSpace U] [IsTopologicalGroup U]
      [CompactSpace U] [T2Space U] [Infinite U] [MeasurableSpace U] [BorelSpace U]
      (B : ℕ → OpenSubgroup U), Antitone B →
      (∀ O : Set U, IsOpen O → 1 ∈ O → ∃ n, (B n:Set U) ⊆ O) →
      ∀ (m : MeasureTheory.Measure U) [m.IsHaarMeasure]
        [MeasureTheory.IsProbabilityMeasure m],
      let C := {f : U →* ℂˣ // IsLocallyConstant (fun u => (f u:ℂ))}
      letI : DecidableEq C := Classical.decEq C
      let G := Multiplicative ℤ × U
      let act := fun (g : G) (f : C →₀ ℂ) =>
        f.sum (fun x a => Finsupp.single x ((x.val g.2:ℂ)*a))
      let fixed := fun K : OpenSubgroup G =>
        Finsupp.supported ℂ ℂ {x : C | ∀ g ∈ K, (x.val g.2:ℂ)=1}
      Infinite C ∧
      (∀ f : C →₀ ℂ, act 1 f=f) ∧
      (∀ g h f, act (g*h) f=act g (act h f)) ∧
      (∀ g f h, act g (f+h)=act g f+act g h) ∧
      (∀ g (a : ℂ) f, act g (a • f)=a • act g f) ∧
      (∀ (z : ℤ) f, act (Multiplicative.ofAdd z,1) f=f) ∧
      (∀ f : C →₀ ℂ, ∃ K : OpenSubgroup G, ∀ g ∈ K, act g f=f) ∧
      (∀ K : OpenSubgroup G,
        (∀ f : C →₀ ℂ, (f ∈ fixed K ↔ ∀ g ∈ K, act g f=f)) ∧
        FiniteDimensional ℂ (fixed K) ∧
        Submodule.span ℂ {v : C →₀ ℂ | ∃ g : G, ∃ w ∈ fixed K, v=act g w} ≠ ⊤) ∧
      (∀ f : U → ℂ, IsLocallyConstant f →
        let a := fun x : C => ∫ u, f u*(x.val u:ℂ) ∂m
        Set.Finite {x : C | a x ≠ 0} ∧ HasSum a (f 1)) ∧
      m ({1}:Set U)=0 ∧
      ∀ K : OpenSubgroup U,
        ¬∃ f : U → ℂ, MeasureTheory.Integrable f (m.restrict (K:Set U)) ∧
          ∀ z : U → ℂ, IsLocallyConstant z → Function.support z ⊆ (K:Set U) →
            (∫ u in (K:Set U), f u*z u ∂m)=z 1) := by
  classical
  intro U _ _ _ _ _ _ _ _ B ha hb m _ _
  obtain ⟨hI,hfin,hsep⟩ := charOne U B ha hb m
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := charTwo U B ha hb m hI hfin
  exact ⟨hI,h1,h2,h3,h4,h5,h6,h7,charThree U B ha hb m hfin hsep,charFour U B ha hb m⟩
end Torus135

open Torus135

theorem Conjectures.EdgePublic.HcUniformExponentAndAdmissibleTorusExample : (by
  classical
  exact ((∀ (I : Type*) (q A c C8 C9 C19 : ℝ) (r : ℕ),
      1 < q → 0 ≤ c → 0 ≤ C8 → 0 ≤ C9 → 0 ≤ C19 → C8+1 ≤ A →
      ∀ (z z' B : I → ℝ) (R : I → ℕ → ℕ → ℝ) (N : I → ℕ → ℝ),
      (∀ i, 0 ≤ z i ∧ z i+C9+C19 ≤ z' i ∧ 0 < B i) →
      (∀ i n, R i n 0=(n:ℝ)+1) →
      (∀ i n k, R i n (k+1) ≤ A*R i n k+z i) →
      (∀ i n, N i n ≤ B i*q^(c*R i n r)) →
      (∀ i (n s : ℕ) L, A*((n:ℝ)+s+1)+z' i < L →
        C8*((n:ℝ)+s+1)+z i+n+C9 < L-C19) ∧
      ∃ b c0 : ℝ, 1 ≤ b ∧ 0 ≤ c0 ∧
        ∃ D M : I → ℝ, (∀ i, 0 ≤ D i ∧ 0 < M i) ∧
        ∀ i n, R i n r ≤ b*((n:ℝ)+1)+D i ∧ N i n ≤ M i*q^(c0*(n:ℝ))) ∧
    (∀ (I X : Type*) [MeasurableSpace X]
      (m : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure m]
      (v : X → WithTop ℤ) (q k c b : ℝ) (d : ℕ),
      1 < q → 0 < k → 0 ≤ c → 1 ≤ b →
      (∀ n : ℤ, MeasurableSet {x | v x ≤ (n:WithTop ℤ)}) →
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        m {x | (n:WithTop ℤ) ≤ v x} ≤ ENNReal.ofReal (C*q^(-k*(n:ℝ)))) →
      ∀ (B D A : I → ℝ) (F : I → Option NNReal → X → ℂ),
      (∀ i, 1 ≤ B i ∧ 0 ≤ D i ∧ 0 ≤ A i) →
      (∀ i z, Measurable (F i z)) →
      (∀ i z (n : ℕ), MeasureTheory.lintegral (m.restrict {x | v x=(n:WithTop ℤ)})
        (fun x => ENNReal.ofReal ‖F i z x‖) ≤
        ENNReal.ofReal (B i*(1+(n:ℝ))^d*q^(-k*(n:ℝ)))) →
      (∀ i z (n : ℕ) x, v x ≤ (n:WithTop ℤ) →
        ‖F i z x‖ ≤ B i*q^(c*((n:ℝ)+1)+D i)) →
      (∀ i (H : NNReal) (n : ℕ) x, b*((n:ℝ)+1)+A i ≤ H →
        v x ≤ (n:WithTop ℤ) → F i (some H) x=F i none x) →
      ∃ e : ℝ, 0 < e ∧ (c+1)*e < k ∧
        ∀ i, ∃ C : ℝ, 1 ≤ C ∧
        (∀ z (n : ℕ), MeasureTheory.lintegral (m.restrict {x | (n:WithTop ℤ) ≤ v x})
          (fun x => ENNReal.ofReal ‖F i z x‖^(1+e)) ≤
          ENNReal.ofReal (C*q^(-e*(n:ℝ)))) ∧
        (∀ z, MeasureTheory.lintegral m (fun x => ENNReal.ofReal ‖F i z x‖^(1+e)) < ⊤) ∧
        ∀ H : NNReal, MeasureTheory.lintegral m
          (fun x => ENNReal.ofReal ‖F i (some H) x-F i none x‖^(1+e)) ≤
          ENNReal.ofReal (C*q^(-e*(H:ℝ)/(2*b)))) ∧
    (∀ (U : Type*) [CommGroup U] [TopologicalSpace U] [IsTopologicalGroup U]
      [CompactSpace U] [T2Space U] [Infinite U] [MeasurableSpace U] [BorelSpace U]
      (B : ℕ → OpenSubgroup U), Antitone B →
      (∀ O : Set U, IsOpen O → 1 ∈ O → ∃ n, (B n:Set U) ⊆ O) →
      ∀ (m : MeasureTheory.Measure U) [m.IsHaarMeasure]
        [MeasureTheory.IsProbabilityMeasure m],
      let C := {f : U →* ℂˣ // IsLocallyConstant (fun u => (f u:ℂ))}
      letI : DecidableEq C := Classical.decEq C
      let G := Multiplicative ℤ × U
      let act := fun (g : G) (f : C →₀ ℂ) =>
        f.sum (fun x a => Finsupp.single x ((x.val g.2:ℂ)*a))
      let fixed := fun K : OpenSubgroup G =>
        Finsupp.supported ℂ ℂ {x : C | ∀ g ∈ K, (x.val g.2:ℂ)=1}
      Infinite C ∧
      (∀ f : C →₀ ℂ, act 1 f=f) ∧
      (∀ g h f, act (g*h) f=act g (act h f)) ∧
      (∀ g f h, act g (f+h)=act g f+act g h) ∧
      (∀ g (a : ℂ) f, act g (a • f)=a • act g f) ∧
      (∀ (z : ℤ) f, act (Multiplicative.ofAdd z,1) f=f) ∧
      (∀ f : C →₀ ℂ, ∃ K : OpenSubgroup G, ∀ g ∈ K, act g f=f) ∧
      (∀ K : OpenSubgroup G,
        (∀ f : C →₀ ℂ, (f ∈ fixed K ↔ ∀ g ∈ K, act g f=f)) ∧
        FiniteDimensional ℂ (fixed K) ∧
        Submodule.span ℂ {v : C →₀ ℂ | ∃ g : G, ∃ w ∈ fixed K, v=act g w} ≠ ⊤) ∧
      (∀ f : U → ℂ, IsLocallyConstant f →
        let a := fun x : C => ∫ u, f u*(x.val u:ℂ) ∂m
        Set.Finite {x : C | a x ≠ 0} ∧ HasSum a (f 1)) ∧
      m ({1}:Set U)=0 ∧
      ∀ K : OpenSubgroup U,
        ¬∃ f : U → ℂ, MeasureTheory.Integrable f (m.restrict (K:Set U)) ∧
          ∀ z : U → ℂ, IsLocallyConstant z → Function.support z ⊆ (K:Set U) →
            (∫ u in (K:Set U), f u*z u ∂m)=z 1))) := by
  exact ⟨partOne, partTwo, partThree⟩
