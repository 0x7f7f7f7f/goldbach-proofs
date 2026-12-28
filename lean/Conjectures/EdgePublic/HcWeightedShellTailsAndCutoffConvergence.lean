import Mathlib

open MeasureTheory Set Filter Topology
set_option maxHeartbeats 1200000 in
lemma growShell (a : ℕ) (v : ℝ) (hv : 0 < v) (hl : v < 1) (C : ℝ) :
    Summable (fun n : ℕ => C * (1+(n:ℝ))^a * v^n) := by
  have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one a
    (by rwa [Real.norm_eq_abs, abs_of_pos hv] : ‖v‖ < 1))
  refine (h.mul_left (C/v)).congr ?_
  intro n
  change C/v * (((n+1:ℕ):ℝ)^a * v^(n+1)) = _
  rw [pow_succ,Nat.cast_add,Nat.cast_one, add_comm (n:ℝ) 1]
  field_simp

namespace Tails
noncomputable section
def wt (q a r : ℝ) (n : ℕ) := (1+(n:ℝ))^a * q^(-r*(n:ℝ))
lemma wt0 {q : ℝ} (hq : 0 < q) (a r : ℝ) (n : ℕ) : 0 ≤ wt q a r n := by
  unfold wt
  positivity
lemma sums {q a r : ℝ} (hq : 1 < q) (hr : 0 < r) :
    Summable (wt q a r) := by
  have qp : 0 < q := by linarith
  have h : q^(-r) < 1 := by
    simpa only [Real.rpow_zero] using (Real.rpow_lt_rpow_left_iff hq).mpr (neg_neg_of_pos hr)
  refine Summable.of_nonneg_of_le (wt0 qp a r) ?_ (growShell ⌈a⌉₊ _ (by positivity) h 1)
  intro n
  unfold wt
  rw [Real.rpow_mul_natCast qp.le,one_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil a)).trans_eq (Real.rpow_natCast _ _)
lemma expand {q a r : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (n j : ℕ) :
    wt q a r (n+j) ≤ wt q a r n * wt q a r j := by
  unfold wt
  rw [Nat.cast_add,mul_add,Real.rpow_add hq,mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ ha
  nlinarith only [show 0 ≤ (n:ℝ)*j by positivity]
def cst (q a r : ℝ) := ∑' j,wt q a r j
lemma cn {q : ℝ} (hq : 0 < q) (a r : ℝ) : 0 ≤ cst q a r := tsum_nonneg (wt0 hq _ _)
lemma shave {q a r s : ℝ} (hq : 1 < q) (hr : s < r) (n : ℕ) :
    wt q a r n ≤ cst q a (r-s) * q^(-s*(n:ℝ)) := by
  have qp : 0 < q := by linarith
  have b := (sums (a:=a) hq (sub_pos.mpr hr)).le_tsum n (fun j _ => wt0 qp _ _ _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right b (by positivity))
  unfold wt
  rw [mul_assoc,← Real.rpow_add qp]
  ring_nf
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
def L (v : X → WithTop ℤ) (n : ℕ) := {x | v x = ((n:ℤ):WithTop ℤ)}
def U (v : X → WithTop ℤ) (n : ℕ) := {x | ((n:ℤ):WithTop ℤ) ≤ v x}
lemma mle (v : X → WithTop ℤ)
    (vm : ∀ n : ℤ,MeasurableSet {x | v x ≤ (n:WithTop ℤ)}) (n : ℕ) :
    MeasurableSet (L v n) := by
  have e : L v n = {x | v x ≤ ((n:ℤ):WithTop ℤ)} \ {x | v x ≤ (↑((n:ℤ)-1):WithTop ℤ)} := by
    ext x
    simp only [L,Set.mem_sdiff,mem_ofPred_eq]
    cases v x using WithTop.recTopCoe with
    | top => simp
    | coe a => simp only [WithTop.coe_le_coe,WithTop.coe_inj]; omega
  rw [e]
  exact (vm _).diff (vm _)

set_option maxHeartbeats 1200000 in
lemma series (μ : Measure X) (v : X → WithTop ℤ) (f : X → ENNReal)
    (z : μ {x | v x = ⊤} = 0) {q a r C : ℝ}
    (hq : 1 < q) (ha : 0 ≤ a) (hr : 0 < r) (hc : 0 ≤ C)
    (h : ∀ n, (∫⁻ x in L v n,f x ∂μ) ≤ ENNReal.ofReal (C*wt q a r n))
    (n : ℕ) :
    (∫⁻ x in U v n,f x ∂μ) ≤ ENNReal.ofReal (C*cst q a r*wt q a r n) := by
  have qp : 0 < q := by linarith
  have co : U v n ⊆ {x | v x = ⊤} ∪ ⋃ j,L v (n+j) := by
    intro x hx
    by_cases e : v x = ⊤
    · exact Or.inl e
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp e
    change ((n:ℤ) : WithTop ℤ) ≤ v x at hx
    rw [← hk,WithTop.coe_le_coe] at hx
    right
    refine mem_iUnion.mpr ⟨k.toNat-n,?_⟩
    change v x = _
    rw [← hk,WithTop.coe_inj]; omega
  refine le_trans (lintegral_mono_set co) ((lintegral_union_le _ _ _).trans ?_)
  rw [Measure.restrict_eq_zero.mpr z,lintegral_zero_measure,zero_add]
  refine (lintegral_iUnion_le _ _).trans ?_
  have b : 0 ≤ wt q a r n := wt0 qp _ _ _
  rw [mul_right_comm, cst,← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg (mul_nonneg hc b) (wt0 qp _ _ j))
    ((sums hq hr).mul_left _)]
  apply ENNReal.tsum_le_tsum
  intro j
  refine (h _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (expand qp ha n j) hc
set_option maxHeartbeats 1200000 in
lemma fiber (μ : Measure X) [IsFiniteMeasure μ]
    (η : Measure Y) [IsProbabilityMeasure η] (S : Set X) (ms : MeasurableSet S)
    (g : Y × X → ℂ) (gm : Measurable g) (B w u : ℝ)
    (hb : 0 < B) (hw : 0 < w) (hu : 0 < u)
    (h : ∀ y x,x ∈ S → ‖g (y,x)‖ ≤ B/w)
    (t : ∀ y, μ {x | x ∈ S ∧ g (y,x) ≠ 0} ≤ ENNReal.ofReal (B*u*w)) :
    (∫⁻ x in S, ∫⁻ y,ENNReal.ofReal ‖g (y,x)‖ ∂η ∂μ) ≤ ENNReal.ofReal (B^2*u) := by
  rw [lintegral_lintegral_swap (show AEMeasurable (Function.uncurry (fun x y =>
     ENNReal.ofReal ‖g (y,x)‖)) ((μ.restrict S).prod η) from
     ((gm.comp measurable_swap).norm.ennreal_ofReal).aemeasurable)]
  have e (y : Y) : (∫⁻ x in S,ENNReal.ofReal ‖g (y,x)‖ ∂μ) ≤ ENNReal.ofReal (B^2*u) := by
    let H := {x | x ∈ S ∧ g (y,x) ≠ 0}
    have gy : Measurable (fun x => g (y,x)) := gm.comp (measurable_const.prodMk measurable_id)
    have hh : MeasurableSet H :=
      ms.inter ((gy (measurableSet_singleton (0:ℂ))).compl)
    have cut : (∫⁻ x in S,ENNReal.ofReal ‖g (y,x)‖ ∂μ) ≤
        ∫⁻ x in S,H.indicator (fun _ => ENNReal.ofReal (B/w)) x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem ms] with x hx
      by_cases a : g (y,x) = 0
      · simp [a]
      · rw [indicator_of_mem (show x ∈ H from ⟨hx,a⟩)]
        exact ENNReal.ofReal_le_ofReal (h y x hx)
    refine cut.trans ?_
    rw [lintegral_indicator hh,setLIntegral_const,Measure.restrict_apply hh,
      inter_eq_self_of_subset_left (show H ⊆ S from fun _ a => a.1)]
    refine (mul_le_mul_of_nonneg_left (t y) (bot_le : (0:ENNReal) ≤ ENNReal.ofReal (B/w))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ B/w)]
    exact le_of_eq (by congr 1; field_simp)
  refine le_trans (lintegral_mono e) ?_
  simp
set_option maxHeartbeats 1200000 in
lemma boost (μ : Measure X) (v : X → WithTop ℤ) (n : ℕ)
    (ms : MeasurableSet (L v n)) (G : X → ℂ) (d : ℕ)
    (q κ σ B D δ ε : ℝ) (w : X → ENNReal)
    (hw : ∀ x ∈ L v n, w x = ENNReal.ofReal (q^(δ*(n:ℝ))))
    (qp : 0 < q) (ep : 0 ≤ ε) (bp : 0 < B) (dp : 0 < D)
    (cap : ∀ x ∈ L v n, ‖G x‖ ≤ B*(1+(n:ℝ))^d*q^(σ*(n:ℝ)))
    (cnt : (∫⁻ x in L v n,ENNReal.ofReal ‖G x‖ ∂μ) ≤
      ENNReal.ofReal (D*(1+(n:ℝ))^d*q^(-κ*(n:ℝ)))) :
    (∫⁻ x in L v n,(ENNReal.ofReal ‖G x‖)^(1+ε)*w x ∂μ) ≤
    ENNReal.ofReal (D * B^ε * wt q ((d:ℝ)*(1+ε)) (κ-δ-σ*ε) n) := by
  let M := (B*(1+(n:ℝ))^d*q^(σ*(n:ℝ)))^ε * q^(δ*(n:ℝ))
  have mp : 0 ≤ M := by unfold M; positivity
  have co (x : X) (h : x ∈ L v n) :
      ENNReal.ofReal ‖G x‖ ^ (1+ε)*w x ≤ ENNReal.ofReal ‖G x‖ * ENNReal.ofReal M := by
    rw [hw x h,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ 1+ε),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one ep,Real.rpow_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (cap x h) ep) (by positivity)) (norm_nonneg _)
  refine (lintegral_mono_ae (ae_restrict_of_forall_mem ms co)).trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_right cnt (bot_le : (0:ENNReal) ≤ ENNReal.ofReal M)).trans ?_
  rw [← ENNReal.ofReal_mul' mp]
  apply le_of_eq
  congr 1
  unfold wt M
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow bp.le (by positivity),
    ← Real.rpow_mul qp.le,Real.rpow_natCast_mul (by positivity),Real.rpow_add (by positivity) 1 ε,
    Real.rpow_one]
  have e : q^(-(κ-δ-σ*ε)*(n:ℝ)) = q^(-κ*(n:ℝ)) * q^(σ*(n:ℝ)*ε) * q^(δ*(n:ℝ)) := by
    rw [← Real.rpow_add qp,← Real.rpow_add qp]
    ring_nf
  rw [e]; ring
def low (v : X → WithTop ℤ) (n : ℕ) := {x | v x ≤ (↑((n:ℤ)-1) : WithTop ℤ)}
lemma under (v : X → WithTop ℤ) (μ : Measure X) (f : X → ENNReal) (n : ℕ) :
    (∫⁻ x,f x ∂μ) ≤ (∫⁻ x in low v n,f x ∂μ) + ∫⁻ x in U v n,f x ∂μ := by
  have eq : low v n ∪ U v n = univ := by
    ext x
    simp only [low,U,mem_union,mem_univ,iff_true,mem_ofPred_eq]
    cases v x using WithTop.recTopCoe with
    | top => simp
    | coe a => simp only [WithTop.coe_le_coe]; omega
  have k := lintegral_union_le (μ:=μ) f (low v n) (U v n)
  rwa [eq,Measure.restrict_univ] at k
end
end Tails
open Tails
set_option maxHeartbeats 1200000 in

theorem Conjectures.EdgePublic.HcWeightedShellTailsAndCutoffConvergence : (by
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
  refine ⟨?_,?_,?_⟩
  · intro D Q ε hd hq he
    constructor
    · intro h
      rw [lt_div_iff₀ (by positivity)] at h ⊢
      linarith
    · intro h
      rw [lt_div_iff₀ (by positivity)] at h ⊢
      linarith
  · intro X I g B hb h J sub x
    exact le_trans (norm_sum_le _ _) ((Finset.sum_le_card_nsmul J (fun i => ‖g i x‖) B
      (fun i hi => h i (sub hi) x)).trans (by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sub)) hb))
  intro X Y _ _ μ _ η _ v d q κ σ b B δ ε F A w g
    hq hk hs hd he hh hb hB vm fm gm meas card pw gb gv major cap fix sing weight p gap shell tail
  have qp : 0 < q := by linarith
  have pp : 0 < p := by unfold p;linarith
  have gp : 0 < gap := by unfold gap;linarith
  have nul : μ {x | v x = ⊤} = 0 := by
    apply le_antisymm _ bot_le
    have e : Tendsto (fun n : ℕ => ENNReal.ofReal (B * q ^ (-κ * (n:ℝ)))) atTop (𝓝 0) := by
      have k := ((Tails.sums (a:=0) hq hk).tendsto_atTop_zero.const_mul B)
      simpa [Tails.wt] using ENNReal.tendsto_ofReal k
    exact ge_of_tendsto e (Eventually.of_forall (fun n =>
      (measure_mono (show {x | v x = ⊤} ⊆ shell n from fun x hx => by
        change v x = ⊤ at hx
        change _ ≤ v x
        rw [hx];exact le_top)).trans (meas n)))
  have ml := mle v vm
  have one (τ : Option NNReal) (n : ℕ) :
      (∫⁻ x in L v n,ENNReal.ofReal ‖F τ x‖ ∂μ) ≤
        ENNReal.ofReal (B^3*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))) := by
    let H := fun a x => ∫⁻ y,ENNReal.ofReal ‖g τ n a (y,x)‖ ∂η
    have mh (a) : Measurable (H a) := Measurable.lintegral_prod_left (μ:=η)
      (f:=fun y x => ENNReal.ofReal ‖g τ n a (y,x)‖) ((gm _ _ _).norm.ennreal_ofReal)
    have e (a) (ha : a ∈ A n) : (∫⁻ x in L v n,H a x ∂μ) ≤
        ENNReal.ofReal (B^2*q^(-κ*(n:ℝ))) :=
      fiber μ η _ (ml n) _ (gm τ n a) _ _ _ hB (pw n a ha) (by positivity)
        (gb τ n a ha) (gv τ n a ha)
    refine (lintegral_mono_ae (g:=fun x => ∑ a ∈ A n,H a x)
      (ae_restrict_of_forall_mem (ml n) (major τ n))).trans ?_
    rw [lintegral_finsetSum (A n) (fun a _ => mh a)]
    refine (Finset.sum_le_sum e).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right (card n) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  let a := (d:ℝ)*p
  have ap : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) pp.le
  let D := 2*B^3*(2*B)^ε*cst q a gap
  have dp : 0 ≤ D := mul_nonneg (by positivity) (cn qp _ _)
  let f := fun (G : X → ℂ) (x : X) => (ENNReal.ofReal ‖G x‖)^p * weight x
  let ok := fun (G : X → ℂ) =>
    (∀ (n : ℕ) x, v x ≤ ((n:ℤ):WithTop ℤ) → ‖G x‖ ≤ 2*B*(1+(n:ℝ))^d*q^(σ*(n:ℝ))) ∧
    (∀ n, (∫⁻ x in L v n,ENNReal.ofReal ‖G x‖ ∂μ) ≤
      ENNReal.ofReal (2*B^3*(1+(n:ℝ))^d*q^(-κ*(n:ℝ))))
  have ofF (τ) : ok (F τ) := by
    constructor
    · intro n x h
      refine (cap τ n x h).trans ?_
      rw [mul_assoc 2, mul_assoc 2]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    · intro n
      refine (one τ n).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc 2, mul_assoc 2]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have diff (H : NNReal) : ok (fun x => F (some H) x-F none x) := by
    constructor
    · intro n x h
      refine (norm_sub_le _ _).trans ((add_le_add (cap (some H) n x h) (cap none n x h)).trans ?_)
      exact le_of_eq (by ring)
    · intro n
      have k (x : X) : ENNReal.ofReal ‖F (some H) x-F none x‖ ≤
          ENNReal.ofReal ‖F (some H) x‖ + ENNReal.ofReal ‖F none x‖ := by
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      refine (lintegral_mono k).trans ?_
      rw [lintegral_add_left (fm (some H)).norm.ennreal_ofReal]
      refine (add_le_add (one _ n) (one _ n)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact le_of_eq (by congr 1; ring)
  have ts (G : X → ℂ) (h : ok G) (n : ℕ) :
      (∫⁻ x in U v n,f G x ∂μ) ≤ ENNReal.ofReal (D*wt q a gap n) := by
    refine series μ v (f G) nul hq ap gp (by positivity : 0 ≤ 2*B^3*(2*B)^ε) ?_ n
    intro j
    refine boost μ v j (ml j) G d q κ σ (2*B) (2*B^3) δ ε weight ?_
      qp he (by positivity) (by positivity) (fun x hx => h.1 j x (le_of_eq hx)) (h.2 j)
    intro x hx
    change v x = _ at hx
    simp only [weight,hx,ite_eq_right WithTop.coe_ne_top,WithTop.untopD_coe,Int.cast_natCast]
  let K := (2*B)^p * (μ univ).toReal + D
  have kp : 0 ≤ K := add_nonneg (by positivity) dp
  have full (G : X → ℂ) (h : ok G) :
      (∫⁻ x, f G x ∂μ) ≤ ENNReal.ofReal K := by
    have small : (∫⁻ x in low v 0,f G x ∂μ) ≤
        ENNReal.ofReal ((2*B)^p * (μ univ).toReal) := by
      have k (x : X) (hx : x ∈ low v 0) : f G x ≤ ENNReal.ofReal ((2*B)^p) := by
        have le : v x ≤ (↑(0:ℤ) : WithTop ℤ) :=
          le_trans (show v x ≤ (↑((0:ℤ)-1) : WithTop ℤ) from hx) (WithTop.coe_le_coe.mpr (by decide))
        have gb' : ‖G x‖ ≤ 2*B := by simpa using h.1 0 x le
        have w : weight x ≤ 1 := by
          have ne : v x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top le
          obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp ne
          rw [← hz,WithTop.coe_le_coe] at le
          have er : δ*(z:ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd (by exact_mod_cast le)
          have e : q^(δ*(z:ℝ)) ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_exponent_le hq.le er
          unfold weight
          rw [ite_eq_right ne,← hz,WithTop.untopD_coe]
          simpa using ENNReal.ofReal_le_ofReal e
        unfold f
        refine (mul_le_of_le_one_right (by positivity) w).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) pp.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) gb' pp.le)
      refine (setLIntegral_mono measurable_const k).trans ?_
      rw [setLIntegral_const,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) bot_le
    refine (under v μ (f G) 0).trans ?_
    unfold K
    rw [ENNReal.ofReal_add (by positivity) dp]
    exact add_le_add small (by simpa [wt] using ts G h 0)
  let J := D*cst q a (gap-gap/2)
  have jp : 0 ≤ J := mul_nonneg dp (cn qp _ _)
  let R := (K+J)*q^(gap/2)
  have rp : 0 ≤ R := mul_nonneg (add_nonneg kp jp) (by positivity)
  have cut (H : NNReal) :
      (∫⁻ x, f (fun y => F (some H) y-F none y) x ∂μ) ≤
        ENNReal.ofReal (R*q^(-(gap/(2*b))*(H:ℝ))) := by
    let G := fun y => F (some H) y-F none y
    let m := ⌊(H:ℝ)/b⌋₊
    have cmp : (∫⁻ x,f G x ∂μ) ≤ ENNReal.ofReal ((K+J)*q^(-(gap/2)*(m:ℝ))) := by
      by_cases e : m = 0
      · rw [e,Nat.cast_zero,mul_zero,Real.rpow_zero,mul_one]
        exact (full G (diff H)).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right jp))
      have fl : b*((((m-1:ℕ):ℝ))+1) ≤ (H:ℝ) := by
        have z := (le_div_iff₀ hb).mp (Nat.floor_le (by positivity : 0 ≤ (H:ℝ)/b))
        rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.sub_add_cancel (by omega : 1 ≤ m),mul_comm]
        exact z
      have zero : (∫⁻ x in low v m,f G x ∂μ) = 0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ae_restrict_mem (show MeasurableSet (low v m) from vm _)] with x hx
        have l : v x ≤ ((↑(m-1:ℕ) : ℤ) : WithTop ℤ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one];exact hx
        simp only [f,G,fix H (m-1) fl x l,sub_self,norm_zero,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos pp,zero_mul,Pi.zero_apply]
      refine (under v μ (f G) m).trans ?_
      rw [zero,zero_add]
      refine (ts G (diff H) m).trans (ENNReal.ofReal_le_ofReal ?_)
      refine (mul_le_mul_of_nonneg_left (shave (a:=a) hq (by linarith : gap/2 < gap) m) dp).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left kp) (by positivity)
    refine cmp.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold R
    rw [mul_assoc,← Real.rpow_add qp]
    apply mul_le_mul_of_nonneg_left _ (add_nonneg kp jp)
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have w := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one ((H:ℝ)/b))
    change (H:ℝ) < ((m:ℝ)+1)*b at w
    field_simp
    nlinarith [mul_lt_mul_of_pos_left w gp]
  let J' := 2*D*cst q a (gap-ε)
  have j'p : 0 ≤ J' := mul_nonneg (by positivity) (cn qp _ _)
  let C := B^3+D+R+J'
  have cp : 0 < C := by unfold C;positivity
  have cd : D ≤ C := by unfold C;linarith [show 0 ≤ B^3 by positivity]
  have cb : B^3 ≤ C := by unfold C;linarith
  have cr : R ≤ C := by unfold C;linarith [show 0 ≤ B^3 by positivity]
  have cj : J' ≤ C := by unfold C;linarith [show 0 ≤ B^3 by positivity]
  refine ⟨nul,C,cp,?_,?_,?_,?_,?_⟩
  · intro τ n
    refine (one τ n).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cb (by positivity)) (by positivity)
  · intro τ n
    refine (ts _ (ofF τ) n).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc C]
    exact mul_le_mul_of_nonneg_right cd (wt0 qp a gap n)
  · intro τ
    exact (full _ (ofF τ)).trans_lt ENNReal.ofReal_lt_top
  · intro H
    exact (cut H).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right cr (by positivity)))
  · intro z h n H
    have sub : ε < gap := by unfold gap;rw [z];linarith
    refine (add_le_add (ts _ (ofF (some H)) n) (ts _ (ofF none) n)).trans ?_
    have nn := mul_nonneg dp (wt0 qp a gap n)
    rw [← ENNReal.ofReal_add nn nn]
    apply ENNReal.ofReal_le_ofReal
    rw [← two_mul,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (shave hq sub n) (by positivity : 0 ≤ 2*D)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cj (by positivity)

