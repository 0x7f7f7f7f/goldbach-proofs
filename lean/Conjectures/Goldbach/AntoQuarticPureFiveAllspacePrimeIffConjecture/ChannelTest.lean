import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SampleSpread
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.RankDirections
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.UnitPrimes
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.GraphTransfer
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! A single finite experiment works for all frequencies, thresholds and subwindows. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge

variable {t η κ d ε : ℝ} {N : ℕ} {M : Level}

/-- The experiment returns a multiplier between zero and one, with a lower
tail estimate whenever the observed cost is above the requested threshold. -/
structure Captured [NeZero N] (M : Level) (R H a κ d V : ℝ) (f J : Freq N → ℝ) : Prop where
  range : ∀ ξ, 0 ≤ J ξ ∧ J ξ ≤ 1
  upper : ∀ ξ, a + 3*d ≤ f ξ → 1 - J ξ ≤ 4 * Real.exp (-(d^2/(2*V))*H)
  spread : Spread M (2*R) (Real.exp (a*H)) (Real.exp (2*(κ*H))) (fun ξ => (J ξ:ℂ))

theorem test_margin {w c v a H : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (he : 0 < ε)
    (hd : 9*ε ≤ d) (hH : 0 ≤ H) (ha : a+3*d ≤ w*c) (hv : c-4*ε ≤ v) :
    a*H + 2*d*H ≤ w*H*v - 5*ε*H := by
  have hx : a + 2*d ≤ w*v - 5*ε := by
    linarith only [hd,ha,mul_le_mul_of_nonneg_left hv hw,
      mul_le_mul_of_nonneg_right hw' he.le]
  convert mul_le_mul_of_nonneg_right hx hH using 1 <;> ring

theorem short_radius {T N : ℕ} (hT : 2 ≤ T) (hη : regular η) (hN : 32*T < N) :
    2*(T:ℝ)^(1-2*η) < N := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hu : (T:ℝ)^(1-2*η) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht
      (show 1-2*η ≤ 1 by linarith [hη.1])
  have hn : (2:ℝ)*T < N := by exact_mod_cast (show 2*T < N by omega)
  linarith

variable {L : Type} [CommGroup L] [Fintype L] [TopologicalSpace L] [DiscreteTopology L]
  [MeasurableSpace L] [BorelSpace L] [DecidableEq L]

set_option maxHeartbeats 700000 in
theorem Root.stripe_probe (r : Root t) (hη : regular η) {η₀ : ℝ} (hη₀' : regular η₀)
    (q : Expo →* L) (hq : Function.Surjective q) {z : Quad} (hz : z ≠ 0)
    {c : (L → ℂ) → ℝ} (hc : Marked.Cost q c) (hκ : 0 < κ) (hd : 0 < d) :
    ∃ (D : Torus → ℝ) (V : ℝ), 0 < V ∧ Continuous D ∧ (∀ x, 0 ≤ D x ∧ D x ≤ 1) ∧
      (∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (ξ : Freq N),
        c (Cell.adjusted z (poolLabel q) (pool3 t η₀ T) ξ) - d ≤
          𝔼 u ∈ primary t η₀ T, D (r.frame.model.op u (freqLift ξ))) ∧
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ a : ℝ,
        ∃ J : Freq N → ℝ, Captured 1 ((T:ℝ)^(1-2*η)) (logSize T) a κ d V
          (fun ξ => (1-5*η)*(𝔼 u ∈ pool t η T, D (r.frame.model.op u (freqLift ξ)))) J := by
  let M : ℕ := 1
  have hM : 0 < M := by decide
  let ε := min ((1-5*η)/4) (d/10)
  have hη' := hη.2
  have hη₀ := hη.1
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have he' : 2*ε < 1-5*η := by
    have : ε ≤ (1-5*η)/4 := min_le_left _ _
    linarith
  have he'' : 9*ε ≤ d := by
    have : ε ≤ d/10 := min_le_right _ _
    linarith
  have hγ := mul_pos hκ r.step_pos
  obtain ⟨G,hG⟩ := r.safe_gap
  obtain ⟨n,hn⟩ := mesh_threshold r.step_pos he G
  have hready := Marked.cost_ready r q hq hM hz hc he
  obtain ⟨s,p,hp,ht,hdet⟩ := r.finite_detection hη₀' q z hc.cont hready n hγ he (by linarith)
  let K := s.sup (fun j => j.length)
  have hk (j : s) : j.val.length ≤ K := le_sup (f := fun j => j.length) j.property
  obtain ⟨P,hP⟩ := exists_nat_gt (2*((K:ℝ)+G)/ε)
  have hP' : 0 < P := by
    exact_mod_cast (show (0:ℝ) < P from lt_of_le_of_lt (by positivity) hP)
  have hp' (j : s) : 2*((j.val.length:ℝ)+G) ≤ ε*P := by
    rw [mul_comm ε]
    exact le_trans (by gcongr; exact hk j) ((div_lt_iff₀ he).mp hP).le
  obtain ⟨H₀,hH₀,hsch⟩ := r.schedules hη hP' he he'
  have hV := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hP') r.step_pos
  refine ⟨pilot r p,P*step t,hV,pilot_cont r p,pilot_range r hp ht,?_,?_⟩
  · filter_upwards [hdet] with T hh N hnz ξ
    have ht₁ := pilot_mean r p (primary t η₀ T) M (freqLift ξ)
    rw [show M = 1 from rfl,one_smul] at ht₁
    rw [ht₁]
    exact (sub_le_sub_left (by linarith only [he,he''] : 4*ε ≤ d) _).trans (hh N ξ).le
  filter_upwards [hsch,r.offset_short hη M K,eventually_ge_atTop 2,
    logSize_lim.eventually (eventually_ge_atTop H₀)] with T hsch ho hT hH
  intro N hnz hN a
  let H := logSize T
  have hwin : H = logSize T ∨ H ≤ ε * logSize T := Or.inl rfl
  have hpos := hH₀.trans_le hH
  obtain ⟨m,B,hs⟩ := hsch H hH hwin
  have ht' := r.ticketMass_sum hη hT hs.width hG.1 ht
  refine ⟨randomTest p M P m B G T η (a*H), r.randomTest_range hp ht' M P m (a*H), ?_, ?_⟩
  · intro ξ ha
    rw [show 4 * Real.exp (-(d^2/(2*((P:ℝ)*step t)))*H) = 2 * tail d (P*step t) H by
      unfold tail; ring]
    refine r.randomTest_tail hp ht' hs hV hpos hd.le ξ ?_
    refine le_trans ?_ (r.payout_lower hη hT hG.1 he hp'
      (fun j => hn _ j.val.length_ge) hs M (freqLift ξ) hp ht)
    have ht₁ := pilot_mean r p (pool t η T) M (freqLift ξ)
    rw [show M = 1 from rfl,one_smul] at ht₁
    exact test_margin (by linarith : 0 ≤ 1-5*η) (by linarith) he he'' hpos.le ha
      ((sub_le_self _ (by positivity : 0 ≤ 4*ε)).trans ht₁.le)
  · have hs' (e : Fin m → Ticket s B G η T) :=
      ho (slotSite P e) (fun z => (slotChoice P e z).length) (slot_mem P e hG.1 hs)
        (fun z => hk (e z.1).1) ((slot_spaced P e hG.1).rows hG.1)
    have heq := r.randomTest_spread hp ht' hs hG hM (by positivity) (short_radius hT hη hN)
      hs' hγ.le (a*H)
    rwa [mul_div_cancel_right₀ _ r.step_pos.ne',show M = 1 from rfl,scalar_one] at heq

end Quartic5.Fejer

end
end

section

/-! Volume estimate for near saturation of a one-axis pilot. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {N : ℕ} {M : Level} [NeZero N] {R A B H a κ d V : ℝ} {F : Freq N → ℂ}

theorem Spread.maximal (h : Spread M R A B F) (ha : 0 < A) (x : Grid N) :
    ‖synth F x‖ ≤ B / A := by
  rw [div_eq_mul_inv]
  refine Envelope.bound h (fun G => ‖synth G x‖) (by positivity) ?_ ?_ ?_ ?_
  · simp [synth]
  · intro P Q
    have hs : synth (P+Q) x = synth P x + synth Q x := by
      simp [synth,add_mul,expect_add_distrib]
    rw [hs]
    exact norm_add_le _ _
  · intro c P
    have hs : synth (c • P) x = c * synth P x := by
      simp only [synth,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_expect]
    rw [hs,norm_mul]
  · rintro c z ⟨s,β,P,hs,_,hβ,hp,rfl⟩
    rw [synth_circle_mul]
    refine (norm_expect_le_avg _ _).trans ?_
    simp only [norm_mul,hβ,one_mul,id_eq,expect_eq_sum_div_card,← div_eq_mul_inv]
    have he : (∑ y, ‖synth P (x-y)‖) = anorm P :=
      Equiv.sum_comp (Equiv.subLeft x) (fun y => ‖synth P y‖)
    have h₀ := (sum_le_sum_of_subset_of_nonneg (f := fun y => ‖synth P (x-y)‖)
      (subset_univ s) (fun _ _ _ => norm_nonneg _)).trans (he.trans_le hp.mass)
    exact (div_le_div_of_nonneg_right h₀ (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left hp.pos ha hs)

theorem Captured.volume {f J : Freq N → ℝ} (h : Captured M R H a κ d V f J)
    (ht : 4 * Real.exp (-(d^2/(2*V))*H) ≤ 1/2)
    {D : Freq N → Prop} [DecidablePred D] (hd : ∀ ξ, D ξ → a + 3*d ≤ f ξ) :
    (𝔼 ξ, if D ξ then (1:ℝ) else 0) ≤ 2 * Real.exp (2*(κ*H) - a*H) := by
  have h₁ (ξ : Freq N) : (if D ξ then (1:ℝ) else 0) ≤ 2 * J ξ := by
    split
    · rename_i hξ
      linarith [h.upper ξ (hd ξ hξ)]
    · linarith [(h.range ξ).1]
  have h₂ := h.spread.maximal (Real.exp_pos _) 0
  have hx : synth (fun ξ => (J ξ:ℂ)) 0 = ((𝔼 ξ, J ξ:ℝ) : ℂ) := by
    simp [synth,expect_eq_sum_div_card]
  rw [hx,Complex.norm_real,Real.norm_eq_abs] at h₂
  rw [Real.exp_sub]
  refine (expect_le_expect (fun ξ _ => h₁ ξ)).trans ?_
  rw [←mul_expect]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) (by norm_num)

lemma sparse_price {d V a ε κ : ℝ} (hd : 0 < d) (hv : 0 < V)
    (h : 4*(1-a+2*κ) < ε) :
    ∀ᶠ T : ℕ in atTop, 4 * Real.exp (-(d^2/(2*V))*logSize T) ≤ 1/2 ∧
      2 * Real.exp (2*(κ*logSize T) - a*logSize T) ≤ (T:ℝ)^(-4+ε) := by
  let C := ε - 4*(1-a+2*κ)
  have hc : 0 < C := sub_pos.mpr h
  have h₁ := logSize_lim.eventually (eventually_ge_atTop (Real.log 8 / (d^2 / (2*V))))
  have h₂ := logSize_lim.eventually (eventually_ge_atTop (4 * Real.log 2 / C))
  filter_upwards [h₁,h₂,eventually_ge_atTop 2] with T he hh hT
  constructor
  · have h₀ := (div_le_iff₀ (by positivity : 0 < d^2/(2*V))).mp he
    have hs := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<8)).mp h₀
    rw [neg_mul,mul_comm (d^2 / (2*V)),Real.exp_neg,←div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith
  · have h₀ := (div_le_iff₀ hc).mp hh
    rw [Real.rpow_def_of_pos (by positivity : 0 < (T:ℝ)),
      ←Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
    unfold logSize C at h₀
    unfold logSize
    linarith only [h₀]

end Quartic5.Fejer

end
end

section

/-! Sparse tickets on a secondary scale for characters saturating a main label. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge Quartic5.Orders
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η η' ε τ₁ τ : ℝ} {z : Quad} {E : ℕ} [NeZero E]

theorem Root.tickets (r : Root t) (hsig : PrimarySignal r η (primary t η))
    (hz : z ≠ 0) (hη : regular η) (hη' : regular η')
    (_hε : 0 < ε) (hε' : ε ≤ 1) (ht₁ : 0 < τ₁) (ht₁' : τ₁ ≤ ε/100)
    (hη₁ : η' ≤ τ₁/100) (ht : 0 < τ) (ht' : τ ≤ τ₁) (hη₀ : η ≤ τ/100)
    (j : Orders.Label E) :
    ∃ D : Torus → ℝ, Continuous D ∧ (∀ x, 0 ≤ D x ∧ D x ≤ 1) ∧
    (∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ ξ : Freq N,
      1-2*τ ≤ ‖Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖ →
      1-6*τ ≤ ∑ u ∈ gridSupport t η T,
        gridMass t η T u * D (r.frame.model.op u (freqLift ξ))) ∧
    ∀ᶠ Y : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*Y < N →
      (𝔼 ξ : Freq N, if 1-τ₁ ≤ 𝔼 u ∈ pool t η' Y,
        D (r.frame.model.op u (freqLift ξ)) then (1:ℝ) else 0) ≤ (Y:ℝ)^(-4+ε) := by
  let : TopologicalSpace (Orders.Label E) := ⊥
  let : DiscreteTopology (Orders.Label E) := ⟨rfl⟩
  let : MeasurableSpace (Orders.Label E) := borel _
  let : BorelSpace (Orders.Label E) := ⟨rfl⟩
  have hd : 0 < τ/4 := by linarith
  obtain ⟨D,V,hV,hc,hD,ha,hb⟩ := r.stripe_probe hη' hη (labelMap E)
    (labelMap_surjective E) hz (Budget.one_label (labelMap E) j) ht₁ hd
  refine ⟨D,hc,hD,?_,?_⟩
  · filter_upwards [ha,hsig D hc (fun x => (hD x).1) τ ht] with T ha hs N hn _ ξ hξ
    have h₁ := ha N ξ
    have h₂ := hs (freqLift ξ)
    have h₄ : 1-2*τ-τ/4 ≤ 𝔼 u ∈ primary t η T, D (r.frame.model.op u (freqLift ξ)) :=
      (sub_le_sub_right hξ _).trans h₁
    have hi := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1-η by linarith [hη.2])
    nlinarith only [hi,h₂,hη₀,ht,mul_nonneg hη.1.le ht.le]
  · have he : 4*(1-(1-2*τ₁)+2*τ₁) < ε := by linarith
    filter_upwards [hb,sparse_price hd hV he] with Y hh hp N hn hN
    obtain ⟨J,hJ⟩ := hh N hN (1-2*τ₁)
    refine (hJ.volume hp.1 ?_).trans hp.2
    intro ξ hξ
    have hx := mul_le_mul_of_nonneg_left hξ (sub_pos.mpr hη'.2).le
    nlinarith only [hx,hη₁,ht',ht₁,mul_nonneg hη'.1.le ht₁.le]

end Quartic5.Fejer

end
end

section

/-! Combine the three directional experiments. The union only requires
tame bounds on two complementary factors at a time. -/
open Quartic5.Rank
open scoped Classical
noncomputable section
namespace Quartic5.Fejer
open Edge Real

variable {N : ℕ} {M : Level} [NeZero N] {R D A B C a H κ d V : ℝ}

private def joinTest (J K : Freq N → ℝ) (ξ : Freq N) := 1-(1-J ξ)*(1-K ξ)

omit [NeZero N] in
private theorem joinTest_range {J K : Freq N → ℝ}
    (hJ : ∀ ξ, 0 ≤ J ξ ∧ J ξ ≤ 1) (hK : ∀ ξ, 0 ≤ K ξ ∧ K ξ ≤ 1)
    (ξ : Freq N) :
    (0 ≤ joinTest J K ξ ∧ joinTest J K ξ ≤ 1) ∧
      J ξ ≤ joinTest J K ξ ∧ K ξ ≤ joinTest J K ξ := by
  have h₁ := sub_nonneg.mpr (hJ ξ).2
  have h₂ := sub_nonneg.mpr (hK ξ).2
  have hb := mul_le_of_le_one_right h₁ (sub_le_self _ (hK ξ).1)
  have hc := mul_le_of_le_one_left h₂ (sub_le_self _ (hJ ξ).1)
  unfold joinTest
  constructor
  · exact ⟨sub_nonneg.mpr (hb.trans (sub_le_self _ (hJ ξ).1)),sub_le_self _ (mul_nonneg h₁ h₂)⟩
  exact ⟨by linarith only [hb],by linarith only [hc]⟩

private theorem joinTest_spread {J K : Freq N → ℝ} (hA : 0 < A) (hD : 0 ≤ D)
    (hJ : Spread M R A B (fun ξ => (J ξ : ℂ)))
    (hK : Spread M D A C (fun ξ => (K ξ : ℂ))) (hR : 0 ≤ R) :
    Spread M (R+2*D) A (B*(1+C)+C) (fun ξ => (joinTest J K ξ:ℂ)) := by
  let U := fun ξ => (J ξ : ℂ)
  let W := fun ξ => (K ξ : ℂ)
  have h₁ : Tame M (2*D) (1+C) (1 + (-1:ℂ) • W) := by
    have ha : Tame M (2*D) 1 (1 : Freq N → ℂ) :=
      Tame.one.mono (by positivity) le_rfl
    refine ha.add ?_
    simpa [W] using (hK.tame hA).scale (-1)
  have he : (fun ξ => (joinTest J K ξ:ℂ)) = U*(1 + (-1:ℂ) • W) + W := by
    funext ξ
    simp only [joinTest,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,U,W]
    push_cast
    ring
  rw [he]
  exact Envelope.add (hJ.mul h₁ (by positivity))
    (hK.enlarge (by linarith only [hD,hR]) le_rfl)

private theorem three_price (hh : 10 ≤ H) :
    let B := exp (H/10)
    (B*(1+B)+B)*(1+B)+B ≤ exp (2*H) := by
  let B := exp (H/10)
  have hb : 1 ≤ B := Real.one_le_exp (by linarith)
  have ht : 7 ≤ exp (2*H-3*(H/10)) :=
    le_trans (by linarith only [hh] : 7 ≤ 2*H-3*(H/10)+1) (Real.add_one_le_exp _)
  have h₁ : B ≤ B^3 := le_self_pow₀ hb (by decide)
  have h₂ : B^2 ≤ B^3 := pow_le_pow_right₀ hb (by decide)
  change (B*(1+B)+B)*(1+B)+B ≤ _
  calc
    _ ≤ 7*B^3 := by linarith only [h₁,h₂]
    _ ≤ exp (2*H-3*(H/10))*B^3 := mul_le_mul_of_nonneg_right ht (by have := exp_pos (H/10); unfold B; positivity)
    _ = _ := by
      unfold B
      rw [← exp_nat_mul,← exp_add]
      congr 1
      norm_num

theorem capture_union {f : Freq N → ℝ} (hR : 0 ≤ R) (hκ : 10 ≤ κ*H)
    (J : Axis → Freq N → ℝ)
    (hr : ∀ i ξ, 0 ≤ J i ξ ∧ J i ξ ≤ 1)
    (hs : ∀ i, Spread M (R/10) (Real.exp (a*H)) (Real.exp (κ*H/10))
      (fun ξ => (J i ξ:ℂ)))
    (hup : ∀ ξ, a+3*d ≤ f ξ → ∃ i, 1-J i ξ ≤ 4*Real.exp (-(d^2/(2*V))*H)) :
    ∃ J : Freq N → ℝ, Captured M R H a κ d V f J := by
  let P := joinTest (J 0) (J 1)
  have hP := joinTest_range (hr 0) (hr 1)
  have hQ := joinTest_range (J := P) (fun ξ => (hP ξ).1) (hr 2)
  refine ⟨joinTest P (J 2),fun ξ => (hQ ξ).1,?_,?_⟩
  · intro ξ hx
    obtain ⟨i,hi⟩ := hup ξ hx
    have he : J i ξ ≤ joinTest P (J 2) ξ := by
      fin_cases i
      · exact (hP ξ).2.1.trans (hQ ξ).2.1
      · exact (hP ξ).2.2.trans (hQ ξ).2.1
      · exact (hQ ξ).2.2
    exact le_trans (sub_le_sub_left he _) hi
  · have hP' := joinTest_spread (exp_pos _) (by positivity : 0 ≤ R/10) (hs 0) (hs 1)
      (by positivity)
    have hQ' := joinTest_spread (exp_pos _) (by positivity : 0 ≤ R/10) hP' (hs 2)
      (by positivity)
    exact Envelope.mono (hQ'.enlarge (by linarith only [hR]) le_rfl) (three_price hκ)

end Quartic5.Fejer

end
end
