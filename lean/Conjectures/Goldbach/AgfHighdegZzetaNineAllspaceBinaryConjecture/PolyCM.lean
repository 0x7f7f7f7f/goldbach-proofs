import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.JointCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from BoundedSupport in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace NineCM.Fejer
open Edge
variable {M N : ℕ} [NeZero N] {r B : ℝ}

variable {F : Freq N → ℂ}
theorem Tame.pointwise (h : Tame M r B F) (ξ : Freq N) : ‖F ξ‖ ≤ B := by
  rw [←wave_synth F ξ,Cubic81.Fejer.wave]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,AddChar.norm_apply,mul_one]
  exact h.mass

theorem Tame.expect {I : Type} [Fintype I] [Nonempty I] {f : I → Freq N → ℂ}
    (h : ∀ i, Tame M r B (f i)) : Tame M r B (fun ξ => 𝔼 i, f i ξ) := by
  have he : (fun ξ => 𝔼 i, f i ξ) = ((Fintype.card I:ℂ)⁻¹) • ∑ i, f i := by
    funext ξ
    rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,expect_eq_sum_div_card,card_univ,div_eq_mul_inv,
      mul_comm]
  rw [he]
  refine ((Tame.sum (c := fun _ => B) univ (fun i _ => h i)).scale _).mono le_rfl ?_
  rw [sum_const,card_univ,nsmul_eq_mul,norm_inv,Complex.norm_natCast]
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_cancel_left₀ hp.ne']


theorem Tame.mean {f : Fin 3 → Freq N → ℝ} (h : ∀ i, Tame M r B (fun ξ => (f i ξ:ℂ))) :
    Tame M r B (fun ξ => (Beam.mean (fun i => f i ξ):ℂ)) := by
  simp only [Beam.mean_eq,Complex.ofReal_expect]
  exact Tame.expect h

theorem TameReal.mean {f : Fin 3 → Freq N → ℝ} (h : ∀ i, TameReal M r B (f i)) :
    TameReal M r B (fun ξ => Beam.mean fun i => f i ξ) :=
  Tame.mean (fun i => (h i).tame)

theorem TameReal.mark {η : ℝ} (hη : regular η) {f : Freq N → ℝ}
    (h : TameReal M r B f) (hr : 0 ≤ r) (hB : 0 ≤ B) :
    TameReal M r (3*B+3) (fun ξ => Beam.mark η (f ξ)) := by
  have c := TameReal.cst (N:=N) M hr (le_refl 0) (1/100000)
    (by norm_num)
  have e : |1-5*η| ≤ exp 0 := by
    rw [abs_of_pos (sub_pos.mpr hη.2),exp_zero];linarith [hη.1]
  have a := TameReal.cst (N:=N) M hr (le_refl 0) (1-5*η) e
  have t := (c.mul h).mul ((h.flip hr hB).pow 2)
  have j := (h.mono hr (show B ≤ 0+B+↑(2:ℕ)*(B+1) by norm_num;linarith)).add t hr
  exact (a.mul j).mono hr (by norm_num;linarith)

end NineCM.Fejer

namespace NineCM.Beam
open Fejer Edge Orders
open Cubic81.Fejer.Approx

variable {N E : ℕ} [NeZero N] [NeZero E] {t η u B : ℝ}

def target (v : Point) := min 1 (max (2 * Real.sqrt v.val.1 / 2) ‖v.val.2‖)

theorem target_range (v : Point) : target v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_of_le_right (norm_nonneg _)),min_le_left _ _⟩

def cubicValue (t η : ℝ) (E T : ℕ) [NeZero E] (ξ : Cubic81.Edge.Freq N) :=
  Cubic81.Cell.adjusted Cubic81.one (Cubic81.Fejer.poolLabel (labelMap E))
    (Cubic81.Fejer.pool3 t η T) ξ

theorem raw_poly (r : Root t) (hη : regular η) (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ E : ℕ, ∀ [NeZero E], ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N] (j : Label E), ∃ p : Cubic81.Edge.Freq N → ℝ,
        Cubic81.Fejer.PolynomialInput (2*(T:ℝ)^(1-2*η)) B u
          (fun ξ => energy (cubicValue t η E T ξ)) p (scalar t η E T j) := by
  obtain ⟨B,hB,h⟩ := Cubic81.Fejer.Approx.uniform hu hu'
    (show Continuous target by unfold target;fun_prop) target_range
  refine ⟨B,hB,?_⟩
  intro E _
  filter_upwards [r.adjusted_tame hη (labelMap_surjective E) Cubic81.one] with T ht N _ j
  let b : Cubic81.Edge.Freq N → Label E → ℂ := cubicValue t η E T
  have hx (ξ : Cubic81.Edge.Freq N) (i : Label E) : ‖b ξ i‖ ≤ 2 := (ht N i).pointwise ξ
  have hr : 0 ≤ (T:ℝ)^(1-2*η) := by positivity
  have hv := Cubic81.Fejer.Tame.energy (b:=b) (ht N)
  let v (ξ : Cubic81.Edge.Freq N) := datum j (b ξ) (hx ξ)
  have hv' : Input (2*(T:ℝ)^(1-2*η)) v :=
    ⟨by positivity,hv,(ht N j).mono (by linarith) le_rfl⟩
  obtain ⟨p,hp,he⟩ := h v hv'
  refine ⟨p,by positivity,hB,hv,fun ξ => energy_range (hx ξ),hp,fun ξ => (he ξ).1,?_⟩
  intro ξ
  have hq : target (v ξ) = scalar t η E T j ξ := by
    simp only [target,v,datum,root_energy]
    rfl
  rw [←hq]
  exact (he ξ).2

end NineCM.Beam
end
