import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BlockCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.ShelvesCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from Decomposition and SpectralLink in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


variable (Ω : Set NineCM.Triple)
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace NineCM.Supply
open Fejer Edge Balance

def lowPart (t η δ : ℝ) (z : Triple) (E T N : ℕ) [NeZero E] [NeZero N] :=
  charge ((1 - indicator t η δ z E T) * Edge.symbol z (pool3 t η T))
    (Edge.wave (N:=N) (pruned Ω T))

def Lower (t η δ e : ℝ) (z : Triple) :=
  ∀ (E : ℕ) [NeZero E] (K : ℝ), 0 ≤ K →
    ∀ᶠ T : ℕ in atTop, Blend.Scale t T → ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      charge (indicator t η δ z E T) (Edge.wave (N:=N) (pruned Ω T)) ≤ K * sizeTwo T →
      -e * sizeTwo T ≤ lowPart Ω t η δ z E T N

def LowerResult (t : ℝ) (z : Triple) :=
  ∀ η : ℝ, regular η → ∀ e : ℝ, 0 < e →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ → Lower Ω t η δ' e z

end NineCM.Supply
end

namespace NineCM.Blend
export Cubic81.Blend (trim middle tail integral)
end NineCM.Blend
section

/-!
Put the signed and absolute estimates in the same normalization.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Blend

open Supply Edge Balance Fejer
open scoped Topology

variable {t b C η θ δ : ℝ} {z : Triple} {T N E : ℕ} [NeZero N]

def cutoff (T : ℕ) : ℝ := (log (log T))^3 / log T

lemma cutoff_zero : Tendsto cutoff atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n:=3)).tendsto_div_nhds_zero.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

lemma gate_cases (t η : ℝ) (z : Triple) (δ : ℝ) (E : ℕ) [NeZero E] (T : ℕ) (ξ : Freq N) :
    (indicator t η δ z E T ξ = 0 ∧ |symbol z (pool3 t η T) ξ| ≤ δ) ∨
    indicator t η δ z E T ξ = 1 := by
  unfold indicator Cell.gate
  split
  · exact Or.inr rfl
  · rename_i h
    exact Or.inl ⟨rfl,(Cell.major _ _ _ _).trans (le_of_not_ge h)⟩

theorem low_charge {U : Finset Triple} {d : ℝ} (hT : 1 < T)
    (hl : |𝔼 ξ : Freq N,
      Cubic81.Small.clip ((log (log T))^3) (log T * symbol z U ξ) *
        ‖wave (pruned Ω T) ξ‖^2| ≤ d * (volume T / log T)) :
    -d * sizeTwo T ≤ charge (fun ξ => trim (log T) ((log (log T))^3) (symbol z U ξ))
      (wave (N:=N) (pruned Ω T)) := by
  have h := div_le_div_of_nonneg_right (abs_le.mp hl).1
    (log_pos (by exact_mod_cast hT : (1:ℝ) < T)).le
  unfold charge trim
  simp only [div_mul_eq_mul_div,← expect_div]
  refine le_trans (le_of_eq ?_) h
  unfold sizeTwo
  ring

lemma mid_charge (U P : Finset Triple) (z : Triple) (s r : ℝ) :
    charge (fun ξ => middle s r (symbol z U ξ)) (wave (N:=N) P) = Mid.slice N P U z s r := by
  unfold charge Mid.slice middle
  refine expect_congr rfl fun ξ _ => ?_
  split <;> simp_all only [true_and,ite_true,ite_false,zero_mul]

lemma tail_charge (U P : Finset Triple) (z : Triple) (r : ℝ) :
    charge (fun ξ => tail r (symbol z U ξ)) (wave (N:=N) P) = Mid.tail N P U z r := by
  unfold charge Mid.tail Mid.region tail
  refine expect_congr rfl fun ξ _ => ?_
  split <;> simp_all only [ite_true,ite_false,zero_mul,one_mul]

lemma choose_gate {D K e : ℝ} (hD : 0 < D) (hK : 0 < K) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ Y : ℝ,
      ∀ᶠ T : ℕ in atTop, 2*(e/8) + cutoff T*Y + (δ+cutoff T)*(D*K) ≤ e := by
  let δ := min (1/2) (e/(4*(D*K)))
  have hd : 0 < δ := by unfold δ; positivity
  have hk : δ ≤ e/(4*(D*K)) := min_le_right _ _
  have h := (le_div_iff₀ (by positivity)).mp hk
  refine ⟨δ,hd,min_le_left _ _,fun Y => ?_⟩
  have lim := ((cutoff_zero.mul_const Y).const_add (2*(e/8))).add
    ((cutoff_zero.const_add δ).mul_const (D*K))
  exact lim.eventually (ge_mem_nhds (by linarith))

end NineCM.Blend

end
end

section

/-!
Combine the signed low estimate with both middle ranges and take a single subsequence.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Blend

open Edge Supply Fejer Balance

variable {t η θ b C D δ d e r K Y : ℝ} {z : Triple} {T : ℕ}

def BoundAt (T : ℕ) (z : Triple) (A : Finset Triple) (d K r : ℝ) :=
  ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
    (-d*sizeTwo T ≤ charge
      (fun ξ => trim (log T) ((log (log T))^3) (symbol z A ξ))
      (Edge.wave (N:=N) (pruned Ω T))) ∧
    charge (fun ξ => middle (cutoff T) r (symbol z A ξ))
      (Edge.wave (N:=N) (pruned Ω T)) ≤ d*sizeTwo T ∧
    charge (fun ξ => tail r (symbol z A ξ))
      (Edge.wave (N:=N) (pruned Ω T)) ≤ K*sizeTwo T

theorem bound_at {A : Finset Triple} (ht : 1 < T)
    (hl : ∀ (N : ℕ) [NeZero N], 6*T < N → T.factorial ∣ N →
      |𝔼 ξ : Freq N, Cubic81.Small.clip ((log (log T))^3) (log T * symbol z A ξ) *
        ‖Edge.wave (pruned Ω T) ξ‖^2| ≤ d * (volume T / log T))
    (hm : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      Mid.slice N (pruned Ω T) A z (cutoff T) r ≤ d * Mid.mass T ∧
      Mid.tail N (pruned Ω T) A z r ≤ K * Mid.mass T) :
    BoundAt Ω T z A d K r := by
  unfold BoundAt
  filter_upwards [hm, eventually_gt_atTop (6*T)] with N h hN _ hn
  rw [mid_charge,tail_charge]
  exact ⟨low_charge Ω ht (hl N hN hn), h hn⟩

theorem pool_bound {I : Finset Index} (hi : Distribution t b C η θ D z T I)
    (hT : 1 < T) (hl : 1 ≤ log T) (hd : 0 < δ) (hK : 0 < K)
    (ht : ∀ i ∈ I, BoundAt Ω T z (block t i) d K r)
    (hp : 2*d + cutoff T*Y + (δ+cutoff T)*(D*K) ≤ e)
    (E : ℕ) [NeZero E] :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      charge (indicator t η δ z E T) (Edge.wave (N:=N) (pruned Ω T)) ≤ Y * sizeTwo T →
      -e * sizeTwo T ≤ Supply.lowPart Ω t η δ z E T N := by
  obtain ⟨hI,hw,hm,_⟩ := hi
  have hlog : 0 ≤ log (log T) := log_nonneg hl
  have hall := I.eventually_all.mpr ht
  filter_upwards [hall] with N h _ hn hc
  unfold Supply.lowPart
  exact integral (I:=I) (d:=d) (r:=r) (C:=(log (log T))^3)
    (f:=fun i => symbol z (block t i)) _
    (fun _ _ => weight_nonneg _ _ _ _) hw (hm N)
    (gate_cases t η z δ E T) (zero_lt_one.trans_le hl) (by positivity) hd.le
    (sizeTwo_pos hT).le hK.le hI hc
    (fun i hi => (h i hi hn).1) (fun i hi => (h i hi hn).2) hp

theorem lower_from_blocks (hs : Blocks t b C η θ D z) (hD : 0 < D)
    (low : LowResult Ω t b C η θ z) (mid : Mid.Estimate Ω b C η θ z) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ → Lower Ω t η δ' e z := by
  have hd : 0 < e/8 := by positivity
  obtain ⟨r,hr,_,ha⟩ := mid _ hd
  obtain ⟨K,hK,hb⟩ := ha r hr le_rfl
  obtain ⟨δ,hδ,hδ',hp⟩ := choose_gate hD hK he
  refine ⟨δ,hδ,hδ',?_⟩
  intro δ₁ h₁ h₂ E _ Y _
  have hl := Cubic81.Blend.log_lim.eventually (eventually_ge_atTop 1)
  filter_upwards [hs,low _ hd,hb,hp Y,eventually_gt_atTop 1,hl]
    with T hI l m hp' hT hlog hscale
  obtain ⟨I,hi⟩ := hI hscale
  have hp₁ := (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add h₂ (le_refl (cutoff T))) (mul_pos hD hK).le)).trans hp'
  refine pool_bound Ω (r:=r) (d:=e/8) hi hT hlog h₁ hK ?_ hp₁ E
  intro i h
  obtain ⟨q,γ,U,hp₀,heq⟩ := hi.2.2.2 i h
  rw [← heq]
  exact bound_at Ω hT (l hp₀) (m hp₀)

def Signed (t : ℝ) (z : Triple) :=
  ∀ {b C η θ : ℝ}, 0 < b → 0 < C → regular η → 0 < θ → θ ≤ 1/10000000 →
    θ ≤ η/10 → LowResult Ω t b C η θ z

theorem lower (ht : Root t) (hz : z ≠ 0) (h : Signed Ω t z) : LowerResult Ω t z := by
  intro η hη e he
  let θ := min (1/10000000) (η/10)
  have hp := hη.1
  have hθ : 0 < θ := by unfold θ; positivity
  have h₁ : θ ≤ 1/10000000 := min_le_left _ _
  have h₂ : θ ≤ η/10 := min_le_right _ _
  obtain ⟨b,C,D,hb,hC,hD,hS⟩ := blocks_exist ht hη hθ h₂ h₁ z
  exact lower_from_blocks Ω hS hD (h hb hC hη hθ h₁ h₂) (Mid.middle Ω hb hC hθ h₁ h₂ hz) he

end NineCM.Blend

end
end
