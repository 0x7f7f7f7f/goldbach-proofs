import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.CaptureCM
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.EmpiricalPass

/- Simultaneous detection on the six-dimensional lattice. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace NineCM

def spanSize (T : ℕ) := 6 * Real.log T

lemma spanSize_eq (T : ℕ) : spanSize T = 2*Fejer.logSize T := by
  rw [spanSize,Fejer.logSize];ring

lemma spanSize_lim : Tendsto spanSize atTop atTop := by
  simp_rw [show spanSize = fun T => 2*Fejer.logSize T from funext spanSize_eq]
  exact Fejer.logSize_lim.const_mul_atTop (by norm_num)

lemma spanSize_pos {T : ℕ} (ht : 2 ≤ T) : 0 < spanSize T := by
  rw [spanSize_eq]
  exact mul_pos zero_lt_two (Fejer.logSize_pos ht)

namespace Beam
open Fejer Edge Orders

variable {N M E : ℕ} [NeZero N] [NeZero E] {z : Triple} {t η κ d : ℝ}

def value (t η : ℝ) (z : Triple) (E T : ℕ) [NeZero E] (ξ : Freq N) :=
  Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ

def singleCost {L : Type} [Fintype L] (j : L) (b : L → ℂ) := min 1 (Budget.single j b)

lemma single_range {L : Type} [Fintype L] (j : L) (b : L → ℂ) :
    singleCost j b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_of_le_right (norm_nonneg _)),min_le_left _ _⟩

def tripleCost (t η : ℝ) (z : Triple) (E T : ℕ) [NeZero E] (j : Fin 3 → Label E)
    (ξ : Freq N) := mean (fun i => singleCost (j i) (value t η (orient z i) E T ξ))

def probe (t η : ℝ) (z : Triple) (E T : ℕ) [NeZero E] (j : Fin 3 → Label E)
    (ξ : Freq N) := mark η (tripleCost t η z E T j ξ)

def score (t η : ℝ) (z : Triple) (E T : ℕ) [NeZero E] (ξ : Freq N) :=
  mean (fun i => Cell.rms (value t η (orient z i) E T ξ)^2 / 4)

def scalar (t η : ℝ) (E T : ℕ) [NeZero E] (j : Label E) (ξ : Cubic81.Edge.Freq N) :=
  singleCost j (Cubic81.Cell.adjusted Cubic81.one (Cubic81.Fejer.poolLabel (labelMap E))
    (Cubic81.Fejer.pool3 t η T) ξ)

lemma probe_eq (t η : ℝ) (z : Triple) (T : ℕ) (j : Fin 3 → Label E) :
    probe (N:=N) t η z E T j = cost z η (fun i => scalar t η E T (j i)) := by
  funext ξ
  simp only [probe,tripleCost,value,packet_view,cost,scalar]

omit [NeZero N] in
lemma triple_range (t η : ℝ) (z : Triple) (T : ℕ) (j : Fin 3 → Label E) (ξ : Freq N) :
    tripleCost t η z E T j ξ ∈ Set.Icc (0:ℝ) 1 := mean_bounds fun _ => single_range _ _

lemma capture_weaken {R H a κ d v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) (hH : 0 ≤ H)
    {f J : Cubic81.Edge.Freq N → ℝ}
    (h : Cubic81.Fejer.Captured M R H a κ d v f J) :
    Cubic81.Fejer.Captured M R H a κ d w f J := by
  refine ⟨h.range,fun ξ hξ => (h.upper ξ hξ).trans ?_,h.spread⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hvw (by norm_num)))) hH)) (by norm_num)

theorem scalar_tests (r : Root t) (hη : regular η) (hM : 0 < M)
    (j : Fin 3 → Label E) (hk : 0 < κ) (hd : 0 < d) :
    ∃ ε V H₀ : ℝ, 0 < ε ∧ 0 < V ∧ 0 < H₀ ∧
    ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H₀ ≤ H → (H = logSize T ∨ H ≤ ε*logSize T) →
    ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ (i : Fin 3) (b : ℝ), ∃ J : Cubic81.Edge.Freq N → ℝ,
      Cubic81.Fejer.Captured M ((T:ℝ)^(1-2*η)) H b κ d V
        (fun ξ => mark η (scalar t η E T (j i) ξ)) J := by
  have h1 : Cubic81.one ≠ 0 := by decide
  choose e v k he hv hh h using fun i => r.harvest_labels hη (r.primary_signal hη) E hM
    h1 (Budget.single_cost (labelMap E) (j i)) hk hd
  obtain ⟨i,_,hi⟩ := exists_min_image univ e univ_nonempty
  obtain ⟨a,_,ha⟩ := exists_max_image univ v univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ k univ_nonempty
  refine ⟨e i,v a,k b,he i,hv a,hh b,?_⟩
  filter_upwards [eventually_all.mpr h,eventually_ge_atTop 2] with T hT ht H hH hw N _ hN l u
  have hwin := hw.imp_right fun h' =>
    h'.trans (mul_le_mul_of_nonneg_right (hi l (mem_univ _)) (logSize_pos ht).le)
  obtain ⟨J,hJ⟩ := hT l H ((hb l (mem_univ _)).trans hH) hwin N hN u
  exact ⟨J,capture_weaken (hv l) (ha l (mem_univ _)) ((hh b).le.trans hH) hJ⟩

theorem harvest (r : Root t) (hη : regular η) (hM : 0 < M) (hz : z ≠ 0)
    (j : Fin 3 → Label E) (hκ : 0 < κ) (hd : 0 < d) :
    ∃ ε V H₀ : ℝ, 0 < ε ∧ 0 < V ∧ 0 < H₀ ∧
    ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H₀ ≤ H → (H = spanSize T ∨ H ≤ ε*spanSize T) →
    ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ a : ℝ, ∃ J : Freq N → ℝ,
      Captured M ((T:ℝ)^(1-η)) H a κ d V (probe t η z E T j) J := by
  obtain ⟨ε,V,K,he,hV,hK,hs⟩ := scalar_tests r hη hM j (focus_pos hκ d) (half_pos hd)
  obtain ⟨C,hC,h⟩ := point_short z
  let K' := 2*K + 3*cuts d/κ + 32*V/d^2
  have h0 := cuts_nonneg d
  have hk : 0 < K' := by unfold K';positivity
  refine ⟨ε,16*V,K',he,by positivity,hk,?_⟩
  filter_upwards [hs,capacity hη C d] with T ht hscale H hH hw N _ hn a
  obtain ⟨hN,hD,_⟩ := hscale N hn
  have hv' : 0 ≤ 3*cuts d/κ := by positivity
  have hv'' : 0 ≤ 32*V/d^2 := by positivity
  have h1 : 2*K ≤ H := by unfold K' at hH;linarith
  have h2 : 3*cuts d/κ ≤ H := by unfold K' at hH;linarith
  have h3 : 32*V/d^2 ≤ H := by unfold K' at hH;linarith
  have hw' : H/2 = logSize T ∨ H/2 ≤ ε*logSize T := by
    rw [spanSize_eq] at hw
    exact hw.imp (fun h => by linarith) (fun h => by linarith)
  rw [probe_eq]
  exact joint_capture hz hη hκ hd hV (by positivity) (hk.le.trans hH) h
    (zero_le_one.trans hC) hN hD (by linarith [(div_le_iff₀ hκ).mp h2]) h3
    (fun _ _ => single_range _ _) (ht (H/2) (by linarith) hw' N hn)

end Beam
end NineCM
end
