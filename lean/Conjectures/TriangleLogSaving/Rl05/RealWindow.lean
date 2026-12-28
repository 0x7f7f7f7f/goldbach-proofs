import Conjectures.TriangleLogSaving.Rl05.RealWindowFare
import Conjectures.TriangleLogSaving.Rl05.RealSign

noncomputable section
namespace Twist.RL

open Osc Many Finset MeasureTheory Filter
open PrimeRows (X)
open scoped Classical

variable {K : ℕ} {G : ℂ → ℂ} {v : ℝ}

def legal (K : ℕ) (L : ℝ) :=
  2*Real.pi*(K:ℝ)^2 ≤ epoch K ∧
  epoch K + extent K < 2*Real.pi*((K:ℝ)+1)^2 ∧
  Real.log (2*Real.pi)-3/10 ≤ L - 2*logAt (epoch K) ∧ allowed (logAt (epoch K)) L

def obsGain (G : ℂ → ℂ) (K : ℕ) (L : ℝ) (d : Tune) (w : ℝ) :=
  (∀ a : ℕ → ℝ, (realRoots (epoch K) (extent K) L (field G K a)).Finite ∧
    ∀ z ∈ realRoots (epoch K) (extent K) L (field G K a),
      AnalyticAt ℂ (field G K a) z ∧ 0 < analyticOrderNatAt (field G K a) z) ∧
  (∀ q ∈ Icc (2:ℕ) 3, Integrable (trueObs G K q L d) (PrimeRows.μ K) ∧
    Integrable (trueObs G K q L 0) (PrimeRows.μ K)) ∧
  w = gain G K L d

def bandBase (K : ℕ) := (Real.log (K:ℝ))^((41:ℝ)/40)

def reached (G : ℂ → ℂ) (K : ℕ) :=
  ∃ L ∈ Set.Icc (bandBase K) (2*bandBase K), legal K L ∧
    ∃ d w, obsGain G K L d w ∧ (K:ℝ)*(Real.log (K:ℝ))^((2:ℝ)/3) ≤ w

lemma power_log (A : Arena K) {r : ℝ} {i : ℤ} (he : (2400000:ℝ)*r = i) :
    (Real.log K)^r = A.b.w i := by
  rw [A.log,Base.w,← Real.rpow_intCast_mul A.b.pos.le]
  rw [show ((2400000:ℤ):ℝ)*r = i by simpa using he,Real.rpow_intCast]
  rfl

lemma probe_mem (A : Arena K) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    A.probe v ∈ Set.Icc (bandBase K) (2 * bandBase K) := by
  have he : A.probe v = v * bandBase K := by
    rw [Arena.probe,bandBase,power_log A (i := 2460000) (by norm_num),A.R.rate,
      A.log,mul_comm _ v,mul_assoc,A.b.prod,show (60000:ℤ)+2400000 = 2460000 by decide]
  have hn : 0 ≤ bandBase K := by unfold bandBase; have := A.hp; positivity
  rw [he]
  exact ⟨le_mul_of_one_le_left hn hv.1,mul_le_mul_of_nonneg_right hv.2 hn⟩

lemma verified (A : Arena K) (hg : Rsv.IsLogGamma G) (hv : v ∈ Set.Icc (1:ℝ) 2) (d : Tune) :
    obsGain G K (A.probe v) d (gain G K (A.probe v) d) := by
  refine ⟨real_regular (A.pane hv) hg,?_,rfl⟩
  intro q hq
  have ht (g : Many.Grid K) (hc : Chamber g A.b) (he : g.Q = q) (u : Tune) :
      Integrable (trueObs G K q (A.probe v) u) (PrimeRows.μ K) := by
    rw [← he]
    exact trueObs_int (A.pane hv) hc hg (A.probe_cap hv)
      ((mem_Icc.mp hq).1.trans_eq he.symm) u
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  rcases show q = 2 ∨ q = 3 by omega with rfl | rfl
  · exact ⟨ht _ A.left A.sync.two d,ht _ A.left A.sync.two 0⟩
  exact ⟨ht _ A.right A.sync.three d,ht _ A.right A.sync.three 0⟩

private lemma lower_of_pair (P Q : Prop) (x y : ℝ) (h : P ∧ Q ∧ x < y) : x ≤ y :=
  le_of_lt h.2.2

lemma counter (A : Arena K) (hg : Rsv.IsLogGamma G)
    (h : ∀ i : ℕ, i < K → A.b.w 1678300 ≤ ∫ v, profit A hg i v) :
    reached G K := by
  obtain ⟨v,hv⟩ := real_advantage A hg h
  refine ⟨A.probe v,probe_mem A hv.1,⟨le_rfl,A.time.high,A.probe_low hv.1,hv.2.1⟩,
    drive A.D A.b,_,verified A hg hv.1 _,?_⟩
  rw [power_log A (i := 1600000) (by norm_num)]
  exact lower_of_pair (v ∈ Set.Icc (1:ℝ) 2) (allowed (logAt (epoch K)) (A.probe v))
    ((K:ℝ)*A.b.w 1600000) (gain G K (A.probe v) (drive A.D A.b)) hv

lemma locate_large (D : Device) (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∃ A : Arena K, A.D = D ∧ B ≤ A.b.x ∧ Good A.R := by
  obtain ⟨Z,hZ⟩ := good_eventually
  obtain ⟨Y,hY⟩ := gear
  obtain ⟨C,hC⟩ := size_bound D
  obtain ⟨H,hH⟩ := Many.supply_bound (Q := 2) (by decide) 1
  obtain ⟨J,hJ⟩ := Many.supply_bound (Q := 3) (by decide) 1
  have he := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1000:ℕ),he.eventually (eventually_ge_atTop 100),
    rare_large 2,rare_large Y,rare_large C,rare_large H,rare_large J,rare_large B,rare_large Z]
      with K hk hs ht hy hc hh hj hb hz
  change 100 ≤ Real.log K at hs
  let b := Base.mk (rareBase (Real.log K)) ht
  have hl : Real.log K = b.w 2400000 := rare_law (by linarith) ht
  obtain ⟨g,u,hg,hu,hcoup⟩ := parallel (Nat.cast_pos.mpr (by omega)) hs hl (hH b hh).1 (hJ b hj).1
  obtain ⟨⟨R⟩,hr⟩ := hY b hg.toRich hy
  exact ⟨⟨b,D,R,hr,hC b hg.toRich hc K hk hl,g,u,hg,hu,hcoup,hk,hs⟩,rfl,hb,hZ R hz⟩

lemma finish (D : Device) (B : ℝ)
    (h : ∀ {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G),
      A.D = D → B ≤ A.b.x → Good A.R →
      ∀ i : ℕ, i < K → A.b.w 1678300 ≤ ∫ v, profit A hg i v) :
    ∃ G : ℂ → ℂ, Rsv.IsLogGamma G ∧ ∀ N : ℕ, ∃ K : ℕ, max N 9 ≤ K ∧ reached G K := by
  obtain ⟨G,hg⟩ := Rsv.existG
  refine ⟨G,hg,fun N => ?_⟩
  obtain ⟨K,hk,A,hd,hb,hr⟩ := ((eventually_ge_atTop (max N 9)).and (locate_large D B)).exists
  exact ⟨K,hk,counter A hg (h A hg hd hb hr)⟩

end Twist.RL
end
