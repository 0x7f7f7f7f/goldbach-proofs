import Conjectures.TriangleLogSaving.Rv01.CSeries

noncomputable section
namespace TriangleRv01
open Osc MeasureTheory Finset
open PrimeRows (X μ)
open Many (Tune)

lemma cap {y h L : ℝ} (hy : 100 ≤ y) (hl : y ≤ h) (hh : h ≤ y+1)
    (hu : allowed h L) : L ≤ 100*y^2 := by
  by_contra! he
  have hp : 0 < 2*h := by linarith
  let m := ⌊L/(2*h)⌋₊
  have hs : h^2 ≤ (2*y)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hk : 10*h ≤ L/(2*h) := (le_div_iff₀ hp).mpr (by nlinarith [sq_nonneg y])
  have hm : 10*h < (m:ℝ)+1 := hk.trans_lt (Nat.lt_floor_add_one _)
  have hm' : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  have hl' : (m:ℝ)*(2*h) ≤ L := (le_div_iff₀ hp).mp
    (Nat.floor_le (by linarith : 0 ≤ L/(2*h)))
  have hr : L < ((m:ℝ)+1)*(2*h) := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have h₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 16))
  exact hu m hm' ⟨by linarith,by linarith⟩

def Result (G : ℂ → ℂ) (K Q : ℕ) (S : Finset ℕ) (t E L ε : ℝ) : Prop :=
  (∀ a, (roots t E L (field G K a)).Finite ∧ ∀ z ∈ roots t E L (field G K a),
    AnalyticAt ℂ (field G K a) z ∧ 0 < analyticOrderNatAt (field G K a) z) ∧
  ∀ d : Tune,
    let obs q := Many.rawObs G K q S t E L
    let avg q u := ∫ x, obs q u x ∂μ K
    let D q := avg q d - avg q 0
    ∀ b : ℕ, b ≤ Nat.sqrt K → (b:ℝ) ≤ (Real.log K)^400 →
      (∀ q ∈ Icc Q b, Integrable (obs q d) (μ K) ∧ Integrable (obs q 0) (μ K)) ∧
      (∑ q ∈ Ico Q b, |D (q+1)-D q|) ≤ ε*(E*logAt t/Real.pi)

lemma result {c : Case} (hf : c.Frame) (hg : Rsv.IsLogGamma c.G)
    (hp : Pane c.K c.t c.E c.L) (hl : c.H ≤ logAt c.t)
    {ε : ℝ} (he : 0 < ε) (hx : ε⁻¹ ≤ c.b.w 1) :
    Result c.G c.K c.Q c.S c.t c.E c.L ε := by
  refine ⟨hp.regular hg,?_⟩
  intro d obs avg D b hb hh
  constructor
  · intro q hq
    obtain ⟨hu,hv⟩ := mem_Icc.mp hq
    have ha : (q:ℝ) ≤ c.H^400 := le_trans (by exact_mod_cast hv) hh
    exact ⟨hf.integ hu (hv.trans hb) ha d,hf.integ hu (hv.trans hb) ha 0⟩
  refine (hf.series hb hh d).trans ?_
  refine (mul_le_mul_of_nonneg_left (hf.comparison he hx) hp.kp.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hp.norm_low hl) he.le

theorem uniform (hs : EventuallyFor Case.Solved) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G)
    (Q : ℕ) (hq : 2 ≤ Q) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≤ Q) →
      ∀ (K : ℕ) (t L : ℝ), N ≤ K → Q^2 ≤ K →
      2*Real.pi*K^2 ≤ t → t+2*Real.sqrt t < 2*Real.pi*((K:ℝ)+1)^2 →
      Real.log (2*Real.pi)-3/10 ≤ L-2*logAt t → allowed (logAt t) L →
      100 ≤ Real.log K ∧ Result G K Q S t (2*Real.sqrt t) L ε := by
  obtain ⟨N,hn⟩ := hs Q hq
  obtain ⟨M,hm⟩ := Many.uniform hg hq he
  obtain ⟨R,hr⟩ := Osc.chambers ε
  refine ⟨max N (max M R),?_⟩
  intro S hS K t L hk hqk ht ht' hu ha
  obtain ⟨hN,hMR⟩ := max_le_iff.mp hk
  obtain ⟨hM,hR⟩ := max_le_iff.mp hMR
  obtain ⟨h₀,h₁,b,g,hg',hx⟩ := hr K hR
  have st : SpanTime K t := ⟨h₀,h₁,ht,ht'⟩
  have hp := st.pane hu
  have hb := hm S hS K t L hM hqk ht ht' hu ha
  have hc := cap h₁ st.log_range.1 st.log_range.2 ha
  let c : Case := ⟨K,Q,0,S,G,t,2*Real.sqrt t,L,b⟩
  have hf : c.Frame := by
    refine ⟨hg'.toReady.log,hg'.toReady.toRich,fun d => (hb.2 d).1,?_⟩
    intro p hl hpr hsq hhi
    have hd : (c.layer p).Legal :=
      ⟨hg,hp,hc,hg'.toReady.log,hq,hS,hpr,hl,Nat.le_sqrt'.mp hsq,hhi⟩
    exact ⟨hd,hn _ hd rfl hN⟩
  exact ⟨h₁,result hf hg hp st.log_range.1 he hx⟩

lemma cutoff {K : ℕ} (h : 100 ≤ Real.log K) :
    ((min (Nat.sqrt K) ⌊Real.log (K:ℝ)⌋₊:ℕ):ℝ) ≤ (Real.log K)^400 := by
  have hh : 1 ≤ Real.log K := by linarith
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans
    ((Nat.floor_le (zero_le_one.trans hh)).trans (le_self_pow₀ hh (by decide)))

end TriangleRv01
