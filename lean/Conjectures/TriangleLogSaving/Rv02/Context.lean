import Conjectures.TriangleLogSaving.Rv02.High
import Conjectures.TriangleLogSaving.Rv03.Field
import Conjectures.TriangleLogSaving.Rv03.Upper
import Conjectures.TriangleLogSaving.Rv03.Window
import Conjectures.TriangleLogSaving.Rv03.Tail

noncomputable section
namespace TriangleRv02
open MeasureTheory Filter TriangleRv03

set_option maxRecDepth 8192 in
def UpperWindow (K : ℕ) (t E L h ε : ℝ) (θ R : ℂ → ℂ) : Prop :=
  1 ≤ Real.log K ∧
  (∀ q : ℕ, q ≤ Nat.sqrt K → ∀ d : ℕ → ℝ,
    Integrable (fun x => observation K t E L θ R (usual q d x)) (PrimeRows.μ K)) ∧
  ∀ (d e : ℕ → ℝ) (s : Finset ℕ),
    (∀ n ∈ s, (n+1)^2 ≤ K ∧ Real.log K ^ 384 < ((n+1:ℕ):ℝ)) →
    (∑ n ∈ s, (max 0 (delta K t E L θ R d e (n+1) -
      delta K t E L θ R d e n))^2) ≤ ε * (E*h/Real.pi)^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem upper_window {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (K : ℕ) (t L : ℝ), N ≤ K →
      2*Real.pi*K^2 ≤ t → t+2*Real.sqrt t < 2*Real.pi*((K:ℝ)+1)^2 →
      let h := Real.log (t / (2*Real.pi)) / 2
      Real.log (2*Real.pi) - 3/10 ≤ L - 2*h →
      (∀ m : ℕ, 2 ≤ m →
        L - 2*h ∉ Set.Icc (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
          (2*((m:ℝ)-1)*h + (m:ℝ)/2)) →
      UpperWindow K t (2*Real.sqrt t) L h ε (Rsv.th G) (Osc.remTerm K) := by
  obtain ⟨A,hA,hframe⟩ := TriangleRv03.start
  obtain ⟨B,hB,hw⟩ := window_law
  obtain ⟨C,hC,N₁,hinv⟩ := upper_inverse
  obtain ⟨J₀,hJ₀,henergy⟩ := corner_energy
  let J := max J₀ unitCost
  have hu : unitCost ≤ J := le_max_right _ _
  have hj : J₀ ≤ J := le_max_left _ _
  obtain ⟨N₂,htail⟩ := upper_tail A B C J ε hA hC hu he
  have hlog : Tendsto (fun K : ℕ => Real.log (K:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (hlog.eventually (eventually_ge_atTop 100))
  refine ⟨max (max N₁ N₂) (max N₃ 1000),?_⟩
  intro K t L hK hl hr h hu₀ havoid
  have hlarge : 1000 ≤ K := by omega
  have hh : 100 ≤ Real.log K := hN₃ K (by omega)
  obtain ⟨h₁,h₂,hf⟩ := hframe G hg K t L hlarge hh hl hr hu₀
  have hl₀ : 100 ≤ L := by linarith only [hh,hf.freq]
  have pack : Package K t (2*Real.sqrt t) L (Rsv.th G) (Osc.remTerm K) A B C J := by
    refine ⟨hf,cap_L hh h₁ h₂ havoid,hB,hC,hJ₀.trans hj,
      fun j hv => area hlarge hf.left hf.right hl₀ hf.freq hv,
      fun j hv => hw K t (2*Real.sqrt t) L j hlarge hf.left hf.right hl₀ hv,
      replace_mp K,?_,?_⟩
    · intro y τ φ w hy hy'
      obtain ⟨hi,hb⟩ := hinv K (by omega) y τ φ w hy hy'
      exact ⟨hi,hb⟩
    · intro p hp d ψ z hz
      exact (henergy hp d ψ z hz).trans (mul_le_mul_of_nonneg_right hj (by linarith only [hh]))
  refine ⟨by linarith only [hh],?_,htail (by omega : N₂ ≤ K) pack h h₁⟩
  intro q hq d
  exact pack.integrable (valid_usual hlarge (Nat.le_sqrt'.mp hq) d)

end TriangleRv02
end
