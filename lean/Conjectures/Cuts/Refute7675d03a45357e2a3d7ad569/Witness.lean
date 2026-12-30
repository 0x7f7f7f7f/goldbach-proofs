import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Parameters
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Fine
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Peak

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

variable {N q : ℕ}

set_option maxHeartbeats 800000 in
theorem witness (s : Scene N q) (V : Finset (Finset ℕ))
    (hsub : V ⊆ (range N).powerset)
    (hg : (1-1/(q:ℝ))*((range N).powersetCard (N/2)).card ≤ (V.card:ℝ)) :
    ∃ U ∈ V, ∃ A B : Finset ℕ,
      (A ⊆ Icc 1 N ∧ A.card*q = N ∧ Energy (value q A) N (10^21)) ∧
      (B ⊆ Icc 1 N ∧ B.card*q = N ∧ Energy (value q B) N (10^21)) ∧
      (∀ k ∈ U, C (value q A) N k = C (value q B) N k) ∧
      s.scale/1000 ≤ |P (value q A) N - P (value q B) N| := by
  have hq := s.q_ge
  obtain ⟨n,b,hsize,hn,hb⟩ := s.count
  have hn' : 6 ≤ N := hq.trans (by
    rw [hsize];exact Nat.le_mul_of_pos_left _ (by omega))
  have hd := s.R.long hn' hb
  obtain ⟨U,hu,hdense⟩ := successful (touch_deg N (2*s.d) s.R.exception_card)
    (by omega) s.n_pos s.hlog.2 V hsub hg
  obtain ⟨o,ho⟩ := seating_exists s.hH s.hN s.hgap
  obtain ⟨g,hg',hsm,hoff⟩ := packet_exists s.hm s.hpd s.hZ s.hc s.hc' s.hg
  have h₁ : 3*s.d ≤ s.L := by have := s.hL;omega
  have h₂ : s.L ≤ N :=
    (Nat.le_mul_of_pos_left s.L (by have := s.hH;omega : 0 < 2*s.H)).trans s.hN
  have h₃ : 256*q ≤ windowFactor (budget s.m)*q :=
    Nat.mul_le_mul_right _ (by unfold windowFactor;omega)
  let J := N-2*s.d
  have hj : N = J+2*s.d := by unfold J;omega
  obtain ⟨H,he,hH⟩ := fine ho h₁ hj s.ht s.ht' hsm hdense h₃ (by omega) s.hc.le s.thin
  obtain ⟨hw,hp,hen,hwb,hwc⟩ :=
    train_bounds s.hbig s.hr s.hL s.hH ho s.hZ hg' hoff
  obtain ⟨e⟩ := encode hd he s.parity (by omega) hb hn hsize hj hH
    (mem_powerset.mp (hsub hu)) hw
  have hpk := e.peak s.toStage hg' s.slow hw hp
    (fun p _ hi => train_abs ho g hg'.small p hi) hwb hwc
  refine ⟨U,hu,e.A false,e.A true,
    ⟨e.sub false,e.count false,e.energy s.toStage false s.slow (hen false)⟩,
    ⟨e.sub true,e.count true,e.energy s.toStage true s.slow (hen true)⟩,
    e.exact_on,e.separate s.toStage hpk⟩

lemma enough (s : Scene N q) {D : ℝ} (hd : 0 < D) (hm : 4000*D < s.m) :
    D*N*(Real.log N)^2 < s.scale/1000 := by
  have hq : (1:ℝ) ≤ q := s.q_one
  have hn : (0:ℝ) < N := by exact_mod_cast s.n_pos
  have hq' : (0:ℝ) < q := by linarith only [hq]
  have hl : Real.log N ≤ 2*(q:ℝ) := by linarith only [s.hlog.2,hq]
  unfold Stage.scale
  rw [s.hTN]
  calc
    _ ≤ D*(N:ℝ)*(2*(q:ℝ))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ s.hlog.1.le hl _) (by positivity)
    _ = 4000*D*((N:ℝ)*(q:ℝ)^2)/1000 := by ring
    _ < _ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hm (by positivity)) (by norm_num)

end
end GS03
