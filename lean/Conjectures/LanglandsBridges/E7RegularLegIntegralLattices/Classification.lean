import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Saturation
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Decompose
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.PsiIntegral
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Reach
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Uniqueness
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Raw

noncomputable section
open scoped Classical
namespace ERL

variable {k : Type} [Field k] {c : O k} {l : L → O k} {S : Finset L}

private theorem allowed_degree (hc : PowerSeries.order c = 1) (hl : IsUnit (l theta))
    {m : L} (hm : Small m) (n : L → F k)
    (hi : InLat m (fun b => inc k (l b) + drift (inc k c) n b)) :
    ∃ d, m = mu d := by
  rcases small_class hm with h | ⟨h, ht⟩
  · exact h
  have hz : mu 0 = 0 := by simp [mu, eps]
  have hw : InLat (mu 0) (drift (inc k c) n) := by
    intro b hb
    rw [hz, ip_zero_left]
    have hp := (hi b hb).mono (h b hb)
    simpa only [add_sub_cancel_left] using hp.sub (intg_inc (l b)).level
  obtain ⟨v, hv, he⟩ := saturated 0 hc n hw
  rw [hz] at hv
  have ho : out theta := ⟨rt_theta, rfl⟩
  have ht' := drift_theta c hc v hv
  rw [he theta ho] at ht'
  have hl' := (exact_inc hl).add_high ht'
  have := hl'.ge (hi theta ho)
  omega

private theorem drift_read (a : F k) (n : L → F k) :
    drift a (readOut n) = drift a n := by
  have he : readOut (readOut n) = readOut n := by
    funext b
    unfold readOut
    split <;> rfl
  funext b
  simp only [drift, he]

private theorem center_at (hS : table S) (hc : PowerSeries.order c = 1)
    (d : ℕ) (n : L → F k) (hn : InLat (mu d) (drift (inc k c) n)) :
    ∃ z, central S c z ∧ ∀ b ∈ S, Level (ip (mu d) b) (n b - z b) := by
  obtain ⟨v, hv, he⟩ := saturated d hc n hn
  refine ⟨readOut (n-v), (central_iff hS c _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    exact ite_eq_right (mt (hS b).mpr hb)
  · intro b hb
    rw [drift_read, drift_sub, Pi.sub_apply, he b hb, sub_self]
  · intro b hb
    have ho := (hS b).mp hb
    rw [readOut, ite_eq_left ho, Pi.sub_apply, sub_sub_cancel]
    exact hv b ho

private theorem field_level (l : L → O k) (d : ℕ) (b : L) (hb : out b) :
    Level (ip (mu d) b) (inc k (l b)) := (intg_inc (l b)).level.mono (mu_out d hb)

theorem classify [CharP k 3] (S : Finset L) (c : O k) (l : L → O k) (hS : table S)
    (hc : PowerSeries.order c = 1) (hl : IsUnit (l theta)) : normalTest S c l := by
  refine ⟨?_, ?_, fun d f n z _ _ => normal_same hS d f n z⟩
  · intro g hg hi
    obtain ⟨m, n, hm, hs⟩ := integral_position hS hc l hg hi
    have hreg := (hs _).mp hi
    rw [mul_apply_eq_comp, radOp_field hS, psi_integral hm hS hc] at hreg
    obtain ⟨d, rfl⟩ := allowed_degree hc hl hm n hreg
    have hn : InLat (mu d) (drift (inc k c) n) := by
      intro b hb
      simpa only [add_sub_cancel_left] using (hreg b hb).sub (field_level l d b hb)
    obtain ⟨z, hz, he⟩ := center_at hS hc d n hn
    have hsame := (normal_same hS d d n z).mpr ⟨rfl, he⟩
    exact ⟨d, z, hz, fun v => (hs v).trans (hsame v)⟩
  · intro d n hn
    refine ⟨?_, normal_mem hS d n⟩
    rw [normal, mul_apply_eq_comp, radOp_field hS, psi_integral (mu_small d) hS hc]
    intro b hb
    change Level _ (inc k (l b) + drift (inc k c) n b)
    rw [((central_iff hS c n).mp hn).2 b hb, add_zero]
    exact field_level l d b hb

end ERL
