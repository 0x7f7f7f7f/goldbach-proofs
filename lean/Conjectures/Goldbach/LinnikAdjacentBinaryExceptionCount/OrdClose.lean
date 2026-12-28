import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdEnergy

/-! The ordinary columns required by the endpoint walk. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

open Walk

variable {s κ ξ σ K C ε δ κ₀ : ℝ} {cs : List Column}

theorem coefficient_bound (cs : List Column) : ∃ C, CoeffBound cs C := by
  obtain ⟨C,hC,h⟩ := uniform_score_bound cs
  obtain ⟨D,_,h'⟩ := countScore_bound cs
  exact ⟨max C D,hC.trans (le_max_left _ _),
    fun k hk x => (h k hk x).trans (le_max_left _ _),
    fun hv n hn hn' => (h' hv n hn hn').trans (le_max_right _ _)⟩

theorem admitted_shrink {δ' : ℝ} (h : δ' ≤ δ) {c : Column} (hc : admitted δ c) :
    admitted δ' c := by
  refine ⟨hc.1,hc.2.1,hc.2.2.1,?_⟩
  rcases hc.2.2.2 with h'|⟨T,hT,ht,h'⟩
  · exact Or.inl fun x hx => (add_le_add le_rfl h).trans (h' x hx)
  · refine Or.inr ⟨T,hT,ht,?_⟩
    intro x hx
    have hv := h' x hx
    dsimp only [Shares.long] at hv ⊢
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hv
    exact ⟨(add_le_add le_rfl h).trans h₁,(add_le_add le_rfl h).trans h₂,h.trans h₃,
      (add_le_add le_rfl h).trans h₄,(add_le_add le_rfl h).trans h₅,
      (add_le_add le_rfl h).trans h₆,(add_le_add le_rfl h).trans h₇,
      fun i hi => (add_le_add le_rfl h).trans (h₈ i hi)⟩

theorem slack_exists (hδ : 0 < δ) (hσ : 0 < σ) (hξ : 0 < ξ) :
    ∃ u, Slack u ∧ 100*u < δ ∧ 100*u < σ ∧ 100*u < ξ := by
  have h : 0 < min (1/1000000:ℝ) (min (δ/100) (min (σ/100) (ξ/100))) :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨u,hu,hu'⟩ := exists_between h
  simp only [lt_min_iff] at hu'
  exact ⟨u,⟨hu,hu'.1⟩,by linarith [hu'.2.1],by linarith [hu'.2.2.1],by linarith [hu'.2.2.2]⟩

theorem small_tolerance (γ : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t^2+(3+|γ|)*t ≤ ε := by
  let t := min 1 (ε/(4+|γ|))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have h1 : t ≤ 1 := min_le_left _ _
  have h2 := (le_div_iff₀ (by positivity : 0 < 4+|γ|)).mp
    (show t ≤ ε/(4+|γ|) from min_le_right _ _)
  exact ⟨t,ht,by nlinarith⟩

theorem arithmetic_O2 (hK : 0 < K) (hT : TwistBound K)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : ∀ c ∈ cs, admitted δ c) (hC : CoeffBound cs C)
    (hs : 1/10 < s) (hsk : s < κ) (hk : κ < 1/9) (hk' : 1/9 - δ/2 < κ)
    (hκ : κ₀ ≤ s) (hσ : 0 < σ) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hl : ∀ᶠ X in atTop, LongFixed X δ κ₀ κ ξ σ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^(1-ξ) →
      O2 X (wheel X) D κ (signedMean s cs) ε
        (normalized X (wheel X) (arithmetic X s (binned s cs))) := by
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := slack_exists hδ hσ hξ
  obtain ⟨t,ht,ht'⟩ := small_tolerance (signedMean s cs) hε
  have hb := obeys_binned hC.1 hC.2.1 s
  have hm := uniform_arithmetic hs.le hK hT hb (t/3) (by positivity)
  have hx := controlled hu hs hsk hk hk' hδ' h₁ h₂ hξ
    (show 0 < t^2/1000 by positivity) K C cs
  have hp := profile_small hs.le (show 0 < t^2/2 by positivity) K C cs
  have hv := movement_small hu h₃ hξ' ht s C (zero_le_one.trans hC.1) cs
  have hr := restore_small (κ := κ) (by linarith) (show 0 < t^2 by positivity)
  filter_upwards [hl,hx,hm,hp,hv,hr] with X hL hX hm hp hv hr
  intro D hD a l r he A hA
  have hw := hX.widths
  have hn := hX.large.1
  have hd := hX.hD D hD
  have hpos : 0 < X := Nat.zero_lt_of_lt hn.gt_one
  have hcard : 0 < A.card := Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity : 0 < (X:ℝ)^κ) hA.1)
  have hg := gap_control hK hT hX hu h₂ hδ hδ' hκ hc hC hL
    (int_unit he.2.2.2) hD hA
  have hg' : 10*wheel X*(tiled X s cs).gapEnergy X (cutU X u) a A ≤ (X:ℝ)*t^2 := by
    linarith only [hg,show (0:ℝ) ≤ X*t^2 by positivity]
  have hz := hr (cutU X u) hw.U hw.U4 a l r he D (by omega) A hA
  have hm' := hm 1 (one_dvd _) (1:ZMod 1) isUnit_one
  exact ((tiled X s cs).transfer hK hT hn.large hw.pH hw.pX hw.pH2 hw.W hw.Ux hd
    hn.rough (tiled_bounded hn hC.1 hC.2.1) (tiled_matches hn hX.large.2.2.2 hc)
    he (card_pos.mp hcard) hA.2 ht hm' hp (hv D hD) hg' hz).trans ht'

theorem ordinary_of_twist (hK : 0 < K) (hT : TwistBound K)
    (hL : Long.Translation) (hW : Shares.Witness) : Walk.Ordinary wheel := by
  obtain ⟨cs,b,hb,hcs,ht⟩ := hW
  let δ := min b 1
  have hδ : 0 < δ := lt_min hb zero_lt_one
  have hδ' : δ ≤ 1 := min_le_right _ _
  have hdb : δ ≤ b := min_le_left _ _
  have hc : ∀ c ∈ cs, admitted δ c := fun c h => admitted_shrink hdb (hcs _ h)
  obtain ⟨C,hC⟩ := coefficient_bound cs
  obtain ⟨κ₀,h₀,h₁,hh⟩ := long_trials hL hδ
  have hmax : max (max (1/10) κ₀) (1/9-δ/2) < (1/9:ℝ) :=
    max_lt (max_lt (by norm_num) h₁) (by linarith)
  obtain ⟨s,hs,hs'⟩ := exists_between hmax
  obtain ⟨κ,hsk,hk⟩ := exists_between hs'
  have hlow := (max_lt_iff.mp hs).1
  have hs₁ := (max_lt_iff.mp hlow).1
  have hs₂ := (max_lt_iff.mp hlow).2
  have hs₃ := (max_lt_iff.mp hs).2
  have htotal := ht s ⟨by linarith,hs'⟩
  let ξ := (1/9 - κ)/3
  have hξ : 0 < ξ := by unfold ξ;linarith
  have hξ' : κ + 2*ξ < 1/9 := by unfold ξ;linarith
  obtain ⟨σ,hσ,hL⟩ := hh κ ξ (hs₂.trans hsk) hk hξ (by linarith)
  have hγ : 0 < signedMean s cs := (sub_pos.mpr htotal).trans_le
    (signedMean_lower (by linarith) cs)
  refine ⟨κ,s,1+8*C,(1-total s cs)/2,signedMean s cs,ξ,
    by linarith,hk,by linarith,by linarith [hC.1],by linarith,hγ,hξ,hξ',?_⟩
  intro ε hε
  have hf := obeys_binned hC.1 hC.2.1 s
  have hrough := normalized_rough (by linarith : s < 1) hf
  have h5 := arithmetic_O5 hs₁.le hK hT hf htotal hε
  have h2 := arithmetic_O2 hK hT hδ hδ' hc hC hs₁ hsk hk (hs₃.trans hsk)
    hs₂.le hσ hξ (by linarith) hL hε
  filter_upwards [hrough,h5,h2] with X hr h₅ h₂
  intro D _ hD
  exact ⟨_,hr,h₂ D hD,h₅⟩

end
end AdjacentPair.Ord
