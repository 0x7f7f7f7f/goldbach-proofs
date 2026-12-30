import Conjectures.EdgePublic.GeoPotentialRangeGeometry.EnergyTransfer
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.SpatialLimits
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Contacts
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Localization
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.ChartBounds
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Response
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.ContactProof
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.CrashScene
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.MomentBounds
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Caps
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.ClipBounds
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Amplitude
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.GaussianBounds

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PotentialRange
variable {d : ℕ} {s l u : ℝ}

theorem vanishing_of_contact {χ : Window d} {P : ℕ → Scene d s l u}
    {lo c b M : ℝ} (hd : 2 ≤ d) (hsd : s < (d:ℝ)) (hc : 0 < c) (hb : 0 < b)
    (hl : 0 < lo) (hM : 0 < M) (hlow : ∀ᶠ n in atTop, lo ≤ (P n).lam)
    (happrox : FrApprox P χ c b M) (hdec : Decay s χ) (hloc : Localization s χ)
    (hm : MassBounds P) (hcr : Crash P) (hct : MeanContact d s l u) : FrVanishing P M := by
  let θ := (1:ℝ)/(2*4^(2*d))
  have hθ : 0 < θ := by unfold θ; positivity
  let a := b*lo/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,R₀,hC,hR₀,hstep⟩ :=
    LocalEstimate.step hd hsd hc hb hl hM hθ hlow happrox hdec hloc
  obtain ⟨D, _, hbound⟩ := uniform_contact hd hm hM (uniform_env_int hd)
  let I (R : ℝ) (n : ℕ) := ∫ z in frBall d R, (P n).clip M z
  have hI (R : ℝ) (n : ℕ) : 0 ≤ I R n :=
    integral_nonneg (LocalEstimate.clip_bounds (P n) hM).2.1
  let E := fun n j T => frEnergy χ s a ((P n).clip M) j T
  let V := fun n j T => C * (P n).err M j T
  have ht (R : ℝ) (hR : R₀ ≤ R) : Tendsto (I R) atTop (𝓝 0) := by
    have hr := hR₀.trans hR
    refine scale_contact_iteration (p := 2*d) (I R) E V (B := C*D) ha hr
      (hI R) ?_ ?_ ?_ ?_ ?_
    · intro n j
      obtain ⟨_,h⟩ := fr_energy_bounds hd χ hdec hloc ha hM j
      obtain ⟨hf,hf0,hfM⟩ := LocalEstimate.clip_bounds (P n) hM
      exact (h _ hf hf0 hfM R hr).1
    · intro j
      obtain ⟨G,h⟩ := fr_energy_bounds hd χ hdec hloc ha hM j
      refine ⟨G, fun n T hT => ?_⟩
      obtain ⟨hf,hf0,hfM⟩ := LocalEstimate.clip_bounds (P n) hM
      exact (h _ hf hf0 hfM T (hr.trans hT)).2
    · intro n j T hT
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_left (hbound n j T (hr.trans hT)) hC.le
    · exact fun j T hT => hstep j T (hR.trans hT)
    · intro T hT
      obtain ⟨B,hB⟩ := hct M hM P hcr (2*T) (by linarith only [hT,hr])
      refine ⟨C*B, fun J => ?_⟩
      filter_upwards [hB J] with n hn
      unfold V
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hn hC.le
  intro R _
  let T := max R₀ R
  refine squeeze_zero (hI R) ?_ (ht T (le_max_left _ _))
  intro n
  obtain ⟨hf,hf0,hfM⟩ := LocalEstimate.clip_bounds (P n) hM
  have hint : IntegrableOn ((P n).clip M) (frBall d T) :=
    IntegrableOn.of_bound measure_closedBall_lt_top hf.aestronglyMeasurable M
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z)]; exact hfM z)
  exact setIntegral_mono_set hint (ae_of_all _ hf0)
    (Eventually.of_forall fun _ hz => Metric.closedBall_subset_closedBall (le_max_right _ _) hz)

private theorem density_weaken {N : ℕ} {P : Fin N → Point d} {l' u' r : ℝ} (hl : l ≤ l')
    (hu : u' ≤ u) (hr : 0 ≤ r) (h : densityAt P l' u' r) : densityAt P l u r := by
  intro z hz
  have ht : 0 ≤ (N:ℝ)*r^d := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right hl ht).trans (h z hz).1,
    (h z hz).2.trans (mul_le_mul_of_nonneg_right hu ht)⟩

theorem recovery_general {d : ℕ} {s : ℝ} (hd : 2 ≤ d) (hs : -2 < s)
    (hsd : s < (d:ℝ)) : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ Recovery d s l u := by
  obtain ⟨χ⟩ := window_nonempty hd
  have hdec := decay_general hd hs hsd χ
  have hloc := χ.localization hd hs hsd
  have hresponse := response_general hd hs hsd χ hdec
  obtain ⟨c,b,hc,hb,happ⟩ := compact_steps hd hs hsd χ hdec hresponse
  obtain ⟨lo,hi,hlo,hhi,N₀,hlam⟩ := amplitude_bounds hsd
  obtain ⟨l₀,u₀,hl₀,hu₀,hmac⟩ := large_scale_density hd hs hsd
  obtain ⟨l₁,u₁,hl₁,hu₁,hsp⟩ := spatial_general hd hs hsd χ hdec c b lo hi hc hb hlo hhi
  let l := min l₀ l₁
  let u := max u₀ u₁
  have hl : 0 < l := lt_min hl₀ hl₁
  have hu : 0 < u := hu₀.trans_le (le_max_left _ _)
  refine ⟨l,u,hl,hu,?_⟩
  by_contra hf
  have hmacro : ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ N : ℕ, 2 ≤ N → T < (N:ℝ) →
      ∀ x : Fin N → Point d, best s x → ∀ r : ℝ, δ ≤ r → r ≤ 2 → densityAt x l u r := by
    intro δ hδ
    obtain ⟨T,hT⟩ := hmac δ hδ
    refine ⟨T, ?_⟩
    intro n hn nh x hx r hr hr'
    exact density_weaken (min_le_left _ _) (le_max_left _ _) (hδ.le.trans hr)
      (hT n hn nh x hx r hr hr')
  obtain ⟨P,hcr,hbad⟩ := crash_of_not_recovery hd hl hu hmacro hf
  have hlams : ∀ᶠ n in atTop, lo ≤ (P n).lam ∧ (P n).lam ≤ hi := by
    filter_upwards [hcr.2.eventually (eventually_ge_atTop (N₀:ℝ))] with n hn
    have hk : (P n).K ≤ ((P n).N:ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (P n).hc.1.le (P n).hh)
    have hn' : N₀ ≤ (P n).N := by exact_mod_cast (hn.trans hk)
    exact hlam _ hn' _ _ _ _ (P n).hb (P n).hc.1 (P n).ho (P n).ha
  have hhi' : ∃ v : ℝ, ∀ᶠ n in atTop, |(P n).lam| ≤ v := by
    refine ⟨hi, ?_⟩
    filter_upwards [hlams] with n hn
    rw [abs_of_nonneg (hlo.le.trans hn.1)]
    exact hn.2
  have hm := mass_bounds P hu hsd
  have transport := cap_transport hd hs hsd hl hu
  obtain ⟨M,hM,hclip⟩ := clip_limit hd hs hsd hl hu transport
  obtain ⟨hint,htend⟩ := hclip P hcr
  obtain ⟨happrox,hdone⟩ := happ P M hM hcr hhi' hint htend
  have hcontact := mean_contact hd hs hsd hl hu transport
  have hv := vanishing_of_contact hd hsd hc hb hlo hM (hlams.mono fun _ h => h.1)
    happrox hdec hloc hm hcr hcontact
  obtain ⟨n,hn⟩ := (hsp l u hl hu P hcr hm (hdone hv) hlams).exists
  obtain ⟨r,hr,hr',hviol⟩ := hbad n
  have hr0 : 0 < r := (half_pos (P n).hc.1).trans hr
  have hK : 0 ≤ ((P n).N:ℝ)*r^d := by positivity
  exact hviol ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hK).trans (hn r hr hr').1,
    (hn r hr hr').2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hK)⟩

end PotentialRange
end
