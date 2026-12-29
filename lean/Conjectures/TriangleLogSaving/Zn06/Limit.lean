import Conjectures.TriangleLogSaving.Zn06.Ceiling
import Conjectures.TriangleLogSaving.Zk04.Lower

/- The limiting constant is the lower envelope of the compact trial rates.
   ZK04 supplies coarse existence and strict positivity. -/
noncomputable section
open Filter Set
open scoped Topology
namespace OneSide

private lemma perturb {f : ℝ → ℝ} {b : ℝ} (hc : ContinuousAt f 0) (hb : f 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ f δ < b := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds hb))
  let δ := min (1/8) (r/2)
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hp,min_le_left _ _,he ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos hp]
  exact (min_le_right _ _).trans_lt (by linarith)

private lemma cheaper {r b : ℝ} (h : r < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ rise δ r + δ < b := by
  apply perturb (f := fun d => rise d r + d)
  · unfold rise
    fun_prop (disch := norm_num)
  simpa [rise] using h

private lemma compact_floor :
    ∃ κ : ℝ, 0 < κ ∧ IsGLB rates κ := by
  obtain ⟨C,hC,h⟩ := Causal.upper
  obtain ⟨T,hT,hl⟩ := (h.and (rate_lower (by norm_num : (0:ℝ) < 1/8) (by norm_num) hC)).exists
  obtain ⟨v,hv,hb⟩ := hT
  have hne : rates.Nonempty := ⟨_,hl v hv hb⟩
  obtain ⟨c,hc,hf⟩ := Causal.lower
  have hc' : c ∈ lowerBounds rates := by
    intro r hr
    by_contra! hlt
    obtain ⟨δ,hd,hd',he⟩ := cheaper hlt
    obtain ⟨S,hs,ht,hu⟩ := ((eventually_gt_atTop (1:ℝ)).and
      (hf.and (rate_upper hr hd hd'))).exists
    obtain ⟨y,hy,hb'⟩ := hu
    have hh : c ≤ ratio S y := (le_div_iff₀ (Real.log_pos hs)).mpr (ht _ hy)
    exact (not_lt_of_ge (hh.trans hb')) he
  have hk := isGLB_csInf hne (show BddBelow rates from ⟨c,hc'⟩)
  exact ⟨_,hc.trans_le (hk.2 hc'),hk⟩

private lemma above {κ ε : ℝ} (hk : IsGLB rates κ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∃ v ∈ Causal.values T, ratio T v ≤ κ+ε := by
  obtain ⟨r,hr,_,hr'⟩ := hk.exists_between (lt_add_of_pos_right κ he)
  obtain ⟨δ,hd,hd',hδ⟩ := cheaper hr'
  filter_upwards [rate_upper hr hd hd'] with T ht
  obtain ⟨v,hv,hl⟩ := ht
  exact ⟨v,hv,hl.trans hδ.le⟩

private lemma below {κ ε : ℝ} (hk : IsGLB rates κ) (hp : 0 < κ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ v ∈ Causal.values T, κ-ε ≤ ratio T v := by
  obtain ⟨δ,hd,hd',hδ⟩ := perturb (f := fun d => down d * (κ-ε/2)) (b := κ)
    (by unfold down; fun_prop (disch := norm_num)) (by simp [down]; linarith)
  have hh : 0 < down δ := by
    unfold down
    have h₁ : 0 < 1-δ := by linarith
    positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2/ε)),rate_lower hd (by linarith) hp] with T ht hl hv v hv'
  have hlog := Real.log_pos ht
  rcases le_total (T*v) (κ*Real.log T) with h|h
  · have hb := hk.1 (hv v hv' h)
    have hh' : κ-ε/2 < ratio T v + 1/Real.log T :=
      lt_of_mul_lt_mul_left (hδ.trans_le hb) hh.le
    have hv'' : 1/Real.log T ≤ ε/2 := by
      rw [div_le_iff₀ hlog]
      linarith [(div_le_iff₀ he).mp hl]
    linarith
  exact le_trans (sub_le_self _ he.le) ((le_div_iff₀ hlog).mpr h)

theorem conclusion :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      (Causal.values T).Nonempty ∧ ∃ d : ℝ, IsGLB (Causal.values T) d ∧
        |T*d/Real.log T - κ| ≤ ε := by
  obtain ⟨κ,hp,hk⟩ := compact_floor
  refine ⟨κ,hp,fun ε he => ?_⟩
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((above hk he).and (below hk hp he))
  refine ⟨max 2 R,le_max_left _ _,fun T ht => ?_⟩
  obtain ⟨⟨v,hv,hv'⟩,hl⟩ := hR T ((le_max_right _ _).trans ht)
  have ht' : 1 < T := by linarith [le_max_left 2 R]
  have ht₀ : 0 < T := by linarith
  have hlog := Real.log_pos ht'
  have hn : (Causal.values T).Nonempty := ⟨v,hv⟩
  have hb : (κ-ε)*Real.log T/T ∈ lowerBounds (Causal.values T) := by
    intro w hw
    rw [div_le_iff₀ ht₀,mul_comm w]
    exact (le_div_iff₀ hlog).mp (hl _ hw)
  have hg := isGLB_csInf hn ⟨_,hb⟩
  refine ⟨hn,_,hg,abs_le.mpr ⟨?_,?_⟩⟩
  · have hl' : κ-ε ≤ T*sInf (Causal.values T)/Real.log T := by
      rw [le_div_iff₀ hlog,mul_comm T]
      exact (div_le_iff₀ ht₀).mp (hg.2 hb)
    linarith
  · have hh : T*sInf (Causal.values T)/Real.log T ≤ κ+ε :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hg.1 hv) ht₀.le) hlog.le).trans hv'
    linarith

end OneSide
