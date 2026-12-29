import Conjectures.TriangleLogSaving.Zk04.Defs
import Conjectures.Goldbach.ZetaZeroCountExplicit

noncomputable section
open MeasureTheory Filter ZE
open scoped Real Topology
namespace Causal


open Finset Complex
/- The conjugation proof is adapted from allezgavin's ZK01.Repair, based on
   TriangleLogSaving.SZ4.Base, verified proof d9b710262b6794a2e89291401129d57d6ff64ef0. -/
lemma order_conj {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (starRingEnd ℂ ρ) = analyticOrderNatAt riemannZeta ρ := by
  have hana_ne1 : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ riemannZeta z := fun z hz =>
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => differentiableAt_riemannZeta hw)
  have ha : AnalyticAt ℂ riemannZeta ρ := hana_ne1 ρ hρ
  have hρc : starRingEnd ℂ ρ ≠ 1 := fun h => hρ (by simpa using congrArg (starRingEnd ℂ) h)
  have hac : AnalyticAt ℂ riemannZeta (starRingEnd ℂ ρ) := hana_ne1 (starRingEnd ℂ ρ) hρc
  have hcon : IsPreconnected {z : ℂ | z ≠ 1} :=
    ((isConnected_compl_singleton_of_one_lt_rank
      (rank_real_complex ▸ by norm_num : 1 < Module.rank ℝ ℂ) 1).isPreconnected)
  have hntop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρ (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  have hntop_c : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) ≠ ⊤ := by
    intro htop
    have heq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z hz => hana_ne1 z hz) hcon hρc (analyticOrderAt_eq_top.mp htop) (by norm_num : (2 : ℂ) ≠ 1)
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) heq
  set n := analyticOrderNatAt riemannZeta ρ
  obtain ⟨g, hga, hgne, hfg⟩ := ha.analyticOrderAt_ne_top.mp hntop
  let g₁ : ℂ → ℂ := fun w => starRingEnd ℂ (g (starRingEnd ℂ w))
  have hg1a : AnalyticAt ℂ g₁ (starRingEnd ℂ ρ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt, Metric.eventually_nhds_iff_ball] at hga
    obtain ⟨r, hr, hdiff⟩ := hga
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (starRingEnd ℂ ρ) hr) fun w hw => ?_
    have hcw : starRingEnd ℂ w ∈ Metric.ball ρ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.norm_conj]
      simpa [map_sub, Complex.conj_conj] using hw
    have hd := (hdiff (starRingEnd ℂ w) hcw).hasDerivAt
    simpa only [g₁, Function.comp_def, Complex.conj_conj] using hd.conj_conj.differentiableAt
  have hg1ne : g₁ (starRingEnd ℂ ρ) ≠ 0 := by
    dsimp [g₁]
    rw [Complex.conj_conj]
    exact (map_ne_zero _).mpr hgne
  have hfg1 : ∀ᶠ w in 𝓝 (starRingEnd ℂ ρ),
      riemannZeta w = (w - starRingEnd ℂ ρ) ^ n • g₁ w := by
    have ht : Filter.Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ ρ)) (𝓝 ρ) := by
      simpa [Complex.conj_conj] using
        (Complex.continuous_conj.continuousAt (x := starRingEnd ℂ ρ)).tendsto
    filter_upwards [ht.eventually hfg] with w hw
    have hconj := congrArg (starRingEnd ℂ) hw
    rw [← riemannZeta_conj, Complex.conj_conj] at hconj
    rw [hconj]
    simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj, g₁]
    rfl
  exact ((hac.analyticOrderNatAt_eq_iff hntop_c).mpr ⟨g₁, hg1a, hg1ne, hfg1⟩)


private lemma increment (v : ℝ) (hv : 10 ≤ v) :
    (v / (2*π)) * Real.log (v / (2*π*Real.exp 1)) -
      ((v-2)/(2*π))*Real.log ((v-2)/(2*π*Real.exp 1)) ≤
    2*Real.log v + 2 := by
  let c := 2*π*Real.exp 1
  have hv0 : 0 < v := by linarith
  have hw : 0 < v-2 := by linarith
  have hp : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le hp (Real.one_le_exp (by norm_num))
  have hcp : 0 < c := by linarith
  have hl : Real.log (v/c) ≤ Real.log v :=
    Real.log_le_log (by positivity) (div_le_self hv0.le hc)
  have hq : (v-2)*(Real.log (v/c)-Real.log ((v-2)/c)) ≤ 2 := by
    rw [Real.log_div hv0.ne' hcp.ne',Real.log_div hw.ne' hcp.ne',
      sub_sub_sub_cancel_right,← Real.log_div hv0.ne' hw.ne']
    have hi := Real.log_le_sub_one_of_pos (div_pos hv0 hw)
    rw [mul_comm]
    apply (mul_le_mul_of_nonneg_right hi hw.le).trans
    field_simp
    linarith
  have hv' : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  generalize hc' : 2*π*Real.exp 1 = c' at ⊢
  rw [show c' = c from hc'.symm]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*Real.log v+2 by positivity)]

private lemma window (A : Finset ℂ) (v W : ℝ) (hv : 10 ≤ v) (hW : v ≤ W)
    (ha : ∀ a ∈ A, zero a ∧ v-1 ≤ a.im ∧ a.im ≤ v) :
    (∑ a ∈ A, (ord a:ℝ)) ≤ 20*(1+Real.log W) := by
  obtain ⟨X,hX,hx⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (v-2) (by linarith)
  obtain ⟨Y,hY,hy⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit v (by linarith)
  have hd : Disjoint A X := disjoint_left.mpr fun i hi hj =>
    (not_lt_of_ge ((hX i).mp hj).2.2.2.1) (by linarith [(ha i hi).2.1])
  have hs : A ∪ X ⊆ Y := by
    intro a h
    rw [hY]
    rcases mem_union.mp h with g|g
    · obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := ha a g
      exact ⟨h₁,h₂,by linarith,h₅,h₃⟩
    · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (hX a).mp g
      exact ⟨h₁,h₂,h₃,by linarith,h₅⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := fun a => (ord a : ℝ)) hs
    (fun _ _ _ => by positivity)
  rw [sum_union hd] at he
  rw [Nat.cast_sum] at hx hy
  unfold ord at he ⊢
  have h1 := Real.log_le_log (show 0 < v-2 by linarith) (show v-2 ≤ v by linarith)
  have h2 := Real.log_le_log (show 0 < v by linarith) hW
  have h3 := Real.log_nonneg (show 1 ≤ v by linarith)
  linarith [(abs_le.mp hx).1,(abs_le.mp hy).2,increment v hv]

private lemma countPiece {T : ℝ} (hT : 10 ≤ T) (A : Finset (Root T)) (v W : ℝ)
    (hw : 10 ≤ W) (hW : v ≤ W)
    (ha : ∀ a ∈ A, v-1 ≤ |a.val.im| ∧ |a.val.im| ≤ v) :
    (∑ a ∈ A, (ord a.val:ℝ)) ≤ 40*(1+Real.log W) := by
  classical
  have hw' := Real.log_nonneg (show 1 ≤ W by linarith)
  rcases A.eq_empty_or_nonempty with e|⟨a₀,ha₀⟩
  · simp only [e,sum_empty]; positivity
  have hv := hT.trans (a₀.property.2.le.trans (ha a₀ ha₀).2)
  let P := A.filter fun a => 0 ≤ a.val.im
  let N := A.filter fun a => ¬ 0 ≤ a.val.im
  have hp : ∑ a ∈ P, (ord a.val:ℝ) ≤ 20*(1+Real.log W) := by
    rw [← sum_image (f := fun a : ℂ => (ord a:ℝ)) (g := fun s : Root T => s.val)
      Subtype.val_injective.injOn]
    apply window _ v W hv hW
    intro a h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hi⟩ := mem_filter.mp hs
    exact ⟨s.property.1,by simpa [abs_of_nonneg hi] using ha s hs⟩
  have hn : ∑ a ∈ N, (ord a.val:ℝ) ≤ 20*(1+Real.log W) := by
    let g (s : Root T) := starRingEnd ℂ s.val
    have ginj : Function.Injective g := fun _ _ h => Subtype.ext ((starRingEnd ℂ).injective h)
    have he : ∑ a ∈ N, (ord a.val:ℝ) = ∑ s ∈ N.image g, (ord s:ℝ) := by
      rw [sum_image ginj.injOn]
      refine sum_congr rfl fun s _ => ?_
      have h1 : s.val ≠ 1 := by
        intro h
        have := s.property.1.2.1
        simp [h] at this
      simp only [g,ord,order_conj h1]
    rw [he]
    apply window _ v W hv hW
    intro a h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    obtain ⟨hs,hi⟩ := mem_filter.mp hs
    refine ⟨⟨s.property.1.1,s.property.1.2.1,?_⟩,?_⟩
    · simp [g,riemannZeta_conj,s.property.1.2.2]
    · simpa [g,abs_of_neg (not_le.mp hi)] using ha s hs
  rw [← sum_filter_add_sum_filter_not A (fun a => 0 ≤ a.val.im)]
  exact (add_le_add hp hn).trans_eq (by ring)

def bucket {T : ℝ} (y : ℝ) (s : Root T) : ℕ := ⌊abs (|s.val.im| - |y|)⌋₊

lemma countSum {T : ℝ} (hT : 10 ≤ T) (A : Finset (Root T)) (y : ℝ) (n : ℕ)
    (ha : ∀ a ∈ A, bucket y a = n) :
    ∑ a ∈ A, (ord a.val:ℝ) ≤ 80*(1+Real.log (10+|y|+n)) := by
  classical
  let W : ℝ := 10+|y|+n
  have hw : 10 ≤ W := by unfold W; linarith [abs_nonneg y,(Nat.cast_nonneg (α:=ℝ) n)]
  have hq (a : Root T) (h : a ∈ A) :
      (n:ℝ) ≤ abs (|a.val.im| - |y|) ∧ abs (|a.val.im| - |y|) < (n:ℝ)+1 := by
    rw [← ha a h]
    exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  rw [← sum_filter_add_sum_filter_not A (fun a => |y| ≤ |a.val.im|)]
  rw [show 80*(1+Real.log (10+|y|+n)) = 40*(1+Real.log W) + 40*(1+Real.log W) by unfold W;ring]
  apply add_le_add
  · apply countPiece hT _ (|y|+n+1) W hw (by unfold W;linarith)
    intro a h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    have hv := hq a h
    rw [abs_of_nonneg (sub_nonneg.mpr h')] at hv
    constructor <;> linarith
  · apply countPiece hT _ (|y|-n) W hw (by unfold W;linarith [Nat.cast_nonneg (α:=ℝ) n])
    intro a h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    have hv := hq a h
    rw [abs_of_neg (sub_neg.mpr (not_le.mp h'))] at hv
    constructor <;> linarith

end Causal
