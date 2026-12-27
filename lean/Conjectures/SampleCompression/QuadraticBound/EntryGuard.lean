import Conjectures.SampleCompression.QuadraticBound.StoppedCost

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.EntryGuard

open Finset Real SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Prefix SampleCompression.RootEdges SampleCompression.GibbsBudget
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.InitialCost SampleCompression.FinalCost
  SampleCompression.FrozenBudget SampleCompression.StepTails
  SampleCompression.LeafAncestry SampleCompression.ExitCapital SampleCompression.Exceptional
  SampleCompression.StoppedCost

variable {n m k lag : ℕ} {H J : Type*} {t B b C A : ℝ} {g : Base n}
  [Fintype H] {K : Kernel (Mask n) H} {s : State H (Mask n)}
  {q r : Law H} {Y : H → Mask n} {a : Fin n → ℝ} {p : H → ℝ}

structure Ready (s : State H (Mask n)) (g : Base n) (K : Kernel (Mask n) H)
    (r : Law H) (Y : H → Mask n) (p : H → ℝ) (k : ℕ) : Prop where
  positive : ∀ x, 0 < atoms s x
  reference : ∀ x, ref g K g.a x = atoms s x
  kernel : ∀ d h, 0 < (K d).prob h
  optimal : ∀ w, dual s.q r s.μ (read Y) p ≤ dual s.q r s.μ (read Y) w
  gibbs : s.P = Gibbs r s.μ (read Y) p (partition r s.μ (read Y) p)
  budget : g.avg s ≤ k

theorem initializer (hq : ∀ h, 0 < q.prob h) (hr : ∀ h, 0 < r.prob h)
    (ha : ∀ i, 0 < a i ∧ a i < 1) (hs : ∀ i, a i ≤ 51/100) (hv : VC Y k) :
    ∃ (p : H → ℝ) (D : Kernel H (Mask n)) (K : Kernel (Mask n) H),
      Ready (start q ha D) (gibbsBase ha hs hr Y p) K r Y p k := by
  let μ := product a ha
  obtain ⟨p,D,hp,hD,_⟩ := strong_duality hq hr (product_pos ha) (read Y)
  let G := Gibbs r μ (read Y) p (partition r μ (read Y) p)
  have hg : ∀ d h, 0 < G d h :=
    Gibbs_pos hr (product_pos ha) (read Y) p (partition_pos r μ (read Y) p)
  have hm : ∀ d, 0 < mass (G d) := mask_positive hr (product_pos ha) Y p
  let K (d : Mask n) := normalized _ (fun h => (hg d h).le) (hm d)
  refine ⟨p,D,K,?_,?_,?_,hp,hD,joint_budget ha hr hv p hD⟩
  · intro x
    change 0 < joint q.prob D x.1 x.2
    rw [hD]
    exact hg _ _
  · intro x
    change reference (gMask r μ Y p) K a a x.1 x.2 = joint q.prob D x.1 x.2
    rw [reference_start (mask_positive hr (product_pos ha) Y p),hD]
    exact mass_mul_normLaw (fun h => (hg x.1 h).le) x.2
  · exact fun d h => div_pos (hg d h) (hm d)

lemma tail_exponential (ht : 0 < t) (hn : m * growth n b B t ≤ t / 4) :
    Exceptional.tail n m b B t ≤ 2 * exp (-(t/4)) := by
  have hl := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at hl
  have hlog : 1/2 ≤ log 2 := by linarith
  unfold Exceptional.tail
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [hn,mul_le_mul_of_nonneg_left hlog ht.le])) (by norm_num)

lemma cost_mono (n m k : ℕ) (b B C : ℝ) {u v : ℝ} (he : u ≤ v) :
    costBound n m k b B C u ≤ costBound n m k b B C v := by
  unfold costBound
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (2*B))]

variable [Fintype J] [DecidableEq J] {T : Segment g J H C m s}

namespace Ready

theorem exits (h : Ready s g K r Y p k) (hT : Run K b B (first g H) T)
    (hb : 0 < b) (ht : Params (12*B) t) :
    endPaid K (first g H) T ≤ Exceptional.tail n m b B t ∧
    ∀ δ : ℝ, 0 < δ → flag K δ (first g H) T ≤ Exceptional.tail n m b B t / δ :=
  ⟨exceptional hT h.positive h.reference hb.le ht,
    fun _ hδ => probability hT h.positive h.reference hb.le ht hδ⟩

theorem potential (h : Ready s g K r Y p k) (hT : Run K b B (first g H) T)
    (hr : ∀ h, 0 < r.prob h) (hC : 0 ≤ C) (hb : 0 < b) (ht : Params (12*B) t) :
    Tree.value r (read Y) s - costBound n m k b B C
      (spent K b (first g H) T + m * Exceptional.tail n m b B t) ≤
      Tree.finish (Tree.value r (read Y)) T.tree := by
  have he := T.potential hC hr Y p h.optimal h.gibbs h.budget
  have hc := total_loss T hb.le (by linarith only [ht.Mpos] : 0 < B) (run_safe hT)
  have hw := accumulated hT h.positive h.reference hb ht
  unfold costBound
  linarith only [he,hc,mul_le_mul_of_nonneg_left hw (sq_nonneg (2*B))]

theorem capped (h : Ready s g K r Y p k) (hT : Run K b B (first g H) T)
    (hr : ∀ h, 0 < r.prob h) (hC : 0 ≤ C) (hb : 0 < b) (ht : Params (12*B) t)
    (hc : Caps K A b (first g H) T lag) (ha : 0 ≤ A) :
    Tree.value r (read Y) s - costBound n m k b B C
      (m * (A/b + Exceptional.tail n m b B t) + lag) ≤
      Tree.finish (Tree.value r (read Y)) T.tree := by
  refine le_trans ?_ (h.potential hT hr hC hb ht)
  exact sub_le_sub le_rfl (cost_mono _ _ _ _ _ _ (by linarith only [spent_bound hc ha hb]))

end Ready

theorem one_segment (J : Type*) [Fintype J] [DecidableEq J]
    (hr : ∀ h, 0 < r.prob h) (hv : VC Y k)
    {v : ℝ} (hp : 0 < v) (hl : v < 1) (hs : v ≤ 51/100) :
    let ha : ∀ i, 0 < scalar n v i ∧ scalar n v i < 1 := fun _ => ⟨hp,hl⟩
    ∃ (p : H → ℝ) (D : Kernel H (Mask n)) (K : Kernel (Mask n) H),
    Ready (start r ha D) (gibbsBase ha (fun _ => hs) hr Y p) K r Y p k ∧
    ∀ (m lag : ℕ) (C b B A t : ℝ)
      (T : Segment (gibbsBase ha (fun _ => hs) hr Y p) J H C m (start r ha D)),
      0 ≤ C → 0 < b → Params (12*B) t → 0 ≤ A →
      Run K b B (first (gibbsBase ha (fun _ => hs) hr Y p) H) T →
      Caps K A b (first (gibbsBase ha (fun _ => hs) hr Y p) H) T lag →
      (∀ δ : ℝ, 0 < δ → flag K δ (first (gibbsBase ha (fun _ => hs) hr Y p) H) T ≤
        Exceptional.tail n m b B t / δ) ∧
      ∀ U : State H (Mask n) → Mask n,
      entropy (push r.prob Y) - 2 * (k:ℝ) * log (1/v) -
        costBound n m k b B C (m * (A/b + Exceptional.tail n m b B t) + lag) ≤
          Tree.finish (recovered Y U) T.tree := by
  intro ha
  obtain ⟨p,D,K,h⟩ := initializer hr hr ha (fun _ => hs) hv
  refine ⟨p,D,K,h,?_⟩
  intro m lag C b B A t T hC hb ht hA hT hc
  refine ⟨(h.exits hT hb ht).2,fun U => ?_⟩
  refine le_trans ?_ (finish_upper hr Y U T hr ⟨_,ha,rfl⟩)
  refine le_trans ?_ (h.capped hT hr hC hb ht hc hA)
  exact sub_le_sub (initial_cost hr hv hp hl) le_rfl

end SampleCompression.EntryGuard
