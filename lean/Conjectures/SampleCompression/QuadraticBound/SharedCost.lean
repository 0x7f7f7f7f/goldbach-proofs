import Conjectures.SampleCompression.QuadraticBound.SharedSegment

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.SharedCost

open Finset Real SampleCompression.Potential SampleCompression.Prefix
  SampleCompression.Drift SampleCompression.LeafMove SampleCompression.SegmentBudget
  SampleCompression.InitialCost SampleCompression.FinalCost SampleCompression.GibbsBudget
  SampleCompression.FrozenBudget SampleCompression.StepTails SampleCompression.RootEdges
  SampleCompression.LeafAncestry SampleCompression.ExitCapital SampleCompression.Exceptional
  SampleCompression.StoppedCost SampleCompression.EntryGuard SampleCompression.SharedSegment
  SampleCompression.SharedSegment.Walk
open scoped Classical

variable {n m k lag : ℕ} {I J : Type*} {H : I → Type*} [∀ c, Fintype (H c)]
  {g : I → Base n} {C b B t A : ℝ} {s : States n H} [Fintype I]
  [Fintype J] [DecidableEq J] {K : Kernels n H} {P : Fronts n H} {T : Walk g J H C m s}

def avg (w : Law I) (f : I → ℝ) := ∑ c, w.prob c * f c

def bill (K : Kernels n H) (w : Law I) (b : ℝ) (P : Fronts n H) (T : Walk g J H C m s) :=
  avg w (fun c => spent (K c) b (P c) (T.project c))

def exits (K : Kernels n H) (w : Law I) (P : Fronts n H) (T : Walk g J H C m s) :=
  avg w (fun c => endPaid (K c) (P c) (T.project c))

def marked (w : Law I) (P : Fronts n H) (s : States n H) :=
  avg w (fun c => paidMass (s c) (P c))

def Limits (K : Kernels n H) (w : Law I) (A b : ℝ) :
    {m : ℕ} → {s : States n H} → Fronts n H → Walk g J H C m s → ℕ → Prop
  | _, _, _, .stop, _ => True
  | _, _, P, .node F a e, lag =>
    ∃ j : ℕ,
      (((∀ c, classified (F c) (P c) b) ∧ avg w (fun c => transcript (F c)) ≤ A ∧ j ≤ lag) ∨
        ((∀ c x, ¬live (F c) x) ∧ j+1 ≤ lag)) ∧
      ∀ i, Limits K w A b (after K P F i true) (a i) j ∧
           Limits K w A b (after K P F i false) (e i) j

def hit (K : Kernels n H) (w : Law I) (α : Law (Fin n)) (δ : ℝ) :
    {m : ℕ} → {s : States n H} → Fronts n H → Walk g J H C m s → ℝ
  | _, s, P, .stop => if δ ≤ marked w P s then 1 else 0
  | _, s, P, .node F a e =>
    if δ ≤ marked w P s then 1 else ∑ i, α.prob i *
      ((hit K w α δ (after K P F i true) (a i) + hit K w α δ (after K P F i false) (e i))/2)

variable {w : Law I} {α : Law (Fin n)}
  {F : Frames g J C s} {a : ∀ i, Walk g J H C m (next F i true)}
  {e : ∀ i, Walk g J H C m (next F i false)}

lemma avg_const (w : Law I) (z : ℝ) : avg w (fun _ => z) = z := by
  rw [avg,← sum_mul,w.total,one_mul]

lemma avg_bound {f : I → ℝ} {z : ℝ} (w : Law I) (h : ∀ c, f c ≤ z) : avg w f ≤ z :=
  (sum_le_sum (s := univ) fun c _ => mul_le_mul_of_nonneg_left (h c) (w.nonneg c)).trans_eq
    (avg_const w z)

lemma bill_node (hun : ∀ i, α.prob i = (n:ℝ)⁻¹) :
    bill K w b P (.node F a e) = avg w (fun c => fee (F c) (P c) b) +
      ∑ i, α.prob i * ((bill K w b (after K P F i true) (a i) +
        bill K w b (after K P F i false) (e i))/2) := by
  simp only [bill,avg,project,spent,mul_add,sum_add_distrib]
  apply congrArg (fun x => (∑ c, w.prob c * fee (F c) (P c) b) + x)
  simp only [mul_sum,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
  rw [hun,(F c).uniform]
  unfold after
  ring!

lemma exits_node (hun : ∀ i, α.prob i = (n:ℝ)⁻¹) :
    exits K w P (.node F a e) =
      ∑ i, α.prob i * ((exits K w (after K P F i true) (a i) +
        exits K w (after K P F i false) (e i))/2) := by
  simp only [exits,avg,project,endPaid,← sum_add_distrib,div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
  rw [hun,(F c).uniform]
  unfold after
  ring!

theorem bill_bound (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (hl : Limits K w A b P T lag) (ha : 0 ≤ A) (hb : 0 < b) :
    bill K w b P T ≤ m * (A/b) + lag := by
  induction T generalizing P lag with
  | stop =>
    simp only [bill,avg,project,spent,mul_zero,sum_const_zero]
    positivity
  | @node m s F a e hpa hpe =>
    rw [Limits] at hl
    obtain ⟨j,hj,hnext⟩ := hl
    have hf : avg w (fun c => fee (F c) (P c) b) + j ≤ A/b + lag := by
      rcases hj with ⟨hc,he,hj⟩ | ⟨_,hj⟩
      · refine add_le_add ?_ (Nat.cast_le.mpr hj)
        refine le_trans ?_ (div_le_div_of_nonneg_right he hb.le)
        simp only [avg,div_eq_mul_inv,sum_mul]
        refine sum_le_sum fun c _ => ?_
        rw [mul_assoc,fee,ite_eq_left (hc c)]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (w.nonneg c)
      · have hc : avg w (fun c => fee (F c) (P c) b) ≤ 1 := by
          refine avg_bound w fun c => ?_
          unfold fee
          split
          · exact min_le_left _ _
          · exact le_rfl
        have he : (j:ℝ)+1 ≤ lag := by exact_mod_cast hj
        linarith only [he,hc,div_nonneg ha hb.le]
    rw [bill_node hun]
    refine le_trans (b := avg w (fun c => fee (F c) (P c) b) + (m * (A/b) + j)) ?_ ?_
    · refine add_le_add_right ?_ _
      conv_rhs => rw [← avg_const α (m * (A/b) + j)]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (α.nonneg i)
      linarith only [hpa i (hnext i).1,hpe i (hnext i).2]
    · rw [Nat.cast_add,Nat.cast_one]
      linarith only [hf]

lemma marked_le : marked w P s ≤ exits K w P T :=
  sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (paid_le_end _ _ _) (w.nonneg c)

theorem hit_le (hun : ∀ i, α.prob i = (n:ℝ)⁻¹) (δ : ℝ) :
    δ * hit K w α δ P T ≤ exits K w P T := by
  induction T generalizing P with
  | @stop m s =>
    rw [hit]
    split
    · next h => rw [mul_one]; exact h.trans marked_le
    · rw [mul_zero]
      exact le_trans (sum_nonneg fun c _ => mul_nonneg (w.nonneg c) (paid_nonneg (s c) (P c)))
        marked_le
  | node F a e ha he =>
    rw [hit]
    split
    · next h => rw [mul_one]; exact h.trans marked_le
    · rw [exits_node hun,mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm δ]
      refine mul_le_mul_of_nonneg_left ?_ (α.nonneg i)
      linarith only [ha i (P := after K P F i true),he i (P := after K P F i false)]

variable {r : ∀ c, Law (H c)} {Y : ∀ c, H c → Mask n} {p : ∀ c, H c → ℝ}

def value (w : Law I) (r : ∀ c, Law (H c)) (Y : ∀ c, H c → Mask n) (s : States n H) :=
  avg w (fun c => Tree.value (r c) (read (Y c)) (s c))

lemma average_cost (w : Law I) (u : I → ℝ) (x : ℝ) :
    avg w (fun c => costBound n m k b B C (u c + x)) =
      costBound n m k b B C (avg w u + x) := by
  have he (c : I) : costBound n m k b B C (u c + x) =
      costBound n m k b B C x + 8*(2*B)^2 * u c := by unfold costBound; ring
  simp only [avg,he,mul_add,sum_add_distrib,mul_left_comm _ (8*(2*B)^2)]
  rw [← sum_mul,w.total,one_mul,← mul_sum]
  unfold costBound
  ring

theorem flag_bound (w : Law I) (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (h : ∀ c, Ready (s c) (g c) (K c) (r c) (Y c) (p c) k)
    (hT : T.Runs K b B (beginAt g H)) (hb : 0 < b) (ht : Params (12*B) t)
    {δ : ℝ} (hδ : 0 < δ) :
    hit K w α δ (beginAt g H) T ≤ Exceptional.tail n m b B t / δ := by
  rw [le_div_iff₀ hδ,mul_comm]
  refine (hit_le hun δ).trans ?_
  exact avg_bound w fun c => ((h c).exits (hT c) hb ht).1

theorem joint_cost (hun : ∀ i, α.prob i = (n:ℝ)⁻¹)
    (h : ∀ c, Ready (s c) (g c) (K c) (r c) (Y c) (p c) k)
    (hr : ∀ c h, 0 < (r c).prob h)
    (hT : T.Runs K b B (beginAt g H)) (hb : 0 < b) (ht : Params (12*B) t)
    (hc : 0 ≤ C) (hl : Limits K w A b (beginAt g H) T lag) (ha : 0 ≤ A) :
    value w r Y s - costBound n m k b B C (m * (A/b + Exceptional.tail n m b B t) + lag) ≤
      T.finish α (value w r Y) := by
  let u (c : I) := spent (K c) b (first (g c) (H c)) (T.project c)
  have hu : avg w u ≤ m * (A/b) + lag := bill_bound hun hl ha hb
  have hsp : avg w u + m * Exceptional.tail n m b B t ≤
      m * (A/b + Exceptional.tail n m b B t) + lag := by linarith only [hu]
  refine le_trans (sub_le_sub le_rfl (cost_mono _ _ _ _ _ _ hsp)) ?_
  rw [← average_cost]
  unfold value avg
  rw [← sum_sub_distrib,finish_sum α (fun c x => w.prob c * Tree.value (r c) (read (Y c)) (x c))]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_sub,finish_scale,finish_cell α hun c (Tree.value (r c) (read (Y c)))]
  exact mul_le_mul_of_nonneg_left ((h c).potential (hT c) (hr c) hc hb ht) (w.nonneg c)

end SampleCompression.SharedCost
