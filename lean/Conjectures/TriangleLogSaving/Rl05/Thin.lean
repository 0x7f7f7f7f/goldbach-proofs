import Conjectures.TriangleLogSaving.Rl05.ThinGrid

/- The pointwise small-ball estimate uses the full reserve in Am15.Z16Fund.
   At a non-real zero its conjugate supplies a second small factor. -/
noncomputable section
namespace Twist.RL
open Osc Many MeasureTheory Finset
open PrimeRows (X)
open scoped Classical ComplexConjugate
variable {K : ℕ} {S : Many.Spec K} {b : Base} {j : ℤ} {z : ℂ} {x : X K}

lemma Pointwise.ratio_bound (hs : Pointwise S b j) :
    1 ≤ b.w 1210000 * S.ratio j := by
  have hp := mul_pos (mul_pos (Real.sqrt_pos.mpr S.g.logpos) hs.pos) (Many.step_pos' S.g.Q)
  have he := b.mul_le (b.mul_le hs.ready.sqrt.le ((S.amp_le j).trans hs.ready.cap)
    hs.pos.le (k := 1200001) le_rfl) hs.ready.period (Nat.cast_nonneg _) (k := 1200002) le_rfl
  have hh : 1 ≤ 2*S.g.scale := by nlinarith [S.g.scale_min,S.g.scale_pos]
  rw [Many.Spec.ratio,Many.Spec.alpha,mul_assoc,← mul_inv,← div_eq_mul_inv,div_div,
    ← mul_div_assoc,le_div_iff₀ hp,one_mul]
  apply he.trans
  apply (le_mul_of_one_le_right (b.nn 1200002) hh).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (b.mul_le le_rfl b.w2 zero_le_two (by decide)) S.g.scale_pos.le

lemma bright_small (hs : Pointwise S b j) (hz : ‖tuned S j x z‖ ≤ b.w (-5789900)) :
    ‖S.bright x z‖ ≤ b.w (-4499900) := by
  have he : S.ratio j * ‖S.bright x z‖ ≤ b.w (-5789900) := by
    rw [tuned,← S.cancel,← S.scale_up,norm_mul,Complex.norm_real] at hz
    exact (mul_le_mul_of_nonneg_right (Real.le_norm_self _) (norm_nonneg _)).trans hz
  apply (le_mul_of_one_le_left (norm_nonneg _) hs.ratio_bound).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (b.nn _)).trans ((b.prod _ _).trans_le (b.le (by decide)))

lemma upper_mesh (h : Many.Bench S b j) :
    ((Many.upper S.g.Q K).card:ℝ)⁻¹ ≤ b.w (-6000000) := by
  have hn : 8*(Many.step S.g.Q:ℝ) ≤ b.w 2 := b.mul_le
    (h.fund.num (by norm_num)) h.armed.period (by positivity) le_rfl
  have hu : (K:ℝ) ≤ 8*(Many.step S.g.Q:ℝ)*(Many.upper S.g.Q K).card := by
    exact_mod_cast upper_card h.cell.big
  rw [← b.inv]
  apply (inv_le_inv₀ (Nat.cast_pos.mpr (card_pos.mpr (upper_nz h.cell.big))) (b.p _)).mpr
  apply le_of_mul_le_mul_left _ (b.p 2)
  rw [b.prod]
  exact ((b.le (by decide)).trans h.reserve.large).trans
    (hu.trans (mul_le_mul_of_nonneg_right hn (by positivity)))

lemma mesh_moment (h : Many.Bench S b j) (z : ℂ) :
    Mom (law K) 2 (fun x => nearZero (b.w (-4499900)) (S.bright x z).re)
      (b.w (-2249940)) := by
  let d := b.w (-4499900)
  let p := (frozen S.g.Q K S.d).patches h.cell.big S.G (chart (Real.log K) S.c z)
  have hm : Continuous (fun x => nearZero d (S.bright x z).re) := (nearZero_cont d).comp p.f
  apply Mom.from_mono (by decide) (b.nn _) hm.aestronglyMeasurable (cube_int (hm.pow 2))
  · exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs,sq_abs];exact le_rfl
  rw [b.pow]
  exact (Many.probability p (b.p _)).trans (b.add_le
    (b.mul_le (h.fund.num (by norm_num)) le_rfl (b.nn _) (k := -4499899) le_rfl)
    (upper_mesh h) (by decide) (by decide))

private lemma mesh_reject {u t : ℝ} (hu : 1 ≤ 2*u) (hx : ‖u‖ ≤ t) (hh : 2*t < 1) :
    False :=
  (not_le_of_gt ((mul_le_mul_of_nonneg_left
    ((Real.le_norm_self _).trans hx) zero_le_two).trans_lt hh)) hu

lemma mesh_safe (h : Many.Bench S b j) (z : ℂ) :
    Nearly (law K) b (-4499800) (fun x => b.w (-4499900) < ‖S.bright x z‖) := by
  apply (Nearly.moment (mesh_moment h z) (k := -4499800) (j := -2) (by decide)).imply
  intro x hx
  by_contra! he
  have hu := nearZero_high (b.p _) ((Complex.abs_re_le_norm _).trans he)
  have hh : 2*b.w (-2) < 1 := by
    have h₂ : b.w (-2) ≤ 4⁻¹ := by
      rw [← b.inv]
      exact (inv_le_inv₀ (b.p _) (by norm_num)).mpr
        ((h.fund.num (by norm_num)).trans (b.le (by decide)))
    linarith
  exact mesh_reject hu hx hh

def ThinStrip (S : Many.Spec K) (b : Base) (j : ℤ) (x : X K) :=
  ∀ z ∈ roster S j 1 x, z ∈ band (b.w 2900000) → z.im = 0

private lemma mesh_exclude {m : Finset ℕ} {f : ℕ → X K → ℝ} {d : ℝ}
    (hc : (m.card:ℝ) ≤ b.w 2900002)
    (hg : ∀ i ∈ m, Nearly (law K) b (-4499800) (fun x => d < f i x)) :
    Nearly (law K) b (-1599100) (fun x => ¬∃ n ∈ m, f n x ≤ d) := by
  apply (Nearly.all (F := fun i x => d < f i x) hc hg (k := -1599100) (by decide)).imply
  rintro x hx ⟨n,hn,he⟩
  exact (not_le_of_gt (hx n hn)) he

lemma thin (h : Many.Bench S b j) (hs : Pointwise S b j) (R : Ruler b) :
    Nearly (law K) b (-1599000) (ThinStrip S b j) := by
  have hm := mesh_exclude (d := b.w (-4499900))
    (f := fun n x => ‖S.bright x (meshAt j (b.w 2900000) n)‖)
    (mesh_count b) (fun _ _ => mesh_safe h _)
  apply ((rim_safe h hs R).both hm (k := -1599000) (by decide) (by decide)).imply
  rintro x ⟨hr,hg⟩ z hz hb
  obtain ⟨ht,he⟩ := (roster_mem h x (by norm_num)).mp hz
  obtain ⟨n,hn,hc,hd⟩ := mesh_distance hs.rich j ht hb
  by_contra hi
  have hhi := bright_small hs (grid_small h hr hc ht hd he hi)
  apply hg
  exact ⟨n,hn,hhi⟩

end Twist.RL
end
