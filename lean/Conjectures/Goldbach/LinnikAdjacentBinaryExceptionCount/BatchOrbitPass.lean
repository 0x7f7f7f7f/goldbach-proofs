import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitBlocks
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkBeamShift

section FileOrbitPass

/-! Transfer the separated row estimate to the full sum over both moduli. -/
namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}
variable {u : Rig} {Y j : ℝ} {o : Bool} {F : Duo → Spread}
variable {g : Rule} {i : TripleKey} {B ε : ℝ} {z : ℂ} {D : ℕ} {N : Node} {v : Rack} {f : Signal}

structure Pass (u : Rig) (X A B : ℝ) (k : ℕ) : Prop where
  size : A+B+200 ≤ u.W
  order : u.k ≤ k
  initial : ∃ m C, m ≤ k ∧ (m:ℝ) ≤ X ∧ Fee C ∧ CenterFee m C ∧
    rowLoss m A ≤ X ∧ C (A+B+200) ≤ X ∧ ((u.W/2)⁻¹)^m ≤ 1/X^(1800:ℕ)

def lead (t : Stage) (q : Duo) : ℂ := ((t.B*t.T₁/(q.1*t.s):ℝ):ℂ)

def Reduced (t : Stage) (u : Rig) (g : Rule) (i : TripleKey) (X : ℝ) : Prop :=
  ∀ q ∈ t.pairs, ApproxFold (t.rear g i q)
    (t.lead q • t.beamSum g i q u.W) t.s 200 (1/X^(1700:ℕ))

/-- The row truncation leaves a uniform error at most X to the power minus 1700. -/
lemma Lines.reduce (l : Lines t u g i X A ρ Z Y B ε k) (h : Pass u X A B k) :
    t.Reduced u g i X := by
  intro q hq
  obtain ⟨m,C,hm,hm',hc,hf,h₁,h₂,h₃⟩ := h.initial
  have hb := l.hg.cost
  have ha := l.ha
  have hx := l.r.large_one
  have hh : B ≤ X := l.hb.trans l.r.slow
  have hs := rear_approx l.ht l.hw hq l.hg l.hi hm l.r.early l.hz
    (by linarith : A ≤ A+B+200) (by linarith) (by linarith) hc hf l.ha hm'
  apply hs.up
  have h₄ : B * rowLoss m A + C (A+B+200) ≤ 2*X^2 := by
    have h₅ := (fee_rowLoss m).one ha
    have h₆ := mul_le_mul hh h₁ (by linarith) (by linarith)
    rw [two_mul, sq]
    exact add_le_add h₆ (h₂.trans (le_mul_of_one_le_left (zero_le_one.trans hx) hx))
  have h₇ := l.r.early
  apply le_trans (b := 512*X^4*(2*X^2)*(1/X^(1800:ℕ)))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left h₄ (by positivity)) h₃
      (by positivity) (by positivity)
  rw [show 512*X^4*(2*X^2)*(1/X^(1800:ℕ)) = 1024*X^6/X^(1800:ℕ) by ring]
  have h₈ : 1024 ≤ X^94 :=
    (show (1024:ℝ) ≤ 1000^2 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) l.r.large 2).trans (pow_le_pow_right₀ hx (by decide)))
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₈
    (by positivity : 0 ≤ X^6)) (by positivity)).trans
  rw [← pow_add,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]

lemma Lines.lead (l : Lines t u g i X A ρ Z Y B ε k) (hq : q ∈ t.pairs) (hz : ‖z‖ ≤ 1) :
    ‖z*t.lead q‖ ≤ t.factor := by
  have hp := l.ht.sp
  have hb := l.ht.bp
  have ht : 0 < t.T₁ := div_pos l.ht.jp l.ht.left_pos
  have h₁ := ((l.ht.pair _ hq).front_size l.ht).2
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hz).trans
  rw [Stage.lead,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ = (t.B/t.s)*(t.T₁/(q.1:ℝ)) := by ring
    _ ≤ (t.B/t.s)*(1/t.H) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by unfold factor;ring

lemma layer_error {S : ℕ} {f g v : Signal} {r B M H : ℝ}
    (hh : ApproxFold g v r B M) (hf : Seed f) (hs : Squarefree S)
    (hb : ∀ e, SupportAt e r B M → Narrow e → |form (component 1 S) f e| ≤ H) :
    |form (component 1 S) f g| ≤ H + |form (component 1 S) f v| := by
  obtain ⟨e,he,hn,heq⟩ := hh.realize
  have hv := hh.right.add (he.seed hn)
  obtain ⟨φ,hφ,hf'⟩ := realized_natural hs hf
  have hu : form (component 1 S) f g = form (component 1 S) f (v+e) := by
    rw [form_swap hf hh.left,form_swap hf hv,← realized_form hf',← realized_form hf']
    exact form_left hh.left hv hφ (heq S)
  rw [hu,form_add_right hh.right (he.seed hn) hf,add_comm H]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (hb e he hn))


theorem Lines.side (l : Lines t u g i X A ρ Z Y B ε k) (d : t.Reduced u g i X)
    (p : t.Aligned q a b) {ζ : Duo → ℂ} (hz : ‖ζ q‖ ≤ 1) :
    t.side g i ζ q a b ≤ t.allowance Y +
      ∑ J ∈ t.blocks, (t.blockBill u g i Y J 1 q a b + t.blockBill u g i Y J (-1) q a b) := by
  have hx := l.r.large_one
  have h₁ := l.ht.sp
  have h₂ : t.s ≤ X^20 := l.ht.se.2.trans (pow_le_pow_right₀ hx (by decide))
  have h₃ : 1/t.s ≤ X^20 :=
    ((div_le_iff₀ h₁).mpr (by linarith [l.ht.se.1]) : 1/t.s ≤ 4).trans
      ((show 4 ≤ X by linarith [l.r.large]).trans (le_self_pow₀ hx (by decide)))
  have h₄ : 200 ≤ X^20 :=
    (show 200 ≤ X by linarith [l.r.large]).trans (le_self_pow₀ hx (by decide))
  have h₅ := ((d _ p.mem).smul (ζ q)).up (mul_le_of_le_one_left (by positivity) hz)
  have he := layer_error h₅ (l.seed q) (p.square l.ht)
    (fun e hs hn => (head_crude_layer (q := q) l.ht l.r.large l.hg l.hi
      (l.hb.trans l.r.slow) (p.pos l.ht).ne' hs hn h₂ h₃ h₄).trans (l.tiny q p))
  rw [smul_smul] at he
  apply (mul_le_mul_of_nonneg_left he ((rel_ratio (tier q a b)).nn (a*b))).trans
  rw [mul_add]
  have hq := fee_quiet.one l.r.toll
  have hm : 0 ≤ t.mass := sum_nonneg (fun _ _ => norm_nonneg _)
  have hU := l.ht.up
  have hB := l.ht.bp
  exact add_le_add ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    ((rel_ratio (tier q a b)).nn (a*b))).trans (l.overhead p))
    (l.beam_bound p (l.lead p.mem hz))

end Stage

end
end AdjacentPair.Projective

end FileOrbitPass

section FileOrbitForward

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


namespace Stage

open Long

variable {t : Stage} {X A ρ Z : ℝ} {k : ℕ} {q : Duo}
variable {a b c h : ℕ} {W J : ℝ}
variable {u : Rig} {Y j : ℝ} {o : Bool} {F : Duo → Spread}
variable {g : Rule} {i : TripleKey} {B ε : ℝ} {z : ℂ} {D : ℕ} {N : Node} {v : Rack} {f : Signal}

def smallPrice (Y : ℝ) := 4*Y^2*(1+quietFee Y)
def forwardPrice (Y : ℝ) := smallPrice Y + 8*Y*blockPrice Y

lemma fee_smallPrice : Fee smallPrice :=
  ((fee_const (show (1:ℝ) ≤ 4 by norm_num)).mul (fee_id.pow 2)).mul
    ((fee_const le_rfl).add fee_quiet)

lemma fee_forwardPrice : Fee forwardPrice :=
  fee_smallPrice.add (((fee_const (show (1:ℝ) ≤ 8 by norm_num)).mul fee_id).mul fee_blockPrice)

lemma allSides_add (t : Stage) (F G : Duo → ℕ → ℕ → ℝ) :
    t.allSides (fun q a b => F q a b + G q a b) = t.allSides F + t.allSides G := by
  simp only [allSides,sum_add_distrib]

lemma allSides_sum {α : Type*} (t : Stage) (T : Finset α) (F : α → Duo → ℕ → ℕ → ℝ) :
    t.allSides (fun q a b => ∑ i ∈ T, F i q a b) = ∑ i ∈ T, t.allSides (F i) := by
  unfold allSides
  symm
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

lemma Lines.slack (l : Lines t u g i X A ρ Z Y B ε k) :
    t.allSides (fun _ _ _ => t.allowance Y) ≤ smallPrice Y * t.budget ρ := by
  have hp := l.ht.qp
  have hy := l.r.toll
  have he := l.ht.allowance l.r
  have hs := fee_smallPrice.one hy
  apply le_trans (b := ∑ _q ∈ t.pairs, Y*(Y*t.allowance Y))
  · exact sum_le_sum fun _ hq => l.due_outer hq _ he (fun _ _ _ => le_rfl)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right l.ht.pair_count (by positivity : 0 ≤ Y*(Y*t.allowance Y))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (original_budget l.ht)
    (by linarith : 0 ≤ smallPrice Y))
  exact le_of_eq (by unfold allowance smallPrice original;field_simp)

theorem Lines.forward (l : Lines t u g i X A ρ Z Y B ε k) (d : t.Reduced u g i X)
    (ζ : Duo → ℂ) (hz : ∀ q, ‖ζ q‖ ≤ 1) :
    t.forward g i ζ ≤ forwardPrice Y * t.budget ρ := by
  let H := fun (J : ℝ) q a b => t.blockBill u g i Y J 1 q a b +
    t.blockBill u g i Y J (-1) q a b
  have hm : t.allSides (t.side g i ζ) ≤
      t.allSides (fun q a b => t.allowance Y + ∑ J ∈ t.blocks, H J q a b) :=
    l.sides_bound fun q _ _ p => l.side d p (hz q)
  rw [allSides_add,allSides_sum] at hm
  rw [forwardPrice,add_mul]
  apply hm.trans
  refine add_le_add l.slack ?_
  have h₁ := fee_blockPrice.one l.r.toll
  have h₂ := budget_nn l.ht
  apply le_trans (b := ∑ _J ∈ t.blocks, (blockPrice Y*t.budget ρ + blockPrice Y*t.budget ρ))
  · refine sum_le_sum fun J hJ => ?_
    unfold H
    rw [allSides_add]
    exact add_le_add (l.block_bound (block_range l.ht hJ) (by norm_num : |(1:ℝ)| = 1))
      (l.block_bound (block_range l.ht hJ) (by norm_num : |(-1:ℝ)| = 1))
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (block_card l.ht l.r.large l.r.log)
    (by positivity : 0 ≤ blockPrice Y*t.budget ρ + blockPrice Y*t.budget ρ)).trans_eq
      (by ring)

end Stage

end
end AdjacentPair.Projective

end FileOrbitForward
