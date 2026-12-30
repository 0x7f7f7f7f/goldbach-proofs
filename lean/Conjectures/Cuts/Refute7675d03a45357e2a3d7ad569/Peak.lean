import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Energy

/-!
Adapted from the estimates in TriangleLogSaving.Gs02.Energy,
TriangleLogSaving.Gs02.Gap and TriangleLogSaving.Gs02.Peak.
Here the number of scales and the energy cutoff vary independently.
-/

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

variable {N q : ℕ} {w G g : Seq} {U : Finset ℕ}

def Stage.scale (s : Stage N q) : ℝ := s.m * s.T^2
def Stage.J (s : Stage N q) : ℝ := ((2*s.H:ℕ):ℝ)
def Stage.err (s : Stage N q) : ℝ := s.J * ((s.m:ℝ)*s.Z^2/100 + 100*s.r*s.d)

lemma Stage.m_ge (s : Stage N q) : (1000000000:ℝ) ≤ s.m := by exact_mod_cast s.hm

lemma Stage.q_one (s : Stage N q) : (1:ℝ) ≤ q := by
  exact_mod_cast (show 1 ≤ q by have := s.q_ge; omega)

lemma Stage.scale_ge (s : Stage N q) : (N:ℝ) ≤ s.scale / 10000 := by
  have h : (N:ℝ) ≤ s.T^2 := by
    rw [s.hTN]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ s.q_one)
  unfold scale
  linarith only [h,mul_le_mul_of_nonneg_right s.m_ge (sq_nonneg s.T),sq_nonneg s.T]

lemma Stage.scale_pos (s : Stage N q) : 0 < s.scale := by
  unfold scale
  have ht := s.hT
  have hm : 0 < s.m := by have := s.hm; omega
  positivity

lemma Stage.cost (s : Stage N q) : s.err ≤ 11*s.scale/1000 := by
  have hr : (s.r:ℝ) ≤ (q:ℝ)^2 := by
    have h : (s.r:ℝ) ≤ q := by exact_mod_cast (show s.r ≤ q by have := s.hq; omega)
    exact h.trans (by rw [sq]; exact le_mul_of_one_le_right (by positivity) s.q_one)
  have hb : 100*(s.r:ℝ)*s.d ≤ (s.m:ℝ)*s.Z^2/1000 := by
    have h : (s.r:ℝ)*s.d ≤ s.Z^2 := by
      rw [s.hZd,mul_comm (s.r:ℝ)]
      exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
    linarith only [h,mul_le_mul_of_nonneg_right s.m_ge (sq_nonneg s.Z),sq_nonneg s.Z]
  have hj : 0 ≤ s.J := by unfold J; positivity
  have hz : s.J*s.Z^2 ≤ s.T^2 := s.jz
  unfold err scale
  linarith only [mul_le_mul_of_nonneg_left hb hj,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg s.m)]

lemma Stage.fine (s : Stage N q) (hg : Packet s.m s.d s.Z g) :
    s.scale/32 ≤ s.J*S g s.d s.d := by
  have hr : (N:ℝ) ≤ 4*s.J*s.d := by
    unfold J
    exact_mod_cast (show N ≤ 4*(2*s.H)*s.d by rw [← mul_assoc]; exact s.hroom)
  have ht : s.T^2 ≤ 4*s.J*s.Z^2 := by
    rw [s.hTN,s.hZd,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  have hj : 0 ≤ s.J := by unfold J; positivity
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg s.m),mul_le_mul_of_nonneg_left hg.big hj]

lemma Code.approx (e : Code N q w G U) (s : Stage N q)
    (hG : Slow s.m N s.T s.cap G) (hw : mass w N = 0) (hp : ∀ x ≤ N, |mass w x| ≤ 10*s.d)
    (p : Bool) (hb : ∀ i ∈ Icc 1 N, |dir N w p i| ≤ 1) (t : ℕ) :
    |S (value q (e.A p)) N t - S (dir N w p) N t - S G N t| ≤ s.scale/1000 := by
  have h₀ (x : ℕ) (hx : x ≤ N) : |mass (dir N w p) x| ≤ 10*s.d := by
    cases p
    · exact hp x hx
    · rw [dir,ite_eq_left rfl,rev_tail hw hx,abs_neg]
      exact hp _ (Nat.sub_le _ _)
  refine (tri_shift (e.close p) h₀ t).trans ?_
  have hl : norm1 (value q (e.A p)) N + norm1 (dir N w p) N + norm1 G N ≤ 3*(N:ℝ)*q := by
    have h₁ : norm1 (value q (e.A p)) N ≤ (N:ℝ)*q := by
      apply l1_bound
      intro i hi
      unfold value
      split <;> rw [abs_le] <;> constructor <;> linarith only [s.q_one]
    have h₂ := l1_bound hb
    have h₃ := l1_bound hG.small
    have h₄ := le_mul_of_one_le_right (Nat.cast_nonneg N) s.q_one
    linarith only [h₁,h₂,h₃,h₄,Nat.cast_nonneg (α := ℝ) N]
  have hm : 1000000 * (s.d:ℝ) * s.T ≤ s.T^2 := by rw [s.hTN]; exact s.hmix
  unfold Stage.scale
  have hh := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2000*(q:ℝ) by positivity)
  rw [show 3*(N:ℝ)*q*(2000*q) = 6000*s.T^2 by rw [s.hTN]; ring] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hG.l1 (Nat.cast_nonneg s.d),
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg s.m),
    mul_le_mul_of_nonneg_right s.m_ge (sq_nonneg s.T),sq_nonneg s.T]

lemma Code.peak (e : Code N q w G U) (s : Stage N q) (hg : Packet s.m s.d s.Z g)
    (hG : Slow s.m N s.T s.cap G) (hw : mass w N = 0) (hp : ∀ x ≤ N, |mass w x| ≤ 10*s.d)
    (hb : ∀ p i, i ∈ Icc 1 N → |dir N w p i| ≤ 1)
    (hwb : ∀ t, -(2*s.J*S g s.d s.d) - s.err ≤ S w N t ∧
      S w N t ≤ s.J*S g s.d s.d + s.err)
    (hwc : S w N N ≤ -(2*s.J*S g s.d s.d) + s.err) (t : ℕ) :
    |S (value q (e.A false)) N t| + s.scale/1000 ≤ S (value q (e.A true)) N (N+1) := by
  have ha := abs_le.mp (e.approx s hG hw hp false (hb false) t)
  have hc := abs_le.mp (e.approx s hG hw hp true (hb true) (N+1))
  rw [show dir N w false = w by rfl] at ha
  rw [show dir N w true = rev N w by rfl,S_reflect hw] at hc
  have hi := (abs_le.mp (S_step (a := G) (N := N)
    (fun i hi => (hG.small i hi).trans (by norm_num)))).1
  have h₀ : s.scale/8 ≤ S G N N := hG.big
  have h₁ : -(s.scale/10000) ≤ S G N t := hG.lower t
  have h₂ : S G N t ≤ S G N N + s.scale/10000 := hG.upper t
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [ha,hc,hwc,hwb t,hi,h₀,h₁,h₂,s.scale_pos,s.cost,s.fine hg,s.scale_ge]

lemma Code.separate (e : Code N q w G U) (s : Stage N q)
    (h : ∀ t : ℕ, |S (value q (e.A false)) N t| + s.scale/1000 ≤ S (value q (e.A true)) N (N+1)) :
    s.scale/1000 ≤ |P (value q (e.A false)) N - P (value q (e.A true)) N| := by
  have h₁ : P (value q (e.A false)) N ≤ S (value q (e.A true)) N (N+1) - s.scale/1000 :=
    sup'_le _ _ fun t _ => le_sub_iff_add_le.mpr (h t)
  have h₂ : S (value q (e.A true)) N (N+1) ≤ P (value q (e.A true)) N :=
    (le_abs_self _).trans (le_sup' (fun t => |S (value q (e.A true)) N t|)
      (mem_range.mpr (by have := s.n_pos; omega)))
  exact ((show s.scale/1000 ≤
    -(P (value q (e.A false)) N - P (value q (e.A true)) N) by
      linarith only [h₁,h₂]).trans (neg_le_abs _))

end
end GS03
