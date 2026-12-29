import Conjectures.Collatz.InverseUniformGrowth.G013
import Conjectures.Collatz.InverseUniformGrowth.G030
section
 
noncomputable section
namespace MathFind.Group
open MathFind.Raw MathFind.Scan MathFind.Full Finset Real
open MathFind.Collision (Ring3)
open scoped Classical

variable {d H k₀ k m N : ℕ} {ε η A : ℝ} {l : ℕ → ℕ} {J K : ℕ → ℝ}
  {s : Trail m} {v w : Ring3 m} {e : Counts}

def combined (m d H k N : ℕ) (l : ℕ → ℕ) (J : ℕ → ℝ) : Class m :=
  fun c v z => ∃ i : Fin N, stage m d H (bulk d (l i)) k (J i) c v z

def menuPrice (d N : ℕ) (K : ℕ → ℝ) := ∑ i : Fin N, K i*2*2^d

theorem combined_bound (hd : 1024 ≤ d)
    (hm : Menu d k ε η (limit d H ε η) N l J K) (m : ℕ) :
    Bound d power (combined m d H k N l J) (menuPrice d N K) := by
  have hp (i : Fin N) := (hm.options i).bound hd m H
  have hn (i : Fin N) : 0 ≤ K i*2*2^d := (hp i).nonneg
  refine Bound.byPieces (sum_nonneg (fun i _ => hn i)) hp ?_ (fun _ _ _ h => h)
  exact fun S => sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hn i)

theorem combined_offer (hd : 0 < d) (hε : 0 < ε) (hη : 0 < η)
    (hk : 48*33280/(2:ℝ)^k ≤ η/4/2)
    (hm : Menu d k ε η (limit d H ε η) N l J K)
    (ha : Pad d η (limit d H ε η) (l N) A)
    (hj : Journey d v s e w)
    (hl : view d H ε (flat s++e) < target d η/2 * total d s e) :
    ∃ z, combined m d H k N l J (flat s++e) v z ∧ z ≤ η*A + η*total d s e := by
  obtain ⟨i,t,he,ht⟩ := prepared hd hε hη hk hm ha hj
  have hu : view d H ε (bundle t++e) < target d η/2 * (total d s e+A) := by
    rw [he]
    exact hl.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha.nonneg)
      (div_nonneg (target_pos _ hη).le (by norm_num)))
  obtain ⟨z,hz,hp⟩ := (hm.options i).recover hη ht hu
  rw [← he]
  exact ⟨z,⟨i,hz⟩,hp.trans_eq (by ring)⟩

theorem recovery (hd : Settings d k₀) (hε : 0 < ε) : Recovery d ε := by
  intro η hη
  refine ⟨1,target d η/2,div_pos (target_pos _ hη) (by norm_num),?_⟩
  intro H _
  obtain ⟨k,h₀,hk⟩ := choose_k k₀ hη
  obtain ⟨N,l,J,K,hm⟩ := menu_exists hd h₀ hε hη (limit_pos d H hε hη)
  obtain ⟨A,ha⟩ := pad_exists d (l N) hη (limit_pos d H hε hη)
  have hp := combined_bound hd.tiny.wide hm
  refine ⟨_,η*A,(hp 0).nonneg,?_⟩
  intro m
  exact ⟨_,hp m,fun _ _ _ _ hj hl => combined_offer hd.pos hε hη hk hm ha hj hl⟩

theorem signed_input (hd : Settings d k₀) :
    ∃ H₀ : ℕ, ∃ σ : ℝ, 0 < σ ∧ MathFind.Bridge.VisibleBound d H₀ allowance σ
        (multiplier d) (coefficient d) :=
  visible_of_recovery hd (recovery hd allowance_pos)

end MathFind.Group
end
end

section
 
noncomputable section
namespace ApplegateLagarias
open MathFind.Raw MathFind.Group MathFind.Bridge

 
theorem countStar_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, ∀ a : ℤ, ¬3 ∣ a →
      c*(4/3:ℝ)^k ≤ (countStar k a : ℝ) ∧
      (countStar k a : ℝ) ≤ C*(4/3:ℝ)^k := by
  obtain ⟨d,k,hd⟩ := settings_exist
  obtain ⟨H,σ,hs,hv⟩ := signed_input hd
  obtain ⟨c,C,hc,h⟩ := counts_of_visible hd.pos hs (coefficient_pos d) allowance_small hv
  have h₀ := h 0 1 (by decide)
  rw [pow_zero,mul_one,mul_one] at h₀
  exact ⟨c,C,hc,hc.trans_le (h₀.1.trans h₀.2),h⟩


 
theorem conjecture_C_prime :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      c*(4/3:ℝ)^k ≤ ((sInf (totals k) : ℕ) : ℝ) ∧
      sInf (totals k) < sSup (totals k) ∧
      ((sSup (totals k) : ℕ) : ℝ) ≤ C*(4/3:ℝ)^k := by
  obtain ⟨d,k,hd⟩ := settings_exist
  obtain ⟨H,σ,hs,hv⟩ := signed_input hd
  exact conjecture_prime_of_visible hd.pos hs (coefficient_pos d) allowance_small hv


 
theorem conjecture_C_prime_full :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      (∀ k : ℕ, ∀ a : ℤ, ¬3 ∣ a →
        c*(4/3:ℝ)^k < (countStar k a : ℝ) ∧
        (countStar k a : ℝ) < C*(4/3:ℝ)^k) ∧
      (∀ k : ℕ, 0 < k →
        c*(4/3:ℝ)^k < ((sInf (totals k) : ℕ) : ℝ) ∧
        sInf (totals k) < sSup (totals k) ∧
        ((sSup (totals k) : ℕ) : ℝ) < C*(4/3:ℝ)^k) := by
  obtain ⟨c,C,hc,hC,h⟩ := countStar_bounds
  have hs (k : ℕ) (a : ℤ) (ha : ¬3 ∣ a) :
      c/2*(4/3:ℝ)^k < (countStar k a : ℝ) ∧
      (countStar k a : ℝ) < 2*C*(4/3:ℝ)^k := by
    obtain ⟨h₁,h₂⟩ := h k a ha
    exact ⟨(mul_lt_mul_of_pos_right (by linarith only [hc] : c/2<c)
      (by positivity)).trans_le h₁,h₂.trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hC] : C<2*C) (by positivity))⟩
  have h₀ := hs 0 1 (by decide)
  rw [pow_zero,mul_one,mul_one] at h₀
  refine ⟨c/2,2*C,by positivity,h₀.1.trans h₀.2,hs,?_⟩
  intro k hk
  obtain ⟨hl,hu⟩ := extrema_attained k
  obtain ⟨a,ha,he⟩ := hl.1
  obtain ⟨b,hb,hf⟩ := hu.1
  refine ⟨by rw [← he]; exact (hs k a ha).1,?_,by rw [← hf]; exact (hs k b hb).2⟩
  cases k with
  | zero => omega
  | succ k => exact extrema_strict k

end ApplegateLagarias
end
end
