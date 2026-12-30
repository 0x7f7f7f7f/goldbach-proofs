import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.Rows

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

variable {N q : ℕ} {w G : Seq}

lemma tail_mass (a : Seq) {x y : ℕ} (h : x ≤ y) :
    ∑ j ∈ Ioc x y, a j = mass a y - mass a x := by
  have he : Icc 1 x ∪ Ioc x y = Icc 1 y := by
    ext i; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  rw [mass,mass,← he,sum_union (by
    rw [disjoint_left]
    intro j hj hk
    simp only [mem_Icc,mem_Ioc] at *
    omega),add_sub_cancel_left]

lemma window (a : Seq) (N h x : ℕ) :
    D a N h x = mass a (min x N) - mass a (min (x-h) N) := by
  have he : Ioc (x-h) (min x N) = Ioc (min (x-h) N) (min x N) := by
    ext i; simp only [mem_Ioc]; omega
  rw [D,he,tail_mass _ (by omega)]

lemma dsq {x y z e : ℝ} (h : |x-y-z| ≤ e) :
    x^2 ≤ 3*(y^2 + z^2 + e^2) := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  linarith only [hs,sq_nonneg (x-y-z-y),sq_nonneg (x-y-z-z),sq_nonneg (y-z)]

end
end GS03Support

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

variable {N q : ℕ} {a b w G : Seq}

lemma tri_mass (a b : Seq) (N t : ℕ) :
    tri a b N t = ∑ i ∈ Icc 1 N, a i * mass b (min N (t-i)) := by
  refine sum_congr rfl fun i hi => congrArg (a i * ·) ?_
  have hs : ((Icc 1 N).filter fun j => i+j ≤ t) = Icc 1 (min N (t-i)) := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [mass,← hs,sum_filter]
  simp [test,mul_ite]

lemma tri_swap (a b : Seq) (N t : ℕ) : tri a b N t = tri b a N t := by
  unfold tri
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [test,test,add_comm j i]
  ring

lemma S_mass (a : Seq) (N t : ℕ) :
    S a N t = ∑ i ∈ Icc 1 N, a i * mass a (min N (t-i)) := by
  rw [← tri_self,tri_mass]

lemma rev_tail (hw : mass w N = 0) {x : ℕ} (hx : x ≤ N) :
    mass (rev N w) x = -mass w (N-x) := by
  rw [← zero_sub,← hw,← tail_mass w (by omega)]
  refine sum_bij (fun i _ => N+1-i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi; simp only [mem_Icc,mem_Ioc] at *; omega
  · intro i hi j hj; simp only [mem_Icc] at *; omega
  · intro i hi; simp only [mem_Ioc] at hi; exact ⟨N+1-i,mem_Icc.mpr (by omega),by omega⟩

lemma S_reflect (hw : mass w N = 0) :
    S (rev N w) N (N+1) = - S w N N := by
  rw [S_mass,S_mass,← sum_neg_distrib]
  refine sum_bij (fun i _ => N+1-i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Icc] at *; omega
  · intro i hi j hj; simp only [mem_Icc] at *; omega
  · intro i hi; simp only [mem_Icc] at hi; exact ⟨N+1-i,mem_Icc.mpr (by omega),by omega⟩
  · intro i hi
    rw [rev_tail hw (min_le_left _ _),rev,mul_neg,
      show N - min N (N+1-i) = min N (N-(N+1-i)) by omega]

lemma l1_bound {c : ℝ} (ha : ∀ i ∈ Icc 1 N, |a i| ≤ c) : norm1 a N ≤ (N:ℝ)*c := by
  refine (sum_le_sum (g := fun _ => c) ha).trans_eq ?_
  simp [nsmul_eq_mul]

lemma S_step (ha : ∀ i ∈ Icc 1 N, |a i| ≤ 1) :
    |S a N (N+1) - S a N N| ≤ N := by
  rw [S_mass,S_mass,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq (by simp))
  intro i hi
  have h := mass_diff ha (show min N (N-i) ≤ min N (N+1-i) by omega) (min_le_left _ _)
  have h₀ : ((min N (N+1-i) : ℕ):ℝ) ≤ ((min N (N-i):ℕ):ℝ) + 1 := by
    exact_mod_cast (show min N (N+1-i) ≤ min N (N-i) + 1 by omega)
  rw [← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _ hi)).trans (h.trans (by linarith only [h₀]))

lemma tri_mix {c : ℝ} (hb : ∀ x ≤ N, |mass b x| ≤ c) (a : Seq) (t : ℕ) :
    |tri a b N t| ≤ norm1 a N * c := by
  rw [tri_mass,norm1,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _ (min_le_left _ _)) (abs_nonneg _)

lemma tri_delta {c : ℝ} (ha : ∀ x ≤ N, |mass a x - mass b x - mass G x| ≤ c)
    (r : Seq) (t : ℕ) :
    |tri r a N t - tri r b N t - tri r G N t| ≤ norm1 r N * c := by
  rw [tri_mass,tri_mass,tri_mass,← sum_sub_distrib,← sum_sub_distrib,norm1,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (ha _ (min_le_left _ _)) (abs_nonneg _)

lemma tri_shift {c d : ℝ} (ha : ∀ x ≤ N, |mass a x - mass b x - mass G x| ≤ c)
    (hb : ∀ x ≤ N, |mass b x| ≤ d) (t : ℕ) :
    |S a N t - S b N t - S G N t| ≤
      (norm1 a N + norm1 b N + norm1 G N) * c + 2 * norm1 G N * d := by
  have h₁ := abs_le.mp (tri_delta ha a t)
  have h₂ := abs_le.mp (tri_delta ha b t)
  have h₃ := abs_le.mp (tri_delta ha G t)
  have h₄ := abs_le.mp (tri_mix hb G t)
  rw [tri_self,tri_swap a b,tri_swap a G] at h₁
  rw [tri_self,tri_swap b G] at h₂
  rw [tri_self] at h₃
  rw [abs_le]; constructor <;> linarith only [h₁,h₂,h₃,h₄]

end
end GS03Support
