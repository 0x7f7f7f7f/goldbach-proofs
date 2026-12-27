import Conjectures.Goldbach.RoughShiftUniformCost.Part001
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutExpansion

/-!
只展开经过三标签限制的上筛权。标签给出每个素因子的上界。
由 Goldbach-Proofs 贡献者的 WeakChenLi2026S2SieveLower.CutExpansion 改写。
来源为研究台 f2c997a6 版本，原始筛层来自 logtrusoul 等贡献者。
按 Apache License 2.0 授权，见 tools/rough_shift/LICENSE-GOLDBACH.txt。
-/

namespace UniformCostResearch.RoughShift
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open Wang2 Wang2.Sort
open scoped Classical
noncomputable section

variable {k r D : ℕ} {P : Finset ℕ} {x j : Fin r → ℕ}

theorem pruned_tag_third (p : Profile (fun i => tagWeight k (j i)) prunedCeiling true)
    (h : tagsPass k j) : ∀ i : Fin r, 2 ≤ i.val → tagWeight k (j i) ≤ thirdTag := by
  intro i hi
  by_contra! hh
  have hs : Iic i ⊆ univ.filter (fun l => thirdTag < tagWeight k (j l)) :=
    fun _ hm => mem_filter.mpr ⟨mem_univ _,hh.trans_le (p.mono (mem_Iic.mp hm))⟩
  have ht : (Iic i).card ≤ 2 := (card_le_card hs).trans h
  simp at ht
  omega


open WangS1.Split (Choice signed signed_le Bounded Length Rough size_mul divide_right
  Rows support_iff Grid fourier_tuple coord output conv_apply_real
  coord_zero coord_le expand_coord rough_one length_one one_value split_mul cost liftSeed)
variable {k D r J R : ℕ} {P : Finset ℕ} {ν η : ℝ} {seed : ArithmeticFunction ℂ}

theorem pruned_box_expansion (f : RoomFrame prunedCeiling k D P) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : r+1 ≤ J)
    (hν : 24/1000 ≤ ν) (hν' : ν ≤ 4175/10000)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    {j : Fin r → ℕ} (hj : j ∈ prunedBoxes k D r P) :
    Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D true (n/d)).re)
      (cost k r) := by
  obtain ⟨w,g,hw,hg,he⟩ := f.fourier true j
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp (mem_filter.mp hj).1).2
  have hp := f.profile (by norm_num [prunedCeiling,prunedLevel]) hk hx ht
  let v (i : Fin r) := tagWeight k (j i)
  have hs₂ : ∀ i : Fin r, 2 ≤ i.val → v i ≤ thirdTag :=
    pruned_tag_third hp (mem_filter.mp hj).2
  have hlim := pruned_limits hν hν' hp hs₂
  obtain ⟨l,s,t,y,hperm,hz⟩ := hlim
  let component (a : Grid k r) (n : ℕ) :=
    (w a * (seed * ∏ i, g a i) n).re
  have hpiece (a : Grid k r) : Expansion k J ν (component a) (8 * ‖w a‖) := by
    have hr := f.rows (by omega : 0 < k) hrough (hg a)
    exact packet_fin hr hs hl hperm hz hJ (w a)
  apply (Expansion.sum component (fun a => 8*‖w a‖) hpiece).transfer
  · rw [← mul_sum,cost]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro n
  simp_rw [he,mul_sum]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [show component a n = (w a * (seed * ∏ i, g a i) n).re from rfl,
    convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun d _ => by ring)

theorem pruned_degree_expansion (f : RoomFrame prunedCeiling k D P) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : r+1 ≤ J)
    (hν : 24/1000 ≤ ν) (hν' : ν ≤ 4175/10000)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * prunedRank k D r P (n/d)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := prunedBoxes k D r P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * rosserBoxCount P j.val D true (n/d)).re
  have hc (j : F) : Expansion k J ν (c j) (cost k r) :=
    pruned_box_expansion f hk hrough hJ hν hν' hs hl j.property
  apply (Expansion.sum c (fun _ => cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F prunedBoxes boxProfiles
      refine (card_filter_le ..).trans ((card_filter_le ..).trans_eq ?_)
      simp [Fintype.card_piFinset,prod_const]
    have hcost : 0 ≤ cost k r := by
      have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
        Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
      unfold cost
      positivity
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcnt) hcost).trans_eq ?_
    rw [Nat.cast_pow,rosserExpansionCost,cost]
    ring
  intro n
  simp only [prunedRank,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

theorem pruned_raw (f : RoomFrame prunedCeiling k D P) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : R+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed s))
    (hl : Length k (1/100000) (liftSeed s)) :
    ∀ ν : ℝ, 24/1000 ≤ ν → ν ≤ 4175/10000 →
    Expansion k J ν (↑(s * prunedWeight k D P) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  intro ν hν hν'
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * prunedRank k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (pruned_degree_expansion f he hrough (by omega) hν hν' hs hl).scale _
      (by simp [abs_pow])
  have e : Expansion k J ν (↑(s * prunedWeight k D P) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
    apply (Expansion.sum c _ hh).transfer
    · rwa [← mul_sum]
    intro n
    rw [convolution_apply]
    simp_rw [pruned_rank_expansion f hη hR hp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [c,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [show liftSeed s d = (s d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  exact e

end
end UniformCostResearch.RoughShift
