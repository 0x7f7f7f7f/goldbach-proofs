import Conjectures.TriangleLogSaving.Hd01.Adjust
import Conjectures.TriangleLogSaving.Hd01.Admissible
import Conjectures.TriangleLogSaving.Hd01.Margins

-- WTBase
section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace HD01.Cell

private theorem nondivisor {C t n : ℕ} (hC : 1 < C) (ht : t.Prime)
    (hc : t.Coprime C) (hn : C^16 ≤ n) :
    (∑ j ∈ ((t*C).divisors.filter (fun j => j^16 ≤ n)).filter
      (fun j => ¬ t ∣ j), (μ j:ℝ)) = 0 := by
  have he : ((t*C).divisors.filter (fun j => j^16 ≤ n)).filter
      (fun j => ¬ t ∣ j) = (t*C).divisors.filter (fun j => ¬ t ∣ j) := by
    ext j
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hj,hj'⟩
      have h0 := (ht.coprime_iff_not_dvd.mpr hj').symm
      have hd := h0.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hj)
      exact ⟨⟨hj,(Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) 16).trans hn⟩,hj'⟩
  rw [he,Cube.mu_omitting hC ht.pos hc]

private theorem divisor {C t n : ℕ} (hC : 1 < C) (ht : t.Prime) (hc : t.Coprime C) :
    (∑ j ∈ ((t*C).divisors.filter (fun j => j^16 ≤ n)).filter
      (fun j => t ∣ j), (μ j:ℝ)) = -SW.f n C t := by
  have he : ((t*C).divisors.filter (fun j => j^16 ≤ n)).filter
      (fun j => t ∣ j) = (C.divisors.filter (fun j => (j*t)^16 ≤ n)).image
        (fun j => t*j) := by
    calc
      _ = ((t*C).divisors.filter (fun j => t ∣ j)).filter (fun j => j^16 ≤ n) := by
        ext j
        simp only [mem_filter]
        tauto
      _ = _ := by
        rw [Cube.divisible_part (by omega : 0 < C) ht.pos,filter_image]
        simp only [Nat.mul_comm t]
  rw [he,sum_image]
  · rw [SW.f,← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h := hc.of_dvd_right (Nat.dvd_of_mem_divisors (mem_filter.mp hj).1)
    rw [isMultiplicative_moebius.map_mul_of_coprime h, moebius_apply_prime ht]
    simp
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht.pos h

theorem wt_prime {n C t r M : ℕ} (he : M = t*C*r)
    (hC : 1 < C) (ht : t.Prime) (hc : C < t) (hn : C^16 ≤ n)
    (hr : r.Prime) (hu : n < r^16) : wt n M = SW.f n C t := by
  have hcop := ht.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hc)
  have hs := sum_filter_add_sum_filter_not ((t*C).divisors.filter (fun j => j^16 ≤ n))
    (fun j => t ∣ j) (fun j => (μ j : ℝ))
  rw [nondivisor hC ht hcop hn,divisor hC ht hcop,add_zero] at hs
  rw [Cube.weight_filter he (Nat.mul_pos ht.pos (by omega)) hr hu,← hs,neg_neg]

theorem wt_plain {n C r M : ℕ} (he : M = C*r)
    (hC : 1 < C) (hn : C^16 ≤ n) (hr : r.Prime) (hu : n < r^16) :
    wt n M = 0 := by
  have hf : C.divisors.filter (fun j => j^16 ≤ n) = C.divisors := by
    apply filter_true_of_mem
    intro j hj
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega)
      (Nat.dvd_of_mem_divisors hj)) 16).trans hn
  rw [Cube.weight_filter he (by omega) hr hu,hf,Cube.mu_zero hC.ne',neg_zero]

end HD01.Cell
end
end

-- WTTag
section
open Finset

namespace HD01.Cell

variable {Y a b u d k n : ℕ} {D : Finset ℕ}

private theorem large_aux {m i j r : ℕ} (hy : 2 ≤ Y)
    (hn : n ≤ Y^m) (hr : Y^i ≤ r) (hij : m < i*j) : n < r^j := by
  have h : Y^m < Y^(i*j) := Nat.pow_lt_pow_right hy hij
  rw [pow_mul] at h
  exact (hn.trans_lt h).trans_le (Nat.pow_le_pow_left hr j)

private theorem tag_bounds (x : Part Y D a b u) (hy : 2 ≤ Y)
    (hl : 1 < k) (hk : k ≤ Y) (hn : Y^2000 ≤ n) (hu : n ≤ Y^2001) :
    1 < k*x.h ∧ k*x.h ≤ Y^52 ∧ (k*x.h)^16 ≤ n ∧ n < x.r^16 := by
  have hh : k*x.h ≤ Y^26 := by
    rw [show 26=1+25 by decide,pow_add,pow_one]
    exact Nat.mul_le_mul hk x.pkt.hhi
  refine ⟨hl.trans_le (Nat.le_mul_of_pos_right _ x.pkt.hpos),
    powUp hh hy (by decide),?_,?_⟩
  · have h := Nat.pow_le_pow_left hh 16
    rw [← pow_mul] at h
    exact (powUp h hy (by decide : 26*16 ≤ 2000)).trans hn
  · exact large_aux hy hu x.pkt.rlo.le (by decide)

theorem tag_prime (x : Part Y D a b u) (hy : 2 ≤ Y)
    (hd : 2*Y^125 ≤ d) (ht : Thin Y d D)
    (hl : 1 < k) (hk : k ≤ Y) (hn : Y^2000 ≤ n) (hu : n ≤ Y^2001) :
    wt n (x.tag k) = SW.f n (k*x.h) x.t := by
  obtain ⟨hl',hw,h1,h2⟩ := tag_bounds x hy hl hk hn hu
  have eq : x.tag k = x.t*(k*x.h)*x.r := by unfold Part.tag Part.seed; ac_rfl
  exact wt_prime eq hl' (ht.shape x.t x.ht).2.2 (hw.trans_lt (ht.large hy hd x.t x.ht))
    h1 x.pkt.rp h2

theorem tag_one (x : Part Y {1} a b u) (hy : 2 ≤ Y)
    (hl : 1 < k) (hk : k ≤ Y) (hn : Y^2000 ≤ n) (hu : n ≤ Y^2001) :
    wt n (x.tag k) = 0 := by
  obtain ⟨hl',_,h1,h2⟩ := tag_bounds x hy hl hk hn hu
  have eq : x.tag k = (k*x.h)*x.r := by
    unfold Part.tag Part.seed
    rw [mem_singleton.mp x.ht,one_mul]
    ac_rfl
  exact wt_plain eq hl' h1 x.pkt.rp h2

end HD01.Cell
end

-- WT
section
open Finset

noncomputable section

namespace HD01.Cell

def reward (n : ℕ) (e : Edge) : ℝ := wt n e.1.1 * wt n e.1.2

theorem site_reward {Y Z z d ℓ n : ℕ} {D : Finset ℕ} (x : Cell Y Z z D)
    (hy : 200 ≤ Y) (hd : 2*Y^125 ≤ d) (ht : Thin Y d D) (hl : 1 ≤ ℓ)
    (hb : ℓ*(9*(z+2)*(z+2)) ≤ Y) (hn : Y^2000 ≤ n) (hn' : n ≤ Y^2001) :
    (sites ℓ x).diff (reward n) =
      SW.f n (ℓ*x.topL) x.row * SW.f n (ℓ*x.topR) x.col := by
  have hY : 2 ≤ Y := by omega
  have hz : 0 < z := x.fr.zone
  have hmul (r : ℕ) (hr : 1 < r) (hu : r ≤ 9*(z+2)*(z+2)) :
      1 < ℓ*r ∧ ℓ*r ≤ Y :=
    ⟨hr.trans_le (Nat.le_mul_of_pos_left r hl),(Nat.mul_le_mul_left ℓ hu).trans hb⟩
  obtain ⟨a,a'⟩ := hmul (9*(z+2)) (by omega) (by nlinarith only [hz])
  obtain ⟨b,b'⟩ := hmul (3*z*(z+2)) (by nlinarith only [hz]) (by nlinarith only [hz])
  obtain ⟨c,c'⟩ := hmul (3*(z+2)) (by omega) (by nlinarith only [hz])
  obtain ⟨e,e'⟩ := hmul 9 (by decide) (by nlinarith only [hz])
  have h1 := tag_prime x.A hY hd ht a a' hn hn'
  have h2 := tag_prime x.B hY hd ht b b' hn hn'
  have h3 := tag_one x.E hY c c' hn hn'
  have h4 := tag_one x.C hY c c' hn hn'
  have h5 := tag_one x.E hY e e' hn hn'
  simp only [Rect.diff, sites, reward, Part.link, h1, h2, h3, h4, h5, mul_zero,
    zero_mul, sub_zero, add_zero]
  rw [topL,topR,row,col,Nat.mul_assoc ℓ (9*(z+2)) x.A.h,
    Nat.mul_assoc ℓ (3*z*(z+2)) x.B.h]

end HD01.Cell
end
end

-- EdgeBalance
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Out

variable {Y Z z R d b N ℓ n : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {x : Cell Y Z z D → ℤ} {μ : Fin 4 → ℕ × ℕ → ℝ} {η ε c C : ℝ}

def EqCount (U V : Finset Edge) (f : Edge → ℕ) : Prop :=
  ∀ t : ℕ, (U.filter fun e => f e = t).card = (V.filter fun e => f e = t).card

def Output (n : ℕ) (r : ℝ) : Prop :=
  ∃ U V : Finset Edge, U ⊆ edges n ∧ V ⊆ edges n ∧ Disjoint U V ∧
    EqCount U V (fun e => e.2.1) ∧ EqCount U V (fun e => e.2.2) ∧
    EqCount U V (fun e => e.1.1) ∧ EqCount U V (fun e => e.1.2) ∧
    r ≤ |(∑ e ∈ U, Cell.reward n e) - ∑ e ∈ V, Cell.reward n e|

theorem output (h : Ar.Good Y Z z R d b N D S μ η ε c C)
    (hl : 0 < ℓ) (hm : ∀ e ∈ S, (e.sites ℓ).In (edges n))
    (hx : ∀ e ∈ S, |x e| ≤ 1) (h0 : Margins S x)
    {r : ℝ} (hr : r ≤ |form S x ℓ (Cell.reward n)|) : Output n r := by
  obtain ⟨U,V,hu,hv,hd,hw⟩ := tables h hl hm hx
  refine ⟨U,V,hu,hv,hd, count_eq _ (fun w => ?_),count_eq _ (fun w => ?_),
    count_eq _ (fun w => ?_),count_eq _ (fun w => ?_),?_⟩
  · exact (hw _).trans (p_zero S x ℓ w)
  · exact (hw _).trans (q_zero S x ℓ w)
  · exact (hw _).trans (a_zero h0 ℓ w)
  · exact (hw _).trans (b_zero h0 ℓ w)
  · rw [hw]
    exact hr

end HD01.Out
end
end
