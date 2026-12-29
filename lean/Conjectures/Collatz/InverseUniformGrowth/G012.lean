import Conjectures.Collatz.InverseUniformGrowth.G004
import Conjectures.Collatz.InverseUniformGrowth.G097
section
 
noncomputable section
namespace MathFind.Bridge

open Finset Real Ternary.Cover
open scoped Classical

def penalty (d H N : ℕ) (ε A : ℝ) (w : Word) :=
  exp (-A * cover d H N ε w)

theorem penalty_unit {A : ℝ} (ha : 0 ≤ A) (d H N : ℕ) (ε : ℝ) (w : Word) :
    penalty d H N ε A w ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (Nat.cast_nonneg _)

theorem penalty_prefix {A : ℝ} {m N : ℕ} {u : Word} (ha : 0 ≤ A)
    (hm : m ≤ N) (hu : u.length = m) (d H : ℕ) (ε : ℝ) (v : Word) :
    penalty d H N ε A (u++v) ≤ penalty d H m ε A u := by
  have hv : visible d m u (u++v) := by
    intro i hi _
    exact congrArg ones (List.take_append_of_le_length
      (show i ≤ u.length by omega) (l₂ := v)).symm
  unfold penalty
  rw [cover_visible hv H ε]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha)
  exact Nat.cast_le.mpr (best_mono (bad d (u++v)) logSegment logGap ε le_rfl
    (Nat.zero_le m) hm)

theorem selector_le {A : ℝ} {m N : ℕ} {u : Word} (ha : 0 ≤ A)
    (hm : m ≤ N) (hu : u.length=m) (d H : ℕ) (ε : ℝ) :
    |onPrefix N m (penalty d H N ε A) u| ≤ penalty d H m ε A u := by
  unfold onPrefix
  refine (avg_abs _ _).trans ?_
  refine le_trans ?_ (avg_const (N-m) (penalty d H m ε A u)).le
  apply avg_mono
  intro v
  rw [abs_of_pos (show 0 < penalty d H N ε A (u++v) from exp_pos _)]
  exact penalty_prefix ha hm hu d H ε v

theorem selector_visible {d m : ℕ} {u v : Word} (hd : d ∣ m)
    (hu : u.length=m) (hv : v.length=m) (he : visible d m u v)
    (N H : ℕ) (ε A : ℝ) :
    onPrefix N m (penalty d H N ε A) u = onPrefix N m (penalty d H N ε A) v := by
  unfold onPrefix
  apply congrArg (avg _)
  funext t
  unfold penalty
  rw [cover_visible (visible_append he hu hv hd t N) H ε]

 
theorem tilted_bin {d N H : ℕ} {ε A σ F : ℝ} {z : Word → ℝ}
    (ha : 0 ≤ A) (hF : F+1 ≤ A*σ)
    (hs : ∀ w : Word, w.length=N → |z w| ≤ penalty d H N ε A w)
    (m : ℕ) :
    exp (F*m) * avg N (fun w => |z w| * mark (σ*m ≤ cover d H N ε w)) ≤
      2 * exp (-(m:ℝ)) := by
  have havg : avg N (fun w => |z w| * mark (σ*m ≤ cover d H N ε w)) ≤
      exp (-A*(σ*m)) := by
    refine le_trans ?_ (avg_const N (exp (-A*(σ*m)))).le
    apply avg_mono_on
    intro w hw
    unfold mark
    split
    next h =>
      rw [mul_one]
      exact (hs w hw).trans (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha)))
    next => rw [mul_zero]; exact (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left havg (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg (α := ℝ) m)]

def shifted (d : ℕ) (c : ℝ) (p : ℕ × ℕ) :=
  decay d c (p.1-1,p.2)

theorem shifted_summable {d : ℕ} {c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    Summable (shifted d c) := by
  have hs := decay_summable hd hc
  have hn : 0 ≤ shifted d c := fun p => (exp_pos _).le
  rw [summable_prod_of_nonneg hn]
  constructor
  · exact fun i => hs.prod_factor (i-1)
  · apply (summable_nat_add_iff 1).mp
    simpa only [shifted,Nat.add_sub_cancel] using hs.prod

theorem geoCost_pos : 0 < geoCost := by
  have h := exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)/2 < 0)
  unfold geoCost
  exact mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr h))

theorem weighted_array {d H₀ H : ℕ} {ε σ F C A : ℝ}
    (hd : 0 < d) (hc : 0 < C) (ha : 0 ≤ A) (hF : F+1 ≤ A*σ)
    (hb : VisibleBound d H₀ ε σ F C) (hh : H₀ ≤ H) :
    ∃ E : ℕ × ℕ → ℝ, Summable E ∧ (∀ p, 0 ≤ E p) ∧
      ∀ n i h : ℕ, h < n → ∀ x : ℤ,
        |blockTerm d n i h x (penalty d H (n*d) ε A)| ≤ E (i,h) := by
  obtain ⟨U,hs,hn,hu⟩ := hb H hh
  let c := 1/(2*C)
  have hp : 0 < c := by unfold c; positivity
  refine ⟨fun p => U p + geoCost * shifted d c p,
    hs.add ((shifted_summable hd hp).mul_left geoCost),
    fun p => add_nonneg (hn _) (mul_nonneg geoCost_pos.le (exp_pos _).le),?_⟩
  intro n i h ht x
  have hl : (h+1)*d ≤ n*d := Nat.mul_le_mul_right d ht
  let z := onPrefix (n*d) ((h+1)*d) (penalty d H (n*d) ε A)
  have hz (w : Word) (hw : w.length=(h+1)*d) : |z w| ≤ penalty d H ((h+1)*d) ε A w :=
    selector_le ha hl hw d H ε
  obtain ⟨bins,hsize,hbound⟩ := hu i h x z
    (fun w hw => (hz w hw).trans (penalty_unit ha _ _ _ _ _))
    (fun _ _ he hf hv => selector_visible (dvd_mul_left _ _) he hf hv _ _ _ _)
  refine hbound.trans (add_le_add_right ?_ _)
  exact (sum_le_sum fun m _ => tilted_bin ha hF hz m).trans (bins_decay bins hc hsize)


 
theorem local_gap {d H₀ H : ℕ} {ε σ F C A : ℝ}
    (hd : 0 < d) (hc : 0 < C) (ha : 0 ≤ A) (hF : F+1 ≤ A*σ)
    (hb : VisibleBound d H₀ ε σ F C) (hh : H₀ ≤ H) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, d ∣ N → ∀ j : ℕ, ∀ x : ℤ,
      avg N (fun w => exp (-A*cover d H N ε w)*probe (min j (ones w)) x w) ≤ K := by
  obtain ⟨E,he,hn,ht⟩ := weighted_array hd hc ha hF hb hh
  refine ⟨1+∑' p, E p,add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hn),?_⟩
  intro N hN j x
  obtain ⟨n,rfl⟩ := hN
  rw [Nat.mul_comm d n]
  exact clipped_bound (penalty_unit ha _ _ _ _ ) he hn (ht n) j x

end MathFind.Bridge
end
end
