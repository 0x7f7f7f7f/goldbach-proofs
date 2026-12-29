import Mathlib

namespace CyclePartitionProof

/-!
# Three disjoint samples satisfying a fixed finite family of incidence quotas

This is a finite counting proof. Labels are summed explicitly using distribution
of finite products over sums. Only finite sums and products are needed.
The incidence quotas yield three disjoint reservoirs for routing.
-/

open Finset Real

namespace PrefixSelection.Sampling

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}

def bucket (f : V → Fin N) (c : Fin N) : Finset V := univ.filter fun v => f v = c

def count (S : Finset V) (f : V → Fin N) (c : Fin N) : ℝ := (S ∩ bucket f c).card

def mean (S : Finset V) (N : ℕ) : ℝ := S.card / (N : ℝ)

theorem generating (hN : 0 < N) (S : Finset V) (c : Fin N) (t : ℝ) :
    (∑ f : V → Fin N, Real.exp (t * count S f c)) =
      (N : ℝ) ^ Fintype.card V * (1 + (Real.exp t - 1)/N)^S.card := by
  let w (v : V) (a : Fin N) := if v ∈ S ∧ a = c then Real.exp t else 1
  have prod (f : V → Fin N) :
      Real.exp (t * count S f c) = ∏ v : V, w v (f v) := by
    have he : (univ.filter fun v => v ∈ S ∧ f v = c) = S ∩ bucket f c := by
      ext v
      simp [bucket]
    unfold w
    rw [← Finset.prod_filter, he, Finset.prod_const, ← Real.exp_nat_mul]
    unfold count
    rw [mul_comm]
  have row (v : V) : (∑ a : Fin N, w v a) =
      (N : ℝ)*(if v ∈ S then 1 + (Real.exp t - 1)/N else 1) := by
    by_cases hv : v ∈ S
    · have w' (a : Fin N) : w v a = 1 + (if a = c then Real.exp t - 1 else 0) := by
        unfold w
        by_cases ha : a = c <;> simp [hv, ha]
      simp_rw [w']
      rw [Finset.sum_add_distrib]
      have hp : (0 : ℝ) < N := by exact_mod_cast hN
      simp [hv]
      field_simp
    · simp [w, hv]
  simp_rw [prod]
  rw [← Fintype.prod_sum w]
  simp_rw [row]
  rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, ← Finset.prod_filter]
  simp

theorem exponential_average (hN : 0 < N) (S : Finset V) (c : Fin N) (t a : ℝ) :
    (∑ f : V → Fin N, Real.exp (t * count S f c + a)) ≤
      (N : ℝ)^Fintype.card V * Real.exp ((Real.exp t - 1)*mean S N + a) := by
  simp_rw [Real.exp_add]
  rw [← Finset.sum_mul, generating hN, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ 1 + (Real.exp t - 1)/N := by
    have hpos : (0:ℝ) < N := by linarith
    have he : -1 ≤ (Real.exp t - 1)/N :=
      (le_div_iff₀ hpos).mpr (by linarith [Real.exp_pos t])
    linarith
  calc
    _ ≤ (Real.exp ((Real.exp t - 1)/N)) ^ S.card :=
      pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp ((Real.exp t - 1)/N)]) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      unfold mean
      ring

def low (S : Finset V) (c : Fin N) (f : V → Fin N) : ℝ :=
  Real.exp (-1 * count S f c + mean S N / 2)

def high (c : Fin N) (f : V → Fin N) : ℝ :=
  Real.exp (1 * count univ f c + -(2 * mean (univ : Finset V) N))

theorem lower_average (hN : 0 < N) (S : Finset V) (c : Fin N) {D : ℝ} (hD : D ≤ mean S N) :
    (∑ f : V → Fin N, low S c f) ≤
      (N : ℝ)^Fintype.card V * Real.exp (-D/8) := by
  apply (exponential_average hN S c (-1) (mean S N / 2)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hb : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.exp_one_gt_d9]
  have hm : 0 ≤ mean S N := by unfold mean; positivity
  linarith only [hD, mul_le_mul_of_nonneg_right hb hm]

theorem upper_average (hN : 0 < N) (c : Fin N) {D : ℝ}
    (hD : D ≤ mean (univ : Finset V) N) :
    (∑ f : V → Fin N, high c f) ≤
      (N : ℝ)^Fintype.card V * Real.exp (-D/8) := by
  apply (exponential_average hN univ c 1 (-(2 * mean (univ : Finset V) N))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hb : Real.exp 1 ≤ 23/8 := by linarith [Real.exp_one_lt_d9]
  have hm : 0 ≤ mean (univ : Finset V) N := by unfold mean; positivity
  linarith only [hD, mul_le_mul_of_nonneg_right hb hm]

/-- A rational certificate only needs to bound the size of the row family.
No independence across rows or across the three samples is used. -/
theorem numerical {r D : ℝ} {n : ℕ} (hr : 1 ≤ r) (hn : (n:ℝ) ≤ r^2+r)
    (hD : 32 * Real.log (2*r) ≤ D) :
    3*(1+(n:ℝ))*Real.exp (-D/8) < 1 := by
  rw [neg_div,Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have hsq : 1 ≤ r^2 := by nlinarith
  have hpow : r^2 ≤ r^4 := by nlinarith [sq_nonneg (r^2-1)]
  calc
    _ < (2*r)^4 := by nlinarith
    _ = Real.exp ((4:ℕ)*Real.log (2*r)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)

def penalty (A : Finset (Finset V)) (c : Fin N) (f : V → Fin N) : ℝ :=
  high c f + ∑ S ∈ A, low S c f

lemma penalty_nonneg (A : Finset (Finset V)) (c : Fin N) (f : V → Fin N) :
    0 ≤ penalty A c f := by
  unfold penalty high low
  positivity

lemma penalty_sound {A : Finset (Finset V)} {c : Fin N} {f : V → Fin N}
    (h : penalty A c f < 1) :
    ((bucket f c).card:ℝ) ≤ 2*mean (univ : Finset V) N ∧
    ∀ S ∈ A, mean S N/2 ≤ ((S ∩ bucket f c).card:ℝ) := by
  have hhi : high c f < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (Finset.sum_nonneg
      (show ∀ S ∈ A, 0 ≤ low S c f by intros; unfold low; positivity))) h
  constructor
  · unfold high count at hhi
    rw [Real.exp_lt_one_iff, univ_inter] at hhi
    linarith
  · intro S hS
    have hl : low S c f ≤ ∑ T ∈ A, low T c f :=
      Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) hS
    have hl' := lt_of_le_of_lt (hl.trans (le_add_of_nonneg_left
      (show 0 ≤ high c f from (Real.exp_pos _).le))) h
    unfold low count at hl'
    rw [Real.exp_lt_one_iff] at hl'
    linarith

lemma penalty_average (hN : 0 < N) (A : Finset (Finset V)) (c : Fin N)
    {D : ℝ} (h0 : D ≤ mean (univ : Finset V) N) (hD : ∀ S ∈ A, D ≤ mean S N) :
    (∑ f : V → Fin N, penalty A c f) ≤
      (1+(A.card:ℝ))*((N : ℝ)^Fintype.card V * Real.exp (-D/8)) := by
  unfold penalty
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := univ) (t := A), add_mul, one_mul]
  apply add_le_add (upper_average hN c h0)
  apply le_trans (Finset.sum_le_sum fun s hs => lower_average hN s c (hD s hs))
  simp

/-- Three disjoint samples with all specified quotas. -/
theorem three (hN : 3 ≤ N) (A : Finset (Finset V)) {D : ℝ}
    (h0 : D ≤ mean (univ : Finset V) N) (hD : ∀ S ∈ A, D ≤ mean S N)
    (hsmall : 3*(1+(A.card:ℝ))*Real.exp (-D/8) < 1) :
    ∃ B : Fin 3 → Finset V, Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, ((B i).card:ℝ) ≤ 2*mean (univ : Finset V) N ∧
        ∀ S ∈ A, mean S N/2 ≤ ((S ∩ B i).card:ℝ) := by
  let tag : Fin 3 → Fin N := fun i => ⟨i.val,lt_of_lt_of_le i.isLt hN⟩
  let Ψ (f : V → Fin N) := ∑ i : Fin 3, penalty A (tag i) f
  have hp : 0 < N := by omega
  have hsum : (∑ f : V → Fin N, Ψ f) < ∑ _ : V → Fin N, (1:ℝ) := by
    unfold Ψ
    rw [Finset.sum_comm]
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => penalty_average hp A (tag i) h0 hD))
    rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_univ,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    push_cast
    linarith only [mul_lt_mul_of_pos_left hsmall
      (by positivity : 0 < (N:ℝ)^Fintype.card V)]
  obtain ⟨f,hf⟩ : ∃ f, Ψ f < 1 := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_le_sum (fun f _ => h f))) hsum
  refine ⟨fun i => bucket f (tag i), ?_, fun i => penalty_sound ?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have he := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
    exact hij (Fin.ext (congrArg (@Fin.val N) he))
  · exact lt_of_le_of_lt (Finset.single_le_sum
      (fun j _ => penalty_nonneg A (tag j) f) (mem_univ i)) hf

/-- The exact row shape needed by the graph construction. The vertices
index one neighbourhood each and one predecessor set per ordered pair. -/
theorem sample_rows (hN : 3 ≤ N) (hn : 1 ≤ Fintype.card V)
    (R : V → Finset V) (A : V → V → Finset V) {d : ℝ}
    (hR : ∀ v, 2*d ≤ mean (R v) N) (hA : ∀ x v, 2*d ≤ mean (A x v) N)
    (hd : 16*Real.log (2*(Fintype.card V:ℝ)) ≤ d) :
    ∃ B : Fin 3 → Finset V, Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, ((B i).card:ℝ) ≤ 2*mean (univ : Finset V) N ∧
        (∀ v, mean (R v) N / 2 ≤ ((R v ∩ B i).card:ℝ)) ∧
        (∀ x v, d ≤ ((A x v ∩ B i).card:ℝ)) := by
  let F := univ.image R ∪ (univ : Finset (V × V)).image fun z => A z.1 z.2
  have hc : F.card ≤ Fintype.card V ^ 2 + Fintype.card V := by
    apply (Finset.card_union_le _ _).trans
    apply le_trans (Nat.add_le_add card_image_le card_image_le)
    simp [pow_two, Nat.add_comm]
  have hs := numerical (show (1:ℝ) ≤ Fintype.card V by exact_mod_cast hn)
    (show (F.card:ℝ) ≤ (Fintype.card V:ℝ)^2+Fintype.card V by exact_mod_cast hc)
    (show 32*Real.log (2*(Fintype.card V:ℝ)) ≤ 2*d by linarith)
  have h0 : 2*d ≤ mean (univ : Finset V) N := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
    apply (hR v).trans
    unfold mean
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset_univ _)))
      (by positivity)
  have hF : ∀ S ∈ F, 2*d ≤ mean S N := by
    intro S hS
    rcases mem_union.mp hS with h|h
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact hR v
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h
      exact hA z.1 z.2
  obtain ⟨B,hpair,hb⟩ := three hN F h0 hF hs
  refine ⟨B,hpair,fun i => ⟨(hb i).1,?_,?_⟩⟩
  · intro v
    exact (hb i).2 _ (mem_union_left _ (mem_image_of_mem _ (mem_univ v)))
  · intro x v
    have hm : A x v ∈ F :=
      mem_union_right _ (mem_image.mpr ⟨(x,v),mem_univ _,rfl⟩)
    exact (show d ≤ mean (A x v) N/2 by linarith [hA x v]).trans ((hb i).2 _ hm)

end
end PrefixSelection.Sampling

end CyclePartitionProof
