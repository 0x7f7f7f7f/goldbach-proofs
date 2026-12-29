import Conjectures.PaperProblems.CycleEdgeBudget.EGSharp.SampleSpec

namespace CyclePartitionProof

/-!
# Quadratic growth for surviving distance balls

The residual neighborhood function stays on the original vertex type.
Here q/2 is the surviving expansion and t bounds the surviving order.
-/

open Finset

namespace EGSharp.Dynamic

variable {V : Type*} [DecidableEq V]

/-- The rows also control vertices outside the surviving set. -/
structure Wide (A : Finset V) (N : V → Finset V) (q : ℝ) : Prop where
  sub : ∀ v, N v ⊆ A
  large : ∀ v, q/2 ≤ ((N v).card : ℝ)
  cut : ∀ X : Finset V, X ⊆ A → 2*X.card ≤ A.card →
    (q/2)*(X.card : ℝ) ≤ ∑ v ∈ X, ((N v \ X).card : ℝ)

def ball (N : V → Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | i+1 => ball N x i ∪ (ball N x i).biUnion N

variable {A : Finset V} {N : V → Finset V} {q : ℝ} {x y : V}

theorem ball_next (N : V → Finset V) (x : V) (i : ℕ) :
    ball N x i ⊆ ball N x (i+1) := by
  rw [ball]
  exact subset_union_left

private theorem ball_row {i : ℕ} {v : V} (hv : v ∈ ball N x i) :
    N v ⊆ ball N x (i+1) := by
  intro w hw
  rw [ball]
  exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hw⟩)

private theorem Wide.sub_ball (h : Wide A N q) (hx : x ∈ A) (i : ℕ) :
    ball N x i ⊆ A := by
  induction i with
  | zero => simpa [ball] using hx
  | succ i ih =>
    intro v hv
    rw [ball,mem_union] at hv
    rcases hv with hv | hv
    · exact ih hv
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hv
    exact h.sub u hu

/-- Each crossing edge uses one vertex in each of two consecutive layers. -/
private theorem Wide.layer_bound (h : Wide A N q) (hx : x ∈ A) (i : ℕ)
    (hh : 2*(ball N x (i+1)).card ≤ A.card) :
    (q/2)*((ball N x (i+1)).card : ℝ) ≤
      (((ball N x (i+1)).card : ℝ) - (ball N x i).card) *
      (((ball N x (i+2)).card : ℝ) - (ball N x (i+1)).card) := by
  let B := ball N x i
  let X := ball N x (i+1)
  let Y := ball N x (i+2)
  have hB : B ⊆ X := ball_next N x i
  have hX : X ⊆ Y := ball_next N x (i+1)
  have h0 (v : V) (hv : v ∈ B) : N v \ X = ∅ :=
    sdiff_eq_empty_iff_subset.mpr (ball_row hv)
  have hsum : (q/2)*(X.card : ℝ) ≤ ((X \ B).card : ℝ)*(Y \ X).card := by
    calc
      _ ≤ ∑ v ∈ X, ((N v \ X).card : ℝ) := h.cut X (h.sub_ball hx _) hh
      _ = ∑ v ∈ X \ B, ((N v \ X).card : ℝ) := by
        refine (sum_subset sdiff_subset fun v hv hn => ?_).symm
        have hvB : v ∈ B := by
          by_contra hnot
          exact hn (mem_sdiff.mpr ⟨hv,hnot⟩)
        simp [h0 v hvB]
      _ ≤ ∑ _ ∈ X \ B, ((Y \ X).card : ℝ) := by
        refine sum_le_sum fun v hv => Nat.cast_le.mpr (card_le_card ?_)
        exact sdiff_subset_sdiff (ball_row (mem_sdiff.mp hv).1) Subset.rfl
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [card_sdiff_of_subset hB,card_sdiff_of_subset hX,
    Nat.cast_sub (card_le_card hB),Nat.cast_sub (card_le_card hX)] at hsum
  exact hsum

/-- A two-layer increase dominates the next square, by AM-GM. -/
private theorem growth_step {a b c q j : ℝ} (hq : 0 < q) (hj : 0 ≤ j)
    (hab : a ≤ b) (hg : q/2*b ≤ (b-a)*(c-b))
    (ha : (q/2)*(j+1)^2 ≤ a) :
    (q/2)*(j+2)^2 ≤ c := by
  have hmul : (q/2)*a ≤ (b-a)*(c-b-q/2) := by linarith only [hg]
  have hpos : 0 < (q/2)*a :=
    mul_pos (by linarith) ((by positivity : 0 < (q/2)*(j+1)^2).trans_le ha)
  have hsecond : 0 < c-b-q/2 :=
    pos_of_mul_pos_right (hpos.trans_le hmul) (sub_nonneg.mpr hab)
  have hs : (q*(j+1))^2 ≤ (c-a-q/2)^2 := by
    linarith only [mul_le_mul_of_nonneg_left ha hq.le,hmul,
      sq_nonneg ((b-a)-(c-b-q/2))]
  have hdiff : q*(j+1) ≤ c-a-q/2 :=
    (sq_le_sq₀ (by positivity) (by linarith : 0 ≤ c-a-q/2)).mp hs
  linarith only [hdiff,ha]

private theorem Wide.quadratic (h : Wide A N q) (hx : x ∈ A) (hq : 0 < q)
    (j : ℕ) (hh : 2*(ball N x (2*j+1)).card ≤ A.card) :
    (q/2)*((j : ℝ)+1)^2 ≤ (ball N x (2*j+1)).card := by
  induction j with
  | zero =>
    have hrow : N x ⊆ ball N x 1 := ball_row (by simp [ball] : x ∈ ball N x 0)
    simpa using (h.large x).trans (Nat.cast_le.mpr (card_le_card hrow))
  | succ j ih =>
    let i := 2*j+1
    have h1 := card_le_card (ball_next N x i)
    have h2 : (ball N x (i+1)).card ≤ (ball N x (i+2)).card :=
      card_le_card (ball_next N x (i+1))
    have hid : 2*j.succ+1=i+2 := by unfold i; omega
    rw [hid] at hh
    have hm : 2*(ball N x (i+1)).card ≤ A.card := (Nat.mul_le_mul_left _ h2).trans hh
    have hi : 2*(ball N x i).card ≤ A.card := (Nat.mul_le_mul_left _ h1).trans hm
    rw [hid,Nat.cast_succ,show (j:ℝ)+1+1=j+2 by ring]
    exact growth_step hq (Nat.cast_nonneg j) (Nat.cast_le.mpr h1)
      (h.layer_bound hx i hm) (ih hi)

noncomputable def radius (t : ℕ) (q : ℝ) := 2*⌊Real.sqrt ((t:ℝ)/q)⌋₊ + 1

private theorem Wide.majority (h : Wide A N q) (hx : x ∈ A) (hq : 0 < q)
    {t : ℕ} (ht : A.card ≤ t) :
    A.card < 2*(ball N x (radius t q)).card := by
  by_contra! hh
  let j := ⌊Real.sqrt ((t:ℝ)/q)⌋₊
  have h1 := h.quadratic hx hq j hh
  have h2 : 2*((ball N x (2*j+1)).card:ℝ) ≤ t := by
    exact_mod_cast (show 2*(ball N x (2*j+1)).card ≤ t from hh.trans ht)
  have h3 : Real.sqrt ((t:ℝ)/q) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hs := pow_lt_pow_left₀ h3 (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at hs
  have h4 := mul_lt_mul_of_pos_left hs hq
  rw [mul_div_cancel₀ _ hq.ne'] at h4
  linarith only [h1,h2,h4]

theorem Wide.meet (h : Wide A N q) (hx : x ∈ A) (hy : y ∈ A) (hq : 0 < q)
    {t : ℕ} (ht : A.card ≤ t) :
    ∃ v, v ∈ ball N x (radius t q) ∧ v ∈ ball N y (radius t q) := by
  have h1 := h.majority hx hq ht
  have h2 := h.majority hy hq ht
  obtain ⟨v,hv⟩ := inter_nonempty_of_card_lt_card_add_card
    (h.sub_ball hx (radius t q)) (h.sub_ball hy (radius t q)) (by omega)
  exact ⟨v,mem_inter.mp hv⟩

theorem radius_bound (t : ℕ) {q L : ℝ} (hL : 4*Real.sqrt ((t:ℝ)/q)+4 ≤ L) :
    2*radius t q+2 ≤ ⌊L⌋₊ := by
  apply Nat.le_floor
  unfold radius
  push_cast
  linarith only [hL,Nat.floor_le (Real.sqrt_nonneg ((t:ℝ)/q))]

end EGSharp.Dynamic

end CyclePartitionProof
