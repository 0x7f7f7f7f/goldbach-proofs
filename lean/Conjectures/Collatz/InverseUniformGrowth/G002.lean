import Conjectures.Collatz.InverseUniformGrowth.G001
section
 
noncomputable section
namespace MathFind.Bridge

open Finset Real Ternary.Cover
open scoped Classical

def gapMass (d H N : ℕ) (ε : ℝ) (xs : Plan) (w : Word) : ℝ :=
  (((gaps 0 N xs).map fun g => S (bad d w) ε H g.1 g.2).sum : ℕ)

def closeEvent (d N : ℕ) (H : ℕ → ℕ) (L : ℕ) (ε δ u : ℝ) (w : Word) : Prop :=
  CloseAt (fun i => cover d (H i) N ε w) δ u L

def flag (d j h : ℕ) (x : ℤ) (w : Word) : ℝ :=
  if ones (w.take (h*d)) ≤ j then score j x w else 0

def selected (d j h : ℕ) (x : ℤ) (E : Word → Prop) : ℝ :=
  avg ((h+1)*d) (fun w => mark (E w) * flag d j h x w)

theorem selected_split (d j h : ℕ) (x : ℤ) (E : Word → Prop) :
    endpoint d j h x = selected d j h x (fun w => ¬E w) + selected d j h x E := by
  unfold selected
  rw [← avg_add]
  change avg _ (flag d j h x) = _
  apply congrArg (avg _)
  funext w
  by_cases h : E w <;> simp [mark,h]

def fixedGap (d N : ℕ) (H : ℕ → ℕ) (ε δ : ℝ) (i : ℕ) (xs : Plan)
    (w : Word) : Prop :=
  allowed d (H (i+1)) N ε xs w ∧ gapMass d (H i) N ε xs w ≤ δ * covered xs

def fixedCost (d j h : ℕ) (x : ℤ) (H : ℕ → ℕ) (ε δ : ℝ) (i : ℕ)
    (xs : Plan) (w : Word) : ℝ :=
  mark (fixedGap d ((h+1)*d) H ε δ i xs w) * |flag d j h x w|



 
def GapInput (d j h : ℕ) (x : ℤ) (H : ℕ → ℕ) (L : ℕ)
    (K : ℕ → ℝ) (ε δ c A : ℝ) : Prop :=
  ∀ i < L, ∀ xs, (∃ w, allowed d (H (i+1)) ((h+1)*d) ε xs w) →
    avg ((h+1)*d) (fixedCost d j h x H ε δ i xs) ≤
      2 * exp ((-c+A*δ)*covered xs) * K i ^ (xs.length+1)

 
theorem gap_pay {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {K : ℕ → ℝ} {ε δ c A : ℝ}
    (hc : 0 < c) (ha : A*δ ≤ c/8) (hk : ∀ i, 0 < K i)
    (hh : StrictMono H) (hr : ∀ i, log (K i) / (H (i+1) : ℝ) ≤ c/8)
    (hg : GapInput d j h x H L K ε δ c A)
    (i : ℕ) (hi : i<L) (xs : Plan) :
    avg ((h+1)*d) (fixedCost d j h x H ε δ i xs) ≤
      2 * K i * exp (-(3*c/4) * covered xs) := by
  by_cases hz : ∃ w, allowed d (H (i+1)) ((h+1)*d) ε xs w
  · refine (hg i hi xs hz).trans ?_
    obtain ⟨w,hl,_⟩ := hz
    have hs := threshold_price (hk i) hc.le
      ((Nat.zero_le _).trans_lt (hh (Nat.lt_succ_self i))) (hr i) hl
    have he : exp ((-c+A*δ)*covered xs) * exp (c/8*covered xs) ≤
        exp (-(3*c/4)*covered xs) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have ht := (mul_le_mul_of_nonneg_left hs
      (exp_pos ((-c+A*δ)*covered xs)).le).trans he
    rw [pow_succ]
    have hki := hk i
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht
      (by positivity : (0:ℝ) ≤ 2*K i))
  · have he : fixedCost d j h x H ε δ i xs = (fun _ => 0) := by
      funext w
      have h0 : ¬fixedGap d ((h+1)*d) H ε δ i xs w := fun hw => hz ⟨w,hw.1⟩
      simp [fixedCost,mark,h0]
    rw [he,avg_const]
    have hki := hk i
    positivity

def portion (d j h : ℕ) (x : ℤ) (H : ℕ → ℕ) (ε δ u : ℝ)
    (i : ℕ) (w : Word) : ℝ :=
  mark (∃ xs, fixedGap d ((h+1)*d) H ε δ i xs w ∧ u ≤ covered xs) * |flag d j h x w|

theorem portion_pay {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {K : ℕ → ℝ} {ε δ c A : ℝ}
    (hc : 0 < c) (ha : A*δ ≤ c/8) (he : 4*ε ≤ c/4) (hk : ∀ i, 0 < K i)
    (hh : StrictMono H) (hr : ∀ i, log (K i) / (H (i+1) : ℝ) ≤ c/8)
    (hg : GapInput d j h x H L K ε δ c A) (u : ℝ)
    (i : ℕ) (hi : i<L) :
    avg ((h+1)*d) (portion d j h x H ε δ u i) ≤
      4 * K i * exp (-(c/2) * u) := by
  let f := fun xs w =>
    mark (fixedGap d ((h+1)*d) H ε δ i xs w ∧ u ≤ covered xs) * |flag d j h x w|
  have hn : ∀ xs w, 0 ≤ f xs w := fun _ _ => mul_nonneg (mark_nonneg _) (abs_nonneg _)
  have hw (w : Word) (hz : portion d j h x H ε δ u i w ≠ 0) :
      ∃ xs, Legal (bad d w) (H (i+1)) 0 ((h+1)*d) xs ∧
        portion d j h x H ε δ u i w ≤ f xs w := by
    have ht : ∃ xs, fixedGap d ((h+1)*d) H ε δ i xs w ∧ u ≤ covered xs := by
      by_contra h0
      simp [portion,mark,h0] at hz
    obtain ⟨xs,hx,hu⟩ := ht
    have ht : ∃ ys, fixedGap d ((h+1)*d) H ε δ i ys w ∧ u ≤ covered ys := ⟨xs,hx,hu⟩
    exact ⟨xs,hx.1.1,by simp [portion,mark,f,ht,hx,hu]⟩
  have hb (xs : Plan) : avg ((h+1)*d) (f xs) ≤ 2*K i*exp (-(3*c/4) * covered xs) := by
    refine le_trans ?_ (gap_pay hc ha hk hh hr hg i hi xs)
    apply avg_mono
    intro w
    unfold f fixedCost mark
    by_cases ht : fixedGap d ((h+1)*d) H ε δ i xs w
    · by_cases hu : u ≤ (covered xs : ℝ) <;> simp [ht,hu]
    · simp [ht]
  have hs (xs : Plan) (w : Word) (hz : f xs w ≠ 0) :
      allowed d (H (i+1)) ((h+1)*d) ε xs w ∧ u ≤ covered xs := by
    have hx : fixedGap d ((h+1)*d) H ε δ i xs w ∧ u ≤ covered xs := by
      by_contra h0
      simp [f,mark,h0] at hz
    exact ⟨hx.1.1,hx.2⟩
  have hp : 0 ≤ 2*K i := mul_nonneg (by norm_num) (hk i).le
  have ht := avg_cover _ f hn hw (mul_nonneg hp (exp_pos _).le)
    (pay_plan hc he hp f hb hs)
  exact ht.trans_eq (by ring)

 
theorem close_bound {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {K : ℕ → ℝ} {ε δ c A : ℝ}
    (hc : 0 < c) (ha : A*δ ≤ c/8) (he : 4*ε ≤ c/4) (hk : ∀ i, 0 < K i)
    (hh : StrictMono H) (hr : ∀ i, log (K i) / (H (i+1) : ℝ) ≤ c/8)
    (hg : GapInput d j h x H L K ε δ c A) (u : ℝ) :
    |selected d j h x (closeEvent d ((h+1)*d) H L ε δ u)| ≤
      (∑ i ∈ range L, 4*K i) * exp (-(c/2) * u) := by
  unfold selected
  refine (avg_abs _ _).trans ?_
  have hn (w : Word) (i : ℕ) : 0 ≤ portion d j h x H ε δ u i w :=
    mul_nonneg (mark_nonneg _) (abs_nonneg _)
  have hm (w : Word) :
      |mark (closeEvent d ((h+1)*d) H L ε δ u w) * flag d j h x w| ≤
         ∑ i ∈ range L, portion d j h x H ε δ u i w := by
    by_cases ht : closeEvent d ((h+1)*d) H L ε δ u w
    · obtain ⟨i,hi,xs,hx,_,hu,hgaps⟩ := event_witness (ok := bad d w) (ε := ε)
        (a := 0) (b := (h+1)*d) (δ := δ) (u := u) (L := L)
        hh.monotone (Nat.zero_le _) ht
      have hw : ∃ ys, fixedGap d ((h+1)*d) H ε δ i ys w ∧ u ≤ covered ys :=
        ⟨xs,⟨hx,hgaps⟩,hu⟩
      refine le_trans ?_ (single_le_sum (fun i _ => hn w i) (mem_range.mpr hi))
      simp [portion,mark,ht,hw]
    · rw [show mark (closeEvent d ((h+1)*d) H L ε δ u w) = 0 by simp [mark,ht],
        zero_mul,abs_zero]
      exact sum_nonneg fun i _ => hn w i
  refine (avg_mono _ hm).trans ?_
  rw [avg_sum _ _ (portion d j h x H ε δ u),sum_mul]
  exact sum_le_sum fun i hi => portion_pay hc ha he hk hh hr hg u i (mem_range.mp hi)

end MathFind.Bridge
end
end

section
 
noncomputable section
namespace MathFind.Bridge
open Finset Real Ternary.Cover ApplegateLagarias
open scoped Classical

def cutoff (d j h : ℕ) (σ C : ℝ) := σ * (sizeLog d j h)^2 / C

def fee (d N : ℕ) (H : ℕ → ℕ) (L : ℕ) (ε δ u σ F : ℝ) (m : ℕ) :=
  exp (F*m) * avg N (fun w => mark
    (¬closeEvent d N H L ε δ u w ∧ σ*m ≤ cover d (H L) N ε w))


 
def Residual (d j h : ℕ) (x : ℤ) (H : ℕ → ℕ) (L : ℕ) (ε δ σ F C U : ℝ) : Prop :=
  let N := (h+1)*d
  let u := cutoff d j h σ C
  ∃ bins : Finset ℕ, (∀ m ∈ bins, (sizeLog d j h)^2 ≤ C*m) ∧
    |selected d (j+1) h x (fun w => ¬closeEvent d N H L ε δ u w)| ≤
      U + ∑ m ∈ bins, fee d N H L ε δ u σ F m

theorem fee_bound {d N L : ℕ} {H : ℕ → ℕ} {ε δ u σ F c : ℝ}
    (hc : 0 < c) (he : 4*ε ≤ c/4) (hd : 0 < δ) (hl : 0 < L)
    (hL : F+1 < c/2*σ*(1+δ)^L)
    (hp : ListProbability d (H 0) N ε c) (m : ℕ) (hm : u ≤ σ*m) :
    fee d N H L ε δ u σ F m ≤ 2*exp (-(m:ℝ)) := by
  have ht := cover_tail hc he hp ((1+δ)^L*(σ*m))
  unfold fee
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ ht) (exp_pos _).le).trans ?_
  · apply avg_mono
    intro w
    by_cases hh : ¬closeEvent d N H L ε δ u w ∧ σ*m ≤ cover d (H L) N ε w
    · have ha : (1+δ)^L*(σ*m) ≤ cover d (H 0) N ε w :=
        (complement (s := fun i => cover d (H i) N ε w) hd.le hl hm hh.2 hh.1).le
      simp [mark,hh,ha]
    · rw [show mark (¬closeEvent d N H L ε δ u w ∧ σ*m ≤ cover d (H L) N ε w) = 0
        by simp [mark,hh]]
      exact mark_nonneg _
  · rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hL.le (Nat.cast_nonneg (α := ℝ) m)]

theorem outside_bound {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {ε δ σ F c C U : ℝ}
    (hc : 0 < c) (he : 4*ε ≤ c/4) (hd : 0 < δ) (hl : 0 < L)
    (hL : F+1 < c/2*σ*(1+δ)^L) (hs : 0 < σ) (hC : 0 < C)
    (hp : ListProbability d (H 0) ((h+1)*d) ε c)
    (hb : Residual d j h x H L ε δ σ F C U) :
    |selected d (j+1) h x (fun w =>
      ¬closeEvent d ((h+1)*d) H L ε δ (cutoff d j h σ C) w)| ≤
      U + geoCost * decay d (1/(2*C)) (j,h) := by
  obtain ⟨bins,ht,hb⟩ := hb
  refine hb.trans (add_le_add_right ?_ _)
  refine le_trans ?_ (bins_decay bins hC ht)
  apply sum_le_sum
  intro m hm
  apply fee_bound hc he hd hl hL hp
  unfold cutoff
  rw [div_le_iff₀ hC]
  linarith only [mul_le_mul_of_nonneg_left (ht m hm) hs.le]


 
theorem stopped_of_inputs {d L : ℕ} {H : ℕ → ℕ} {K : ℕ → ℝ} {ε δ σ F c C A : ℝ}
    {U : ℕ × ℕ → ℝ} (hd : 0 < d) (hc : 0 < c) (he : 4*ε ≤ c/4)
    (hδ : 0 < δ) (hl : 0 < L) (hL : F+1 < c/2*σ*(1+δ)^L) (hs : 0 < σ)
    (hC : 0 < C) (ha : A*δ ≤ c/8) (hk : ∀ i, 0 < K i)
    (hh : StrictMono H) (hr : ∀ i, log (K i) / (H (i+1) : ℝ) ≤ c/8)
    (hp : ∀ h : ℕ, ListProbability d (H 0) ((h+1)*d) ε c)
    (hu : Summable U)
    (hb : ∀ j h : ℕ, ∀ x : ℤ, x ≡ 1 [ZMOD 3] →
      Residual d j h x H L ε δ σ F C (U (j,h)))
    (hg : ∀ j h : ℕ, ∀ x : ℤ, x ≡ 1 [ZMOD 3] →
      GapInput d (j+1) h x H L K ε δ c A) :
    StoppedSeries d := by
  apply series_of_two_bounds hd hu (by positivity : 0 < 1/(2*C))
    (by positivity : 0 < c*σ/(2*C)) geoCost (∑ i ∈ range L, 4*K i)
  intro j h x hx
  let u := cutoff d j h σ C
  rw [selected_split d _ h x (closeEvent d ((h+1)*d) H L ε δ u)]
  refine (abs_add_le _ _).trans (add_le_add
    (outside_bound hc he hδ hl hL hs hC (hp h) (hb j h x hx)) ?_)
  have ha' := close_bound hc ha he hk hh hr (hg j h x hx) u
  have heq : -(c/2)*u = -(c*σ/(2*C))*(sizeLog d j h)^2 := by
    unfold u cutoff
    ring
  rw [heq] at ha'
  exact ha'


 
def separatedCost (d j h : ℕ) (x : ℤ) (H J : ℕ) (ε A : ℝ) (xs : Plan) (w : Word) :=
  mark (allowed d J ((h+1)*d) ε xs w) *
  exp (-A * gapMass d H ((h+1)*d) ε xs w) * |flag d j h x w|

theorem fixed_to_gap {d j h L : ℕ} {x : ℤ} {H : ℕ → ℕ} {K : ℕ → ℝ}
    {ε δ c A : ℝ} (ha : 0 ≤ A)
    (hg : ∀ i < L, ∀ xs, (∃ w, allowed d (H (i+1)) ((h+1)*d) ε xs w) →
      avg ((h+1)*d) (separatedCost d j h x (H i) (H (i+1)) ε A xs) ≤
        2*exp (-c*covered xs)*K i^(xs.length+1)) :
    GapInput d j h x H L K ε δ c A := by
  intro i hi xs hx
  let N := (h+1)*d
  let f := separatedCost d j h x (H i) (H (i+1)) ε A xs
  have hh (w : Word) : fixedCost d j h x H ε δ i xs w ≤
      exp (A*δ*covered xs) * f w := by
    unfold fixedCost f separatedCost
    by_cases hw : fixedGap d N H ε δ i xs w
    · have hm : mark (fixedGap d N H ε δ i xs w) = 1 := by simp [mark,hw]
      have hn : mark (allowed d (H (i+1)) N ε xs w) = 1 := by simp [mark,hw.1]
      unfold N at hm hn
      rw [hm,hn,one_mul,one_mul,← mul_assoc,← exp_add]
      apply le_mul_of_one_le_left (abs_nonneg _)
      apply one_le_exp
      have hq := mul_le_mul_of_nonneg_left hw.2 ha
      unfold N at hq
      linarith
    · have hm : mark (fixedGap d N H ε δ i xs w) = 0 := by simp [mark,hw]
      unfold N at hm
      rw [hm,zero_mul]
      exact mul_nonneg (exp_pos _).le (mul_nonneg
        (mul_nonneg (mark_nonneg _) (exp_pos _).le) (abs_nonneg _))
  have hu := avg_mono N hh
  rw [avg_mul] at hu
  refine hu.trans (le_trans (mul_le_mul_of_nonneg_left (hg i hi xs hx) (exp_pos _).le) ?_)
  rw [show (-c+A*δ)*(covered xs:ℝ) = A*δ*covered xs + -c*covered xs by ring,exp_add]
  exact le_of_eq (by ring)

end MathFind.Bridge
end
end
