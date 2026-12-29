import Conjectures.TriangleLogSaving.Eu06.FlowChain
import Conjectures.TriangleLogSaving.Eu06.FlowMatch
import Conjectures.TriangleLogSaving.Ek02
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Classical
noncomputable section

namespace EU6.DFlow

variable {α : Type} {d : ℕ}

def balanced (H : Finset α) (l r : α → ℕ) (L R : ℕ → Color d) (j : Fin d) : Prop :=
  let U := H.filter fun e => L (l e) j = R (r e) j
  let V := H.filter fun e => L (l e) j ≠ R (r e) j
  ∀ v : ℕ, (U.filter fun e => l e = v).card = (V.filter fun e => l e = v).card ∧
    (U.filter fun e => r e = v).card = (V.filter fun e => r e = v).card

/- We use the unit-capacity circulation duality and fibre criterion of
jinyouzhi, Conjectures.TriangleLogSaving.Ek02 (6387b5851c). -/
private lemma dual (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d) (j : Fin d) :
    ∃ H ⊆ E, balanced H l r L R j ∧
      ∃ (f g : ℕ → ℝ) (c : α → ℝ), (∑ e ∈ E, c e) = (H.card : ℝ) ∧
        (∀ e, 0 ≤ c e) ∧ ∀ e, if L (l e) j = R (r e) j
          then f (l e) + 1 ≤ g (r e) + c e else g (r e) + 1 ≤ f (l e) + c e := by
  let eq (e : α) := L (l e) j = R (r e) j
  let a (e : α) := if eq e then (true,l e) else (false,r e)
  let b (e : α) := if eq e then (false,r e) else (true,l e)
  obtain ⟨H,hH,hbal,p,hp⟩ := EkJ.residual E a b (fun _ => 1) (EkJ.potential E)
  let U := H.filter eq
  let V := H.filter fun e => ¬eq e
  have weights (x y : ℕ → ℝ) :
      (∑ e ∈ U, (y (r e) - x (l e))) + (∑ e ∈ V, (x (l e) - y (r e))) = 0 := by
    let q (t : Bool × ℕ) := if t.1 then x t.2 else y t.2
    have hh := hbal q
    rw [←sum_filter_add_sum_filter_not H eq] at hh
    refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)) hh
    · intro e he
      simp [a,b,q,(mem_filter.mp he).2]
    · intro e he
      simp [a,b,q,(mem_filter.mp he).2]
  have hl : ∀ v, (U.filter fun e => l e = v).card = (V.filter fun e => l e = v).card := by
    apply (EkJ.balance U V l).mpr
    intro x
    have hh := weights x (fun _ => 0)
    simp only [zero_sub,sub_zero,sum_neg_distrib] at hh
    linarith only [hh]
  have hr : ∀ v, (U.filter fun e => r e = v).card = (V.filter fun e => r e = v).card := by
    apply (EkJ.balance U V r).mpr
    intro y
    have hh := weights (fun _ => 0) y
    simp only [zero_sub,sub_zero,sum_neg_distrib] at hh
    linarith only [hh]
  let c (e : α) := max (1 - (p (b e) - p (a e))) 0
  refine ⟨H,hH,fun v => ⟨hl v,hr v⟩,fun z => p (true,z),fun z => p (false,z),c,
    ?_,fun _ => le_max_right _ _,?_⟩
  · simpa only [sum_const,nsmul_eq_mul,mul_one] using hp
  · intro e
    have hle : 1 - (p (b e) - p (a e)) ≤ c e := le_max_left _ _
    change if eq e then _ else _
    split
    · rename_i h
      simp only [a,b,ite_eq_left h] at hle
      linarith only [hle]
    · rename_i h
      simp only [a,b,ite_eq_right h] at hle
      linarith only [hle]

private lemma labels (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d) (M : ℝ)
    (small : ∀ j, ∀ H ⊆ E, balanced H l r L R j → (H.card : ℝ) ≤ M) :
    ∃ (f g : Fin d → ℕ → ℝ) (q : α → ℝ), (∀ e, 0 ≤ q e) ∧
      (∑ e ∈ E, q e) ≤ d * M ∧
      ∀ e j, let v := bits (L (l e)) (R (r e))
             signValue v f j (l e) + 1 ≤ signValue v g j (r e) + q e := by
  have hh (j : Fin d) :
      ∃ (f g : ℕ → ℝ) (c : α → ℝ), (∑ e ∈ E, c e) ≤ M ∧
        (∀ e, 0 ≤ c e) ∧ ∀ e, if L (l e) j = R (r e) j
          then f (l e) + 1 ≤ g (r e) + c e else g (r e) + 1 ≤ f (l e) + c e := by
    obtain ⟨H,hH,hb,f,g,c,hc,hn,h⟩ := dual E l r L R j
    exact ⟨f,g,c,hc.trans_le (small j H hH hb),hn,h⟩
  choose f g c hc hn h using hh
  let q (e : α) := ∑ j, c j e
  refine ⟨f,g,q,fun e => sum_nonneg fun j _ => hn j e,?_,?_⟩
  · unfold q
    rw [sum_comm]
    exact (sum_le_sum (s := univ) (fun j _ => hc j)).trans_eq (by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])
  · intro e j
    have hq : c j e ≤ q e :=
      single_le_sum (f := fun k => c k e) (fun k _ => hn k e) (mem_univ j)
    have he := h j e
    by_cases hs : L (l e) j = R (r e) j
    · simp only [signValue,bits,decide_eq_true hs,ite_true,ite_eq_left hs] at he ⊢
      exact he.trans (add_le_add_right hq _)
    · simp only [signValue,bits,decide_eq_false hs,ite_false,ite_eq_right hs,
        Bool.false_eq_true] at he ⊢
      linarith only [he,hq]

private lemma signOpp (v : Color d) (f : Fin d → ℕ → ℝ) (j : Fin d) (x : ℕ) :
    signValue (opposite v) f j x = - signValue v f j x := by
  cases e : v j <;> simp [signValue,opposite,e]

private lemma cover (hd : 0 < d) (E : Finset α) (l r : α → ℕ) (L R : ℕ → Color d)
    (b : ℝ) (h : Reg E l r L R b) (u v : Color d) (f g : Fin d → ℕ → ℝ) (q : α → ℝ)
    (hn : ∀ e, 0 ≤ q e) (hg : ∀ e j, let w := bits (L (l e)) (R (r e))
        signValue w f j (l e) + 1 ≤ signValue w g j (r e) + q e) :
    ∃ W : Finset (Finset α), W.card ≤ ⌊3 * (K d * (K d * b))⌋₊ ∧
      (∀ t ∈ W, t ⊆ part E l r L R u ∧ Chain v (fun j x => f j (l x)) t) ∧
      ((part E l r L R u \ W.biUnion id).card : ℝ) ≤ 2 * ∑ e ∈ E, q e := by
  obtain ⟨D,hD,a,c,p,hai,hci,hpi,he,hcount⟩ := connect E l r L R b h u v
  let debt (x : α) := q (a x) + q (c x)
  let F (j : Fin d) (x : α) := f j (l x)
  have hstep : ∀ x ∈ D, ∀ j, signValue v F j x + 1 ≤ signValue v F j (p x) + debt x := by
    intro x hx j
    obtain ⟨ha,hc,_,ea,ec,ep⟩ := he x hx
    have A := hg (a x) j
    have C := hg (c x) j
    dsimp only at A C
    rw [(mem_filter.mp ha).2,ea] at A
    rw [(mem_filter.mp hc).2,signOpp,signOpp,ec] at C
    change signValue v f j (l x) + 1 ≤ signValue v f j (l (p x)) + (q (a x) + q (c x))
    rw [ep]
    linarith only [A,C]
  obtain ⟨W,hw,hchain,hcost⟩ := chainCover hd v F _ D p debt hD
    (fun x hx => (he x hx).2.2.1) hpi (fun x _ => add_nonneg (hn _) (hn _)) hstep
  refine ⟨W,hw.trans (Nat.le_floor ?_),hchain,hcost.trans ?_⟩
  · rw [Nat.cast_sub (card_le_card hD)]
    exact hcount
  · have budget (z : α → α) (hi : Set.InjOn z ↑D) (hz : ∀ x ∈ D, z x ∈ E) :
        (∑ x ∈ D, q (z x)) ≤ ∑ e ∈ E, q e := by
      rw [←sum_image hi]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hz) (fun e _ _ => hn e)
    unfold debt
    rw [sum_add_distrib,two_mul]
    exact add_le_add (budget a hai (fun x hx => (mem_filter.mp (he x hx).1).1))
      (budget c hci (fun x hx => (mem_filter.mp (he x hx).2.1).1))

private lemma growth (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧
      K d * ((3 * (K d * (K d * (m : ℝ)^(1-1/20000:ℝ)))) *
        (m : ℝ)^(1/100000:ℝ)) < m := by
  let B := 3 * K d ^ 3
  have he : 0 < (1/20000 - 1/100000 : ℝ) := by norm_num
  have hh := ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop B)
  filter_upwards [hh,eventually_gt_atTop 0] with m hm hm0
  have p : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  change B < (m : ℝ)^(1/20000 - 1/100000 : ℝ) at hm
  refine ⟨hm0,?_⟩
  calc
    _ = B * ((m : ℝ)^(1-1/20000:ℝ) * (m : ℝ)^(1/100000:ℝ)) := by unfold B; ring
    _ < (m : ℝ)^(1/20000 - 1/100000:ℝ) *
          ((m : ℝ)^(1-1/20000:ℝ) * (m : ℝ)^(1/100000:ℝ)) :=
        mul_lt_mul_of_pos_right hm (by positivity)
    _ = _ := by
      rw [←Real.rpow_add p,←Real.rpow_add p,
        show (1/20000 - 1/100000 + (1-1/20000+1/100000) : ℝ) = 1 by norm_num,
        Real.rpow_one]

end EU6.DFlow

namespace EU6

open DFlow

set_option maxHeartbeats 600000 in
theorem flow : Flow := by
  intro d η hd hη hent
  have hk := Kpos d
  let δ := η / (2 * (d:ℝ) * K d)
  have hp : 0 < 2 * (d:ℝ) * K d := by positivity
  have hδ : 0 < δ := div_pos hη hp
  refine ⟨δ,hδ,?_⟩
  filter_upwards [DFlow.growth d] with m hm
  intro α E l r L R hmE hreg
  by_contra hno
  let b := (m:ℝ)^(1-1/20000:ℝ)
  let B := 3 * (K d * (K d * b))
  have hnB : 0 ≤ B := by unfold B b; positivity
  have hsmall : ∀ j, ∀ H ⊆ E, balanced H l r L R j → (H.card : ℝ) ≤ δ * m := by
    intro j H hH hbal
    exact le_of_not_gt fun hh => hno ⟨j,H,hH,hh.le,hbal⟩
  obtain ⟨f,g,q,hq,hcost,hstep⟩ := DFlow.labels E l r L R (δ * m) hsmall
  obtain ⟨u,hbig⟩ := bigPart E l r L R
  let S := part E l r L R u
  rw [hmE] at hbig
  change (m:ℝ) ≤ K d * S.card at hbig
  have hne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero] at hbig
    exact (Nat.cast_pos.mpr hm.1).not_ge hbig
  have hbudget : 2 * (∑ e ∈ E, q e) ≤ η * S.card := by
    calc
      _ ≤ 2 * ((d:ℝ) * (δ * m)) := mul_le_mul_of_nonneg_left hcost (by norm_num)
      _ ≤ 2 * ((d:ℝ) * (δ * (K d * S.card))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbig hδ.le) (Nat.cast_nonneg _)) (by norm_num)
      _ = (δ * (2 * (d:ℝ) * K d)) * S.card := by ring
      _ = _ := by rw [show δ * (2 * (d:ℝ) * K d) = η from div_mul_cancel₀ _ hp.ne']
  have hs : (S.card : ℝ) ≤ (⌊B⌋₊ : ℝ) * (S.card : ℝ)^(1/100000:ℝ) := by
    apply hent S (fun j x => f j (l x)) ⌊B⌋₊ hne
    intro v
    obtain ⟨W,hw,ht,hc⟩ := DFlow.cover hd E l r L R b hreg u v f g q hq hstep
    exact ⟨W,hw,ht,hc.trans hbudget⟩
  have hSm : (S.card : ℝ) ≤ m := by
    exact_mod_cast ((card_filter_le E _).trans_eq hmE : S.card ≤ m)
  have hfin : (S.card : ℝ) ≤ B * (m : ℝ)^(1/100000:ℝ) := hs.trans
    (mul_le_mul (Nat.floor_le hnB) (Real.rpow_le_rpow (Nat.cast_nonneg _) hSm (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hnB)
  exact hm.2.not_ge (hbig.trans (mul_le_mul_of_nonneg_left hfin hk.le))

end EU6
