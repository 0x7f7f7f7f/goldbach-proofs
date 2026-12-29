import Conjectures.TriangleLogSaving.Hd01.IntegerSteps
import Conjectures.TriangleLogSaving.Hd01.Reserve

-- IntStep
section
/-! Preserve every cell, all heavily represented labels, and every settled value. -/
open Finset
open scoped Classical
noncomputable section
namespace HD01.Rounding

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem step {T : Finset α} {k : α → β} {x : α → ℝ}
    (l : Fin 4 → α → γ) (W : α → ℝ) (hx : ∀ e ∈ T, |x e| ≤ 1)
    (hk : ∀ b, ∑ e ∈ fiber T k b, x e = 0)
    (hf : 0 < (floating T x).card) :
    ∃ y : α → ℝ, (∀ e ∈ T, |y e| ≤ 1) ∧ (∀ e ∈ T, fixed (x e) → y e = x e) ∧
      (∀ b, ∑ e ∈ fiber T k b, y e = 0) ∧
      (∀ i a, 9 ≤ (fiber (floating T x) (l i) a).card →
        (∑ e ∈ fiber T (l i) a, y e) = ∑ e ∈ fiber T (l i) a, x e) ∧
      (∑ e ∈ T, x e * W e) ≤ ∑ e ∈ T, y e * W e ∧
      (floating T y).card < (floating T x).card := by
  let F := floating T x
  obtain ⟨d,h0,hne,hz,hpos⟩ := oriented F (rows T F k l) (few_rows l hk hf) T W
  obtain ⟨t,ht,hy,hlt⟩ := move hx h0 hne
  let y := fun e => x e + t*d e
  have eq (e : α) (he : e ∉ F) : y e = x e := by simp [y,h0 e he]
  have same (A : Finset α) (hA : A ∈ rows T F k l) :
      (∑ e ∈ A, y e) = ∑ e ∈ A, x e := by
    simp only [y,sum_add_distrib,← mul_sum,hz A hA,mul_zero,add_zero]
  refine ⟨y,hy,?_,?_,?_,?_,hlt⟩
  · intro e _ he
    exact eq e (fun h => (mem_filter.mp h).2 he)
  · intro b
    rw [← hk b]
    by_cases hb : b ∈ F.image k
    · exact same _ (mem_union_left _ (mem_image_of_mem _ hb))
    refine sum_congr rfl fun e he => eq e ?_
    intro h
    exact hb (mem_image.mpr ⟨e,h,(fiber_ok.mp he).2⟩)
  · intro i a ha
    apply same
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_image_of_mem _ (heavy_ok ha)⟩)
  · simp only [y,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg ht.le hpos)

omit [DecidableEq α] in
theorem small_error {T : Finset α} {x y : α → ℝ} (f : α → γ) (a : γ)
    (hs : (fiber (floating T x) f a).card ≤ 8)
    (hx : ∀ e ∈ T, |x e| ≤ 1) (hy : ∀ e ∈ T, |y e| ≤ 1)
    (heq : ∀ e ∈ T, fixed (x e) → y e = x e) :
    |(∑ e ∈ fiber T f a, y e) - (∑ e ∈ fiber T f a, x e)| ≤ 16 := by
  let A := fiber T f a
  let B := fiber (floating T x) f a
  have hba : B ⊆ A := fun _ h => fiber_ok.mpr
    ⟨(mem_filter.mp (fiber_ok.mp h).1).1,(fiber_ok.mp h).2⟩
  have h : (∑ e ∈ B, (y e - x e)) = ∑ e ∈ A, (y e - x e) := by
    apply sum_subset hba
    intro e ha hb
    obtain ⟨ht,he⟩ := fiber_ok.mp ha
    exact sub_eq_zero.mpr (heq e ht (of_not_not fun hn =>
      hb (fiber_ok.mpr ⟨mem_filter.mpr ⟨ht,hn⟩,he⟩)))
  rw [← sum_sub_distrib,← h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ B, (2:ℝ) := sum_le_sum fun e he => by
      have ht := (fiber_ok.mp (hba he)).1
      exact (abs_sub _ _).trans (by linarith only [hy e ht,hx e ht])
    _ ≤ 16 := by
      rw [sum_const,nsmul_eq_mul]
      have hn : (B.card:ℝ) ≤ 8 := by exact_mod_cast hs
      linarith

end HD01.Rounding
end
end

-- IntRound
section
/-!
Round within each cell. A label is preserved as long as it contains
at least nine moving entries. Thereafter at most eight entries can
move at all, each by at most two.
-/
open Finset
open scoped Classical
noncomputable section
namespace HD01.Rounding

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem rounding (T : Finset α) (k : α → β) (l : Fin 4 → α → γ) (W : α → ℝ)
    (n : ℕ) (x : α → ℝ) (hn : (floating T x).card ≤ n)
    (hx : ∀ e ∈ T, |x e| ≤ 1)
    (hk : ∀ b, ∑ e ∈ fiber T k b, x e = 0) :
    ∃ y : α → ℝ, (∀ e ∈ T, |y e| ≤ 1) ∧ (∀ e ∈ T, fixed (x e) → y e = x e) ∧
      (∀ e ∈ T, fixed (y e)) ∧ (∀ b, ∑ e ∈ fiber T k b, y e = 0) ∧
      (∀ i a, |(∑ e ∈ fiber T (l i) a, y e) - (∑ e ∈ fiber T (l i) a, x e)| ≤ 16) ∧
      (∑ e ∈ T, x e * W e) ≤ ∑ e ∈ T, y e * W e := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hf : 0 < (floating T x).card
    · obtain ⟨z,hz,hzx,hzk,hzl,hzw,hl⟩ := step l W hx hk hf
      obtain ⟨y,hy,hyz,hyf,hyk,hyl,hyw⟩ := ih _ (hl.trans_le hn) z le_rfl hz hzk
      have he : ∀ e ∈ T, fixed (x e) → y e = x e := by
        intro e he h
        have h' := hzx e he h
        exact (hyz e he (h'.symm ▸ h)).trans h'
      refine ⟨y,hy,he,hyf,hyk,?_,hzw.trans hyw⟩
      intro i a
      by_cases hh : 9 ≤ (fiber (floating T x) (l i) a).card
      · rw [← hzl i a hh]
        exact hyl i a
      · exact small_error _ _ (Nat.le_of_lt_succ (not_le.mp hh)) hx hy he
    · refine ⟨x,hx,fun _ _ _ => rfl,?_,hk,fun _ _ => by norm_num,le_rfl⟩
      intro e he
      by_contra h
      exact hf (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,h⟩⟩)

theorem integer_table (T : Finset α) (k : α → β) (l : Fin 4 → α → γ)
    (W x : α → ℝ) (hx : ∀ e ∈ T, |x e| ≤ 1)
    (hk : ∀ b, (∑ e ∈ T, if k e = b then x e else 0) = 0)
    (hl : ∀ i a, (∑ e ∈ T, if l i e = a then x e else 0) = 0) :
    ∃ z : α → ℤ, (∀ e ∈ T, |z e| ≤ 1) ∧
      (∀ b, (∑ e ∈ T, if k e = b then z e else 0) = 0) ∧
      (∀ i a, |∑ e ∈ T, if l i e = a then z e else 0| ≤ 16) ∧
      (∑ e ∈ T, x e * W e) ≤ ∑ e ∈ T, (z e:ℝ) * W e := by
  obtain ⟨y,hy,_,hf,hyk,hyl,hyw⟩ :=
    rounding T k l W _ x le_rfl hx (by simpa only [fiber,sum_filter] using hk)
  choose! z hz using hf
  have he {δ : Type} [DecidableEq δ] (f : α → δ) (b : δ) :
      (∑ e ∈ fiber T f b, y e) = (↑(∑ e ∈ T, if f e = b then z e else 0) : ℝ) := by
    rw [fiber,← sum_filter,Int.cast_sum]
    exact sum_congr rfl fun e h => hz e (mem_filter.mp h).1
  refine ⟨z,?_,?_,?_,?_⟩
  · intro e h
    have hh := hy e h
    rw [hz e h] at hh
    exact_mod_cast hh
  · intro b
    have hh := hyk b
    rw [he] at hh
    exact_mod_cast hh
  · intro i a
    have hh := hyl i a
    rw [he,fiber,sum_filter,hl,sub_zero] at hh
    exact_mod_cast hh
  · exact hyw.trans_eq (sum_congr rfl fun e h => by rw [hz e h])

end HD01.Rounding
end
end

-- IntRepair
section
/-! Integer rounding and one use of the disjoint repair pool. -/
open Finset
open scoped Classical
noncomputable section
namespace HD01.Rounding

variable {α : Type} [DecidableEq α] {S T : Finset α}
    {l : Fin 4 → α → ℕ × ℕ} {b : Fin 4 → ℕ × ℕ → ℕ × ℕ} {D : ℕ}

theorem repair_loss (ht : T ⊆ S) (W : α → ℝ) (x : α → ℤ)
    (hb : ∀ e ∈ S, W e = 0 ∨ W e = 1) (hx : ∀ e ∈ S, |x e| ≤ 1)
    (hd : ((S \ T).filter (fun e => x e ≠ 0)).card ≤ D) :
    (∑ e ∈ T, (x e:ℝ)*W e) ≤ (∑ e ∈ S, (x e:ℝ)*W e) + D := by
  let A := (S \ T).filter (fun e => x e ≠ 0)
  have h : ∑ e ∈ A, ((x e:ℝ)*W e) = ∑ e ∈ S \ T, ((x e:ℝ)*W e) := by
    rw [sum_filter]
    exact sum_congr rfl fun e _ => by by_cases h : x e = 0 <;> simp [h]
  have hu : -(D:ℝ) ≤ ∑ e ∈ A, ((x e:ℝ)*W e) := by
    calc
      _ ≤ -(A.card:ℝ) := neg_le_neg (Nat.cast_le.mpr hd)
      _ = ∑ _e ∈ A, (-1:ℝ) := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun e he => by
        have hS : e ∈ S := (mem_sdiff.mp (mem_filter.mp he).1).1
        have hxe : (-1:ℝ) ≤ x e := by exact_mod_cast (abs_le.mp (hx e hS)).1
        rcases hb e hS with hw|hw
        · norm_num [hw]
        · simpa only [hw,mul_one] using hxe
  rw [h] at hu
  linarith only [hu, sum_sdiff ht (f := fun e => (x e:ℝ)*W e)]

theorem repaired (ht : T ⊆ S) (hr : Res.Repairs S T l b D)
    (W x : α → ℝ) (hb : ∀ e ∈ S, W e = 0 ∨ W e = 1)
    (hx : ∀ e ∈ T, |x e| ≤ 1)
    (hl : ∀ i a, (∑ e ∈ T, if l i e = a then x e else 0) = 0)
    (hk : ∀ t : Fin 4 → ℕ × ℕ,
      (∑ e ∈ T, if (fun i => b i (l i e)) = t then x e else 0) = 0) :
    ∃ y : α → ℤ, (∀ e ∈ S, |y e| ≤ 1) ∧
      (∀ i a, (∑ e ∈ S, if l i e = a then y e else 0) = 0) ∧
      (∑ e ∈ T, x e * W e) ≤ (∑ e ∈ S, (y e:ℝ)*W e) + D := by
  obtain ⟨z,hz,hkz,hlz,hw⟩ := integer_table T (fun e i => b i (l i e)) l W x hx hk hl
  obtain ⟨y,hyz,hy,hy',hd⟩ := hr z hz hkz hlz
  refine ⟨y,hy,hy',hw.trans ?_⟩
  refine le_trans ?_ (repair_loss ht W y hb hy hd)
  exact le_of_eq (sum_congr rfl fun e he => by rw [hyz e he])

omit [DecidableEq α] in
theorem best {F : Finset (ℕ × ℕ)} (J : ℕ) {ρ : ℝ}
    (hp : 0 < ρ * S.card) (hc : F.card ≤ J) (p : ℕ × ℕ → ℝ)
    (hs : ρ * S.card / 80 ≤ ∑ a ∈ F, p a) :
    ∃ a ∈ F, ρ * S.card ≤ 80 * (J:ℝ) * p a := by
  have hF : F.Nonempty := by
    by_contra! he
    simp only [he,sum_empty] at hs
    linarith
  obtain ⟨a,ha,hmax⟩ := exists_max_image F p hF
  have h : ρ * S.card / 80 ≤ (F.card:ℝ)*p a := by
    refine hs.trans ((sum_le_sum hmax).trans ?_)
    rw [sum_const,nsmul_eq_mul]
  have hpa : 0 ≤ p a := by
    by_contra! hne
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) F.card) hne.le]
  have h' := h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hpa)
  exact ⟨a,ha,by linarith⟩

end HD01.Rounding
end
end
