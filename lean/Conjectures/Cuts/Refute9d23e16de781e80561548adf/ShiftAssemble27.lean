import Conjectures.Cuts.Refute9d23e16de781e80561548adf.ShiftHat27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.ShiftFar27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.ShiftBothChord

open Finset MeasureTheory ComplexConjugate
open scoped ContDiff

namespace P61.Base.ShiftHat
noncomputable section

variable (B : Base)

def freq (i : ℕ × ℤ) : ℝ := B.lam i / B.q
def step (ℓ : ℕ) : ℝ := B.q / B.α ^ ℓ
def signed (i : ℕ × ℤ) : ℤ := (-1) ^ i.1 * i.2

theorem step_pos (ℓ : ℕ) : 0 < step B ℓ := div_pos B.q_pos (pow_pos B.alpha_pos _)

theorem freq_step (i : ℕ × ℤ) (ℓ : ℕ) :
    freq B i * step B ℓ = B.lam i / B.α ^ ℓ := by
  unfold freq step
  rw [← mul_div_assoc, div_mul_cancel₀ _ B.q_pos.ne']

theorem freq_own_step (i : ℕ × ℤ) :
    freq B i * step B i.1 = signed i := by
  rw [freq_step, lam, neg_pow]
  unfold signed
  push_cast
  have ha := B.alpha_pos
  field_simp

def gridSize (E : Finset (ℕ × ℤ)) := 2 * E.sup (fun i => i.2.natAbs) + 1

theorem gridSize_pos (E : Finset (ℕ × ℤ)) : 0 < gridSize E := Nat.succ_pos _

variable {E : Finset (ℕ × ℤ)} {i t : ℕ × ℤ}

theorem signed_bound (hi : i ∈ E) : |signed i| ≤ ((E.sup (fun t => t.2.natAbs) : ℕ) : ℤ) := by
  rw [signed, abs_mul, abs_neg_one_pow, one_mul, ← Int.natCast_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun t : ℕ × ℤ => t.2.natAbs) hi)

theorem target_zero (hi : i ∈ E) (ht : t ∈ E) (hne : t ≠ i) (h : i.1 = t.1) :
    (Table.grid (gridSize E) (step B i.1) 0).symbol (freq B t - freq B i) = 0 := by
  have hk : signed t - signed i ≠ 0 := by
    rw [signed, signed, h, ← mul_sub]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (sub_ne_zero.mpr
      (fun he => hne (Prod.ext h.symm he)))
  have hb : |signed t - signed i| < (gridSize E : ℤ) := by
    unfold gridSize
    have := (abs_sub _ _).trans (add_le_add (signed_bound ht) (signed_bound hi))
    omega
  have he : (freq B t - freq B i) * step B i.1 = ((signed t - signed i : ℤ) : ℝ) := by
    rw [sub_mul, freq_own_step, h, freq_own_step, Int.cast_sub]
  rw [Table.grid_symbol, add_zero, he, Interpolation.grid_zero hk (by exact_mod_cast hb),
    zero_div]

theorem far_zero (ht : t ∈ E) (hk : t.2 ≠ 0) (i : ℕ × ℤ) :
    (Table.grid (gridSize E) (step B t.1) (freq B i)).symbol (freq B t - freq B i) = 0 := by
  have hn : signed t ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hk
  have hb : |signed t| < (gridSize E : ℤ) := by
    unfold gridSize
    have := signed_bound ht
    omega
  rw [Table.grid_symbol, sub_add_cancel, freq_own_step,
    Interpolation.grid_zero hn (by exact_mod_cast hb), zero_div]

def others (E : Finset (ℕ × ℤ)) (i : ℕ × ℤ) := (E.image Prod.fst).erase i.1
def distant (E : Finset (ℕ × ℤ)) (i : ℕ × ℤ) :=
  (others E i).filter fun ℓ => 2 * B.mass i ≤ B.α ^ ℓ
def nearby (E : Finset (ℕ × ℤ)) (i : ℕ × ℤ) :=
  (others E i).filter fun ℓ => ¬ 2 * B.mass i ≤ B.α ^ ℓ

theorem displacement (hi : i ∈ E) :
    step B i.1 / 2 + (∑ ℓ ∈ distant B E i, step B ℓ / 2) +
      (∑ ℓ ∈ nearby B E i, step B ℓ / 2) ≤ 4 / 11 := by
  unfold distant nearby others
  rw [add_assoc, sum_filter_add_sum_filter_not, add_sum_erase _ (fun ℓ => step B ℓ / 2)
    (show i.1 ∈ E.image Prod.fst from mem_image_of_mem Prod.fst hi)]
  exact B.shiftLayerRadius_le _

def budget (E : Finset (ℕ × ℤ)) (i : ℕ × ℤ) :=
  2 * (2 * B.mass i ^ 2) ^ (nearby B E i).card

structure IsRow (E : Finset (ℕ × ℤ)) (i : ℕ × ℤ) (P : Table) : Prop where
  radius : P.radius (4/11)
  mass : P.mass ≠ 0
  cost : P.variation ≤ budget B E i * ‖P.mass‖
  zero : ∀ t ∈ E, t ≠ i → P.symbol (freq B t - freq B i) = 0

theorem exists_row (hE : ∀ t ∈ E, t.2 ≠ 0) (hi : i ∈ E) : ∃ P, IsRow B E i P := by
  let T := Table.grid (gridSize E) (step B i.1) 0
  let F := fun ℓ => Table.grid (gridSize E) (step B ℓ) (freq B i)
  let N := fun ℓ => Table.pair (step B ℓ) (B.lam i / B.α ^ ℓ)
  have hM := gridSize_pos E
  have hT : T.mass = 1 := by
    unfold T
    rw [← Table.symbol_zero, Table.grid_symbol, add_zero, zero_mul, Interpolation.grid_origin]
    exact div_self (by exact_mod_cast hM.ne')
  obtain ⟨U, hu, hv, hz⟩ :=
    Table.combine (distant B E i) F (fun ℓ => step B ℓ / 2)
      (fun ℓ _ => Table.grid_radius _ (step_pos B ℓ).le _)
  obtain ⟨V, hr, hw, hy⟩ :=
    Table.combine (nearby B E i) N (fun ℓ => step B ℓ / 2)
      (fun ℓ _ => Table.pair_radius (step_pos B ℓ).le _)
  have hU : 9/16 ≤ ‖U.mass‖ := by
    rw [← Table.symbol_zero, hz]
    simp only [F, Table.grid_symbol, zero_add, freq_step]
    exact B.shiftFarProd_lower_two (fun _ => gridSize E) i _ (fun _ _ => hM)
      (fun _ h => (mem_filter.mp h).2)
  have hV : V.mass = ∏ ℓ ∈ nearby B E i, (1 - e (B.lam i / B.α ^ ℓ)) := by
    rw [← Table.symbol_zero, hy]
    simp only [N, Table.symbol_zero, Table.pair_mass]
  have hd (ℓ) (hℓ : ℓ ∈ nearby B E i) : i.1 ≠ ℓ ∧ B.α ^ ℓ ≤ 8 * B.mass i := by
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hℓ
    exact ⟨(mem_erase.mp h₁).1.symm, by linarith [show 0 ≤ B.mass i from abs_nonneg _]⟩
  obtain ⟨hm, hc⟩ := B.shiftNearProduct (hE i hi) _ hd
    (norm_pos_iff.mp (by linarith : 0 < ‖U.mass‖)) (by linarith : 1 ≤ 2 * ‖U.mass‖)
  refine ⟨(T.prod U).prod V, ?_, ?_, ?_, ?_⟩
  · have h := (T.prod U).prod_radius V
      (T.prod_radius U (Table.grid_radius _ (step_pos B _).le _) hu) hr
    exact fun a ha => (h _ ha).trans (displacement B hi)
  · rw [Table.prod_mass, Table.prod_mass, hT, one_mul, hV]
    exact hm
  · simp only [F, Table.grid_variation hM, prod_const_one] at hv
    simp only [N, Table.pair_variation, prod_const] at hw
    rw [Table.prod_variation, Table.prod_variation, hv, hw, Table.prod_mass,
      Table.prod_mass, hT, one_mul, hV, show T.variation = 1 from Table.grid_variation hM _ _]
    simpa only [budget, mul_one, one_mul] using hc
  · intro t ht hne
    rw [Table.prod_symbol, Table.prod_symbol]
    by_cases h : i.1 = t.1
    · rw [show T.symbol _ = 0 from target_zero B hi ht hne h, zero_mul, zero_mul]
    have ho : t.1 ∈ others E i :=
      mem_erase.mpr ⟨Ne.symm h, mem_image_of_mem _ ht⟩
    by_cases hf : 2 * B.mass i ≤ B.α ^ t.1
    · have hu₀ : U.symbol (freq B t - freq B i) = 0 := by
        rw [hz]
        exact prod_eq_zero (mem_filter.mpr ⟨ho, hf⟩) (far_zero B ht (hE t ht) i)
      rw [hu₀, mul_zero, zero_mul]
    · have hv₀ : V.symbol (freq B t - freq B i) = 0 := by
        rw [hy]
        exact prod_eq_zero (mem_filter.mpr ⟨ho, hf⟩) (B.shiftPair_zero i t)
      rw [hv₀, mul_zero]

theorem layer_count (E : Finset (ℕ × ℤ)) (hk : i.2 ≠ 0) :
    B.α ^ (nearby B E i).card ≤ 2 * B.mass i := by
  let D := nearby B E i
  have ha : 1 ≤ B.α := by linarith [B.alpha_ge]
  have hi : B.α ^ i.1 ≤ B.mass i := by
    rw [B.mass_eq]
    have hk' : (1 : ℤ) ≤ |i.2| := Int.add_one_le_of_lt (abs_pos.mpr hk)
    exact le_mul_of_one_le_right (pow_pos B.alpha_pos _).le (by exact_mod_cast hk')
  have hj : i.1 ∉ D := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  by_contra! h
  have hh : insert i.1 D ⊆ range D.card := by
    intro ℓ hℓ
    have he : B.α ^ ℓ ≤ 2 * B.mass i := by
      rcases mem_insert.mp hℓ with rfl | he
      · linarith [show 0 ≤ B.mass i from abs_nonneg _]
      · exact (lt_of_not_ge (mem_filter.mp he).2).le
    exact mem_range.mpr (lt_of_not_ge fun hn => h.not_ge
      ((pow_le_pow_right₀ ha hn).trans he))
  have hc := card_le_card hh
  rw [card_insert_of_notMem hj, card_range] at hc
  omega

theorem log_cost {α m : ℝ} {d : ℕ} (ha : 1 < α) (hm : 0 < m) (hd : α^d ≤ 2*m) :
    (2*m^2)^d ≤ Real.exp (4 * Real.log (2+m)^2 / Real.log α) := by
  have ha₀ : 0 < α := zero_lt_one.trans ha
  have hA := Real.log_pos ha
  have hl : 0 ≤ Real.log (2+m) := Real.log_nonneg (by linarith)
  have h₁ := Real.log_le_log (pow_pos ha₀ _) hd
  rw [Real.log_pow] at h₁
  have h₂ : (2*m)^3 ≤ (2+m)^4 := by
    nlinarith only [hm, sq_nonneg m, sq_nonneg (m^2)]
  have h₃ : 2*m^2 ≤ (2+m)^3 := by
    nlinarith only [hm, sq_nonneg m, pow_pos hm 3]
  have h₂' := Real.log_le_log (by positivity) h₂
  have h₃' := Real.log_le_log (by positivity) h₃
  rw [Real.log_pow, Real.log_pow] at h₂'
  rw [Real.log_pow] at h₃'
  norm_num at h₂' h₃'
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
      Real.log_pow, le_div_iff₀ hA]
  calc
    _ ≤ d * (3 * Real.log (2+m)) * Real.log α := by gcongr
    _ = (3 * (d * Real.log α)) * Real.log (2+m) := by ring
    _ ≤ (4 * Real.log (2+m)) * Real.log (2+m) :=
      mul_le_mul_of_nonneg_right (by linarith) hl
    _ = _ := by ring

def cost (i : ℕ × ℤ) := 2 * Real.exp (4 * Real.log (2+B.mass i)^2 / Real.log B.α)

theorem budget_le_cost (E : Finset (ℕ × ℤ)) (hk : i.2 ≠ 0) :
    budget B E i ≤ cost B i := by
  have hm : 0 < B.mass i := by
    rw [B.mass_eq]
    exact mul_pos (pow_pos B.alpha_pos _) (abs_pos.mpr (by exact_mod_cast hk))
  exact mul_le_mul_of_nonneg_left
    (log_cost (by linarith [B.alpha_ge]) hm (layer_count B E hk)) (by norm_num)

theorem freq_bar (i : ℕ × ℤ) : freq B (barFreq i) = -freq B i := by
  simp [freq, lam, barFreq, neg_div]

theorem budget_bar (E : Finset (ℕ × ℤ)) (i : ℕ × ℤ) :
    budget B E (barFreq i) = budget B E i := by
  simp [budget, nearby, others, mass_eq, barFreq]

theorem IsRow.bar {P : Table} (h : IsRow B E i P) (hb : ∀ t ∈ E, barFreq t ∈ E) :
    IsRow B E (barFreq i) P.bar := by
  refine ⟨h.radius, ?_, ?_, ?_⟩
  · rw [Table.bar_mass]
    exact (map_ne_zero _).mpr h.mass
  · rw [Table.bar_variation, Table.bar_mass, budget_bar]
    simpa using h.cost
  · intro t ht hne
    have hn : barFreq t ≠ i := fun he => hne (by rw [← he, barFreq_barFreq])
    rw [show freq B t - freq B (barFreq i) = -(freq B (barFreq t) - freq B i) by
      rw [freq_bar, freq_bar]; ring, Table.bar_symbol, h.zero _ (hb t ht) hn, map_zero]

theorem exists_family (hE : ∀ t ∈ E, t.2 ≠ 0) (hb : ∀ t ∈ E, barFreq t ∈ E) :
    ∃ U : (ℕ × ℤ) → Table, ∀ i ∈ E, IsRow B E i (U i) ∧ U (barFreq i) = (U i).bar := by
  have hex (i : ℕ × ℤ) : ∃ P, i ∈ E → IsRow B E i P := by
    by_cases hi : i ∈ E
    · obtain ⟨P, h⟩ := exists_row B hE hi
      exact ⟨P, fun _ => h⟩
    · exact ⟨Table.pair 0 0, fun h => (hi h).elim⟩
  choose U hu using hex
  refine ⟨fun i => if 0 < i.2 then U i else (U (barFreq i)).bar, fun i hi => ?_⟩
  dsimp only
  have hn := hE i hi
  have he : (barFreq i).2 = -i.2 := rfl
  rcases lt_or_gt_of_ne hn with hn | hn
  · rw [ite_eq_right hn.not_gt, ite_eq_left (show 0 < (barFreq i).2 by omega)]
    refine ⟨?_, (Table.bar_bar _).symm⟩
    simpa only [barFreq_barFreq] using IsRow.bar B (hu _ (hb _ hi)) hb
  · rw [ite_eq_left hn, ite_eq_right (show ¬ 0 < (barFreq i).2 by omega), barFreq_barFreq]
    exact ⟨hu _ hi, rfl⟩

def bumpCost := 4 / ∫ t, Seed.raw (1/10) t
def envelope (P : Table) : ℝ → ℂ := P.G (Seed.bump (1/10))
def interp (U : (ℕ × ℤ) → Table) (i : ℕ × ℤ) : ℝ → ℂ :=
  (U i).J (Seed.bump (1/10)) (freq B i)

structure Row (E : Finset (ℕ × ℤ)) (U : (ℕ × ℤ) → Table) (i : ℕ × ℤ) : Prop where
  shifts : (U i).radius (4/11)
  normalized : (∑ r ∈ (U i).s, (U i).coeff r) = 1
  variation : (∑ r ∈ (U i).s, ‖(U i).coeff r‖) ≤ cost B i
  gevreyG : gevrey 24 (envelope (U i)) (cost B i * bumpCost)
  supportG : ∀ y, envelope (U i) y ≠ 0 → |y| ≤ 51/110
  supportJ : ∀ y, interp B U i y ≠ 0 → |y| ≤ 51/110
  smooth : ContDiff ℝ ∞ (interp B U i)
  conjugate : ∀ y, interp B U (barFreq i) y = conj (interp B U i y)
  eval : ∀ t ∈ E, (∫ y in Set.Icc (-(1/2 : ℝ)) (1/2),
    interp B U i y * e (-(freq B t) * y)) = if t = i then 1 else 0

theorem finite_interpolation (hE : ∀ t ∈ E, t.2 ≠ 0) (hb : ∀ t ∈ E, barFreq t ∈ E) :
    ∃ U, ∀ i ∈ E, Row B E U i := by
  obtain ⟨U, hu⟩ := exists_family B hE hb
  refine ⟨U, fun i hi => ?_⟩
  obtain ⟨h, he⟩ := hu _ hi
  have hc := h.cost.trans (mul_le_mul_of_nonneg_right
    (budget_le_cost B E (hE i hi)) (norm_nonneg _))
  have hε : (0 : ℝ) < 1/10 := by norm_num
  have hp := (Seed.bump_bell hε).radius
  have hg := Table.bump_gevrey hε
  refine ⟨h.radius, (U i).normalized h.mass, (U i).cost_le h.mass hc,
    (U i).gevrey_G hg h.mass hc, ?_, ?_, (U i).smooth_J hg h.mass hc _, ?_, ?_⟩
  · exact fun y hy => ((U i).radius_G h.radius hp y hy).trans (by norm_num)
  · exact fun y hy => ((U i).radius_J h.radius hp (freq B i) y hy).trans (by norm_num)
  · intro y
    rw [interp, he, freq_bar]
    exact (U i).conj_J _ _ _
  · exact fun t ht => (U i).bump_interpolate h.radius h.mass (freq B) i t (h.zero t ht)

end
end P61.Base.ShiftHat
