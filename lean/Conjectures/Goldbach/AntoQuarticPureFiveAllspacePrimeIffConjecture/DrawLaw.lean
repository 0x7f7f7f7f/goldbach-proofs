import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SampleSpread
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TriangularLattice
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SingleSite
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ChannelTest
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! The integer schedules for the three directional passes. -/

open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
noncomputable section
namespace Quartic5.Fejer

theorem Root.triSchedules {t η ε : ℝ} {P : ℕ} (r : Root t) (hη : regular η) (hP : 0 < P)
    (hε : 0 < ε) (he : 2*ε < 1-4*η) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H₀ ≤ H →
    (H = logSize T ∨ H ≤ ε * logSize T) →
    ∃ m B, Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε := by
  have hc := hη.grid_pos
  have hc' : 1-4*η ≤ 1 := by linarith [hη.1]
  refine ⟨2*P*step t/(ε*(1-4*η)), by positivity [r.step_pos], ?_⟩
  filter_upwards [eventually_ge_atTop 2, (r.gridRows_lim hη).eventually_gt_atTop 0,
    logSize_lim.eventually_ge_atTop (2*step t/ε)] with T hT hR hL H hH hwin
  have hlog := logSize_pos hT
  have hrow := r.grid_extent_bounds hη hT hR
  rw [grid_extent hR] at hrow
  have hstep : step t ≤ ε / 2 * logSize T := by
    linarith [(div_le_iff₀ hε).mp hL]
  have hupper := hrow.2.trans (mul_le_of_le_one_left hlog.le hc')
  have hlower : (1-4*η-ε/2)*logSize T ≤ (gridRows t η T:ℝ)*step t := by
    linarith [hrow.1,hstep]
  exact schedule_exists hP r.step_pos hc' hε he (lt_of_lt_of_le (by positivity [r.step_pos]) hH)
    hlog hlower hupper (by rw [mul_comm _ H]; exact (div_le_iff₀ (by positivity)).mp hH) hwin

theorem gridRow_split (t η : ℝ) (T : ℕ) (h : 0 < gridRows t η T) (F : ℕ → ℝ) :
    (𝔼 k ∈ range (gridTop t η T+1), F k) =
      𝔼 j ∈ range (gridRows t η T), 𝔼 l : Fin (gridFactor t η), F (j * gridFactor t η + l.val) := by
  rw [gridTop_succ h, Nat.mul_comm (gridFactor t η)]
  simp only [expect_eq_sum_div_card, card_range, card_univ, Fintype.card_fin, ← sum_div, div_div]
  push_cast
  rw [← group_sum, mul_comm (gridFactor t η : ℝ)]
  congr 1
  exact sum_congr rfl fun j _ =>
    (Fin.sum_univ_eq_sum_range (fun l => F (j * gridFactor t η + l)) _).symm

end Quartic5.Fejer

end
end

section

/-! One longitudinal ticket chooses both the coarse phase and the subrow within the grid. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η ε γ : ℝ} {T B G n P M : ℕ} {s : Finset (Plan t n γ)}

/-- One ticket determines the detector, window, transverse subrow and phase. -/
abbrev TriTicket (s : Finset (Plan t n γ)) (B G : ℕ) (η : ℝ) :=
  Σ j : s, Fin B × Fin (gridFactor t η) × Fin (j.val.length + G)

def triMass (p : s → ℝ) (e : TriTicket s B G η) :=
  p e.1 / ((B:ℝ) * (Fintype.card (Fin (gridFactor t η)) : ℝ) * ((e.1.val.length:ℝ) + G))

theorem triMass_nonneg {p : s → ℝ} (hp : ∀ j, 0 ≤ p j) (e : TriTicket s B G η) :
    0 ≤ triMass p e := div_nonneg (hp _) (by positivity)

theorem tri_sum (p : s → ℝ) (F : TriTicket s B G η → ℝ) :
    ∑ e, triMass p e * F e =
    ∑ j, p j * (𝔼 b : Fin B, 𝔼 v : Fin (gridFactor t η), 𝔼 a : Fin (j.val.length + G),
      F ⟨j,b,v,a⟩) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  simp only [triMass,Fintype.sum_prod_type,expect_eq_sum_div_card,
    card_univ,Fintype.card_fin,←sum_div,←mul_sum,Nat.cast_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem triMass_sum
    (hB : 0 < B) (hG : 0 < G) {p : s → ℝ} (hp : ∑ j, p j = 1) :
    ∑ e : TriTicket s B G η, triMass p e = 1 := by
  have h := tri_sum p (fun _ : TriTicket s B G η => 1)
  simp only [mul_one] at h
  rw [h]
  apply Eq.trans _ hp
  refine sum_congr rfl fun j _ => ?_
  have hw := gridFactor_pos t η
  have hn : 0 < j.val.length + G := by omega
  simp only [expect_eq_sum_div_card,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp

def ticketIndex (P i : ℕ) (e : TriTicket s B G η) (k : ℕ) :=
  (start B P i e.2.1 + (k * (e.1.val.length + G) + e.2.2.2.val)) *
    gridFactor t η + e.2.2.1.val

def triPay (r : Root t) (M P T : ℕ) (o : Axis) (x : Torus) (i : ℕ) (e : TriTicket s B G η) :=
  ∑ k : Fin (copies P (e.1.val.length + G)),
    meshScore (step t) e.1.val.length *
      e.1.val.slice r η T M x o (ticketIndex P i e k)

theorem triPay_bounds (r : Root t) (M P : ℕ) (o : Axis) (x : Torus) (i : ℕ) (e : TriTicket s B G η) :
    0 ≤ triPay r M P T o x i e ∧ triPay r M P T o x i e ≤ P * step t := by
  have hl := r.step_pos
  unfold triPay
  constructor
  · exact sum_nonneg fun _ _ => mul_nonneg (meshScore_nonneg ..) (Plan.slice_range _ r _ _ _ _ _ _).1
  · refine (sum_le_sum (fun _ _ => mul_le_of_le_one_right (meshScore_nonneg ..)
      (Plan.slice_range _ r _ _ _ _ _ _).2)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (meshScore_upper hl.le _) (Nat.cast_nonneg _)).trans ?_
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hl.le
    exact_mod_cast (Nat.mul_le_mul_left (copies P (e.1.val.length + G))
      (Nat.le_add_right e.1.val.length G)).trans (copy_mass _ _)

theorem triPay_mean (r : Root t) (M : ℕ) (o : Axis) (x : Torus) (i : ℕ)
    (hG : 0 < G) (hε : 0 < ε)
    (hP : ∀ j : s, 2*((j.val.length:ℝ)+G) ≤ ε*P)
    (he : ∀ j : s, (1-ε)*step t*((j.val.length:ℝ)+G) ≤ meshScore (step t) j.val.length)
    (j : s) (b : Fin B) (v : Fin (gridFactor t η)) :
    step t * ((∑ k ∈ range P, j.val.slice r η T M x o
      ((start B P i b+k)*gridFactor t η+v.val)) - 2*ε*P) ≤
      𝔼 a : Fin (j.val.length + G), triPay r M P T o x i (⟨j,b,v,a⟩ : TriTicket s B G η) := by
  let f (k : ℕ) := j.val.slice r η T M x o ((start B P i b+k)*gridFactor t η+v.val)
  exact phase_mean (d := j.val.length + G) (P := P) (f := f)
    (e := meshScore (step t) j.val.length) r.step_pos hε (by omega)
    (by push_cast; exact hP j) (by push_cast; exact he j) (fun _ => j.val.slice_range r η T M x o _)


variable {m : ℕ} {H : ℝ}

def triPayExpected (r : Root t) (M P B T G : ℕ) (η : ℝ) (o : Axis) (x : Torus) (i : Fin m) (j : s) :=
  𝔼 b : Fin B, 𝔼 v : Fin (gridFactor t η), 𝔼 a : Fin (j.val.length + G),
    triPay r M P T o x i (⟨j,b,v,a⟩ : TriTicket s B G η)

set_option maxHeartbeats 460000 in
theorem Root.triSingle (r : Root t) (hr : 0 < gridRows t η T)
    (hG : 0 < G) (hε : 0 < ε)
    (hP : ∀ j : s, 2*((j.val.length:ℝ)+G) ≤ ε*P)
    (he : ∀ j : s, (1-ε)*step t*((j.val.length:ℝ)+G) ≤ meshScore (step t) j.val.length)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε)
    (M : ℕ) (o : Axis) (x : Torus) (j : s) :
    (1-4*η)*H * (𝔼 k ∈ range (gridTop t η T + 1), j.val.slice r η T M x o k) - 5*ε*H ≤
    ∑ i : Fin m, triPayExpected r M P B T G η o x i j := by
  let f (k : ℕ) := j.val.slice r η T M x o k
  let F (k : ℕ) := 𝔼 v : Fin (gridFactor t η), f (k*gridFactor t η+v.val)
  let _ : Nonempty (Fin (gridFactor t η)) := Fin.pos_iff_nonempty.mp (gridFactor_pos t η)
  let _ : Nonempty (Fin B) := Fin.pos_iff_nonempty.mp hs.width
  have hw : (range (gridTop t η T + 1)).Nonempty := nonempty_range_iff.mpr (by omega)
  have hu : ∀ i, F i ≤ 1 := fun i => expect_le univ_nonempty fun v _ =>
    (j.val.slice_range r η T M x o _).2
  have hx : 0 ≤ 𝔼 k ∈ range (gridTop t η T + 1), f k :=
    expect_nonneg fun k _ => (j.val.slice_range r η T M x o _).1
  have hx' : 𝔼 k ∈ range (gridTop t η T + 1), f k ≤ 1 :=
    expect_le hw fun k _ => (j.val.slice_range r η T M x o _).2
  have hrow : gridRows t η T * (𝔼 k ∈ range (gridTop t η T + 1), f k) =
      ∑ k ∈ range (gridRows t η T), F k := by
    rw [gridRow_split _ _ _ hr,expect_eq_sum_div_card,card_range,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hr).ne']
  have hrec := hs.recover r.step_pos hε hu hx hx' hrow
  have hwin (i : Fin m) : step t * ((𝔼 b : Fin B,
      ∑ k ∈ range P, F (start B P i b + k)) - 2*ε*P) ≤
      triPayExpected r M P B T G η o x i j := by
    refine le_trans ?_ (expect_le_expect (fun b _ => expect_le_expect (fun v _ =>
      triPay_mean r M o x i hG hε hP he j b v)))
    simp only [←mul_expect,expect_sub_distrib,Fintype.expect_const]
    apply le_of_eq
    congr 2
    apply expect_congr rfl
    intro b _
    exact (expect_sum_comm univ (range P) (fun (v : Fin (gridFactor t η)) k => f ((start B P i b+k)*gridFactor t η + v.val))).symm
  refine le_trans ?_ (sum_le_sum fun i _ => hwin i)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (1-4*η)*H * (𝔼 k ∈ range (gridTop t η T + 1), f k) - 5*ε*H ≤
    step t * (groupMass m B P F - m * (2*ε*P))
  linarith only [hrec,mul_le_mul_of_nonneg_left hs.upper hε.le]

theorem Root.triPay_lower (r : Root t) (hr : 0 < gridRows t η T)
    (hG : 0 < G) (hε : 0 < ε)
    (hP : ∀ j : s, 2*((j.val.length:ℝ)+G) ≤ ε*P)
    (he : ∀ j : s, (1-ε)*step t*((j.val.length:ℝ)+G) ≤ meshScore (step t) j.val.length)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε)
    (M : ℕ) (o : Axis) (x : Torus) {p : s → ℝ} (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) :
    (1-4*η)*H * (∑ j, p j * (𝔼 k ∈ range (gridTop t η T + 1), j.val.slice r η T M x o k)) - 5*ε*H ≤
      ∑ i : Fin m, ∑ e : TriTicket s B G η, triMass p e * triPay r M P T o x i e := by
  have hw := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left
    (r.triSingle hr hG hε hP he hs M o x j) (hp j))
  simp only [mul_sub,sum_sub_distrib,←sum_mul,ht,one_mul] at hw
  apply le_trans _ (le_trans hw ?_)
  · rw [mul_sum]
    exact le_of_eq (by congr 1; exact sum_congr rfl fun _ _ => by ring)
  simp only [tri_sum]
  apply le_of_eq
  simp only [mul_sum]
  exact sum_comm

end Quartic5.Fejer

end
end

section

/-! A single extra coarse row absorbs the two independent subrow choices. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η ε γ H : ℝ} {T B G m n N : ℕ} {s : Finset (Plan t n γ)}

abbrev TriSlots (P : ℕ) (e : Fin m → TriTicket s B G η) :=
  Σ i : Fin m, Fin (copies P ((e i).1.val.length + G))

variable (P : ℕ) (e : Fin m → TriTicket s B G η)

def chosenPlan (z : TriSlots P e) := (e z.1).1.val

def fineRow (z : TriSlots P e) := ticketIndex P z.1 (e z.1) z.2

def coarseRow (z : TriSlots P e) :=
  start B P z.1 (e z.1).2.1 + (z.2.val * ((chosenPlan P e z).length + G) +
    (e z.1).2.2.2.val)

theorem triSlot_lo (z : TriSlots P e) : z.1.val*B*P ≤ coarseRow P e z :=
  (Nat.mul_le_mul_right P (Nat.le_add_right _ (e z.1).2.1.val)).trans (Nat.le_add_right _ _)

theorem triSlot_hi (z : TriSlots P e) :
    coarseRow P e z + ((chosenPlan P e z).length + G) ≤ (z.1.val+1)*B*P := by
  have hb := (e z.1).2.1.isLt
  have hx : z.1.val*B+(e z.1).2.1.val+1 ≤ (z.1.val+1)*B := by
    rw [Nat.succ_mul]
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right P hx)
  rw [Nat.succ_mul,coarseRow,start,add_assoc]
  exact Nat.add_le_add_left (copy_end z.2 (e z.1).2.2.2) _

theorem triSlot_before (z w : TriSlots P e) (h : z.1 < w.1) :
    coarseRow P e z + ((chosenPlan P e z).length + G) ≤ coarseRow P e w :=
  (triSlot_hi P e z).trans ((Nat.mul_le_mul_right P
    (Nat.mul_le_mul_right B (show z.1.val+1 ≤ w.1.val from h))).trans (triSlot_lo P e w))

theorem triSlot_within (i : Fin m) (a b : Fin (copies P ((e i).1.val.length+G))) (h : a < b) :
    coarseRow P e ⟨i,a⟩ + ((chosenPlan P e ⟨i,a⟩).length + G) ≤ coarseRow P e ⟨i,b⟩ := by
  have hx := Nat.mul_le_mul_right ((e i).1.val.length+G) (show a.val+1 ≤ b.val from h)
  rw [Nat.succ_mul] at hx
  simp only [coarseRow,chosenPlan]
  omega

theorem triSlot_gap (z w : TriSlots P e) (h : z ≠ w) :
    coarseRow P e z + ((chosenPlan P e z).length + G) ≤ coarseRow P e w ∨
    coarseRow P e w + ((chosenPlan P e w).length + G) ≤ coarseRow P e z := by
  rcases lt_trichotomy z.1 w.1 with hz|he|hw
  · exact Or.inl (triSlot_before P e z w hz)
  · obtain ⟨i,a⟩ := z
    obtain ⟨j,b⟩ := w
    change i = j at he
    subst j
    rcases lt_or_gt_of_ne (show a ≠ b from fun ha => h (by rw [ha])) with hl|hr
    · exact Or.inl (triSlot_within P e i a b hl)
    · exact Or.inr (triSlot_within P e i b a hr)
  · exact Or.inr (triSlot_before P e w z hw)

theorem triSlot_eq (z : TriSlots P e) :
    fineRow P e z = coarseRow P e z * gridFactor t η + (e z.1).2.2.1.val := rfl

theorem triSlot_row_bound (hG : 0 < G)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε) (z : TriSlots P e) :
    coarseRow P e z < gridRows t η T := by
  have he := (triSlot_hi P e z).trans ((Nat.mul_le_mul_right P
    (Nat.mul_le_mul_right B z.1.isLt)).trans hs.fit)
  omega

theorem triSlot_mem (hG : 0 < G)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε) (z : TriSlots P e) :
    fineRow P e z ≤ gridTop t η T := by
  have hm := Nat.mul_le_mul_right (gridFactor t η) (triSlot_row_bound P e hG hs z)
  have hv := (e z.1).2.2.1.isLt
  rw [Nat.succ_mul,Nat.mul_comm (gridRows t η T)] at hm
  rw [triSlot_eq,gridTop]
  omega

theorem triSlot_count (hG : 0 < G)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε) :
    2 * Fintype.card (TriSlots P e) ≤ gridTop t η T + 1 := by
  let f (z : TriSlots P e) : Fin (gridRows t η T) := ⟨coarseRow P e z,triSlot_row_bound P e hG hs z⟩
  have hi : Function.Injective f := by
    intro z w he
    have hv : coarseRow P e z = coarseRow P e w := congrArg Fin.val he
    by_contra h
    rcases triSlot_gap P e z w h with hp|hp <;> omega
  have hle := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at hle
  have hf : 2 ≤ gridFactor t η := by unfold gridFactor; omega
  have := Nat.mul_le_mul hf hle
  unfold gridTop
  omega

theorem triSlot_le (z : TriSlots P e) : (chosenPlan P e z).length ≤ P := by
  have h := copy_end z.2 (e z.1).2.2.2
  unfold chosenPlan
  omega

theorem triSlot_total (r : Root t)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε) :
    ∑ z : TriSlots P e, ((chosenPlan P e z).length:ℝ) * step t ≤ H := by
  rw [Fintype.sum_sigma]
  have he (i : Fin m) : ∑ a : Fin (copies P ((e i).1.val.length+G)),
      ((chosenPlan P e ⟨i,a⟩).length:ℝ)*step t ≤ P * step t := by
    simp only [chosenPlan,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ r.step_pos.le
    exact_mod_cast (Nat.mul_le_mul_left (copies P ((e i).1.val.length+G))
      (Nat.le_add_right (e i).1.val.length G)).trans (copy_mass _ _)
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact hs.upper

theorem triSlot_spaced (P : ℕ) (f : Fin m → TriTicket s B (G+1) η) :
    Track t η (fineRow P f) (fun z => (chosenPlan P f z).length) G := by
  have hh (z w : TriSlots P f)
      (h : coarseRow P f z + ((chosenPlan P f z).length + (G+1)) ≤ coarseRow P f w) :
      fineRow P f z + gridFactor t η * ((chosenPlan P f z).length + G) <
        fineRow P f w := by
    have h' := Nat.mul_le_mul_right (gridFactor t η) h
    rw [←Nat.add_assoc (chosenPlan P f z).length G 1, Nat.add_mul, Nat.succ_mul,
      Nat.mul_comm ((chosenPlan P f z).length + G)] at h'
    rw [triSlot_eq,triSlot_eq]
    have := (f z.1).2.2.1.isLt
    omega
  intro z w hne hv
  rcases triSlot_gap P f z w hne with h|h
  · exact (hh z w h).le
  have := hh w z h
  omega

end Quartic5.Fejer

end
end

section

/-! Concentration and physical expansion for a single longitudinal pass. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η ε γ H a d R κ : ℝ} {T B G m n N P M : ℕ}
  {s : Finset (Plan t n γ)} {p : s → ℝ}

def sampledPass [NeZero N] (r : Root t) (M P T : ℕ) (o : Axis) (e : Fin m → TriTicket s B G η)
    (a : ℝ) (ξ : Freq N) :=
  ballot (chosenPlan P e) r η T M o (fineRow P e) a ξ

def passLaw (p : s → ℝ) (m B G : ℕ) (η : ℝ) (e : Fin m → TriTicket s B G η) :=
  law (fun _ : Fin m => triMass p) e

def pass [NeZero N] (p : s → ℝ) (r : Root t) (M P m B G T : ℕ) (η a : ℝ) (o : Axis) (ξ : Freq N) :=
  ∑ e, passLaw p m B G η e * sampledPass r M P T o e a ξ

theorem passLaw_nonneg (hp : ∀ j, 0 ≤ p j) (e : Fin m → TriTicket s B G η) :
    0 ≤ passLaw p m B G η e :=
  law_nonneg (fun _ e => triMass_nonneg hp e) e

theorem passLaw_sum (ht : ∑ e : TriTicket s B G η, triMass p e = 1) (m : ℕ) :
    ∑ e, passLaw p m B G η e = 1 := iid_sum ht

variable [NeZero N]

theorem sampledPass_range (r : Root t) (M P T : ℕ) (o : Axis)
    (e : Fin m → TriTicket s B G η) (a : ℝ) (ξ : Freq N) :
    0 ≤ sampledPass r M P T o e a ξ ∧ sampledPass r M P T o e a ξ ≤ 1 :=
  ballot_range (chosenPlan P e) r η T M o (fineRow P e) a ξ

theorem pass_range (r : Root t) (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ e : TriTicket s B G η, triMass p e = 1)
    (M P m T : ℕ) (a : ℝ) (o : Axis) (ξ : Freq N) :
    0 ≤ pass p r M P m B G T η a o ξ ∧ pass p r M P m B G T η a o ξ ≤ 1 :=
  mix_range (passLaw_nonneg hp) (passLaw_sum ht m) (fun e => sampledPass_range r M P T o e a ξ)

theorem Root.sampledPass_tail (r : Root t) (o : Axis) (e : Fin m → TriTicket s B G η)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε)
    (hV : 0 < (P:ℝ)*step t) (hH : 0 < H) (hd : 0 ≤ d)
    (ξ : Freq N) (ha : a+d*H ≤ ∑ i : Fin m, triPay r M P T o (freqLift ξ) i (e i)) :
    1 - sampledPass r M P T o e a ξ ≤ tail d (P*step t) H := by
  refine ballot_tail (chosenPlan P e) r η T M o (fineRow P e) ξ hV hH hd ?_ ?_ ?_
  · intro z
    exact (meshScore_upper r.step_pos.le _).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (triSlot_le P e z)) r.step_pos.le)
  · exact (sum_le_sum (fun _ _ => meshScore_upper r.step_pos.le _)).trans (triSlot_total P e r hs)
  · rw [Fintype.sum_sigma]
    exact ha

theorem Root.pass_tail (r : Root t) (o : Axis)
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ e : TriTicket s B G η, triMass p e = 1)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε)
    (hV : 0 < (P:ℝ)*step t) (hH : 0 < H) (hd : 0 ≤ d) (ξ : Freq N)
    (ha : a+2*d*H ≤ ∑ i : Fin m, ∑ e : TriTicket s B G η,
      triMass p e * triPay r M P T o (freqLift ξ) i e) :
    1 - pass p r M P m B G T η a o ξ ≤ 2 * tail d (P*step t) H := by
  refine iid_tail (I := Fin m) (a := a)
    (F := fun e : Fin m → TriTicket s B G η => sampledPass r M P T o e a ξ)
    (x := fun i e => triPay r M P T o (freqLift ξ) i e)
    (triMass_nonneg hp) ht (fun i e => triPay_bounds (T := T) r M P o (freqLift ξ) i e) hV hH hd ?_ ha
    (fun e => (sampledPass_range r M P T o e a ξ).1)
    (fun e hx => r.sampledPass_tail o e hs hV hH hd ξ hx)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  exact hs.upper

omit [NeZero N] in
lemma shifts_price {w m : ℕ} (h : 2*m ≤ w+1) (hR : 0 ≤ R) :
    14 * (R/(100*((w:ℝ)+1)) * m) ≤ R/10 := by
  have he : (2:ℝ)*m ≤ w+1 := by exact_mod_cast h
  rw [div_mul_eq_mul_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hR,hR,mul_nonneg hR (Nat.cast_nonneg (α := ℝ) m)]

theorem Root.pass_spread {M : Level} (r : Root t) (i : Axis) (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ e : TriTicket s B (G+1) η, triMass p e = 1)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε)
    (hG : TrackSafe t G) (hM : 0 < M) (hR : 0 ≤ R) (hN : 2*R < N)
    (hshort : ∀ j : s, ∀ i u, u ∈ gridSupport t η T → ∀ x : Tile t j.val.length,
      ‖armShot i (Supply.idx M) u x‖ ≤ R/(100*((gridTop t η T:ℝ)+1)))
    (hb : ∀ j : s, 2 ≤ γ*j.val.length) (hκ : 0 ≤ κ) (hγ : 100*γ ≤ κ*step t) (a : ℝ) :
    Spread M (R/10) (Real.exp a) (Real.exp (κ*H/10))
      (fun ξ : Freq N => (pass p r (Supply.idx M) P m B (G+1) T η a i ξ:ℂ)) := by
  have he : (fun ξ : Freq N => (pass p r (Supply.idx M) P m B (G+1) T η a i ξ : ℂ)) =
      ∑ e, (passLaw p m B (G+1) η e:ℂ) •
        (fun ξ : Freq N => (sampledPass r (Supply.idx M) P T i e a ξ : ℂ)) := by
    funext ξ
    rw [Finset.sum_apply]
    simp only [pass,Complex.ofReal_sum,Complex.ofReal_mul,Pi.smul_apply,smul_eq_mul]
  rw [he]
  apply Envelope.mix _ (passLaw_nonneg hp) (passLaw_sum ht m)
  intro e
  let D := R/(100*((gridTop t η T:ℝ)+1))
  have hd : 0 ≤ D := by unfold D; positivity
  have hgap : 0 < G+1 := Nat.succ_pos _
  have hm := shifts_price (triSlot_count P e hgap hs) hR
  have hn : 2 * (D * (Fintype.card (TriSlots P e):ℝ)) < N := by
    unfold D
    linarith only [hm,hR,hN]
  have hh := r.ballot_spread (chosenPlan P e) i hG (triSlot_spaced P e)
    (triSlot_mem P e hgap hs) hM hd hn (fun z => hb (e z.1).1)
    (fun z => hshort (e z.1).1) a
  refine (Spread.enlarge hh hm le_rfl).mono (Real.exp_le_exp.mpr ?_)
  have hc := mul_le_mul_of_nonneg_left (triSlot_total P e r hs) hκ
  rw [←sum_mul] at hc
  rw [←mul_sum]
  have hg := mul_le_mul_of_nonneg_right hγ
    (sum_nonneg (s := univ) (f := fun z : TriSlots P e => ((chosenPlan P e z).length:ℝ))
      (fun _ _ => Nat.cast_nonneg _))
  linarith only [hc,hg]

end Quartic5.Fejer

end
end

section

/-! The three passes capture a finite target uniformly on the grid. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η ε γ H d R κ : ℝ} {T : ℕ} {M : Level} {P B G n m N : ℕ}

theorem Root.collect (r : Root t) [NeZero N] {s : Finset (Plan t n γ)} {p : s → ℝ}
    (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hr : 0 < gridRows t η T) (hG : TrackSafe t G) (hM : 0 < M)
    (hR : 0 ≤ R) (hN : 2*R < N) (hV : 0 < (P:ℝ)*step t)
    (hH : 0 < H) (hκ : 0 < κ) (hκ' : 10 ≤ κ*H)
    (he : 0 < ε) (hd : 105*ε ≤ d)
    (hshort : ∀ j : s, ∀ i u, u ∈ gridSupport t η T → ∀ x : Tile t j.val.length,
      ‖armShot i (Supply.idx M) u x‖ ≤ R/(100*((gridTop t η T:ℝ)+1)))
    (hb : ∀ j : s, 2 ≤ γ*j.val.length) (hγ : 100*γ ≤ κ*step t)
    (hP : ∀ j : s, 2*((j.val.length:ℝ)+(G+1:ℕ)) ≤ ε*P)
    (hm : ∀ j : s, (1-ε)*step t*((j.val.length:ℝ)+(G+1:ℕ)) ≤ meshScore (step t) j.val.length)
    (hs : Schedule (gridRows t η T) P m B (step t) H (1-4*η) ε)
    {f : Freq N → ℝ} (h : ∀ ξ, ∃ i : Axis, f ξ - 100*ε ≤ (1-4*η) *
      (∑ j : s, p j * (𝔼 k ∈ range (gridTop t η T+1),j.val.slice r η T (Supply.idx M) (freqLift ξ) i k)))
    (a : ℝ) :
    ∃ J : Freq N → ℝ, Captured M R H a κ d (P*step t) f J := by
  have hk := triMass_sum (s := s) (η := η) hs.width (Nat.succ_pos G) ht
  refine capture_union hR hκ' (pass p r (Supply.idx M) P m B (G+1) T η (a*H))
    (pass_range r hp hk (Supply.idx M) P m T (a*H))
    (fun i => r.pass_spread i hp hk hs hG hM hR hN hshort hb hκ.le hγ (a*H)) ?_
  intro ξ ha
  obtain ⟨i,hi⟩ := h ξ
  refine ⟨i,?_⟩
  rw [show 4 * Real.exp (-(d^2/(2*((P:ℝ)*step t)))*H) = 2 * tail d (P*step t) H by
    unfold tail; ring]
  refine r.pass_tail i hp hk hs hV hH (by linarith only [hd,he] : 0 ≤ d) ξ ?_
  refine le_trans ?_ (r.triPay_lower hr (Nat.succ_pos G) he hP hm hs (Supply.idx M) i (freqLift ξ) hp ht)
  have he' := mul_le_mul_of_nonneg_right hi hH.le
  have hh := mul_le_mul_of_nonneg_right ha hH.le
  have hh' := mul_le_mul_of_nonneg_right hd hH.le
  linarith only [he',hh,hh']

def Boostable (r : Root t) (η : ℝ) (M : Level) (f : ∀ (_T N : ℕ), [NeZero N] → Freq N → ℝ) : Prop :=
  ∀ {γ ε : ℝ} (n : ℕ), 0 < γ → γ < step t → 0 < ε → ε ≤ 1 →
  ∃ (A : Finset (Plan t n γ)) (p : A → ℝ), (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (ξ : Freq N), ∃ i : Axis,
      f T N ξ - 100*ε ≤ (1-4*η) * (∑ j : A, p j *
        (𝔼 k ∈ range (gridTop t η T+1), j.val.slice r η T (Supply.idx M)
          (freqLift ξ) i k))

set_option maxHeartbeats 500000 in
theorem Root.from_boost (r : Root t) (hη : regular η) (hM : 0 < M)
    {f : ∀ (_T N : ℕ), [NeZero N] → Freq N → ℝ} (hb : Boostable r η M f)
    (hκ : 0 < κ) (hd : 0 < d) :
    ∃ ε V H₀ : ℝ, 0 < ε ∧ 0 < V ∧ 0 < H₀ ∧
      ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H₀ ≤ H → (H = logSize T ∨ H ≤ ε * logSize T) →
      ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ a : ℝ, ∃ J : Freq N → ℝ,
        Captured M ((T:ℝ)^(1-2*η)) H a κ d V (f T N) J := by
  let ε := min ((1-4*η)/4) (d/110)
  have hη' := hη.grid_pos
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have he' : 2*ε < 1-4*η := by
    have : ε ≤ (1-4*η)/4 := min_le_left _ _
    linarith
  have hd' : 105*ε ≤ d := by
    have : ε ≤ d/110 := min_le_right _ _
    linarith
  let γ := min (step t / 2) (κ*step t/100)
  have hl := r.step_pos
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ' : γ < step t := (min_le_left _ _).trans_lt (half_lt_self hl)
  have hγ'' : 100*γ ≤ κ * step t := by
    have : γ ≤ κ*step t/100 := min_le_right _ _
    linarith
  obtain ⟨G,hG⟩ := r.track_safe
  obtain ⟨n₀,hn⟩ := mesh_threshold r.step_pos he (G+1)
  obtain ⟨n₁,hn₁⟩ := exists_nat_gt (2/γ)
  let n := max n₀ n₁
  obtain ⟨s,p,hp,ht,hdet⟩ := hb n hγ hγ' he (by linarith [hη.1])
  have h₂ (j : s) : 2 ≤ γ*j.val.length := by
    have h₁ : n₁ ≤ j.val.length := (le_max_right _ _).trans j.val.high
    rw [mul_comm]
    exact ((div_lt_iff₀ hγ).mp hn₁).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) hγ.le)
  let K := s.sup (fun j => j.length)
  have hk (j : s) : j.val.length ≤ K := le_sup (f := fun j => j.length) j.property
  obtain ⟨P,hP⟩ := exists_nat_gt (2*((K:ℝ)+(G+1:ℕ))/ε)
  have hP' : 0 < P := by
    exact_mod_cast (show (0:ℝ) < P from lt_of_le_of_lt (by positivity) hP)
  have hp' (j : s) : 2*((j.val.length:ℝ)+(G+1:ℕ)) ≤ ε*P := by
    rw [mul_comm ε]
    exact le_trans (by gcongr; exact hk j) ((div_lt_iff₀ he).mp hP).le
  obtain ⟨H₀,hH₀,hsch⟩ := r.triSchedules hη hP' he he'
  have hV := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr hP') r.step_pos
  refine ⟨ε,P*step t,max H₀ (10/κ),he,hV,lt_max_of_lt_left hH₀,?_⟩
  filter_upwards [hdet,hsch,r.arm_short hη (Supply.idx M) K,eventually_ge_atTop 2,
    (r.gridRows_lim hη).eventually_gt_atTop 0] with T hdet hsch ho hT hr
  intro H hH hwin N hnz hN a
  have h₀ := (le_max_left _ _).trans hH
  have h₁ := (div_le_iff₀ hκ).mp ((le_max_right _ _).trans hH)
  obtain ⟨m,B,hs⟩ := hsch H h₀ hwin
  exact r.collect hp ht hr hG hM (by positivity) (short_radius hT hη hN)
    hV (hH₀.trans_le h₀) hκ (by rwa [mul_comm]) he hd'
    (fun j i u hu => ho i u hu _ (hk j)) h₂ hγ'' hp'
    (fun j => hn _ ((le_max_left _ _).trans j.val.high)) hs (hdet N) a

end Quartic5.Fejer

end
end

section

/-! The three-direction experiment for the lifted cost of a marked orbit. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η κ d : ℝ} {M : Level} {L : Type} [CommGroup L] [Fintype L]
  [TopologicalSpace L] [DiscreteTopology L] [MeasurableSpace L] [BorelSpace L] [DecidableEq L]

theorem Root.harvest_with_signal (r : Root t) (hη : regular η)
    (hsig : PrimarySignal r η (primary t η))
    (q : Expo →* L) (hq : Function.Surjective q) (hM : 0 < M) {z : Quad} (hz : z ≠ 0)
    {c : (L → ℂ) → ℝ} (hc : Marked.Cost q c) (hκ : 0 < κ) (hd : 0 < d) :
    ∃ ε V H₀ : ℝ, 0 < ε ∧ 0 < V ∧ 0 < H₀ ∧
      ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H₀ ≤ H → (H = logSize T ∨ H ≤ ε * logSize T) →
      ∀ (N : ℕ) [NeZero N], 32*T < N → ∀ a : ℝ, ∃ J : Freq N → ℝ,
        Captured M ((T:ℝ)^(1-2*η)) H a κ d V
          (fun ξ => (1-5*η)*lift (min 1 (c (Cell.adjusted z (poolLabel q) (pool3 t η T) ξ)))) J := by
  let f (T N : ℕ) [NeZero N] (ξ : Freq N) :=
    (1-5*η)*lift (min 1 (c (Cell.adjusted z (poolLabel q) (pool3 t η T) ξ)))
  refine r.from_boost (f := f) hη hM ?_ hκ hd
  intro γ ε n hγ hγ' he he'
  exact r.boost hη hsig q z hc.cont (Marked.cost_ready r q hq (Supply.idx_pos hM) hz hc he) n hγ hγ' he he'

end Quartic5.Fejer

end
end
