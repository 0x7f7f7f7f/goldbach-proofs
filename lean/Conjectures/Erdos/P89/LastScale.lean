import Mathlib
import Conjectures.Erdos.P89.Lattice
import Conjectures.Erdos.P89.WidePlane

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- LastScale -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Test (a : Coordinate P) (q : ℝ) (E : Finset ℂ) :=
  ∀ j : ℕ, level q 400 ≤ j → (j:ℝ) ≤ level q 8000 → ∀ t : Label,
    ((E.filter fun x => label (exp j)⁻¹ (a.val x) = t).card:ℝ) ≤ exp (-1.9*j)*P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.collect (d : Data P S a q G) (h : Regime P q C) :
    ∃ E ⊆ S, ((P \ E).card:ℝ) ≤ 2*exp (-q)*P.card ∧ Test a q E := by
  let J := (range (⌊level q 8000⌋₊ + 1)).filter fun j : ℕ => level q 400 ≤ j
  have hJ (j : ℕ) : j ∈ J ↔ level q 400 ≤ j ∧ (j:ℝ) ≤ level q 8000 := by
    simp only [J,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (level_pos ..).le,and_comm]
  have h₀ : (J.card:ℝ) ≤ exp (2*q) := by
    apply le_trans (Nat.cast_le.mpr (card_filter_le ..))
    rw [card_range,Nat.cast_add,Nat.cast_one]
    apply le_trans (add_le_add (Nat.floor_le (level_pos q 8000).le) le_rfl)
    unfold level; ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [h.size] : 0 ≤ 8000*q/10000)]
    linarith [h.size]
  choose! B hb hl hc using fun j (hj : j ∈ J) => d.pop h ((hJ j).mp hj).1
    (((hJ j).mp hj).2.trans (h.level_mono (by norm_num)))
  let D := J.biUnion (fun j => S \ B j)
  let E := S \ D
  have he : E ⊆ S := sdiff_subset
  refine ⟨E,he,?_,?_⟩
  · have h₁ : (D.card:ℝ) ≤ exp (-q)*P.card := by
      apply (Nat.cast_le.mpr card_biUnion_le).trans
      rw [Nat.cast_sum]
      apply (sum_le_sum hl).trans
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]; linarith [h.size]
    have h₂ : S \ E ⊆ D := fun x hx => by
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h' => h₄ (mem_sdiff.mpr ⟨h₃,h'⟩)
    have hs := d.state.family.sub
    linarith [loss_card hs,loss_card he,loss_card (he.trans hs),d.loss,
      (Nat.cast_le.mpr (card_le_card h₂)).trans h₁]
  · intro j hj hj' t
    have hJ' := (hJ j).mpr ⟨hj,hj'⟩
    have h₂ : E ⊆ B j := by
      intro x hx
      obtain ⟨hx,hd⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h' => hd (mem_biUnion.mpr
        ⟨j,hJ',mem_sdiff.mpr ⟨hx,h'⟩⟩)
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h₂))).trans (hc j hJ' t)

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

variable {r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sh (q : ℝ) := 400*firstLevel q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem select_index (h : Large n q C) (hr : exp (-level q 8000) ≤ r)
    (hs : r < exp (-level q 410)) :
    ∃ j : ℕ, level q 400 ≤ j ∧ (j:ℝ) ≤ level q 8000 ∧ exp (sh q)*r ≤ (exp j)⁻¹ ∧
      49*exp (-1.9*j) ≤ r^(1.75:ℝ) := by
  have hp := (exp_pos _).trans_le hr
  have ha := (le_log_iff_exp_le hp).mpr hr
  have hb := (log_lt_iff_lt_exp hp).mpr hs
  have hd : 0 < sh q := by
    have := h.posq
    unfold sh firstLevel
    positivity
  have hd' : sh q ≤ level q 400 := by
    unfold sh
    linarith [h.first_small,h.level_mono (show (1:ℝ) ≤ 400 by norm_num),level_pos q 400]
  have hh := h.step (show (400:ℝ)+1 ≤ 410 by norm_num)
  have ht := h.tall (show (1:ℝ) ≤ 400 by norm_num)
  let j := ⌊-log r-sh q⌋₊
  have h₁ : (j:ℝ) ≤ -log r-sh q := Nat.floor_le (by linarith)
  have h₂ : -log r-sh q < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨j,by linarith,by linarith,?_,?_⟩
  · rw [← Real.exp_neg,← Real.log_le_iff_le_exp (by positivity),log_mul (exp_pos _).ne' hp.ne',
      log_exp]
    linarith
  · have hc : (49:ℝ) ≤ exp (level q 400) := by linarith [Real.add_one_le_exp (level q 400)]
    apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
    rw [← Real.exp_add,Real.rpow_def_of_pos hp,exp_le_exp]
    linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Test.spread (hE : Test a q E) (h : Regime P q C) (hs : E ⊆ P)
    {f : ℂ → ℂ} (hf : ∀ x, a.val x = (exp (sh q)) • f x) :
    Spatial.Spread (E.image f) (P.card * spreadF q) (exp (-level q 8000)) 1.75 := by
  intro x r hr
  have hp := (exp_pos _).trans_le hr
  by_cases h₀ : exp (-level q 410) ≤ r
  · have hh : 1 ≤ spreadF q*r^(1.75:ℝ) := by
      rw [spreadF,Real.rpow_def_of_pos hp,← Real.exp_add,Real.one_le_exp_iff]
      linarith [(le_log_iff_exp_le hp).mpr h₀,h.step (show (410:ℝ)+1 ≤ 450 by norm_num),
        level_pos q 410]
    rw [mul_assoc]
    exact le_trans (Nat.cast_le.mpr ((card_filter_le ..).trans
      (card_image_le.trans (card_le_card hs)))) (le_mul_of_one_le_right (by positivity) hh)
  obtain ⟨j,hj,hj',hjr,hk⟩ := select_index h.toLarge hr (not_le.mp h₀)
  let D := E.filter fun y => ‖f y - x‖ ≤ r
  have hd : disk (E.image f) x r ⊆ D.image f := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,hz'⟩)
  let v := (exp j)⁻¹
  have ht : ((D.image (fun z => label v (a.val z))).card:ℝ) ≤ 49 := by
    apply le_trans (cells_few a.val (m:=2) (by unfold v; positivity) ?_) (by norm_num)
    intro y hy z hz
    rw [hf,hf,← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    have h₁ := (mem_filter.mp hy).2
    have h₂ := (mem_filter.mp hz).2
    have h₃ : ‖f y - f z‖ ≤ 2*r := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (f y) x (f z),norm_sub_rev x (f z)]
    push_cast
    unfold v
    linarith [mul_le_mul_of_nonneg_left h₃ (exp_pos (sh q)).le]
  have h₁ : (D.card:ℝ) ≤ 49*(exp (-1.9*j)*P.card) := by
    refine occupancy ht (by positivity) (fun y _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
        (show D ⊆ E from filter_subset ..)))).trans (hE j hj hj' _))
  apply (Nat.cast_le.mpr ((card_le_card hd).trans card_image_le)).trans
  apply h₁.trans
  have h₂ : 1 ≤ spreadF q := Real.one_le_exp (level_pos ..).le
  rw [← mul_assoc,mul_comm _ (P.card:ℝ)]
  exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₂) (by positivity))

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initial (h : Regime P q C) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ 2*exp (-q)*P.card ∧
      ∃ d c : ℂ, d ≠ 0 ∧ (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spatial.Spread (E.image (direct d c)) (P.card * spreadF q)
          (exp (-level q 8000)) 1.75 := by
  obtain ⟨S,a,G,hS⟩ := get_data h
  obtain ⟨E,he,hl,hE⟩ := hS.collect h
  obtain ⟨d,c,hd,ha⟩ := hS.affine
  let v : ℂ := exp (sh q)
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have hf (x) : a.val x = exp (sh q) • direct (d/v) (c/v) x := by
    rw [ha,Complex.real_smul,direct]
    change _ = v * _
    field_simp
  have he' := he.trans hS.state.family.sub
  refine ⟨E,he',hl,d/v,c/v,div_ne_zero hd hv,?_,hE.spread h he' hf⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have hb : ‖a.val y‖ ≤ exp (sh q) := hS.state.family.bounded true y (he hy)
  rw [hf,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hb
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (exp_pos (sh q))

end Erdos89.Scale.Physical

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thin_enough (hn : Large n q C) (hb : exp (3*q) ≤ b) (hd : ¬Dense E n b 256) :
    (E.card:ℝ) ≤ exp (-q)*n := by
  have h₀ : 256 ≤ exp q := by linarith [hn.size,Real.add_one_le_exp q]
  by_contra! hh
  apply hd
  unfold Dense
  calc
    _ ≤ exp q*(n:ℝ)^2 := by gcongr
    _ = exp (3*q) * (exp (-q)*n)^2 := by
      rw [mul_pow,← mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
      norm_num
      ring_nf; simp
    _ ≤ _ := by gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Spread.extend (hs : Spread P (n*F) (Z^100)⁻¹ 1.75)
    (sc : ScaleOK n Z F) (ht : exp T = Z^100)
    (hZ : exp (T/100) = Z)
    (he : E ⊆ P) (hf : ∀ x ∈ E, people P (Z^100)⁻¹ (label (Z^100)⁻¹ x) ≤ n/Z^177) :
    Spread E (n*F) (exp (-(1.01*T))) 1.75 := by
  intro x r hr
  have hn := sc.npos
  have hz := sc.pos
  have hf' := sc.Fpos
  have ht' : 0 ≤ T := one_le_exp_iff.mp (ht.symm ▸ one_le_pow₀ sc.one)
  rcases le_total (Z^100)⁻¹ r with hu|hu
  · exact hs.mono he x r hu
  let D := disk E x r
  let v := (Z^100)⁻¹
  have hm : ((D.image (label v)).card:ℝ) ≤ 49 := by
    refine le_trans (cells_few id (m:=2) (T:=D) sc.tiny ?_) (by norm_num)
    intro y hy z hz'
    apply (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
    have hy' := (mem_filter.mp hy).2
    have hz'' := (mem_filter.mp hz').2
    simp only [id_eq,Nat.cast_ofNat]
    linarith [norm_sub_rev x z]
  have hd : D ⊆ P := (filter_subset ..).trans he
  have h₁ : (D.card:ℝ) ≤ 49*(n/Z^177) := by
    exact occupancy hm (by positivity) (fun y hy =>
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hd))).trans
        (hf y (mem_filter.mp hy).1))
  apply h₁.trans
  rw [div_eq_mul_inv,mul_comm _ (_ * _),mul_right_comm]
  apply mul_le_mul (by have := sc.wide; gcongr; linarith) _ (by positivity) (by positivity)
  refine le_trans ?_ (rpow_le_rpow (exp_pos _).le hr (by norm_num : (0:ℝ) ≤ 1.75))
  rw [← hZ,← Real.exp_nat_mul,← exp_neg,← Real.exp_mul,exp_le_exp]
  norm_num
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extend_one (hn : Large n q C) (hq : Quota n b (spreadF q))
    (hb : exp (3*q) ≤ b) (ht : level q 7000 ≤ T) (hu : 3.3*T ≤ log n)
    (hp : P.card ≤ n) (hd : ∀ x ∈ P, ‖x‖ ≤ 1) (hf : Few P n b)
    (hs : Spread P (n*spreadF q) (exp (-T)) 1.75) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-q)*n ∧
      Spread E (n*spreadF q) (exp (-(1.01*T))) 1.75 := by
  let Z := exp (T/100)
  let v := (Z^100)⁻¹
  have hz : exp T = Z^100 := by
    unfold Z
    rw [← exp_nat_mul]; congr 1; norm_num; ring
  rw [exp_neg,hz] at hs
  have sc : ScaleOK n Z (spreadF q) := by
    refine ⟨by linarith [hq.big,hq.ratio],?_,?_,?_⟩
    · unfold spreadF Z
      rw [exp_le_exp]
      linarith [hn.step (show (450:ℝ)+1 ≤ 7000 by norm_num),level_pos q 450]
    · rw [hn.log,spreadF,exp_le_exp]
      linarith [hn.level_ge (show (1:ℝ) ≤ 450 by norm_num),hn.size]
    · unfold Z
      rw [← exp_nat_mul,← le_log_iff_exp_le hq.npos]
      norm_num
      linarith
  let B := P.filter fun x => (n:ℝ)/Z^177 ≤ people P v (label v x)
  have hB : Whole v B P := Whole.choose P v (fun t => n/Z^177 ≤ people P v t)
  have hT : Traffic B n Z (spreadF q) := by
    refine ⟨sc,fun _ h => hd _ (hB.sub h),(card_le_card hB.sub).trans hp,hs.mono hB.sub,?_⟩
    intro t ht'
    rw [hB.exact ht']
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht'
    exact (mem_filter.mp hx).2
  have hlog : level q 3000 ≤ b := by
    apply le_trans _ hb; unfold level; rw [exp_le_exp]; linarith [hn.size]
  have hl := thin_enough hn hb (hT.impossible hn hq hlog ht hz (hf.sub hB.sub))
  refine ⟨P \ B,sdiff_subset,?_,hs.extend sc hz rfl sdiff_subset ?_⟩
  · apply le_trans _ hl
    exact Nat.cast_le.mpr (card_le_card fun x hx => by
      obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h => hh (mem_sdiff.mpr ⟨hx,h⟩))
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
    exact le_of_not_ge fun h => hb (mem_filter.mpr ⟨hx,h⟩)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem iterate_spread (hn : Large n q C) (hq : Quota n b (spreadF q))
    (hb : exp (3*q) ≤ b) (hp : P.card ≤ n) (hd : ∀ x ∈ P, ‖x‖ ≤ 1) (hf : Few P n b)
    (hs : Spread P (n*spreadF q) (exp (-level q 8000)) 1.75)
    (j : ℕ) (hu : 3.3*T ≤ log n) (ht : T ≤ level q 8000*(1.01:ℝ)^j) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ j*exp (-q)*n ∧
      Spread E (n*spreadF q) (exp (-T)) 1.75 := by
  induction j generalizing T with
  | zero =>
    simp only [pow_zero,mul_one] at ht
    refine ⟨P,Subset.rfl,by simp,fun x r hr => hs x r ?_⟩
    exact (exp_le_exp.mpr (neg_le_neg ht)).trans hr
  | succ j ih =>
    by_cases hw : T ≤ level q 8000
    · refine ⟨P,Subset.rfl,by simp; positivity,fun x r hr => hs x r ?_⟩
      exact (exp_le_exp.mpr (neg_le_neg hw)).trans hr
    have h₀ : level q 7000 ≤ T/1.01 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.01)]
      linarith [lt_of_not_ge hw,hn.step (show (7000:ℝ)+1 ≤ 8000 by norm_num),level_pos q 7000]
    have h₁ : 3.3*(T/1.01) ≤ log n := by
      rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 1.01)]
      linarith [lt_of_not_ge hw,level_pos q 8000]
    have h₂ : T/1.01 ≤ level q 8000*(1.01:ℝ)^j := by
      rw [pow_succ,← mul_assoc] at ht
      rwa [div_le_iff₀ (by norm_num : (0:ℝ) < 1.01)]
    obtain ⟨E,he,hl,hs⟩ := ih h₁ h₂
    obtain ⟨B,hB,hb',hs'⟩ := extend_one hn hq hb h₀ h₁
      ((card_le_card he).trans hp) (fun _ h => hd _ (he h)) (hf.sub he) hs
    rw [mul_div_cancel₀ _ (by norm_num : (1.01:ℝ) ≠ 0)] at hs'
    refine ⟨B,hB.trans he,?_,hs'⟩
    push_cast
    linarith [loss_card he,loss_card hB,loss_card (hB.trans he)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def manySteps (q : ℝ) := ⌈20000*q⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem manySteps_enough (hn : Large n q C) :
    log n / 3.3 ≤ level q 8000 * (1.01:ℝ)^(manySteps q) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.pos
  have hl : log n ≤ exp (100*q) := by
    rw [← hn.log]; exact Real.log_le_log hp (show (n:ℝ) ≤ 2*n by linarith)
  have h₁ : 1 ≤ level q 8000 := by linarith [hn.tall (show (1:ℝ) ≤ 8000 by norm_num)]
  apply le_trans (b:=exp (100*q)) (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3.3)]; linarith [exp_pos (100*q)])
  apply le_trans _ (le_mul_of_one_le_left (by positivity) h₁)
  conv_rhs => lhs; rw [← exp_log (by norm_num : (0:ℝ) < 1.01)]
  rw [← exp_nat_mul,exp_le_exp]
  have h₂ : 1/200 ≤ Real.log (1.01:ℝ) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1.01)]
  have h₃ : 20000*q ≤ (manySteps q:ℝ) := Nat.le_ceil _
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (manySteps q))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem manySteps_loss (hn : Large n q C) :
    ((manySteps q:ℝ)+2)*exp (-q) ≤ exp (-q/2) := by
  have h := hn.very_small
  have hq := hn.posq
  have he : Cap (manySteps q:ℝ) (q/4) := by
    have h₀ : Cap (20000*q) (q/8) := by ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast); linarith [hn.size]
    exact (h₀.ceil (by positivity)).mono (by linarith [hn.size])
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [hn.size]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Regime_quota (h : Regime P q C) (hc : 1 ≤ C)
    (hr : Cap (1024*credit+64) q) (hm : LowCost M) (hm' : 1 ≤ M) (hM : M ≤ exp q) :
    ∃ b, Quota P.card b (spreadF q) ∧ exp (3*q) ≤ b ∧ Few P P.card b := by
  let b := ⌈exp (3*q)⌉₊
  have hb : exp (3*q) ≤ b := Nat.le_ceil _
  have hb' : Cap (b:ℝ) (4*q) := ((Cap.unit _).ceil
    (show 0 ≤ 3*q by linarith [h.size])).mono (by linarith [h.size])
  have hbp : Cap ((b:ℝ)^10) (40*q) := by ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast); linarith [h.size]
  have hq : exp q ≤ b := (exp_le_exp.mpr (by linarith [h.size])).trans hb
  refine ⟨b,⟨?_,?_,?_,?_,⟨C,hc,h.incidences,h.const.le.trans hq,?_⟩,
    ⟨M,hm',hm,hM.trans hq⟩⟩,hb,?_⟩
  · linarith [h.size,Real.add_one_le_exp q]
  · rw [h.card]; exact hbp.le.trans (exp_le_exp.mpr (by linarith [h.big,h.size]))
  · exact hb'.le.trans (exp_le_exp.mpr (by
      linarith [h.level_ge (show (1:ℝ) ≤ 450 by norm_num),h.size]))
  · rw [spreadF,log_exp,level]
    exact (exp_le_exp.mpr (by linarith [h.size])).trans hq
  · have := h.const
    apply le_trans _ hb
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  · have hv := h.distances h.ratio_le
    unfold Few
    conv_rhs => rw [h.card]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem to_root (hn : Large n q C) (hF : 1 ≤ F)
    (hp : P.card ≤ n)
    (hs : Spread P (n*F) (exp (-(log n / 3.3))) 1.75) :
    Spread P (n*F) (√n)⁻¹ 1.05 := by
  let Z := exp (log n / 330)
  have hz : 1 ≤ Z := one_le_exp (by linarith [hn.big,hn.size])
  have he : exp (-(log n / 3.3)) = (Z^100)⁻¹ := by
    rw [exp_neg]
    unfold Z
    rw [← exp_nat_mul]
    norm_num
    ring_nf
  have hg : √(n:ℝ) = Z^165 := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.pos
    unfold Z
    rw [← exp_nat_mul]
    conv_lhs => rw [← exp_log hn',← Real.exp_half]
    norm_num; ring_nf
  rw [he] at hs
  rw [hg]
  exact scale_spread hz hF hp hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem extended (h : Regime P q C) (hc : 1 ≤ C)
    (hr : Cap (1024*credit+64) q) (hm : LowCost M) (hm' : 1 ≤ M) (hM : M ≤ exp q) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-q/2)*P.card ∧
      ∃ d c : ℂ, d ≠ 0 ∧ (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spread (E.image (direct d c)) (P.card*spreadF q) (√P.card)⁻¹ 1.05 := by
  obtain ⟨b,hq,hb,hf⟩ := Regime_quota h hc hr hm hm' hM
  obtain ⟨U,hu,hl,d,c,hd,hp,hs⟩ := Physical.initial h
  let F := direct d c
  have hk : (U.image F).card = U.card := card_image_of_injective _ (direct_injective hd c)
  have h₁ : Few (U.image F) P.card b := by
    unfold Few
    rw [show distinctDistances (U.image F) = _ from distinctDistances_direct hd c U]
    exact hf.sub hu
  have h₂ : (U.image F).card ≤ P.card := hk.trans_le (card_le_card hu)
  have h₃ : 3.3*(log P.card / 3.3) ≤ log P.card := by
    rw [mul_div_cancel₀ _ (by norm_num : (3.3:ℝ) ≠ 0)]
  obtain ⟨B,hB,hL,hS⟩ := iterate_spread h.toLarge hq hb h₂ hp h₁ hs (manySteps q)
    h₃ (manySteps_enough h.toLarge)
  let E := U.filter fun x => F x ∈ B
  have he : E ⊆ U := filter_subset ..
  have he' : E.image F = B := by
    refine Subset.antisymm (image_subset_iff.mpr fun x hx => (mem_filter.mp hx).2) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB hy)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
  have he'' : (B.card:ℝ) = E.card := by
    rw [← he',card_image_of_injective _ (direct_injective hd c)]
  refine ⟨E,he.trans hu,?_,d,c,hd,?_⟩
  · have hv := mul_le_mul_of_nonneg_right (manySteps_loss h.toLarge)
      (Nat.cast_nonneg (α:=ℝ) P.card)
    have hv' := loss_card hB
    rw [hk] at hv'
    linarith [loss_card hu,loss_card (he.trans hu)]
  · change (∀ x ∈ E.image F, ‖x‖ ≤ 1) ∧ Spread (E.image F) _ _ _
    rw [he']
    exact ⟨fun _ h' => hp _ (hB h'),to_root h.toLarge hq.oneF ((card_le_card hB).trans h₂) hS⟩

end Erdos89.Spatial

end
end


/- SpreadResult -/
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def push (d c : ℂ) : Segment → Segment := Prod.map (direct d c) (direct d c)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def carry (d c : ℂ) : Comparison → Comparison := Prod.map (push d c) (push d c)

variable {d c : ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem push_inj (hd : d ≠ 0) (c : ℂ) : Function.Injective (push d c) :=
  (direct_injective hd c).prodMap (direct_injective hd c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem push_mem (hd : d ≠ 0) (c : ℂ) (hp : p ∈ P.offDiag) :
    push d c p ∈ (P.image (direct d c)).offDiag := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hp
  exact mem_offDiag.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂,
    (direct_injective hd c).ne h₃⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem push_vec (d c : ℂ) (p : Segment) : vec (push d c p) = d*vec p := by
  simp [push,direct,vec,mul_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem carry_mem (hd : d ≠ 0) (c : ℂ) (hz : z ∈ All P) :
    carry d c z ∈ All (P.image (direct d c)) := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp hz
  refine mem_comparisons.mpr ⟨push_mem hd c h₁,push_mem hd c h₂,?_⟩
  simpa [lengthOf,carry,push,dist_direct] using congrArg (fun x => ‖d‖ * x) h₃

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem push_cap (hd : d ≠ 0) (c : ℂ) (hp : LineCap P b p) :
    LineCap (P.image (direct d c)) b (push d c p) := by
  unfold LineCap
  apply le_trans _ hp
  apply le_trans _ (card_image_le (f:=direct d c) (s:=P.filter (Spin.Joined p)))
  apply card_le_card
  intro x hx
  obtain ⟨hx,t,he⟩ := mem_filter.mp hx
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  apply mem_image_of_mem
  refine mem_filter.mpr ⟨hx',t,mul_left_cancel₀ hd ?_⟩
  rw [push_vec] at he
  simp only [push,Prod.map_fst,direct] at he
  linear_combination he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem twist_prod (i : Bool) (x y : ℂ) : twist i (x*y) = twist i x * twist i y := by
  cases i <;> simp [twist]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem carry_slope (hd : d ≠ 0) (c : ℂ) (hz : z ∈ All P) (i : Bool) :
    (move i (carry d c z)).u * twist i d = d*(move i z).u := by
  have hh : twist i (vec z.1) ≠ 0 := by
    have hv : vec z.1 ≠ 0 := sub_ne_zero.mpr (mem_offDiag.mp (mem_comparisons.mp hz).1).2.2.symm
    exact norm_ne_zero_iff.mp (by rw [twist_norm]; exact norm_ne_zero_iff.mpr hv)
  apply mul_right_cancel₀ hh
  have he := send_vec i (carry_mem hd c hz)
  change vec (push d c z.2) = _ * twist i (vec (push d c z.1)) at he
  rw [push_vec,push_vec,twist_prod,send_vec i hz] at he
  rw [mul_assoc,mul_assoc]
  exact he.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem carry_send (hd : d ≠ 0) (c : ℂ) (hz : z ∈ All P) (i : Bool) (x : ℂ) :
    send i (move i (carry d c z)) (direct d c x) = direct d c (send i (move i z) x) := by
  have he := send_sub i (move i (carry d c z)) (direct d c x) (carry d c z).1.1
  rw [send_fst] at he
  change _ - direct d c z.2.1 = _ * twist i (direct d c x - direct d c z.1.1) at he
  have he' := send_sub i (move i z) x z.1.1
  rw [send_fst] at he'
  rw [show direct d c x - direct d c z.1.1 = d*(x-z.1.1) by simp [direct,mul_sub],
    twist_prod,← mul_assoc,carry_slope hd c hz,mul_assoc,← he'] at he
  rw [sub_eq_iff_eq_add.mp he]
  unfold direct
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem carry_freq (hd : d ≠ 0) (c : ℂ) (hz : z ∈ All P) (i : Bool) :
    Spin.freq i (P.image (direct d c)) (move i (carry d c z)) ≤ Spin.freq i P (move i z) := by
  apply le_trans _ (card_image_le (f:=direct d c) (s:=dom i P (move i z)))
  apply card_le_card
  intro y hy
  obtain ⟨hy,h⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [carry_send hd c hz] at h
  obtain ⟨t,ht,he⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,(direct_injective hd c he) ▸ ht⟩)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}

variable {I : Finset (Finset Label)} {X Y : Finset Label}

open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def LowOn (E : Finset ℂ) (n : ℕ) (F M : ℝ) :=
  ∀ U ⊆ E, ∀ (A : Finset Comparison) (B : ℕ), A ⊆ All U →
    (∀ r ∈ A, LineCap U B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i U (move i r):ℝ) ≤ √n * F^50) →
    (A.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem LowCost.original (hm : LowCost M) (h : LowScale (√n) F n)
    {d c : ℂ} (hd : d ≠ 0) (he : E.card ≤ n) (hp : ∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1)
    (hs : Spread (E.image (direct d c)) (n*F) (√n)⁻¹ 1.05) :
    LowOn E n F M := by
  intro U hu A B ha hl hf
  have hi : Function.Injective (carry d c) :=
    (push_inj hd c).prodMap (push_inj hd c)
  have h₁ := image_mono (direct d c) hu
  rw [← card_image_of_injective A hi]
  apply hm h (card_image_le.trans ((card_le_card hu).trans he))
    (fun _ hx => hp _ (h₁ hx)) (hs.mono h₁)
  · exact image_subset_iff.mpr (fun z hz => carry_mem hd c (ha hz))
  · intro z hz'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
    exact push_cap hd c (hl z hz)
  · intro z hz' i
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
    exact (Nat.cast_le.mpr (carry_freq hd c (ha hz) i)).trans (hf z hz i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem root_scale (h : Large n q C) : LowScale (√n) (spreadF q) n := by
  have h₀ : 100 ≤ spreadF q := by
    unfold spreadF
    linarith [Real.add_one_le_exp (level q 450),h.tall (show (1:ℝ) ≤ 450 by norm_num)]
  refine ⟨h₀,Real.le_sqrt_of_sq_le ?_,(Real.sq_sqrt (Nat.cast_nonneg _)).le,?_⟩
  · conv_rhs => rw [h.card]
    unfold spreadF
    rw [← pow_mul,← exp_nat_mul,exp_le_exp]
    norm_num
    apply le_trans _ h.scale.le
    unfold level; ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast); linarith [h.size]
  · rw [h.log,spreadF,exp_le_exp]
    linarith [h.level_ge (show (1:ℝ) ≤ 450 by norm_num),h.size]

open Filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def fieldSpread (n : ℕ) := spreadF (W n / 100)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spread_result :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-W n/200)*n ∧
      LowOn E n (fieldSpread n) M ∧
      ∃ d c : ℂ, d ≠ 0 ∧ (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spread (E.image (direct d c)) (n*fieldSpread n) (√n)⁻¹ 1.05 := by
  obtain ⟨M,hM,hm⟩ := low_cost
  obtain ⟨C,hC,hc⟩ := sparse_count
  have ht := Real.tendsto_exp_atTop.comp
    (tendsto_W.atTop_div_const (show (0:ℝ)<100 by norm_num))
  refine ⟨M,hM,?_⟩
  filter_upwards [Scale.eventually_large C (by linarith),
    ht.eventually_ge_atTop M,ht.eventually_ge_atTop (1024*credit+64)] with n hn h₁ h₂
  rintro P rfl hp
  have hr : Regime P (W P.card/100) C := ⟨hn,hp,hc⟩
  obtain ⟨E,he,hl,d,c,hd,hE,hs⟩ := extended hr hC ⟨by have := credit_pos; positivity,h₂⟩ hm hM h₁
  exact ⟨E,he,by convert hl using 2; ring_nf,hm.original (root_scale hn) hd (card_le_card he)
    hE hs,d,c,hd,hE,hs⟩

end Erdos89.Spatial

end
end


/- TwoRoutes -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def weight (P : Finset ℂ) (H : ℝ) (E : Finset Segment) := √E.card + 2*(P.card/H)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def paid (P : Finset ℂ) (H : ℝ) (E : Finset Segment) (g : Motion) :=
  if H ≤ pop E g then pop E g ^ 2 / weight P H E else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_pos (hn : 0 < P.card) (hH : 0 < H) (E : Finset Segment) :
    0 < weight P H E := by unfold weight; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem paid_nn (hn : 0 < P.card) (hH : 0 < H) (E : Finset Segment) (g : Motion) :
    0 ≤ paid P H E g := by
  unfold paid
  have := weight_pos hn hH E
  split <;> positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem paid_sum (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) (he : E ⊆ P ×ˢ P) :
    ∑ g ∈ G, paid P H E g ≤ 16*C*L P.card*E.card := by
  unfold paid
  rw [← sum_filter,← sum_div,div_le_iff₀ (weight_pos hn (by linarith : 0 < H) _)]
  apply le_trans (hC.middle_high hc hH
    (fun _ h => hg _ (mem_filter.mp h).1) he (fun _ h => (mem_filter.mp h).2))
  unfold weight
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def bin (D : Finset Segment) (f : Segment → ι) (i : ι) :=
  D.filter fun x => f x = i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pay_total (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) (he : D ⊆ P ×ˢ P) (f : Segment → ι) :
    ∑ g ∈ G, ∑ i ∈ D.image f, paid P H (bin D f i) g ≤ 16*C*L P.card*P.card^2 := by
  rw [sum_comm]
  refine (sum_le_sum fun i hi => paid_sum hC hc hn hH hg
    (show bin D f i ⊆ P ×ˢ P from (filter_subset ..).trans he)).trans ?_
  rw [← mul_sum,← Nat.cast_sum]
  have hl := log_scale_nonneg P.card
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold bin
  rw [← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem f hx)]
  exact (Nat.cast_le.mpr (card_le_card he)).trans_eq (by rw [card_product,Nat.cast_mul,sq])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pay_motion (hn : 0 < P.card) (hH : 2 ≤ H) (hg : Middle P H g)
    (f : Segment → ι) {I : Finset ι} (hi : I ⊆ D.image f)
    (hw : ∑ i ∈ I, weight P H (bin D f i) ≤ δ*P.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    (∑ i ∈ I, pop (bin D f i) g)^2 ≤
      2*δ*(mass P g^2 + P.card * ∑ i ∈ D.image f, paid P H (bin D f i) g) := by
  have hp : 0 < H := by linarith
  let J := I.filter fun i => H ≤ pop (bin D f i) g
  let K := I.filter fun i => ¬H ≤ pop (bin D f i) g
  let w := fun i => weight P H (bin D f i)
  let y := fun i => paid P H (bin D f i) g
  have hw' (i) : 0 ≤ w i := (weight_pos hn hp _).le
  have hy' (i) : 0 ≤ y i := paid_nn hn hp _ _
  have hh : (∑ i ∈ J, pop (bin D f i) g)^2 ≤
      δ*P.card * ∑ i ∈ D.image f, y i := by
    have hd₀ : (∑ i ∈ J, w i) ≤ δ * P.card :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hw' _)).trans hw
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun _ _ => hw' _)
      (fun _ _ => hy' _) ?_) (mul_le_mul hd₀ (sum_le_sum_of_subset_of_nonneg
        ((filter_subset ..).trans hi) (fun _ _ _ => hy' _))
        (sum_nonneg (fun _ _ => hy' _)) (by positivity))
    intro i h
    unfold y paid w
    rw [if_pos (mem_filter.mp h).2,mul_div_cancel₀ _ (weight_pos hn hp _).ne']
  have hK : (K.card:ℝ)*H ≤ δ*mass P g := by
    have h₁ : ∑ _ ∈ K, (P.card:ℝ)/H ≤ δ*P.card := by
      refine le_trans (sum_le_sum (g:=w) ?_) ((sum_le_sum_of_subset_of_nonneg
        (show K ⊆ I from filter_subset ..) (fun _ _ _ => hw' _)).trans hw)
      intro i hi
      unfold w weight
      linarith [Real.sqrt_nonneg (↑(bin D f i).card),show (0:ℝ) ≤ P.card/H by positivity]
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hp] at h₁
    have h₂ : (K.card:ℝ) ≤ δ*H := le_of_mul_le_mul_right
      (by rwa [mul_right_comm δ] at h₁) (Nat.cast_pos.mpr hn)
    exact (mul_le_mul_of_nonneg_right h₂ hp.le).trans
      (by rw [mul_assoc,← sq]; exact mul_le_mul_of_nonneg_left hg.2.1 hd)
  have hs : (∑ i ∈ K, pop (bin D f i) g)^2 ≤ δ * mass P g^2 := by
    have h₃ : ∑ i ∈ K, pop (bin D f i) g ≤ δ*mass P g := by
      apply le_trans _ hK
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun _ h => le_of_not_ge (mem_filter.mp h).2
    apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => pop_nonneg ..) h₃ 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [← sum_filter_add_sum_filter_not I (fun i => H ≤ pop (bin D f i) g)]
  change ((∑ i ∈ J, pop (bin D f i) g) + ∑ i ∈ K, pop (bin D f i) g)^2 ≤
    2*δ*(mass P g^2+P.card * ∑ i ∈ D.image f, y i)
  linarith only [hh,hs,sq_nonneg ((∑ i ∈ J, pop (bin D f i) g) -
    ∑ i ∈ K, pop (bin D f i) g)]

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def scale (P : Finset ℂ) (C : ℝ) := C * L P.card * P.card^3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem scale_nn (P : Finset ℂ) (hc : 0 ≤ C) : 0 ≤ scale P C := by
  have := log_scale_nonneg P.card
  unfold scale; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def part (D : Finset Segment) (f : Segment → ι) (I : Finset ι) :=
  D.filter fun p => f p ∈ I

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem part_cost (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) (he : D ⊆ P ×ˢ P)
    (f : Segment → ι) (I : Motion → Finset ι) (hi : ∀ g ∈ G, I g ⊆ D.image f)
    (hw : ∀ g ∈ G, ∑ i ∈ I g, weight P H (bin D f i) ≤ δ*P.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    ∑ g ∈ G, pop (part D f (I g)) g ^2 ≤ 64*δ*scale P C := by
  have hs := hC.second hc (fun _ h => (hg _ h).1)
    (fun _ h => (hH.trans (middle_num hH (hg _ h)).1).trans (hg _ h).2.1)
  have ht := pay_total hC hc hn hH hg he f
  calc
    _ ≤ ∑ g ∈ G, 2*δ*(mass P g^2 + P.card * ∑ i ∈ D.image f, paid P H (bin D f i) g) := by
      refine sum_le_sum fun g h => ?_
      have eq : pop (part D f (I g)) g = ∑ i ∈ I g, pop (bin D f i) g := by
        unfold pop
        rw [card_eq_sum_card_fiberwise (s:=matchesOf (part D f (I g)) g)
          (t:=I g) (f:=f) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2),Nat.cast_sum]
        apply sum_congr rfl
        intro i hi
        congr 2
        ext p
        simp only [matchesOf,bin,part,mem_filter]
        grind
      rw [eq]
      exact pay_motion hn hH (hg _ h) f (hi _ h) (hw _ h) hd hd'
    _ = 2*δ*((∑ g ∈ G, mass P g^2) +
        P.card * ∑ g ∈ G, ∑ i ∈ D.image f, paid P H (bin D f i) g) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
    _ ≤ 2*δ*(16*C*P.card^3*L P.card+P.card*(16*C*L P.card*P.card^2)) := by gcongr
    _ = _ := by unfold scale; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def marked (A : Finset Comparison) (f : Segment → ι) (g : Motion) :=
  (A.filter fun z => ofPair z = g).image (fun z => f (left z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem marked_cost (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (ha : A ⊆ all P) (hg : ∀ z ∈ A, Middle P H (ofPair z)) (he : D ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D) (f : Segment → ι)
    (hw : ∀ g ∈ A.image ofPair, ∑ i ∈ marked A f g, weight P H (bin D f i) ≤ δ^2*P.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) : (A.card:ℝ) ≤ 32*δ*scale P C := by
  let G := A.image ofPair
  have hG (g) (h : g ∈ G) : Middle P H g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hg z hz
  have hi (g) (_ : g ∈ G) : marked A f g ⊆ D.image f := by
    intro i h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (hl z (mem_filter.mp hz).1)
  have h₀ := part_cost hC hc hn hH hG he f (marked A f) hi hw (sq_nonneg _) (by nlinarith)
  have hs := hC.second hc (fun _ h => (hG _ h).1)
    (fun _ h => (hH.trans (middle_num hH (hG _ h)).1).trans (hG _ h).2.1)
  have hm := motion_fibers (G:=G) ha (fun _ h => mem_image_of_mem _ h)
    (fun g => part D f (marked A f g)) (fun _ => P ×ˢ P)
    (fun z hz => mem_filter.mpr ⟨hl z hz,mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩,rfl⟩⟩)
    (fun _ h => (mem_matchesOf.mp (right_mem (ha h))).1)
  simp_rw [pop_full] at hm
  have hs' := scale_nn P hc
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply (pow_le_pow_left₀ (by positivity) hm 2).trans
  apply (sum_mul_sq_le_sq_mul_sq G _ _).trans
  exact (mul_le_mul h₀ hs (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
    (by unfold scale; ring)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem freq_sum_le {X : Type*} {U : Finset X} {f : X → ι}
    (I : Finset α) {u : α → ι} (hi : Set.InjOn u I) :
    ∑ i ∈ I, freq U f (u i) ≤ U.card := by
  rw [← sum_image hi]
  unfold freq
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_filter_le ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sqrt_sum_le {T : Finset α} {x y : α → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∑ i ∈ T, x i ≤ B) (ht : ∑ i ∈ T, y i ≤ R) :
    ∑ i ∈ T, √(x i*y i) ≤ √B*√R := by
  simp_rw [sqrt_mul (hx _)]
  exact (Real.sum_sqrt_mul_sqrt_le _ hx hy).trans (by gcongr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_sum (P : Finset ℂ) (hH : 2 ≤ H) {f : Segment → α} {I : Finset α}
    (h₀ : ∑ i ∈ I, √(freq D f i) ≤ δ^2*P.card)
    (h₁ : 2*(I.card:ℝ) ≤ δ^2*H) :
    ∑ i ∈ I, weight P H (bin D f i) ≤ (2*δ)^2*P.card := by
  have hp : 0 < H := by linarith
  have h₂ : (I.card:ℝ) * (2*(P.card/H)) ≤ δ^2 * P.card := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
  unfold weight
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  change (∑ i ∈ I, √(freq D f i)) + _ ≤ _
  linarith only [h₀,h₂,show 0 ≤ δ^2*P.card by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def aligned (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) :=
  ∀ z ∈ A, ∀ t ∈ A, ofPair z = ofPair t → (X z.1.1 = X t.1.1 ↔ Y z.2.1 = Y t.2.1)

variable {X : ℂ → ι} {Y : ℂ → κ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem aligned.mono (h : aligned A X Y) {A' : Finset Comparison} (ha : A' ⊆ A) :
    aligned A' X Y := fun _ hx _ hy => h _ (ha hx) _ (ha hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def joint (X : ℂ → ι) (Y : ℂ → κ) (k : Segment → α) (p : Segment) :=
  ((X p.1,Y p.2),k p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem marked_iff {f : Segment → α} {i : α} :
    i ∈ marked A f g ↔ ∃ z ∈ A, ofPair z = g ∧ f (left z) = i := by
  simp [marked, and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem aligned.injections (h : aligned A X Y) (k : Segment → α)
    (hk : ∀ z ∈ A, ∀ t ∈ A, ofPair z = ofPair t → X z.1.1 = X t.1.1 → k (left z) = k (left t))
    (g : Motion) :
    let I := marked A (joint X Y k) g
    Set.InjOn (fun i => i.1.1) (I:Set ((ι × κ) × α)) ∧
    Set.InjOn (fun i => i.1.2) (I:Set ((ι × κ) × α)) := by
  dsimp only
  constructor <;> intro i hi j hj he <;>
    obtain ⟨z,hz,rfl,rfl⟩ := marked_iff.mp hi <;>
    obtain ⟨t,ht,ht',rfl⟩ := marked_iff.mp hj
  · exact Prod.ext (Prod.ext he ((h _ hz _ ht ht'.symm).mp he)) (hk _ hz _ ht ht'.symm he)
  · have hh := (h _ hz _ ht ht'.symm).mpr he
    exact Prod.ext (Prod.ext hh he) (hk _ hz _ ht ht'.symm hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem marked_rows {f : Segment → α} {u : α → ι} (hu : Set.InjOn u (marked A f g))
    (hl : ∀ z ∈ A, z.1.1 ∈ U)
    (he : ∀ z ∈ A, u (f (left z)) = X z.1.1) :
    (marked A f g).card ≤ (U.image X).card := by
  rw [← card_image_iff.mpr hu]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hj
  rw [he _ hz]
  exact mem_image_of_mem _ (hl z hz)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

structure Regular (P : Finset ℂ) (C H : ℝ) : Prop where
  sparse : SparseCount C
  pos : 0 ≤ C
  nonempty : 0 < P.card
  size : 2 ≤ H

structure Good (P : Finset ℂ) (H : ℝ) (A : Finset Comparison) : Prop where
  all : A ⊆ Motion.all P
  mid : ∀ z ∈ A, Middle P H (ofPair z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Good.mono (h : Good P H A) {A' : Finset Comparison} (ha : A' ⊆ A) : Good P H A' :=
  ⟨ha.trans h.all,fun _ hz => h.mid _ (ha hz)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Good.mid_image (h : Good P H A) (g : Motion) (hg : g ∈ A.image ofPair) :
    Middle P H g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact h.mid _ hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weights_add (r : Regular P C H) {f : Segment → α} {I : Finset α}
    (h₀ : ∑ i ∈ I, √(freq D f i) ≤ δ*P.card)
    (h₁ : 2*(I.card:ℝ) ≤ δ*H) :
    ∑ i ∈ I, weight P H (bin D f i) ≤ (2*δ)*P.card := by
  have hp : 0 < H := by linarith [r.size]
  have h₂ : (I.card:ℝ) * (2*(P.card/H)) ≤ δ * P.card := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
  unfold weight
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  change (∑ i ∈ I, √(freq D f i)) + _ ≤ _
  linarith only [h₀,h₂]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joint_le {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    (i : (ι × κ) × α) :
    freq (U ×ˢ V) (joint X Y k) i ≤ freq U X i.1.1 * freq V Y i.1.2 := by
  unfold freq
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr (card_le_card _)
  intro p hp
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
  have h₂ := mem_product.mp h₀
  subst i
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h₂.1,rfl⟩,mem_filter.mpr ⟨h₂.2,rfl⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem joint_small {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    {I : Finset ((ι × κ) × α)}
    (hu : U ⊆ P) (hv : V ⊆ P)
    (hi : Set.InjOn (fun i => i.1.1) (↑I : Set ((ι × κ) × α)))
    (hj : Set.InjOn (fun i => i.1.2) (↑I : Set ((ι × κ) × α)))
    (hd : 0 ≤ δ) (he : ∀ i ∈ I, freq (U ×ˢ V) (joint X Y k) i ≤
      δ^2 * (freq U X i.1.1 * freq V Y i.1.2)) :
    ∑ i ∈ I, √(freq (U ×ˢ V) (joint X Y k) i) ≤ δ*P.card := by
  have hs := sqrt_sum_le (T:=I) (x:=fun i => freq U X i.1.1)
    (y:=fun i => freq V Y i.1.2) (fun _ => freq_nonneg ..) (fun _ => freq_nonneg ..)
    ((freq_sum_le I hi).trans (Nat.cast_le.mpr (card_le_card hu)))
    ((freq_sum_le I hj).trans (Nat.cast_le.mpr (card_le_card hv)))
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hd)
  rw [mul_sum]
  refine sum_le_sum fun i h => (Real.sqrt_le_sqrt (he i h)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem few_rows {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    {I : Finset ((ι × κ) × α)}
    (hu : U ⊆ P) (hv : V ⊆ P)
    (hi : Set.InjOn (fun i => i.1.1) (↑I : Set ((ι × κ) × α)))
    (hj : Set.InjOn (fun i => i.1.2) (↑I : Set ((ι × κ) × α)))
    (he : (I.card:ℝ) * B ≤ δ^2 * P.card)
    (hx : ∀ i ∈ I, freq U X i.1.1 ≤ B) (hd : 0 ≤ δ) :
    ∑ i ∈ I, √(freq (U ×ˢ V) (joint X Y k) i) ≤ δ*P.card := by
  have hs := sqrt_sum_le (T:=I) (x:=fun i => freq U X i.1.1)
    (y:=fun i => freq V Y i.1.2) (fun _ => freq_nonneg ..) (fun _ => freq_nonneg ..)
    ((sum_le_sum hx).trans ((show ∑ _ ∈ I, B = (I.card:ℝ)*B by simp).le.trans he))
    ((freq_sum_le I hj).trans (Nat.cast_le.mpr (card_le_card hv)))
  rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd,mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  exact le_trans (sum_le_sum fun _ _ => Real.sqrt_le_sqrt (joint_le _)) hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem disparity {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    {I : Finset ((ι × κ) × α)}
    (hv : V ⊆ P)
    (hj : Set.InjOn (fun i => i.1.2) (↑I : Set ((ι × κ) × α)))
    (he : ∀ i ∈ I, freq U X i.1.1 ≤ δ^2 * freq V Y i.1.2) (hd : 0 ≤ δ) :
    ∑ i ∈ I, √(freq (U ×ˢ V) (joint X Y k) i) ≤ δ*P.card := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((freq_sum_le I (U:=V) (f:=Y) hj).trans (Nat.cast_le.mpr (card_le_card hv))) hd)
  rw [mul_sum]
  refine sum_le_sum fun i h => (Real.sqrt_le_sqrt ((joint_le i).trans
    (mul_le_mul_of_nonneg_right (he _ h) (freq_nonneg ..)))).trans_eq ?_
  rw [mul_assoc,← sq,← mul_pow,Real.sqrt_sq (mul_nonneg hd (freq_nonneg ..))]

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev table (X : ℂ → ι) (Y : ℂ → κ) := joint X Y (fun _ => ())

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem aligned.table_inj (h : aligned A X Y) (g : Motion) :
    let I := marked A (table X Y) g
    Set.InjOn (fun i => i.1.1) (I:Set ((ι × κ) × Unit)) ∧
    Set.InjOn (fun i => i.1.2) (I:Set ((ι × κ) × Unit)) :=
  h.injections _ (by intros; rfl) g

structure Sides (P U V : Finset ℂ) (A : Finset Comparison) : Prop where
  src : U ⊆ P
  tgt : V ⊆ P
  inside : ∀ z ∈ A, z.1.1 ∈ U ∧ z.2.1 ∈ V

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sides.mono (h : Sides P U V A) {A' : Finset Comparison} (ha : A' ⊆ A) :
    Sides P U V A' := ⟨h.src,h.tgt,fun _ hz => h.inside _ (ha hz)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sides.left_mem (h : Sides P U V A) (z) (hz : z ∈ A) : left z ∈ U ×ˢ V :=
  mem_product.mpr (h.inside z hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sides.sub (h : Sides P U V A) : U ×ˢ V ⊆ P ×ˢ P :=
  product_subset_product h.src h.tgt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def skew (δ x y : ℝ) : Prop := x ≤ δ^4 * y ∨ y ≤ δ^4 * x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem skew.sqrt {x y : ℝ} (h : skew δ x y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x*y) ≤ δ^2 * (x+y) := by
  rcases h with h|h
  · apply le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hy))
    rw [mul_assoc,← sq,show δ^4 = (δ^2)^2 by ring,← mul_pow,
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) hy)]
    gcongr
    exact le_add_of_nonneg_left hx
  · apply le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hx))
    rw [mul_comm x, mul_assoc,← sq,show δ^4 = (δ^2)^2 by ring,← mul_pow,
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) hx)]
    gcongr
    exact le_add_of_nonneg_right hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem skew_cost (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hm : ∀ z ∈ A, skew δ (freq U X (X z.1.1)) (freq V Y (Y z.2.1)))
    (he : ∀ z ∈ A, 2*(P.card/H) ≤ δ^2 * (freq U X (X z.1.1) + freq V Y (Y z.2.1))) :
    (A.card:ℝ) ≤ 64*δ*scale P C := by
  rw [show 64*δ = 32*(2*δ) by ring]
  apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
    _ (by positivity) hd'
  intro g _
  let I := marked A (table X Y) g
  have hs := (freq_sum_le I (U:=U) (f:=X) (b.table_inj g).1).trans
    (Nat.cast_le.mpr (card_le_card s.src))
  have ht := (freq_sum_le I (U:=V) (f:=Y) (b.table_inj g).2).trans
    (Nat.cast_le.mpr (card_le_card s.tgt))
  calc
    _ ≤ ∑ i ∈ I, 2*δ^2*(freq U X i.1.1 + freq V Y i.1.2) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hi
      let j := table X Y (left z)
      have h := (Real.sqrt_le_sqrt (joint_le (U:=U) (V:=V) (X:=X) (Y:=Y)
        (k:=fun _ => ()) j)).trans ((hm z hz).sqrt (freq_nonneg ..) (freq_nonneg ..))
      change √(freq (U ×ˢ V) (table X Y) j) + _ ≤ 2*δ^2*(freq U X (X z.1.1)+freq V Y (Y z.2.1))
      rw [mul_assoc, two_mul (δ^2 * _)]
      exact add_le_add h (he _ hz)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add hs ht) (by positivity : 0 ≤ 2*δ^2)).trans_eq
        (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thin_cost (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hb : ∀ z ∈ A, freq U X (X z.1.1) ≤ B)
    (hl : 2*((U.image X).card:ℝ) ≤ δ^2*H)
    (he : ∀ g ∈ A.image ofPair, ((marked A (table X Y) g).card:ℝ) * B ≤ δ^4*P.card) :
    (A.card:ℝ) ≤ 64*δ*scale P C := by
  rw [show 64*δ = 32*(2*δ) by ring]
  apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
    _ (by positivity) hd'
  intro g hg
  obtain ⟨i,j⟩ := b.table_inj g
  apply weight_sum P r.size
  · refine few_rows (B:=B) s.src s.tgt i j ?_ ?_ (sq_nonneg δ)
    · rw [← pow_mul]
      exact he g hg
    · intro l hl
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hl
      exact hb _ hz
  · apply le_trans _ hl
    gcongr
    exact marked_rows i (fun z h => (s.inside z h).1) (fun _ _ => rfl)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}

structure Route (G : Finset Motion) (U V : Finset ℂ) (X : ℂ → ι) (Y : ℂ → κ)
    (k : Segment → α) : Prop where
  equiv : ∀ g ∈ G, ∀ x ∈ U, g.act x ∈ V → ∀ y ∈ U, g.act y ∈ V →
    (X x = X y ↔ Y (g.act x) = Y (g.act y))
  fixed : ∀ g ∈ G, ∀ x ∈ U, g.act x ∈ V → ∀ y ∈ U, g.act y ∈ V →
    X x = X y → k (x,g.act x) = k (y,g.act y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Split (U V : Finset ℂ) (X : ℂ → ι) (k : Segment → α) (δ : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ V, freq U (fun a => (X a,k (a,y))) (X x,k (x,y)) ≤ δ * freq U X (X x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Split.small (h : Split U V X k δ) (hd : 0 ≤ δ) (Y : ℂ → κ) (i : (ι × κ) × α) :
    freq (U ×ˢ V) (joint X Y k) i ≤ δ * (freq U X i.1.1 * freq V Y i.1.2) := by
  have hpos := freq_nonneg U X i.1.1
  rw [← mul_assoc,mul_comm]
  apply Spatial.count_by (f:=Prod.snd) (I:=V.filter fun y => Y y = i.1.2)
    _ le_rfl (by positivity)
  · intro T ht e
    rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · simp only [card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hm,hp'⟩ := mem_filter.mp (ht hp)
    subst i
    apply le_trans _ (h _ (mem_product.mp hm).1 _ (mem_product.mp hm).2)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      obtain ⟨ha,hb⟩ := mem_filter.mp (ht hq)
      have hy := e q hq p hp
      refine mem_filter.mpr ⟨(mem_product.mp ha).1,Prod.ext (congrArg (fun u => u.1.1) hb) ?_⟩
      dsimp only
      rw [show (q.1,p.2) = q from Prod.ext rfl hy.symm]
      exact congrArg Prod.snd hb
    · intro x hx y hy he
      exact Prod.ext he (e x hx y hy)
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    subst i
    exact mem_filter.mpr ⟨(mem_product.mp ha).2,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def used (U V : Finset ℂ) (f : Segment → α) (g : Motion) :=
  (matchesOf (U ×ˢ V) g).image f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem used_iff {f : Segment → α} {i : α} :
    i ∈ used U V f g ↔ ∃ x ∈ U, g.act x ∈ V ∧ f (x,g.act x) = i := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_matchesOf.mp hx
    dsimp at h₂
    subst y
    exact ⟨x,(mem_product.mp h₁).1,(mem_product.mp h₁).2,rfl⟩
  · rintro ⟨x,hx,hy,rfl⟩
    exact mem_image.mpr ⟨_, mem_matchesOf.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Route.injections (b : Route G U V X Y k) (hg : g ∈ G) :
    let I := used U V (joint X Y k) g
    Set.InjOn (fun i => i.1.1) (I:Set ((ι × κ) × α)) ∧
    Set.InjOn (fun i => i.1.2) (I:Set ((ι × κ) × α)) := by
  dsimp only
  constructor <;> intro i hi j hj he <;>
    obtain ⟨x,hx,hx',rfl⟩ := used_iff.mp hi <;> obtain ⟨y,hy,hy',rfl⟩ := used_iff.mp hj
  · exact Prod.ext (Prod.ext he ((b.equiv _ hg _ hx hx' _ hy hy').mp he))
      (b.fixed _ hg _ hx hx' _ hy hy' he)
  · have hh := (b.equiv _ hg _ hx hx' _ hy hy').mpr he
    exact Prod.ext (Prod.ext hh he) (b.fixed _ hg _ hx hx' _ hy hy' hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Route.rows (b : Route G U V X Y k) (hg : g ∈ G) :
    (used U V (joint X Y k) g).card ≤ (U.image X).card := by
  rw [← card_image_iff.mpr (b.injections hg).1]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨x,hx,-,rfl⟩ := used_iff.mp hj
  exact mem_image_of_mem _ hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Route.energy (r : Regular P C H) (hG : ∀ g ∈ G, Middle P H g)
    (hu : U ⊆ P) (hv : V ⊆ P) (b : Route G U V X Y k) (d : Split U V X k (δ^2))
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    ∑ g ∈ G, pop (U ×ˢ V) g ^2 ≤ 128*δ*scale P C := by
  let f := joint X Y k
  have hi (g) (_ : g ∈ G) : used U V f g ⊆ (U ×ˢ V).image f :=
    image_mono _ (filter_subset ..)
  have he (g) : pop (part (U ×ˢ V) f (used U V f g)) g = pop (U ×ˢ V) g := by
    unfold pop
    congr 2
    ext p
    simp only [mem_matchesOf, part, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mem_image_of_mem f (mem_matchesOf.mpr h)⟩,h.2⟩⟩
  simp_rw [← he]
  rw [show 128*δ = 64*(2*δ) by ring]
  apply part_cost r.sparse r.pos r.nonempty r.size hG (product_subset_product hu hv)
    _ _ hi _ (by positivity) hd'
  intro g hg
  obtain ⟨i,j⟩ := b.injections hg
  exact weights_add r (joint_small hu hv i j hd (fun i _ => d.small (sq_nonneg _) Y i))
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (b.rows hg)) (by norm_num : (0:ℝ) ≤ 2)).trans hl)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

structure EndCost (P : Finset ℂ) (C : ℝ) (A : Finset Comparison)
    (f : Comparison → Segment) (δ : ℝ) : Prop where
  pay : ∃ D : Finset Segment, (∀ z ∈ A, f z ∈ D) ∧
    ∑ g ∈ A.image ofPair, pop D g^2 ≤ 128*δ*scale P C

variable {f : Comparison → Segment} {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Good.full_cost (r : Regular P C H) (a : Good P H A)
    (h : ∀ z ∈ A, f z ∈ P ×ˢ P) : EndCost P C A f 1 := by
  refine ⟨_,h,?_⟩
  simp_rw [pop_full]
  have hs := r.sparse.second r.pos (fun _ h => (a.mid_image _ h).1)
    (fun _ h => (r.size.trans (middle_num r.size (a.mid_image _ h)).1).trans (a.mid_image _ h).2.1)
  have hp := scale_nn P r.pos
  unfold scale at *
  linarith only [hs,hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Route.end_cost (r : Regular P C H) (a : Good P H A)
    (hu : U ⊆ P) (hv : V ⊆ P) (hf : ∀ z ∈ A, f z ∈ U ×ˢ V)
    (b : Route (A.image ofPair) U V X Y k) (d : Split U V X k (δ^2))
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    EndCost P C A f δ :=
  ⟨_,hf, b.energy r a.mid_image hu hv d hd hd' hl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cost_pair (r : Regular P C H) (a : Good P H A)
    (h : EndCost P C A left R) (h' : EndCost P C A right T)
    (hr : 0 ≤ R) (hd : 0 ≤ δ) (hδ : R*T ≤ δ^2) :
    (A.card:ℝ) ≤ 128*δ*scale P C := by
  obtain ⟨E,he,hs⟩ := h.pay
  obtain ⟨F,hf,ht⟩ := h'.pay
  have hb := scale_nn P r.pos
  have hm := motion_fibers (G:=A.image ofPair) a.all (fun _ h => mem_image_of_mem _ h)
    (fun _ => E) (fun _ => F) he hf
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply (pow_le_pow_left₀ (by positivity) hm 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact (mul_le_mul hs ht (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hδ (sq_nonneg (scale P C))])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cost_first (r : Regular P C H) (a : Good P H A)
    (h : EndCost P C A left (δ^2)) (hd : 0 ≤ δ) :
    (A.card:ℝ) ≤ 128*δ*scale P C :=
  cost_pair r a h (a.full_cost r (fun _ hz => (mem_matchesOf.mp (right_mem (a.all hz))).1))
    (sq_nonneg _) hd (by rw [mul_one])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cost_both (r : Regular P C H) (a : Good P H A)
    (h : EndCost P C A left δ) (h' : EndCost P C A right δ) (hd : 0 ≤ δ) :
    (A.card:ℝ) ≤ 128*δ*scale P C :=
  cost_pair r a h h' hd hd (by rw [sq])

end Erdos89.Local

end
end
