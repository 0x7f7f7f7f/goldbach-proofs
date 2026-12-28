import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory1
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
open scoped Classical
noncomputable section

def atom (b : ℕ) (r : Shape) := if Bin b r.h then r.w else 0

theorem atom_pos {r : Shape} (b : ℕ) (h : 0 ≤ r.w) : 0 ≤ atom b r := by
  unfold atom
  split <;> linarith

theorem atom_sum (s : Finset ℕ) (r : Shape) :
    ∑ b ∈ s, atom b r = if ∃ b ∈ s, Bin b r.h then r.w else 0 := by
  split
  · rename_i he
    obtain ⟨b,hb,h⟩ := he
    rw [sum_eq_single_of_mem b hb,atom,ite_eq_left h]
    intro a _ ha
    exact ite_eq_right (fun hh => ha (bin_unique hh h))
  · rename_i he
    exact sum_eq_zero fun b hb => ite_eq_right (fun h => he ⟨b,hb,h⟩)

theorem atom_bound (s : Finset ℕ) {r : Shape} (h : 0 ≤ r.w) :
    ∑ b ∈ s, atom b r ≤ r.w := by
  rw [atom_sum]
  split <;> linarith

theorem atom_iff {l : ℕ} (hl : base ≤ l) (h : ℝ) :
    (∃ b ∈ Ico l (l+20), Bin b h) ↔ Hit l h := by
  constructor
  · rintro ⟨b,hb,hh⟩
    exact (bin_hit hh (base_pos hl)).mpr (mem_Ico.mp hb)
  · intro h₁
    have h₂ := index_bin ((lower_pos l).trans h₁.1)
      (h₁.2.trans (level_down (base_pos le_rfl) hl))
    exact ⟨_,mem_Ico.mpr ((bin_hit h₂ (base_pos hl)).mp h₁),h₂⟩

theorem atom_window {l : ℕ} (hl : base ≤ l) (r : Shape) :
    ∑ b ∈ Ico l (l+20), atom b r = rows l r := by
  rw [atom_sum]
  simp only [atom_iff hl,rows,Hit]

def spareAtom (b n : ℕ) :=
  (∑ d ∈ range 20, atom b (roof (nominal (column n) d) n))/20

theorem spareAtom_pos {n : ℕ} (h : start ≤ n) (b : ℕ) : 0 ≤ spareAtom b n :=
  div_nonneg (sum_nonneg (fun d _ => atom_pos b (wide_pos h).le)) (by norm_num)

theorem spareAtom_bound (s : Finset ℕ) {n : ℕ} (h : start ≤ n) :
    ∑ b ∈ s, spareAtom b n ≤ wide n := by
  unfold spareAtom
  rw [← sum_over,sum_comm,div_le_iff₀ (by norm_num)]
  have ht := sum_le_sum (s:=range 20) (fun d _ =>
    atom_bound s (r:=roof (nominal (column n) d) n) (wide_pos h).le)
  change ∑ d ∈ range 20, ∑ b ∈ s, atom b (roof (nominal (column n) d) n) ≤
    ∑ _ ∈ range 20, wide n at ht
  simpa [mul_comm] using ht

theorem spareAtom_window {l : ℕ} (hl : base ≤ l) (n : ℕ) :
    ∑ b ∈ Ico l (l+20), spareAtom b n = defaultRow l n := by
  unfold spareAtom defaultRow
  rw [← sum_over,sum_comm]
  simp only [atom_window hl]

def Live (i n : ℕ) := start ≤ n ∧ q i < column n ∧ column n ≤ q (i+1)+30

theorem no_hit {i l : ℕ} (hl : base ≤ l) (h : ¬affects i l) {n : ℕ} (hn : Live i n)
    {j : ℕ} {H : ℝ} (hj : first ≤ j) (ht : Takes j n) (hh : Bin j H) :
    rows l (roof H n) = 0 := by
  unfold rows
  apply ite_eq_right
  intro hr
  obtain ⟨hY,hu,hk⟩ := support hl hj ht hh hr
  exact h ⟨hY,hu.trans hn.2.2,(Nat.mul_le_mul_left 1000 hn.2.1.le).trans hk⟩

theorem default_spec {n d : ℕ} (hn : start ≤ n) (hd : d < 20) :
    first ≤ column n-(10+d) ∧ Takes (column n-(10+d)) n ∧
      Bin (column n-(10+d)) (nominal (column n) d) := by
  have h₁ := column_ge hn
  unfold base first at *
  have hp : 0 < column n-(10+d) := by omega
  exact ⟨by omega,⟨hn,by omega,by omega⟩,level_lt hp (by omega),le_rfl⟩

theorem no_default {i l : ℕ} (hl : base ≤ l) (h : ¬affects i l) {n : ℕ} (hn : Live i n) :
    defaultRow l n = 0 := by
  unfold defaultRow
  rw [sum_eq_zero,zero_div]
  intro d hd
  obtain ⟨hj,ht,hh⟩ := default_spec hn.1 (mem_range.mp hd)
  exact no_hit hl h hn hj ht hh

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed
open scoped Classical
noncomputable section

theorem row_eq (l : ℕ) (r : Shape) : rows l r = if Hit l r.h then r.w else 0 := by
  unfold rows Hit
  split_ifs <;> rfl

theorem half_pair {q D h : ℕ} {r t : Shape}
    (hq : first ≤ q) (_hr : 0 ≤ r.w) (ht : 0 ≤ t.w)
    (hs : r.w ≤ level q) (hw : r.w - t.w ≤ level q /400000)
    (hh : h ≤ 20)
    (hc : ∀ a, Hit a r.h → ¬Hit a t.h → ∀ b, Hit b r.h → ¬Hit b t.h →
      level (a+h)-level (b+h) ≤ (D:ℝ)/(minLabel q)^2) (s : Finset ℕ) :
    ∑ b ∈ s, (rows b r - rows b t)/changePrice q D b ≤ 1 := by
  let inside := s.filter fun b => Hit b r.h
  let lone := s.filter fun b => Hit b r.h ∧ ¬Hit b t.h
  let X := min (20:ℝ) ((lone.card:ℝ)+1/1000)
  have hX : 0 < X := by unfold X; positivity
  have hX' : X ≤ 20 := min_le_left _ _
  have h₁ (b : ℕ) (hb : b ∈ lone) : Hit b r.h := (mem_filter.mp hb).2.1
  have h₂ (a : ℕ) (ha : a ∈ lone) (b : ℕ) (hb : b ∈ lone) :
      level (a+h)-level (b+h) ≤ (D:ℝ)/(minLabel q)^2 :=
    hc a (h₁ a ha) (mem_filter.mp ha).2.2 b (h₁ b hb) (mem_filter.mp hb).2.2
  have h₃ (b : ℕ) (hb : b ∈ s) :
      X*((rows b r - rows b t)/changePrice q D b) ≤
        (if Hit b r.h ∧ ¬ Hit b t.h then 19999/20000 else 0) +
        (if Hit b r.h then 1/20000 else 0) := by
    rw [row_eq,row_eq]
    have hp := price_pos hq D b
    by_cases h₄ : Hit b r.h
    · by_cases h₅ : Hit b t.h
      · simp only [h₄,h₅,not_true_eq_false,and_false,ite_true,ite_false,zero_add]
        rw [← mul_div_assoc,div_le_iff₀ hp]
        have h₆ := mul_le_mul_of_nonneg_left hw hX.le
        have h₇ := mul_le_mul_of_nonneg_right hX' (level_nonneg q)
        linarith [price_ge hq D b]
      · have h₆ : X ≤ changeWeight q D b :=
          change_span hq h₁ hh h₂ (mem_filter.mpr ⟨hb,h₄,h₅⟩)
        simp only [h₄,h₅,not_false_eq_true,and_self,ite_true,ite_false,sub_zero]
        rw [← mul_div_assoc,div_le_iff₀ hp]
        have h₇ := mul_le_mul_of_nonneg_left hs hX.le
        have h₈ := mul_le_mul_of_nonneg_right h₆ (level_nonneg q)
        unfold changePrice
        linarith
    · simp only [h₄,false_and,ite_false,add_zero]
      split
      · exact mul_nonpos_of_nonneg_of_nonpos hX.le
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
      · simp
  have h₄ : (inside.card:ℝ) ≤ 20 := by
    exact_mod_cast (hit_card (s:=inside) (x:=r.h) (fun _ hb => (mem_filter.mp hb).2))
  have h₅ : (lone.card:ℝ) ≤ 20 := by exact_mod_cast hit_card h₁
  have h₆ := sum_le_sum h₃
  rw [← mul_sum,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h₆
  apply le_of_mul_le_mul_left _ hX
  rw [mul_one]
  apply h₆.trans
  change (lone.card:ℝ)*(19999/20000) + (inside.card:ℝ)*(1/20000) ≤ _
  exact le_min (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) lone.card])

theorem control_pair {q D : ℕ} {r t : Shape}
    (hq : first ≤ q) (hr : 0 ≤ r.w) (ht : 0 ≤ t.w)
    (ht' : t.w ≤ r.w) (hs : r.w ≤ level q) (hw : r.w - t.w ≤ level q /400000)
    (he : r.h ≤ t.h) (hgap : t.h-r.h ≤ (D:ℝ)/(minLabel q)^2)
    (s : Finset ℕ) :
    |∑ b ∈ s, (rows b r - rows b t)/changePrice q D b| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · have hd (a : ℕ) (ha : Hit a t.h) (_h₁ : ¬Hit a r.h)
        (b : ℕ) (hb : Hit b t.h) (h₂ : ¬Hit b r.h) :
        level (a+20)-level (b+20) ≤ (D:ℝ)/(minLabel q)^2 := by
      have ht₀ : r.h ≤ lower b := le_of_not_gt fun h => h₂ ⟨h,he.trans hb.2⟩
      change lower a - lower b ≤ _
      linarith [ha.1]
    have hn := half_pair hq ht hr (ht'.trans hs) (by linarith [level_nonneg q]) (by decide) hd s
    rw [neg_le,← sum_neg_distrib]
    simpa only [← neg_div,neg_sub] using hn
  · refine half_pair hq hr ht hs hw (show 0 ≤ 20 by decide) ?_ s
    intro a ha h₁ b hb _
    have hu : level a < t.h := lt_of_not_ge fun h => h₁ ⟨ha.1.trans_le he,h⟩
    simp only [Nat.add_zero]
    linarith [hb.2]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

theorem real_change {p D n m : ℕ} (hp : first ≤ p) (hD : D ≤ 256)
    (hn : start ≤ n) (hk : p < column n) (hm : n < m) (hd : m ≤ n + D)
    (H : ℝ) (s : Finset ℕ) :
    |∑ l ∈ s, (rows l (roof H n) - rows l (roof H m))/changePrice p D l| ≤ 1 := by
  have h₁ : (125000006:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n:ℝ) < m := by exact_mod_cast hm
  have h₃ : (m:ℝ) ≤ (n:ℝ)+D := by exact_mod_cast hd
  have h₄ : (D:ℝ) ≤ 256 := by exact_mod_cast hD
  have hn' : (0:ℝ) < n := by linarith
  have hm' := hn'.trans h₂
  have hv := wide_below hn hp hk
  have he : wide n - wide m ≤ wide n /400000 := by
    simp only [wide,Shape.tile]
    field_simp
    linarith
  have hy : high m ≤ high n := by
    simp only [high,Shape.tile]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hmin : minLabel p ≤ (n:ℝ) := by
    have hh := (column_iff hn (first_pos hp)).mp hk.le
    rw [minLabel,sub_le_iff_le_add,div_le_iff₀ B_pos]
    linarith
  have hclose : high n - high m ≤ (D:ℝ)/(minLabel p)^2 := by
    have ht : (minLabel p)^2 ≤ ((n:ℝ)+1)*((m:ℝ)+1) := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (minLabel_pos hp).le (by positivity)
    have he' := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) D)
    have hf := mul_le_mul_of_nonneg_right h₃ (sq_nonneg (minLabel p))
    have := minLabel_pos hp
    simp only [high,Shape.tile]
    field_simp
    linarith
  refine control_pair (r:=roof H n) (t:=roof H m) hp
    (wide_pos hn).le (wide_pos (hn.trans hm.le)).le ?_ hv.le
    (he.trans (div_le_div_of_nonneg_right hv.le (by norm_num))) ?_ ?_ s
  · exact one_div_le_one_div_of_le hn' h₂.le
  · change H-high n ≤ H-high m
    linarith
  · change (H-high m)-(H-high n) ≤ _
    linarith

theorem dummy_change {p D n m : ℕ} (hp : first ≤ p) (hD : D ≤ 256)
    (hn : start ≤ n) (hk : p < column n) (hm : n < m) (hd : m ≤ n+D)
    (he : column n = column m) (s : Finset ℕ) :
    |∑ l ∈ s, (defaultRow l n - defaultRow l m)/changePrice p D l| ≤ 1 := by
  let f := fun d l => (rows l (roof (nominal (column n) d) n) -
      rows l (roof (nominal (column n) d) m))/changePrice p D l
  have hw (d : ℕ) : |∑ l ∈ s, f d l| ≤ 1 := real_change hp hD hn hk hm hd _ s
  have hr := sum_le_sum (s:=range 20) (fun d _ => (abs_le.mp (hw d)).2)
  have hl := sum_le_sum (s:=range 20) (fun d _ => (abs_le.mp (hw d)).1)
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hr hl
  have h : ∑ l ∈ s, (defaultRow l n-defaultRow l m)/changePrice p D l =
      (∑ d ∈ range 20, ∑ l ∈ s, f d l)/20 := by
    rw [sum_comm (s:=range 20),sum_over]
    refine sum_congr rfl fun l _ => ?_
    unfold defaultRow f
    rw [← he,← sub_div,← sum_sub_distrib,← sum_over]
    ring
  rw [h]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

def ideal (l : ℕ) (r : Option Shape) (n : ℕ) :=
  match r with
  | some a => realRow l a n
  | none => defaultRow l n

def target (r : Option Shape) (n d : ℕ) :=
  match r with
  | some a => a.h
  | none => nominal (column n) d

def actual (l : ℕ) (r : Option Shape) (n d : ℕ) := rows l (roof (target r n d) n)

theorem ideal_formula (l : ℕ) (r : Option Shape) (n : ℕ) :
    ∑ d : range 20, actual l r n d * (1/20) = ideal l r n := by
  rw [sum_on _ (fun d => actual l r n d * (1/20)),← sum_mul]
  cases r with
  | none =>
    rw [ideal,defaultRow,mul_one_div]
    rfl
  | some a => simp [actual,target,ideal,realRow]; ring

theorem ideal_change {p D n m : ℕ} (hp : first ≤ p) (hD : D ≤ 256)
    (hn : start ≤ n) (hk : p < column n) (hm : n < m) (hd : m ≤ n+D)
    (he : column n = column m) (r : Option Shape) (s : Finset ℕ) :
    |∑ l ∈ s, (ideal l r n - ideal l r m)/changePrice p D l| ≤ 1 := by
  cases r with
  | none => exact dummy_change hp hD hn hk hm hd he s
  | some r => exact real_change hp hD hn hk hm hd r.h s

variable {A : Type} [Fintype A]

theorem nominal_round (i : ℕ) (r : A → Option Shape) (n : A → ℕ)
    (hn : ∀ a, Live i (n a)) :
    ∃ d : A → ℕ, (∀ a, d a < 20) ∧ ∀ l, base ≤ l →
      ∑ a, actual l (r a) (n a) (d a) ≤ ∑ a, ideal l (r a) (n a) + 20*level (q i) := by
  let O := fun _ : A => ↥(range 20)
  let p := fun b a (u : O a) => atom b (roof (target (r a) (n a) u) (n a))
  let z := fun _ : ℕ => fun a : A => fun _ : O a => (0:ℝ)
  have hp (b : ℕ) (a : A) (u : O a) : 0 ≤ p b a u := atom_pos b (wide_pos (hn a).1).le
  have hs (a : A) (u : O a) (s : Finset ℕ) : ∑ b ∈ s, p b a u ≤ level (q i) :=
    (atom_bound s (r:=roof (target (r a) (n a) u) (n a)) (wide_pos (hn a).1).le).trans
      (wide_below (hn a).1 (first_le_q _) (hn a).2.1).le
  have hx (a : A) : ∑ _ : O a, (1:ℝ)/20 = 1 := by
    rw [sum_on (range 20) (fun _ => (1:ℝ)/20)]
    norm_num
  obtain ⟨d,hd⟩ := Allocation.Quota.option p z (level_nonneg (q i)) (le_refl 0)
    (by linarith [level_pos (q_pos i)]) hp (fun _ _ _ => le_rfl) hs
    (fun _ _ _ => by simp [z]) (fun _ _ => 1/20) (fun _ _ => by norm_num) hx
  refine ⟨fun a => d a,fun a => mem_range.mp (d a).property,?_⟩
  intro l hl
  have h := sum_le_sum (s:=Ico l (l+20)) (fun b _ => hd b)
  simp only [z,sub_zero,add_zero] at h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm,sum_comm (s:=Ico l (l+20))] at h
  have h₁ (a : A) : ∑ b ∈ Ico l (l+20), ∑ u : O a, p b a u * (1/20) =
      ideal l (r a) (n a) := by
    rw [sum_comm,← ideal_formula]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul]
    exact congrArg (· * (1/20:ℝ)) (atom_window hl _)
  rw [sum_congr rfl (fun a _ => h₁ a),Nat.card_Ico,Nat.add_sub_cancel_left,Nat.cast_ofNat] at h
  simp only [p,atom_window hl] at h
  exact h

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

def delta (l : ℕ) (r : Shape) (n : ℕ) := realRow l r n - defaultRow l n
def atomDelta (b : ℕ) (r : Shape) (n : ℕ) :=
  atom b (roof r.h n) - spareAtom b n

def inStage (i : ℕ) (r : Shape) := 0 < r.h ∧ r.h ≤ level base ∧
  q i ≤ index r.h ∧ index r.h < q (i+1)

def planError (i l : ℕ) :=
  if affects i l then 20*(84/25)*level (q i) else 0

theorem stage_live {i n : ℕ} {r : Shape} (h : inStage i r) (hn : n ∈ band (index r.h)) :
    Live i n := by
  obtain ⟨_,_,hl,hu⟩ := h
  obtain ⟨hs,ha,hb⟩ := mem_band.mp hn
  exact ⟨hs,by omega,by omega⟩

theorem atomDelta_sum {l : ℕ} (hl : base ≤ l) (r : Shape) (n : ℕ) :
    ∑ b ∈ Ico l (l+20), atomDelta b r n = delta l r n := by
  unfold atomDelta delta realRow
  rw [sum_sub_distrib,atom_window hl,spareAtom_window hl]

theorem delta_zero {i l : ℕ} (hl : base ≤ l) (ha : ¬affects i l)
    {r : Shape} (hr : inStage i r) {n : ℕ} (hn : n ∈ band (index r.h)) :
    delta l r n = 0 := by
  have he := stage_live hr hn
  have hs := (first_le_q i).trans hr.2.2.1
  rw [delta,realRow,no_default hl ha he,no_hit hl ha he hs (mem_band.mp hn)
    (index_bin hr.1 hr.2.1),sub_zero]

variable {A : Type} [Fintype A]

theorem first_stage (i : ℕ) (r : A → Shape) (h : ∀ a, inStage i (r a)) :
    ∃ f : A → Block, (∀ a, f a ∈ groups (index (r a).h)) ∧
      (∀ g, g ∈ pieces g.col →
        (hits f g:ℝ) ≤ (g.size:ℝ)*(∑ a, density (index (r a).h) g.col) + 42/17) ∧
      ∀ l, base ≤ l → ∑ a, (f a).avg (delta l (r a)) ≤
        ∑ a, uniform (index (r a).h) (delta l (r a)) + planError i l := by
  let idx := fun a => index (r a).h
  have hj (a : A) : base ≤ idx a := index_ge (h a).1 (h a).2.1
  have hw (a : A) (n : ℕ) (hn : n ∈ band (idx a)) : wide n ≤ level (q i) := by
    have hs := stage_live (h a) hn
    exact (wide_below hs.1 (first_le_q _) hs.2.1).le
  obtain ⟨f,hf,hg,hb⟩ := first_round (level_pos (q_pos i)) idx hj
    (fun a b n => atom b (roof (r a).h n)) (fun _ => spareAtom)
    (fun _ b _ hn => atom_pos b (wide_pos (mem_band.mp hn).1).le)
    (fun _ b _ hn => spareAtom_pos (mem_band.mp hn).1 b)
    (fun a n hn s => (atom_bound s (r:=roof (r a).h n) (wide_pos (mem_band.mp hn).1).le).trans (hw a n hn))
    (fun a n hn s => (spareAtom_bound s (mem_band.mp hn).1).trans (hw a n hn))
  refine ⟨f,hf,hg,?_⟩
  intro l hl
  unfold planError
  split
  · let b := Ico l (l+20)
    have hb' (k : ℕ) :
        ∑ a, (f a).avg (atomDelta k (r a)) ≤
        ∑ a, uniform (idx a) (atomDelta k (r a)) + 84/25*level (q i) := hb k
    have hs := sum_le_sum (s:=b) (fun k _ => hb' k)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm,sum_comm (s:=b)] at hs
    have he : b.card = 20 := by rw [Nat.card_Ico];omega
    have hx (a : A) : ∑ k ∈ b, (f a).avg (atomDelta k (r a)) =
        (f a).avg (delta l (r a)) := by
      rw [Block.avg_sum _ _ (fun k => atomDelta k (r a))]
      simp only [b,atomDelta_sum hl]
    have hy (a : A) : ∑ k ∈ b, uniform (idx a) (atomDelta k (r a)) =
        uniform (idx a) (delta l (r a)) := by
      rw [uniform_sum _ _ (fun k => atomDelta k (r a))]
      simp only [b,atomDelta_sum hl]
    rw [sum_congr rfl (fun a _ => hx a),sum_congr rfl (fun a _ => hy a),he,
      Nat.cast_ofNat,← mul_assoc] at hs
    exact hs
  · rename_i ha
    rw [add_zero]
    apply sum_le_sum
    intro a _
    have hz := fun {n} (hn : n ∈ band (idx a)) => delta_zero hl ha (h a) hn
    unfold Block.avg uniform
    rw [sum_eq_zero (s:=(f a).stock) (fun _ hn => hz (mem_band.mpr (group_takes (hf a) hn))),
      sum_eq_zero (s:=band (idx a)) (fun _ hn => hz hn),zero_div,zero_div]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

structure Present (i : ℕ) (g : Block) : Prop where
  valid : g ∈ pieces g.col
  low : q i+10 ≤ g.col
  high : g.col < q (i+1)+10

def Suitable (g : Block) (r : Option Shape) : Prop :=
  ∀ a, r = some a → regular a ∧ a.h ≤ level base ∧ g ∈ groups (index a.h)

theorem Present.label {i : ℕ} {g : Block} (h : Present i g) {n : ℕ} (hn : n ∈ g.stock) :
    Live i n ∧ column n = g.col := by
  obtain ⟨hk,_,_,_,hs⟩ := in_piece h.valid
  obtain ⟨hu,he⟩ := (mem_labels (base_pos hk)).mp (hs hn)
  have := h.low
  have := h.high
  exact ⟨⟨hu,by omega,by omega⟩,he⟩

theorem suitable_target {n d : ℕ} {r : Option Shape} {g : Block}
    (hr : Suitable g r) (hh : start ≤ n) (hn : n ∈ g.stock) (hd : d < 20) :
    ∃ j, first ≤ j ∧ Takes j n ∧ Bin j (target r n d) := by
  cases r with
  | none => exact ⟨_,default_spec hh hd⟩
  | some a =>
    obtain ⟨ha,hu,hg⟩ := hr a rfl
    exact ⟨index a.h,(show first ≤ base by decide).trans (index_ge ha.1 hu),
      group_takes hg hn,index_bin ha.1 hu⟩

theorem price_nonneg {n : ℕ} (hn : start ≤ n) (l : ℕ) (H : ℝ) :
    0 ≤ rows l (roof H n) := by
  unfold rows
  split
  · exact (wide_pos hn).le
  · exact le_rfl

theorem ideal_nonneg {n : ℕ} (hn : start ≤ n) (l : ℕ) (r : Option Shape) :
    0 ≤ ideal l r n := by
  cases r with
  | none =>
    simp only [ideal,defaultRow]
    exact div_nonneg (sum_nonneg fun d _ => price_nonneg hn l _) (by norm_num)
  | some a => exact price_nonneg hn l a.h

variable {A : Type} [Fintype A]

theorem second_stage (i : ℕ) (u : A → Block) (r : A → Option Shape)
    (h : Full u) (hu : ∀ a, Present i (u a)) (hr : ∀ a, Suitable (u a) (r a)) :
    ∃ (n d : A → ℕ), Function.Injective n ∧ (∀ a, n a ∈ (u a).stock) ∧
      (∀ a, d a < 20) ∧ ∀ l, base ≤ l →
        ∑ a, actual l (r a) (n a) (d a) ≤
        ∑ a, (u a).avg (ideal l (r a)) + (roundError i l-planError i l) := by
  have hs (a : A) : (u a).size ≤ 2^9 := (in_piece (hu a).valid).2.2.2.1
  have hc (a : A) (n : ℕ) (hn : n ∈ (u a).stock) (m : ℕ) (hm : m ∈ (u a).stock)
      (t : ℕ) (ht : t < 9) (hlt : n < m) (hle : m ≤ n + 2^t) :
      ∀ s : Finset ℕ, |∑ l ∈ s, (ideal l (r a) n-ideal l (r a) m)/
                              changePrice (q i) (2^t) l| ≤ 1 := by
    obtain ⟨hn',hen⟩ := (hu a).label hn
    have hd : 2^t ≤ (256:ℕ) :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 8 by omega))
    exact ideal_change (first_le_q i) hd hn'.1 hn'.2.1 hlt hle
      (hen.trans ((hu a).label hm).2.symm) (r a)
  obtain ⟨n,hinj,hn,h₁⟩ := h.realize 9 hs (fun a l => ideal l (r a))
    (changePrice (q i)) (price_pos (first_le_q i)) hc
  have hn' (a : A) := ((hu a).label (hn a)).1
  obtain ⟨d,hd,h₂⟩ := nominal_round i r n hn'
  refine ⟨n,d,hinj,hn,hd,fun l hl => ?_⟩
  unfold roundError planError
  by_cases ha : affects i l
  · rw [ite_eq_left ha,ite_eq_left ha]
    linarith [h₁ l,h₂ l hl]
  · rw [ite_eq_right ha,ite_eq_right ha,sub_zero,add_zero]
    apply sum_le_sum
    intro a _
    obtain ⟨j,hj,ht,hb⟩ := suitable_target (hr a) (hn' a).1 (hn a) (hd a)
    rw [actual,no_hit hl ha (hn' a) hj ht hb]
    exact Block.avg_nonneg fun k hk => ideal_nonneg ((hu a).label hk).1.1 _ _

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

abbrev Ticket := Shape × Block
abbrev Receipt := Ticket × ℕ
def good (p : Ticket) := regular p.1 ∧ p.1.h ≤ level base ∧ p.2 ∈ groups (index p.1.h)

def useAt (g a : Block) : ℕ := if a = g then 1 else 0
def usage (v : List Block) (g : Block) := (v.map (useAt g)).sum
def need (k : ℕ) (r : Shape) := density (index r.h) k
def demand (rs : List Shape) (k : ℕ) := (rs.map (need k)).sum
def expense (l : ℕ) (p : Ticket) := p.2.avg (delta l p.1)
def floating (l : ℕ) (r : Shape) := uniform (index r.h) (delta l r)
def placed (r : Receipt) : ℕ × ℝ := (r.2,r.1.1.h)

theorem usage_append (x y : List Block) (g : Block) :
    usage (x++y) g = usage x g + usage y g := by simp [usage]
theorem demand_append (x y : List Shape) (k : ℕ) :
    demand (x++y) k = demand x k + demand y k := by simp [demand]
theorem demand_nonneg (x : List Shape) (k : ℕ) : 0 ≤ demand x k := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
  exact density_nonneg _ _

theorem usage_zero {v : List Block} {g : Block} (h : g ∉ v) : usage v g = 0 := by
  induction v with
  | nil => simp [usage]
  | cons b v ih =>
    simp only [List.mem_cons,not_or] at h
    change (useAt g b :: v.map (useAt g)).sum = _
    unfold usage at ih
    rw [List.sum_cons,ih h.2,useAt,ite_eq_right (Ne.symm h.1),add_zero]

theorem ofFn_hits {m : ℕ} (f : Fin m → Block) (g : Block) :
    usage (List.ofFn f) g = hits f g := by
  rw [usage,← List.ofFn_comp',Fin.sum_ofFn]
  simp [hits,useAt]

theorem usage_eq (v : List Block) (g : Block) : hits v.get g = usage v g := by
  rw [← ofFn_hits,List.ofFn_get]

theorem plan_list (i : ℕ) (x : List Shape)
    (h : ∀ r ∈ x, regular r ∧ inStage i r) :
    ∃ ts : List Ticket, ts.map Prod.fst = x ∧
      (∀ p ∈ ts, good p) ∧
      (∀ g, g ∈ pieces g.col →
        (usage (ts.map Prod.snd) g:ℝ) ≤ (g.size:ℝ)*demand x g.col + 42/17) ∧
      ∀ l, base ≤ l → (ts.map (expense l)).sum ≤
          (x.map (floating l)).sum + planError i l := by
  let r := x.get
  have hr (a : Fin x.length) := h (r a) (x.get_mem a)
  obtain ⟨f,hf,hu,hl⟩ := first_stage i r (fun a => (hr a).2)
  let ts := List.ofFn (fun a => (r a, f a))
  refine ⟨ts,?_,?_,?_,?_⟩
  · rw [← List.ofFn_comp']
    exact List.ofFn_get x
  · rw [List.forall_mem_ofFn_iff]
    exact fun a => ⟨(hr a).1,(hr a).2.2.1,hf a⟩
  · intro g hg
    have he : ts.map Prod.snd = List.ofFn f := by rw [← List.ofFn_comp']
    rw [he,ofFn_hits,demand,← Fin.sum_univ_fun_getElem]
    exact hu g hg
  · intro l hg
    rw [← List.ofFn_comp',Fin.sum_ofFn,← Fin.sum_univ_fun_getElem]
    exact hl l hg

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset
noncomputable section

def pool (a b : ℕ) := (Ico a b).biUnion pieces
def boundary (i : ℕ) := max base (q i+10)
def front (i : ℕ) := beginAt (boundary i)
def boxes (i : ℕ) := pool (boundary i) (boundary (i+1))

theorem boundary_ge (i : ℕ) : base ≤ boundary i := le_max_left _ _
theorem boundary_succ (i : ℕ) : boundary (i+1) = q (i+1)+10 := by
  have h := q_step i
  have h' := first_le_q i
  unfold boundary first base at *
  exact max_eq_right (by omega)

theorem boundary_le (i : ℕ) : boundary i ≤ boundary (i+1) :=
  max_le_max le_rfl (Nat.add_le_add_right (q_strict.monotone (by omega)) _)

theorem front_zero : front 0 = start := by decide
theorem front_le (i : ℕ) : front i ≤ front (i+1) := begin_mono (boundary_le i)
theorem front_gt (i : ℕ) : start ≤ front i := le_max_left _ _

theorem mem_pool {g : Block} {a b : ℕ} :
    g ∈ pool a b ↔ g ∈ pieces g.col ∧ a ≤ g.col ∧ g.col < b := by
  constructor
  · intro h
    obtain ⟨k,hk,hh⟩ := mem_biUnion.mp h
    rw [(in_piece hh).2.1]
    exact ⟨hh,mem_Ico.mp hk⟩
  · rintro ⟨he,h⟩
    exact mem_biUnion.mpr ⟨g.col,mem_Ico.mpr h,he⟩

theorem mem_boxes {g : Block} {i : ℕ} : g ∈ boxes i ↔ Present i g := by
  rw [boxes,mem_pool,boundary_succ]
  constructor
  · rintro ⟨h,he,ht⟩
    exact ⟨h,(le_max_right _ _).trans he,ht⟩
  · rintro ⟨h,he,ht⟩
    exact ⟨h,max_le (in_piece h).1 he,ht⟩

theorem pool_sum {a b : ℕ} (ha : base ≤ a) (hb : a ≤ b) (f : ℕ → ℝ) :
    ∑ g ∈ pool a b, ∑ n ∈ g.stock, f n = ∑ n ∈ Ico (beginAt a) (beginAt b), f n := by
  rw [pool,group_sum,← column_sum hb]
  exact sum_congr rfl fun k hk => pieces_total (ha.trans (mem_Ico.mp hk).1) _

theorem box_sum (i : ℕ) (f : ℕ → ℝ) :
    ∑ g ∈ boxes i, ∑ n ∈ g.stock, f n = ∑ n ∈ Ico (front i) (front (i+1)), f n :=
  pool_sum (boundary_ge i) (boundary_le i) f

theorem pool_unique {a b : ℕ} (ha : base ≤ a) (hb : a ≤ b)
    {g t : Block} (hg : g ∈ pool a b) (ht : t ∈ pool a b)
    {n : ℕ} (hn : n ∈ g.stock) (hm : n ∈ t.stock) : g = t := by
  have hh := pool_sum ha hb (fun k => if n = k then 1 else 0)
  simp only [sum_ite_eq] at hh
  have hs : (∑ x ∈ pool a b, if n ∈ x.stock then (1:ℝ) else 0) ≤ 1 :=
    hh.trans_le (by split <;> norm_num)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
  have hc : ((pool a b).filter (fun x => n ∈ x.stock)).card ≤ 1 := by exact_mod_cast hs
  exact card_le_one.mp hc g (mem_filter.mpr ⟨hg,hn⟩) t (mem_filter.mpr ⟨ht,hm⟩)

theorem box_label {g : Block} {i n : ℕ} (h : g ∈ boxes i) (hn : n ∈ g.stock) :
    n ∈ Ico (front i) (front (i+1)) := by
  obtain ⟨he,hl,hu⟩ := mem_pool.mp h
  obtain ⟨hk,_,_,_,hv⟩ := in_piece he
  obtain ⟨hs,ht⟩ := (mem_labels (base_pos hk)).mp (hv hn)
  rw [front,front,mem_interval (base_pos (boundary_ge _)) (base_pos (boundary_ge _)),ht]
  exact ⟨hs,hl,hu⟩

theorem usage_sum {v : List Block} {s : Finset Block} (hv : ∀ g ∈ v, g ∈ s)
    (f : Block → ℝ) :
    (v.map f).sum = ∑ g ∈ s, (usage v g:ℝ)*f g := by
  induction v with
  | nil => simp [usage]
  | cons a v ih =>
    simp only [List.forall_mem_cons] at hv
    rw [List.map_cons,List.sum_cons,ih hv.2]
    simp [usage,useAt,add_mul,ite_mul,sum_add_distrib,hv.1]

def extra (s : Finset Block) (v : List Block) :=
  s.toList.flatMap fun g => List.replicate (g.size-usage v g) g

theorem extra_mem {s : Finset Block} {v : List Block} {g : Block} (h : g ∈ extra s v) : g ∈ s := by
  obtain ⟨a,ha,hg⟩ := List.mem_flatMap.mp h
  rw [(List.mem_replicate.mp hg).2]
  exact mem_toList.mp ha

theorem repeat_sum {α β : Type} [AddCommMonoid β] (xs : List α) (w : α → ℕ) (f : α → β) :
    ((xs.flatMap (fun a => List.replicate (w a) a)).map f).sum =
      (xs.map (fun a => w a • f a)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_replicate,
      List.sum_replicate,List.map_cons,List.sum_cons]

theorem extra_usage {s : Finset Block} {v : List Block} {g : Block} (h : g ∈ s) :
    usage (extra s v) g = g.size-usage v g := by
  unfold extra
  rw [usage,repeat_sum]
  simp [useAt,Finset.sum_toList,h,apply_ite]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

abbrev Seats (ts : List Ticket) (vs : List Block) := Fin ts.length ⊕ Fin vs.length
def sectionOf (ts : List Ticket) (vs : List Block) : Seats ts vs → Block :=
  Sum.elim (fun a => (ts.get a).2) vs.get
def seatShape (ts : List Ticket) (vs : List Block) : Seats ts vs → Option Shape :=
  Sum.elim (fun a => some (ts.get a).1) (fun _ => none)
def baseCost (a b l : ℕ) := ∑ n ∈ Ico a b, defaultRow l n
def weight (l : ℕ) (z : ℕ × ℝ) := rows l (roof z.2 z.1)

structure Frame (i : ℕ) (ts : List Ticket) (vs : List Block) : Prop where
  valid : ∀ t ∈ ts, good t
  cover : ∀ g ∈ ts.map Prod.snd ++ vs, g ∈ boxes i
  complete : ∀ g ∈ boxes i, usage (ts.map Prod.snd ++ vs) g = g.size

theorem frame_pad (i : ℕ) (ts : List Ticket)
    (hv : ∀ t ∈ ts, good t)
    (hb : ∀ t ∈ ts, t.2 ∈ boxes i)
    (hc : ∀ g ∈ boxes i, usage (ts.map Prod.snd) g ≤ g.size) :
    ∃ vs : List Block, Frame i ts vs := by
  refine ⟨extra (boxes i) (ts.map Prod.snd),hv,?_,?_⟩
  · intro g h
    rcases List.mem_append.mp h with he|he
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
      exact hb t ht
    · exact extra_mem he
  · intro g hg
    rw [usage_append,extra_usage hg,Nat.add_sub_of_le (hc g hg)]

theorem hits_sum {A C : Type} [Fintype A] [Fintype C] (f : A → Block) (g : C → Block)
    (b : Block) : hits (Sum.elim f g) b = hits f b + hits g b := by
  have hs : (hits (Sum.elim f g) b:ℝ) = hits f b + (hits g b:ℝ) := by
    rw [hits_eq,hits_eq,hits_eq,Fintype.sum_sum_type]
    rfl
  exact_mod_cast hs

theorem seat_usage (ts : List Ticket) (vs : List Block) (g : Block) :
    hits (sectionOf ts vs) g = usage (ts.map Prod.snd ++ vs) g := by
  rw [sectionOf,hits_sum,usage_append,usage_eq vs]
  rw [← ofFn_hits]
  rw [List.ofFn_comp' ts.get Prod.snd,List.ofFn_get]

namespace Frame
variable {i : ℕ} {ts : List Ticket} {vs : List Block}

theorem within (h : Frame i ts vs) (a : Seats ts vs) : sectionOf ts vs a ∈ boxes i := by
  apply h.cover
  cases a with
  | inl t => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,ts.get_mem t,rfl⟩))
  | inr v => exact List.mem_append.mpr (.inr (vs.get_mem v))

theorem full (h : Frame i ts vs) : Full (sectionOf ts vs) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    have h₁ := (in_piece (mem_boxes.mp (h.within a)).valid).2.2.1
    omega
  · intro a
    rw [seat_usage,h.complete _ (h.within a)]
  · intro a b n ha hb
    exact pool_unique (boundary_ge i) (boundary_le i) (h.within a) (h.within b) ha hb

theorem suited (h : Frame i ts vs) (a : Seats ts vs) :
    Suitable (sectionOf ts vs a) (seatShape ts vs a) := by
  cases a with
  | inl t =>
    intro r he
    cases Option.some.inj he
    exact h.valid _ (ts.get_mem t)
  | inr v =>
    intro r he
    cases he

theorem base_total (h : Frame i ts vs) (l : ℕ) :
    ((ts.map Prod.snd ++ vs).map (fun g => g.avg (defaultRow l))).sum =
      baseCost (front i) (front (i+1)) l := by
  rw [usage_sum h.cover,baseCost,← box_sum]
  apply sum_congr rfl
  intro g hg
  rw [h.complete g hg,mul_comm,Block.total]

theorem mean_total (h : Frame i ts vs) (l : ℕ) :
    ∑ a, (sectionOf ts vs a).avg (ideal l (seatShape ts vs a)) =
      baseCost (front i) (front (i+1)) l + (ts.map (expense l)).sum := by
  rw [← h.base_total l,Fintype.sum_sum_type]
  change (∑ a, (ts.get a).2.avg (realRow l (ts.get a).1)) +
      ∑ b, (vs.get b).avg (defaultRow l) = _
  rw [List.map_append,List.sum_append,List.map_map]
  have h₁ : ∑ a, (ts.get a).2.avg (realRow l (ts.get a).1) =
      ((ts.map Prod.snd).map (fun g => g.avg (defaultRow l))).sum +
      (ts.map (expense l)).sum := by
    rw [List.map_map,← Fin.sum_univ_fun_getElem,← Fin.sum_univ_fun_getElem,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    dsimp only [Function.comp_apply,expense,delta,List.get_eq_getElem]
    unfold delta
    rw [← Block.avg_sub]
    ring
  have h₂ : ∑ b, (vs.get b).avg (defaultRow l) =
      (vs.map (fun g => g.avg (defaultRow l))).sum :=
    Fin.sum_univ_fun_getElem vs (fun g => g.avg (defaultRow l))
  rw [h₁,h₂,List.map_map]
  ring

theorem number (h : Frame i ts vs) :
    ts.length + vs.length = front (i+1) - front i := by
  have hs := usage_sum h.cover (fun _ => 1)
  have ht := box_sum i (fun _ => 1)
  have he : (∑ g ∈ boxes i, (usage (ts.map Prod.snd ++ vs) g:ℝ)*1) =
      ∑ g ∈ boxes i, (g.size:ℝ) := sum_congr rfl fun g hg => by rw [h.complete g hg,mul_one]
  rw [he] at hs
  simp [Function.comp_def] at hs
  simp only [sum_const,Block.card_stock,nsmul_eq_mul,mul_one,Nat.card_Ico] at ht
  exact_mod_cast hs.trans ht

end Frame
end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

def completed (rs : List Receipt) (ds : Defaults) := rs.map placed ++ ds.map spareUse

structure Realized (i : ℕ) (ts : List Ticket) (rs : List Receipt) (ds : Defaults) : Prop where
  done : rs.map Prod.fst = ts
  stock : ∀ r ∈ rs, r.2 ∈ r.1.2.stock
  default : ∀ p ∈ ds, first ≤ p.2 ∧ Takes p.2 p.1
  labels : ((completed rs ds).map Prod.fst).Perm
    (List.range' (front i) (front (i+1)-front i))
  price : ∀ l, base ≤ l → ((completed rs ds).map (weight l)).sum ≤
    baseCost (front i) (front (i+1)) l + (ts.map (expense l)).sum + (roundError i l-planError i l)

theorem sum_labels {m k : ℕ} {f : Fin m ⊕ Fin k → ℕ} (h : Function.Injective f) :
    ((List.ofFn fun a => f (.inl a)) ++ List.ofFn fun b => f (.inr b)).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_ofFn.mpr
    intro a b hab he
    exact hab.ne (Sum.inl.inj (h he))
  · apply List.pairwise_ofFn.mpr
    intro a b hab he
    exact hab.ne (Sum.inr.inj (h he))
  · intro n ha m hb hnm
    obtain ⟨a,ha⟩ := List.mem_ofFn.mp ha
    obtain ⟨b,hb⟩ := List.mem_ofFn.mp hb
    exact Sum.inl_ne_inr (h (ha.trans (hnm.trans hb.symm)))

theorem Frame.realized {i : ℕ} {ts : List Ticket} {vs : List Block} (h : Frame i ts vs) :
    ∃ rs ds, Realized i ts rs ds := by
  obtain ⟨n,d,hinj,hn,hd,hc⟩ := second_stage i (sectionOf ts vs) (seatShape ts vs) h.full
    (fun a => mem_boxes.mp (h.within a)) h.suited
  let rs : List Receipt := List.ofFn fun a => (ts.get a,n (.inl a))
  let ds : Defaults := List.ofFn fun b => (n (.inr b),column (n (.inr b))-(10+d (.inr b)))
  refine ⟨rs,ds,?_,?_,?_,?_,?_⟩
  · rw [← List.ofFn_comp']
    exact List.ofFn_get ts
  · rw [List.forall_mem_ofFn_iff]
    exact fun a => hn (.inl a)
  · rw [List.forall_mem_ofFn_iff]
    intro b
    have he := (mem_boxes.mp (h.within (.inr b))).label (hn (.inr b))
    have hs := default_spec he.1.1 (hd (.inr b))
    exact ⟨hs.1,hs.2.1⟩
  · change ((rs.map placed ++ ds.map spareUse).map Prod.fst).Perm _
    rw [List.map_append,List.map_map,List.map_map,← List.ofFn_comp',← List.ofFn_comp']
    have hl (a : Seats ts vs) : n a ∈ List.range' (front i) (front (i+1)-front i) := by
      have hh := mem_Ico.mp (box_label (h.within a) (hn a))
      exact List.mem_range'_1.mpr (by omega)
    have hs : (List.ofFn (fun a => n (.inl a)) ++ List.ofFn (fun b => n (.inr b))) ⊆
        List.range' (front i) (front (i+1)-front i) := by
      intro t ht
      rcases List.mem_append.mp ht with h₁|h₁
      · obtain ⟨a,rfl⟩ := List.mem_ofFn.mp h₁
        exact hl (.inl a)
      · obtain ⟨a,rfl⟩ := List.mem_ofFn.mp h₁
        exact hl (.inr a)
    apply ((sum_labels hinj).subperm hs).perm_of_length_le
    rw [List.length_range',List.length_append,List.length_ofFn,List.length_ofFn]
    exact h.number.ge
  · intro l hl
    have he := hc l hl
    rw [h.mean_total,Fintype.sum_sum_type] at he
    rw [completed,List.map_append,List.sum_append,List.map_map,List.map_map,
      ← List.ofFn_comp',← List.ofFn_comp',Fin.sum_ofFn,Fin.sum_ofFn]
    exact he

theorem realize_list {i : ℕ} {ts : List Ticket}
    (hg : ∀ t ∈ ts, good t)
    (hb : ∀ t ∈ ts, t.2 ∈ boxes i)
    (hc : ∀ g ∈ boxes i, usage (ts.map Prod.snd) g ≤ g.size) :
    ∃ rs ds, Realized i ts rs ds := by
  obtain ⟨_,hf⟩ := frame_pad i ts hg hb hc
  exact hf.realized

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

def provides (r : Receipt) := good r.1 ∧ r.2 ∈ r.1.2.stock
def sound (p : ℕ × ℝ) := ∃ j, first ≤ j ∧ Takes j p.1 ∧ Bin j p.2
def nominalOK (d : ℕ × ℕ) := first ≤ d.2 ∧ Takes d.2 d.1

theorem provides_takes {r : Receipt} (h : provides r) : Takes (index r.1.1.h) r.2 :=
  group_takes h.1.2.2 h.2

theorem provides_sound {r : Receipt} (h : provides r) : sound (placed r) :=
  ⟨index r.1.1.h,(show first ≤ base by decide).trans (index_ge h.1.1.1 h.1.2.1),
    provides_takes h,index_bin h.1.1.1 h.1.2.1⟩

theorem nominal_sound {d : ℕ × ℕ} (h : nominalOK d) : sound (spareUse d) :=
  ⟨d.2,h.1,h.2,level_lt (first_pos h.1) (by omega),le_rfl⟩

theorem completed_sound {rs : List Receipt} {ds : Defaults}
    (hr : ∀ r ∈ rs, provides r) (hd : ∀ d ∈ ds, nominalOK d) :
    ∀ z ∈ completed rs ds, sound z := by
  intro z hz
  rcases List.mem_append.mp hz with he|he
  · obtain ⟨r,h,rfl⟩ := List.mem_map.mp he
    exact provides_sound (hr r h)
  · obtain ⟨d,h,rfl⟩ := List.mem_map.mp he
    exact nominal_sound (hd d h)

/-- Historical real positions x include all planning rounds. The work
still awaiting exact labels is p. The ledger z covers every label through
the last completed column, including the ones reserved for later placement. -/
structure Account (i : ℕ) (x : List Shape) (p : List Ticket) (z : Spent) : Prop where
  past : ∀ r ∈ x, regular r ∧ r.h ≤ level base ∧ index r.h < q i
  density : ∀ k, base ≤ k → demand x k ≤ 124/125
  tickets : ∀ t ∈ p, good t ∧ boundary i ≤ t.2.col ∧ t.2.col < q i+30
  bounded : ∀ g ∈ pieces g.col, (usage (p.map Prod.snd) g:ℝ) ≤
    (g.size:ℝ)*demand x g.col + 42/17
  valid : ∀ u ∈ z, sound u
  exact_labels : (z.map Prod.fst).Perm (List.range' start (front i-start))
  cost : ∀ l, base ≤ l →
    (z.map (weight l)).sum + (p.map (expense l)).sum ≤
      baseCost start (front i) l + (x.map (floating l)).sum +
        ∑ a ∈ range i, roundError a l

theorem Account.initial : Account 0 [] [] [] := by
  constructor
  · simp
  · intro k _
    norm_num [demand]
  · simp
  · intro g _
    norm_num [usage,demand]
  · simp
  · simp [front_zero]
  · simp [baseCost,front_zero]

namespace Account
variable {i : ℕ} {x : List Shape} {p : List Ticket} {z : Spent}

theorem perm (h : Account i x p z) {z' : Spent} (hp : z.Perm z') : Account i x p z' := by
  refine ⟨h.past,h.density,h.tickets,h.bounded,?_,(hp.symm.map _).trans h.exact_labels,?_⟩
  · exact fun u hu => h.valid u (hp.mem_iff.mpr hu)
  · intro l hl
    rw [(hp.symm.map (weight l)).sum_eq]
    exact h.cost l hl

theorem joined (h : Account i x p z) {y : List Shape} {ts : List Ticket}
    (h₁ : ∀ g ∈ pieces g.col, (usage (ts.map Prod.snd) g:ℝ) ≤
      (g.size:ℝ)*demand y g.col + 42/17)
    (h₂ : ∀ k, base ≤ k → demand (x++y) k ≤ 124/125)
    {g : Block} (hg : g ∈ pieces g.col) :
    usage ((p++ts).map Prod.snd) g ≤ g.size := by
  obtain ⟨hk,_,hm,_⟩ := in_piece hg
  have hc := h₂ _ hk
  rw [demand_append] at hc
  have hs : (494:ℝ) ≤ g.size := by exact_mod_cast hm
  rw [List.map_append,usage_append]
  suffices (usage (p.map Prod.snd) g:ℝ)+(usage (ts.map Prod.snd) g:ℝ) <
      (g.size:ℝ)+1 by
    have ht : usage (p.map Prod.snd) g + usage (ts.map Prod.snd) g < g.size+1 := by
      exact_mod_cast this
    omega
  linarith [h.bounded g hg,h₁ g hg,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg g.size)]

theorem backlog (h : Account i x p z) {g : Block} (hg : g ∈ pieces g.col) :
    usage (p.map Prod.snd) g ≤ g.size := by
  obtain ⟨hk,_,hm,_⟩ := in_piece hg
  have hs : (494:ℝ) ≤ g.size := by exact_mod_cast hm
  have he : (usage (p.map Prod.snd) g:ℝ) ≤ g.size := by
    linarith [h.bounded g hg,mul_le_mul_of_nonneg_left (h.density _ hk) (Nat.cast_nonneg g.size)]
  exact_mod_cast he

end Account
end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

def reservePrice (l k : ℕ) := ∑ n ∈ labels k, defaultRow l n
def forecast (l : ℕ) (r : Shape) := uniform (index r.h) (realRow l r)
def replacement (l : ℕ) (r : Shape) := uniform (index r.h) (defaultRow l)

theorem replace_one {K l : ℕ} {r : Shape} (h : base ≤ index r.h) (hk : index r.h+30 ≤ K) :
    replacement l r = ∑ k ∈ Ico base K, need k r * reservePrice l k := by
  let j := index r.h
  have hs : (Ico base K).filter (fun k => j+10 ≤ k ∧ k < j+30) = Ico (j+10) (j+30) := by
    ext k
    simp only [mem_filter,mem_Ico,j]
    omega
  have ht : ∑ k ∈ Ico base K, need k r * reservePrice l k =
      (1/((band j).card:ℝ))*∑ k ∈ Ico (j+10) (j+30), reservePrice l k := by
    rw [← hs,mul_sum,sum_filter]
    apply sum_congr rfl
    intro k _
    simp only [need,density,ite_mul,zero_mul,j]
  rw [ht,replacement,uniform,band]
  unfold reservePrice
  rw [column_sum (show j+10 ≤ j+30 by omega),one_div,← div_eq_inv_mul]

theorem replace_all {K l : ℕ} {x : List Shape}
    (h : ∀ r ∈ x, base ≤ index r.h ∧ index r.h+30 ≤ K) :
    (x.map (replacement l)).sum = ∑ k ∈ Ico base K, demand x k * reservePrice l k := by
  induction x with
  | nil => simp [demand]
  | cons r x ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons,List.sum_cons,replace_one h.1.1 h.1.2,ih h.2]
    simp only [demand,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]

theorem floating_sum (x : List Shape) (l : ℕ) :
    (x.map (floating l)).sum = (x.map (forecast l)).sum - (x.map (replacement l)).sum := by
  have he (r : Shape) : floating l r = forecast l r - replacement l r := by
    unfold floating forecast replacement uniform delta
    rw [sum_sub_distrib,sub_div]
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.map_cons,List.sum_cons,ih,he]
    ring

theorem price_sum {K l : ℕ} {x : List Shape} (hk : base ≤ K)
    (h : ∀ r ∈ x, base ≤ index r.h ∧ index r.h+30 ≤ K) :
    baseCost start (beginAt K) l + (x.map (floating l)).sum =
      (x.map (forecast l)).sum + ∑ k ∈ Ico base K, (1-demand x k)*reservePrice l k := by
  have he : baseCost start (beginAt K) l = ∑ k ∈ Ico base K, reservePrice l k := by
    unfold baseCost reservePrice
    rw [column_sum hk,show beginAt base = start by decide]
  rw [he,floating_sum,replace_all h]
  simp only [sub_mul,one_mul,sum_sub_distrib]
  ring

theorem future_nonneg {i : ℕ} {x : List Shape} {p : List Ticket} {z : Spent}
    (acc : Account i x p z) {K : ℕ} (hk : q i+30 ≤ K) (l : ℕ) :
    0 ≤ baseCost (front i) (beginAt K) l + (p.map (expense l)).sum := by
  let s := pool (boundary i) K
  have hb : boundary i ≤ K := by
    have h := first_le_q i
    unfold boundary base first at *
    omega
  have he : ∀ g ∈ p.map Prod.snd, g ∈ s := by
    intro g hg
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
    obtain ⟨h,h₁,h₂⟩ := acc.tickets t ht
    exact mem_pool.mpr ⟨(group_of.mp h.2.2).2,h₁,h₂.trans_le hk⟩
  let f := fun g : Block => g.avg (defaultRow l)
  have h₁ : ((p.map Prod.snd).map f).sum ≤ baseCost (front i) (beginAt K) l := by
    rw [usage_sum he,baseCost,front,← pool_sum (boundary_ge i) hb]
    refine sum_le_sum fun g hg => ?_
    have h := (mem_pool.mp hg).1
    have hw : (usage (p.map Prod.snd) g:ℝ) ≤ (g.size:ℝ) := by exact_mod_cast acc.backlog h
    have hv : 0 ≤ g.avg (defaultRow l) := by
      refine Block.avg_nonneg fun n hn => ?_
      have hx := (in_piece h).2.2.2.2 hn
      have ht := ((mem_labels (base_pos (in_piece h).1)).mp hx).1
      exact ideal_nonneg ht l none
    exact (mul_le_mul_of_nonneg_right hw hv).trans_eq
      ((mul_comm _ _).trans (Block.total g _))
  have h₂ : (p.map (fun t => -expense l t)).sum ≤ ((p.map Prod.snd).map f).sum := by
    rw [List.map_map]
    apply List.sum_le_sum
    intro t ht
    dsimp only [Function.comp_apply,expense,f]
    unfold delta
    rw [← Block.avg_sub]
    have hv : 0 ≤ t.2.avg (realRow l t.1) :=
      Block.avg_nonneg fun n hn => price_nonneg (group_takes (acc.tickets t ht).1.2.2 hn).1 _ _
    linarith
  have hn : (p.map (fun t => -expense l t)).sum = -(p.map (expense l)).sum := by
    clear h₁ h₂ he acc
    induction p with
    | nil => simp
    | cons a p ih => simp only [List.map_cons,List.sum_cons,ih];ring
  linarith

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

theorem renewal_limit (l : ℕ) : fractionLimit l + roundLimit l + rootLimit l ≤ newLimit l := by
  unfold fractionLimit roundLimit rootLimit newLimit
  split
  · have hq : (18500:ℝ) ≤ U l := by exact_mod_cast U_base l
    have hk : (18500:ℝ)/U l ≤ 1 := by
      rw [div_le_iff₀ (by linarith : 0 < (U l:ℝ))]
      linarith
    linarith
  · linarith

theorem sound_pos {v : ℕ × ℝ} (hv : sound v) : start ≤ v.1 := by
  obtain ⟨_,_,h,_⟩ := hv
  exact h.1

theorem price_pos_spent {v : ℕ × ℝ} (hv : sound v) (l : ℕ) : 0 ≤ charged l v := by
  obtain ⟨j,hj,hn,hh⟩ := hv
  obtain ⟨hl,_,hu⟩ := stripe_bounds hj hn hh
  have hs : Can v.2 [v.1] := by
    intro n h
    rw [List.mem_singleton.mp h]
    exact ⟨label_pos hn.1,hl,hu⟩
  have hr : regular (roof v.2 v.1) := (tile_bounds hs List.mem_cons_self).2.2.2
  exact add_nonneg (div_nonneg (price_nonneg hn.1 _ _) (width_pos _).le) (oldTip_nonneg l hr)

def owed (l : ℕ) (z : ℕ × ℝ) := oldTip l (roof z.2 z.1)

theorem charged_sum (z : Spent) (l : ℕ) :
    (z.map (charged l)).sum = (z.map (weight l)).sum /width l + (z.map (owed l)).sum := by
  induction z with
  | nil => simp
  | cons a z ih =>
    simp only [List.map_cons,List.sum_cons,ih,add_div]
    unfold charged weight owed ordinaryCost
    ring

namespace Account
variable {i : ℕ} {x : List Shape} {p : List Ticket} {z : Spent}

theorem unique (h : Account i x p z) : (z.map Prod.fst).Nodup :=
  h.exact_labels.nodup_iff.mpr (List.nodup_range' _)

theorem width_charge (a : Account i x p z) {l : ℕ} (hl : base ≤ l) :
    (z.map (weight l)).sum/width l ≤ fractionLimit l + roundLimit l := by
  let K := q i+30
  have hb : boundary i ≤ K := by
    have h := first_le_q i
    unfold boundary K base first at *
    omega
  have hp : base ≤ K := (boundary_ge i).trans hb
  have hK (r : Shape) (hr : r ∈ x) : index r.h+30 ≤ K :=
    Nat.add_le_add_right (a.past r hr).2.2.le _
  have hs := price_sum (l:=l) hp (x:=x) (fun r hr =>
    ⟨index_ge (a.past r hr).1.1 (a.past r hr).2.1,hK r hr⟩)
  have ht : (baseCost start (beginAt K) l + (x.map (floating l)).sum)/width l ≤
      fractionLimit l := by
    rw [hs]
    exact fraction_total hl x (fun r hr => ⟨(a.past r hr).1.1,(a.past r hr).2.1⟩) a.density hK
  have he : baseCost start (front i) l + baseCost (front i) (beginAt K) l =
      baseCost start (beginAt K) l :=
    sum_Ico_consecutive _ (front_gt i) (begin_mono hb)
  refine le_trans ?_ (add_le_add ht (round_total i))
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (width_pos _).le
  linarith [a.cost l hl,future_nonneg a (K:=K) le_rfl l]

theorem paid (a : Account i x p z) {l : ℕ} (hl : base ≤ l) :
    (z.map (charged l)).sum ≤ newLimit l := by
  have hr : (z.map (owed l)).sum ≤ rootLimit l := root_list l z a.unique a.valid
  rw [charged_sum]
  exact (add_le_add (a.width_charge hl) hr).trans (renewal_limit _)

theorem spent_prefix {t : Spent} (a : Account i x p (z++t))
    (h : ∀ v ∈ t, atPlace i+10 ≤ column v.1) : Earned i z := by
  have hd := a.unique
  rw [List.map_append,List.nodup_append] at hd
  refine ⟨fun v hv => sound_pos (a.valid v (List.mem_append_left _ hv)),hd.1,?_,?_⟩
  · intro n hn hk
    have hh : column n < boundary i := by
      unfold atPlace boundary at *
      omega
    have hf : n < front i :=
      lt_of_not_ge fun h' => (not_le.mpr hh) (((begin_iff (base_pos (boundary_ge i))).mp h').2)
    have he : n ∈ (z++t).map Prod.fst := a.exact_labels.mem_iff.mpr
      (List.mem_range'_1.mpr (by omega))
    rw [List.map_append] at he
    rcases List.mem_append.mp he with hz|ht
    · exact hz
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact False.elim ((not_le.mpr hk) (h v hv))
  · intro l hl
    have hh := a.paid hl
    rw [List.map_append,List.sum_append] at hh
    have ht : 0 ≤ (t.map (charged l)).sum := by
      apply List.sum_nonneg
      intro r hr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
      exact price_pos_spent (a.valid v (List.mem_append_right _ hv)) l
    linarith

end Account
end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open Finset ReciprocalSeed Reservoir
noncomputable section

theorem divideAt {α : Type} (xs : List α) (f : α → ℕ) (b : ℕ) :
    ∃ a c, xs.Perm (a ++ c) ∧ (∀ t ∈ a, f t < b) ∧ (∀ t ∈ c, b ≤ f t) := by
  induction xs with
  | nil => exact ⟨[],[],by simp⟩
  | cons t xs ih =>
    obtain ⟨a,c,h,ha,hc⟩ := ih
    by_cases he : f t < b
    · exact ⟨t::a,c,h.cons t,List.forall_mem_cons.mpr ⟨he,ha⟩,hc⟩
    · exact ⟨a,t::c,(h.cons t).trans List.perm_middle.symm,ha,
        List.forall_mem_cons.mpr ⟨le_of_not_gt he,hc⟩⟩

def receiptRow (r : Receipt) := r.1.1

structure NewBatch (i : ℕ) (p : List Ticket) (y : List Shape) (rs : List Receipt)
    (ds : Defaults) (res : List Ticket) : Prop where
  valid : ∀ r ∈ rs, provides r
  spare : ∀ d ∈ ds, nominalOK d ∧ atPlace i ≤ d.2
  shape : (rs.map receiptRow ++ res.map Prod.fst).Perm (p.map Prod.fst ++ y)

theorem split_front {i : ℕ} {ts : List Ticket} {rs : List Receipt} {ds : Defaults}
    (hh : Realized i ts rs ds) {d : ℕ × ℕ} (hd : d ∈ ds) : atPlace i ≤ d.2 := by
  have he : d.1 ∈ (completed rs ds).map Prod.fst :=
    List.mem_map.mpr ⟨spareUse d,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨d,hd,rfl⟩)),rfl⟩
  have hf := (List.mem_range'_1.mp (hh.labels.mem_iff.mp he)).1
  have hg := ((begin_iff (base_pos (boundary_ge i))).mp hf).2
  have hx := (hh.default d hd).2.2.2
  unfold boundary at hg
  unfold atPlace
  omega

theorem next_labels {i : ℕ} {z t : Spent}
    (h : (z.map Prod.fst).Perm (List.range' start (front i-start)))
    (ht : (t.map Prod.fst).Perm (List.range' (front i) (front (i+1)-front i))) :
    ((z++t).map Prod.fst).Perm (List.range' start (front (i+1)-start)) := by
  rw [List.map_append]
  have h₁ := front_gt i
  have h₂ := front_le i
  have hx := List.range'_append_1 (s:=start) (m:=front i-start) (n:=front (i+1)-front i)
  rw [Nat.add_sub_of_le h₁,show front i-start+(front (i+1)-front i) =
    front (i+1)-start by omega] at hx
  exact (h.append ht).trans (by rw [hx])

theorem cost_append (i l : ℕ) :
    baseCost start (front i) l + baseCost (front i) (front (i+1)) l =
      baseCost start (front (i+1)) l :=
  sum_Ico_consecutive (defaultRow l) (front_gt i) (front_le i)

theorem Account.advance {i : ℕ} {z : Spent} {p : List Ticket} {x y : List Shape}
    (acc : Account i x p z)
    (hy : ∀ r ∈ y, regular r ∧ inStage i r)
    (hc : ∀ k, base ≤ k → demand (x++y) k ≤ 124/125) :
    ∃ rs ds res, NewBatch i p y rs ds res ∧
      Account (i+1) (x++y) res (z++completed rs ds) := by
  obtain ⟨ts,he,ht,hbound,hplan⟩ := plan_list i y hy
  have he' (t : Ticket) (h : t ∈ ts) : inStage i t.1 :=
    (hy t.1 (by rw [← he];exact List.mem_map.mpr ⟨_,h,rfl⟩)).2
  obtain ⟨now,res,hs,hl,hr⟩ := divideAt ts (fun t => t.2.col) (boundary (i+1))
  have hn (t : Ticket) (h : t ∈ now) : t ∈ ts := hs.mem_iff.mpr (List.mem_append.mpr (.inl h))
  have hm (t : Ticket) (h : t ∈ res) : t ∈ ts := hs.mem_iff.mpr (List.mem_append.mpr (.inr h))
  have hv (t : Ticket) (h : t ∈ p++now) : good t := by
    rcases List.mem_append.mp h with h|h
    · exact (acc.tickets t h).1
    · exact ht t (hn t h)
  have hb (t : Ticket) (h : t ∈ p++now) : t.2 ∈ boxes i := by
    obtain ⟨h₁,h₂⟩ := group_of.mp (hv t h).2.2
    rw [boxes,mem_pool]
    refine ⟨h₂,?_⟩
    rcases List.mem_append.mp h with h|h
    · obtain ⟨_,hs',hu'⟩ := acc.tickets t h
      have := q_step i
      rw [boundary_succ]
      exact ⟨hs',by omega⟩
    · have hg := (he' _ (hn t h)).2.2.1
      exact ⟨max_le (in_piece h₂).1 (by omega),hl t h⟩
  have hu (g : Block) :
      usage ((p++ts).map Prod.snd) g =
      usage ((p++now).map Prod.snd) g + usage (res.map Prod.snd) g := by
    rw [← usage_append,← List.map_append,List.append_assoc]
    exact ((((hs.append_left p).map Prod.snd).map (useAt g)).sum_eq)
  have hn' (g : Block) (hg : g ∈ boxes i) : usage ((p++now).map Prod.snd) g ≤ g.size := by
    have h := acc.joined hbound hc (mem_boxes.mp hg).valid
    rw [hu g] at h
    omega
  obtain ⟨rs,ds,hout⟩ := realize_list hv hb hn'
  have hv' (r : Receipt) (h : r ∈ rs) : provides r := by
    refine ⟨hv r.1 ?_,hout.stock r h⟩
    rw [← hout.done]
    exact List.mem_map.mpr ⟨r,h,rfl⟩
  refine ⟨rs,ds,res,⟨hv',fun d h => ⟨hout.default d h,split_front hout h⟩,?_⟩,
    ⟨?_,hc,?_,?_,?_,next_labels acc.exact_labels hout.labels,?_⟩⟩
  · have hr' : rs.map receiptRow = (p++now).map Prod.fst := by
      rw [← hout.done,List.map_map]
      rfl
    rw [hr',← List.map_append,← he,← List.map_append,List.append_assoc]
    exact (hs.symm.append_left p).map Prod.fst
  · intro r h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨h₁,h₂,h₃⟩ := acc.past r h
      exact ⟨h₁,h₂,h₃.trans (q_strict (by omega))⟩
    · obtain ⟨h₁,_,h₂,_,h₃⟩ := hy r h
      exact ⟨h₁,h₂,h₃⟩
  · intro t h
    have h' := ht _ (hm _ h)
    have h₁ := (group_of.mp h'.2.2).1.2
    have h₂ := (he' _ (hm _ h)).2.2.2
    exact ⟨h',hr t h,by omega⟩
  · intro g hg
    have h₁ : usage (res.map Prod.snd) g ≤ usage (ts.map Prod.snd) g := by
      have h := hu g
      rw [List.map_append,List.map_append,usage_append,usage_append] at h
      omega
    have h₂ : (usage (res.map Prod.snd) g:ℝ) ≤ usage (ts.map Prod.snd) g := by exact_mod_cast h₁
    rw [demand_append]
    linarith [hbound g hg,mul_nonneg (Nat.cast_nonneg (α:=ℝ) g.size) (demand_nonneg x g.col)]
  · rw [List.forall_mem_append]
    exact ⟨acc.valid,completed_sound hv' hout.default⟩
  · intro l hl'
    have ht' := ((hs.append_left p).map (expense l)).sum_eq
    simp only [List.map_append,List.sum_append] at ht' ⊢
    have hw := hout.price l hl'
    rw [List.map_append,List.sum_append] at hw
    rw [sum_range_succ]
    linarith [hplan l hl',acc.cost l hl',cost_append i l]

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

def tokens (x : List Shape) := x.flatMap fun r => List.replicate (jobs r) r
def fresh (i : ℕ) (x : List Shape) :=
  x.filter fun r => decide (q i ≤ index r.h ∧ index r.h < q (i+1))

theorem token_mem {x : List Shape} {r : Shape} (h : r ∈ tokens x) : r ∈ x := by
  obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp h
  rw [(List.mem_replicate.mp hr).2]
  exact ht

theorem token_perm {x y : List Shape} (h : x.Perm y) : (tokens x).Perm (tokens y) :=
  h.flatMap_right _

theorem need_perm {x y : List Shape} (h : x.Perm y) (k : ℕ) : demand x k = demand y k :=
  (h.map (need k)).sum_eq

theorem token_need (x : List Shape) (k : ℕ) :
    demand (tokens x) k = (x.map (requests k)).sum := by
  unfold demand tokens
  rw [repeat_sum]
  simp only [need,nsmul_eq_mul]
  rfl

theorem token_filter (x : List Shape) (f : Shape → Bool) (k : ℕ) :
    demand (tokens (x.filter f)) k ≤ demand (tokens x) k := by
  rw [token_need,token_need]
  induction x with
  | nil => simp
  | cons r x ih =>
    rw [List.filter_cons]
    split
    · simp only [List.map_cons,List.sum_cons]
      exact add_le_add le_rfl ih
    · rw [List.map_cons,List.sum_cons]
      exact ih.trans (le_add_of_nonneg_left (requests_nonneg k r))

theorem between (x : List Shape) {a b : ℕ} (hab : a ≤ b) :
    ((x.filter fun r => decide (index r.h < a)) ++
      x.filter fun r => decide (a ≤ index r.h ∧ index r.h < b)).Perm
        (x.filter fun r => decide (index r.h < b)) := by
  induction x with
  | nil => simp
  | cons r x ih =>
    by_cases h₁ : index r.h < a
    · have h₂ := h₁.trans_le hab
      simpa [h₁,h₂,not_le.mpr h₁] using ih.cons r
    · by_cases h₂ : index r.h < b
      · have h₃ := List.perm_middle.trans (ih.cons r)
        simpa [h₁,h₂,le_of_not_gt h₁] using h₃
      · simpa [h₁,h₂] using ih

theorem earlier_perm (x : List Shape) (i : ℕ) :
    (tokens (earlier i x) ++ tokens (fresh i x)).Perm (tokens (earlier (i+1) x)) := by
  have h := token_perm (between x (q_strict.monotone (Nat.le_succ i)))
  simpa only [fresh,earlier,tokens,List.flatMap_append] using h

theorem carry_perm (x : List Shape) (i : ℕ) :
    (tokens (due i x) ++ tokens (carry i x)).Perm (tokens (earlier (i+1) x)) := by
  have h := token_perm (between x (show atPlace (i+1) ≤ q (i+1) from Nat.sub_le _ _))
  simpa only [due,carry,earlier,tokens,List.flatMap_append] using h

theorem zero_demand {x : List Shape} {k : ℕ}
    (h : ∀ r ∈ x, k < index r.h+10 ∨ index r.h+30 ≤ k) : demand x k = 0 := by
  induction x with
  | nil => simp [demand]
  | cons r x ih =>
    rw [List.forall_mem_cons] at h
    have hz : need k r = 0 := by
      unfold need density
      exact ite_eq_right (fun hh => by omega)
    unfold demand at *
    rw [List.map_cons,List.sum_cons,hz,zero_add]
    exact ih h.2

theorem fresh_stage {x h : List Shape} {i : ℕ} (ha : Available i h x) :
    ∀ r ∈ tokens (fresh i x), regular r ∧ inStage i r := by
  intro r hr
  obtain ⟨he,hs⟩ := List.mem_filter.mp (token_mem hr)
  have h₁ := ha.heights r he
  exact ⟨h₁.1,h₁.1.1,h₁.2.1,of_decide_eq_true hs⟩

theorem available_capacity {x h p : List Shape} {i : ℕ} (ha : Available i h x)
    (hp : ∀ k, base ≤ k → demand p k ≤ 124/125)
    (hm : ∀ k, boundary i ≤ k → demand p k = demand (tokens h) k) :
    ∀ k, base ≤ k → demand (p ++ tokens (fresh i x)) k ≤ 124/125 := by
  intro k hk
  rw [demand_append]
  by_cases hb : boundary i ≤ k
  · rw [hm k hb,← need_perm (token_perm ha.known),← demand_append,need_perm (earlier_perm x i)]
    apply le_trans (token_filter x _ k)
    rw [token_need]
    exact requests_list k (fun r hr => ⟨(ha.heights r hr).1,(ha.heights r hr).2.1⟩) ha.capacity
  · have hz : demand (tokens (fresh i x)) k = 0 := by
      apply zero_demand
      intro r hr
      have h₁ := (fresh_stage ha r hr).2.2.2.1
      unfold boundary at hb
      left; omega
    rw [hz,add_zero]
    exact hp _ hk

theorem carry_need {x : List Shape} {i : ℕ} {k : ℕ}
    (h : boundary i ≤ k) :
    demand (tokens (earlier i x)) k = demand (tokens (x.filter fun r =>
      decide (atPlace i ≤ index r.h ∧ index r.h < q i))) k := by
  let ys := x.filter fun r => decide (index r.h < atPlace i)
  have hp := token_perm (between x (show atPlace i ≤ q i from Nat.sub_le _ _))
  unfold tokens at hp
  rw [List.flatMap_append] at hp
  have hz : demand (tokens ys) k = 0 := by
    apply zero_demand
    intro r hr
    have he : index r.h < atPlace i := of_decide_eq_true (List.mem_filter.mp (token_mem hr)).2
    unfold boundary at h
    unfold atPlace at he
    right;omega
  unfold earlier tokens
  rw [← need_perm hp,demand_append]
  unfold tokens ys at hz
  rw [hz,zero_add]

theorem available_carry {x h p : List Shape} {i : ℕ}
    (ha : Available i h x) (hm : ∀ k, boundary i ≤ k → demand p k = demand (tokens h) k) :
    ∀ k, boundary (i+1) ≤ k →
      demand (p ++ tokens (fresh i x)) k = demand (tokens (carry i x)) k := by
  intro k hk
  rw [demand_append,hm k ((boundary_le i).trans hk),← need_perm (token_perm ha.known),
    ← demand_append,need_perm (earlier_perm x i)]
  exact carry_need hk

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

theorem sort_by {α β : Type} (f : α → β) {xs : List α} {ys : List β}
    (h : (xs.map f).Perm ys) : ∃ zs : List α, ys = zs.map f ∧ zs.Perm xs := by
  change Relation.Comp (fun a b => a = List.map f b) List.Perm ys xs
  rw [List.eq_map_comp_perm]
  exact h.symm

theorem split_map {α β : Type} (f : α → β) {s : List α} {x y : List β}
    (h : s.map f = x ++ y) :
    ∃ a b, s = a++b ∧ a.map f = x ∧ b.map f = y := by
  refine ⟨s.take x.length,s.drop x.length,(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.map_take,h,List.take_left]
  · rw [List.map_drop,h,List.drop_left]

def proper (o : Shape × List ℕ) :=
  o.2.length = jobs o.1 ∧ ∀ n ∈ o.2, Takes (index o.1.h) n

theorem stack_order {a : List Receipt} {r : Shape}
    (h : a.map receiptRow = List.replicate (jobs r) r) (ha : ∀ p ∈ a, provides p) :
    proper (r,a.map Prod.snd) ∧ a.map placed = rowUse (r,a.map Prod.snd) := by
  have he (p : Receipt) (hp : p ∈ a) : p.1.1 = r := by
    have hs : receiptRow p ∈ List.replicate (jobs r) r := by
      rw [← h]
      exact List.mem_map.mpr ⟨p,hp,rfl⟩
    exact (List.mem_replicate.mp hs).2
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hh := congrArg List.length h
    rw [List.length_map,List.length_replicate] at hh
    exact (List.length_map Prod.snd).trans hh
  · intro n hn
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
    have h' := provides_takes (ha t ht)
    rw [he t ht] at h'
    exact h'
  · dsimp only [rowUse]
    rw [List.map_map]
    exact List.map_congr_left fun p hp => by
      simp only [placed,Function.comp_apply,he p hp]

theorem exact_orders {x : List Shape} {s : List Receipt}
    (h : s.map receiptRow = tokens x) (hs : ∀ r ∈ s, provides r) :
    ∃ os : Orders, os.map Prod.fst = x ∧ (∀ o ∈ os, proper o) ∧ s.map placed = os.flatMap rowUse := by
  induction x generalizing s with
  | nil =>
    have he : s = [] := List.map_eq_nil_iff.mp h
    exact ⟨[],by simp [he]⟩
  | cons r x ih =>
    have h' : s.map receiptRow = List.replicate (jobs r) r ++ tokens x := by
      simpa only [tokens,List.flatMap_cons] using h
    obtain ⟨a,b,rfl,ha,hb⟩ := split_map _ h'
    obtain ⟨hv,he⟩ := stack_order ha (fun p hp => hs p (List.mem_append_left _ hp))
    obtain ⟨os,ho,hg,hk⟩ := ih hb (fun p hp => hs p (List.mem_append_right _ hp))
    exact ⟨(r,a.map Prod.snd)::os,by rw [List.map_cons,ho],
      List.forall_mem_cons.mpr ⟨hv,hg⟩,by rw [List.map_append,he,hk,List.flatMap_cons]⟩

theorem orders {x : List Shape} {s : List Receipt}
    (h : (s.map receiptRow).Perm (tokens x)) (hs : ∀ r ∈ s, provides r) :
    ∃ os : Orders, os.map Prod.fst = x ∧ (∀ o ∈ os, proper o) ∧
      (s.map placed).Perm (os.flatMap rowUse) := by
  obtain ⟨t,he,hp⟩ := sort_by _ h
  obtain ⟨os,ho,hg,hk⟩ := exact_orders he.symm (fun r hr => hs r (hp.mem_iff.mp hr))
  exact ⟨os,ho,hg,by rw [← hk]; exact hp.symm.map placed⟩

theorem separate {α : Type} (f : α → ℕ) {a b c d : List α} {j : ℕ}
    (h : (a++b).Perm (c++d)) (h₁ : ∀ u ∈ a, f u < j) (h₂ : ∀ u ∈ b, j ≤ f u)
    (h₃ : ∀ u ∈ c, f u < j) (h₄ : ∀ u ∈ d, j ≤ f u) :
    a.Perm c ∧ b.Perm d := by
  have left (xs : List α) (ha : ∀ u ∈ xs, f u < j) :
      xs.filter (fun u => decide (f u < j)) = xs :=
    List.filter_eq_self.mpr fun u hu => decide_eq_true (ha u hu)
  have right (xs : List α) (hb : ∀ u ∈ xs, j ≤ f u) :
      xs.filter (fun u => decide (f u < j)) = [] := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.forall_mem_cons] at hb
      simp [not_lt.mpr hb.1,ih hb.2]
  have hs := h.filter (fun u => decide (f u < j))
  rw [List.filter_append,List.filter_append,left _ h₁,left _ h₃,right _ h₂,right _ h₄,
    List.append_nil,List.append_nil] at hs
  have hu := hs.symm.append_right b
  have hm := Multiset.coe_eq_coe.mpr (hu.trans h)
  rw [← Multiset.coe_add,← Multiset.coe_add] at hm
  exact ⟨hs,Multiset.coe_eq_coe.mp (add_left_cancel hm)⟩

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

def waiting (i : ℕ) (r : Receipt) := provides r ∧ atPlace i ≤ index r.1.1.h
def idle (i : ℕ) (d : ℕ × ℕ) := nominalOK d ∧ atPlace i ≤ d.2

theorem waiting_stock {i : ℕ} {rs : List Receipt} {ds : Defaults}
    (hr : ∀ r ∈ rs, waiting i r) (hd : ∀ d ∈ ds, idle i d) :
    ∀ v ∈ completed rs ds, atPlace i+10 ≤ column v.1 := by
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨r,h',rfl⟩ := List.mem_map.mp h
    exact (Nat.add_le_add_right (hr _ h').2 _).trans (provides_takes (hr _ h').1).2.1
  · obtain ⟨d,h',rfl⟩ := List.mem_map.mp h
    exact (Nat.add_le_add_right (hd _ h').2 _).trans (hd _ h').1.2.2.1

theorem ticket_late {i : ℕ} {t : Ticket} (ht : good t) (hl : boundary i ≤ t.2.col) :
    atPlace i ≤ index t.1.h := by
  have he := (group_of.mp ht.2.2).1
  unfold atPlace boundary at *
  omega

theorem dispatch {i : ℕ} {x : List Shape} {rs : List Receipt} {p : List Ticket}
    (hr : ∀ r ∈ rs, provides r)
    (hp : ∀ t ∈ p, atPlace (i+1) ≤ index t.1.h)
    (hs : (rs.map receiptRow ++ p.map Prod.fst).Perm (tokens (earlier (i+1) x))) :
    ∃ os : Orders, ∃ keep : List Receipt,
      os.map Prod.fst = due i x ∧ (∀ o ∈ os, proper o) ∧
      (rs.map placed).Perm (os.flatMap rowUse ++ keep.map placed) ∧
      (∀ r ∈ keep, waiting (i+1) r) ∧
      (keep.map receiptRow ++ p.map Prod.fst).Perm (tokens (carry i x)) := by
  obtain ⟨a,b,hab,ha,hb⟩ := divideAt rs (fun r => index r.1.1.h) (atPlace (i+1))
  have he := ((hab.symm.map receiptRow).append_right (p.map Prod.fst)).trans
    (hs.trans (carry_perm x i).symm)
  rw [List.map_append,List.append_assoc] at he
  have h₁ : ∀ v ∈ a.map receiptRow, index v.h < atPlace (i+1) := by
    intro v h
    obtain ⟨r,h',rfl⟩ := List.mem_map.mp h
    exact ha r h'
  have h₂ : ∀ v ∈ b.map receiptRow ++ p.map Prod.fst, atPlace (i+1) ≤ index v.h := by
    intro v h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨r,h',rfl⟩ := List.mem_map.mp h
      exact hb r h'
    · obtain ⟨t,h',rfl⟩ := List.mem_map.mp h
      exact hp t h'
  have h₃ : ∀ v ∈ tokens (due i x), index v.h < atPlace (i+1) := by
    intro v h
    exact of_decide_eq_true (List.mem_filter.mp (token_mem h)).2
  have h₄ : ∀ v ∈ tokens (carry i x), atPlace (i+1) ≤ index v.h := by
    intro v h
    exact (of_decide_eq_true (List.mem_filter.mp (token_mem h)).2).1
  obtain ⟨hu,hv⟩ := separate (fun r => index r.h) he h₁ h₂ h₃ h₄
  obtain ⟨os,ho,hgood,hord⟩ := orders hu (fun r h =>
    hr r (hab.mem_iff.mpr (List.mem_append_left _ h)))
  refine ⟨os,b,ho,hgood,?_,?_,hv⟩
  · have hh := hab.map placed
    rw [List.map_append] at hh
    exact hh.trans (hord.append_right _)
  · exact fun r h => ⟨hr r (hab.mem_iff.mpr (List.mem_append_right _ h)),hb r h⟩

theorem reorder_spent {z : Spent} {rs us keep : List Receipt} {ds es late batch : Defaults}
    {os : Orders}
    (h₁ : ((rs++us).map placed).Perm (os.flatMap rowUse ++ keep.map placed))
    (h₂ : (ds++es).Perm (batch++late)) :
    (z ++ completed rs ds ++ completed us es).Perm
      (extendUse z os batch ++ completed keep late) := by
  have h₃ := h₂.map spareUse
  rw [List.map_append] at h₁
  rw [List.map_append,List.map_append] at h₃
  apply Multiset.coe_eq_coe.mp
  have e₁ := Multiset.coe_eq_coe.mpr h₁
  have e₂ := Multiset.coe_eq_coe.mpr h₃
  simp only [completed,extendUse,← Multiset.coe_add] at e₁ e₂ ⊢
  rw [add_assoc, add_add_add_comm, e₁, e₂]
  ac_rfl

end
end ReciprocalStrips.Tail
end

section
namespace ReciprocalStrips.Tail
open ReciprocalSeed
noncomputable section

/-- Recorded positions are split into exact labels awaiting physical
placement and provisional group assignments awaiting the next stage. -/
structure Cache (i : ℕ) (h : List Shape) (z : Spent) (x : List Shape)
    (p : List Ticket) (rs : List Receipt) (ds : Defaults) : Prop where
  account : Account i x p (z ++ completed rs ds)
  real : ∀ r ∈ rs, waiting i r
  spare : ∀ d ∈ ds, idle i d
  inventory : (rs.map receiptRow ++ p.map Prod.fst).Perm (tokens h)
  demand_eq : ∀ k, boundary i ≤ k → demand x k = demand (tokens h) k

def tracked : History := fun i h z => ∃ x p rs ds, Cache i h z x p rs ds

theorem begin_schedule : tracked 0 [] [] := by
  exact ⟨[],[],[],[],Account.initial,by simp,by simp,by simp [tokens],by simp [tokens]⟩

theorem tracked_earned {i h z} (a : tracked i h z) : Earned i z := by
  obtain ⟨_,_,_,_,hc⟩ := a
  exact hc.account.spent_prefix (waiting_stock hc.real hc.spare)

theorem schedule_step {i h z x} (a : tracked i h z) (hx : Available i h x) :
    ∃ os ds, Delivery i x os ds ∧ tracked (i+1) (carry i x) (extendUse z os ds) := by
  obtain ⟨past,p,rs,ds,hc⟩ := a
  obtain ⟨us,es,res,hb,ha⟩ := hc.account.advance (fresh_stage hx)
    (available_capacity hx hc.account.density hc.demand_eq)
  have he : ((rs++us).map receiptRow ++ res.map Prod.fst).Perm
      (tokens (earlier (i+1) x)) := by
    rw [List.map_append]
    have h₁ := hc.inventory.trans (token_perm hx.known).symm
    have h₂ := hb.shape.append_left (rs.map receiptRow)
    rw [← List.append_assoc,← List.append_assoc] at h₂
    exact h₂.trans ((h₁.append_right (tokens (fresh i x))).trans (earlier_perm x i))
  have hr : ∀ r ∈ rs++us, provides r :=
    List.forall_mem_append.mpr ⟨fun r h => (hc.real r h).1,hb.valid⟩
  have ht (t : Ticket) (h : t ∈ res) : atPlace (i+1) ≤ index t.1.h :=
    ticket_late (ha.tickets t h).1 (ha.tickets t h).2.1
  obtain ⟨os,keep,ho,hp,h₁,hw,hi⟩ := dispatch hr ht he
  obtain ⟨batch,late,h₂,hl,hu⟩ := divideAt (ds++es) Prod.snd (atPlace (i+1))
  have hd : ∀ d ∈ ds++es, idle i d :=
    List.forall_mem_append.mpr ⟨hc.spare,hb.spare⟩
  have hg (d : ℕ × ℕ) (h : d ∈ batch) :
      first ≤ d.2 ∧ atPlace i ≤ d.2 ∧ d.2 < atPlace (i+1) ∧ Takes d.2 d.1 := by
    obtain ⟨⟨h₃,h₄⟩,h₅⟩ := hd d (h₂.mem_iff.mpr (List.mem_append_left _ h))
    exact ⟨h₃,h₅,hl d h,h₄⟩
  have hu' (d : ℕ × ℕ) (h : d ∈ late) : idle (i+1) d :=
    ⟨(hd d (h₂.mem_iff.mpr (List.mem_append_right _ h))).1,hu d h⟩
  have hv := ha.perm (reorder_spent (z:=z) h₁ h₂)
  exact ⟨os,batch,⟨ho,hp,hg⟩,_,_,keep,late,hv,hw,hu',hi,available_carry hx hc.demand_eq⟩

theorem algorithm : ∃ H : History, Scheduler H :=
  ⟨tracked,begin_schedule,tracked_earned,schedule_step⟩

end
end ReciprocalStrips.Tail
end
