import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

-- ProjBuild
section
open Finset
noncomputable section
namespace HD01.Proj
/-! Finite least squares via successive orthogonal extensions. -/

variable {α κ : Type}

/-- Counting inner product, with functions kept on the ambient type. -/
def dot (T : Finset α) (u v : α → ℝ) : ℝ := ∑ e ∈ T, u e * v e

def act (T : Finset α) (P : α → α → ℝ) (u : α → ℝ) : α → ℝ :=
  fun e => dot T (P e) u

theorem dot_comm (T : Finset α) (u v : α → ℝ) : dot T u v = dot T v u := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_sub (T : Finset α) (u v w : α → ℝ) :
    dot T (fun x => u x - v x) w = dot T u w - dot T v w := by
  simp only [dot, sub_mul, sum_sub_distrib]

theorem dot_add_scaled (T : Finset α) (u v w : α → ℝ) (c : ℝ) :
    dot T (fun x => u x + c * v x) w = dot T u w + c * dot T v w := by
  simp only [dot, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem dot_act (T : Finset α) (P : α → α → ℝ) (hP : ∀ e f, P e f = P f e)
    (u v : α → ℝ) : dot T (act T P u) v = dot T u (act T P v) := by
  simp only [act, dot, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  rw [hP f e]
  ring

/-- A test on any subset that kills the generating functions kills the fit. -/
def Built (r : κ → α → ℝ) (s : Finset κ) (v : α → ℝ) : Prop :=
  ∀ (S : Finset α) (w : α → ℝ), (∀ k ∈ s, dot S (r k) w = 0) → dot S v w = 0

theorem built_act {r : κ → α → ℝ} {s : Finset κ}
    (T : Finset α) (P : α → α → ℝ) (hP : ∀ e f, P e f = P f e)
    (hp : ∀ e, Built r s (P e)) (u : α → ℝ) :
    Built r s (act T P u) := by
  intro S w hw
  simp only [act, dot, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  calc
    _ = dot S (P e) w * u e := by
      simp only [dot, sum_mul]
      refine sum_congr rfl fun f _ => ?_
      rw [hP f e]
      ring
    _ = 0 := by rw [hp e S w hw, zero_mul]

structure Kernel (T : Finset α) (r : κ → α → ℝ) (s : Finset κ)
    (P : α → α → ℝ) : Prop where
  symm : ∀ e f, P e f = P f e
  built : ∀ e, Built r s (P e)
  fixes : ∀ k ∈ s, ∀ e ∈ T, act T P (r k) e = r k e
  trace_le : ∑ e ∈ T, P e e ≤ (s.card : ℝ)

theorem Kernel.orth {T : Finset α} {r : κ → α → ℝ} {s : Finset κ}
    {P : α → α → ℝ} (h : Kernel T r s P) (u : α → ℝ) (k : κ) (hk : k ∈ s) :
    dot T (fun e => u e - act T P u e) (r k) = 0 := by
  rw [dot_sub, dot_act T P h.symm]
  exact sub_eq_zero.mpr (sum_congr rfl fun e he => by rw [h.fixes k hk e he])

/-- Each new independent direction adds one to the diagonal sum. -/
theorem kernel_exists (T : Finset α) (r : κ → α → ℝ) (s : Finset κ) :
    ∃ P, Kernel T r s P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro e S u _
      simp [dot]
    · simp
    · simp
  | @insert k s hk ih =>
    obtain ⟨P,h⟩ := ih
    let v := fun e => r k e - act T P (r k) e
    let d := dot T v v
    have hv (j : κ) (hj : j ∈ s) : dot T v (r j) = 0 := h.orth (r k) j hj
    have hd : dot T v (r k) = d := by
      have h' := built_act T P h.symm h.built (r k) T v
        (fun j hj => (dot_comm T (r j) v).trans (hv j hj))
      show dot T v (r k) = dot T (fun e => r k e - act T P (r k) e) v
      rw [dot_sub T (r k) (act T P (r k)) v, h', sub_zero, dot_comm]
    refine ⟨fun e f => P e f + v e / d * v f, ?_, ?_, ?_, ?_⟩
    · intro e f
      rw [h.symm e f]
      ring
    · intro e S w hw
      have hw' : ∀ j ∈ s, dot S (r j) w = 0 :=
        fun j hj => hw j (mem_insert_of_mem hj)
      have hz : dot S v w = 0 := by
        dsimp only [v]
        rw [dot_sub, hw k (mem_insert_self _ _),
          built_act T P h.symm h.built (r k) S w hw', sub_zero]
      rw [dot_add_scaled, h.built e S w hw', hz, mul_zero, add_zero]
    · intro j hj e he
      dsimp only [act]
      rw [dot_add_scaled]
      rcases mem_insert.mp hj with rfl | hj
      · rw [hd]
        have hn : v e / d * d = v e := by
          by_cases hd0 : d = 0
          · have hz := (sum_eq_zero_iff_of_nonneg
              (s := T) (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))).mp hd0 e he
            rw [hd0, mul_zero, (mul_eq_zero.mp hz).elim id id]
          · exact div_mul_cancel₀ _ hd0
        rw [hn]
        exact add_sub_cancel _ _
      · rw [hv j hj, mul_zero, add_zero]
        exact h.fixes j hj e he
    · rw [sum_add_distrib, card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one]
      refine add_le_add h.trace_le ?_
      calc
        _ = d / d := by
          change _ = (∑ e ∈ T, v e * v e) / d
          rw [sum_div]
          exact sum_congr rfl fun e _ => by ring
        _ ≤ 1 := by
          by_cases hz : d = 0
          · simp [hz]
          · rw [div_self hz]

end HD01.Proj
end
end

-- BlockBox
section
open Finset
noncomputable section
namespace HD01.Block

variable {α : Type}

abbrev Tag := ℕ × ℕ
abbrev Coord := Fin 4 → Tag
abbrev Lab (α : Type) := Fin 4 → α → Tag
abbrev Blocks := Fin 4 → Tag → Tag
abbrev Mass := Fin 4 → Tag → ℝ
abbrev Tests (α : Type) := Tag → α → ℝ
abbrev Boxes := Fin 4 → Finset Tag

/-- Sum a bound on simultaneous fibres, freeing one coordinate at a time. -/
theorem box_sum (I : Finset (Fin 4)) (X : Finset α) (l : Lab α) (μ : Mass)
    (w : α → ℝ) (d : ℝ) (V : Boxes)
    (hmem : ∀ e ∈ X, ∀ i ∈ I, l i e ∈ V i)
    (hpoint : ∀ Y ⊆ X, ∀ f : Coord, (∀ e ∈ Y, ∀ i ∈ I, l i e = f i) →
      ∑ e ∈ Y, w e ≤ d * ∏ i ∈ I, μ i (f i)) :
    ∑ e ∈ X, w e ≤ d * ∏ i ∈ I, ∑ x ∈ V i, μ i x := by
  induction I using Finset.induction_on generalizing X d with
  | empty =>
    exact hpoint X (Subset.refl _) (fun _ => (0,0)) (by simp)
  | @insert i I hi ih =>
    rw [← sum_fiberwise_of_maps_to (g := l i) (t := V i)
      (fun e he => hmem e he i (mem_insert_self _ _)) w, prod_insert hi,
      ← mul_assoc, mul_sum, sum_mul]
    refine sum_le_sum fun x _ => ?_
    refine ih _ _ (fun e he k hk =>
      hmem e (mem_filter.mp he).1 k (mem_insert_of_mem hk)) ?_
    intro Y hY f hf
    let g : Coord := fun k => if k = i then x else f k
    have hg : ∀ e ∈ Y, ∀ k ∈ insert i I, l k e = g k := by
      intro e he k hk
      by_cases hki : k = i
      · subst k
        simpa [g] using (mem_filter.mp (hY he)).2
      · simpa [g,hki] using hf e he k ((mem_insert.mp hk).resolve_left hki)
    have h := hpoint Y (hY.trans (filter_subset _ _)) g hg
    rw [prod_insert hi, ← mul_assoc, show g i = x by simp [g]] at h
    have heq : ∏ k ∈ I, μ k (g k) = ∏ k ∈ I, μ k (f k) := by
      refine prod_congr rfl fun k hk => ?_
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      simp [g,hki]
    rwa [heq] at h

def Triple (S : Finset α) (l : Lab α) (μ : Mass) (w : α → ℝ)
    (d : ℝ) (j : Fin 4) : Prop :=
  ∀ f : Coord, ∑ e ∈ S.filter (fun e => ∀ k ≠ j, l k e = f k), w e ≤
    d*S.card*∏ k ∈ univ.erase j, μ k (f k)

theorem triple_sum {S X : Finset α} (hXS : X ⊆ S)
    (l : Lab α) (μ : Mass) (w : α → ℝ) (d : ℝ) (j : Fin 4)
    (hw : ∀ e ∈ S, 0 ≤ w e) (h : Triple S l μ w d j)
    (V : Boxes) (hmem : ∀ e ∈ X, ∀ k, l k e ∈ V k) :
    ∑ e ∈ X, w e ≤ d*S.card*∏ k ∈ univ.erase j, ∑ x ∈ V k, μ k x := by
  refine box_sum _ X l μ w _ V (fun e he k _ => hmem e he k) ?_
  intro Y hY f hf
  refine le_trans ?_ (h f)
  refine sum_le_sum_of_subset_of_nonneg ?_ fun e he _ => hw e (mem_filter.mp he).1
  intro e he
  exact mem_filter.mpr ⟨hXS (hY he), fun k hk => hf e he k
    (mem_erase.mpr ⟨hk,mem_univ _⟩)⟩

theorem triple_one (S : Finset α) (l : Lab α) (μ : Mass) (C : ℝ)
    (htriple : ∀ (i : Fin 4) (f : Coord),
      ((S.filter fun e => ∀ k ≠ i, l k e = f k).card : ℝ) ≤
        C*S.card*∏ k ∈ univ.erase i, μ k (f k)) (j : Fin 4) :
    Triple S l μ (fun _ => 1) C j := by
  intro f
  simpa using htriple j f

theorem missing_two (i j : Fin 4) : ∃ k, i ≠ k ∧ j ≠ k := by
  have hall : ∀ x y : Fin 4, ∃ z, x ≠ z ∧ y ≠ z := by decide
  exact hall i j

end HD01.Block
end
end

-- BlockMass
section
open Finset
noncomputable section
namespace HD01.Block

variable {α : Type}

def key (l : Lab α) (b : Blocks) (e : α) : Coord := fun i => b i (l i e)

def partition (T : Finset α) (l : Lab α) (b : Blocks) : Finset Coord :=
  T.image (key l b)

def part (T : Finset α) (l : Lab α) (b : Blocks) (z : Coord) :=
  T.filter (fun e => key l b e = z)

def allowed (S : Finset α) (l : Lab α) (b : Blocks) (i : Fin 4) (a : Tag) : Finset Tag :=
  (S.image (l i)).filter (fun x => b i x = a)

def weight (S : Finset α) (l : Lab α) (b : Blocks) (μ : Mass) : Mass :=
  fun i a => ∑ x ∈ allowed S l b i a, μ i x

def vol (ν : Mass) (z : Coord) (j : Fin 4) : ℝ :=
  ∏ k ∈ univ.erase j, ν k (z k)

def Closed (T : Finset α) (l : Lab α) (b : Blocks) : Prop :=
  ∀ e ∈ T, ∀ f ∈ T, ∀ i : Fin 4,
    (∀ j, j ≠ i → b j (l j e) = b j (l j f)) → b i (l i e) = b i (l i f)

theorem mem_part (T : Finset α) (l : Lab α) (b : Blocks) (e : α) (he : e ∈ T) :
    e ∈ part T l b (key l b e) := mem_filter.mpr ⟨he,rfl⟩

theorem part_nonempty {T : Finset α} {l : Lab α} {b : Blocks} {z : Coord}
    (hz : z ∈ partition T l b) : (part T l b z).Nonempty := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  exact ⟨e,mem_part T l b e he⟩

theorem part_mem {S T : Finset α} (h : T ⊆ S) {l : Lab α} {b : Blocks}
    {z : Coord} {e : α} (he : e ∈ part T l b z) (i : Fin 4) :
    l i e ∈ allowed S l b i (z i) :=
  mem_filter.mpr ⟨mem_image_of_mem _ (h (mem_filter.mp he).1),congrFun (mem_filter.mp he).2 i⟩

theorem part_sum (T : Finset α) (l : Lab α) (b : Blocks) (w : α → ℝ) :
    ∑ z ∈ partition T l b, ∑ e ∈ part T l b z, w e = ∑ e ∈ T, w e :=
  sum_fiberwise_of_maps_to (fun _ he => mem_image_of_mem _ he) w

theorem part_card (T : Finset α) (l : Lab α) (b : Blocks) :
    (∑ z ∈ partition T l b, ((part T l b z).card : ℝ)) = T.card := by
  simpa using part_sum T l b (fun _ => 1)

theorem weight_nonneg (S : Finset α) (l : Lab α) (b : Blocks) (μ : Mass)
    (hμ : ∀ i x, 0 ≤ μ i x) (i : Fin 4) (a : Tag) : 0 ≤ weight S l b μ i a :=
  sum_nonneg fun x _ => hμ i x

theorem vol_nonneg (ν : Mass) (hν : ∀ i a, 0 ≤ ν i a) (z : Coord) (j : Fin 4) :
    0 ≤ vol ν z j := prod_nonneg fun k _ => hν k (z k)

theorem closed_unique {T : Finset α} {l : Lab α} {b : Blocks} (h : Closed T l b)
    {z z' : Coord} (hz : z ∈ partition T l b) (hz' : z' ∈ partition T l b)
    (j : Fin 4) (heq : ∀ k ≠ j, z k = z' k) : z = z' := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hz'
  funext k
  by_cases hk : k = j
  · subst k
    exact h e he f hf j heq
  · exact heq k hk

theorem sum_vol_le {S T : Finset α} (hTS : T ⊆ S)
    (l : Lab α) (b : Blocks) (μ : Mass) (h : Closed T l b)
    (hμ : ∀ i x, 0 ≤ μ i x) (hm : ∀ i, ∑ x ∈ S.image (l i), μ i x ≤ 1) (j : Fin 4) :
    ∑ z ∈ partition T l b, vol (weight S l b μ) z j ≤ 1 := by
  let V : Boxes := fun i => (S.image (l i)).image (b i)
  let ν := weight S l b μ
  have hv (i : Fin 4) : ∑ a ∈ V i, ν i a ≤ 1 := by
    have hf : ∑ a ∈ V i, ν i a = ∑ x ∈ S.image (l i), μ i x :=
      sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem _ hx) (μ i)
    exact hf.trans_le (hm i)
  have hn := weight_nonneg S l b μ hμ
  refine le_trans (box_sum (univ.erase j) _ (fun i z => z i) ν (fun z => vol ν z j)
    1 V ?_ ?_) ?_
  · intro z hz i _
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_image_of_mem _ (hTS he))
  · intro Y hY f hf
    have h1 : Y.card ≤ 1 := by
      refine card_le_one.mpr fun z hz z' hz' => closed_unique h (hY hz) (hY hz') j ?_
      intro k hk
      have hk' : k ∈ univ.erase j := mem_erase.mpr ⟨hk,mem_univ _⟩
      exact (hf z hz k hk').trans (hf z' hz' k hk').symm
    calc
      _ = ∑ _ ∈ Y, vol ν f j := by
        refine sum_congr rfl fun z hz => prod_congr rfl fun k hk => ?_
        rw [hf z hz k hk]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have hcard : (Y.card : ℝ) ≤ 1 := by exact_mod_cast h1
        exact mul_le_mul_of_nonneg_right hcard (vol_nonneg ν hn f j)
  · rw [one_mul]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun a _ => hn i a) (fun i _ => hv i)

end HD01.Block
end
end

-- BlockValid
section
open Finset
noncomputable section
namespace HD01.Block

variable {α : Type}

/-- The joint upper bound is stated on the original pool. -/
structure Data (S T : Finset α) (l : Lab α) (b : Blocks) (μ : Mass) (C : ℝ) : Prop where
  sub : T ⊆ S
  pos : 0 ≤ C
  nonneg : ∀ i x, 0 ≤ μ i x
  triple : ∀ j, Triple S l μ (fun _ => 1) C j

def fee (N ρ : ℝ) (ν : Mass) (z : Coord) : ℝ :=
  ∑ j, ρ/8*N*vol ν z j

def Valid (N M ρ : ℝ) (ν : Mass) (z : Coord) : Prop :=
  ∀ j, ρ/8*N*vol ν z j ≤ M

theorem fee_nonneg {N ρ : ℝ} (hN : 0 ≤ N) (hρ : 0 ≤ ρ) {ν : Mass}
    (hν : ∀ i a, 0 ≤ ν i a) (z : Coord) : 0 ≤ fee N ρ ν z :=
  sum_nonneg fun j _ => mul_nonneg (by positivity) (vol_nonneg ν hν z j)

theorem valid_of_fee {N M ρ : ℝ} (hN : 0 ≤ N) (hρ : 0 ≤ ρ) {ν : Mass}
    (hν : ∀ i a, 0 ≤ ν i a) (z : Coord) (h : fee N ρ ν z ≤ M) :
    Valid N M ρ ν z := by
  intro j
  refine le_trans ?_ h
  exact single_le_sum (f := fun k => ρ/8*N*vol ν z k)
    (fun k _ => mul_nonneg (by positivity) (vol_nonneg ν hν z k)) (mem_univ j)

theorem sum_fee {S T : Finset α} (hTS : T ⊆ S)
    (l : Lab α) (b : Blocks) (μ : Mass) (h : Closed T l b)
    (hμ : ∀ i x, 0 ≤ μ i x) (hm : ∀ i, ∑ x ∈ S.image (l i), μ i x ≤ 1)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∑ z ∈ partition T l b, fee S.card ρ (weight S l b μ) z ≤ ρ*S.card/2 := by
  unfold fee
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin 4, ρ/8*S.card := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_vol_le hTS l b μ h hμ hm j)
        (show 0 ≤ ρ/8*(S.card : ℝ) by positivity)).trans_eq (mul_one _)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      ring

def fullBox (S : Finset α) (l : Lab α) (b : Blocks) (z : Coord) : Boxes :=
  fun i => allowed S l b i (z i)

def refMass (μ ν : Mass) (z : Coord) : Mass :=
  fun i x => μ i x / ν i (z i)

variable {S T : Finset α} {l : Lab α} {b : Blocks} {μ : Mass} {C : ℝ} {z : Coord}

theorem Data.part_sub (d : Data S T l b μ C) (z : Coord) : part T l b z ⊆ S :=
  (filter_subset _ _).trans d.sub

theorem Data.weight_pos (d : Data S T l b μ C) (hz : z ∈ partition T l b)
    (i : Fin 4) : 0 < weight S l b μ i (z i) := by
  obtain ⟨j,hij,_⟩ := missing_two i i
  have h : ((part T l b z).card : ℝ) ≤ C*S.card*vol (weight S l b μ) z j := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, vol, weight, fullBox] using triple_sum (d.part_sub z)
      l μ (fun _ => 1) C j (fun _ _ => zero_le_one) (d.triple j)
      (fullBox S l b z) (fun _ he k => part_mem d.sub he k)
  have hp : 0 < ((part T l b z).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (part_nonempty hz))
  refine lt_of_le_of_ne (weight_nonneg S l b μ d.nonneg i (z i)) ?_
  intro hi
  have hv : vol (weight S l b μ) z j = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨hij,mem_univ _⟩) hi.symm
  rw [hv,mul_zero] at h
  exact hp.not_ge h

theorem Data.ref_nonneg (d : Data S T l b μ C) (z : Coord) (i : Fin 4) (x : Tag) :
    0 ≤ refMass μ (weight S l b μ) z i x :=
  div_nonneg (d.nonneg i x) (weight_nonneg S l b μ d.nonneg _ _)

theorem Data.ref_total (d : Data S T l b μ C) (hz : z ∈ partition T l b)
    (i : Fin 4) :
    ∑ x ∈ (part T l b z).image (l i), refMass μ (weight S l b μ) z i x ≤ 1 := by
  unfold refMass
  rw [← sum_div, div_le_iff₀ (d.weight_pos hz i), one_mul]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => d.nonneg i x)
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact part_mem d.sub he i

end HD01.Block
end
end

-- BlockNormalize
section
open Finset
noncomputable section
namespace HD01.Block

variable {α : Type}

def ratio (μ ν : Mass) (z : Coord) (V : Boxes) (j : Fin 4) : ℝ :=
  ∏ k ∈ univ.erase j, (∑ x ∈ V k, μ k x) / ν k (z k)

def pin (V : Boxes) (i : Fin 4) (x : Tag) : Boxes :=
  fun k => if k = i then {x} else V k

theorem mem_pin {V : Boxes} {i : Fin 4} {x : Tag} {l : Lab α} {e : α}
    (hx : l i e = x) (h : ∀ k, l k e ∈ V k) (k : Fin 4) : l k e ∈ pin V i x k := by
  by_cases hk : k = i
  · subst k
    simp [pin,hx]
  · simpa [pin,hk] using h k

theorem ratio_pin (μ ν : Mass) (z : Coord) (V : Boxes)
    (j i : Fin 4) (x : Tag) (hij : i ≠ j) (hp : 0 < ν i (z i))
    (hV : ∑ y ∈ V i, μ i y = ν i (z i)) :
    ratio μ ν z (pin V i x) j = refMass μ ν z i x * ratio μ ν z V j := by
  have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij,mem_univ _⟩
  have hmul : (∏ k ∈ univ.erase j, if k = i then refMass μ ν z i x else 1)
      = refMass μ ν z i x := by
    rw [prod_eq_single_of_mem i hi]
    · simp
    · intro k _ hk
      simp [hk]
  conv_rhs => rw [← hmul]
  unfold ratio
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst k
    simp [pin, refMass, hV, hp.ne']
  · simp [pin,hk]

variable {S T : Finset α} {l : Lab α} {b : Blocks} {μ : Mass} {C : ℝ} {z : Coord}

theorem Data.ratio_full (d : Data S T l b μ C) (hz : z ∈ partition T l b) (j : Fin 4) :
    ratio μ (weight S l b μ) z (fullBox S l b z) j = 1 := by
  refine prod_eq_one fun k _ => ?_
  exact div_self (d.weight_pos hz k).ne'

theorem Data.normalize (d : Data S T l b μ C) (hz : z ∈ partition T l b)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hv : Valid S.card (part T l b z).card ρ (weight S l b μ) z)
    {X : Finset α} (hX : X ⊆ part T l b z)
    (w : α → ℝ) (hw : ∀ e ∈ S, 0 ≤ w e) (D : ℝ) (hD : 0 ≤ D)
    (j : Fin 4) (h : Triple S l μ w D j) (V : Boxes)
    (hmem : ∀ e ∈ X, ∀ k, l k e ∈ V k) :
    ∑ e ∈ X, w e ≤ (8*D/ρ)*(part T l b z).card * ratio μ (weight S l b μ) z V j := by
  let ν := weight S l b μ
  have hvol : 0 < vol ν z j := prod_pos fun k _ => d.weight_pos hz k
  have hratio : 0 ≤ ratio μ ν z V j :=
    prod_nonneg fun k _ => div_nonneg (sum_nonneg fun x _ => d.nonneg k x) (d.weight_pos hz k).le
  refine (triple_sum (hX.trans (d.part_sub z)) l μ w D j hw h V hmem).trans ?_
  calc
    _ = 8*D/ρ * (ρ/8*S.card*vol ν z j) * ratio μ ν z V j := by
      rw [ratio, prod_div_distrib]
      change _ = 8*D/ρ * (ρ/8*S.card*vol ν z j) *
        ((∏ k ∈ univ.erase j, ∑ x ∈ V k, μ k x) / vol ν z j)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv j)
      (by positivity)) hratio

theorem Data.ratio_single (d : Data S T l b μ C) (hz : z ∈ partition T l b)
    {i j : Fin 4} (hij : i ≠ j) (x : Tag) :
    ratio μ (weight S l b μ) z (pin (fullBox S l b z) i x) j =
      refMass μ (weight S l b μ) z i x := by
  rw [ratio_pin μ _ _ _ _ _ _ hij (d.weight_pos hz i) rfl, d.ratio_full hz, mul_one]

theorem Data.ratio_pair (d : Data S T l b μ C) (hz : z ∈ partition T l b)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x y : Tag) :
    ratio μ (weight S l b μ) z (pin (pin (fullBox S l b z) j y) i x) k =
      refMass μ (weight S l b μ) z i x * refMass μ (weight S l b μ) z j y := by
  rw [ratio_pin μ _ _ _ _ _ _ hik (d.weight_pos hz i), d.ratio_single hz hjk]
  simp only [pin, ite_eq_right hij]
  rfl

end HD01.Block
end
end

-- BlockBounds
section
open Finset
noncomputable section
namespace HD01.Block

variable {α : Type}

variable {S T : Finset α} {l : Lab α} {b : Blocks} {μ : Mass} {C ρ η : ℝ} {z : Coord}

theorem Data.pair_bound (d : Data S T l b μ C) (hz : z ∈ partition T l b)
    (hρ : 0 < ρ) (hv : Valid S.card (part T l b z).card ρ (weight S l b μ) z)
    (i j : Fin 4) (hij : i ≠ j) (x y : Tag) :
    (((part T l b z).filter fun e => l i e = x ∧ l j e = y).card : ℝ) ≤
      (8*C/ρ) * refMass μ (weight S l b μ) z i x *
        refMass μ (weight S l b μ) z j y * (part T l b z).card := by
  obtain ⟨k,hik,hjk⟩ := missing_two i j
  let X := (part T l b z).filter fun e => l i e = x ∧ l j e = y
  have hX : X ⊆ part T l b z := filter_subset _ _
  have hu := d.normalize hz hρ hv hX (fun _ => 1) (fun _ _ => zero_le_one) C d.pos
    k (d.triple k) (pin (pin (fullBox S l b z) j y) i x) (by
      intro e he
      obtain ⟨he',hx,hy⟩ := mem_filter.mp he
      exact mem_pin hx (mem_pin hy (part_mem d.sub he')))
  rw [sum_const, nsmul_eq_mul, mul_one, d.ratio_pair hz hij hik hjk] at hu
  exact hu.trans_eq (by ring)

theorem Data.test_bound (d : Data S T l b μ C) (hz : z ∈ partition T l b)
    (hρ : 0 < ρ) (hv : Valid S.card (part T l b z).card ρ (weight S l b μ) z)
    (w : α → ℝ) (hw : ∀ e ∈ S, 0 ≤ w e) (i : Fin 4)
    (h : ∃ j, j ≠ i ∧ Triple S l μ w (2*C*η^2) j) (x : Tag) :
    ∑ e ∈ (part T l b z).filter (fun e => l i e = x), w e ≤
      2*(8*C/ρ)*η^2 * refMass μ (weight S l b μ) z i x * (part T l b z).card := by
  obtain ⟨j,hji,hj⟩ := h
  have hC := d.pos
  let X := (part T l b z).filter fun e => l i e = x
  have hX : X ⊆ part T l b z := filter_subset _ _
  have hu := d.normalize hz hρ hv hX w hw (2*C*η^2) (by positivity)
    j hj (pin (fullBox S l b z) i x) (by
      intro e he
      obtain ⟨he',hx⟩ := mem_filter.mp he
      exact mem_pin hx (part_mem d.sub he'))
  rw [d.ratio_single hz (Ne.symm hji)] at hu
  exact hu.trans_eq (by ring)

theorem Data.cover_bound (d : Data S T l b μ C) (hz : z ∈ partition T l b)
    (hρ : 0 < ρ) (hv : Valid S.card (part T l b z).card ρ (weight S l b μ) z)
    (F : Finset Tag) (W : Tests α) (hd : ∀ e ∈ S, ∑ a ∈ F, W a e ≤ 1)
    (hc : Triple S l μ (fun e => 1 - ∑ a ∈ F, W a e) (C*η^2) 1) :
    ((part T l b z).card : ℝ) - (∑ a ∈ F, ∑ e ∈ part T l b z, W a e) ≤
      (8*C/ρ)*η^2 * (part T l b z).card := by
  have hC := d.pos
  have hu := d.normalize hz hρ hv (Subset.refl _) (fun e => 1 - ∑ a ∈ F, W a e)
    (fun e he => sub_nonneg.mpr (hd e he)) (C*η^2) (by positivity)
    1 hc (fullBox S l b z) (fun _ he => part_mem d.sub he)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm, d.ratio_full hz, mul_one] at hu
  exact hu.trans_eq (by ring)

end HD01.Block
end
end
