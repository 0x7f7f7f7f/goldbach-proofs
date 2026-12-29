import Conjectures.TriangleLogSaving.Hd01.CellMass
import Conjectures.TriangleLogSaving.Hd01.Trim
import Conjectures.TriangleLogSaving.Hd01.IntegerTable

-- BlockPiece
section
open Finset
noncomputable section
namespace HD01.Block

variable {α : Type}

structure Witness (X : Finset α) (l : Lab α) (F : Finset Tag) (W : Tests α)
    (R : ℝ) (y : Tests α) : Prop where
  bound : ∀ a ∈ F, ∀ e ∈ X, |y a e| ≤ 1
  balance : ∀ a ∈ F, ∀ i x, ∑ e ∈ X.filter (fun e => l i e = x), y a e = 0
  score : ((X.card : ℝ) - R) / 40 ≤ ∑ a ∈ F, ∑ e ∈ X, y a e * W a e

variable {S T X : Finset α} {l : Lab α} {b : Blocks} {μ : Mass} {C ρ η : ℝ} {z : Coord}
    {F : Finset Tag} {W y : Tests α} {R : ℝ}

theorem Witness.zero (h : Witness X l F W R y) (a : Tag) (ha : a ∈ F) :
    ∑ e ∈ X, y a e = 0 := by
  rw [← Proj.fibre_sum X l (y a) 0]
  exact sum_eq_zero fun x _ => h.balance a ha 0 x

theorem Data.piece [DecidableEq α] (d : Data S T l b μ C) (hz : z ∈ partition T l b)
    (hρ : 0 < ρ) (hsmall : (65 + 48 * (20000*(8*C/ρ))) * (200*(8*C/ρ)*η^2) ≤ 1/2)
    (F : Finset Tag) (W : Tests α)
    (hb : ∀ a ∈ F, ∀ e ∈ S, W a e = 0 ∨ W a e = 1)
    (hd : ∀ e ∈ S, ∑ a ∈ F, W a e ≤ 1)
    (hw : ∀ a ∈ F, ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ Triple S l μ (W a) (2*C*η^2) j)
    (hc : Triple S l μ (fun e => 1 - ∑ a ∈ F, W a e) (C*η^2) 1) :
    ∃ y, Witness (part T l b z) l F W (fee S.card ρ (weight S l b μ) z) y := by
  have hn := weight_nonneg S l b μ d.nonneg
  have hN := Nat.cast_nonneg (α := ℝ) S.card
  by_cases he : fee S.card ρ (weight S l b μ) z ≤ (part T l b z).card
  · have hv := valid_of_fee hN hρ.le hn z he
    have hC := d.pos
    obtain ⟨y,hy,hy',hscore⟩ := Proj.cell (part T l b z) l
      (refMass μ (weight S l b μ) z) F W (8*C/ρ) η (by positivity) hsmall
      (d.ref_nonneg z) (d.ref_total hz) (d.pair_bound hz hρ hv)
      (fun a ha e he' => hb a ha e (d.part_sub z he'))
      (fun e he' => hd e (d.part_sub z he'))
      (fun i x a ha => d.test_bound hz hρ hv (W a)
        (fun e he' => Proj.binary_nonneg (hb a ha e he')) i (hw a ha i) x)
      (d.cover_bound hz hρ hv F W hd hc)
    exact ⟨y,hy,hy',by linarith only [hscore,fee_nonneg hN hρ.le hn z]⟩
  · refine ⟨fun _ _ => 0, by simp, by simp, ?_⟩
    simp only [zero_mul, sum_const_zero]
    linarith only [he]

end HD01.Block
end
end

-- BlockGlue
section
open Finset
noncomputable section
namespace HD01.Block

variable {α : Type}

def join (l : Lab α) (b : Blocks) (u : Coord → Tests α) : Tests α :=
  fun a e => u (key l b e) a e

theorem join_sum (T : Finset α) (l : Lab α) (b : Blocks) (u : Coord → Tests α)
    (a : Tag) (g : α → ℝ → ℝ) :
    ∑ e ∈ T, g e (join l b u a e) =
      ∑ z ∈ partition T l b, ∑ e ∈ part T l b z, g e (u z a e) := by
  rw [← part_sum T l b]
  refine sum_congr rfl fun z _ => sum_congr rfl fun e he => ?_
  rw [join, (mem_filter.mp he).2]

variable {T : Finset α} {l : Lab α} {b : Blocks} {F : Finset Tag} {W : Tests α}
    {R : Coord → ℝ} {u : Coord → Tests α}

def Pieces (T : Finset α) (l : Lab α) (b : Blocks) (F : Finset Tag)
    (W : Tests α) (R : Coord → ℝ) (u : Coord → Tests α) : Prop :=
  ∀ z ∈ partition T l b, Witness (part T l b z) l F W (R z) (u z)

theorem Pieces.bound (hu : Pieces T l b F W R u)
    (a : Tag) (ha : a ∈ F) (e : α) (he : e ∈ T) : |join l b u a e| ≤ 1 :=
  (hu (key l b e) (mem_image_of_mem _ he)).bound a ha e (mem_part T l b e he)

theorem Pieces.label (hu : Pieces T l b F W R u)
    (a : Tag) (ha : a ∈ F) (i : Fin 4) (x : Tag) :
    (∑ e ∈ T, if l i e = x then join l b u a e else 0) = 0 := by
  rw [join_sum T l b u a (fun e v => if l i e = x then v else 0)]
  refine sum_eq_zero fun z hz => ?_
  rw [← sum_filter]
  exact (hu z hz).balance a ha i x

theorem Pieces.block (hu : Pieces T l b F W R u)
    (a : Tag) (ha : a ∈ F) (z : Coord) :
    (∑ e ∈ T, if key l b e = z then join l b u a e else 0) = 0 := by
  rw [← sum_filter]
  by_cases hz : z ∈ partition T l b
  · refine Eq.trans ?_ ((hu z hz).zero a ha)
    refine sum_congr rfl fun e he => ?_
    rw [join, (mem_filter.mp he).2]
  · refine sum_eq_zero fun e he => ?_
    obtain ⟨he',he''⟩ := mem_filter.mp he
    exact (hz (mem_image.mpr ⟨e,he',he''⟩)).elim

theorem Pieces.score (hu : Pieces T l b F W R u) :
    ((T.card : ℝ) - ∑ z ∈ partition T l b, R z) / 40 ≤
      ∑ a ∈ F, ∑ e ∈ T, join l b u a e * W a e := by
  calc
    _ = ∑ z ∈ partition T l b, (((part T l b z).card : ℝ) - R z) / 40 := by
      rw [← sum_div, sum_sub_distrib, part_card]
    _ ≤ ∑ z ∈ partition T l b, ∑ a ∈ F, ∑ e ∈ part T l b z, u z a e * W a e :=
      sum_le_sum fun z hz => (hu z hz).score
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => (join_sum T l b u a (fun e v => v * W a e)).symm

end HD01.Block
end
end

-- BlockCombine
section
open Finset
noncomputable section
namespace HD01.Block

variable {α : Type}

theorem combine {α : Type} [DecidableEq α] (S T : Finset α)
    (l : Fin 4 → α → ℕ × ℕ) (b : Fin 4 → ℕ × ℕ → ℕ × ℕ)
    (μ : Fin 4 → ℕ × ℕ → ℝ) (F : Finset (ℕ × ℕ)) (W : ℕ × ℕ → α → ℝ)
    (ρ C η : ℝ) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : (65 + 48 * (20000*(8*C/ρ))) * (200*(8*C/ρ)*η^2) ≤ 1/2)
    (hTS : T ⊆ S) (hsize : ρ * S.card ≤ (T.card : ℝ))
    (hclose : ∀ e ∈ T, ∀ f ∈ T, ∀ i : Fin 4,
      (∀ j, j ≠ i → b j (l j e) = b j (l j f)) → b i (l i e) = b i (l i f))
    (hμ : ∀ i x, 0 ≤ μ i x)
    (hm : ∀ i, ∑ x ∈ S.image (l i), μ i x ≤ 1)
    (htriple : ∀ (i : Fin 4) (f : Fin 4 → ℕ × ℕ),
      ((S.filter fun e => ∀ k ≠ i, l k e = f k).card : ℝ) ≤
        C*S.card*∏ k ∈ univ.erase i, μ k (f k))
    (hb : ∀ a ∈ F, ∀ e ∈ S, W a e = 0 ∨ W a e = 1)
    (hd : ∀ e ∈ S, ∑ a ∈ F, W a e ≤ 1)
    (hw : ∀ a ∈ F, ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ ∀ f : Fin 4 → ℕ × ℕ,
      ∑ e ∈ S.filter (fun e => ∀ k ≠ j, l k e = f k), W a e ≤
        2*C*η^2*S.card*∏ k ∈ univ.erase j, μ k (f k))
    (hc : ∀ f : Fin 4 → ℕ × ℕ,
      ∑ e ∈ S.filter (fun e => ∀ k ≠ (1 : Fin 4), l k e = f k), (1 - ∑ a ∈ F, W a e) ≤
        C*η^2*S.card*∏ k ∈ univ.erase (1 : Fin 4), μ k (f k)) :
    ∃ y : ℕ × ℕ → α → ℝ,
      (∀ a ∈ F, ∀ e ∈ T, |y a e| ≤ 1) ∧
      (∀ a ∈ F, ∀ i x, (∑ e ∈ T, if l i e = x then y a e else 0) = 0) ∧
      (∀ a ∈ F, ∀ k : Fin 4 → ℕ × ℕ,
        (∑ e ∈ T, if (fun i => b i (l i e)) = k then y a e else 0) = 0) ∧
      ρ*S.card/80 ≤ ∑ a ∈ F, ∑ e ∈ T, y a e * W a e := by
  have d : Data S T l b μ C :=
    ⟨hTS,hC,hμ,triple_one S l μ C htriple⟩
  let R := fee S.card ρ (weight S l b μ)
  have hpiece (z : Coord) : ∃ y, z ∈ partition T l b →
      Witness (part T l b z) l F W (R z) y := by
    by_cases hz : z ∈ partition T l b
    · obtain ⟨y,hy⟩ := d.piece hz hρ hsmall F W hb hd hw hc
      exact ⟨y,fun _ => hy⟩
    · exact ⟨fun _ _ => 0,fun he => (hz he).elim⟩
  let u : Coord → Tests α := fun z => (hpiece z).choose
  have hu : Pieces T l b F W R u := fun z hz => (hpiece z).choose_spec hz
  refine ⟨join l b u,hu.bound,hu.label,hu.block,?_⟩
  have hr : ∑ z ∈ partition T l b, R z ≤ ρ*S.card/2 :=
    sum_fee hTS l b μ hclose hμ hm ρ hρ
  exact le_trans (by linarith only [hsize,hr]) hu.score

end HD01.Block
end
end

-- IntScore
section
/-! Choose one probe before rounding and keep half its total discrepancy. -/
open Finset
noncomputable section
namespace HD01.Rounding

theorem score {α : Type} [DecidableEq α] (S T : Finset α)
    (l : Fin 4 → α → ℕ × ℕ) (b : Fin 4 → ℕ × ℕ → ℕ × ℕ)
    (μ : Fin 4 → ℕ × ℕ → ℝ) (F : Finset (ℕ × ℕ)) (W : ℕ × ℕ → α → ℝ)
    (ρ C η : ℝ) (J D : ℕ) (hp : S.Nonempty) (hJ : F.card ≤ J)
    (hr : Res.Repairs S T l b D) (hloss : 160*(J:ℝ)*(D:ℝ) ≤ ρ*(S.card:ℝ))
    (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : (65 + 48 * (20000*(8*C/ρ))) * (200*(8*C/ρ)*η^2) ≤ 1/2)
    (hTS : T ⊆ S) (hsize : ρ * S.card ≤ (T.card : ℝ))
    (hclose : ∀ e ∈ T, ∀ f ∈ T, ∀ i : Fin 4,
      (∀ j, j ≠ i → b j (l j e) = b j (l j f)) → b i (l i e) = b i (l i f))
    (hμ : ∀ i x, 0 ≤ μ i x)
    (hm : ∀ i, ∑ x ∈ S.image (l i), μ i x ≤ 1)
    (htriple : ∀ (i : Fin 4) (f : Fin 4 → ℕ × ℕ),
      ((S.filter fun e => ∀ k ≠ i, l k e = f k).card : ℝ) ≤
        C*S.card*∏ k ∈ univ.erase i, μ k (f k))
    (hb : ∀ a ∈ F, ∀ e ∈ S, W a e = 0 ∨ W a e = 1)
    (hd : ∀ e ∈ S, ∑ a ∈ F, W a e ≤ 1)
    (hw : ∀ a ∈ F, ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ ∀ f : Fin 4 → ℕ × ℕ,
      ∑ e ∈ S.filter (fun e => ∀ k ≠ j, l k e = f k), W a e ≤
        2*C*η^2*S.card*∏ k ∈ univ.erase j, μ k (f k))
    (hc : ∀ f : Fin 4 → ℕ × ℕ,
      ∑ e ∈ S.filter (fun e => ∀ k ≠ (1 : Fin 4), l k e = f k), (1 - ∑ a ∈ F, W a e) ≤
        C*η^2*S.card*∏ k ∈ univ.erase (1 : Fin 4), μ k (f k)) :
    ∃ a ∈ F, ∃ x : α → ℤ, (∀ e ∈ S, |x e| ≤ 1) ∧
      (∀ i t, (∑ e ∈ S, if l i e = t then x e else 0) = 0) ∧
      ρ*S.card ≤ 160*(J:ℝ)*|∑ e ∈ S, (x e:ℝ)*W a e| := by
  obtain ⟨y,hy,hy',hk,hs⟩ :=
    Block.combine S T l b μ F W ρ C η hρ hC hsmall hTS hsize hclose hμ hm htriple hb hd hw hc
  have hs' : 0 < ρ * S.card := mul_pos hρ (Nat.cast_pos.mpr (card_pos.mpr hp))
  obtain ⟨a,ha,ha'⟩ :=
    best J hs' hJ (fun q => ∑ e ∈ T, y q e * W q e) hs
  obtain ⟨x,hx,hxl,hxw⟩ :=
    repaired hTS hr _ _ (hb a ha) (hy a ha) (hy' a ha) (hk a ha)
  refine ⟨a,ha,x,hx,hxl,?_⟩
  have h := hxw.trans (add_le_add (le_abs_self _) le_rfl)
  have he := ha'.trans (mul_le_mul_of_nonneg_left h (by positivity))
  linarith only [he,hloss]

end HD01.Rounding
end
end
