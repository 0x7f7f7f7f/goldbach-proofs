import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.Interval

-- FlowTrail
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Flow

variable {α V : Type} {A F D : Finset α} {s t : α → V} {x y z : V} {e : α}

/-- Integral balance, tested against an arbitrary vertex function. -/
def Balanced (F : Finset α) (s t : α → V) : Prop :=
  ∀ g : V → ℤ, (∑ e ∈ F, (g (s e) - g (t e))) = 0

def start (s t : α → V) (F : Finset α) (e : α) := if e ∈ F then t e else s e

def wt (F : Finset α) (e : α) : ℤ := if e ∈ F then -1 else 1

/-- An edge-simple residual walk. The set carries all its edges, in either direction. -/
inductive Trail (A F : Finset α) (s t : α → V) : V → V → Finset α → Prop
| nil (x : V) : Trail A F s t x x ∅
| cons {y : V} {D : Finset α} (e : α) (he : e ∈ A) (hd : e ∉ D)
    (h : Trail A F s t (start t s F e) y D) :
    Trail A F s t (start s t F e) y (insert e D)

theorem Trail.sub (h : Trail A F s t x y D) : D ⊆ A := by
  induction h with
  | nil => exact empty_subset _
  | cons e he _ _ ih => exact insert_subset he ih

theorem Trail.telescope (h : Trail A F s t x y D) (g : V → ℤ) :
    ∑ e ∈ D, wt F e * (g (s e) - g (t e)) = g x - g y := by
  induction h with
  | nil => simp
  | cons e he hd _ ih =>
    rw [sum_insert hd, ih]
    by_cases h : e ∈ F <;> simp [wt,start,h]

theorem Trail.split (h : Trail A F s t x y D) (he : e ∈ D) :
    ∃ L R : Finset α, Trail A F s t x (start t s F e) L ∧
      Trail A F s t (start t s F e) y R ∧ e ∉ R ∧
      L ⊆ D ∧ R ⊆ D ∧
      (∑ i ∈ D, wt F i) = (∑ i ∈ L, wt F i) + (∑ i ∈ R, wt F i) := by
  induction h with
  | nil => simp at he
  | @cons y D i hi hd ht ih =>
    rcases mem_insert.mp he with rfl | he
    · refine ⟨{e},D,Trail.cons e hi (notMem_empty _) (Trail.nil _),ht,hd,
        singleton_subset_iff.mpr (mem_insert_self _ _),subset_insert _ _,?_⟩
      rw [sum_insert hd, sum_singleton]
    · obtain ⟨L,R,hl,hr,he',hl',hr',hv⟩ := ih he
      have hx : i ∉ L := fun h => hd (hl' h)
      refine ⟨insert i L,R,Trail.cons i hi hx hl,hr,he',insert_subset_insert i hl',
        hr'.trans (subset_insert _ _),?_⟩
      rw [sum_insert hd, sum_insert hx, hv, add_assoc]

theorem Trail.cycle (h : Trail A F s t x x D) (hf : F ⊆ A) (hb : Balanced F s t)
    (hm : ∀ G ⊆ A, Balanced G s t → G.card ≤ F.card) :
    ∑ e ∈ D, wt F e ≤ 0 := by
  let G := (F \ D) ∪ (D \ F)
  have hg : G ⊆ A := union_subset (sdiff_subset.trans hf) (sdiff_subset.trans h.sub)
  have upd (f : α → ℤ) :
      (∑ e ∈ G, f e) = (∑ e ∈ F, f e) + ∑ e ∈ D, wt F e * f e := by
    have onA (S : Finset α) (hs : S ⊆ A) (g : α → ℤ) :
        ∑ e ∈ S, g e = ∑ e ∈ A, if e ∈ S then g e else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
    rw [onA G hg, onA F hf, onA D h.sub, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ F <;> by_cases hj : i ∈ D <;> simp [G,wt,hi,hj]
  have bg : Balanced G s t := by
    intro g
    rw [upd, hb g, h.telescope g]
    simp
  have he := upd (fun _ => 1)
  have le : (G.card : ℤ) ≤ F.card := by exact_mod_cast hm G hg bg
  simp at he
  linarith

end HD03.Flow
end
end

-- FlowDual
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Flow

variable {α V : Type} {A F D : Finset α} {s t : α → V} {x y z : V} {e : α}

theorem potentials (hf : F ⊆ A) (hb : Balanced F s t)
    (hm : ∀ G ⊆ A, Balanced G s t → G.card ≤ F.card) :
    ∃ φ : V → ℤ, ∀ i ∈ A, wt F i + φ (start t s F i) ≤ φ (start s t F i) := by
  let score (S : Finset α) := ∑ i ∈ S, wt F i
  have best (v : V) : ∃ r : ℤ, (∃ S y, Trail A F s t v y S ∧ score S = r) ∧
      ∀ S y, Trail A F s t v y S → score S ≤ r := by
    let paths := A.powerset.filter fun S => ∃ y, Trail A F s t v y S
    have hn : paths.Nonempty :=
      ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),v,Trail.nil v⟩⟩
    obtain ⟨M,hM,hmax⟩ := exists_max_image paths score hn
    obtain ⟨y,hy⟩ := (mem_filter.mp hM).2
    exact ⟨score M,⟨M,y,hy,rfl⟩,fun S y h =>
      hmax S (mem_filter.mpr ⟨mem_powerset.mpr h.sub,y,h⟩)⟩
  choose φ hφ using best
  refine ⟨φ,fun i hi => ?_⟩
  obtain ⟨D,y,h,he⟩ := (hφ (start t s F i)).1
  have step (S : Finset α) (hs : Trail A F s t (start t s F i) y S) (hn : i ∉ S) :
      wt F i + score S ≤ φ (start s t F i) := by
    have hu := (hφ _).2 _ _ (Trail.cons i hi hn hs)
    unfold score at *
    rwa [sum_insert hn] at hu
  rw [← he]
  by_cases hiD : i ∈ D
  · obtain ⟨L,R,hL,hR,hnot,_,_,heq⟩ := h.split hiD
    have hh : score D ≤ score R := by
      unfold score
      rw [heq]
      exact add_le_of_nonpos_left (hL.cycle hf hb hm)
    exact (add_le_add_right hh _).trans (step R hR hnot)
  · exact step D h hiD

theorem dual (A : Finset α) (s t : α → V) :
    ∃ F ⊆ A, Balanced F s t ∧ ∃ φ : V → ℤ,
      (∑ e ∈ A, max (1 + φ (t e) - φ (s e)) 0) = (F.card:ℤ) := by
  let ok := A.powerset.filter fun S => Balanced S s t
  have hn : ok.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),fun g => by simp⟩⟩
  obtain ⟨F,hF,hmax⟩ := exists_max_image ok Finset.card hn
  obtain ⟨hf,hb⟩ := mem_filter.mp hF
  have ha := mem_powerset.mp hf
  obtain ⟨φ,hφ⟩ := potentials ha hb (fun G hg h => hmax G
    (mem_filter.mpr ⟨mem_powerset.mpr hg,h⟩))
  refine ⟨F,ha,hb,φ,?_⟩
  rw [← sum_subset ha (show ∀ i ∈ A, i ∉ F → max (1 + φ (t i) - φ (s i)) 0 = 0 from by
    intro i hi he
    have h := hφ _ hi
    simp only [wt,start,he,↓reduceIte] at h
    exact max_eq_right (by linarith))]
  calc
    _ = ∑ e ∈ F, (1 - (φ (s e) - φ (t e))) := by
      apply sum_congr rfl
      intro i hi
      have h := hφ _ (ha hi)
      simp only [wt,start,hi,↓reduceIte] at h
      rw [max_eq_left (by linarith)]
      ring
    _ = _ := by rw [sum_sub_distrib,hb φ]; simp

end HD03.Flow
end
end

-- FlowRank
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Flow

variable {V : Type} {P Q : Finset V} {f : V → ℤ} {H : ℕ} {x y : ℤ}

def pop (P : Finset V) (f : V → ℤ) (u : ℤ) : ℕ := (P.filter fun v => f v = u).card

def clip (P : Finset V) (f : V → ℤ) (H : ℕ) (u : ℤ) : ℤ := (min H (pop P f u) : ℕ)

def mark (u x : ℤ) : ℤ := if u < x then 2 else if u = x then 1 else 0

def rank (P : Finset V) (f : V → ℤ) (H : ℕ) (x : ℤ) : ℤ :=
  ∑ u ∈ P.image f, mark u x * clip P f H u

theorem clip_nn (P : Finset V) (f : V → ℤ) (H : ℕ) (u : ℤ) : 0 ≤ clip P f H u :=
  Int.natCast_nonneg _

theorem clip_le (P : Finset V) (f : V → ℤ) (H : ℕ) (u : ℤ) :
    clip P f H u ≤ H := by unfold clip; exact_mod_cast min_le_left _ _

theorem mark_bounds (u x : ℤ) : 0 ≤ mark u x ∧ mark u x ≤ 2 := by
  unfold mark
  split_ifs <;> omega

theorem mark_mono (u : ℤ) (h : x ≤ y) : mark u x ≤ mark u y := by
  unfold mark
  split_ifs <;> omega

theorem rank_bounds (P : Finset V) (f : V → ℤ) (H : ℕ) (x : ℤ) :
    0 ≤ rank P f H x ∧ rank P f H x ≤ 2*P.card := by
  constructor
  · exact sum_nonneg fun u _ => mul_nonneg (mark_bounds u x).1 (clip_nn _ _ _ _)
  · have ht : (P.card:ℤ) = ∑ u ∈ P.image f, (pop P f u:ℤ) := by
      unfold pop
      exact_mod_cast card_eq_sum_card_image f P
    rw [ht, mul_sum]
    refine sum_le_sum (fun i _ => mul_le_mul (mark_bounds i x).2 ?_ (clip_nn _ _ _ _) (by decide))
    unfold clip
    exact_mod_cast min_le_right _ _

theorem rank_mono (P : Finset V) (f : V → ℤ) (H : ℕ) :
    Monotone (rank P f H) := by
  intro x y h
  exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (mark_mono u h) (clip_nn _ _ _ _)

theorem rank_step (P : Finset V) (f : V → ℤ) (H : ℕ) (x y : ℤ) :
    rank P f H y - rank P f H x ≤ 2*(H:ℤ)*max (1+y-x) 0 := by
  by_cases hl : y ≤ x
  · exact (sub_nonpos.mpr (rank_mono P f H hl)).trans
      (mul_nonneg (by positivity) (le_max_right _ _))
  have hxy : x < y := by omega
  let S := (P.image f) ∩ Icc x y
  let F := fun u => (mark u y - mark u x) * clip P f H u
  have he : (∑ u ∈ P.image f, F u) = ∑ u ∈ S, F u := by
    symm
    refine sum_subset inter_subset_left (fun i hi hs => ?_)
    have hh : i < x ∨ y < i := by
      by_contra! h
      exact hs (mem_inter.mpr ⟨hi,mem_Icc.mpr ⟨by omega,by omega⟩⟩)
    have he' : mark i y = mark i x := by unfold mark; split_ifs <;> omega
    simp [F,he']
  have hc : (S.card:ℤ) ≤ max (1+y-x) 0 := by
    have hc' : (S.card:ℤ) ≤ (Icc x y).card := by
      exact_mod_cast card_le_card (show S ⊆ Icc x y from inter_subset_right)
    rw [Int.card_Icc_of_le x y (by omega)] at hc'
    omega
  calc
    _ = ∑ u ∈ P.image f, F u := by simp only [rank, F, sub_mul,sum_sub_distrib]
    _ = ∑ u ∈ S, F u := he
    _ ≤ ∑ _u ∈ S, 2*(H:ℤ) := by
      refine sum_le_sum fun i _ => mul_le_mul ?_ (clip_le _ _ _ _) (clip_nn _ _ _ _) (by decide)
      have h1 := (mark_bounds i x).1
      have h2 := (mark_bounds i y).2
      omega
    _ = 2*(H:ℤ)*S.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem rank_gap (P : Finset V) (f : V → ℤ) (H : ℕ) (h : x < y) :
    (∑ i ∈ (P.image f) ∩ Icc x y, clip P f H i) ≤
      rank P f H y - rank P f H x := by
  unfold rank
  rw [← sum_sub_distrib]
  refine le_trans (b := ∑ i ∈ (P.image f) ∩ Icc x y,
    (mark i y * clip P f H i - mark i x * clip P f H i)) ?_ (sum_le_sum_of_subset_of_nonneg inter_subset_left
    (fun i _ _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (mark_mono i h.le) (clip_nn P f H i))))
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_Icc.mp (mem_inter.mp hi).2
  have h1 : 1 ≤ mark i y - mark i x := by unfold mark; split_ifs <;> omega
  rw [← sub_mul]
  exact le_mul_of_one_le_left (clip_nn _ _ _ _) h1

end HD03.Flow
end
end

-- FlowNear
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Flow

variable {V : Type} {P Q : Finset V} {f : V → ℤ} {H : ℕ} {x y : ℤ}

/-- An edge connecting different levels less than H apart cannot start in a heavy level. -/
theorem light (hx : x ∈ P.image f) (hne : x ≠ y)
    (h : |rank P f H x - rank P f H y| < (H:ℤ)) : pop P f x ≤ H := by
  have aux (a b : ℤ) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
      clip P f H x ≤ rank P f H b - rank P f H a := by
    refine le_trans ?_ (rank_gap P f H hab)
    exact single_le_sum (f := clip P f H) (fun i _ => clip_nn _ _ _ i)
      (mem_inter.mpr ⟨hx,mem_Icc.mpr ⟨hax,hxb⟩⟩)
  rw [abs_lt] at h
  have low : clip P f H x < H := by
    rcases hne.lt_or_gt with hxy | hyx
    · have hh := aux _ _ hxy le_rfl hxy.le
      omega
    · have hh := aux _ _ hyx hyx.le le_rfl
      omega
  unfold clip at low
  omega

theorem band_card (hq : Q ⊆ P)
    (hl : ∀ p ∈ Q, pop P f (f p) ≤ H)
    (hd : ∀ p ∈ Q, ∀ q ∈ Q, rank P f H (f q) - rank P f H (f p) ≤ 4*(H:ℤ)) :
    Q.card ≤ 4*H := by
  by_cases hn : Q.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image Q f hn
    obtain ⟨y,hy,hmax⟩ := exists_max_image Q f hn
    rcases (hmin y hy).eq_or_lt with he|hlt
    · have sub : Q ⊆ P.filter (fun p => f p = f x) := by
        intro p hp
        exact mem_filter.mpr ⟨hq hp, le_antisymm ((hmax p hp).trans_eq he.symm) (hmin p hp)⟩
      exact (card_le_card sub).trans ((hl x hx).trans (by omega))
    have hi : Q.image f ⊆ (P.image f) ∩ Icc (f x) (f y) := by
      intro i h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨mem_image_of_mem _ (hq hp), mem_Icc.mpr ⟨hmin p hp,hmax p hp⟩⟩
    have hs : (Q.card:ℤ) = ∑ i ∈ Q.image f, (pop Q f i:ℤ) := by
      unfold pop
      exact_mod_cast card_eq_sum_card_image f Q
    have bnd : (Q.card:ℤ) ≤ 4*(H:ℤ) := by
      rw [hs]
      refine le_trans ?_ ((rank_gap P f H hlt).trans (hd x hx y hy))
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := clip P f H) hi
        (fun i _ _ => clip_nn _ _ _ _))
      apply sum_le_sum
      intro i h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have ha : pop Q f (f p) ≤ pop P f (f p) := card_le_card (filter_subset_filter _ hq)
      unfold clip
      exact_mod_cast le_min (ha.trans (hl p hp)) ha
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    omega

theorem neighbor_card (P : Finset V) (f : V → ℤ) (H : ℕ) (p : V) :
    (P.filter fun q => pop P f (f q) ≤ H ∧
      |rank P f H (f p) - rank P f H (f q)| ≤ 2*(H:ℤ)).card ≤ 4*H := by
  refine band_card (filter_subset _ _) (fun _ ha => (mem_filter.mp ha).2.1) ?_
  intro a ha b hb
  have u := (mem_filter.mp ha).2.2
  have v := (mem_filter.mp hb).2.2
  rw [abs_le] at u v
  omega

end HD03.Flow
end
end
