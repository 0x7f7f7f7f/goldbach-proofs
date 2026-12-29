import Conjectures.TriangleLogSaving.Hd03.Circulation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

-- FlowSquare
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Flow

variable {P Q : Finset ℕ} {S : Finset (ℕ × ℕ)} {f g : ℕ → ℤ} {H : ℕ}

def common (S : Finset (ℕ × ℕ)) (Q : Finset ℕ) (w : ℕ × ℕ) :=
  Q.filter fun j => (w.1,j) ∈ S ∧ (w.2,j) ∈ S

def quads (S : Finset (ℕ × ℕ)) :=
  (S ×ˢ S).filter fun w => (w.1.1,w.2.2) ∈ S ∧ (w.2.1,w.1.2) ∈ S

theorem energy (h : S ⊆ P ×ˢ Q) :
    ∑ w ∈ P ×ˢ P, (common S Q w).card^2 ≤ (quads S).card := by
  let tag := fun w : (ℕ × ℕ) × (ℕ × ℕ) => (w.1.1,w.2.1)
  have ht : (quads S : Set ((ℕ × ℕ) × (ℕ × ℕ))).MapsTo tag ↑(P ×ˢ P) := by
    intro w hw
    have hh := mem_product.mp (mem_filter.mp (show w ∈ quads S from hw)).1
    exact mem_product.mpr ⟨(mem_product.mp (h hh.1)).1,(mem_product.mp (h hh.2)).1⟩
  rw [card_eq_sum_card_fiberwise ht]
  apply sum_le_sum
  intro w _
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => ((w.1,z.1),(w.2,z.2)))
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp (show z ∈ common S Q w ×ˢ common S Q w from hz)
    obtain ⟨ha1,ha2⟩ := (mem_filter.mp ha).2
    obtain ⟨hb1,hb2⟩ := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha1,hb2⟩,hb1,ha2⟩,rfl⟩
  · intro a _ b _ he
    change ((w.1,a.1),(w.2,a.2)) = ((w.1,b.1),(w.2,b.2)) at he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1.2 he.2.2

theorem cauchyNat {α : Type} (A : Finset α) (m : α → ℕ) :
    (∑ e ∈ A, m e)^2 ≤ A.card * ∑ e ∈ A, m e^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) m

theorem second_moment (h : S ⊆ P ×ˢ Q) :
    S.card^2 ≤ Q.card * ∑ w ∈ P ×ˢ P, (common S Q w).card := by
  let row := fun j => P.filter fun i => (i,j) ∈ S
  have hq : (S : Set (ℕ × ℕ)).MapsTo Prod.snd ↑Q := fun _ ha => (mem_product.mp (h ha)).2
  have hcnt : S.card ≤ ∑ j ∈ Q, (row j).card := by
    rw [card_eq_sum_card_fiberwise hq]
    apply sum_le_sum
    intro j _
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      obtain ⟨ha',he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_product.mp (h ha')).1,by rwa [← he, Prod.mk.eta]⟩
    · intro a ha b hb he
      exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  refine (Nat.pow_le_pow_left hcnt 2).trans ((cauchyNat Q _).trans (Nat.mul_le_mul_left _ ?_))
  simp only [common, card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← card_filter,sq, ← card_product]
  apply card_le_card
  intro w hw
  obtain ⟨h1,h2⟩ := mem_product.mp hw
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h2).1⟩,
    (mem_filter.mp h1).2,(mem_filter.mp h2).2⟩

end HD03.Flow
end
end

-- FlowSparse
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Flow

variable {P Q : Finset ℕ} {S : Finset (ℕ × ℕ)} {f g : ℕ → ℤ} {H : ℕ}

def closePairs (P : Finset ℕ) (f : ℕ → ℤ) (H : ℕ) :=
  (P ×ˢ P).filter fun w => pop P f (f w.2) ≤ H ∧
    |rank P f H (f w.1) - rank P f H (f w.2)| ≤ 2*(H:ℤ)

theorem close_size (P : Finset ℕ) (f : ℕ → ℤ) (H : ℕ) :
    (closePairs P f H).card ≤ P.card * (4*H) := by
  unfold closePairs
  rw [card_filter,sum_product]
  calc
    _ ≤ ∑ _p ∈ P, 4*H := by
      refine sum_le_sum fun p _ => ?_
      rw [← card_filter]
      exact neighbor_card P f H p
    _ = _ := by simp

theorem sparse (h : S ⊆ P ×ˢ Q)
    (hc : ∀ w ∈ S, f w.1 ≠ g w.2 ∧
      |rank P f H (f w.1) - rank P f H (g w.2)| < (H:ℤ)) :
    S.card^4 ≤ Q.card^2 * (P.card * (4*H)) * (quads S).card := by
  have hz (w : ℕ × ℕ) (hw : w ∈ P ×ˢ P) (hn : w ∉ closePairs P f H) :
      (common S Q w).card = 0 := by
    by_contra hne
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨ha,hb⟩ := (mem_filter.mp hj).2
    have hh := (hc _ ha).2
    obtain ⟨he,hl⟩ := hc _ hb
    have hp : f w.2 ∈ P.image f := mem_image_of_mem _ (mem_product.mp hw).2
    apply hn
    refine mem_filter.mpr ⟨hw, light hp he hl, ?_⟩
    change |rank P f H (f w.1) - rank P f H (g j)| < (H:ℤ) at hh
    change |rank P f H (f w.2) - rank P f H (g j)| < (H:ℤ) at hl
    rw [abs_lt] at hh hl
    rw [abs_le]
    omega
  have ht : closePairs P f H ⊆ P ×ˢ P := filter_subset _ _
  have hm := second_moment h
  rw [← sum_subset ht hz] at hm
  calc
    S.card^4 = (S.card^2)^2 := by rw [← pow_mul]
    _ ≤ (Q.card * ∑ w ∈ closePairs P f H, (common S Q w).card)^2 :=
      Nat.pow_le_pow_left hm _
    _ ≤ Q.card^2 * ((closePairs P f H).card *
        ∑ w ∈ closePairs P f H, (common S Q w).card^2) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (cauchyNat _ _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (close_size _ _ _)
        ((sum_le_sum_of_subset ht).trans (energy h)))

end HD03.Flow
end
end

-- FlowCost
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Flow

variable {α V : Type} {F A B : Finset α} {s t : α → V} {w : α → ℝ}
    {P Q : Finset ℕ} {p q : α → ℕ} {l r : ℕ → V} {H : ℕ}

def cost (φ : V → ℤ) (s t : α → V) (e : α) := max (1 + φ (t e) - φ (s e)) 0

def near (P : Finset ℕ) (f : ℕ → ℤ) (H : ℕ) (x y : ℤ) : Prop :=
  x ≠ y ∧ |rank P f H x - rank P f H y| < (H:ℤ)

theorem edge_cost (B : Finset α) (P : Finset ℕ) (f : ℕ → ℤ) (H : ℕ)
    (i : α) (x y : ℤ) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (if i ∈ B then (H:ℝ)*a else 0) ≤
      4*(H:ℝ)*(max (1+y-x) 0:ℤ) +
      a*((rank P f H x:ℝ) - rank P f H y) +
      (if i ∈ B ∧ near P f H x y then (H:ℝ) else 0) := by
  have ht : (if i ∈ B then (H:ℝ)*a else 0) ≤ H := by
    split
    · exact mul_le_of_le_one_right (by positivity) ha'
    · positivity
  have hl : 0 ≤ (if i ∈ B ∧ near P f H x y then (H:ℝ) else 0) := by
    split <;> positivity
  by_cases h : x ≤ y
  · have hb : 1 ≤ ((max (1+y-x) 0:ℤ):ℝ) := by exact_mod_cast (by omega : (1:ℤ) ≤ max (1+y-x) 0)
    have hr : (rank P f H y:ℝ) - rank P f H x ≤
        2*(H:ℝ)*((max (1+y-x) 0:ℤ):ℝ) := by exact_mod_cast rank_step P f H x y
    have h0 : 0 ≤ (rank P f H y:ℝ) - rank P f H x :=
      sub_nonneg.mpr (by exact_mod_cast rank_mono P f H h)
    have hw := (mul_le_of_le_one_left h0 ha').trans hr
    have hh := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ H by positivity)
    linarith
  have hy : y < x := by omega
  have hr := rank_mono P f H hy.le
  have he : max (1+y-x) 0 = 0 := by omega
  have hp : 0 ≤ a*((rank P f H x:ℝ) - rank P f H y) :=
    mul_nonneg ha (sub_nonneg.mpr (by exact_mod_cast hr))
  rw [he,Int.cast_zero,mul_zero,zero_add]
  by_cases hi : i ∈ B
  · by_cases hn : near P f H x y
    · rw [ite_eq_left (And.intro hi hn)]
      exact ht.trans (le_add_of_nonneg_left hp)
    · have hk : H ≤ rank P f H x - rank P f H y := by
        by_contra h'
        exact hn ⟨by omega,abs_lt.mpr (by omega)⟩
      rw [ite_eq_left hi, mul_comm]
      exact (mul_le_mul_of_nonneg_left (show (H:ℝ) ≤ (rank P f H x:ℝ) - rank P f H y by
        exact_mod_cast hk) ha).trans (le_add_of_nonneg_right hl)
  · rw [ite_eq_right hi]
    exact add_nonneg hp hl

theorem total_cost (A B : Finset α) (s t : α → V) (P : Finset ℕ) (f : ℕ → ℤ) (H : ℕ)
    (φ : V → ℤ) (hB : B ⊆ A) (hw : ∀ e ∈ A, 0 ≤ w e ∧ w e ≤ 1) :
    (H:ℝ) * (∑ i ∈ B, w i) ≤
      4*(H:ℝ) * ((∑ i ∈ A, cost φ s t i : ℤ):ℝ) +
      (∑ i ∈ A, w i*((rank P f H (φ (s i)):ℝ) - rank P f H (φ (t i)))) +
      (H:ℝ)*(↑((B.filter (fun i => near P f H (φ (s i)) (φ (t i)))).card) : ℝ) := by
  have hs := sum_le_sum (s := A) fun i hi =>
    edge_cost B P f H i (φ (s i)) (φ (t i)) (w i) (hw i hi).1 (hw i hi).2
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hB,← mul_sum,
    sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,← filter_filter,
    filter_mem_eq_inter,inter_eq_right.mpr hB,sum_const,nsmul_eq_mul] at hs
  rw [Int.cast_sum,mul_comm (H:ℝ) (↑((B.filter _).card) : ℝ)]
  exact hs

end HD03.Flow
end
end

-- FlowMain
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Flow

variable {α V : Type} {F A B : Finset α} {s t : α → V} {w : α → ℝ}
    {P Q : Finset ℕ} {p q : α → ℕ} {l r : ℕ → V} {H : ℕ}

/-- The distinguished edges are encoded by pairs (p,q) with their common orientation.
Only this subgraph enters the four-walk bound. -/
theorem certificate (H : ℕ) (hB : B ⊆ A) (hw : ∀ e ∈ A, 0 ≤ w e ∧ w e ≤ 1)
    (key : α → ℕ × ℕ) (hk : Set.InjOn key ↑B)
    (hu : ∀ e ∈ B, key e ∈ P ×ˢ Q)
    (hl : ∀ e ∈ B, s e = l (key e).1) (hr : ∀ e ∈ B, t e = r (key e).2) :
    ∃ F ⊆ A, Balanced F s t ∧ ∃ ψ : V → ℝ,
      (∀ v, |ψ v| ≤ 2*P.card) ∧ ∃ S ⊆ B.image key,
        S.card^4 ≤ Q.card^2 * (P.card * (4*H)) * (quads S).card ∧
        (H:ℝ) * (∑ i ∈ B, w i) ≤ 4*H*F.card +
          (∑ i ∈ A, w i*(ψ (s i) - ψ (t i))) + (H:ℝ) * S.card := by
  obtain ⟨F,hf,hb,φ,hφ⟩ := dual A s t
  let f (i : ℕ) := φ (l i)
  let ψ (v : V) := (rank P f H (φ v) : ℝ)
  let C := B.filter fun i => near P f H (φ (s i)) (φ (t i))
  have hc : C ⊆ B := filter_subset _ _
  refine ⟨F,hf,hb,ψ,?_,C.image key,image_mono key hc,?_,?_⟩
  · intro v
    have hh := rank_bounds P f H (φ v)
    unfold ψ
    rw [abs_of_nonneg (by exact_mod_cast hh.1)]
    exact_mod_cast hh.2
  · refine sparse (f := f) (g := fun j => φ (r j)) (image_subset_iff.mpr
      (fun i hi => hu i (hc hi))) ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have ht := (mem_filter.mp hi).2
    rw [hl _ (hc hi),hr _ (hc hi)] at ht
    exact ht
  · have hs := total_cost A B s t P f H φ hB hw
    change (∑ i ∈ A, cost φ s t i) = (F.card:ℤ) at hφ
    rw [hφ,Int.cast_natCast] at hs
    rw [card_image_of_injOn (hk.mono (show (C : Set α) ⊆ ↑B from hc))]
    exact hs

theorem Balanced.count {K : Type} (h : Balanced F s t) (g : V → K) (u : K) :
    (F.filter fun e => g (s e) = u).card = (F.filter fun e => g (t e) = u).card := by
  have he := h (fun v => if g v = u then 1 else 0)
  rw [sum_sub_distrib,sub_eq_zero,← sum_filter,← sum_filter] at he
  simpa using he

end HD03.Flow
end
end
