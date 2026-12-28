import Mathlib

/- The packed reflection-table method and three-bit and eight-bit encodings follow
carl-joseph-lee, HcExceptionalWeylOrbitOrders. Here the rows enumerate actual
roots and include distance certificates from the simple rows. -/
namespace ExKill
open Finset

abbrev Root (n : ℕ) := Fin n → ℤ
variable {n m : ℕ}

def reflect (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) (x : Root n) : Root n :=
  fun j => x j - x i * C i j

def grow (C : Matrix (Fin n) (Fin n) ℤ) (U : Finset (Root n)) :=
  U ∪ univ.biUnion (fun i => U.image (reflect C i))

def orbit (C : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :=
  Nat.iterate (grow C) k (univ.image (fun i => C i))

def valKey (x : Root n) : ℤ := ∑ j, (8:ℤ)^j.val * x j

def row (n A i : ℕ) : Root n := fun j =>
  (((A >>> (3*(n*i+j.val))) &&& 7 : ℕ) : ℤ) - 3

def ix (m Z i : ℕ) := Fin.ofNat (m+1) ((Z >>> (8*i)) &&& 255)

def simple (C : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Root n := fun j => C i j

def cert (C : Matrix (Fin n) (Fin n) ℤ) (m A Z D S : ℕ) (h : Fin n → ℤ) : Prop :=
  let X := fun u : Fin (m+1) => row n A u.val
  let flip := fun (u : Fin (m+1)) (i : Fin n) => ix m Z (n*u.val+i.val)
  let depth := fun u : Fin (m+1) => (D >>> (5*u.val)) &&& 31
  (∀ i, C i i = 2) ∧
  (∀ u : Fin m, valKey (X u.castSucc) < valKey (X u.succ)) ∧
  (∀ i : Fin n, X (ix m S i.val) = simple C i) ∧
  (∀ u i, reflect C i (X u) = X (flip u i)) ∧
  (∀ u, depth u ≤ 240 ∧ ((∃ i, X u = simple C i) ∨ ∃ i, depth (flip u i) < depth u)) ∧
  (∀ i, (∑ u, X u i * X u i) = 2*h i) ∧
  (∀ u, ∃ j, X u j ≠ 0 ∧ (X u j).natAbs ≤ 4) ∧
  ((∀ u j, (X u j).natAbs ≤ 2) ∨
   (∀ u v, (∃ j, X v j ≠ -X u j) → ∃ j, X u j + X v j ≠ 0 ∧ (X u j + X v j).natAbs ≤ 4))

instance (C : Matrix (Fin n) (Fin n) ℤ) (m A Z D S : ℕ) (h : Fin n → ℤ) :
    Decidable (cert C m A Z D S h) := by
  unfold cert
  dsimp only
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

def rk (t : Fin 5) := if t.val = 0 then 2 else if t.val = 1 then 4 else if t.val = 2 then 6 else if t.val = 3 then 7 else 8

def cartan (t : Fin 5) : Matrix (Fin (rk t)) (Fin (rk t)) Int :=
  let n := rk t
  fun i j =>
      if i = j then 2 else if t.val = 0 then
        (if i.val = 0 ∧ j.val = 1 then -3 else if i.val = 1 ∧ j.val = 0 then -1 else 0)
      else if t.val = 1 then
        (if i.val = 1 ∧ j.val = 2 then -2 else
          if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0)
      else if (i.val + 1 = j.val ∧ j.val < n - 1) ∨ (j.val + 1 = i.val ∧ i.val < n - 1) ∨
        (i.val = 2 ∧ j.val = n - 1) ∨ (j.val = 2 ∧ i.val = n - 1) then -1 else 0

def half (t : Fin 5) : Fin (rk t) → ℤ := fun i =>
  if t.val = 0 then (if i.val = 0 then 8 else 24 : ℤ)
  else if t.val = 1 then (if i.val < 2 then 18 else 36) else if t.val = 2 then 24 else if t.val = 3 then 36 else 60

structure Info (C : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (h : Fin n → ℤ) : Prop where
  diag : ∀ i, C i i = 2
  count : (orbit C 240).card = m
  fixed : grow C (orbit C 240) = orbit C 240
  values : ∀ i j, (∑ x ∈ orbit C 240, x i * x j) = h i * C i j
  nonzero : ∀ x ∈ orbit C 240, ∃ j, x j ≠ 0 ∧ (x j).natAbs ≤ 4
  apart : ∀ x ∈ orbit C 240, ∀ y ∈ orbit C 240, (∃ j, y j ≠ -x j) →
    ∃ j, x j + y j ≠ 0 ∧ (x j + y j).natAbs ≤ 4

private theorem twice {C : Matrix (Fin n) (Fin n) ℤ} (hd : ∀ i, C i i = 2)
    (i : Fin n) (x : Root n) : reflect C i (reflect C i x) = x := by
  funext j
  simp only [reflect,hd]
  ring

private theorem extend (C : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    orbit C (k+1) = grow C (orbit C k) := Function.iterate_succ_apply' _ _ _

private theorem larger (C : Matrix (Fin n) (Fin n) ℤ) : Monotone (orbit C) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [extend]
  exact subset_union_left

private theorem reflect_sum {C : Matrix (Fin n) (Fin n) ℤ} (hd : ∀ i, C i i = 2)
    (R : Finset (Root n)) (hf : grow C R = R) (i j : Fin n) (v : ℤ)
    (hv : (∑ x ∈ R, x i * x i) = 2*v) :
    (∑ x ∈ R, x i * x j) = v * C i j := by
  have mem (x) (hx : x ∈ R) : reflect C i x ∈ R := by
    rw [← hf]
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hx⟩)
  have eq : (∑ x ∈ R, x i*x j) = ∑ x ∈ R, reflect C i x i * reflect C i x j := by
    symm
    refine sum_bij (fun x _ => reflect C i x) mem ?_ ?_ (by intros; rfl)
    · intro a _ b _ hab
      simpa only [twice hd] using congrArg (reflect C i) hab
    · intro x hx
      exact ⟨_,mem x hx,twice hd i x⟩
  have hs : (∑ x ∈ R, x i*x j) = (∑ x ∈ R, x i*x i)*C i j - (∑ x ∈ R, x i*x j) := by
    rw [sum_mul, ← sum_sub_distrib]
    conv_lhs => rw [eq]
    refine sum_congr rfl fun x _ => ?_
    simp only [reflect, hd]
    ring
  rw [hv] at hs
  linarith

set_option maxRecDepth 8192 in
theorem certify {C : Matrix (Fin n) (Fin n) ℤ} {A Z D S : ℕ} {h : Fin n → ℤ}
    (hc : cert C m A Z D S h) : Info C (m+1) h := by
  let X := fun u : Fin (m+1) => row n A u.val
  let flip := fun (u : Fin (m+1)) (i : Fin n) => ix m Z (n*u.val+i.val)
  let depth := fun u : Fin (m+1) => (D >>> (5*u.val)) &&& 31
  obtain ⟨hd,ho,h0,hf,hr,hs,hn,hb⟩ := hc
  have mono : StrictMono (fun u => valKey (X u)) := Fin.strictMono_iff_lt_succ.mpr ho
  have inj : Function.Injective X := fun _ _ e => mono.injective (congrArg valKey e)
  let R := univ.image X
  have closed : grow C R = R := by
    apply Subset.antisymm _ subset_union_left
    intro x hx
    rcases mem_union.mp hx with h'|h'
    · exact h'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨flip u i,mem_univ _,(hf u i).symm⟩
  have inc (k : ℕ) : orbit C k ⊆ R := by
    induction k with
    | zero =>
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ univ.image (fun i => C i) from hx)
      exact mem_image.mpr ⟨_,mem_univ _,h0 i⟩
    | succ k ih =>
      rw [extend]
      intro x hx
      rcases mem_union.mp hx with h'|h'
      · exact ih h'
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h'
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      rw [← closed]
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (ih hy)⟩)
  have reach (k : ℕ) (u : Fin (m+1)) (hu : depth u ≤ k) : X u ∈ orbit C k := by
    induction k using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      rcases (hr u).2 with ⟨i,hi⟩|⟨i,hi⟩
      · apply (larger C (Nat.zero_le k))
        exact mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
      · have hlt : depth (flip u i) < k := lt_of_lt_of_le hi hu
        have hy := ih _ hlt (flip u i) le_rfl
        apply (larger C (Nat.succ_le_of_lt hlt))
        rw [extend]
        refine mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨_,hy,?_⟩⟩)
        rw [show X (flip u i) = reflect C i (X u) from (hf u i).symm,twice hd]
  have he : orbit C 240 = R := by
    refine Subset.antisymm (inc _) ?_
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact reach 240 u (hr u).1
  refine ⟨hd,?_,by rw [he, closed],?_,?_,?_⟩
  · rw [he, show R = univ.image X from rfl, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · intro i j
    rw [he]
    apply reflect_sum hd R closed i j
    rw [show R = univ.image X from rfl, sum_image inj.injOn]
    exact hs i
  · rw [he]
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact hn u
  · rw [he]
    intro x hx y hy hn'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    rcases hb with h'|h'
    · obtain ⟨j,hj⟩ := hn'
      have h1 : (X u j).natAbs ≤ 2 := h' u j
      have h2 : (X v j).natAbs ≤ 2 := h' v j
      exact ⟨j,by omega,by omega⟩
    · exact h' u v hn'
end ExKill
