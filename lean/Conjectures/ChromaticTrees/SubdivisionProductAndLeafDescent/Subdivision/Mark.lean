import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Stretch

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

def scale (b : ℕ) (s : Bag) : Bag := s.map (b*·)
def special (b j : ℕ) := b*(j-1)+1
def stamp (b j : ℕ) (s : Bag) : Bag := special b j ::ₘ scale b (s.erase j)

/-- Sum over choices of one actual j-component. -/
def select (b j : ℕ) (s : Bag) (f : Bag → ℕ) := s.count j * f (stamp b j s)

@[simp] theorem scale_zero (b : ℕ) : scale b 0 = 0 := by simp [scale]

@[simp] theorem scale_cons (b i : ℕ) (s : Bag) :
    scale b (i ::ₘ s) = (b*i) ::ₘ scale b s := by simp [scale]

@[simp] theorem scale_add (b : ℕ) (s t : Bag) :
    scale b (s+t) = scale b s + scale b t := by simp [scale]

theorem select_sum (b j : ℕ) (s : Bag) (f g : Bag → ℕ) :
    (select b j s fun l => f l + g l) = select b j s f + select b j s g :=
  Nat.mul_add ..

theorem select_run (b j : ℕ) (s : Bag) (x : RTree) (f : Bag → State → ℕ) :
    (select b j s fun l => run x (f l)) = run x fun c => select b j s (fun l => f l c) :=
  (run_left x (s.count j) (f (stamp b j s))).symm

theorem select_add (b j : ℕ) (s t : Bag) (f : Bag → ℕ) :
    select b j (s+t) f =
      (select b j s fun l => f (l + scale b t)) + (select b j t fun l => f (scale b s + l)) := by
  unfold select
  rw [Multiset.count_add,add_mul]
  congr 1
  · by_cases h : j ∈ s
    · simp [stamp,Multiset.erase_add_left_pos t h]
    simp [Multiset.count_eq_zero_of_notMem h]
  by_cases h : j ∈ t
  · simp [stamp,Multiset.erase_add_right_pos s h]
  simp [Multiset.count_eq_zero_of_notMem h]

theorem select_cons (b j i : ℕ) (s : Bag) (f : Bag → ℕ) :
    select b j (i ::ₘ s) f =
      (if i=j then f (special b j ::ₘ scale b s) else 0) +
      (select b j s fun l => f ((b*i) ::ₘ l)) := by
  rw [← Multiset.singleton_add,select_add]
  have he : scale b {i} = {b*i} := by simp [scale]
  rw [he]
  simp only [Multiset.singleton_add]
  congr 1
  by_cases h : i=j
  · subst i
    simp [select,stamp]
  simp [select,h,Ne.symm h]

variable {b i j k : ℕ}

theorem special_tail (hb : 2 ≤ b) (hi : 0 < i) :
    special b i + (b-1) = b*i := by
  have he := congrArg (b*·) (Nat.sub_add_cancel (show 1 ≤ i from hi))
  rw [Nat.mul_add,mul_one] at he
  unfold special
  omega

theorem special_add (b : ℕ) (hi : 0 < i) (k : ℕ) :
    special b (i+k) = special b i + b*k := by
  unfold special
  rw [show i+k-1=i-1+k by omega,mul_add]
  omega

theorem special_mod (hb : 2 ≤ b) (i : ℕ) : special b i % b = 1 := by
  rw [special,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

theorem special_ne (hb : 2 ≤ b) (i : ℕ) : ¬ b ∣ special b i := by
  rw [Nat.dvd_iff_mod_eq_zero,special_mod hb]
  omega

theorem special_eq (hb : 2 ≤ b) (hi : 0 < i) (hj : 0 < j) :
    special b i = special b j ↔ i=j := by
  constructor
  · intro h
    unfold special at h
    have he : i-1=j-1 := Nat.mul_left_cancel (by omega : 0<b) (by omega)
    omega
  exact congrArg _

theorem stamp_flag (hb : 2 ≤ b) (j : ℕ) (s : Bag) :
    flag (b ∣ ·) (· = special b j) (stamp b j s) := by
  rw [stamp,flag_cons]
  refine .inl ⟨special_ne hb _,rfl,?_⟩
  intro i hi
  obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp hi
  exact dvd_mul_right b r

theorem stamp_eq (hb : 2 ≤ b) {s t : Bag} (hs : j ∈ s) (ht : j ∈ t) :
    stamp b j s = stamp b j t ↔ s=t := by
  constructor
  · intro h
    have hi : Function.Injective (b*·) := fun _ _ e => Nat.mul_left_cancel (by omega) e
    have he : s.erase j = t.erase j :=
      Multiset.map_injective hi ((Multiset.cons_inj_right _).mp h)
    rw [← Multiset.cons_erase hs,← Multiset.cons_erase ht,he]
  exact congrArg _

def standard (b : ℕ) (a : State) : State := (special b a.1, scale b a.2)

def base (b : ℕ) := clean (b ∣ ·)
def chosen (b j : ℕ) := flag (b ∣ ·) (· = special b j)

structure Lift (b j : ℕ) (x : RTree) : Prop where
  base_eq : ∀ f, scan (base b) (stretch b x) f = run x fun a => f (standard b a)
  chosen_eq : ∀ f, scan (chosen b j) (stretch b x) f =
    run x fun a => select b j a.2 fun l => f (b*a.1,l)

end StanleyRed.Subdivision
