import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Screen
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.Triangle
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.Train
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.Pulse

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

def Dig (x : ℝ) := x = 0 ∨ x = 1 ∨ x = -1

def occupied (f : Seq) (u v : ℕ) := (Ioc u v).filter fun i => f i ≠ 0

def Sparse (q : ℕ) (f : Seq) (s : ℕ) :=
  ∀ u v, v ≤ u + 256*q → (occupied f u v).card ≤ s

def Close (N q : ℕ) (f g : Seq) (c : ℝ) :=
  ∀ x ≤ N, |(q:ℝ)*mass f x - mass g x| ≤ c*q

def diff (W J : ℕ) (f : Seq) : Seq := slide 0 J f - slide W J f

def antisym (N : ℕ) (d : Seq) : Seq := rev N d - d

def Boundary (N W : ℕ) (d : Seq) (T : Finset ℕ) : Prop :=
  ∀ z ≤ N, antisym N d z ≠ antisym N d (z-W) → z ∈ T

structure Long (N q W b a : ℕ) (G : Seq) (d : Seq) (T : Finset ℕ) : Prop where
  dig : ∀ i ∈ Icc 1 N, Dig (d i)
  res : ∀ i ∈ Icc 1 N, d i ≠ 0 → i % 4 = 2
  sp : Sparse q d 2
  bal : mass d N = b
  close : Close N q d G 4
  zero : antisym N d 0 = 0
  bound : Boundary N W d T
  few : 2*T.card ≤ a

structure Short (N q : ℕ) (w : Seq) (e : Seq) : Prop where
  dig : ∀ i ∈ Icc 1 N, Dig (e i)
  res : ∀ i ∈ Icc 1 N, e i ≠ 0 → i % 4 = 0
  sp : Sparse q e 2
  bal : mass e N = 0
  close : Close N q e w 4

variable {N q W J s t : ℕ} {f g : Seq}

lemma mass_add (f g : Seq) (x : ℕ) : mass (f+g) x = mass f x + mass g x := by
  simp only [mass,Pi.add_apply,sum_add_distrib]

lemma mass_sub (f g : Seq) (x : ℕ) : mass (f-g) x = mass f x - mass g x := by
  simp only [mass,Pi.sub_apply,sum_sub_distrib]

lemma mass_step (f : Seq) (i : ℕ) : mass f (i+1) = mass f i + f (i+1) := by
  have hh : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by
    ext x
    simp only [mem_Icc,mem_insert]
    omega
  rw [mass,hh,sum_insert (by simp),add_comm]
  rfl

lemma diff_mass (f : Seq) (W J x : ℕ) :
    mass (diff W J f) x = mass f (min J x) - mass f (min J (x-W)) := by
  rw [diff,mass_sub,slide_mass,slide_mass,Nat.sub_zero]

lemma diff_bal (f : Seq) (hN : N = J+W) : mass (diff W J f) N = 0 := by
  rw [diff_mass,min_eq_left (by omega),min_eq_left (by omega),sub_self]

lemma Close.diff_pair {c : ℝ} (h : Close J q f g c) (W N : ℕ) :
    Close N q (diff W J f) (diff W J g) (2*c) := by
  intro x hx
  rw [diff_mass,diff_mass]
  have a := abs_le.mp (h _ (min_le_left J x))
  have b := abs_le.mp (h _ (min_le_left J (x-W)))
  rw [abs_le]; constructor <;> linarith only [a,b]

lemma close_dir {c : ℝ} (h : Close N q f g c) (hf : mass f N = 0)
    (hg : mass g N = 0) (p : Bool) : Close N q (dir N f p) (dir N g p) c := by
  cases p
  · exact h
  · intro x hx
    change |(q:ℝ)*mass (rev N f) x - mass (rev N g) x| ≤ _
    rw [rev_tail hf hx,rev_tail hg hx,mul_neg,neg_sub_neg,abs_sub_comm]
    exact h _ (Nat.sub_le _ _)

lemma occ_union {a b h : Seq} (u v : ℕ)
    (hx : ∀ i ∈ Ioc u v, a i = 0 → b i = 0 → h i = 0) :
    (occupied h u v).card ≤ (occupied a u v).card + (occupied b u v).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  by_cases ha : a i = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨hi,fun hb => hn (hx i hi ha hb)⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,ha⟩)

lemma Sparse.add (ha : Sparse q f s) (hb : Sparse q g t) : Sparse q (f+g) (s+t) := by
  intro u v hv
  refine (occ_union (a := f) (b := g) _ _ ?_).trans
    (Nat.add_le_add (ha _ _ hv) (hb _ _ hv))
  intro i _ hi hj
  simp [hi,hj]

lemma Sparse.diff_pair (h : Sparse q f 1) (W J : ℕ) : Sparse q (diff W J f) 2 := by
  intro u v hv
  have aux (k : ℕ) : (occupied (slide k J f) u v).card ≤ 1 := by
    refine le_trans ?_ (h (u-k) (v-k) (by omega))
    refine card_le_card_of_injOn (fun i => i-k) ?_ ?_
    · intro i hi
      obtain ⟨hx,hn⟩ := mem_filter.mp hi
      rw [mem_Ioc] at hx
      unfold slide at hn
      split at hn
      · exact mem_filter.mpr ⟨mem_Ioc.mpr (by change u-k < i-k ∧ i-k ≤ v-k; omega),hn⟩
      · exact (hn rfl).elim
    · intro i hi j hj hh
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      change i-k = j-k at hh
      unfold slide at hi' hj'
      split at hi' <;> split at hj' <;> first | omega | exact (hi' rfl).elim | exact (hj' rfl).elim
  refine (occ_union (a := slide 0 J f) (b := slide W J f) _ _ ?_).trans
    (Nat.add_le_add (aux _) (aux _))
  intro i _ hi hj
  rw [diff,Pi.sub_apply,hi,hj,sub_self]

end
end GS03
