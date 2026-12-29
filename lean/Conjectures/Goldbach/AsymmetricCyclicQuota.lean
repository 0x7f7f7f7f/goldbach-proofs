import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.LinearCombination

section
open Finset
open scoped Classical

namespace QuotaMoves

variable {ι G : Type*} [AddCommGroup G] {s t : Finset ι}
variable {p : ι → G} {g : ι → ℤ} {i : ι}

structure Atom (p : ι → G) (s : Finset ι) : Prop where
  nonempty : s.Nonempty
  zero : ∑ i ∈ s, p i = 0
  least : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, p i) = 0 → t = s

theorem smaller (h : t ⊆ s) (e : t.Nonempty) : (s \ t).card < s.card := by
  rw [card_sdiff_of_subset h]
  have a := card_le_card h
  have b := card_pos.mpr e
  omega

theorem remove_zero (h : t ⊆ s) (a : ∑ i ∈ s, p i = 0) (b : ∑ i ∈ t, p i = 0) :
    ∑ i ∈ s \ t, p i = 0 := by
  simpa only [a,b,add_zero] using (sum_sdiff (f := p) h)

theorem marked (z : ∑ j ∈ s, p j = 0) (hi : i ∈ s) :
    ∃ t ⊆ s, i ∈ t ∧ Atom p t := by
  let F := s.powerset.filter fun u => i ∈ u ∧ (∑ j ∈ u, p j) = 0
  have mem : ∀ u, u ∈ F ↔ u ⊆ s ∧ i ∈ u ∧ (∑ j ∈ u, p j) = 0 := by
    intro u
    simp only [F,mem_filter,mem_powerset]
  obtain ⟨u,hu,small⟩ := exists_min_image F Finset.card
    ⟨s,(mem s).mpr ⟨Subset.rfl,hi,z⟩⟩
  obtain ⟨h,atI,zu⟩ := (mem u).mp hu
  refine ⟨u,h,atI,⟨i,atI⟩,zu,?_⟩
  intro v hv ne zv
  by_cases inside : i ∈ v
  · exact eq_of_subset_of_card_le hv (small _ ((mem v).mpr ⟨hv.trans h,inside,zv⟩))
  · have hs := small _ ((mem (u \ v)).mpr
      ⟨sdiff_subset.trans h,mem_sdiff.mpr ⟨atI,inside⟩,remove_zero hv zu zv⟩)
    exact ((smaller hv ne).not_ge hs).elim

theorem profitable (z : ∑ j ∈ s, p j = 0) (pos : 0 < ∑ j ∈ s, g j) :
    ∃ t ⊆ s, Atom p t ∧ 0 < ∑ j ∈ t, g j := by
  let F := s.powerset.filter fun u => (∑ j ∈ u, p j) = 0 ∧ 0 < ∑ j ∈ u, g j
  have mem : ∀ u, u ∈ F ↔ u ⊆ s ∧ (∑ j ∈ u, p j) = 0 ∧ 0 < ∑ j ∈ u, g j := by
    intro u
    simp only [F,mem_filter,mem_powerset]
  obtain ⟨u,hu,small⟩ := exists_min_image F Finset.card
    ⟨s,(mem s).mpr ⟨Subset.rfl,z,pos⟩⟩
  obtain ⟨h,zu,hg⟩ := (mem u).mp hu
  have ne : u.Nonempty := by
    rcases u.eq_empty_or_nonempty with e|e
    · simp [e] at hg
    · exact e
  refine ⟨u,h,⟨ne,zu,?_⟩,hg⟩
  intro v hv nv zv
  by_cases good : 0 < ∑ j ∈ v, g j
  · exact eq_of_subset_of_card_le hv (small _ ((mem v).mpr ⟨hv.trans h,zv,good⟩))
  · have add := sum_sdiff (f := g) hv
    have hs := small _ ((mem (u \ v)).mpr
      ⟨sdiff_subset.trans h,remove_zero hv zu zv,by omega⟩)
    exact ((smaller hv nv).not_ge hs).elim

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

variable {ι : Type*} {s t : Finset ι} {g : ι → ℤ} {a b : ℤ}

def Free (g : ι → ℤ) (s : Finset ι) : Prop :=
  ∀ u ⊆ s, u.Nonempty → (∑ i ∈ u, g i) ≠ 0

theorem Free.subset (h : Free g s) (e : t ⊆ s) : Free g t :=
  fun u sub => h u (sub.trans e)

theorem Free.neg (h : Free g s) : Free (fun i => -g i) s := by
  intro u sub ne
  rw [sum_neg_distrib]
  exact neg_ne_zero.mpr (h u sub ne)

theorem Free.omit (h : Free g s) {i : ι} (hi : i ∈ s) (sub : t ⊆ s.erase i) :
    (∑ j ∈ t, g j) ≠ (∑ j ∈ s, g j) := by
  intro e
  have ts := sub.trans (erase_subset i s)
  have ne : (s \ t).Nonempty := ⟨i,mem_sdiff.mpr ⟨hi,fun v =>
    notMem_erase i s (sub v)⟩⟩
  exact h _ sdiff_subset ne (by have z := sum_sdiff (f := g) ts; omega)

theorem Free.positive_marks (h : Free g s)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (low : 1-a ≤ ∑ i ∈ s, g i) (high : (∑ i ∈ s, g i) ≤ b-1) :
    ∃ F ⊆ Icc 1 (b-1), F.card = (s.filter fun i => 0 < g i).card ∧
      ∀ z ∈ F, ∃ u ⊆ s, (∑ i ∈ u, g i) = z := by
  induction eqN : s.card using Nat.strong_induction_on generalizing s with
  | ind len ih =>
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      exact ⟨∅,empty_subset _,by simp,by simp⟩
    let z := ∑ j ∈ s, g j
    have nz : z ≠ 0 := h s Subset.rfl ne
    have pick : ∃ i ∈ s, (0 < z ∧ 0 < g i) ∨ (z < 0 ∧ g i < 0) := by
      rcases lt_or_gt_of_ne nz with hn|hp
      · obtain ⟨i,hi,k⟩ := exists_lt_of_sum_lt (s := s) (f := g) (g := fun _ => (0 : ℤ))
          (by simpa only [sum_const_zero] using hn)
        exact ⟨i,hi,Or.inr ⟨hn,k⟩⟩
      · obtain ⟨i,hi,k⟩ := exists_lt_of_sum_lt (s := s) (g := g) (f := fun _ => (0 : ℤ))
          (by simpa only [sum_const_zero] using hp)
        exact ⟨i,hi,Or.inl ⟨hp,k⟩⟩
    obtain ⟨i,hi,d⟩ := pick
    have e := sum_erase_add s g hi
    have l := lim i hi
    have less : (s.erase i).card < len := eqN ▸ card_erase_lt_of_mem hi
    have sub := erase_subset i s
    change 1-a ≤ z at low
    change z ≤ b-1 at high
    change _ + _ = z at e
    obtain ⟨F,hF,count,realized⟩ := ih _ less (h.subset sub)
      (fun j hj => lim j (sub hj)) (by omega) (by omega) rfl
    have keep : ∀ x ∈ F, ∃ u ⊆ s, (∑ j ∈ u, g j) = x := by
      intro x hx
      obtain ⟨u,hu,ex⟩ := realized x hx
      exact ⟨u,hu.trans sub,ex⟩
    have fresh : z ∉ F := by
      intro hz
      obtain ⟨u,hu,ez⟩ := realized z hz
      exact h.omit hi hu ez
    have same := insert_erase hi
    have base : (s.filter fun i => 0 < g i).card =
        ((insert i (s.erase i)).filter fun i => 0 < g i).card := by rw [same]
    rw [base,filter_insert]
    rcases d with ⟨pos,ok⟩|⟨_,neg⟩
    · refine ⟨insert z F,insert_subset (mem_Icc.mpr ⟨by omega,high⟩) hF,?_,?_⟩
      · rw [ite_eq_left ok,card_insert_of_notMem fresh,card_insert_of_notMem,count]
        exact fun u => notMem_erase i s (mem_filter.mp u).1
      · intro x hx
        rcases mem_insert.mp hx with rfl|old
        · exact ⟨s,Subset.rfl,rfl⟩
        · exact keep x old
    · rw [ite_eq_right (by omega : ¬0 < g i)]
      exact ⟨F,hF,count,keep⟩

theorem Free.positives (h : Free g s) (hb : 1 ≤ b)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (low : 1-a ≤ ∑ i ∈ s, g i) (high : (∑ i ∈ s, g i) ≤ b-1) :
    ((s.filter fun i => 0 < g i).card : ℤ) ≤ b-1 := by
  obtain ⟨F,sub,count,_⟩ := h.positive_marks lim low high
  have le := card_le_card sub
  rw [Int.card_Icc,count] at le
  omega

theorem Free.negatives (h : Free g s) (ha : 1 ≤ a)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (low : 1-a ≤ ∑ i ∈ s, g i) (high : (∑ i ∈ s, g i) ≤ b-1) :
    ((s.filter fun i => g i < 0).card : ℤ) ≤ a-1 := by
  have e := h.neg.positives (a := b) ha (fun i hi => by have m := lim i hi; omega)
    (by rw [sum_neg_distrib]; omega) (by rw [sum_neg_distrib]; omega)
  simpa only [neg_pos] using e

theorem Free.nonzero (h : Free g s) {i : ι} (hi : i ∈ s) : g i ≠ 0 := by
  simpa only [sum_singleton] using h {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)

theorem Free.length (h : Free g s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (low : 1-a ≤ ∑ i ∈ s, g i) (high : (∑ i ∈ s, g i) ≤ b-1) :
    (s.card : ℤ) ≤ a+b-2 := by
  have pos := h.positives hb lim low high
  have neg := h.negatives ha lim low high
  have eq : (s.filter fun i => ¬0 < g i) = (s.filter fun i => g i < 0) := by
    apply filter_congr
    intro i hi
    have k := h.nonzero hi
    omega
  have count := card_filter_add_card_filter_not (s := s) (fun i => 0 < g i)
  rw [eq] at count
  omega

theorem Atom.erase_free (h : Atom g s) {i : ι} (hi : i ∈ s) : Free g (s.erase i) := by
  intro t ht ne z
  have eq := h.least t (ht.trans (erase_subset _ _)) ne z
  exact notMem_erase i s (ht (eq.symm ▸ hi))

theorem Atom.length (h : Atom g s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a) : (s.card : ℤ) ≤ a+b := by
  obtain ⟨i,hi⟩ := h.nonempty
  have eq := sum_erase_add s g hi
  rw [h.zero] at eq
  have free := h.erase_free hi
  have c := card_erase_add_one hi
  have d := lim i hi
  by_cases nonneg : 0 ≤ g i
  · have le := free.length (a := a+1) (by omega) hb
      (fun j hj => by have v := lim j (mem_erase.mp hj).2; omega) (by omega) (by omega)
    omega
  · have le := free.length (b := b+1) ha (by omega)
      (fun j hj => by have v := lim j (mem_erase.mp hj).2; omega) (by omega) (by omega)
    omega

theorem Atom.shorter (h : Atom g s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lim : ∀ i ∈ s, -b ≤ g i ∧ g i ≤ a)
    (inner : ∃ i ∈ s, -b < g i ∧ g i < a) : (s.card : ℤ) ≤ a+b-1 := by
  obtain ⟨i,hi,d⟩ := inner
  have eq := sum_erase_add s g hi
  rw [h.zero] at eq
  have le := (h.erase_free hi).length ha hb
    (fun j hj => lim j (mem_erase.mp hj).2) (by omega) (by omega)
  have c := card_erase_add_one hi
  omega

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G : Type*} [AddCommGroup G] {s t : Finset ι} {v : ι → G} {i j : ι}

def fuse (v : ι → G) (i j r : ι) := v r + if r = i then v j else 0

theorem sum_fuse (v : ι → G) (i j : ι) (t : Finset ι) :
    (∑ r ∈ t, fuse v i j r) = (∑ r ∈ t, v r) + if i ∈ t then v j else 0 := by
  simp [fuse,sum_add_distrib]

theorem Atom.contract (a : Atom v s) (hi : i ∈ s) (hj : j ∈ s) (d : i ≠ j) :
    Atom (fuse v i j) (s.erase j) := by
  have m := mem_erase.mpr ⟨d,hi⟩
  refine ⟨⟨i,m⟩,?_,?_⟩
  · rw [sum_fuse,ite_eq_left m,sum_erase_add _ _ hj,a.zero]
  intro t sub ne z
  have n : j ∉ t := fun k => notMem_erase j s (sub k)
  have le := sub.trans (erase_subset _ _)
  rw [sum_fuse] at z
  by_cases it : i ∈ t
  · rw [ite_eq_left it] at z
    have full := a.least (insert j t) (insert_subset hj le) (insert_nonempty _ _)
      (by rw [sum_insert n,add_comm,z])
    exact (erase_insert n).symm.trans (congrArg (fun u : Finset ι => u.erase j) full)
  · rw [ite_eq_right it,add_zero] at z
    have eq := a.least _ le ne z
    exact (n (eq.symm ▸ hj)).elim

variable {g : ι → ℤ}

def up (s : Finset ι) (g : ι → ℤ) := s.filter fun i => 0 < g i

def down (s : Finset ι) (g : ι → ℤ) := s.filter fun i => g i < 0

def weight (s : Finset ι) (g : ι → ℤ) := ∑ i ∈ up s g, g i

theorem up_neg (s : Finset ι) (g : ι → ℤ) :
    up s (fun i => -g i) = down s g := by simp [up,down]

theorem down_neg (s : Finset ι) (g : ι → ℤ) :
    down s (fun i => -g i) = up s g := by simp [up,down]

theorem Atom.neg (a : Atom g s) : Atom (fun i => -g i) s := by
  refine ⟨a.nonempty,by rw [sum_neg_distrib,a.zero,neg_zero],?_⟩
  intro t h ne z
  rw [sum_neg_distrib,neg_eq_zero] at z
  exact a.least t h ne z

theorem Atom.weight_neg (a : Atom g s) :
    weight s (fun i => -g i) = weight s g := by
  have split : (∑ i ∈ up s g, g i) + (∑ i ∈ down s g, g i) = 0 := by
    rw [up,down,sum_filter,sum_filter,← sum_add_distrib]
    refine Eq.trans ?_ a.zero
    apply sum_congr rfl
    intro i _
    split_ifs <;> omega
  rw [weight,up_neg,sum_neg_distrib,weight]
  omega

theorem Atom.single (a : Atom g s) (hi : i ∈ s) (z : g i = 0) : s = {i} :=
  (a.least {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
    (by rw [sum_singleton,z])).symm

theorem Atom.pair (a : Atom g s) (hi : i ∈ s) (hj : j ∈ s) (d : i ≠ j)
    (z : g i+g j = 0) : s = {i,j} :=
  (a.least {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (insert_nonempty i _)
    (by rw [sum_insert (notMem_singleton.mpr d),sum_singleton,z])).symm

theorem Atom.both (a : Atom g s) (nonzero : ∀ i ∈ s, g i ≠ 0) :
    (up s g).Nonempty ∧ (down s g).Nonempty := by
  obtain ⟨i,hi⟩ := a.nonempty
  have pos : ∀ f : ι → ℤ, Atom f s → (∀ j ∈ s, f j ≠ 0) → (up s f).Nonempty := by
    intro f b nz
    by_contra bad
    have neg : ∀ j ∈ s, 0 < -f j := by
      intro j hj
      have w := nz j hj
      have n : ¬0 < f j := fun p => bad ⟨j,mem_filter.mpr ⟨hj,p⟩⟩
      omega
    have h := sum_pos' (fun j hj => (neg j hj).le) ⟨i,hi,neg i hi⟩
    rw [sum_neg_distrib,b.zero,neg_zero] at h
    exact lt_irrefl _ h
  refine ⟨pos _ a nonzero,?_⟩
  rw [← up_neg]
  exact pos _ a.neg fun j hj => neg_ne_zero.mpr (nonzero j hj)

theorem division (nz : ∀ i ∈ s, g i ≠ 0) :
    (up s g).card+(down s g).card = s.card := by
  have e : down s g = s.filter fun i => ¬0 < g i := by
    apply filter_congr
    intro i hi
    have d := nz i hi
    omega
  rw [e,up,card_filter_add_card_filter_not]

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {g : ι → ℤ} {i j : ι}

def MassBound (s : Finset ι) (g : ι → ℤ) :=
  ((up s g).card : ℤ) * (down s g).card ≤ weight s g

theorem Atom.mass_flip (a : Atom g s) :
    MassBound s (fun i => -g i) ↔ MassBound s g := by
  rw [MassBound,MassBound,up_neg,down_neg,a.weight_neg,mul_comm]

theorem fuse_up (hi : i ∈ up s g) (hj : j ∈ down s g) (pos : 0 < g i+g j) :
    up (s.erase j) (fuse g i j) = up s g := by
  obtain ⟨ui,pi⟩ := mem_filter.mp hi
  obtain ⟨uj,pj⟩ := mem_filter.mp hj
  have d : i ≠ j := by rintro rfl; omega
  ext r
  simp only [up,mem_filter,mem_erase]
  by_cases equal : r = i
  · subst r
    simp [ui,d,fuse,pos,pi]
  · by_cases jr : r = j
    · subst r
      simp [show ¬0 < g j by omega]
    · simp [fuse,equal,jr]

theorem fuse_down (hi : i ∈ up s g) (pos : 0 < g i+g j) :
    down (s.erase j) (fuse g i j) = (down s g).erase j := by
  obtain ⟨_,pi⟩ := mem_filter.mp hi
  ext r
  simp only [down,mem_filter,mem_erase]
  by_cases equal : r = i
  · subst r
    simp [fuse,show ¬g i < 0 by omega,show ¬g i+g j < 0 by omega]
  · simp [fuse,equal,and_assoc]

theorem fuse_weight (hi : i ∈ up s g) (hj : j ∈ down s g) (pos : 0 < g i+g j) :
    weight (s.erase j) (fuse g i j) = weight s g+g j := by
  rw [weight,fuse_up hi hj pos,sum_fuse,ite_eq_left hi,weight]

theorem Atom.mass_drop (a : Atom g s) (hi : i ∈ up s g) (hj : j ∈ down s g)
    (pos : 0 < g i+g j) (lowest : ∀ r ∈ down s g, g j ≤ g r)
    (induct : ∀ t : Finset ι, t.card < s.card → ∀ v : ι → ℤ, Atom v t → MassBound t v) :
    MassBound s g := by
  obtain ⟨ui,pi⟩ := mem_filter.mp hi
  obtain ⟨uj,pj⟩ := mem_filter.mp hj
  have d : i ≠ j := by rintro rfl; omega
  have prev := induct _ (card_erase_lt_of_mem uj) _ (a.contract ui uj d)
  rw [MassBound,fuse_weight hi hj pos,fuse_up hi hj pos,fuse_down hi pos] at prev
  have count := card_erase_add_one hj
  have n : (((down s g).erase j).card : ℤ)+1 = ((down s g).card : ℤ) := by omega
  unfold MassBound
  by_cases once : (down s g).card = 1
  · rw [once,Nat.cast_one,mul_one,weight]
    have le : (∑ _r ∈ up s g, (1:ℤ)) ≤ ∑ r ∈ up s g, g r := by
      apply sum_le_sum
      intro r hr
      exact (mem_filter.mp hr).2
    simpa using le
  · have bound : weight s g ≤ ((down s g).card : ℤ)*(-g j) := by
      rw [← a.weight_neg,weight,up_neg]
      calc
        _ ≤ ∑ _r ∈ down s g, -g j :=
          sum_le_sum fun r hr => neg_le_neg (lowest r hr)
        _ = _ := by simp
    have nz : 0 < (((down s g).erase j).card : ℤ) := by omega
    have cap : ((up s g).card : ℤ) ≤ -g j := by
      rw [← n] at bound
      apply le_of_mul_le_mul_right _ nz
      nlinarith only [prev,bound]
    rw [← n,mul_add,mul_one]
    omega

theorem Atom.mass (a : Atom g s) : MassBound s g := by
  induction eqN : s.card using Nat.strong_induction_on generalizing s g with
  | ind n ih =>
    by_cases nz : ∀ i ∈ s, g i ≠ 0
    · obtain ⟨lo,hi⟩ := a.both nz
      obtain ⟨i,ui,hp⟩ := exists_max_image _ g lo
      obtain ⟨j,dj,hn⟩ := exists_min_image _ g hi
      have recStep : ∀ t : Finset ι, t.card < s.card → ∀ v : ι → ℤ, Atom v t → MassBound t v :=
        fun t smaller _ m => ih _ (smaller.trans_eq eqN) m rfl
      rcases lt_trichotomy (g i+g j) 0 with neg|e|pos
      · apply a.mass_flip.mp
        exact a.neg.mass_drop (i := j) (j := i) (by rw [up_neg]; exact dj)
          (by rw [down_neg]; exact ui) (by omega)
          (by rw [down_neg]; exact fun r hr => neg_le_neg (hp r hr)) recStep
      · obtain ⟨u,p⟩ := mem_filter.mp ui
        obtain ⟨v,q⟩ := mem_filter.mp dj
        have d : i ≠ j := by rintro rfl; omega
        have full := a.pair u v d e
        rw [full,MassBound,weight]
        simp [up,down,filter_insert,filter_singleton,p,q,show ¬g i < 0 by omega,show ¬0 < g j by omega]
        omega
      · exact a.mass_drop ui dj pos hn recStep
    · push Not at nz
      obtain ⟨i,hi,z⟩ := nz
      rw [a.single hi z]
      simp [MassBound,weight,up,down,filter_singleton,z]

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {p : ι → ℤ}
variable {k m n u v t z : ℤ}

theorem Atom.limit_down (a : Atom p s) (nz : ∀ i ∈ s, p i ≠ 0)
    (lim : ∀ i ∈ s, p i ≤ k) : ((down s p).card : ℤ) ≤ k := by
  have pos := card_pos.mpr (a.both nz).1
  have lower := a.mass
  unfold MassBound weight at lower
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (up s p).card by omega)
  calc
    _ ≤ _ := lower
    _ ≤ ∑ _r ∈ up s p, k := sum_le_sum fun i hi => lim i (mem_filter.mp hi).1
    _ = _ := by simp

theorem Atom.length_symmetric (a : Atom p s) (hk : 2 ≤ k)
    (lim : ∀ i ∈ s, -k ≤ p i ∧ p i ≤ k) : (s.card : ℤ) ≤ 2*k-1 := by
  by_cases inside : ∃ i ∈ s, -k < p i ∧ p i < k
  · have e := a.shorter (by omega : 1 ≤ k) (by omega : 1 ≤ k) lim inside
    omega
  · have nz : ∀ i ∈ s, p i ≠ 0 := by
      intro i hi e
      exact inside ⟨i,hi,by omega,by omega⟩
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := a.both nz
    obtain ⟨u,hp⟩ := mem_filter.mp hi
    obtain ⟨v,hn⟩ := mem_filter.mp hj
    have upBound := lim i u
    have downBound := lim j v
    push Not at inside
    have d : i ≠ j := by rintro rfl; omega
    have o := inside i u (by omega)
    have q : p j = -k := by
      by_contra bad
      have r := inside j v (by omega)
      omega
    rw [a.pair u v d (by omega),card_insert_of_notMem (notMem_singleton.mpr d),card_singleton]
    omega

theorem Atom.rectangle (a : Atom p s) (nz : ∀ i ∈ s, p i ≠ 0) (hk : 2 ≤ k)
    (lim : ∀ i ∈ s, -k ≤ p i ∧ p i ≤ k) :
    1 ≤ ((up s p).card : ℤ) ∧ 1 ≤ ((down s p).card : ℤ) ∧
    ((up s p).card : ℤ) ≤ k ∧ ((down s p).card : ℤ) ≤ k ∧
    (((up s p).card : ℤ) ≤ k-1 ∨ ((down s p).card : ℤ) ≤ k-1) := by
  have pos := card_pos.mpr (a.both nz).1
  have neg := card_pos.mpr (a.both nz).2
  have total := division nz
  have small := a.length_symmetric hk lim
  have right := a.limit_down nz fun i hi => (lim i hi).2
  have left := a.neg.limit_down (k := k) (fun i hi => neg_ne_zero.mpr (nz i hi))
    fun i hi => by have b := lim i hi; omega
  rw [down_neg] at left
  omega

def charge (u v t m n : ℤ) := m*u+n*v-t*(m*n)

def Corners (k u v t z : ℤ) :=
  charge u v t 1 1 ≤ z ∧ charge u v t k 1 ≤ z ∧ charge u v t 1 k ≤ z ∧
  charge u v t (k-1) k ≤ z ∧ charge u v t k (k-1) ≤ z

theorem line_first {a b : ℤ} (lo : a ≤ m) (hi : m ≤ b)
    (l : charge u v t a n ≤ z) (r : charge u v t b n ≤ z) : charge u v t m n ≤ z := by
  unfold charge at *
  rcases le_total (u-t*n) 0 with neg|pos
  · nlinarith only [l,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) neg]
  · nlinarith only [r,mul_nonneg (sub_nonneg.mpr hi) pos]

theorem line_last {a b : ℤ} (lo : a ≤ n) (hi : n ≤ b)
    (l : charge u v t m a ≤ z) (r : charge u v t m b ≤ z) : charge u v t m n ≤ z := by
  unfold charge at *
  rcases le_total (v-t*m) 0 with neg|pos
  · nlinarith only [l,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) neg]
  · nlinarith only [r,mul_nonneg (sub_nonneg.mpr hi) pos]

theorem Corners.upper (bound : Corners k u v t z) (a : 1 ≤ m) (b : 1 ≤ n)
    (c : m ≤ k) (d : n ≤ k) (hole : m ≤ k-1 ∨ n ≤ k-1) :
    charge u v t m n ≤ z := by
  obtain ⟨e,f,g,h,j⟩ := bound
  rcases hole with l|r
  · exact line_last b d (line_first a c e f) (line_first a l g h)
  · exact line_first a c (line_last b d e g) (line_last b r f j)

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {s t : Finset ι} {v : ι → H} {p : ι → G} {g : ι → ℤ}

theorem lift_quantity (a : Atom v s) (h : t ⊆ s) (ne : t.Nonempty)
    (coord : ∀ u ⊆ s, ((∑ i ∈ u, v i) = 0 ↔
      (∑ i ∈ u, p i) = 0 ∧ (∑ i ∈ u, g i) = 0))
    (arrows : ∀ i ∈ t, p i = 0 ∧ g i = -1) :
    ∃ u ⊆ s \ t, Atom p u ∧ (t.card : ℤ) ≤ ∑ i ∈ u, g i := by
  obtain ⟨zp,zg⟩ := (coord s Subset.rfl).mp a.zero
  have vanish : ∀ w ⊆ t, (∑ i ∈ w, p i) = 0 ∧ (∑ i ∈ w, g i) = -(w.card : ℤ) := by
    intro w sub
    refine ⟨sum_eq_zero fun i hi => (arrows i (sub hi)).1,?_⟩
    rw [sum_congr rfl (g := fun _ => (-1 : ℤ)) (fun i hi => (arrows i (sub hi)).2)]
    simp
  obtain ⟨pt,gt⟩ := vanish t Subset.rfl
  have rest := sum_sdiff (f := g) h
  have size := card_pos.mpr ne
  obtain ⟨u,sub,m,good⟩ := profitable (g := g) (remove_zero h zp pt) (by omega)
  refine ⟨u,sub,m,?_⟩
  by_contra! bad
  obtain ⟨w,_,wt,n⟩ := exists_subsuperset_card_eq (empty_subset t)
    (Nat.zero_le (∑ i ∈ u, g i).toNat) (by omega)
  have dis : Disjoint u w :=
    disjoint_left.mpr fun i hi wi => (mem_sdiff.mp (sub hi)).2 (wt wi)
  have us : u ∪ w ⊆ s := union_subset (sub.trans sdiff_subset) (wt.trans h)
  obtain ⟨pw,gw⟩ := vanish w wt
  have full : u ∪ w = s := by
    apply a.least _ us (m.nonempty.mono subset_union_left)
    apply (coord _ us).mpr
    rw [sum_union dis,sum_union dis,m.zero,pw,gw]
    exact ⟨zero_add _,by omega⟩
  have back : t ⊆ w := by
    intro i hi
    have iu : i ∈ u ∪ w := full.symm ▸ h hi
    exact (mem_union.mp iu).resolve_left fun e => (mem_sdiff.mp (sub e)).2 hi
  have le := card_le_card back
  omega

theorem fill_interval {b x : ℤ} (z : ∑ i ∈ s, p i = 0)
    (steps : ∀ u ⊆ s, Atom p u → (∑ i ∈ u, g i) ≤ b+1)
    (left : 0 ≤ x) (right : x ≤ (∑ i ∈ s, g i) + b) :
    ∃ u ⊆ s, (∑ i ∈ u, p i) = 0 ∧ (∑ i ∈ u, g i) ≤ x ∧ x ≤ (∑ i ∈ u, g i)+b := by
  let F := s.powerset.filter fun u => (∑ i ∈ u, p i) = 0 ∧ x ≤ (∑ i ∈ u, g i)+b
  have mem : ∀ u, u ∈ F ↔ u ⊆ s ∧ (∑ i ∈ u, p i) = 0 ∧ x ≤ (∑ i ∈ u, g i)+b := by
    intro u
    simp only [F,mem_filter,mem_powerset]
  obtain ⟨u,hu,small⟩ := exists_min_image F Finset.card
    ⟨s,(mem s).mpr ⟨Subset.rfl,z,right⟩⟩
  obtain ⟨h,zu,hg⟩ := (mem u).mp hu
  refine ⟨u,h,zu,?_,hg⟩
  by_contra! high
  obtain ⟨v,hv,a,_⟩ := profitable zu (left.trans_lt high)
  have step := steps v (hv.trans h) a
  have add := sum_sdiff (f := g) hv
  exact (smaller hv a.nonempty).not_ge (small _ ((mem (u \ v)).mpr
    ⟨sdiff_subset.trans h,remove_zero hv zu a.zero,by omega⟩))

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

variable {ι X G : Type*} [AddCommGroup G] {s t : Finset ι}

theorem change_sum {x y : ι → X} (h : t ⊆ s) (cost : ι → X → G) :
    (∑ i ∈ s, cost i (t.piecewise y x i)) =
    (∑ i ∈ s, cost i (x i)) + ∑ i ∈ t, (cost i (y i)-cost i (x i)) := by
  have e : (fun i => cost i (t.piecewise y x i)) =
      t.piecewise (fun i => cost i (y i)) (fun i => cost i (x i)) := by
    funext i
    by_cases mem : i ∈ t <;> simp [piecewise,mem]
  change ∑ i ∈ s, (fun i => cost i (t.piecewise y x i)) i = _
  rw [e,sum_piecewise,inter_eq_right.mpr h,sum_sub_distrib,
    ← sum_sdiff (f := fun i => cost i (x i)) h]
  abel

theorem interpolate (x y : ι → X) (preservedTotal : ι → X → G) (gain : ι → X → ℤ)
    {b q : ℤ} (same : (∑ i ∈ s, preservedTotal i (x i)) = ∑ i ∈ s, preservedTotal i (y i))
    (low : (∑ i ∈ s, gain i (x i)) ≤ q) (high : q ≤ (∑ i ∈ s, gain i (y i))+b)
    (step : ∀ u ⊆ s, Atom (fun i => preservedTotal i (y i)-preservedTotal i (x i)) u →
      (∑ i ∈ u, (gain i (y i)-gain i (x i))) ≤ b+1) :
    ∃ z : ι → X, (∀ i, z i = x i ∨ z i = y i) ∧
      (∑ i ∈ s, preservedTotal i (z i)) = (∑ i ∈ s, preservedTotal i (x i)) ∧
      ∃ k : ℤ, 0 ≤ k ∧ k ≤ b ∧ (∑ i ∈ s, gain i (z i))+k = q := by
  obtain ⟨u,sub,zu,lo,hi⟩ := fill_interval (s := s)
    (x := q-∑ i ∈ s, gain i (x i)) (by rw [sum_sub_distrib,same,sub_self]) step
    (by omega) (by rw [sum_sub_distrib]; omega)
  refine ⟨u.piecewise y x,?_,?_,?_⟩
  · intro i
    by_cases mem : i ∈ u <;> simp [piecewise,mem]
  · rw [change_sum sub,zu,add_zero]
  · rw [change_sum sub]
    exact ⟨q-((∑ i ∈ s, gain i (x i)) + ∑ i ∈ u, (gain i (y i)-gain i (x i))),
      by omega,by omega,by omega⟩

theorem scalar_step {p g : ι → ℤ} {a b c : ℤ} (m : Atom p s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 0 ≤ c) (ext : ∀ i ∈ s, -b ≤ p i ∧ p i ≤ a) (one : ∀ i ∈ s, g i ≤ c) :
    (∑ i ∈ s, g i) ≤ (a+b)*c := by
  calc
    _ ≤ ∑ _i ∈ s, c := sum_le_sum one
    _ = (s.card : ℤ)*c := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (m.length ha hb ext) hc

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {p g : ι → ℤ}
variable {k u v a b c z x : ℤ}

def Step (k u v a b c p g : ℤ) :=
  -k ≤ p ∧ p ≤ k ∧
  (0 < p → g ≤ u-a*p) ∧ (p < 0 → g ≤ v+b*p) ∧ (p = 0 → g ≤ c)

def Guard (k u v a b c z : ℤ) := c ≤ z ∧ Corners k u v (a+b) z

theorem Atom.cost (h : Atom p s) (nz : ∀ i ∈ s, p i ≠ 0)
    (terms : ∀ i ∈ s, Step k u v a b c (p i) (g i)) :
    (∑ i ∈ s, g i) ≤ (up s p).card*u+(down s p).card*v-(a+b)*weight s p := by
  have split : (∑ i ∈ s, g i) = (∑ i ∈ up s p, g i)+(∑ i ∈ down s p, g i) := by
    rw [up,down,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have n := nz i hi
    split_ifs <;> omega
  have upper : (∑ i ∈ up s p, g i) ≤ ∑ i ∈ up s p, (u-a*p i) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨i0,pos⟩ := mem_filter.mp hi
    exact (terms i i0).2.2.1 pos
  have lower : (∑ i ∈ down s p, g i) ≤ ∑ i ∈ down s p, (v+b*p i) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨i0,neg⟩ := mem_filter.mp hi
    exact (terms i i0).2.2.2.1 neg
  have opposite := h.weight_neg
  rw [weight,up_neg,sum_neg_distrib] at opposite
  rw [split]
  refine (add_le_add upper lower).trans_eq ?_
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,neg_eq_iff_eq_neg.mp opposite,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold weight
  ring

theorem Atom.price (h : Atom p s) (hk : 2 ≤ k) (tax : 0 ≤ a+b)
    (terms : ∀ i ∈ s, Step k u v a b c (p i) (g i))
    (bound : Guard k u v a b c z) : (∑ i ∈ s, g i) ≤ z := by
  by_cases nz : ∀ i ∈ s, p i ≠ 0
  · obtain ⟨r,w,y,l,hole⟩ := h.rectangle nz hk
      fun i hi => ⟨(terms i hi).1,(terms i hi).2.1⟩
    have factor := mul_le_mul_of_nonneg_left
      (show ((up s p).card : ℤ)*(down s p).card ≤ weight s p from h.mass) tax
    exact (h.cost nz terms).trans ((sub_le_sub_left factor _).trans (bound.2.upper r w y l hole))
  · push Not at nz
    obtain ⟨i,hi,zero⟩ := nz
    rw [h.single hi zero,sum_singleton]
    exact ((terms i hi).2.2.2.2 zero).trans bound.1

theorem guarded_fill (hk : 2 ≤ k) (tax : 0 ≤ a+b)
    (terms : ∀ i ∈ s, Step k u v a b c (p i) (g i))
    (bound : Guard k u v a b c (z+1)) (zero : ∑ i ∈ s, p i = 0)
    (left : 0 ≤ x) (right : x ≤ (∑ i ∈ s, g i)+z) :
    ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z :=
  fill_interval zero (fun _ sub h => h.price hk tax (fun i hi => terms i (sub hi)) bound)
    left right

def Enough (k u v a b c z : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (p g : ι → ℤ),
    (∀ i ∈ s, Step k u v a b c (p i) (g i)) →
    (∑ i ∈ s, p i) = 0 → ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
    ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z

theorem Enough.necessary (e : Enough k u v a b c z) (pos : 0 ≤ z)
    {ι : Type} {s : Finset ι} {p g : ι → ℤ} (h : Atom p s)
    (terms : ∀ i ∈ s, Step k u v a b c (p i) (g i)) :
    (∑ i ∈ s, g i) ≤ z+1 := by
  by_contra! big
  obtain ⟨t,sub,zero,low,high⟩ := e ι s p g terms h.zero (z+1) (by omega) (by omega)
  rcases t.eq_empty_or_nonempty with empty|ne
  · rw [empty,sum_empty] at high
    omega
  · rw [h.least _ sub ne zero] at low
    omega

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {k m n u v a b c z : ℤ}

def signs (u v i : ℤ) := if 0 ≤ i then u else v

theorem signs_sum (t : Finset ℤ) (u v : ℤ) :
    (∑ i ∈ t, signs u v i) =
      ((t.filter fun i => 0 ≤ i).card : ℤ)*u+((t.filter fun i => ¬0 ≤ i).card : ℤ)*v := by
  unfold signs
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]

theorem halves (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((((Ico (-n) m).filter fun i => 0 ≤ i).card : ℤ) = m) ∧
    ((((Ico (-n) m).filter fun i => ¬0 ≤ i).card : ℤ) = n) := by
  have l : ((Ico (-n) m).filter fun i => 0 ≤ i) = Ico 0 m := by
    ext i
    simp only [mem_filter,mem_Ico]
    omega
  have r : ((Ico (-n) m).filter fun i => ¬0 ≤ i) = Ico (-n) 0 := by
    ext i
    simp only [mem_filter,mem_Ico]
    omega
  rw [l,r,Int.card_Ico,Int.card_Ico]
  omega

theorem sides (hm : 1 ≤ m) (hn : 1 ≤ n) (u v : ℤ) :
    (∑ i ∈ Ico (-n) m, signs u v i) = m*u+n*v := by
  obtain ⟨l,r⟩ := halves hm hn
  rw [signs_sum,l,r]

theorem two_signs (hm : 1 ≤ m) (hn : 1 ≤ n) (cop : IsCoprime m n) :
    Atom (signs n (-m)) (Ico (-n) m) := by
  refine ⟨⟨0,mem_Ico.mpr ⟨by omega,by omega⟩⟩,by rw [sides hm hn]; ring,?_⟩
  intro t sub ne zero
  let x := ((t.filter fun i => 0 ≤ i).card : ℤ)
  let y := ((t.filter fun i => ¬0 ≤ i).card : ℤ)
  rw [signs_sum] at zero
  change x*n+y*(-m) = 0 at zero
  have cross : n*x=m*y := by nlinarith only [zero]
  have count := card_filter_add_card_filter_not (s := t) (fun i => 0 ≤ i)
  have total : x+y = t.card := by unfold x y; omega
  have pos := card_pos.mpr ne
  have px : 0 < x := by
    by_contra! bad
    have e : x = 0 := le_antisymm bad (by unfold x; omega)
    rw [e,mul_zero] at cross
    have zeroY := Int.eq_of_mul_eq_mul_left (show m ≠ 0 by omega)
      (cross.symm.trans (mul_zero m).symm)
    omega
  have py : 0 < y := by
    by_contra! bad
    have e : y = 0 := le_antisymm bad (by unfold y; omega)
    rw [e,mul_zero] at cross
    have zeroX := Int.eq_of_mul_eq_mul_left (show n ≠ 0 by omega)
      (cross.trans (mul_zero n).symm)
    omega
  have xl := Int.le_of_dvd px (cop.dvd_of_dvd_mul_left ⟨y,cross⟩)
  have yl := Int.le_of_dvd py (cop.symm.dvd_of_dvd_mul_left ⟨x,cross.symm⟩)
  apply eq_of_subset_of_card_le sub
  rw [Int.card_Ico]
  omega

theorem Enough.corner (e : Enough k u v a b c z) (hz : 0 ≤ z)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (ml : m ≤ k) (nl : n ≤ k) (cop : IsCoprime m n) :
    charge u v (a+b) m n ≤ z+1 := by
  have h := e.necessary (g := signs (u-a*n) (v-b*m)) hz (two_signs hm hn cop) (by
    intro i _
    unfold Step signs
    split_ifs
    · omega
    · rw [mul_neg,mul_neg]; omega)
  rw [sides hm hn] at h
  unfold charge
  nlinarith only [h]

theorem Enough.guard (e : Enough k u v a b c z) (hk : 2 ≤ k) (hz : 0 ≤ z) :
    Guard k u v a b c (z+1) := by
  have one : Atom (fun _ : ℕ => (0:ℤ)) {0} := by
    refine ⟨singleton_nonempty _,sum_const_zero,?_⟩
    intro t sub ne _
    apply eq_of_subset_of_card_le sub
    rw [card_singleton]
    exact card_pos.mpr ne
  have cost := e.necessary (g := fun _ => c) hz one (fun _ _ => by unfold Step; omega)
  rw [sum_singleton] at cost
  refine ⟨cost,?_⟩
  unfold Corners
  refine ⟨e.corner hz ?_ ?_ ?_ ?_ ⟨1,0,by ring⟩,
    e.corner hz ?_ ?_ ?_ ?_ ⟨0,1,by ring⟩,
    e.corner hz ?_ ?_ ?_ ?_ ⟨1,0,by ring⟩,
    e.corner hz ?_ ?_ ?_ ?_ ⟨-1,1,by ring⟩,
    e.corner hz ?_ ?_ ?_ ?_ ⟨1,-1,by ring⟩⟩ <;> omega

theorem sharp_price (hk : 2 ≤ k) (hz : 0 ≤ z) (tax : 0 ≤ a+b) :
    Enough k u v a b c z ↔ Guard k u v a b c (z+1) := by
  refine ⟨fun e => e.guard hk hz,?_⟩
  intro bound ι s p g terms zero _ left right
  exact guarded_fill hk tax terms bound zero left right

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {h k z : ℤ}

def diameter (h k : ℤ) := (2*k-1)*h-k*(k-1)

def Fits (h : ℤ) (x : ℤ × ℤ) := 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1+x.2 ≤ h

def Adjacent (k : ℤ) (x y : ℤ × ℤ) := -k ≤ y.1-x.1 ∧ y.1-x.1 ≤ k

theorem Fits.price {x y : ℤ × ℤ} (f : Fits h x) (r : Fits h y) (d : Adjacent k x y) :
    Step k h h 1 0 h (y.1-x.1) (y.2-x.2) := by
  unfold Fits at f r
  unfold Adjacent at d
  unfold Step
  rw [one_mul,zero_mul]
  omega

theorem simplex_guard (hk : 2 ≤ k) (kh : k ≤ h) :
    Guard k h h 1 0 h (diameter h k) := by
  have left := mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ h-k by omega)
  have right := mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ h-k by omega)
  have pos := mul_nonneg (show 0 ≤ k-1 by omega) (show 0 ≤ h by omega)
  unfold Guard Corners charge diameter
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem Guard.raise {u v a b c x y : ℤ} (bnd : Guard k u v a b c x) (le : x ≤ y) :
    Guard k u v a b c y := by
  unfold Guard Corners at *
  omega

theorem simplex_fill (hk : 2 ≤ k) (kh : k ≤ h) (width : diameter h k ≤ z+1)
    (x y : ι → ℤ × ℤ) (tables : ∀ i ∈ s, Fits h (x i) ∧ Fits h (y i) ∧ Adjacent k (x i) (y i))
    (balanced : (∑ i ∈ s, (x i).1) = ∑ i ∈ s, (y i).1)
    {q : ℤ} (lo : (∑ i ∈ s, (x i).2) ≤ q) (hi : q ≤ (∑ i ∈ s, (y i).2)+z) :
    ∃ r : ι → ℤ × ℤ, (∀ i, r i = x i ∨ r i = y i) ∧
      (∑ i ∈ s, (r i).1) = (∑ i ∈ s, (x i).1) ∧
      ∃ b : ℤ, 0 ≤ b ∧ b ≤ z ∧ (∑ i ∈ s, (r i).2)+b = q := by
  apply interpolate x y (fun _ r => r.1) (fun _ r => r.2) balanced lo hi
  intro t sub atom
  refine atom.price hk (by decide : (0:ℤ) ≤ 1+0) ?_ ((simplex_guard hk kh).raise width)
  intro i mem
  obtain ⟨f,g,d⟩ := tables i (sub mem)
  exact f.price g d

def before (d : ℤ) : ℤ × ℤ := (max (-d) 0,0)
def after (h d : ℤ) : ℤ × ℤ := (max d 0,h-max d 0)

theorem extremal_row {p : ℤ} (d : -k ≤ p ∧ p ≤ k) (kh : k ≤ h) :
    Fits h (before p) ∧ Fits h (after h p) ∧ Adjacent k (before p) (after h p) ∧
    (after h p).1-(before p).1 = p ∧ (after h p).2-(before p).2 = h-max p 0 := by
  simp only [Fits,Adjacent,before,after]
  omega

def FullInterval (h k z : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (x y : ι → ℤ × ℤ),
    (∀ i ∈ s, Fits h (x i) ∧ Fits h (y i) ∧ Adjacent k (x i) (y i)) →
    (∑ i ∈ s, (x i).1) = (∑ i ∈ s, (y i).1) →
    ∀ q : ℤ, (∑ i ∈ s, (x i).2) ≤ q → q ≤ (∑ i ∈ s, (y i).2)+z →
    ∃ r : ι → ℤ × ℤ, (∀ i, r i = x i ∨ r i = y i) ∧
      (∑ i ∈ s, (r i).1) = (∑ i ∈ s, (x i).1) ∧
      ∃ b : ℤ, 0 ≤ b ∧ b ≤ z ∧ (∑ i ∈ s, (r i).2)+b = q

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {h k z : ℤ}

theorem choices {ι X : Type*} {x y r : ι → X} (s : Finset ι)
    (pick : ∀ i, r i = x i ∨ r i = y i) :
    ∃ t ⊆ s, ∀ i ∈ s, r i = t.piecewise y x i := by
  refine ⟨s.filter (fun i => r i = y i),filter_subset _ _,?_⟩
  intro i hi
  by_cases e : r i = y i
  · rw [piecewise,ite_eq_left (mem_filter.mpr ⟨hi,e⟩),e]
  · have no : i ∉ s.filter (fun j => r j = y j) := fun ht => e (mem_filter.mp ht).2
    rw [piecewise,ite_eq_right no]
    exact (pick i).resolve_right e

theorem FullInterval.test (f : FullInterval h k z) (kh : k ≤ h) (hz : 0 ≤ z)
    {ι : Type} {s : Finset ι} {p : ι → ℤ} (a : Atom p s)
    (lim : ∀ i ∈ s, -k ≤ p i ∧ p i ≤ k) :
    (∑ i ∈ s, (h-max (p i) 0)) ≤ z+1 := by
  let x := fun i => before (p i)
  let y := fun i => after h (p i)
  have terms : ∀ i ∈ s, Fits h (x i) ∧ Fits h (y i) ∧ Adjacent k (x i) (y i) := by
    intro i hi
    obtain ⟨l,r,u,_⟩ := extremal_row (lim i hi) kh
    exact ⟨l,r,u⟩
  have diff : ∀ i ∈ s, (y i).1-(x i).1 = p i :=
    fun i hi => (extremal_row (lim i hi) kh).2.2.2.1
  have eq : (∑ i ∈ s, (x i).1) = ∑ i ∈ s, (y i).1 := by
    have e := sum_congr (s₁ := s) rfl diff
    rw [sum_sub_distrib,a.zero] at e
    omega
  have low : (∑ i ∈ s, (x i).2) = 0 := by simp [x,before]
  by_contra! far
  have high : z+1 ≤ (∑ i ∈ s, (y i).2)+z := by
    change z+1 ≤ (∑ i ∈ s, (h-max (p i) 0))+z
    omega
  obtain ⟨r,pick,bal,b,blo,bhi,cost⟩ := f ι s x y terms eq (z+1) (by omega) high
  obtain ⟨t,sub,ht⟩ := choices s pick
  have coord := sum_congr (s₁ := s) rfl fun i hi => congrArg Prod.fst (ht i hi)
  have cash := sum_congr (s₁ := s) rfl fun i hi => congrArg Prod.snd (ht i hi)
  have ep := change_sum (x := x) (y := y) sub (fun _ r => r.1)
  have eg := change_sum (x := x) (y := y) sub (fun _ r => r.2)
  have zero : (∑ i ∈ t, p i) = 0 := by
    rw [← sum_congr (s₁ := t) rfl (fun i hi => diff i (sub hi))]
    omega
  rw [← cash] at eg
  rcases t.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty] at eg
    omega
  · rw [a.least t sub ne zero,sum_sub_distrib] at eg
    have greater : z+1 < ∑ i ∈ s, (y i).2 := far
    omega

theorem witness_sum {m n : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : ℤ) :
    (∑ i ∈ Ico (-n) m, (h-max (signs n (-m) i) 0)) = m*(h-n)+n*h := by
  refine Eq.trans ?_ (sides hm hn (h-n) h)
  apply sum_congr rfl
  intro i _
  unfold signs
  split_ifs <;> omega

theorem sharp_simplex (hk : 2 ≤ k) (kh : k ≤ h) (hz : 0 ≤ z) :
    FullInterval h k z ↔ diameter h k ≤ z+1 := by
  constructor
  · intro e
    have bd : 1 ≤ k-1 := by omega
    have pos : 1 ≤ k := by omega
    have atom := two_signs bd pos ⟨-1,1,by ring⟩
    have bound := e.test kh hz atom (by intro i _; unfold signs; split_ifs <;> omega)
    rw [witness_sum bd pos] at bound
    unfold diameter
    nlinarith only [bound]
  · intro bound ι s x y rows same _ lo hi
    exact simplex_fill hk kh bound x y rows same lo hi

theorem square (hh : 2 ≤ h) (hz : 0 ≤ z) :
    FullInterval h h z ↔ h*h ≤ z+1 := by
  rw [sharp_simplex hh le_rfl hz,show diameter h h = h*h by unfold diameter; ring]

theorem capacity_four :
    FullInterval 4 3 13 ∧ ¬ FullInterval 4 3 12 := by
  rw [sharp_simplex (by decide) (by decide) (by decide),
    sharp_simplex (by decide) (by decide) (by decide)]
  decide

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι : Type*} {s : Finset ι} {p g : ι → ℤ} {h z : ℤ}

theorem Atom.unit_price {u v a b c : ℤ} (atom : Atom p s)
    (terms : ∀ i ∈ s, Step 1 u v a b c (p i) (g i))
    (zero : c ≤ z) (two : u+v-(a+b) ≤ z) : (∑ i ∈ s, g i) ≤ z := by
  by_cases nz : ∀ i ∈ s, p i ≠ 0
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := atom.both nz
    obtain ⟨ui,pi⟩ := mem_filter.mp hi
    obtain ⟨uj,pj⟩ := mem_filter.mp hj
    have di := terms i ui
    have dj := terms j uj
    have pos : p i = 1 := by unfold Step at di; omega
    have neg : p j = -1 := by unfold Step at dj; omega
    have gi := di.2.2.1 pi
    have gj := dj.2.2.2.1 pj
    rw [pos,mul_one] at gi
    rw [neg,mul_neg,mul_one] at gj
    have d : i ≠ j := by rintro rfl; omega
    rw [atom.pair ui uj d (by omega),sum_insert (notMem_singleton.mpr d),sum_singleton]
    omega
  · push Not at nz
    obtain ⟨i,hi,e⟩ := nz
    rw [atom.single hi e,sum_singleton]
    exact ((terms i hi).2.2.2.2 e).trans zero

theorem sharp_unit (hh : 1 ≤ h) (hz : 0 ≤ z) : FullInterval h 1 z ↔ 2*h-1 ≤ z+1 := by
  constructor
  · intro e
    have one : (1:ℤ) ≤ 1 := le_rfl
    have atom := two_signs one one ⟨1,0,by ring⟩
    have bound := e.test hh hz atom (by intro i _; unfold signs; split_ifs <;> omega)
    rw [witness_sum one one] at bound
    omega
  · intro bnd α t x y rows same q lo hi
    apply interpolate x y (fun _ r => r.1) (fun _ r => r.2) same lo hi
    intro w sub atom
    refine atom.unit_price (u := h) (v := h) (a := 1) (b := 0) (c := h) ?_ (by omega) (by omega)
    intro i mem
    obtain ⟨f,r,d⟩ := rows i (sub mem)
    exact f.price r d

theorem sharp_constant (hh : 0 ≤ h) (hz : 0 ≤ z) : FullInterval h 0 z ↔ h ≤ z+1 := by
  constructor
  · intro e
    have one : Atom (fun _ : ℕ => (0:ℤ)) {0} := by
      refine ⟨singleton_nonempty _,sum_const_zero,?_⟩
      intro t sub ne _
      apply eq_of_subset_of_card_le sub
      rw [card_singleton]
      exact card_pos.mpr ne
    have bound := e.test hh hz one (by intro i _; omega)
    simpa using bound
  · intro bnd α t x y rows same q lo hi
    apply interpolate x y (fun _ r => r.1) (fun _ r => r.2) same lo hi
    intro w sub atom
    obtain ⟨i,mem⟩ := atom.nonempty
    obtain ⟨f,r,d⟩ := rows i (sub mem)
    unfold Adjacent at d
    unfold Fits at f r
    rw [atom.single mem (by omega),sum_singleton]
    omega

theorem Atom.square_price (atom : Atom p s) (hh : 1 ≤ h)
    (terms : ∀ i ∈ s, Step h h h 1 0 h (p i) (g i)) :
    (∑ i ∈ s, g i) ≤ h*h := by
  by_cases big : 2 ≤ h
  · have bnd := simplex_guard big le_rfl
    rw [show diameter h h = h*h by unfold diameter; ring] at bnd
    exact atom.price big (by decide : (0:ℤ) ≤ 1+0) terms bnd
  · have e : h = 1 := by omega
    subst h
    exact atom.unit_price terms (by decide) (by decide)

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {s : Finset ι} {p : ι → G} {q : ι → H} {B D : Finset (Finset ι)}

theorem sum_pairs (s : Finset ι) (p : ι → G) (q : ι → H) :
    (∑ i ∈ s, (p i,q i)) = (∑ i ∈ s, p i, ∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rfl
  | @insert i t hi ih => rw [sum_insert hi,sum_insert hi,sum_insert hi,ih,Prod.mk_add_mk]

theorem pair_zero (s : Finset ι) (p : ι → G) (q : ι → H) :
    ((∑ i ∈ s, (p i,q i)) = 0 ↔ (∑ i ∈ s, p i) = 0 ∧ (∑ i ∈ s, q i) = 0) := by
  rw [sum_pairs,Prod.ext_iff]
  rfl

structure Packets (p : ι → G) (s : Finset ι) (B : Finset (Finset ι)) : Prop where
  cover : B.biUnion id = s
  separate : (B : Set (Finset ι)).PairwiseDisjoint id
  small : ∀ t ∈ B, Atom p t

theorem Packets.sub (b : Packets p s B) {t : Finset ι} (h : t ∈ B) : t ⊆ s := by
  rw [← b.cover]
  exact subset_biUnion_of_mem id h

theorem packets (z : ∑ i ∈ s, p i = 0) : ∃ B, Packets p s B := by
  induction e : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with empty|⟨i,hi⟩
    · subst s
      exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨t,sub,_,a⟩ := marked z hi
    obtain ⟨B,b⟩ := ih _ ((smaller sub a.nonempty).trans_eq e) (remove_zero sub z a.zero) rfl
    refine ⟨insert t B,?_,?_,?_⟩
    · rw [biUnion_insert,b.cover,id_eq,union_comm,sdiff_union_of_subset sub]
    · intro u hu v hv d
      rcases mem_insert.mp hu with rfl|x <;> rcases mem_insert.mp hv with rfl|y
      · exact (d rfl).elim
      · exact disjoint_of_subset_right (b.sub y) disjoint_sdiff
      · exact disjoint_of_subset_left (b.sub x) sdiff_disjoint
      · exact b.separate x y d
    · intro u hu
      rcases mem_insert.mp hu with rfl|h
      · exact a
      · exact b.small u h

theorem Packets.sum (b : Packets p s B) (q : ι → H) :
    (∑ t ∈ B, ∑ i ∈ t, q i) = ∑ i ∈ s, q i := by
  rw [← b.cover]
  exact (sum_biUnion (f := q) b.separate).symm

theorem Packets.labels (b : Packets p s B) (a : Atom (fun i => (p i,q i)) s) :
    Atom (fun t : Finset ι => ∑ i ∈ t, q i) B := by
  obtain ⟨i,hi⟩ := a.nonempty
  rw [← b.cover] at hi
  obtain ⟨u,hu,_⟩ := mem_biUnion.mp hi
  refine ⟨⟨u,hu⟩,?_,?_⟩
  · rw [b.sum]
    exact ((pair_zero s p q).mp a.zero).2
  intro D sub ne z
  have sep : (D : Set (Finset ι)).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr sub) b.separate
  have small : D.biUnion id ⊆ s := biUnion_subset.mpr fun t ht => b.sub (sub ht)
  obtain ⟨t,ht⟩ := ne
  have hit := (b.small t (sub ht)).nonempty
  have full : D.biUnion id = s := by
    apply a.least _ small (hit.mono (subset_biUnion_of_mem id ht))
    apply (pair_zero _ _ _).mpr
    rw [sum_biUnion sep,sum_biUnion sep]
    exact ⟨sum_eq_zero fun w hw => (b.small w (sub hw)).zero,z⟩
  apply Subset.antisymm sub
  intro w hw
  obtain ⟨j,hj⟩ := (b.small w hw).nonempty
  have mem : j ∈ D.biUnion id := full.symm ▸ b.sub hw hj
  obtain ⟨v,hv,jv⟩ := mem_biUnion.mp mem
  have same : w = v := by
    by_contra d
    exact disjoint_left.mp (b.separate hw (sub hv) d) hj jv
  exact same.symm ▸ hv

theorem Atom.multiply {g : ι → ℤ} {r : ℕ} {w : ℤ}
    (a : Atom (fun i => (p i,q i)) s)
    (labels : ∀ (B : Finset (Finset ι)) (f : Finset ι → H), Atom f B → B.card ≤ r)
    (pos : 0 ≤ w) (bound : ∀ t ⊆ s, Atom p t → (∑ i ∈ t, g i) ≤ w) :
    (∑ i ∈ s, g i) ≤ (r : ℤ)*w := by
  obtain ⟨B,b⟩ := packets ((pair_zero s p q).mp a.zero).1
  have limit := labels _ _ (b.labels a)
  calc
    _ = ∑ t ∈ B, ∑ i ∈ t, g i := (b.sum g).symm
    _ ≤ ∑ _t ∈ B, w := sum_le_sum fun t ht => bound t (b.sub ht) (b.small t ht)
    _ = (B.card : ℤ)*w := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) pos

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι H : Type*} [AddCommGroup H] {s : Finset ι} {q : ι → H}

theorem distinct_sums (h : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, q i) ≠ 0) :
    ∃ R : Finset H, R.card = s.card+1 ∧ ∀ x ∈ R, ∃ t ⊆ s, (∑ i ∈ t, q i) = x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨{0},by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨R,count,realized⟩ := ih fun t ht => h t (ht.trans (subset_insert i s))
    let z := ∑ j ∈ insert i s, q j
    have fresh : z ∉ R := by
      intro mem
      obtain ⟨t,sub,x⟩ := realized z mem
      have non : (insert i s \ t).Nonempty :=
        ⟨i,mem_sdiff.mpr ⟨mem_insert_self _ _,fun w => hi (sub w)⟩⟩
      have diff := sum_sdiff (f := q) (sub.trans (subset_insert i s))
      rw [x] at diff
      exact h _ sdiff_subset non (add_right_cancel (diff.trans (zero_add z).symm))
    refine ⟨insert z R,by rw [card_insert_of_notMem fresh,count,card_insert_of_notMem hi],?_⟩
    intro x hx
    rcases mem_insert.mp hx with e|mem
    · exact ⟨_,Subset.rfl,e.symm⟩
    obtain ⟨t,sub,w⟩ := realized x mem
    exact ⟨t,sub.trans (subset_insert _ _),w⟩

theorem Atom.finite [Fintype H] (a : Atom q s) : s.card ≤ Fintype.card H := by
  obtain ⟨i,hi⟩ := a.nonempty
  have no : ∀ t ⊆ s.erase i, t.Nonempty → (∑ j ∈ t, q j) ≠ 0 := by
    intro t sub ne z
    have full := a.least t (sub.trans (erase_subset _ _)) ne z
    exact notMem_erase i s (sub (full.symm ▸ hi))
  obtain ⟨R,count,_⟩ := distinct_sums no
  rw [card_erase_add_one hi] at count
  exact count ▸ card_le_univ R

def Cap (H : Type) [AddCommGroup H] (d : ℕ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (q : ι → H), Atom q s → s.card ≤ d

def Attained (H : Type) [AddCommGroup H] (d : ℕ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (q : ι → H), Atom q s ∧ s.card = d

theorem cardinal_cap (H : Type) [AddCommGroup H] [Fintype H] : Cap H (Fintype.card H) :=
  fun _ _ _ a => a.finite

theorem cyclic_cap (d : ℕ) [NeZero d] : Cap (ZMod d) d := by
  have h := cardinal_cap (ZMod d)
  rwa [ZMod.card] at h

theorem cyclic_attained (d : ℕ) [NeZero d] : Attained (ZMod d) d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨ℕ,range d,fun _ => 1,⟨⟨0,mem_range.mpr hd⟩,?_,?_⟩,card_range d⟩
  · rw [sum_const,card_range,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff]
  · intro t sub ne z
    rw [sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at z
    apply eq_of_subset_of_card_le sub
    rw [card_range]
    exact Nat.le_of_dvd (card_pos.mpr ne) z

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {R : G → ℤ → Prop} {z w h : ℤ} {d : ℕ}

def Limit (R : G → ℤ → Prop) (w : ℤ) :=
  ∀ (ι : Type) (s : Finset ι) (p : ι → G) (g : ι → ℤ),
    Atom p s → (∀ i ∈ s, R (p i) (g i)) → (∑ i ∈ s, g i) ≤ w

def Realizes (R : G → ℤ → Prop) (w : ℤ) :=
  ∃ (ι : Type) (s : Finset ι) (p : ι → G) (g : ι → ℤ),
    Atom p s ∧ (∀ i ∈ s, R (p i) (g i)) ∧ (∑ i ∈ s, g i) = w

def Fills (R : G → ℤ → Prop) (z : ℤ) :=
  ∀ (ι : Type) (s : Finset ι) (p : ι → G) (g : ι → ℤ),
    (∀ i ∈ s, R (p i) (g i)) → (∑ i ∈ s, p i) = 0 →
    ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
    ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z

theorem fills_iff_limit (hz : 0 ≤ z) : Fills R z ↔ Limit R (z+1) := by
  constructor
  · intro e ι s p g a legal
    by_contra! big
    obtain ⟨t,sub,zero,low,high⟩ := e ι s p g legal a.zero (z+1) (by omega) (by omega)
    rcases t.eq_empty_or_nonempty with empty|ne
    · rw [empty,sum_empty] at high
      omega
    · rw [a.least _ sub ne zero] at low
      omega
  · intro e ι s p g legal zero _ lo hi
    exact fill_interval zero (fun t sub a => e ι t p g a fun i mem => legal i (sub mem)) lo hi

theorem threshold (hz : 0 ≤ z) (top : Limit R w) (actual : Realizes R w) :
    Fills R z ↔ w ≤ z+1 := by
  rw [fills_iff_limit hz]
  constructor
  · intro lim
    obtain ⟨ι,s,p,g,atom,legal,e⟩ := actual
    exact e ▸ lim ι s p g atom legal
  · exact fun le ι s p g atom legal => (top ι s p g atom legal).trans le

theorem Limit.tag (bound : Limit R w) (hw : 0 ≤ w) (label : Cap H d) :
    Limit (fun v : G × H => R v.1) (d*w) := by
  intro ι s v g atom legal
  let p := fun i => (v i).1
  let q := fun i => (v i).2
  have a : Atom (fun i => (p i,q i)) s := atom
  exact a.multiply (label _) hw fun t sub m => bound _ t p g m fun i hi => legal i (sub hi)

def Budget (P : G → ℤ) (h : ℤ) (v : G) (g : ℤ) :=
  P v + max g 0 ≤ h ∧ P (-v) + max (-g) 0 ≤ h

def increase (P : G → ℤ) (v : ℤ × G) := max v.1 0 + P v.2

def neutral (G : Type) (_ : G) : ℤ := 0

theorem limit_none (label : Cap G d) (hh : 0 ≤ h) :
    Limit (Budget (neutral G) h) (d*h) := by
  intro ι s p g atom legal
  have size := label _ _ _ atom
  calc
    _ ≤ ∑ _i ∈ s, h := sum_le_sum fun i hi => by
      have u := (legal i hi).1
      unfold neutral at u
      omega
    _ = (s.card : ℤ)*h := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) hh

theorem limit_one (label : Cap G d) (hh : 1 ≤ h) :
    Limit (Budget (increase (neutral G)) h) (d*(h*h)) := by
  have bound : Limit (fun p : ℤ => Step h h h 1 0 h p) (h*h) :=
    fun _ _ _ _ a terms => a.square_price hh terms
  have z := bound.tag (mul_self_nonneg h) label
  intro ι s p g atom legal
  apply z _ _ _ _ atom
  intro i hi
  have v := legal i hi
  simp only [Budget,increase,neutral,Prod.fst_neg] at v
  change Step h h h 1 0 h (p i).1 (g i)
  rw [Step,one_mul,zero_mul]
  omega

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {ι G : Type} [AddCommGroup G] {s : Finset ι}
variable {p : ι → G} {g : ι → ℤ} {h w z : ℤ} {d : ℕ}

def bridge (p : ι → G) (g : ι → ℤ) : ι ⊕ ℕ → ℤ × G :=
  Sum.elim (fun i => (g i,p i)) (fun _ => (-1,0))

theorem bridge_sum (p : ι → G) (g : ι → ℤ) (s : Finset ι) (r : Finset ℕ) :
    (∑ i ∈ s.disjSum r, bridge p g i) = ((∑ i ∈ s, g i)-r.card,∑ i ∈ s, p i) := by
  rw [sum_disjSum]
  change (∑ i ∈ s, (g i,p i))+(∑ _i ∈ r, ((-1:ℤ),(0:G))) = _
  rw [sum_pairs,sum_pairs,Prod.mk_add_mk]
  simp [sub_eq_add_neg]

theorem Atom.boost (a : Atom p s) {r : Finset ℕ} (amount : (∑ i ∈ s, g i) = r.card) :
    Atom (bridge p g) (s.disjSum r) := by
  obtain ⟨i,hi⟩ := a.nonempty
  refine ⟨⟨Sum.inl i,inl_mem_disjSum.mpr hi⟩,?_,?_⟩
  · rw [bridge_sum,amount,a.zero,sub_self]
    rfl
  intro t sub ne zero
  have left : t.toLeft ⊆ s :=
    fun _ mem => inl_mem_disjSum.mp (sub (mem_toLeft.mp mem))
  have right : t.toRight ⊆ r :=
    fun _ mem => inr_mem_disjSum.mp (sub (mem_toRight.mp mem))
  rw [← toLeft_disjSum_toRight (u := t),bridge_sum,Prod.ext_iff] at zero
  change _- _ = (0:ℤ) ∧ (∑ i ∈ t.toLeft, p i) = 0 at zero
  have count := card_disjSum t.toLeft t.toRight
  rw [toLeft_disjSum_toRight] at count
  have size := card_pos.mpr ne
  rcases t.toLeft.eq_empty_or_nonempty with e|non
  · rw [e,sum_empty] at zero
    rw [e,card_empty] at count
    omega
  · have full := a.least _ left non zero.2
    rw [full,amount] at zero
    have allR := eq_of_subset_of_card_le right (by omega)
    rw [← toLeft_disjSum_toRight (u := t),full,allR]

theorem Realizes.boost {P : G → ℤ} (witness : Realizes (Budget P h) w)
    (hw : 0 ≤ w) (hh : 1 ≤ h) (base : P 0 = 0) :
    Realizes (Budget (increase P) h) (w*h) := by
  obtain ⟨ι,s,p,g,atom,legal,cost⟩ := witness
  let r := range w.toNat
  have len : (r.card : ℤ) = w := by simp [r,hw]
  let f : ι ⊕ ℕ → ℤ := Sum.elim (fun _ => 0) (fun _ => h)
  refine ⟨ι ⊕ ℕ,s.disjSum r,bridge p g,f,atom.boost (cost.trans len.symm),?_,?_⟩
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨j,hj,rfl⟩|⟨j,_,rfl⟩
    · change Budget (increase P) h (g j,p j) 0
      have bnd := legal j hj
      simp only [Budget,increase,Prod.fst_neg,Prod.snd_neg] at *
      omega
    · change Budget (increase P) h (-1,0) h
      simp only [Budget,increase,Prod.fst_neg,Prod.snd_neg,neg_zero,base]
      omega
  · rw [sum_disjSum]
    change (∑ _i ∈ s, (0:ℤ))+(∑ _i ∈ r, h) = _
    rw [sum_const_zero,zero_add,sum_const,nsmul_eq_mul,len]

theorem realize_none (hit : Attained G d) (hh : 0 ≤ h) :
    Realizes (Budget (neutral G) h) (d*h) := by
  obtain ⟨α,t,v,a,eq⟩ := hit
  refine ⟨α,t,v,fun _ => h,a,?_,?_⟩
  · intro i _
    change Budget (neutral G) h (v i) h
    unfold Budget neutral
    omega
  · rw [sum_const,nsmul_eq_mul,eq]

theorem realize_one (hit : Attained G d) (hh : 1 ≤ h) :
    Realizes (Budget (increase (neutral G)) h) (d*(h*h)) := by
  rw [← mul_assoc]
  exact (realize_none hit (by omega : 0 ≤ h)).boost
    (mul_nonneg (by omega) (by omega)) hh rfl

theorem realize_two (hit : Attained G d) (hh : 1 ≤ h) :
    Realizes (Budget (increase (increase (neutral G))) h) (d*(h*h*h)) := by
  rw [← mul_assoc]
  exact (realize_one hit hh).boost (mul_nonneg (by omega) (mul_self_nonneg h)) hh
    (by simp [increase,neutral])

theorem exact_one (cap : Cap G d) (hit : Attained G d) (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Budget (increase (neutral G)) h) z ↔ d*(h*h) ≤ z+1 :=
  threshold hz (limit_one cap hh) (realize_one hit hh)

theorem cyclic_one (d : ℕ) [NeZero d] (hh : 1 ≤ h) (hz : 0 ≤ z) :
    Fills (Budget (increase (neutral (ZMod d))) h) z ↔ d*(h*h) ≤ z+1 :=
  exact_one (cyclic_cap d) (cyclic_attained d) hh hz

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {m n a b k u v c z : ℤ} {d : ℕ}

def series (d : ℕ) (m n : ℤ) := Ico (-((d : ℤ)*n)) ((d : ℤ)*m)

def tagged_sign (d : ℕ) (m n a b i : ℤ) : ℤ × ZMod d :=
  (signs n (-m) i,(signs a b i : ℤ))

theorem series_sum (hd : 0 < d) (hm : 1 ≤ m) (hn : 1 ≤ n) (x y : ℤ) :
    (∑ i ∈ series d m n, signs x y i) = (d : ℤ)*(m*x+n*y) := by
  have pos : (1:ℤ) ≤ d := by omega
  have left : 1 ≤ (d:ℤ)*m := by nlinarith only [pos,hm]
  have right : 1 ≤ (d:ℤ)*n := by nlinarith only [pos,hn]
  rw [series,sides left right]
  ring

theorem signed_atom (hd : 0 < d) (hm : 1 ≤ m) (hn : 1 ≤ n) (bez : a*m+b*n = 1) :
    Atom (tagged_sign d m n a b) (series d m n) := by
  have pos : (1:ℤ) ≤ d := by omega
  have left : 1 ≤ (d:ℤ)*m := by nlinarith only [pos,hm]
  have right : 1 ≤ (d:ℤ)*n := by nlinarith only [pos,hn]
  have zero : ∀ t : Finset ℤ, ((∑ i ∈ t, tagged_sign d m n a b i) = 0 ↔
      (∑ i ∈ t, signs n (-m) i) = 0 ∧ (d:ℤ) ∣ ∑ i ∈ t, signs a b i) := by
    intro t
    unfold tagged_sign
    rw [pair_zero,← Int.cast_sum,ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨⟨0,mem_Ico.mpr ⟨by omega,by omega⟩⟩,?_,?_⟩
  · rw [zero,series_sum hd hm hn,series_sum hd hm hn]
    exact ⟨by ring,dvd_mul_right _ _⟩
  intro t sub ne e
  rw [zero,signs_sum,signs_sum] at e
  let x := ((t.filter fun i => 0 ≤ i).card : ℤ)
  let y := ((t.filter fun i => ¬0 ≤ i).card : ℤ)
  let r := x*a+y*b
  change x*n+y*(-m) = 0 ∧ (d:ℤ) ∣ r at e
  have bal := e.1
  have lhs : x = r*m := by
    unfold r
    linear_combination -x * bez + b * bal
  have rhs : y = r*n := by
    unfold r
    linear_combination -y * bez - a * bal
  have count := card_filter_add_card_filter_not (s := t) (fun i => 0 ≤ i)
  have total : x+y = t.card := by unfold x y; omega
  have size := card_pos.mpr ne
  have rp : 0 < r := by
    by_contra! no
    have l := mul_nonpos_of_nonpos_of_nonneg no (show 0 ≤ m by omega)
    have j := mul_nonpos_of_nonpos_of_nonneg no (show 0 ≤ n by omega)
    omega
  have large := Int.le_of_dvd rp e.2
  have yb := mul_le_mul_of_nonneg_right large (show 0 ≤ n by omega)
  have xb := mul_le_mul_of_nonneg_right large (show 0 ≤ m by omega)
  apply eq_of_subset_of_card_le sub
  rw [series,Int.card_Ico]
  omega

theorem tagged_value (hd : 0 < d) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u v a b : ℤ) :
    (∑ i ∈ series d m n, signs (u-a*n) (v-b*m) i) =
      (d : ℤ)*charge u v (a+b) m n := by
  rw [series_sum hd hm hn,charge]
  ring

end

end QuotaMoves
end

section
open Finset
open scoped Classical

namespace QuotaMoves

noncomputable section

variable {k m n u v a b c h w z : ℤ} {d : ℕ}

def Tariff (d : ℕ) (k u v a b c : ℤ) (p : ℤ × ZMod d) :=
  Step k u v a b c p.1

theorem tag_corner (hd : 0 < d) (_hk : 2 ≤ k)
    (lim : Limit (Tariff d k u v a b c) z)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (ml : m ≤ k) (nl : n ≤ k) (cop : IsCoprime m n) :
    charge u v (a+b) m n ≤ z/d := by
  obtain ⟨r,s,id⟩ := cop
  have upper := lim _ _ _ (signs (u-a*n) (v-b*m)) (signed_atom hd hm hn id) (by
    intro i _
    change Step k u v a b c (signs n (-m) i) (signs (u-a*n) (v-b*m) i)
    unfold Step signs
    split_ifs
    · omega
    · rw [mul_neg,mul_neg]; omega)
  rw [tagged_value hd hm hn,mul_comm] at upper
  exact (Int.le_ediv_iff_mul_le (by omega : (0:ℤ) < d)).mpr upper

theorem scaled_guard [NeZero d] (hk : 2 ≤ k) (hw : 0 ≤ w) (tax : 0 ≤ a+b) :
    Limit (Tariff d k u v a b c) w ↔ Guard k u v a b c (w/d) := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have pos : (0:ℤ) < d := by omega
  constructor
  · intro lim
    have zero : c ≤ w/d := by
      obtain ⟨ι,t,q,atom,size⟩ := cyclic_attained d
      have a0 : Atom (fun i => ((0:ℤ),q i)) t := by
        refine ⟨atom.nonempty,(pair_zero _ _ _).mpr ⟨sum_const_zero,atom.zero⟩,?_⟩
        exact fun r sub ne z => atom.least r sub ne ((pair_zero _ _ _).mp z).2
      have value := lim _ _ _ (fun _ => c) a0 (by
        intro i _
        change Step k u v a b c 0 c
        unfold Step
        omega)
      rw [sum_const,nsmul_eq_mul,size,mul_comm] at value
      exact (Int.le_ediv_iff_mul_le pos).mpr value
    refine ⟨zero,?_⟩
    unfold Corners
    refine ⟨tag_corner hd hk lim ?_ ?_ ?_ ?_ ⟨1,0,by ring⟩,
      tag_corner hd hk lim ?_ ?_ ?_ ?_ ⟨0,1,by ring⟩,
      tag_corner hd hk lim ?_ ?_ ?_ ?_ ⟨1,0,by ring⟩,
      tag_corner hd hk lim ?_ ?_ ?_ ?_ ⟨-1,1,by ring⟩,
      tag_corner hd hk lim ?_ ?_ ?_ ?_ ⟨1,-1,by ring⟩⟩ <;> omega
  · intro bound
    have raw : Limit (Step k u v a b c) (w/d) :=
      fun _ _ _ _ atom terms => atom.price hk tax terms bound
    have many := raw.tag (Int.ediv_nonneg hw pos.le) (cyclic_cap d)
    intro ι s p g atom terms
    refine (many ι s p g atom terms).trans ?_
    rw [mul_comm]
    exact Int.ediv_mul_le _ pos.ne'

theorem sharp_tariff (d : ℕ) [NeZero d] (hk : 2 ≤ k) (hz : 0 ≤ z) (tax : 0 ≤ a+b) :
    Fills (Tariff d k u v a b c) z ↔ Guard k u v a b c ((z+1)/d) := by
  rw [fills_iff_limit hz,scaled_guard hk (by omega) tax]

def Restricted (d : ℕ) (h k : ℤ) (p : ℤ × ZMod d) (g : ℤ) :=
  Budget (increase (neutral (ZMod d))) h p g ∧ -k ≤ p.1 ∧ p.1 ≤ k

theorem restricted_exact (d : ℕ) [NeZero d] (hk : 2 ≤ k) (kh : k ≤ h) (hz : 0 ≤ z) :
    Fills (Restricted d h k) z ↔ (d:ℤ)*diameter h k ≤ z+1 := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have pos : (0:ℤ) < d := by omega
  rw [fills_iff_limit hz]
  constructor
  · intro lim
    have one : 1 ≤ k-1 := by omega
    have two : 1 ≤ k := by omega
    have atom := signed_atom hd one two (a := -1) (b := 1) (by ring)
    have top := lim _ _ _ (signs (h-k) h) atom (by
      intro i _
      simp only [Restricted,Budget,increase,neutral,tagged_sign,Prod.fst_neg,signs]
      split_ifs <;> omega)
    rw [series_sum hd one two] at top
    unfold diameter
    nlinarith only [top]
  · intro le
    rw [mul_comm] at le
    have upper := (Int.le_ediv_iff_mul_le pos).mpr le
    have lim := (scaled_guard (d := d) hk (by omega : 0 ≤ z+1)
      (by decide : (0:ℤ) ≤ 1+0)).mpr ((simplex_guard hk kh).raise upper)
    intro ι s p g atom terms
    apply lim ι s p g atom
    intro i hi
    have e := terms i hi
    simp only [Restricted,Budget,increase,neutral,Prod.fst_neg] at e
    change Step k h h 1 0 h (p i).1 (g i)
    rw [Step,one_mul,zero_mul]
    omega

theorem parity_example :
    Fills (Restricted 2 4 3) 27 ∧ ¬ Fills (Restricted 2 4 3) 26 := by
  rw [restricted_exact 2 (by decide) (by decide) (by decide),
    restricted_exact 2 (by decide) (by decide) (by decide)]
  decide

end

end QuotaMoves
end

theorem Conjectures.Goldbach.AsymmetricCyclicQuota :
  (by
  classical
  exact ∀ (d : ℕ) [NeZero d] (k u v a b c z : ℤ), 2 ≤ k → 0 ≤ z → 0 ≤ a+b →
    let cost := fun m n : ℤ => m*u+n*v-(a+b)*(m*n)
    let w := (z+1)/(d:ℤ)
    ((∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × ZMod d) (g : ι → ℤ),
        (∀ i ∈ s, -k ≤ (p i).1 ∧ (p i).1 ≤ k ∧
          (0 < (p i).1 → g i ≤ u-a*(p i).1) ∧
          ((p i).1 < 0 → g i ≤ v+b*(p i).1) ∧ ((p i).1 = 0 → g i ≤ c)) →
        (∑ i ∈ s, p i) = 0 → ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
        ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z)
      ↔ c ≤ w ∧ cost 1 1 ≤ w ∧ cost k 1 ≤ w ∧ cost 1 k ≤ w ∧
        cost (k-1) k ≤ w ∧ cost k (k-1) ≤ w)) := by
  intro d _ k u v a b c z hk hz h
  exact QuotaMoves.sharp_tariff (u:=u) (v:=v) (c:=c) d hk hz h
