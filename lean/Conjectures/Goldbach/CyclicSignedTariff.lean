import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Push

section
namespace Cop30
open Finset

def Irr {ι κ : Type} (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (P : ℤ) : Prop :=
  0 < P ∧ (∀ i ∈ s, 0 < a i) ∧ (∀ j ∈ u, 0 < b j) ∧
  (∑ i ∈ s, a i) = P ∧ (∑ j ∈ u, b j) = P ∧
  ∀ X ⊆ s, ∀ Y ⊆ u, (∑ i ∈ X, a i) = (∑ j ∈ Y, b j) →
    X = ∅ ∧ Y = ∅ ∨ X = s ∧ Y = u

def Box (m n p r t : ℤ) : Prop :=
  ∃ x y : ℤ, n ≤ x ∧ x ≤ p ∧ m ≤ y ∧ y ≤ r ∧ IsCoprime x y ∧ t ≤ x*y

variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

theorem Irr.swap (h : Irr s u a b P) : Irr u s b a P := by
  obtain ⟨hp,ha,hb,ea,eb,hm⟩ := h
  exact ⟨hp,hb,ha,eb,ea,fun X hx Y hy e =>
    (hm Y hy X hx e.symm).imp And.symm And.symm⟩

theorem Box.swap {m n p r t : ℤ} (h : Box m n p r t) : Box n m r p t := by
  obtain ⟨x,y,hx,hp,hy,hr,co,ht⟩ := h
  exact ⟨y,x,hy,hr,hx,hp,co.symm,(mul_comm x y) ▸ ht⟩

end Cop30
end

section
noncomputable section
namespace Cop30
open Finset
open scoped Classical
section
variable {ι : Type} [LinearOrder ι]

def before29 (S : Finset ι) (i : ι) := S.filter (fun j => j < i)

theorem arc29 {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    ∃ A ⊆ S, j ∉ A ∧ (i ≠ j → i ∈ A) ∧ (i = j → A = ∅) ∧
      ∃ r : ℤ, ∀ f : ι → ℤ,
        ∑ u ∈ A, f u =
          (∑ u ∈ before29 S j, f u) - (∑ u ∈ before29 S i, f u) + r * ∑ u ∈ S, f u := by
  have mono {a b : ι} (h : a ≤ b) : before29 S a ⊆ before29 S b := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_of_lt_of_le (mem_filter.mp hz).2 h⟩
  rcases le_or_gt i j with h|h
  · refine ⟨before29 S j \ before29 S i,fun _ hx =>
      (mem_filter.mp (mem_sdiff.mp hx).1).1,?_,?_,?_,0,?_⟩
    · intro hx
      exact (lt_irrefl j) (mem_filter.mp (mem_sdiff.mp hx).1).2
    · intro he
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,lt_of_le_of_ne h he⟩,
        fun hx => (lt_irrefl i) (mem_filter.mp hx).2⟩
    · intro he
      rw [he,sdiff_self]
      rfl
    · intro f
      have he := sum_sdiff (f := f) (mono h)
      rw [zero_mul]
      omega
  · let B := before29 S i \ before29 S j
    have hb : B ⊆ S := fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).1
    refine ⟨S \ B,sdiff_subset,?_,?_,?_,1,?_⟩
    · intro hx
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,h⟩,
        fun hz => (lt_irrefl j) (mem_filter.mp hz).2⟩)
    · intro _
      exact mem_sdiff.mpr ⟨hi,fun hx => (lt_irrefl i) (mem_filter.mp (mem_sdiff.mp hx).1).2⟩
    · intro he
      exact (h.ne he.symm).elim
    · intro f
      have he := sum_sdiff (f := f) (mono h.le)
      have h' := sum_sdiff (f := f) hb
      rw [one_mul]
      unfold B at h' ⊢
      omega
end

variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

theorem bound {X : Finset ι} {z : ι} (hz : z ∈ s) (ha : ∀ i ∈ s, 0 < a i)
    (e : ∑ i ∈ s,a i = P) (hs : X ⊆ s) (hn : z ∉ X) :
    0 ≤ ∑ i ∈ X, a i ∧ ∑ i ∈ X, a i < P := by
  refine ⟨sum_nonneg (fun i hi => (ha i (hs hi)).le),?_⟩
  rw [← e]
  have hn' : (s \ X).Nonempty := ⟨z,mem_sdiff.mpr ⟨hz,hn⟩⟩
  have hc := sum_pos (fun i hi => ha i (mem_sdiff.mp hi).1) hn'
  have hv := sum_sdiff (f:=a) hs
  omega

def pre [LinearOrder ι] (s : Finset ι) (a : ι → ℤ) (i : ι) : ℤ :=
  ∑ j ∈ before29 s i, a j

theorem Irr.inj [LinearOrder ι] [LinearOrder κ] (h : Irr s u a b P) :
    Set.InjOn (fun z : ι × κ => (pre s a z.1 - pre u b z.2) % P)
      ↑(s ×ˢ u) := by
  rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl eq
  obtain ⟨hp,ha,hb,ea,eb,hm⟩ := h
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨hk,hl⟩ := mem_product.mp hkl
  obtain ⟨X,hX,hkX,hiX,_,x,hx⟩ := arc29 hi hk
  obtain ⟨Y,hY,hlY,hjY,_,y,hy⟩ := arc29 hj hl
  obtain ⟨ax,bx⟩ := bound hk ha ea hX hkX
  obtain ⟨ay,by'⟩ := bound hl hb eb hY hlY
  change pre s a i - pre u b j ≡ pre s a k - pre u b l [ZMOD P] at eq
  have em : pre s a k - pre s a i ≡ pre u b l - pre u b j [ZMOD P] := by
    have g := eq.symm.sub_right (pre s a i - pre u b l)
    rw [sub_sub_sub_cancel_right,show pre s a i-pre u b j-(pre s a i-pre u b l) =
      pre u b l-pre u b j by omega] at g
    exact g
  have ex := hx a
  have ey := hy b
  rw [ea] at ex
  rw [eb] at ey
  have es : (∑ i ∈ X,a i) = ∑ i ∈ Y,b i := by
    rw [← Int.emod_eq_of_lt ax bx,← Int.emod_eq_of_lt ay by',ex,ey,
      Int.add_mul_emod_self_right,Int.add_mul_emod_self_right]
    exact em
  rcases hm X hX Y hY es with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Prod.ext (of_not_not (fun h => notMem_empty _ (hiX h)))
      (of_not_not (fun h => notMem_empty _ (hjY h)))
  · exact (hkX hk).elim

theorem Irr.mass (h : Irr s u a b P) : (s.card:ℤ)*(u.card:ℤ) ≤ P := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ : LinearOrder κ := linearOrderOfSTO WellOrderingRel
  have hp := h.1
  have g := card_le_card_of_injOn (s:=s ×ˢ u) (t:=Ico 0 P)
    (fun z : ι × κ => (pre s a z.1 - pre u b z.2) % P)
    (fun _ _ => mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩) h.inj
  have q := Nat.cast_le (α:=ℤ) |>.mpr g
  rw [card_product,Nat.cast_mul,Int.card_Ico_of_le 0 P hp.le,sub_zero] at q
  exact q
end Cop30
end
end

section
namespace Cop30
open Finset
variable {α : Type}

theorem select_pair (U : Finset α) (r : α → ℤ) (k : ℕ)
    (hh : 2*(k+1) ≤ U.card)
    (hmax : ∀ i ∈ U, (U.filter fun j => r j = r i).card + (k+1) ≤ U.card) :
    ∃ x ∈ U, ∃ y ∈ U, r x ≠ r y ∧
      ∃ R ⊆ U, x ∉ R ∧ y ∉ R ∧ R.card + 2 = U.card ∧
      ∀ i ∈ R, (R.filter fun j => r j = r i).card + k ≤ R.card := by
  classical
  let C := fun i => U.filter fun j => r j = r i
  have bound (i) (hi : i ∈ U) : (C i).card + (k+1) ≤ U.card := hmax i hi
  have hne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,mx⟩ := U.exists_max_image (fun i => (C i).card) hne
  have bx := bound x hx
  have hv : (U \ C x).Nonempty := by
    obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
      (show (C x).card < U.card by omega)
    exact ⟨j,mem_sdiff.mpr ⟨hj,hj'⟩⟩
  obtain ⟨y,hv',my⟩ := (U \ C x).exists_max_image (fun i => (C i).card) hv
  obtain ⟨hy,hyx⟩ := mem_sdiff.mp hv'
  have hxy : r x ≠ r y := fun e => hyx (mem_filter.mpr ⟨hy,e.symm⟩)
  have ne : y ≠ x := fun e => hxy (congrArg r e.symm)
  let R := (U.erase x).erase y
  have hy' : y ∈ U.erase x := mem_erase.mpr ⟨ne,hy⟩
  have rsub : R ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have nx : x ∉ R := fun h => notMem_erase x U (mem_erase.mp h).2
  have ny : y ∉ R := notMem_erase _ _
  have ce : R.card + 2 = U.card := by
    have e₁ := card_erase_add_one hx
    have e₂ : R.card+1 = (U.erase x).card := card_erase_add_one hy'
    omega
  refine ⟨x,hx,y,hy,hxy,R,rsub,nx,ny,ce,?_⟩
  intro i hi
  let D := R.filter fun j => r j = r i
  have ds : D ⊆ C i := filter_subset_filter _ rsub
  have bi := bound i (rsub hi)
  have smaller (j) (hj : j ∈ U) (nj : j ∉ R) (ej : r j = r i) : D.card + k ≤ R.card := by
    have lt : D ⊂ C i := ⟨ds,fun h => nj (mem_filter.mp (h (mem_filter.mpr ⟨hj,ej⟩))).1⟩
    have := card_lt_card lt
    omega
  by_cases ex : r x = r i
  · exact smaller x hx nx ex
  by_cases ey : r y = r i
  · exact smaller y hy ny ey
  have ix : i ∉ C x := fun h => ex (mem_filter.mp h).2.symm
  have iy : i ∉ C y := fun h => ey (mem_filter.mp h).2.symm
  have hmx : (C i).card ≤ (C x).card := mx i (rsub hi)
  have hmy : (C i).card ≤ (C y).card := my i (mem_sdiff.mpr ⟨rsub hi,ix⟩)
  have dis : Disjoint (C x) (C y) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    exact hxy ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hj').2)
  have hlt : C x ∪ C y ⊂ U := by
    refine ⟨union_subset (filter_subset _ _) (filter_subset _ _),?_⟩
    intro h
    exact (mem_union.mp (h (rsub hi))).elim ix iy
  have both := card_lt_card hlt
  rw [card_union_of_disjoint dis] at both
  change D.card + k ≤ R.card
  have cd := card_le_card ds
  omega

end Cop30
end

section
noncomputable section
namespace Cop30
open Finset
open scoped Classical
variable {ι κ : Type} {s t : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ}

abbrev Row (ι κ : Type) := Finset ι × κ

def line (X : Finset ι) (Y : Finset κ) := ({X} : Finset (Finset ι)) ×ˢ Y

theorem mem_line {z : Row ι κ} : z ∈ line s u ↔ z.1 = s ∧ z.2 ∈ u := by
  rw [line,mem_product,mem_singleton]

theorem size_line (s : Finset ι) (u : Finset κ) : (line s u).card = u.card := by
  simp [line]

def Step (a : ι → ℤ) (b : κ → ℤ) (x y : Row ι κ) :=
  x.1 ⊆ y.1 ∨ ((∑ i ∈ x.1, a i) < ∑ i ∈ y.1,a i ∧
              (∑ i ∈ y.1,a i) - (∑ i ∈ x.1,a i) < b x.2)

def Good (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (K : Finset (Row ι κ)) :=
  (∀ z ∈ K, z.1 ⊂ s ∧ z.2 ∈ u) ∧
    ∀ x ∈ K, ∀ y ∈ K, Step a b x y ∨ Step a b y x

variable {K : Finset (Row ι κ)}

lemma Good.extend {i : ι} (hi : i ∉ s) (hg : Good s u a b K) :
    Good (insert i s) u a b (K ∪ line s u) ∧
      (K ∪ line s u).card = K.card + u.card := by
  have hp : s ⊂ insert i s := ssubset_insert hi
  have dis : Disjoint K (line s u) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have he := (mem_line.mp hy).1
    exact (hg.1 x hx).1.2 (le_of_eq he.symm)
  refine ⟨⟨?_,?_⟩,by rw [card_union_of_disjoint dis,size_line]⟩
  · intro x hx
    rcases mem_union.mp hx with hy|hy
    · exact ⟨Finset.ssubset_of_subset_of_ssubset (hg.1 x hy).1.1 hp,(hg.1 x hy).2⟩
    · obtain ⟨e,h⟩ := mem_line.mp hy
      exact ⟨e.symm ▸ hp,h⟩
  · intro x hx y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact hg.2 x hx y hy
    · exact .inl (.inl (by rw [(mem_line.mp hy).1]; exact (hg.1 x hx).1.1))
    · exact .inr (.inl (by rw [(mem_line.mp hx).1]; exact (hg.1 y hy).1.1))
    · exact .inl (.inl (by rw [(mem_line.mp hx).1,(mem_line.mp hy).1]))

lemma Good.double {i j : ι} {p : ℤ} (hi : i ∉ s) (hj : j ∉ s)
    (hl : a i < a j) (hi0 : 0 < a i) (hj' : a j ≤ p) (hg : Good s u a b K) :
    let W := u.filter fun z => p ≤ b z
    let D := (K ∪ line s u) ∪ line (insert j s) u
    Good (insert i (insert j s)) u a b (D ∪ line (insert i s) W) ∧
      (D ∪ line (insert i s) W).card = K.card + 2*u.card + W.card := by
  intro W D
  have hij : i ≠ j := fun e => hl.ne (congrArg a e)
  have hin : i ∉ insert j s := fun h => (mem_insert.mp h).elim hij hi
  obtain ⟨h1,c1⟩ := hg.extend hj
  obtain ⟨h2,c2⟩ := h1.extend hin
  have hp : insert i s ⊂ insert i (insert j s) := by
    refine ⟨insert_subset (mem_insert_self _ _) (subset_insert _ _ |>.trans (subset_insert _ _)),?_⟩
    intro h
    exact (mem_insert.mp (h (mem_insert_of_mem (mem_insert_self j s)))).elim hij.symm hj
  have dis : Disjoint D (line (insert i s) W) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hs : x.1 ⊆ insert j s := by
      rcases mem_union.mp hx with h|h
      · exact (h1.1 x h).1.1
      · exact le_of_eq (mem_line.mp h).1
    rw [(mem_line.mp hy).1] at hs
    exact hin (hs (mem_insert_self _ _))
  have cross (x y : Row ι κ) (hx : x ∈ D) (hy : y ∈ line (insert i s) W) :
      Step a b x y ∨ Step a b y x := by
    obtain ⟨ey,hy⟩ := mem_line.mp hy
    have hyt : p ≤ b y.2 := (mem_filter.mp hy).2
    rcases mem_union.mp hx with h|h
    · left; left
      rw [ey]
      rcases mem_union.mp h with h|h
      · exact (hg.1 x h).1.1.trans (subset_insert _ _)
      · rw [(mem_line.mp h).1]
        exact subset_insert _ _
    · right; right
      rw [(mem_line.mp h).1,ey,sum_insert hi,sum_insert hj]
      omega
  have c : D.card = K.card + 2*u.card := by unfold D; omega
  refine ⟨⟨?_,?_⟩,by rw [card_union_of_disjoint dis,size_line,c]⟩
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact h2.1 x h
    obtain ⟨e,h⟩ := mem_line.mp h
    exact ⟨e.symm ▸ hp,(mem_filter.mp h).1⟩
  · intro x hx y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact h2.2 x hx y hy
    · exact cross x y hx hy
    · exact (cross y x hy hx).symm
    · exact .inl (.inl (by rw [(mem_line.mp hx).1,(mem_line.mp hy).1]))

theorem basic_rows (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) :
    ∃ K, Good s u a b K ∧ K.card = s.card*u.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Good],by simp⟩
  | @insert i s hi ih =>
    obtain ⟨K,hg,hc⟩ := ih
    obtain ⟨h,c⟩ := hg.extend hi
    exact ⟨_,h,by rw [card_insert_of_notMem hi,add_mul,one_mul,c,hc]⟩

theorem rows (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ)
    (p : ℤ) (k : ℕ) (ha : ∀ i ∈ s, 0 < a i) (ht : ∀ i ∈ s, a i ≤ p)
    (hk : 2*k ≤ s.card)
    (hd : ∀ i ∈ s, (s.filter fun j => a j = a i).card+k ≤ s.card) :
    ∃ K, Good s u a b K ∧ K.card = s.card*u.card + k*(u.filter (fun j => p ≤ b j)).card := by
  induction k generalizing s with
  | zero => simpa using basic_rows s u a b
  | succ k ih =>
    obtain ⟨i,hi,j,hj,ne,t,ts,ni,nj,ct,hd'⟩ := select_pair s a k hk hd
    have build (x y) (hx : x ∈ s) (hy : y ∈ s) (nx : x ∉ t) (ny : y ∉ t)
        (hlt : a x < a y) :
        ∃ K, Good s u a b K ∧ K.card = s.card*u.card + (k+1)*(u.filter (fun j => p ≤ b j)).card := by
      obtain ⟨K,hg,c⟩ := ih t (fun z hz => ha z (ts hz)) (fun z hz => ht z (ts hz))
        (by omega) hd'
      obtain ⟨h2,c2⟩ := hg.double nx ny hlt (ha x hx) (ht y hy)
      have nxy : x ∉ insert y t :=
        fun h => (mem_insert.mp h).elim (fun e => hlt.ne (congrArg a e)) nx
      have e : insert x (insert y t) = s := eq_of_subset_of_card_le
        (insert_subset hx (insert_subset hy ts))
        (by rw [card_insert_of_notMem nxy,card_insert_of_notMem ny]; omega)
      rw [e] at h2
      refine ⟨_,h2,?_⟩
      rw [c2,c,←ct,add_mul,add_mul k,one_mul]
      omega
    rcases lt_or_gt_of_ne ne with h|h
    · exact build i j hi hj ni nj h
    exact build j i hj hi nj ni h

end Cop30
end
end

section
noncomputable section
namespace Cop30
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

def key [LinearOrder κ] (u : Finset κ) (a : ι → ℤ) (b : κ → ℤ) (P : ℤ) (x : Row ι κ) :=
  ((∑ i ∈ x.1,a i) - pre u b x.2) % P

lemma Irr.same [LinearOrder κ] (h : Irr s u a b P) {x y : Row ι κ}
    (hx : x.1 ⊂ s ∧ x.2 ∈ u) (hy : y.1 ⊂ s ∧ y.2 ∈ u)
    (hc : Step a b x y) (eq : key u a b P x = key u a b P y) : x=y := by
  obtain ⟨_,ha,hb,ea,eb,hm⟩ := h
  obtain ⟨z,hz,hn⟩ := exists_of_ssubset hy.1
  obtain ⟨_,hny⟩ := bound hz ha ea hy.1.1 hn
  have hpx : 0 ≤ ∑ i ∈ x.1,a i := sum_nonneg (fun i hi => (ha i (hx.1.1 hi)).le)
  have le : (∑ i ∈ x.1,a i) ≤ ∑ i ∈ y.1,a i := by
    rcases hc with sub|lt
    · exact sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (ha i (hy.1.1 hi)).le)
    exact lt.1.le
  obtain ⟨Y,hY,hyY,hxY,hsY,c,sy⟩ := arc29 hx.2 hy.2
  obtain ⟨h0,h1⟩ := bound hy.2 hb eb hY hyY
  have ec : (∑ i ∈ y.1,a i) - (∑ i ∈ x.1,a i) = ∑ j ∈ Y,b j := by
    have e : (∑ i ∈ y.1,a i) - pre u b y.2 ≡
          (∑ i ∈ x.1,a i) - pre u b x.2 [ZMOD P] := eq.symm
    have g := e.sub_right ((∑ i ∈ x.1,a i) - pre u b y.2)
    rw [sub_sub_sub_cancel_right,show (∑ i ∈ x.1,a i)-pre u b x.2-
        ((∑ i ∈ x.1,a i)-pre u b y.2) = pre u b y.2 - pre u b x.2 by omega] at g
    have sy' := sy b
    rw [eb] at sy'
    rw [← Int.emod_eq_of_lt (sub_nonneg.mpr le) (by omega : (∑ i ∈ y.1,a i) -
      (∑ i ∈ x.1,a i) < P),← Int.emod_eq_of_lt h0 h1,sy',Int.add_mul_emod_self_right]
    exact g
  rcases hc with sub|lt
  · have e : (∑ i ∈ y.1 \ x.1,a i) = ∑ j ∈ Y,b j := by
      have c := sum_sdiff (f:=a) sub
      omega
    rcases hm _ (sdiff_subset.trans hy.1.1) _ hY e with ⟨h1',h2'⟩|⟨_,h2'⟩
    · apply Prod.ext (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp h1'))
      by_contra ne
      have q := hxY ne
      rw [h2'] at q
      exact notMem_empty _ q
    exact hyY (h2'.symm ▸ hy.2) |>.elim
  · have hne : x.2 ≠ y.2 := by
      intro e
      rw [hsY e,sum_empty] at ec
      omega
    have hb' : b x.2 ≤ ∑ j ∈ Y,b j :=
      single_le_sum (fun i hi => (hb i (hY hi)).le) (hxY hne)
    omega

theorem Irr.cap (h : Irr s u a b P) (K : Finset (Row ι κ)) (g : Good s u a b K) :
    (K.card:ℤ) ≤ P := by
  let _ : LinearOrder κ := linearOrderOfSTO WellOrderingRel
  have hi : Set.InjOn (key u a b P) ↑K := by
    intro x hx y hy eq
    rcases g.2 x hx y hy with hc|hc
    · exact h.same (g.1 x hx) (g.1 y hy) hc eq
    exact (h.same (g.1 y hy) (g.1 x hx) hc eq.symm).symm
  have c := card_le_card_of_injOn (s:=K) (t:=Ico 0 P) (key u a b P)
    (fun _ _ => mem_Ico.mpr ⟨Int.emod_nonneg _ h.1.ne',Int.emod_lt_of_pos _ h.1⟩) hi
  have q := Nat.cast_le (α:=ℤ) |>.mpr c
  rw [Int.card_Ico_of_le 0 P h.1.le,sub_zero] at q
  exact q

theorem Irr.pack (h : Irr s u a b P) {p r : ℤ}
    (ht : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u,b j ≤ r)
    (hp : p ≤ (s.card:ℤ)) (k : ℕ) (hk : 2*k ≤ s.card)
    (hd : ∀ i ∈ s, (s.filter fun j => a j = a i).card+k ≤ s.card) :
    (s.card : ℤ) + k ≤ r := by
  obtain ⟨K,hg,hc⟩ := rows s u a b p k h.2.1 ht hk hd
  have low := h.cap K hg
  rw [hc,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at low
  let v := u.filter fun j => p ≤ b j
  let t := u.filter fun j => ¬ p ≤ b j
  change (s.card:ℤ)*u.card + (k:ℤ)*v.card ≤ P at low
  have split : (∑ j ∈ v,b j) + (∑ j ∈ t,b j) = P :=
    (sum_filter_add_sum_filter_not u (fun j => p ≤ b j) b).trans h.2.2.2.2.1
  have ub : (∑ j ∈ v,b j) ≤ (v.card:ℤ)*r := by
    have e := sum_le_sum (s:=v) (fun j hj => hr j (mem_filter.mp hj).1)
    simpa using e
  have ub' : (∑ j ∈ t,b j) ≤ (t.card:ℤ)*(s.card-1:ℤ) := by
    have e := sum_le_sum (s:=t) (g:=fun _ => (s.card-1:ℤ)) (fun j hj => by
      change b j ≤ (s.card:ℤ)-1
      have h' : ¬p ≤ b j := (mem_filter.mp hj).2
      omega)
    rw [sum_const,nsmul_eq_mul] at e
    exact e
  have c : (v.card:ℤ) + t.card = u.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=u) (fun j => p ≤ b j)
  have pos : (0:ℤ)<u.card := by
    rcases eq_empty_or_nonempty u with e|ne
    · have eq := h.2.2.2.2.1; have := h.1; rw [e,sum_empty] at eq; omega
    exact_mod_cast card_pos.mpr ne
  by_contra! bl
  have h2 : (s.card:ℤ) + k ≥ r + 1 := by omega
  have b2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℤ) v.card)
  rw [← c] at low pos
  linarith only [low,split,ub,ub',pos,b2]

theorem Irr.card_pos (h : Irr s u a b P) : (0:ℤ) < s.card := by
  rcases eq_empty_or_nonempty s with e|ne
  · have eq := h.2.2.2.1; have := h.1; rw [e,sum_empty] at eq; omega
  exact_mod_cast Finset.card_pos.mpr ne

theorem Irr.upper (h : Irr s u a b P) {p : ℤ} (ha : ∀ i ∈ s, a i ≤ p) :
    P ≤ (s.card:ℤ)*p := by
  have e := sum_le_sum ha
  rw [h.2.2.2.1,sum_const,nsmul_eq_mul] at e
  exact e

theorem Irr.side_le (h : Irr s u a b P) {p : ℤ} (ha : ∀ i ∈ s, a i ≤ p) :
    (u.card:ℤ) ≤ p :=
  le_of_mul_le_mul_left (h.mass.trans (h.upper ha)) h.card_pos

theorem Irr.heavy (h : Irr s u a b P) {p r : ℤ}
    (ht : ∀ i ∈ s, a i ≤ p) (hr : ∀ j ∈ u,b j ≤ r)
    (hp : p ≤ (s.card:ℤ)) (hd : 3*r < 4*(s.card:ℤ)) :
    ∃ i ∈ s, 2*(s.card:ℤ) ≤ r + ((s.filter (fun j => a j=a i)).card:ℤ) := by
  have le := h.swap.side_le hr
  have sm := h.card_pos
  by_contra! fail
  let k := (r - s.card + 1).toNat
  have ke : (k:ℤ) = r - s.card + 1 := by unfold k; omega
  have hk : 2*k ≤ s.card := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<s.card by omega)
    have hi' : 0 < (s.filter fun j => a j = a i).card :=
      Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    have := fail i hi
    omega
  have hm (i) (hi : i ∈ s) : (s.filter fun j => a j=a i).card + k ≤ s.card := by
    have := fail i hi
    omega
  have gg := h.pack ht hr hp k hk hm
  omega


end Cop30
end
end

section
noncomputable section
namespace Cop30
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ}
    {P p r x : ℤ}

def K (s : Finset ι) (a : ι → ℤ) (x : ℤ) : ℤ :=
  (s.filter fun i => a i=x).card

def G (s : Finset ι) (u : Finset κ) (a : ι → ℤ) (x : ℤ) :=
  (s.filter fun i => a i ≠ x).disjSum u

def F (a : ι → ℤ) (b : κ → ℤ) := Sum.elim (fun i => -a i) b

lemma sum_F (a : ι → ℤ) (b : κ → ℤ) (Z : Finset (ι ⊕ κ)) :
    (∑ w ∈ Z, F a b w) = -(∑ i ∈ Z.toLeft, a i) + ∑ j ∈ Z.toRight, b j := by
  rw [← toLeft_disjSum_toRight (u:=Z),F,sum_sumElim,toLeft_disjSum,toRight_disjSum,sum_neg_distrib]

lemma Irr.sum_other (h : Irr s u a b P) (x : ℤ) :
    K s a x * x + (∑ i ∈ s.filter (fun i => a i ≠ x), a i) = P := by
  have hh := sum_filter_add_sum_filter_not s (fun i => a i=x) a
  rw [sum_congr rfl (fun i (hi : i ∈ s.filter (fun i => a i=x)) => (mem_filter.mp hi).2),
    sum_const,nsmul_eq_mul,h.2.2.2.1] at hh
  exact hh

lemma Irr.sum_G (h : Irr s u a b P) (x : ℤ) :
    (∑ w ∈ G s u a x, F a b w) = K s a x*x := by
  rw [sum_F,G,toLeft_disjSum,toRight_disjSum,h.2.2.2.2.1,← h.sum_other x]
  omega

theorem Irr.forbidden (h : Irr s u a b P) (hx : 0<x)
    {Z : Finset (ι ⊕ κ)} (hZ : Z ⊆ G s u a x) (hd : x ∣ ∑ w ∈ Z, F a b w)
    (lo : 0 ≤ ∑ w ∈ Z, F a b w) (hi : (∑ w ∈ Z, F a b w) ≤ K s a x*x) :
    Z=∅ ∨ Z=G s u a x := by
  obtain ⟨q,eq⟩ := hd
  rw [eq] at lo hi
  have hq : 0 ≤ q := by
    by_contra! neg
    exact lo.not_gt (mul_neg_of_pos_of_neg hx neg)
  rw [mul_comm (K s a x)] at hi
  have qk := le_of_mul_le_mul_left hi hx
  let S := s.filter fun i => a i=x
  have qt : q.toNat ≤ S.card := by change q ≤ (S.card:ℤ) at qk; omega
  obtain ⟨V,hv,ev⟩ := exists_subset_card_eq qt
  have vs (i : ι) (hi : i ∈ V) : i ∈ s ∧ a i=x := mem_filter.mp (hv hi)
  have sv : (∑ i ∈ V,a i) = q*x := by
    rw [sum_congr rfl (fun i hi => (vs i hi).2),sum_const,nsmul_eq_mul,ev,Int.toNat_of_nonneg hq]
  obtain ⟨hl,hr⟩ := subset_disjSum.mp hZ
  have ls (i : ι) (hi : i ∈ Z.toLeft) : i ∈ s ∧ a i ≠ x := mem_filter.mp (hl hi)
  have e : (∑ i ∈ Z.toLeft ∪ V,a i) = ∑ j ∈ Z.toRight,b j := by
    have dis : Disjoint Z.toLeft V :=
      disjoint_left.mpr fun i hi hv' => (ls i hi).2 (vs i hv').2
    rw [sum_union dis,sv]
    rw [sum_F,mul_comm] at eq
    omega
  have hu : Z.toLeft ∪ V ⊆ s :=
    union_subset (fun i hi => (ls i hi).1) (fun i hi => (vs i hi).1)
  rcases h.2.2.2.2.2 _ hu _ hr e with ⟨l,r⟩|⟨l,r⟩
  · have el : Z.toLeft=∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have v := mem_union_left V hi
      rw [l] at v
      exact notMem_empty i v
    exact .inl (by rw [← toLeft_disjSum_toRight (u:=Z),disjSum_eq_empty];exact ⟨el,r⟩)
  · right
    apply eq_disjSum_iff.mpr
    refine ⟨Subset.antisymm hl ?_,r⟩
    intro i hi
    obtain ⟨is,ne⟩ := mem_filter.mp hi
    rw [← l] at is
    exact (mem_union.mp is).resolve_right fun h' => ne (vs i h').2

theorem Irr.signed_lower (h : Irr s u a b P) (ht : ∀ i ∈ s, a i ≤ p)
    (heavy : 2*(s.card:ℤ) ≤ r+K s a x) (big : 2*(r-s.card)*p < P)
    {Z : Finset (ι ⊕ κ)} (hZ : Z ⊆ G s u a x) :
    -(K s a x*x) < ∑ w ∈ Z,F a b w := by
  let W := s.filter fun i => a i ≠ x
  obtain ⟨hl,hr⟩ := subset_disjSum.mp hZ
  have inc : (∑ i ∈ Z.toLeft,a i) ≤ ∑ i ∈ W,a i :=
    sum_le_sum_of_subset_of_nonneg hl fun i hi _ => (h.2.1 i (mem_filter.mp hi).1).le
  have nn : 0 ≤ ∑ j ∈ Z.toRight,b j := sum_nonneg fun j hj => (h.2.2.1 j (hr hj)).le
  have card : K s a x+(W.card:ℤ) = s.card := by
    unfold K W
    exact_mod_cast card_filter_add_card_filter_not (s:=s) (fun i => a i=x)
  have upper : (∑ i ∈ W,a i) ≤ (W.card:ℤ)*p := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=W)
      (fun i hi => ht i (mem_filter.mp hi).1)
  have pp := h.swap.card_pos.le.trans (h.side_le ht)
  have width := mul_le_mul_of_nonneg_right (show (W.card:ℤ) ≤ r-s.card by omega) pp
  have mass : K s a x*x+(∑i∈W,a i)=P := h.sum_other x
  rw [sum_F]
  linarith only [mass,width,inc,nn,big,upper]
end Cop30
end
end

section
namespace Cop30
open Finset
open scoped Classical

def ReachRule : Prop := ∀ {α : Type} (U : Finset α) (f : α → ℤ) (x r h t d : ℤ)
    (_hx : 0<x) (_hr : 0<r) (_hh : r<2*h) (_ht : 0<t) (_hd : 0≤d)
    (_hD : let R:=max r (2*d); R≤2*h ∧ 2*d < (2*h+2-R)*x)
    (_total : (∑ i∈U,f i)=(h+t)*x) (_hf : ∀ i∈U,f i≤r)
    (_free : ∀ T⊆U,T.Nonempty→x ∣ ∑ i∈T,f i→0≤∑ i∈T,f i→h*x<∑ i∈T,f i)
    (z : ℤ) (_hz : ¬ x ∣ z),
    ∃ X ⊆ U, (∑ i∈X,f i) ≡ z [ZMOD x] ∧ d<∑ i∈X,f i ∧ (∑ i∈X,f i) ≤ (h+t)*x

/-- A negative residue-zero subset closest to zero admits an exchange
    whose sum is less negative, unless a forbidden intermediate sum
    occurs first. Every remaining negative term is nonzero mod x. -/
theorem regular (reach : ReachRule) {α : Type} (s : Finset α) (f : α → ℤ)
    (x r h d : ℤ) (hx : 0<x) (hr : 0<r) (hh : r<2*h) (hd : 0≤d)
    (hD : let R:=max r (2*d); R≤2*h ∧ 2*d < (2*h+2-R)*x)
    (sum : (∑ i∈s,f i)=h*x) (hf : ∀ i∈s,f i≤r)
    (neg : ∀ i∈s, f i < 0 → -f i ≤ d+x ∧ ¬ x ∣ -f i)
    (bar : ∀ T⊆s, x ∣ ∑ i∈T,f i → 0 ≤ ∑ i∈T,f i → (∑ i∈T,f i) ≤ h*x → T=∅ ∨ T=s) :
    ∀ T⊆s, x ∣ ∑ i∈T,f i → T=∅ ∨ T=s := by
  let S := fun X : Finset α => ∑ i∈X,f i
  have pos : ∀ T⊆s, x ∣ S T → 0 ≤ S T := by
    intro T hs hv
    by_contra! bad
    let B := s.powerset.filter (fun X => x ∣ S X ∧ S X < 0)
    have ne : B.Nonempty := ⟨T,mem_filter.mpr ⟨mem_powerset.mpr hs,hv,bad⟩⟩
    obtain ⟨L,hL,hl⟩ := B.exists_max_image S ne
    obtain ⟨hls,hld,hn⟩ := mem_filter.mp hL
    have ls : L ⊆ s := mem_powerset.mp hls
    have opt (Z : Finset α) (hz : Z ⊆ s) (dz : x ∣ S Z) (nz : S Z<0) : S Z ≤ S L :=
      hl Z (mem_filter.mpr ⟨mem_powerset.mpr hz,dz,nz⟩)
    obtain ⟨c,hc⟩ := hld
    let t := -c
    have et : S L = -(t*x) := by rw [hc];unfold t;ring
    have ht : 0<t := pos_of_mul_pos_left (by omega : 0<t*x) hx.le
    let U := s \ L
    have su : U ⊆ s := sdiff_subset
    have total : S U = (h+t)*x := by
      have e : S U + S L = h*x := (sum_sdiff (f:=f) ls).trans sum
      rw [add_mul]
      omega
    have ex : ∃ i∈L, f i<0 := by
      by_contra! nope
      exact hn.not_ge (sum_nonneg nope)
    obtain ⟨i,hi,hneg⟩ := ex
    obtain ⟨sz,nd⟩ := neg i (ls hi) hneg
    have free (Z : Finset α) (hz : Z⊆U) (nz : Z.Nonempty) (dz : x ∣ S Z)
        (ez : 0 ≤ S Z) : h*x<S Z := by
      by_contra! no
      have eq := (bar Z (hz.trans su) dz ez no).resolve_left nz.ne_empty
      exact (mem_sdiff.mp (hz (eq.symm ▸ ls hi))).2 hi
    obtain ⟨X,hX,hmod,bot,top⟩ := reach U f x r h t d hx hr hh ht hd hD total
      (fun j hj => hf j (su hj)) free (-f i) nd
    have nx : i ∉ X := fun g => (mem_sdiff.mp (hX g)).2 hi
    let Z := insert i X
    have ze : S Z = f i + S X := sum_insert nx
    have dz : x ∣ S Z := by
      have hh' := Int.modEq_iff_dvd.mp hmod.symm
      rw [sub_neg_eq_add] at hh'
      rw [ze,add_comm]
      exact hh'
    have zs : Z ⊆ s := insert_subset (ls hi) (hX.trans su)
    have sn : Z ≠ s := by
      intro eq
      have el : L = {i} := by
        exact Subset.antisymm (fun j hj => mem_singleton.mpr
          ((mem_insert.mp (show j∈Z from eq.symm ▸ ls hj)).resolve_right
            (fun hh' => (mem_sdiff.mp (hX hh')).2 hj))) (singleton_subset_iff.mpr hi)
      apply nd
      rw [el] at hc
      unfold S at hc
      rw [sum_singleton] at hc
      exact dvd_neg.mpr ⟨c,hc⟩
    change d < S X at bot
    change S X ≤ (h+t)*x at top
    have a : S L < S Z := by
      have := mul_le_mul_of_nonneg_right (show 1≤t by omega) hx.le
      rw [one_mul] at this
      omega
    have b : S Z ≤ h*x → False := by
      intro bz
      have ge : 0≤S Z := le_of_not_gt fun he => a.not_ge (opt Z zs dz he)
      exact (bar Z zs dz ge bz).elim (insert_nonempty _ _).ne_empty sn
    have eq : S (s \ Z) + S Z = h*x := (sum_sdiff (f:=f) zs).trans sum
    have div : x ∣ S (s \ Z) := by rw [eq_sub_of_add_eq eq];exact dvd_sub (dvd_mul_left _ _) dz
    have large : h*x < S Z := lt_of_not_ge b
    have le := opt (s \ Z) sdiff_subset div (by omega)
    rw [add_mul] at top
    omega
  intro T hs hdv
  have ge := pos T hs hdv
  have hh' : S (s \ T) + S T = h*x := (sum_sdiff (f:=f) hs).trans sum
  have dv : x ∣ S (s \ T) := by rw [eq_sub_of_add_eq hh']; exact dvd_sub (dvd_mul_left _ _) hdv
  have dn := pos (s \ T) sdiff_subset dv
  exact bar T hs hdv ge (show S T ≤ h*x by omega)

end Cop30
end

section
namespace Cop30
open Finset
open scoped Classical

lemma cut {α : Type} [DecidableEq α] (S V : Finset α) (f : α → ℤ) (x h t : ℤ)
    (hs : V ⊆ S) (hv : (∑ i∈V,f i) = -(t*x)) (ht : t*x < h*x)
    (bar : ∀ T⊆S, x ∣ ∑ i∈T,f i → 0 ≤ ∑ i∈T,f i → (∑ i∈T,f i) ≤ h*x → T=∅ ∨ T=S) :
    ∀ T⊆S \ V, x ∣ ∑ i∈T,f i → 0 ≤ ∑ i∈T,f i → (∑ i∈T,f i) ≤ (h+t)*x →
      T=∅ ∨ T=S \ V := by
  intro T hs' dv lo hi
  have ts := hs'.trans sdiff_subset
  by_cases small : (∑ i∈T,f i) ≤ h*x
  · exact (bar T ts dv lo small).imp id fun he =>
      Subset.antisymm hs' (sdiff_subset.trans he.symm.subset)
  have dis : Disjoint T V := disjoint_left.mpr fun _ hg => (mem_sdiff.mp (hs' hg)).2
  have eq : (∑ i∈T ∪ V,f i) = (∑ i∈T,f i)-t*x := by
    rw [sum_union dis,hv,sub_eq_add_neg]
  have dv' : x ∣ ∑ i∈T ∪ V,f i := by rw [eq];exact dvd_sub dv (dvd_mul_left _ _)
  rw [add_mul] at hi
  rcases bar _ (union_subset ts hs) dv' (by omega) (by omega) with he|he
  · exact Or.inl (eq_empty_of_forall_notMem fun i ht =>
      notMem_empty i (he ▸ mem_union_left V ht))
  right
  apply Subset.antisymm hs'
  intro i hi
  exact (mem_union.mp (show i ∈ T ∪ V from he.symm ▸ (mem_sdiff.mp hi).1)).resolve_right
    (mem_sdiff.mp hi).2

variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ}
    {b : κ → ℤ} {P p r x : ℤ}

theorem Irr.core (h : Irr s u a b P) (reach : ReachRule)
    (ha : ∀ i∈s,a i≤p) (hb : ∀ j∈u,b j≤r)
    (hx : 0<x) (xp : x≤p) (hr : 0<r)
    (heavy : 2*(s.card:ℤ) ≤ r+K s a x) (big : 2*(r-s.card)*p < P)
    (hk : r<2*K s a x)
    (room : let R:=max r (2*(p-x)); R≤2*K s a x ∧ 2*(p-x)<(2*K s a x+2-R)*x) :
    ∃ U : Finset (ι ⊕ κ), ∃ t : ℤ, U.toLeft ⊆ s ∧ U.toRight=u ∧
      (∑ w ∈ U,F a b w) = (K s a x+t)*x ∧
      (∀ Z ⊆ U, x ∣ ∑ w ∈ Z,F a b w → Z=∅ ∨ Z=U) ∧
      (s.card:ℤ) ≤ K s a x+t+U.toLeft.card ∧
      (∀ i ∈ s, i ∉ U.toLeft → x ∣ a i) := by
  let S := G s u a x
  let V := S.filter (fun i => F a b i<0 ∧ x ∣ F a b i)
  let U := S \ V
  have hv : V ⊆ S := filter_subset _ _
  have vu : U ⊆ S := sdiff_subset
  have dv : x ∣ ∑ w ∈ V,F a b w := dvd_sum fun _ hw => (mem_filter.mp hw).2.2
  obtain ⟨d,ed⟩ := dv
  let t := -d
  have sumV : (∑ w ∈ V,F a b w) = -(t*x) := by rw [ed];unfold t;ring
  have size : (V.card:ℤ) ≤ t := by
    have bound : (V.card:ℤ)*x ≤ ∑ w ∈ V,-F a b w := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun w hw => Int.le_of_dvd (neg_pos.mpr (mem_filter.mp hw).2.1)
        (dvd_neg.mpr (mem_filter.mp hw).2.2)
    rw [sum_neg_distrib,sumV,neg_neg] at bound
    exact le_of_mul_le_mul_right bound hx
  have t0 : 0≤t := by omega
  have tz : t*x < K s a x*x := by
    have := h.signed_lower ha heavy big hv
    rw [sumV] at this
    omega
  have sumU : (∑ w ∈ U,F a b w) = (K s a x+t)*x := by
    have e := sum_sdiff (f:=F a b) hv
    rw [sumV] at e
    change (∑ w ∈ U,F a b w) + -(t*x) = ∑ w ∈ G s u a x,F a b w at e
    rw [h.sum_G] at e
    rw [add_mul]
    omega
  have sl : U.toLeft ⊆ s := (subset_disjSum.mp vu).1.trans (filter_subset _ _)
  have sr : U.toRight = u := by
    refine Subset.antisymm (subset_disjSum.mp vu).2 ?_
    intro j hj
    apply mem_toRight.mpr
    have e : Sum.inr j ∈ S := inr_mem_disjSum.mpr hj
    refine mem_sdiff.mpr ⟨e,fun hw => ?_⟩
    exact (h.2.2.1 j hj).not_ge (le_of_lt (mem_filter.mp hw).2.1)
  have main : ∀ Z ⊆ U, x ∣ ∑ w ∈ Z,F a b w → Z=∅ ∨ Z=U := by
    have slk : let R := max r (2*(p-x)); R ≤ 2*(K s a x+t) ∧
        2*(p-x) < (2*(K s a x+t)+2-R)*x := by
      dsimp only at room ⊢
      exact ⟨by omega,room.2.trans_le (mul_le_mul_of_nonneg_right (by omega) hx.le)⟩
    refine regular reach U (F a b) x r (K s a x+t) (p-x) hx hr (by omega)
      (by omega) slk sumU ?_ ?_ (cut S V (F a b) x (K s a x) t hv sumV tz
        (fun _ hs dz lo hi => h.forbidden hx hs dz lo hi))
    · rintro (i|j) hw
      · have g := h.2.1 i (sl (mem_toLeft.mpr hw))
        change -a i ≤ r
        omega
      exact hb j (sr ▸ mem_toRight.mpr hw)
    · rintro (i|j) hw neg
      · have g := ha i (sl (mem_toLeft.mpr hw))
        refine ⟨by change -(-a i)≤p-x+x;omega,?_⟩
        intro hd
        exact (mem_sdiff.mp hw).2
          (mem_filter.mpr ⟨vu hw,neg,dvd_neg.mp hd⟩)
      exact ((h.2.2.1 j (sr ▸ mem_toRight.mpr hw)).not_ge neg.le).elim
  refine ⟨U,t,sl,sr,sumU,main,?_,?_⟩
  · have cu := card_toLeft_add_card_toRight (u:=U)
    rw [sr] at cu
    have cd : U.card + V.card = S.card := card_sdiff_add_card_eq_card hv
    have cg : S.card = (s.filter (fun i => a i ≠ x)).card + u.card := card_disjSum _ _
    have cs : (s.filter fun i => a i=x).card + (s.filter (fun i => a i ≠ x)).card = s.card :=
      card_filter_add_card_filter_not (s:=s) (fun i => a i=x)
    change (s.card:ℤ) ≤ ((s.filter fun i => a i=x).card:ℤ)+t+U.toLeft.card
    omega
  · intro i hi hn
    by_cases e : a i=x
    · exact e.symm ▸ dvd_refl _
    have w : Sum.inl i ∈ S := inl_mem_disjSum.mpr (mem_filter.mpr ⟨hi,e⟩)
    have v : Sum.inl i ∈ V := of_not_not fun h0 => hn (mem_toLeft.mpr
      (mem_sdiff.mpr ⟨w,h0⟩))
    exact dvd_neg.mp (mem_filter.mp v).2.2

end Cop30
end

section
namespace Cop30
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P : ℤ}

lemma Irr.rigid (h : Irr s u a b P) (hb : ∀ j ∈ u, b j = (s.card:ℤ))
    (X : Finset ι) (hx : X ⊆ s) (dv : (s.card:ℤ) ∣ (∑ i ∈ X,a i)) :
    X=∅ ∨ X=s := by
  obtain ⟨hp,ha,_,sa,sb,eq⟩ := h
  have hm : 0 < (s.card:ℤ) := by
    by_contra! hh
    have se : s=∅ := card_eq_zero.mp (by omega)
    rw [se,sum_empty] at sa
    omega
  have scale (Y : Finset κ) (hy : Y ⊆ u) :
      (∑ j ∈ Y,b j) = (s.card:ℤ)*Y.card := by
    rw [sum_congr rfl (fun j hj => hb j (hy hj)),sum_const,nsmul_eq_mul,mul_comm]
  obtain ⟨d,ed⟩ := dv
  have up : (∑ i ∈ X,a i) ≤ P := by
    rw [← sa]
    exact sum_le_sum_of_subset_of_nonneg hx fun i hi _ => (ha i hi).le
  have dn : 0 ≤ d := by
    have v : 0 ≤ ∑ i ∈ X,a i := sum_nonneg fun i hi => (ha i (hx hi)).le
    rw [ed] at v
    exact nonneg_of_mul_nonneg_right v hm
  have dh : d ≤ u.card := by
    rw [ed,← sb,scale u Subset.rfl] at up
    exact le_of_mul_le_mul_left up hm
  obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq (show d.toNat ≤ u.card by omega)
  have q : (∑ i ∈ X,a i) = ∑ j ∈ Y,b j := by
    rw [ed,scale Y hy,cy,Int.toNat_of_nonneg dn]
  exact (eq X hx Y hy q).imp And.left And.left

theorem Irr.constant (h : Irr s u a b P) (hb : ∀ j ∈ u, b j = (s.card:ℤ)) :
    ∃ z : ℤ, 0 < z ∧ z ≤ (s.card:ℤ) ∧ IsCoprime (s.card:ℤ) z ∧
      ∀ i ∈ s, ∃ d : ℤ, 0 ≤ d ∧ a i = z+d*(s.card:ℤ) := by
  have hs : s.Nonempty := by
    by_contra hh
    have x := h.2.2.2.1
    rw [not_nonempty_iff_eq_empty.mp hh,sum_empty] at x
    exact h.1.ne x
  let m : ℤ := s.card
  have hm : 0 < m := by unfold m;exact_mod_cast Finset.card_pos.mpr hs
  let f := fun X : Finset ι => (∑ i ∈ X,a i) % m
  let R := fun X : Finset ι => X.powerset.image f
  let U := (range s.card).image fun i : ℕ => (i:ℤ)
  have room : U.card ≤ s.card := card_image_le.trans (by rw [card_range])
  have inside (x : ℤ) : x % m ∈ U := by
    have lo := Int.emod_nonneg x hm.ne'
    have hi := Int.emod_lt_of_pos x hm
    exact mem_image.mpr ⟨(x % m).toNat,mem_range.mpr (by change x % m < (s.card:ℤ) at hi;omega),Int.toNat_of_nonneg lo⟩
  have subset (X) : R X ⊆ U := by
    intro z hz
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hz
    exact inside _
  have avoids (X Y : Finset ι) (xy : X ⊂ Y) (sy : Y ⊂ s) : f Y ∉ R X := by
    intro hh
    obtain ⟨A,hA,e⟩ := mem_image.mp hh
    have ax := mem_powerset.mp hA
    have ay := ax.trans xy.1
    have dv : m ∣ ∑ i ∈ Y \ A, a i := by
      rw [sum_sdiff_eq_sub ay]
      exact Int.modEq_iff_dvd.mp e
    rcases h.rigid hb (Y \ A) ((sdiff_subset).trans sy.1) dv with he|he
    · exact xy.2 ((sdiff_eq_empty_iff_subset.mp he).trans ax)
    · exact sy.2 (by rw [← he];exact sdiff_subset)
  have large (X : Finset ι) (hx : X ⊂ s) : X.card+1 ≤ (R X).card := by
    induction X using Finset.induction_on with
    | empty => simp [R]
    | @insert i X hn ih =>
      have xy : X ⊂ insert i X := ssubset_insert hn
      have inc : insert (f (insert i X)) (R X) ⊆ R (insert i X) := by
        rw [insert_subset_iff]
        refine ⟨mem_image.mpr ⟨_,mem_powerset.mpr Subset.rfl,rfl⟩,?_⟩
        exact image_subset_image (powerset_mono.mpr xy.1)
      have le := card_le_card inc
      rw [card_insert_of_notMem (avoids X _ xy hx)] at le
      rw [card_insert_of_notMem hn]
      have := ih (ssubset_trans xy hx)
      omega
  obtain ⟨i,hi⟩ := hs
  have eqall : R (s.erase i) = U := by
    refine eq_of_subset_of_card_le (subset _) ?_
    have := large _ (erase_ssubset hi)
    have := card_erase_add_one hi
    omega
  have common (j) (hj : j ∈ s) : a i ≡ a j [ZMOD m] := by
    by_cases e : i=j
    · rw [e]
    let A := (s.erase i).erase j
    have je : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm e,hj⟩
    have ie : i ∈ s.erase j := mem_erase.mpr ⟨e,hi⟩
    have ai : A ⊂ s.erase i := erase_ssubset je
    have aj : A ⊂ s.erase j := by unfold A;rw [erase_right_comm];exact erase_ssubset ie
    have same : f (s.erase i) = f (s.erase j) := by
      by_contra ne
      have ni := avoids _ _ ai (erase_ssubset hi)
      have nj := avoids _ _ aj (erase_ssubset hj)
      have inc : insert (f (s.erase i)) (insert (f (s.erase j)) (R A)) ⊆ U :=
        insert_subset (inside _) (insert_subset (inside _) (subset A))
      have le := (card_le_card inc).trans room
      rw [card_insert_of_notMem (by simpa only [mem_insert,not_or] using And.intro ne ni),
        card_insert_of_notMem nj] at le
      have low := large A (ssubset_trans ai (erase_ssubset hi))
      have ht : A.card+1=(s.erase i).card := card_erase_add_one je
      have := card_erase_add_one hi
      omega
    have d : (∑ z ∈ s.erase i,a z) ≡ (∑ z ∈ s.erase j,a z) [ZMOD m] := same
    have hh := d.sub_left (∑ z ∈ s,a z)
    rw [sum_erase_eq_sub hi,sum_erase_eq_sub hj,sub_sub_cancel,sub_sub_cancel] at hh
    exact hh
  let z := (a i-1) % m+1
  have zpos : 0 < z := by unfold z;have := Int.emod_nonneg (a i-1) hm.ne';omega
  have zle : z ≤ m := by unfold z;have := Int.emod_lt_of_pos (a i-1) hm;omega
  have split (j) (hj : j ∈ s) : ∃ d : ℤ, 0 ≤ d ∧ a j=z+d*m := by
    refine ⟨(a j-1)/m,Int.ediv_nonneg (by have := h.2.1 j hj;omega) hm.le,?_⟩
    have e : (a i-1) % m=(a j-1) % m := (common j hj).sub_right 1
    unfold z
    rw [e,mul_comm ((a j-1)/m)]
    have := Int.emod_add_mul_ediv (a j-1) m
    omega
  refine ⟨z,zpos,zle,?_,split⟩
  obtain ⟨X,hX,hf⟩ := mem_image.mp (show (1:ℤ) % m ∈ R (s.erase i) from eqall.symm ▸ inside 1)
  have xs : X ⊆ s := (mem_powerset.mp hX).trans (erase_subset i s)
  have div : m ∣ (1:ℤ) - ∑ j ∈ X,a j := Int.modEq_iff_dvd.mp hf
  have rem : m ∣ (∑ j ∈ X,a j) - (X.card:ℤ)*z := by
    rw [← nsmul_eq_mul,←sum_const,←sum_sub_distrib]
    refine Finset.dvd_sum fun j hj => ?_
    obtain ⟨d,_,ed⟩ := split j (xs hj)
    rw [ed,add_sub_cancel_left]
    exact dvd_mul_left m d
  obtain ⟨v,hv⟩ := dvd_add div rem
  refine ⟨v,(X.card:ℤ),?_⟩
  change v*m+(X.card:ℤ)*z=1
  rw [mul_comm v,←hv]
  ring
end Cop30
end

section
namespace Cop30
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ} {P p r : ℤ}

theorem Irr.at_least (h : Irr s u a b P) : ∃ j ∈ u, (s.card:ℤ) ≤ b j := by
  have hu : u.Nonempty := Finset.card_pos.mp (by have := h.swap.card_pos;omega)
  by_contra! bad
  have le := sum_lt_sum_of_nonempty hu bad
  rw [h.2.2.2.2.1,sum_const,nsmul_eq_mul,mul_comm] at le
  exact le.not_ge h.mass

theorem Irr.uniform_of_equal (h : Irr s u a b P) (ht : ∀ i ∈ s, a i ≤ p)
    (hp : p ≤ (s.card:ℤ)) (he : (s.card:ℤ)*u.card = P) :
    ∀ i ∈ s, a i = (u.card:ℤ) := by
  have same (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : a i = a j := by
    by_contra ne
    have le : 2*1 ≤ s.card := by
      have hs := card_le_card (insert_subset hi (singleton_subset_iff.mpr hj))
      have hij : i ≠ j := fun e => ne (congrArg a e)
      rw [card_pair hij] at hs
      exact hs
    have hb (k) (_hk : k ∈ s) : (s.filter fun l => a l=a k).card + 1 ≤ s.card := by
      apply Nat.succ_le_of_lt
      apply card_lt_card
      refine ⟨filter_subset _ _,?_⟩
      intro hs
      exact ne ((mem_filter.mp (hs hi)).2.trans (mem_filter.mp (hs hj)).2.symm)
    obtain ⟨K,hg,hc⟩ := rows s u a b p 1 h.2.1 ht le hb
    have e := h.cap K hg
    obtain ⟨j,hj,hb'⟩ := h.at_least
    have pz : 0 < (u.filter fun j => p ≤ b j).card :=
      Finset.card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hp.trans hb'⟩⟩
    rw [hc,one_mul,Nat.cast_add,Nat.cast_mul,he] at e
    omega
  intro i hi
  have eq := h.2.2.2.1
  rw [sum_congr rfl (fun j hj => same j hj i hi),sum_const,nsmul_eq_mul] at eq
  exact mul_left_cancel₀ h.card_pos.ne' (eq.trans he.symm)

theorem Irr.flat_box (h : Irr s u a b P) (ht : ∀ i ∈ s,a i ≤ p)
    (hb : ∀ j ∈ u,b j ≤ r) (hp : p ≤ (s.card:ℤ)) (he : (s.card:ℤ)*u.card = P) :
    Box s.card u.card p r P := by
  have h0 : Irr u s b a P := h.swap
  obtain ⟨z,_,_,hco,reps⟩ := h0.constant (h.uniform_of_equal ht hp he)
  obtain ⟨j,hj,hj'⟩ := h.at_least
  obtain ⟨d,_,eq⟩ := reps j hj
  refine ⟨u.card,b j,le_rfl,h.side_le ht,hj',hb j hj,?_,?_⟩
  · obtain ⟨f,g,e⟩ := hco
    refine ⟨f-g*d,g,?_⟩
    rw [eq]
    linarith only [e]
  · rw [← he,mul_comm]
    exact mul_le_mul_of_nonneg_left hj' h.swap.card_pos.le

theorem Box.weaken {m n t T : ℤ} (h : Box m n p r T) (ht : t ≤ T) : Box m n p r t := by
  obtain ⟨x,y,h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨x,y,h1,h2,h3,h4,h5,ht.trans h6⟩

def Goal (m n p r P : ℤ) :=
  Box m n p r P ∧ (m*n < P → Box m n p r (P+1) ∨ p=2 ∧ r=2 ∧ m=1 ∧ n=1 ∧ P=2)

theorem strong {m n : ℤ} (hb : Box m n p r (P+1)) : Goal m n p r P :=
  ⟨hb.weaken (by omega),fun _ => Or.inl hb⟩

theorem Goal.swap {m n : ℤ} (hg : Goal m n p r P) : Goal n m r p P := by
  refine ⟨hg.1.swap,fun h => ?_⟩
  rw [mul_comm] at h
  rcases hg.2 h with hb|⟨hp,hr,hm,hn,he⟩
  · exact Or.inl hb.swap
  · exact Or.inr ⟨hr,hp,hn,hm,he⟩

theorem Irr.short (h : Irr s u a b P) (ht : ∀ i ∈ s,a i ≤ p) (hb : ∀ j ∈ u,b j ≤ r)
    (hm : (s.card:ℤ) < p) (hr : p ≤ r) :
    Goal s.card u.card p r P := by
  have np := h.side_le ht
  have m := h.card_pos
  have n := h.swap.card_pos
  have pp : 0 < p := by omega
  have ub := h.upper ht
  have co : IsCoprime p (p-1) := ⟨1,-1,by ring⟩
  have hi : P ≤ p*(p-1) := ub.trans ((mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_left (by omega) pp.le))
  refine ⟨⟨p,p-1,np,le_rfl,by omega,by omega,co,hi⟩,fun gap => ?_⟩
  by_cases lt : P < p*(p-1)
  · exact Or.inl ⟨p,p-1,np,le_rfl,by omega,by omega,co,by omega⟩
  by_cases big : p < r
  · have hh := mul_lt_mul_of_pos_left (show p-1 < p+1 by omega) pp
    exact Or.inl ⟨p,p+1,np,le_rfl,by omega,by omega,⟨-1,1,by ring⟩,by omega⟩
  have eq : r=p := by omega
  subst r
  have ye := h.swap.upper hb
  have nm : (u.card:ℤ) < p := by
    by_contra! low
    have v := mul_le_mul_of_nonneg_left low m.le
    omega
  have xm : (s.card:ℤ) = p-1 :=
    le_antisymm (by omega) (le_of_mul_le_mul_right (by rw [mul_comm];omega) pp)
  have xn : (u.card:ℤ) = p-1 :=
    le_antisymm (by omega) (le_of_mul_le_mul_right (by rw [mul_comm];omega) pp)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<s.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<u.card by omega)
  have xa : a i=p := by
    by_contra ne
    have l := sum_lt_sum ht ⟨i,hi,lt_of_le_of_ne (ht i hi) ne⟩
    rw [h.2.2.2.1,sum_const,nsmul_eq_mul,xm,mul_comm] at l
    omega
  have xb : b j=p := by
    by_contra ne
    have l := sum_lt_sum hb ⟨j,hj,lt_of_le_of_ne (hb j hj) ne⟩
    rw [h.2.2.2.2.1,sum_const,nsmul_eq_mul,xn,mul_comm] at l
    omega
  have hh := h.2.2.2.2.2 {i} (singleton_subset_iff.mpr hi) {j}
    (singleton_subset_iff.mpr hj) (by rw [sum_singleton,sum_singleton,xa,xb])
  rcases hh with ⟨bad,_⟩|⟨e,_⟩
  · simp at bad
  have one : s.card=1 := by rw [←e,card_singleton]
  have two : p=2 := by omega
  right
  rw [two] at xm xn np lt ub ⊢
  omega
end Cop30
end

section
namespace Cop30

theorem binary (p : ℕ) (hp : 0<p) :
    ∃ x : ℤ, x ≤ p ∧ (p:ℤ) < 2*x ∧ ∀ y : ℤ, y % 2=1 → IsCoprime x y := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases ht : p=1
    · exact ⟨1,by omega,by omega,fun y _ => ⟨1,0,by ring⟩⟩
    obtain ⟨x,hx,hxx,hco⟩ := ih (p/2) (by omega) (by omega)
    exact ⟨2*x,by omega,by omega,fun y hy =>
      IsCoprime.mul_left (show IsCoprime 2 y from ⟨-(y/2),1,by omega⟩) (hco y hy)⟩

private theorem odd_slot (x m r : ℤ) (hx : 0<x) (ho : x % 2=1)
    (hc : x < 4*(r-m)) :
    ∃ y : ℤ, m ≤ y ∧ y ≤ r ∧ IsCoprime x y := by
  let k := (4*m)/x+1
  have lo : 4*m<k*x := by
    have e := Int.emod_add_mul_ediv (4*m) x
    have l := Int.emod_lt_of_pos (4*m) hx
    unfold k
    linarith
  have hi : k*x < 4*r := by
    have e := Int.emod_add_mul_ediv (4*m) x
    have l := Int.emod_nonneg (4*m) hx.ne'
    unfold k
    linarith
  let t := k*x
  have hh : 4*m<t ∧ t<4*r := ⟨lo,hi⟩
  have h2 : IsCoprime x 2 := ⟨1,-(x/2),by omega⟩
  have solve (y : ℤ) (hy : IsCoprime x (4*y-t)) : IsCoprime x y := by
    obtain ⟨a,b,e⟩ := hy
    refine ⟨a-b*k,4*b,?_⟩
    unfold t at e
    linarith only [e]
  by_cases h0 : t % 4=0
  · refine ⟨t/4+1,by omega,by omega,solve _ ?_⟩
    rw [show 4*(t/4+1)-t=4 by omega]
    exact h2.mul_right h2
  by_cases h1 : t % 4=1
  · refine ⟨t/4,by omega,by omega,solve _ ?_⟩
    rw [show 4*(t/4)-t= -1 by omega]
    exact ⟨0,-1,by ring⟩
  refine ⟨t/4+1,by omega,by omega,solve _ ?_⟩
  rcases (show 4*(t/4+1)-t=1 ∨ 4*(t/4+1)-t=2 by omega) with he|he
  · rw [he]
    exact ⟨0,1,by ring⟩
  · rw [he]
    exact h2

theorem half {m n p r P : ℤ} (hn : 0<n) (hnp : n<p) (hpm : p≤m)
    (hmr : m<r) (hl : m*n ≤ P) (half : 2*P ≤ m*p) :
    Box m n p r (P+1) := by
  have hm := (hn.trans hnp).trans_le hpm
  obtain ⟨x,hx,hxx,hco⟩ := binary p.toNat (by omega)
  have nx : n ≤ x := by
    apply le_of_mul_le_mul_left _ hm
    have k := mul_lt_mul_of_pos_left (show p < 2*x by omega) hm
    linarith only [half,k,hl]
  let y := if m % 2=1 then m else m+1
  have hy : m ≤ y ∧ y ≤ r ∧ y % 2=1 := by unfold y;split <;> omega
  refine ⟨x,y,nx,by omega,hy.1,hy.2.1,hco _ hy.2.2,?_⟩
  have lt : P < x*y := by
    have a := mul_lt_mul_of_pos_left (show p < 2*x by omega) hm
    have b := mul_le_mul_of_nonneg_left hy.1 (hn.trans_le nx).le
    linarith only [a,b,half]
  omega

theorem cheap {m n p r P : ℤ} (hn : 0<n) (hnp : n<p) (hpm : p≤m)
    (hmr : m<r) (hd : 3*r<4*m) (hl : m*n ≤ P) (hr : P≤n*r) (hu : P ≤ 2*(r-m)*p) :
    Box m n p r (P+1) := by
  have hp := hn.trans hnp
  have hm := hp.trans_le hpm
  by_cases hs : 2*P ≤ m*p
  · exact half hn hnp hpm hmr hl hs
  have len : m<4*(r-m) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [hu,hs]
  by_cases small : p<3
  · have small' : p≤2 := by omega
    have c : n=1 := by omega
    have p2 : p=2 := by omega
    rw [c,one_mul] at hr
    let y := if m % 2=1 then m else m+1
    have hy : m ≤ y ∧ y ≤ r ∧ y % 2=1 := by unfold y;split <;> omega
    exact ⟨2,y,by omega,by omega,hy.1,hy.2.1,⟨-(y/2),1,by omega⟩,by omega⟩
  let x := if p % 2=1 then p else p-1
  have hh : p-1≤x ∧ x≤p ∧ x % 2=1 := by unfold x;split <;> omega
  obtain ⟨y,hy,yr,co⟩ := odd_slot x m r (by omega) hh.2.2 (by omega)
  refine ⟨x,y,by omega,hh.2.1,hy,yr,co,?_⟩
  have lb := mul_le_mul_of_nonneg_left hy (show 0≤x by omega)
  have l1 := mul_lt_mul_of_pos_right (show 3*(r-m)<m by omega) hp
  have l2 := mul_le_mul_of_nonneg_left (show 2*p ≤ 3*x by omega) hm.le
  have lt : P < x*y := by linarith only [hu,lb,l1,l2]
  omega

end Cop30
end

section
namespace Cop30

private lemma closeTo (t : ℤ) : ∃ y : ℤ, t-2 ≤ 4*y ∧ 4*y ≤ t+8 ∧ IsCoprime (4*y-t) y := by
  have anyodd (y : ℤ) (ho : y % 2=1) (hd :
      4*y-t=2 ∨ 4*y-t= -2 ∨ 4*y-t=4 ∨ 4*y-t=8) : IsCoprime (4*y-t) y := by
    have a : IsCoprime (2:ℤ) y := ⟨-(y/2),1,by omega⟩
    have b : IsCoprime (4:ℤ) y := by exact a.mul_left a
    rcases hd with h|h|h|h <;> rw [h]
    · exact a
    · exact ⟨y/2,1,by omega⟩
    · exact b
    · exact a.mul_left b
  by_cases odd : t % 2=1
  · refine ⟨(t+1)/4,by omega,by omega,?_⟩
    rcases (show 4*((t+1)/4)-t=1 ∨ 4*((t+1)/4)-t= -1 by omega) with h|h
    · rw [h];exact ⟨1,0,by ring⟩
    · rw [h];exact ⟨-1,0,by ring⟩
  by_cases e : t % 8=4
  · refine ⟨2*(t/8)+3,by omega,by omega,anyodd _ (by omega) (by omega)⟩
  exact ⟨2*(t/8)+1,by omega,by omega,anyodd _ (by omega) (by omega)⟩

lemma bigWide (m p r : ℤ) (hm : 30 ≤ m) (hp : 0<p) (le : p≤m) (hr : 4*m≤3*r) :
    ∃ y, m<y ∧ y≤r ∧ IsCoprime p y := by
  let k := (4*m+2)/p+1
  have lo : 4*m+2 < k*p := by
    have a := Int.emod_add_mul_ediv (4*m+2) p
    have b := Int.emod_lt_of_pos (4*m+2) hp
    unfold k
    linarith
  have hi : k*p≤4*m+2+p := by
    have a := Int.emod_add_mul_ediv (4*m+2) p
    have b := Int.emod_nonneg (4*m+2) hp.ne'
    unfold k
    linarith
  obtain ⟨y,y0,y1,a,b,h⟩ := closeTo (k*p)
  refine ⟨y,by omega,by omega,-a*k,4*a+b,?_⟩
  linarith only [h]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1200000 in
lemma smallWide :
    ∀ m ∈ Finset.range 30, ∀ p ∈ Finset.range 30, p ≤ m → 2 ≤ p →
      m=3 ∧ p=2 ∨ m=7 ∧ p=6 ∨
      ∃ i ∈ Finset.range 11, 3*(m+1+i) ≤ 4*m+2 ∧ Nat.Coprime p (m+1+i) := by
  decide +kernel

theorem wide {m n p r P : ℤ} (hn : 0<n) (hnp : n<p) (hpm : p≤m)
    (hmr : 4*m≤3*r) (hm : P≤m*p) (hr : P≤n*r) : Box m n p r (P+1) := by
  have ok (y : ℤ) (lo : m<y) (hi : y≤r) (co : IsCoprime p y) : Box m n p r (P+1) := by
    refine ⟨p,y,hnp.le,le_rfl,lo.le,hi,co,?_⟩
    have a := mul_lt_mul_of_pos_right lo (hn.trans hnp)
    rw [mul_comm p]
    omega
  by_cases big : 30 ≤ m
  · obtain ⟨y,a,b,h⟩ := bigWide m p r big (by omega) hpm hmr
    exact ok y a b h
  rcases smallWide m.toNat (Finset.mem_range.mpr (by omega)) p.toNat (Finset.mem_range.mpr (by omega)) (by omega) (by omega) with a|a|⟨i,b,h,co⟩
  · obtain ⟨x,y⟩ := a
    have hp : p=2 := by omega
    have he : m=3 := by omega
    subst m p
    by_cases e : r=4
    · have en : n=1 := by omega
      subst r n
      exact ⟨2,3,by omega,by omega,by omega,by omega,⟨-1,1,by decide⟩,by omega⟩
    exact ok 5 (by omega) (by omega) ⟨-2,1,by decide⟩
  · obtain ⟨x,y⟩ := a
    have hp : p=6 := by omega
    have he : m=7 := by omega
    subst m p
    exact ⟨5,9,by omega,by omega,by omega,by omega,⟨2,-1,by decide⟩,by omega⟩
  · obtain ⟨x,ex⟩ := Int.mod_coprime co
    obtain ⟨y,ey⟩ := Int.modEq_iff_dvd.mp ex
    have hp : (p.toNat:ℤ)=p := by omega
    rw [hp] at ey
    exact ok ((m.toNat+1+i:ℕ):ℤ) (by omega) (by omega) ⟨x,y,by linarith only [ey]⟩

end Cop30
end

section
namespace Cop30
open Finset

def Hard : Prop := ∀ {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ}
    {b : κ → ℤ} {P p r x : ℤ},
    Irr s u a b P → (∀ i ∈ s,a i ≤ p) → (∀ j ∈ u,b j ≤ r) →
    (s.card:ℤ)*u.card < P → (u.card:ℤ)<p → p ≤ (s.card:ℤ) →
    (s.card:ℤ)<r → 3*r < 4*(s.card:ℤ) → 0<x → x≤p →
    2*(s.card:ℤ) ≤ r+K s a x → 2*(r-s.card)*p < P →
    Box s.card u.card p r (P+1)

variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ}
    {b : κ → ℤ} {P p r : ℤ}

theorem Irr.reduce (h : Irr s u a b P) (hard : Hard)
    (ht : ∀ i ∈ s,a i ≤ p) (hb : ∀ j ∈ u,b j ≤ r) (hpr : p≤r) :
    Goal s.card u.card p r P := by
  rcases lt_or_ge (s.card:ℤ) p with hm|hm
  · exact h.short ht hb hm hpr
  have mass := h.mass
  rcases mass.eq_or_lt with he|he
  · exact ⟨h.flat_box ht hb hm he,fun hg => (hg.ne he).elim⟩
  have ub := h.upper ht
  have vb := h.swap.upper hb
  have hm' := h.card_pos
  have hn' := h.swap.card_pos
  have hnp := lt_of_mul_lt_mul_left (he.trans_le ub) hm'.le
  have hmr : (s.card:ℤ)<r := lt_of_mul_lt_mul_left (by rw [mul_comm] at he; exact he.trans_le vb) hn'.le
  apply strong
  rcases le_or_gt (4*(s.card:ℤ)) (3*r) with c|c
  · exact wide hn' hnp hm c ub vb
  rcases le_or_gt P (2*(r-s.card)*p) with hc|hc
  · exact cheap hn' hnp hm hmr c mass vb hc
  obtain ⟨i,hi,heavy⟩ := h.heavy ht hb hm c
  exact hard h ht hb he hnp hm hmr c (h.2.1 i hi) (ht i hi) heavy hc

theorem Irr.apply_hard (h : Irr s u a b P) (hard : Hard)
    (ht : ∀ i ∈ s,a i ≤ p) (hb : ∀ j ∈ u,b j ≤ r) :
    (s.card:ℤ)*u.card ≤ P ∧ Goal s.card u.card p r P := by
  refine ⟨h.mass,?_⟩
  rcases le_total p r with hr|hr
  · exact h.reduce hard ht hb hr
  exact (h.swap.reduce hard hb ht hr).swap

end Cop30
end

section
namespace Cop30

theorem slack {m p r x k P : ℤ} (hp:0<p) (hpm:p≤m) (hmr:m<r)
    (hd:3*r<4*m) (hk:2*m≤r+k) (_hk':k≤m) (hx:0<x) (xp:x≤p)
    (h1:2*(r-m)*p<P) (h2:m*p<2*P) (h3:P≤k*x+(m-k)*p) :
    let d:=p-x
    let R:=max r (2*d)
    R≤2*k ∧ 2*d < (2*k+2-R)*x := by
  intro d R
  have hm : 0<m := by omega
  have kp : 0<k := by omega
  have dd : 0 ≤ d := sub_nonneg.mpr xp
  have eq : k*d = k*p-k*x := by unfold d; ring
  have half : 3*d < 2*p := by
    rcases le_total (4*(r-m)) m with low | high
    · have le := mul_le_mul_of_nonneg_right (show 3*m ≤ 4*k by omega) dd
      apply lt_of_mul_lt_mul_left _ hm.le
      linarith only [le,eq,h2,h3]
    · have le := mul_le_mul_of_nonneg_right (show 3*(m-2*(r-m)) ≤ 2*k by omega) hp.le
      apply lt_of_mul_lt_mul_left _ kp.le
      linarith only [le,eq,h1,h3]
  have hdx : d<k := by omega
  have hr : R ≤ 2*k-1 := max_le (by omega) (by omega)
  have ep : d=p-x := rfl
  refine ⟨by omega,?_⟩
  by_cases small : R≤2*k-2
  · have up := mul_le_mul_of_nonneg_right (show 4≤2*k+2-R by omega) hx.le
    omega
  have rr : R=r := max_eq_left (by
    by_contra! h
    have e : R=2*d := max_eq_right h.le
    omega)
  have up : 2*d<3*x := by
    by_cases sm : r-m=1
    · omega
    have le := mul_le_mul_of_nonneg_right (show 5*(m-2*(r-m)) ≤ 3*k by omega) hp.le
    apply lt_of_mul_lt_mul_left _ kp.le
    linarith only [le,h1,h3,eq,show k*d=k*(p-x) by rw [ep]]
  rw [show 2*k+2-R=3 by omega]
  exact up

end Cop30
end

section
noncomputable section
namespace Spacing29
open Finset
open scoped Classical
variable {α : Type}

/- A nonempty zero-sum block modulo d costs at most d units. A remainder
   with no such block costs strictly less. Keep the possible second
   digits of subset sums sharing the first digit of the current sum. -/
private theorem batch (s : Finset α) (w : α → ℤ) (cost : α → ℕ) (d r : ℕ)
    (hr : 0 < r)
    (h : ∀ a ⊆ s, a.Nonempty → ¬ ((d:ℤ)*r ∣ ∑ i ∈ a, w i))
    (hb : ∀ T ⊆ s, (∀ a ⊆ T, a.Nonempty → ¬ ((d:ℤ) ∣ ∑ i ∈ a, w i)) →
      (∑ i ∈ T, cost i) < d)
    (ha : ∀ T ⊆ s, T.Nonempty →
      (∀ a ⊆ T, a.Nonempty → ((d:ℤ) ∣ ∑ i ∈ a, w i) → a=T) →
      (∑ i ∈ T, cost i) ≤ d) :
    (∑ i ∈ s, cost i) < d*r := by
  let S := fun T : Finset α => ∑ i ∈ T, w i
  let R := fun T : Finset α => (Ico (0:ℤ) r).filter fun z =>
    ∃ b ⊆ T, ∃ k : ℤ, S b = S T % d + d*k ∧ k % r = z
  have hr' : (0:ℤ) < r := by omega
  have all (T : Finset α) : (S T / d) % r ∈ R T := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hr'.ne',
      Int.emod_lt_of_pos _ hr'⟩,T,Subset.rfl,S T/d,?_,rfl⟩
    exact (Int.emod_add_mul_ediv _ _).symm
  have drop (T A : Finset α) (hT : T ⊆ s) (hA : A ⊆ T) (hAn : A.Nonempty)
      (hAz : (d:ℤ) ∣ S A) : R (T \ A) ⊂ R T := by
    have he : S (T \ A) % d = S T % d := by
      apply Int.modEq_iff_dvd.mpr
      rw [show S T - S (T \ A) = S A by unfold S; rw [sum_sdiff_eq_sub hA,sub_sub_cancel]]
      exact hAz
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨hi,b,hb,k,hk,hz'⟩ := mem_filter.mp hz
      rw [he] at hk
      exact mem_filter.mpr ⟨hi,b,Subset.trans hb sdiff_subset,k,hk,hz'⟩
    · intro he'
      obtain ⟨_,b,hb,k,hk,hmod⟩ := mem_filter.mp (he' (all T))
      rw [he] at hk
      have hbt : b ⊆ T := Subset.trans hb sdiff_subset
      obtain ⟨i,hi⟩ := hAn
      have hn : (T \ b).Nonempty := ⟨i,mem_sdiff.mpr
        ⟨hA hi,fun hbi => (mem_sdiff.mp (hb hbi)).2 hi⟩⟩
      apply h (T \ b) (Subset.trans sdiff_subset hT) hn
      have hm : (r:ℤ) ∣ S T/d-k := Int.modEq_iff_dvd.mp hmod
      rw [sum_sdiff_eq_sub hbt]
      change (d:ℤ)*r ∣ S T-S b
      rw [hk,← sub_sub,show S T - S T % d = d*(S T/d) from
        sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ _).symm,← mul_sub]
      exact mul_dvd_mul_left _ hm
  have aux (T : Finset α) (hT : T ⊆ s) : (∑ i ∈ T, cost i) < d * (R T).card := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases hz : ∀ a ⊆ T, a.Nonempty → ¬ ((d:ℤ) ∣ ∑ i ∈ a, w i)
      · have hpos : 1 ≤ (R T).card := card_pos.mpr ⟨_,all T⟩
        exact (hb T hT hz).trans_le (by simpa only [mul_one] using Nat.mul_le_mul_left d hpos)
      push Not at hz
      obtain ⟨a,hat,han,hdiv⟩ := hz
      let W := T.powerset.filter fun a => a.Nonempty ∧ (d:ℤ) ∣ S a
      have hn : W.Nonempty :=
        ⟨a,mem_filter.mpr ⟨mem_powerset.mpr hat,han,hdiv⟩⟩
      obtain ⟨A,hAm,hmin⟩ := W.exists_min_image Finset.card hn
      obtain ⟨hat',hAn,hAz⟩ := mem_filter.mp hAm
      have hA : A ⊆ T := mem_powerset.mp hat'
      have hcost := ha A (Subset.trans hA hT) hAn (by
        intro b hba hbn hbz
        exact eq_of_subset_of_card_le hba (hmin b (mem_filter.mpr
          ⟨mem_powerset.mpr (Subset.trans hba hA),hbn,hbz⟩)))
      have hi := ih (T \ A) (sdiff_ssubset hA hAn) (Subset.trans sdiff_subset hT)
      have hc := Nat.succ_le_of_lt (card_lt_card (drop T A hT hA hAn hAz))
      rw [← sum_sdiff hA (f:=cost)]
      exact (Nat.add_lt_add_of_lt_of_le hi hcost).trans_le
        (by simpa only [Nat.mul_succ] using Nat.mul_le_mul_left d hc)
  have hcard : (R s).card ≤ r := by
    have hle : (R s).card ≤ (Ico (0:ℤ) r).card := card_le_card (filter_subset _ _)
    simpa only [Int.card_Ico,sub_zero,Int.toNat_natCast] using hle
  exact (aux s Subset.rfl).trans_le (Nat.mul_le_mul_left _ hcard)

theorem short (s : Finset α) (w : α → ℤ) (p : ℕ) (hp : 0 < p)
    (h : ∀ a ⊆ s, a.Nonempty → ¬ ((p:ℤ) ∣ ∑ i ∈ a, w i)) : s.card < p := by
  have H := batch s w (fun _ => 1) 1 p hp (by simpa using h) (by
    intro T _ ht
    have h0 : ¬T.Nonempty := fun hn => ht T Subset.rfl hn (by simp)
    simp [not_nonempty_iff_eq_empty.mp h0]) (by
    intro T _ ht hmin
    obtain ⟨i,hi⟩ := ht
    have he := hmin {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _) (by simp)
    rw [← he]
    simp)
  simpa using H

theorem heavy (s : Finset α) (w : α → ℤ) (p d : ℕ)
    (hp : 0 < p) (hd : 1 < d) (hdp : d ∣ p)
    (h : ∀ a ⊆ s, a.Nonempty → ¬ ((p:ℤ) ∣ ∑ i ∈ a, w i)) :
    (s.filter fun i => (d:ℤ) ∣ w i).card + s.card < p := by
  let cost := fun i => (if (d:ℤ) ∣ w i then 1 else 0) + 1
  have eq (T : Finset α) : (∑ i ∈ T, cost i) =
      (T.filter fun i => (d:ℤ) ∣ w i).card + T.card := by
    simp [cost,sum_add_distrib]
  have low (T : Finset α) (ht : ∀ a ⊆ T, a.Nonempty → ¬ ((d:ℤ) ∣ ∑ i ∈ a, w i)) :
      (∑ i ∈ T,cost i) < d := by
    have hz : T.filter (fun i => (d:ℤ) ∣ w i) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi hdi
      exact ht {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _) (by simpa using hdi)
    rw [eq,hz,card_empty,zero_add]
    exact short T w d (by omega) ht
  obtain ⟨r,rfl⟩ := hdp
  have hr : 0 < r := Nat.pos_of_mul_pos_left hp
  rw [← eq]
  refine batch s w cost d r hr (by simpa only [Nat.cast_mul] using h)
    (fun T _ => low T) ?_
  intro T _ hT ht
  obtain ⟨i,hi⟩ := hT
  by_cases hdi : (d:ℤ) ∣ w i
  · have he := ht {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _) (by simpa using hdi)
    rw [← he,sum_singleton]
    simp only [cost,ite_eq_left hdi]
    omega
  have hz : ∀ a ⊆ T.erase i, a.Nonempty → ¬ ((d:ℤ) ∣ ∑ j ∈ a, w j) := by
    intro a ha han hd'
    have he := ht a (Subset.trans ha (erase_subset _ _)) han hd'
    exact notMem_erase _ _ (ha (he.symm ▸ hi))
  have hrest := low _ hz
  rw [← add_sum_erase T cost hi]
  simp only [cost,ite_eq_right hdi] at *
  omega

end Spacing29
end
end

section
namespace Spacing29
open Finset
variable {α : Type}

theorem pick_pair (H : Finset α) (r : α → ℤ) (k : ℕ)
    (hh : 2*(k+1) ≤ H.card)
    (hmax : ∀ i ∈ H, (H.filter fun j => r j = r i).card ≤ k+1) :
    ∃ x ∈ H, ∃ y ∈ H, r x ≠ r y ∧
      ∃ R ⊆ H, x ∉ R ∧ y ∉ R ∧ 2*k ≤ R.card ∧
      ∀ i ∈ R, (R.filter fun j => r j = r i).card ≤ k := by
  classical
  obtain ⟨U,hu,cu⟩ := exists_subset_card_eq hh
  let C := fun i => U.filter fun j => r j = r i
  have bound (i) (hi : i ∈ U) : (C i).card ≤ k+1 :=
    (card_le_card (filter_subset_filter (fun j => r j = r i) hu)).trans (hmax i (hu hi))
  have hne : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,mx⟩ := U.exists_max_image (fun i => (C i).card) hne
  have bx := bound x hx
  have hv : (U \ C x).Nonempty := by
    obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
      (show (C x).card < U.card by omega)
    exact ⟨j,mem_sdiff.mpr ⟨hj,hj'⟩⟩
  obtain ⟨y,hv',my⟩ := (U \ C x).exists_max_image (fun i => (C i).card) hv
  obtain ⟨hy,hyx⟩ := mem_sdiff.mp hv'
  have hxy : r x ≠ r y := fun e => hyx (mem_filter.mpr ⟨hy,e.symm⟩)
  have ne : y ≠ x := fun e => hxy (congrArg r e.symm)
  let R := (U.erase x).erase y
  have hy' : y ∈ U.erase x := mem_erase.mpr ⟨ne,hy⟩
  have rsub : R ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have nx : x ∉ R := fun h => notMem_erase x U (mem_erase.mp h).2
  have ny : y ∉ R := notMem_erase _ _
  refine ⟨x,hu hx,y,hu hy,hxy,R,rsub.trans hu,nx,ny,?_,?_⟩
  · have e₁ := card_erase_add_one hx
    have e₂ : R.card+1 = (U.erase x).card := card_erase_add_one hy'
    omega
  intro i hi
  let D := R.filter fun j => r j = r i
  have ds : D ⊆ C i := filter_subset_filter _ rsub
  have bi := bound i (rsub hi)
  have smaller (j) (hj : j ∈ U) (nj : j ∉ R) (ej : r j = r i) : D.card ≤ k := by
    have lt : D ⊂ C i := ⟨ds,fun h => nj (mem_filter.mp (h (mem_filter.mpr ⟨hj,ej⟩))).1⟩
    have := card_lt_card lt
    omega
  by_cases ex : r x = r i
  · exact smaller x hx nx ex
  by_cases ey : r y = r i
  · exact smaller y hy ny ey
  have ix : i ∉ C x := fun h => ex (mem_filter.mp h).2.symm
  have iy : i ∉ C y := fun h => ey (mem_filter.mp h).2.symm
  have hmx : (C i).card ≤ (C x).card := mx i (rsub hi)
  have hmy : (C i).card ≤ (C y).card := my i (mem_sdiff.mpr ⟨rsub hi,ix⟩)
  have dis : Disjoint (C x) (C y) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    exact hxy ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hj').2)
  have hlt : C x ∪ C y ⊂ U := by
    refine ⟨union_subset (filter_subset _ _) (filter_subset _ _),?_⟩
    intro h
    exact (mem_union.mp (h (rsub hi))).elim ix iy
  have both := card_lt_card hlt
  rw [card_union_of_disjoint dis] at both
  change D.card ≤ k
  have cd := card_le_card ds
  omega

end Spacing29
end

section
noncomputable section
namespace Spacing29
open Finset
open scoped Classical
variable {α : Type} {s U V : Finset α} {p : ℕ} {w : α → ℤ}

private def valueP (w : α → ℤ) (p : ℕ) (U : Finset α) := (∑ i ∈ U, w i) % (p:ℤ)
private def seenP (w : α → ℤ) (p : ℕ) (U : Finset α) :=
  (U.powerset.filter (fun a => a ≠ U)).image (valueP w p)

private lemma seenP_step (w : α → ℤ) (p : ℕ) (hu : U ⊂ V) :
    insert (valueP w p U) (seenP w p U) ⊆ seenP w p V := by
  intro x hx
  rcases mem_insert.mp hx with he|he
  · exact mem_image.mpr ⟨U,mem_filter.mpr ⟨mem_powerset.mpr hu.1,fun e =>
      hu.2 (by rw [e])⟩,he.symm⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  have hs := mem_powerset.mp (mem_filter.mp ha).1
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_powerset.mpr (hs.trans hu.1),
    fun e => hu.2 (e ▸ hs)⟩,rfl⟩

private lemma seenP_fresh
    (hz : ∀ a ⊆ s, a.Nonempty → a ≠ s → valueP w p a ≠ 0)
    (hu : U ⊂ s) : valueP w p U ∉ seenP w p U := by
  intro h
  obtain ⟨a,ha,he⟩ := mem_image.mp h
  obtain ⟨ha',hneq⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp ha'
  have lt : a ⊂ U := ⟨hs,fun e => hneq (Subset.antisymm hs e)⟩
  obtain ⟨i,hi,hn⟩ := Finset.exists_of_ssubset lt
  apply hz (U \ a) (Subset.trans sdiff_subset hu.1) ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩
    (fun e => hu.2 (e ▸ (show U \ a ⊆ U from sdiff_subset)))
  unfold valueP
  rw [sum_sdiff_eq_sub hs]
  exact Int.dvd_iff_emod_eq_zero.mp (Int.modEq_iff_dvd.mp he)

private lemma seenP_many
    (hz : ∀ a ⊆ s, a.Nonempty → a ≠ s → valueP w p a ≠ 0)
    (S : Finset α) (hS : S ⊆ s) (H : Finset α) (k : ℕ)
    (hs : H ⊆ S) (hh : 2*k ≤ H.card)
    (hm : ∀ i ∈ H, (H.filter fun j => w j % (p:ℤ) = w i % (p:ℤ)).card ≤ k) :
    S.card + k ≤ (seenP w p S).card := by
  induction S using Finset.strongInductionOn generalizing H k with
  | _ S ih =>
    have lift {a : Finset α} (h : a ⊂ S) : a ⊂ s :=
      ⟨h.1.trans hS,fun e => h.2 (hS.trans e)⟩
    cases k with
    | zero =>
      by_cases h : S.Nonempty
      · obtain ⟨i,hi⟩ := h
        have lt := erase_ssubset hi
        have h₀ := ih (S.erase i) lt (lt.1.trans hS) ∅ 0 (empty_subset _)
          (by simp) (by simp)
        have h₁ := card_le_card (seenP_step w p lt)
        rw [card_insert_of_notMem (seenP_fresh hz (lift lt))] at h₁
        have h₂ := card_erase_add_one hi
        omega
      · rw [not_nonempty_iff_eq_empty.mp h]
        simp
    | succ k =>
      obtain ⟨i,hi,j,hj,ne,R,rh,ni,nj,cr,mr⟩ := pick_pair H
        (fun i => w i % (p:ℤ)) k hh hm
      let X := S.erase i
      let Y := S.erase j
      let D := X.erase j
      have ji : j ≠ i := fun e => ne (by rw [e])
      have hX : X ⊂ S := erase_ssubset (hs hi)
      have hY : Y ⊂ S := erase_ssubset (hs hj)
      have jx : j ∈ X := mem_erase.mpr ⟨ji,hs hj⟩
      have dx : D ⊂ X := erase_ssubset jx
      have dy : D ⊂ Y := by
        refine ⟨?_,?_⟩
        · intro a ha
          exact mem_erase.mpr ⟨(mem_erase.mp ha).1,hX.1 (mem_erase.mp ha).2⟩
        · intro h
          exact notMem_erase i S (dx.1 (h (mem_erase.mpr ⟨Ne.symm ji,hs hi⟩)))
      have ds : D ⊂ S := ⟨dx.1.trans hX.1,fun e => hX.2 (e.trans dx.1)⟩
      have rd : R ⊆ D := by
        intro a ha
        exact mem_erase.mpr ⟨fun e => nj (e ▸ ha),mem_erase.mpr
          ⟨fun e => ni (e ▸ ha),hs (rh ha)⟩⟩
      have lower := ih D ds (lift ds).1 R k rd cr mr
      have neq : valueP w p X ≠ valueP w p Y := by
        intro he
        have eq : (∑ z ∈ X, w z) + w i ≡ (∑ z ∈ Y, w z) + w j [ZMOD (p:ℤ)] := by
          unfold X Y
          rw [sum_erase_add _ _ (hs hi),sum_erase_add _ _ (hs hj)]
        exact ne (Int.ModEq.add_left_cancel he eq)
      let W := insert (valueP w p D) (seenP w p D)
      have wx : W ⊆ seenP w p X := seenP_step w p dx
      have wy : W ⊆ seenP w p Y := seenP_step w p dy
      have nx : valueP w p X ∉ W := fun h => seenP_fresh hz (lift hX) (wx h)
      have ny : valueP w p Y ∉ W := fun h => seenP_fresh hz (lift hY) (wy h)
      have sub : insert (valueP w p X) (insert (valueP w p Y) W) ⊆ seenP w p S := by
        intro z hz'
        rcases mem_insert.mp hz' with e|h
        · exact seenP_step w p hX (mem_insert.mpr (Or.inl e))
        rcases mem_insert.mp h with e|h'
        · exact seenP_step w p hY (mem_insert.mpr (Or.inl e))
        exact seenP_step w p hX (mem_insert_of_mem (wx h'))
      have last := card_le_card sub
      have fresh : valueP w p X ∉ insert (valueP w p Y) W :=
        fun h => (mem_insert.mp h).elim neq nx
      rw [card_insert_of_notMem fresh,card_insert_of_notMem ny] at last
      have cw : W.card = (seenP w p D).card+1 := card_insert_of_notMem (seenP_fresh hz (lift ds))
      have cx : X.card+1 = S.card := card_erase_add_one (hs hi)
      have cd : D.card+1 = X.card := card_erase_add_one jx
      omega

theorem pairs {α : Type} (s H : Finset α) (w : α → ℤ) (B : Finset ℤ) (p k : ℕ)
    (hp : 0 < p) (hB : ∀ b ∈ B, 0 ≤ b ∧ b < (p:ℤ)) (hz : (0:ℤ) ∈ B)
    (ha : ∀ a ⊆ s, a.Nonempty → a ≠ s → (∑ i ∈ a,w i) % (p:ℤ) ∉ B)
    (hs : H ⊆ s) (hh : 2*k ≤ H.card)
    (hmax : ∀ i ∈ H, (H.filter fun j => w j % (p:ℤ) = w i % (p:ℤ)).card ≤ k) :
    s.card + B.card + k ≤ p+1 := by
  have h₀ : ∀ a ⊆ s, a.Nonempty → a ≠ s → valueP w p a ≠ 0 :=
    fun a h e f eq => ha a h e f (by change valueP w p a ∈ B; rw [eq]; exact hz)
  have lo := seenP_many h₀ s Subset.rfl H k hs hh hmax
  let V := seenP w p s
  have dis : Disjoint (V.erase 0) B := by
    refine disjoint_left.mpr ?_
    intro x hx hb
    obtain ⟨hn,hv⟩ := mem_erase.mp hx
    obtain ⟨a,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨hsub,hne⟩ := mem_filter.mp hu
    have hpos : a.Nonempty := by
      by_contra h
      apply hn
      simp [valueP,not_nonempty_iff_eq_empty.mp h]
    exact ha a (mem_powerset.mp hsub) hpos hne hb
  have hpp : 0 < (p:ℤ) := by omega
  have sub : V.erase 0 ∪ B ⊆ Ico (0:ℤ) p := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_erase.mp h).2
      exact mem_Ico.mpr ⟨Int.emod_nonneg _ hpp.ne',Int.emod_lt_of_pos _ hpp⟩
    · exact mem_Ico.mpr (hB _ h)
  have hi := card_le_card sub
  rw [card_union_of_disjoint dis,Int.card_Ico] at hi
  have er : V.card-1 ≤ (V.erase 0).card := pred_card_le_card_erase
  change s.card + k ≤ V.card at lo
  omega

end Spacing29
end
end

section
namespace Cop30
open Finset
variable {α : Type} {s : Finset α} {w : α → ℤ} {p : ℕ}

private theorem divisor_one (hp : 0<p) (hs : s.Nonempty)
    (hm : ∀ t ⊆ s,t.Nonempty → (p:ℤ) ∣ ∑ i ∈ t,w i → t=s)
    (d : ℕ) (hd : 1<d) (hdp : d ∣ p) :
    (s.filter (fun i => (d:ℤ) ∣ w i)).card + s.card ≤ p := by
  classical
  have skip (l : α) (hl : l ∈ s) : ∀ t ⊆ s.erase l,t.Nonempty →
      ¬ ((p:ℤ) ∣ ∑ i ∈ t,w i) := by
    intro t ht hn he
    have eq := hm t (ht.trans (erase_subset _ _)) hn he
    exact notMem_erase l s (ht (eq.symm ▸ hl))
  by_cases all : ∀ i ∈ s,(d:ℤ) ∣ w i
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨q,hq⟩ := hdp
    have pos : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hp : 0 < d*q)
    have bound := Spacing29.short (s.erase i) (fun l => w l/(d:ℤ)) q pos (by
      intro t ht hn he
      apply skip i hi t ht hn
      have eq : (∑ l ∈ t,w l) = (d:ℤ) * ∑ l ∈ t,w l/(d:ℤ) := by
        rw [mul_sum]
        exact sum_congr rfl (fun l hl =>
          (Int.mul_ediv_cancel' (all _ (mem_erase.mp (ht hl)).2)).symm)
      rw [eq,hq,Nat.cast_mul]
      exact mul_dvd_mul_left _ he)
    have e := card_erase_add_one hi
    have hf := card_filter_le s (fun l => (d:ℤ) ∣ w l)
    have hdq := Nat.mul_le_mul_right q (show 2≤d by omega)
    omega
  push Not at all
  obtain ⟨i,hi,hnd⟩ := all
  have bound := Spacing29.heavy (s.erase i) w p d hp hd hdp (skip i hi)
  have e := card_erase_add_one hi
  have sub : s.filter (fun l => (d:ℤ) ∣ w l) ⊆
      (s.erase i).filter (fun l => (d:ℤ) ∣ w l) := by
    intro l hl
    obtain ⟨hl,hd⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => hnd (eq ▸ hd),hl⟩,hd⟩
  have h := card_le_card sub
  omega

theorem count_one (hp : 0<p) (hs : s.Nonempty)
    (hm : ∀ t ⊆ s,t.Nonempty → (p:ℤ) ∣ ∑ i ∈ t,w i → t=s)
    {y : ℤ} (hy : 0 ≤ y)
    (hmax : ∀ i ∈ s,y < w i → ¬ IsCoprime (p:ℤ) (w i)) :
    let k := p-s.card
    let H := s.filter (fun i => y<w i)
    s.card ≤ p ∧ H.card ≤ 2*k+1 ∧ (k=0 → ∀ i∈s, w i≤y) ∧
      (∀ d : ℕ, 1<d → d ∣ p → (s.filter (fun i => (d:ℤ) ∣ w i)).card ≤ k) := by
  classical
  intro k H
  have av : ∀ T ⊆ s,T.Nonempty → T ≠ s →
      (∑ l ∈ T,w l) % (p:ℤ) ∉ ({0} : Finset ℤ) := by
    intro T ht hn ne he
    exact ne (hm T ht hn (Int.dvd_iff_emod_eq_zero.mpr (mem_singleton.mp he)))
  have b (i : ℤ) (hi : i ∈ ({0} : Finset ℤ)) : 0 ≤ i ∧ i < (p:ℤ) := by
    rw [mem_singleton.mp hi]; omega
  have base : s.card ≤ p := by
    have h := Spacing29.pairs s ∅ w {0} p 0 hp b (by simp) av (empty_subset _)
      (by simp) (by simp)
    rw [card_singleton] at h
    omega
  have cnt (d : ℕ) (hd : 1<d) (hdp : d ∣ p) :
      (s.filter (fun i => (d:ℤ) ∣ w i)).card ≤ k := by
    have h := divisor_one hp hs hm d hd hdp
    unfold k
    omega
  have cap (i) (hi : i ∈ H) :
      (H.filter fun l => w l % (p:ℤ)=w i % (p:ℤ)).card ≤ k := by
    obtain ⟨his,hhi⟩ := mem_filter.mp hi
    let d := Nat.gcd p (w i).toNat
    have hdp : d ∣ p := Nat.gcd_dvd_left _ _
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdp hp
    have hne : d ≠ 1 := by
      intro he
      have co : Nat.Coprime p (w i).toNat := he
      obtain ⟨u,hu⟩ := Int.mod_coprime co
      obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hu
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ w i)] at hv
      exact hmax i his hhi ⟨u,v,by linarith only [hv]⟩
    have hdi : (d:ℤ) ∣ w i := by
      have hd : d ∣ (w i).toNat := Nat.gcd_dvd_right _ _
      have hc : (d:ℤ) ∣ ((w i).toNat:ℤ) := by exact_mod_cast hd
      rwa [Int.toNat_of_nonneg (by omega : 0 ≤ w i)] at hc
    have hdv : (d:ℤ) ∣ p := by exact_mod_cast hdp
    refine le_trans (card_le_card ?_) (cnt d (by omega) hdp)
    intro l hl
    obtain ⟨hlh,he⟩ := mem_filter.mp hl
    have eq : w l ≡ w i [ZMOD (p:ℤ)] := he
    exact mem_filter.mpr ⟨(mem_filter.mp hlh).1,(eq.of_dvd hdv).dvd_iff.mpr hdi⟩
  refine ⟨base,?_,?_,cnt⟩
  · by_contra! high
    have h := Spacing29.pairs s H w {0} p (k+1) hp b (by simp) av (filter_subset _ _)
      (by omega) (fun i hi => (cap i hi).trans (Nat.le_succ _))
    rw [card_singleton] at h
    unfold k at h
    omega
  · intro hk i hi
    by_contra! gt
    have his : i ∈ H := mem_filter.mpr ⟨hi,gt⟩
    have h := cap i his
    have pos : 0 < (H.filter fun l => w l % (p:ℤ)=w i % (p:ℤ)).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨his,rfl⟩⟩
    omega

end Cop30
end

section
namespace Cop30
open Finset

private theorem width_one (x r y : ℤ) (hx : 0<x) (hxy : x<y) (hy : y≤r)
    (hmax : ∀ t : ℤ, y<t → t≤r → ¬IsCoprime x t) :
    3*r < 4*y ∨ (x=2 ∧ y=3 ∧ r≤4) ∨ (x=6 ∧ y=7 ∧ r≤10) := by
  by_cases wide : 3*r < 4*y
  · exact Or.inl wide
  by_cases h1 : x=1
  · exact (hmax r (by omega) le_rfl ⟨1,0,by rw [h1]; ring⟩).elim
  by_cases big : 30 ≤ y
  · obtain ⟨t,ht,le,co⟩ := bigWide y x r big hx hxy.le (by omega)
    exact (hmax t ht le co).elim
  rcases smallWide y.toNat (mem_range.mpr (by omega)) x.toNat (mem_range.mpr (by omega))
      (by omega) (by omega) with h|h|⟨i,_,ht,co⟩
  · have ex : x=2 := by omega
    refine Or.inr (Or.inl ⟨ex,by omega,?_⟩)
    by_contra! hr
    exact hmax 5 (by omega) (by omega) ⟨-2,1,by rw [ex];decide⟩
  · have ex : x=6 := by omega
    refine Or.inr (Or.inr ⟨ex,by omega,?_⟩)
    by_contra! hr
    exact hmax 11 (by omega) (by omega) ⟨2,-1,by rw [ex];decide⟩
  · obtain ⟨u,hu⟩ := Int.mod_coprime co
    obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hu
    rw [Int.toNat_of_nonneg hx.le] at hv
    exact (hmax ((y.toNat+1+i:ℕ):ℤ) (by omega) (by omega) ⟨u,v,by linarith only [hv]⟩).elim

theorem oneblock_strong {α : Type} (s : Finset α) (w : α → ℤ) (x r y : ℤ)
    (hx : 0<x) (hr : x<r) (hy : y≤r) (_hcop : IsCoprime x y)
    (hmax : ∀ t : ℤ, y<t → t≤r → ¬IsCoprime x t)
    (hs : s.Nonempty) (hw : ∀ i∈s,w i≤r) (_hz : x ∣ ∑ i∈s,w i)
    (hm : ∀ t ⊆ s,t.Nonempty → x ∣ ∑ i∈t,w i → t=s) :
    (s.card:ℤ)≤x ∧ (∑ i∈s,w i)≤x*y ∧
    ((∑ i∈s,w i)=x*y → (s.card:ℤ)=x ∧ ∀ i∈s,w i=y) := by
  classical
  have hxy : x < y := by
    by_contra! h
    exact hmax (x+1) (by omega) (by omega) ⟨-1,1,by ring⟩
  have ex : (x.toNat:ℤ) = x := Int.toNat_of_nonneg hx.le
  obtain ⟨le,hcard,hzero,cnt⟩ := count_one (s:=s) (w:=w) (p:=x.toNat) (by omega) hs
    (by rw [ex]; exact hm) (y:=y) (by omega)
    (by rw [ex]; exact fun i hi hgt => hmax _ hgt (hw i hi))
  let k := x.toNat-s.card
  let H := s.filter (fun i => y<w i)
  have ek : (s.card:ℤ)+k=x := by unfold k;omega
  refine ⟨by omega,?_⟩
  by_cases hk : k=0
  · have eq : (s.card:ℤ)=x := by omega
    have ev : ∀ i ∈ s,w i≤y := hzero hk
    have ep : (∑ _i ∈ s,y) = x*y := by rw [sum_const,nsmul_eq_mul,eq]
    exact ⟨(sum_le_sum ev).trans_eq ep,fun h => ⟨eq,
      (sum_eq_sum_iff_of_le ev).mp (h.trans ep.symm)⟩⟩
  have bound : (∑ i ∈ s,w i) ≤ (s.card:ℤ)*y+H.card*(r-y) := by
    have hsum : (∑ i ∈ s,w i) ≤ ∑ i ∈ s,(y+if y < w i then r-y else 0) := by
      apply sum_le_sum
      intro i hi
      have := hw i hi
      split <;> omega
    rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hsum
    exact hsum
  have profit : (H.card:ℤ)*(r-y)<(k:ℤ)*y := by
    have kp : 0<(k:ℤ) := by omega
    change H.card ≤ 2*k+1 at hcard
    rcases width_one x r y hx hxy hy hmax with norm|⟨x2,y3,r4⟩|⟨x6,y7,r10⟩
    · have hb := mul_le_mul_of_nonneg_right
        (show (H.card:ℤ) ≤ 3*(k:ℤ) by omega) (sub_nonneg.mpr hy)
      have hl := mul_lt_mul_of_pos_left norm kp
      linarith only [hb,hl]
    · have h2 : (s.filter (fun i => (2:ℤ) ∣ w i)).card ≤ k := by
        simpa using cnt 2 (by decide) (by rw [x2]; decide)
      have sub : H ⊆ s.filter (fun i => (2:ℤ) ∣ w i) := by
        intro i hi
        obtain ⟨hi,gt⟩ := mem_filter.mp hi
        have := hw i hi
        exact mem_filter.mpr ⟨hi,by omega⟩
      have h := (card_le_card sub).trans h2
      have hb := mul_le_mul_of_nonneg_left (show r-y ≤ 1 by omega)
        (show 0 ≤ (H.card:ℤ) by omega)
      rw [y3] at hb ⊢
      omega
    · let A := s.filter (fun i => (2:ℤ) ∣ w i)
      let B := s.filter (fun i => (3:ℤ) ∣ w i)
      have h2 : A.card ≤ k := by simpa [A] using cnt 2 (by decide) (by rw [x6]; decide)
      have h3 : B.card ≤ k := by simpa [B] using cnt 3 (by decide) (by rw [x6]; decide)
      have sub : H ⊆ A ∪ B := by
        intro i hi
        obtain ⟨hi,gt⟩ := mem_filter.mp hi
        have := hw i hi
        have e : (2:ℤ) ∣ w i ∨ (3:ℤ) ∣ w i := by omega
        exact mem_union.mpr (e.imp (fun h => mem_filter.mpr ⟨hi,h⟩)
          (fun h => mem_filter.mpr ⟨hi,h⟩))
      have h := (card_le_card sub).trans (card_union_le A B)
      have hb := mul_le_mul_of_nonneg_left (show r-y ≤ 3 by omega)
        (show 0 ≤ (H.card:ℤ) by omega)
      rw [y7] at hb ⊢
      omega
  have strict : (∑ i∈s,w i)<x*y := by
    rw [←ek,add_mul]
    exact bound.trans_lt (add_lt_add_right profit _)
  exact ⟨strict.le,fun e => (strict.ne e).elim⟩

theorem oneblock {α : Type} (s : Finset α) (w : α → ℤ) (x r y : ℤ)
    (hx : 0<x) (hr : x<r) (hy : y≤r) (hcop : IsCoprime x y)
    (hmax : ∀ t : ℤ, y<t → t≤r → ¬IsCoprime x t)
    (hs : s.Nonempty) (hw : ∀ i∈s,w i≤r) (hz : x ∣ ∑ i∈s,w i)
    (hm : ∀ t ⊆ s,t.Nonempty → x ∣ ∑ i∈t,w i → t=s) :
    (s.card:ℤ)≤x ∧ (∑ i∈s,w i)≤x*y := by
  have h := oneblock_strong s w x r y hx hr hy hcop hmax hs hw hz hm
  exact ⟨h.1,h.2.1⟩

end Cop30
end

section
noncomputable section
namespace Cop30
open Finset
open scoped Classical
variable {ι κ : Type} {s : Finset ι} {u : Finset κ} {a : ι → ℤ} {b : κ → ℤ}
    {P x r y t : ℤ}

def raised (a : ι → ℤ) (b : κ → ℤ) (x : ℤ) :=
  Sum.elim (fun i => (-a i) % x) b

lemma sum_raised (a : ι → ℤ) (b : κ → ℤ) (x : ℤ) (Z : Finset (ι ⊕ κ)) :
    (∑ w ∈ Z, raised a b x w) =
      (∑ i ∈ Z.toLeft, (-a i) % x) + ∑ j ∈ Z.toRight,b j := by
  rw [← toLeft_disjSum_toRight (u:=Z),raised,sum_sumElim,toLeft_disjSum,toRight_disjSum]

lemma raised_diff (a : ι → ℤ) (b : κ → ℤ) (x : ℤ) (Z : Finset (ι ⊕ κ)) :
    (∑ w ∈ Z, raised a b x w) = (∑ w ∈ Z,F a b w) +
      ∑ i ∈ Z.toLeft, ((-a i) % x+a i) := by
  rw [sum_raised,sum_F,sum_add_distrib]
  omega

lemma lift_dvd (v x : ℤ) : x ∣ (-v) % x + v := by
  have h : (-v) ≡ (-v) % x [ZMOD x] := by rw [Int.ModEq,Int.emod_emod]
  simpa only [sub_neg_eq_add] using Int.modEq_iff_dvd.mp h

lemma raised_congr (a : ι → ℤ) (b : κ → ℤ) (x : ℤ) (Z : Finset (ι ⊕ κ)) :
    x ∣ (∑ w ∈ Z, raised a b x w) ↔ x ∣ ∑ w ∈ Z,F a b w := by
  have d : x ∣ ∑ i ∈ Z.toLeft, ((-a i) % x+a i) := dvd_sum fun _ _ => lift_dvd _ _
  rw [raised_diff]
  constructor
  · intro h
    simpa using dvd_sub h d
  · exact fun h => dvd_add h d

theorem Irr.lift_block (h : Irr s u a b P) (hx : 0<x) (hr : x<r) (hy : y≤r)
    (hcop : IsCoprime x y) (hmax : ∀ z : ℤ, y<z → z≤r → ¬IsCoprime x z)
    (hb : ∀ j ∈ u,b j≤r)
    {U : Finset (ι ⊕ κ)} (hl : U.toLeft ⊆ s) (hur : U.toRight=u)
    (sum : (∑ w ∈ U,F a b w) = (K s a x+t)*x)
    (minimal : ∀ Z ⊆ U, x ∣ ∑ w ∈ Z,F a b w → Z=∅ ∨ Z=U) :
    (u.card:ℤ) ≤ x ∧ P ≤ x*y ∧ K s a x+t+U.toLeft.card ≤ y ∧
      (P=x*y → (u.card:ℤ)=x ∧ U.toLeft=∅ ∧ ∀j∈u,b j=y) := by
  have hs : U.Nonempty := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < u.card by have := h.swap.card_pos; omega)
    exact ⟨Sum.inr j,mem_toRight.mp (by rwa [hur])⟩
  have hw : ∀ w ∈ U, raised a b x w ≤ r := by
    rintro (i|j) hw
    · exact (Int.emod_lt_of_pos (-a i) hx).le.trans hr.le
    · exact hb j (by rw [← hur];exact mem_toRight.mpr hw)
  have hz : x ∣ ∑ w ∈ U, raised a b x w := by
    rw [raised_congr,sum]
    exact dvd_mul_left _ _
  have hm : ∀ Z ⊆ U, Z.Nonempty → x ∣ ∑ w ∈ Z,raised a b x w → Z=U := by
    intro Z hZ hn hd
    exact (minimal Z hZ ((raised_congr a b x Z).mp hd)).resolve_left hn.ne_empty
  obtain ⟨size,bound,tight⟩ := oneblock_strong U (raised a b x) x r y hx hr hy
    hcop hmax hs hw hz hm
  have card := card_toLeft_add_card_toRight (u:=U)
  rw [hur] at card
  have mass : P ≤ ∑ w ∈ U,raised a b x w := by
    rw [sum_raised,hur,h.2.2.2.2.1]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => Int.emod_nonneg _ hx.ne')
  refine ⟨by omega,mass.trans bound,?_,?_⟩
  · have lower : (U.toLeft.card:ℤ)*x ≤ ∑ i ∈ U.toLeft, ((-a i) % x+a i) := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      exact Int.le_of_dvd (add_pos_of_nonneg_of_pos (Int.emod_nonneg _ hx.ne')
        (h.2.1 i (hl hi))) (lift_dvd _ _)
    apply le_of_mul_le_mul_right _ hx
    rw [raised_diff,sum,mul_comm x y] at bound
    rw [add_mul]
    omega
  · intro eq
    obtain ⟨size',constant⟩ := tight (le_antisymm bound (eq.symm.trans_le mass))
    have yx : x<y := by
      by_contra! low
      exact hmax (x+1) (by omega) (by omega) ⟨-1,1,by ring⟩
    have empty : U.toLeft=∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have e : (-a i) % x=y := constant (Sum.inl i) (mem_toLeft.mp hi)
      have := Int.emod_lt_of_pos (-a i) hx
      omega
    have := card_eq_zero.mpr empty
    refine ⟨by omega,empty,?_⟩
    intro j hj
    exact constant (Sum.inr j) (mem_toRight.mp (by rwa [hur]))

end Cop30
end
end

section
namespace Cop30
open Finset
open scoped Classical

lemma top_coprime (x r : ℤ) (_hx : 0<x) (hr : x<r) :
    ∃ y : ℤ, y≤r ∧ IsCoprime x y ∧ ∀ z : ℤ, y<z → z≤r → ¬IsCoprime x z := by
  let S := (Icc (x+1) r).filter (fun y => IsCoprime x y)
  have h : S.Nonempty := ⟨x+1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,⟨-1,1,by ring⟩⟩⟩
  obtain ⟨a,b⟩ := mem_filter.mp (S.max'_mem h)
  obtain ⟨c,d⟩ := mem_Icc.mp a
  exact ⟨_,d,b,fun z lo hi co => lo.not_ge (le_max' S z
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨c.trans lo.le,hi⟩,co⟩))⟩

lemma tie {m n p r x y : ℤ} (gap : m*n<x*y) (hn : n=x) (hx : 0<x)
    (hp : 2*x≤p) (hm : p≤m) (hy : y≤r) :
    Box m n p r (x*y+1) := by
  subst n
  have mlt : m<y := lt_of_mul_lt_mul_right (by rw [mul_comm y x];exact gap : m*x<y*x) hx.le
  obtain ⟨z,hz,hh,co⟩ := binary p.toNat (by omega)
  have h1 : x+1≤z := by omega
  let v := if y % 2=1 then y else y-1
  have hv : y-1≤v ∧ v≤y ∧ v % 2=1 := by unfold v;split <;> omega
  refine ⟨z,v,by omega,by omega,by omega,by omega,co _ hv.2.2,?_⟩
  have g := mul_le_mul_of_nonneg_right h1 (show 0≤v by omega)
  have e := mul_le_mul_of_nonneg_left hv.1 hx.le
  linarith only [g,e,show x+1≤v by omega]

theorem solve_hard (reach : ReachRule) : Hard := by
  intro ι κ s u a b P p r x h ha hb gap hn hm mr hd hx xp heavy big
  have hp := hx.trans_le xp
  have hr := hp.trans_le (hm.trans mr.le)
  have xr : x < r := (xp.trans hm).trans_lt mr
  rcases le_or_gt (2*P) ((s.card:ℤ)*p) with sm|sm
  · exact half h.swap.card_pos hn hm mr h.mass sm
  have sp : K s a x + ((s.filter (fun i => a i≠x)).card:ℤ) = s.card := by
    unfold K
    exact_mod_cast card_filter_add_card_filter_not (s:=s) (fun i => a i=x)
  have kb : K s a x ≤ s.card := by omega
  have up : P ≤ K s a x*x + ((s.card:ℤ)-K s a x)*p := by
    have cc := sum_le_sum (s:=s.filter fun i => a i≠x) (fun i hi => ha i (mem_filter.mp hi).1)
    rw [sum_const,nsmul_eq_mul] at cc
    rw [← h.sum_other x,show (s.card:ℤ)-K s a x = ((s.filter (fun i => a i≠x)).card:ℤ)
      by omega]
    exact add_le_add_right cc _
  have hd' := slack hp hm mr hd heavy kb hx xp big sm up
  obtain ⟨U,t,sl,sr,total,rmin,gy,div⟩ := h.core reach ha hb hx xp hr heavy big (by omega) hd'
  obtain ⟨y,yr,co,mx⟩ := top_coprime x r hx xr
  obtain ⟨nx,py,yp,eq⟩ := h.lift_block hx xr yr co mx hb sl sr total rmin
  rcases py.eq_or_lt with pe|pe
  · obtain ⟨ne,empty,_⟩ := eq pe
    have exist : ∃ i∈s,x < a i := by
      by_contra! fail
      have z := h.upper fail
      rw [ne] at gap
      omega
    obtain ⟨i,hi,gt⟩ := exist
    have dvd := div i hi (by simp [empty])
    have ge := Int.le_of_dvd (sub_pos.mpr gt) (dvd_sub dvd (dvd_refl x))
    rw [pe] at gap ⊢
    exact tie gap ne hx (by have := ha i hi;omega) hm yr
  · exact ⟨x,y,nx,xp,gy.trans yp,yr,co,by omega⟩

end Cop30
end

section
namespace Cop30
open Finset
open scoped Classical
variable {α : Type}

private lemma chunk (W : Finset α) (f : α → ℤ) (d R : ℤ)
    (hd : 0 ≤ d) (hR : 2*d ≤ R) (hf : ∀ i ∈ W, f i ≤ R)
    (hs : d < ∑ i∈W, f i) :
    ∃ T ⊆ W, d < (∑ i∈T,f i) ∧ (∑ i∈T,f i) ≤ R := by
  by_cases big : ∃ i ∈ W, d < f i
  · obtain ⟨i,hi,l⟩ := big
    exact ⟨{i},singleton_subset_iff.mpr hi,by rw [sum_singleton]; exact l,
      by rw [sum_singleton]; exact hf i hi⟩
  push Not at big
  let A := W.powerset.filter (fun T => d < ∑ i∈T, f i)
  have a : W ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩
  obtain ⟨T,hT,minT⟩ := A.exists_min_image Finset.card ⟨W,a⟩
  obtain ⟨t,ht⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp t
  have ne : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    rw [h,sum_empty] at ht
    omega
  obtain ⟨i,hi⟩ := ne
  have c : (∑ j ∈ T.erase i, f j) ≤ d := by
    by_contra! h
    have h' := minT (T.erase i) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),h⟩)
    have := card_erase_add_one hi
    omega
  refine ⟨T,sub,ht,?_⟩
  rw [← sum_erase_add T f hi]
  have a := big i (sub hi)
  omega

private lemma chain (U : Finset α) (f : α → ℤ) (d R : ℤ)
    (hd : 0 ≤ d) (hp : d < R) (hR : 2*d ≤ R) (hf : ∀ i ∈ U, f i ≤ R)
    (n : ℕ) (hs : (n:ℤ)*R ≤ ∑ i∈U,f i) :
    ∃ V ⊆ U, (∑ i∈V,f i) ≤ (n:ℤ)*R ∧ ∃ C : Finset (Finset α), C.card=n+1 ∧
      (∀ A ∈ C, A ⊆ V ∧ 0 ≤ (∑ i∈A,f i) ∧ (∑ i∈A,f i) ≤ ∑ i∈V,f i) ∧
      ∀ A ∈ C, ∀ B ∈ C, A=B ∨
        (A ⊆ B ∧ (∑ i∈A,f i)+d < ∑ i∈B,f i) ∨
        (B ⊆ A ∧ (∑ i∈B,f i)+d < ∑ i∈A,f i) := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,by simp,{∅},by simp,by simp,by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hs
    obtain ⟨V,sub,hv,C,size,members,cmp⟩ := ih (by omega)
    have e := sum_sdiff (f:=f) sub
    obtain ⟨T,ht,lo,hi⟩ := chunk (U \ V) f d R hd hR
      (fun i h => hf i (mem_sdiff.mp h).1) (by omega)
    let W := V ∪ T
    have eW : (∑ i∈W,f i) = (∑ i∈V,f i)+(∑ i∈T,f i) :=
      sum_union (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (ht h₂)).2 h₁)
    have ne : C.Nonempty := card_pos.mp (by omega)
    have hv0 : 0 ≤ ∑ i∈V,f i := by
      obtain ⟨a,ha⟩ := ne
      exact (members a ha).2.1.trans (members a ha).2.2
    have out : W ∉ C := by
      intro h
      have := (members W h).2.2
      omega
    have up (A) (ha : A ∈ C) : A ⊆ W ∧ (∑ i∈A,f i)+d < ∑ i∈W,f i := by
      have z := members A ha
      exact ⟨z.1.trans subset_union_left,by omega⟩
    refine ⟨W,union_subset sub (ht.trans sdiff_subset),?_,insert W C,?_,?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul];omega
    · rw [card_insert_of_notMem out,size]
    · intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨Subset.refl _,by omega,le_rfl⟩
      have z := members A ha
      have v := up A ha
      exact ⟨v.1,z.2.1,by omega⟩
    · intro A ha B hb
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (up _ hb))
      · exact Or.inr (Or.inl (up _ ha))
      · exact cmp A ha B hb

theorem reach (U : Finset α) (f : α→ℤ) (x r h t d : ℤ)
    (hx : 0<x) (hr : 0<r) (_hh : r<2*h) (ht : 0<t) (hd : 0≤d)
    (hD : let R:=max r (2*d); R≤2*h ∧ 2*d < (2*h+2-R)*x)
    (total : (∑ i∈U,f i)=(h+t)*x) (hf : ∀ i∈U,f i≤r)
    (free : ∀ T⊆U,T.Nonempty→x ∣ ∑ i∈T,f i→0≤∑ i∈T,f i→h*x<∑ i∈T,f i)
    (z : ℤ) (hz : ¬ x ∣ z) :
    ∃ X ⊆ U, (∑ i∈X,f i) ≡ z [ZMOD x] ∧ d<∑ i∈X,f i ∧ (∑ i∈X,f i) ≤ (h+t)*x := by
  let R := max r (2*d)
  let n := (x/2).toNat
  have dn : 2*(n:ℤ) ≤ x ∧ x < 2*((n:ℤ)+1) := by unfold n;omega
  have rp : 0 < R := hr.trans_le (le_max_left _ _)
  have rd : 2*d ≤ R := le_max_right _ _
  have r1 : R ≤ 2*h := hD.1
  have r2 : 2*d < (2*h+2-R)*x := hD.2
  have left := mul_le_mul_of_nonneg_right dn.1 rp.le
  have right := mul_le_mul_of_nonneg_right r1 hx.le
  have extra := mul_le_mul_of_nonneg_right (show 1≤t by omega) hx.le
  have hcap : (n:ℤ)*R ≤ h*x := by linarith only [left,right]
  have hne : (n:ℤ)*R+d < (h+t)*x := by linarith only [r2,left,extra]
  obtain ⟨V,hV,cap,C,size,mem,cmp⟩ := chain U f d R hd (by omega) rd
    (fun i hi => (hf i hi).trans (le_max_left _ _)) n (by omega)
  let a (A : Finset α) := ∑ i∈A,f i
  have ok (A) (ha : A ∈ C) : A ⊆ U ∧ 0 ≤ a A ∧ a A ≤ (n:ℤ)*R := by
    have hh := mem A ha
    exact ⟨hh.1.trans hV,hh.2.1,hh.2.2.trans cap⟩
  have avoid (A) (ha : A ∈ C) (B) (hb : B ∈ C)
      (sub : A ⊆ B) (le : a A+d < a B) (eq : a A ≡ a B [ZMOD x]) : False := by
    have lo := (ok A ha).2.1
    have upper := (ok B hb).2.2
    have diff : (∑ i∈B \ A,f i) = a B-a A := eq_sub_of_add_eq (sum_sdiff sub)
    have ne : (B \ A).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro e
      rw [e,sum_empty] at diff
      omega
    have bad := free _ (sdiff_subset.trans (ok B hb).1) ne
      (by rw [diff];exact Int.modEq_iff_dvd.mp eq) (by omega)
    omega
  let point (y : ℤ) (A : Finset α) := (a A+y) % x
  have inj (y : ℤ) : Set.InjOn (point y) (C : Set (Finset α)) := by
    intro A ha B hb e
    have he := Int.ModEq.add_right_cancel' y (show a A+y ≡ a B+y [ZMOD x] from e)
    rcases cmp A ha B hb with eq|⟨h,l⟩|⟨h,l⟩
    · exact eq
    · exact (avoid A ha B hb h l he).elim
    · exact (avoid B hb A ha h l he.symm).elim
  have part (y : ℤ) : C.image (point y) ⊆ Ico 0 x := by
    intro v hv
    obtain ⟨A,_,rfl⟩ := mem_image.mp hv
    exact mem_Ico.mpr ⟨Int.emod_nonneg _ hx.ne',Int.emod_lt_of_pos _ hx⟩
  have meet : ¬ Disjoint (C.image (point 0)) (C.image (point z)) := by
    intro dis
    have ub := card_le_card (union_subset (part 0) (part z))
    rw [card_union_of_disjoint dis,card_image_of_injOn (inj 0),
      card_image_of_injOn (inj z),size,Int.card_Ico] at ub
    omega
  obtain ⟨w,hw,hw'⟩ := not_disjoint_iff.mp meet
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hw
  obtain ⟨B,hb,e⟩ := mem_image.mp hw'
  have e' : a A+0 ≡ a B+z [ZMOD x] := e.symm
  have eq : a A-a B ≡ z [ZMOD x] := by
    have hh := e'.sub_right (a B)
    rwa [add_zero,add_sub_cancel_left] at hh
  have lo := (ok A ha).2
  have up := (ok B hb).2
  rcases cmp A ha B hb with same|⟨sub,l⟩|⟨sub,l⟩
  · rw [same,sub_self] at eq
    exact (hz (Int.modEq_zero_iff_dvd.mp eq.symm)).elim
  · have sb : B \ A ⊆ U := sdiff_subset.trans (ok B hb).1
    have dp : (∑ i∈B \ A,f i) = a B-a A := eq_sub_of_add_eq (sum_sdiff sub)
    have eU := sum_sdiff (f:=f) sb
    rw [total,dp] at eU
    change a A+d < a B at l
    refine ⟨U \ (B \ A),sdiff_subset,?_,by omega,by omega⟩
    rw [show (∑ i∈U \ (B \ A),f i) = a A-a B + (h+t)*x by omega,
      Int.add_mul_modulus_modEq_iff]
    exact eq
  · have dp : (∑ i∈A \ B,f i) = a A-a B := eq_sub_of_add_eq (sum_sdiff sub)
    change a B+d < a A at l
    exact ⟨A \ B,sdiff_subset.trans (ok A ha).1,by rwa [dp],by omega,by omega⟩

end Cop30
end

open Finset

namespace Tariff30
open Finset

def allowed (r k u v a b c p g : ℤ) : Prop :=
  -r ≤ p ∧ p ≤ k ∧ (0 < p → g ≤ u-a*p) ∧
    (p < 0 → g ≤ v+b*p) ∧ (p = 0 → g ≤ c)

def request (d : ℕ) (r k u v a b c z : ℤ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × ZMod d) (g : ι → ℤ),
    (∀ i ∈ s, allowed r k u v a b c (p i).1 (g i)) →
    (∑ i ∈ s, p i) = 0 → ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
    ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z

/- The label certificate L*m+R*n=1 ensures that any balanced sublist
   has gain divisible by the total gain. -/
lemma probe {d : ℕ} [NeZero d] {r k u v a b c z : ℤ}
    (hz : 0 ≤ z) (hyp : request d r k u v a b c z)
    (m n L R X Y : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hbez : L*m+R*n=1)
    (hx : allowed r k u v a b c n X) (hy : 0 < n → allowed r k u v a b c (-m) Y) :
    m*X+n*Y ≤ (z+1)/(d:ℤ) := by
  classical
  let p : ℕ ⊕ ℕ → ℤ × ZMod d :=
    Sum.elim (fun _ => (n,(L : ZMod d))) (fun _ => (-m,(R : ZMod d)))
  let g : ℕ ⊕ ℕ → ℤ := Sum.elim (fun _ => X) (fun _ => Y)
  have ps (s t : Finset ℕ) :
      (∑ i ∈ s.disjSum t, p i) =
      ((s.card:ℤ)*n-(t.card:ℤ)*m, (((s.card:ℤ)*L+(t.card:ℤ)*R : ℤ) : ZMod d)) := by
    apply Prod.ext
    · simp [p, nsmul_eq_mul, sub_eq_add_neg]
    · simp [p, nsmul_eq_mul]
  have gs (s t : Finset ℕ) :
      (∑ i ∈ s.disjSum t, g i) = (s.card:ℤ)*X+(t.card:ℤ)*Y := by
    simp [g]
  let S := (range (d*m.toNat)).disjSum (range (d*n.toNat))
  have adm : ∀ i ∈ S, allowed r k u v a b c (p i).1 (g i) := by
    rintro (i|i) hi
    · exact hx
    · apply hy
      by_contra h
      have h0 : n.toNat = 0 := by omega
      simp [S,h0] at hi
  have hm' := Int.toNat_of_nonneg hm
  have hn' := Int.toNat_of_nonneg hn
  have zero : (∑ i ∈ S, p i) = 0 := by
    unfold S
    rw [ps]
    simp only [card_range, Nat.cast_mul, hm', hn']
    apply Prod.ext
    · change (d:ℤ)*m*n-(d:ℤ)*n*m=0
      ring
    · change (((d:ℤ)*m*L+(d:ℤ)*n*R : ℤ) : ZMod d) = 0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact ⟨m*L+n*R,by ring⟩
  have total : (∑ i ∈ S, g i) = (m*X+n*Y)*(d:ℤ) := by
    unfold S
    rw [gs]
    simp only [card_range,Nat.cast_mul,hm',hn']
    ring
  have hd : 0 < (d:ℤ) := by
    have := NeZero.ne d
    omega
  rw [Int.le_ediv_iff_mul_le hd]
  by_contra! bad
  obtain ⟨t,_,ht,hlo,hhi⟩ := hyp _ S p g adm zero (z+1) (by omega) (by rw [total]; omega)
  rw [← t.toLeft_disjSum_toRight] at ht hlo hhi
  rw [ps] at ht
  rw [gs] at hlo hhi
  let r : ℤ := t.toLeft.card
  let s : ℤ := t.toRight.card
  have rel : r*n-s*m=0 := congrArg Prod.fst ht
  have lab : ((r*L+s*R : ℤ) : ZMod d) = 0 := congrArg Prod.snd ht
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp lab
  have mul : (m*X+n*Y)*(d:ℤ) ∣ r*X+s*Y := by
    refine ⟨j,?_⟩
    calc
      _ = (r*X+s*Y)*(L*m+R*n) + (r*n-s*m)*(L*Y-R*X) := by
        rw [hbez,rel]; ring
      _ = (m*X+n*Y)*(r*L+s*R) := by ring
      _ = _ := by rw [hj]; ring
  change r*X+s*Y ≤ z+1 at hlo
  change z+1 ≤ r*X+s*Y+z at hhi
  exact (not_le.mpr bad) ((Int.le_of_dvd (by omega) mul).trans hlo)

end Tariff30

namespace Tariff30

theorem poly {m n x y P A B C w : ℤ} (m1 : 1 ≤ m) (n1 : 1 ≤ n)
    (mx : m ≤ x) (ny : n ≤ y) (co : IsCoprime x y)
    (lo : m*n ≤ P) (hi : P ≤ x*y) (sign : 0 ≤ C ∨ 0 ≤ A ∧ 0 ≤ B)
    (bd : ∀ u v : ℤ, 1 ≤ u → 1 ≤ v → u ≤ x → v ≤ y → IsCoprime u v →
      u*A+v*B-C*(u*v) ≤ w) : m*A+n*B-C*P ≤ w := by
  have x1 := m1.trans mx
  have y1 := n1.trans ny
  have xy := bd x y x1 y1 le_rfl le_rfl co
  rcases le_or_gt 0 C with hc|hc
  · have row (v : ℤ) (hv : 1 ≤ v) (vy : v ≤ y)
        (right : x*A+v*B-C*(x*v) ≤ w) : m*A+v*B-C*(m*v) ≤ w := by
      rcases le_total 0 (A-C*v) with hz|hz
      · linarith only [right,mul_le_mul_of_nonneg_right mx hz]
      · have left := bd 1 v le_rfl hv x1 vy ⟨1,0,by simp⟩
        linarith only [left,mul_le_mul_of_nonpos_right m1 hz]
    have cut := mul_le_mul_of_nonneg_left lo hc
    rcases le_total 0 (B-C*m) with hz|hz
    · linarith only [row y y1 le_rfl xy,cut,mul_le_mul_of_nonneg_right ny hz]
    · have one := bd x 1 x1 le_rfl le_rfl y1 ⟨0,1,by simp⟩
      linarith only [row 1 le_rfl y1 one,cut,mul_le_mul_of_nonpos_right n1 hz]
  · obtain ⟨ha,hb⟩ := sign.resolve_left hc.not_ge
    linarith only [xy,mul_le_mul_of_nonneg_right mx ha,mul_le_mul_of_nonneg_right ny hb,
      mul_le_mul_of_nonpos_left hi hc.le]

end Tariff30

noncomputable section
namespace Asym29
open Finset
open scoped Classical

private theorem getBlock {ι : Type} {w : ι → ℤ} (T : Finset ι)
    (ht : T.Nonempty) (hz : (∑ i ∈ T,w i) = 0) :
    ∃ a ⊆ T, a.Nonempty ∧ (∑ i ∈ a, w i) = 0 ∧ ∀ b ⊆ a, b.Nonempty → (∑ i ∈ b,w i) = 0 → b = a := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hm : ∀ a ⊆ T, a.Nonempty → (∑ i ∈ a,w i) = 0 → a = T
    · exact ⟨T,Subset.rfl,ht,hz,hm⟩
    push Not at hm
    obtain ⟨a,ha,han,haz,hne⟩ := hm
    have hsub : a ⊂ T := ⟨ha,fun h => hne (Finset.Subset.antisymm ha h)⟩
    obtain ⟨b,hb,hmb⟩ := ih a hsub han haz
    exact ⟨b,Subset.trans hb ha,hmb⟩

theorem blocks {ι : Type} (d : ℕ) [NeZero d] (s : Finset ι)
    (p : ι → ℤ × ZMod d) (g : ι → ℤ) (M : ℤ) (hM : 0 ≤ M)
    (_hs : s.Nonempty) (hp : (∑ i ∈ s,p i) = 0)
    (hmin : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t,p i) = 0 → t = s)
    (hb : ∀ a ⊆ s, a.Nonempty → (∑ i ∈ a,(p i).1) = 0 →
      (∀ b ⊆ a, b.Nonempty → (∑ i ∈ b,(p i).1) = 0 → b = a) →
      (∑ i ∈ a,g i) ≤ M) :
    (∑ i ∈ s,g i) ≤ (d:ℤ)*M := by
  let w := fun i => (p i).1
  let r := fun T : Finset ι => (∑ i ∈ T,p i).2
  have project (T : Finset ι) :
      (∑ i ∈ T,w i) = (∑ i ∈ T,p i).1 := by
    induction T using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty]; rfl
    | @insert i T hi ih =>
      rw [sum_insert hi,sum_insert hi,ih]
      rfl
  -- Each deletion loses the residue of the whole current remainder.
  let R := fun T : Finset ι => (univ : Finset (ZMod d)).filter fun z =>
    ∃ a ⊆ T, a.Nonempty ∧ (∑ i ∈ a,w i) = 0 ∧ r a = z
  have drop (T a : Finset ι) (hT : T ⊆ s) (ha : a ⊆ T) (han : a.Nonempty)
      (hzero : (∑ i ∈ T,w i) = 0) : R (T \ a) ⊂ R T := by
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨hzu,b,hb,hbn,hbz,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hzu,b,Subset.trans hb sdiff_subset,hbn,hbz,he⟩
    · intro h
      have hmem : r T ∈ R T :=
        mem_filter.mpr ⟨mem_univ _,T,Subset.rfl,han.mono ha,hzero,rfl⟩
      obtain ⟨_,b,hb,hbn,hbz,he⟩ := mem_filter.mp (h hmem)
      have hbt : b ⊆ T := Subset.trans hb sdiff_subset
      have hvec := (project b).symm.trans (hbz.trans (hzero.symm.trans (project T)))
      have heq : (∑ i ∈ b,p i) = ∑ i ∈ T,p i :=
        Prod.ext hvec he
      have hdiff : (∑ i ∈ T \ b,p i) = 0 := by
        rw [sum_sdiff_eq_sub hbt,heq,sub_self]
      obtain ⟨i,hi⟩ := han
      have hne : (T \ b).Nonempty := ⟨i,mem_sdiff.mpr
        ⟨ha hi,fun hbi => (mem_sdiff.mp (hb hbi)).2 hi⟩⟩
      have hfull := hmin (T \ b) (Subset.trans sdiff_subset hT) hne hdiff
      obtain ⟨j,hj⟩ := hbn
      have hj' : j ∈ T \ b := hfull.symm ▸ hT (hbt hj)
      exact (mem_sdiff.mp hj').2 hj
  have recBound (T : Finset ι) (hT : T ⊆ s) (hz : (∑ i ∈ T,w i) = 0) :
      (∑ i ∈ T, g i) ≤ ((R T).card:ℤ) * M := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases hn : T.Nonempty
      · obtain ⟨a,ha,ham⟩ := getBlock T hn hz
        have hsub := sdiff_ssubset ha ham.1
        have hc := card_lt_card (drop T a hT ha ham.1 hz)
        have hre : (∑ i ∈ T \ a,w i) = 0 := by
          have h₁ := ham.2.1
          rw [sum_sdiff_eq_sub ha,hz,h₁,sub_self]
        have hb₁ := ih (T \ a) hsub (Subset.trans sdiff_subset hT) hre
        have hb₂ := hb a (Subset.trans ha hT) ham.1 ham.2.1 ham.2.2
        rw [← sum_sdiff ha (f:=g)]
        calc
          _ ≤ ((R (T \ a)).card:ℤ) * M + M := add_le_add hb₁ hb₂
          _ = (((R (T \ a)).card:ℤ)+1) * M := by rw [add_mul,one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) hM
      · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
        exact mul_nonneg (Int.natCast_nonneg _) hM
  have hz : (∑ i ∈ s,w i) = 0 := by rw [project,hp]; rfl
  have hc : (R s).card ≤ d := by
    have h := card_le_univ (R s)
    rw [ZMod.card] at h
    exact h
  exact (recBound s Subset.rfl hz).trans (mul_le_mul_of_nonneg_right (by omega) hM)

end Asym29
end

namespace Two29
open Finset

theorem interval {ι G : Type} [AddCommGroup G]
    (s : Finset ι) (p : ι → G) (g : ι → ℤ) (z : ℤ)
    (_hz : 0 ≤ z) (hp : (∑ i ∈ s, p i) = 0)
    (hb : ∀ a ⊆ s, a.Nonempty → (∑ i ∈ a, p i) = 0 →
      (∀ b ⊆ a, b.Nonempty → (∑ i ∈ b, p i) = 0 → b = a) →
      (∑ i ∈ a, g i) ≤ z + 1) :
    ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
      ∃ t ⊆ s, (∑ i ∈ t,p i) = 0 ∧ (∑ i ∈ t,g i) ≤ x ∧ x ≤ (∑ i ∈ t,g i)+z := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro x hx htop
    by_cases small : x ≤ z
    · exact ⟨∅, empty_subset _, by simp, by simpa using hx, by simpa using small⟩
    have hs : s.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty, zero_add] at htop
      exact small htop
    let W := s.powerset.filter (fun a => a.Nonempty ∧ (∑ i ∈ a, p i) = 0)
    have hw : W.Nonempty := ⟨s, mem_filter.mpr ⟨mem_powerset_self _, hs, hp⟩⟩
    obtain ⟨a,ha,hmin⟩ := W.exists_min_image Finset.card hw
    obtain ⟨has,han,hap⟩ := mem_filter.mp ha
    have hsub : a ⊆ s := mem_powerset.mp has
    have bound := hb a hsub han hap (by
      intro b hba hbn hbp
      apply Finset.eq_of_subset_of_card_le hba
      exact hmin b (mem_filter.mpr ⟨mem_powerset.mpr (hba.trans hsub), hbn, hbp⟩))
    have hdiff : (∑ i ∈ s \ a, p i) = 0 := by
      have he : (∑ i ∈ s \ a, p i) + (∑ i ∈ a, p i) = ∑ i ∈ s, p i := sum_sdiff hsub
      rw [hap,add_zero,hp] at he
      exact he
    have hsum : (∑ i ∈ s \ a, g i) + (∑ i ∈ a, g i) = ∑ i ∈ s, g i := sum_sdiff hsub
    obtain ⟨t,ht,tp,tlo,thi⟩ :=
      ih (s \ a) (sdiff_ssubset hsub han) hdiff
        (fun b h => hb b (h.trans sdiff_subset)) (x - ∑ i ∈ a, g i) (by omega) (by omega)
    have hdis : Disjoint t a := Disjoint.mono_left ht sdiff_disjoint
    refine ⟨t ∪ a, union_subset (ht.trans sdiff_subset) hsub, ?_, ?_, ?_⟩
    · rw [sum_union hdis,tp,hap,zero_add]
    · rw [sum_union hdis]
      omega
    · rw [sum_union hdis]
      omega

end Two29

namespace Tariff30
open Finset Cop30
open scoped Classical

theorem basic {ι : Type} (S : Finset ι) (f g : ι → ℤ) (p r A B a b c w : ℤ)
    (sign : 0 ≤ a+b ∨ 0 ≤ A ∧ 0 ≤ B)
    (cost : c ≤ w ∧ ∀ m n : ℤ, 1 ≤ m → 1 ≤ n → m ≤ r → n ≤ p → IsCoprime m n →
      m*A+n*B-(a+b)*(m*n) ≤ w)
    (adm : ∀ i ∈ S, allowed r p A B a b c (f i) (g i))
    (hs : S.Nonempty) (zero : (∑ i ∈ S,f i) = 0)
    (mini : ∀ t ⊆ S, t.Nonempty → (∑ i ∈ t,f i) = 0 → t = S) :
    ∑ i ∈ S, g i ≤ w := by
  by_cases nonzero : ∀ i ∈ S, f i ≠ 0
  case neg =>
    push Not at nonzero
    obtain ⟨i,hi,h⟩ := nonzero
    have one := mini {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _) (by simpa using h)
    rw [← one,sum_singleton]
    exact ((adm i hi).2.2.2.2 h).trans cost.1
  let l := S.filter fun i => 0 < f i
  let h := S.filter fun i => f i < 0
  let m := (l.card : ℤ)
  let n := (h.card : ℤ)
  let P := ∑ i ∈ l, f i
  have limits (i) (hi : i ∈ S) : -r ≤ f i ∧ f i ≤ p :=
    ⟨(adm i hi).1,(adm i hi).2.1⟩
  have pos (i) (hi : i ∈ l) := (mem_filter.mp hi).2
  have neg (i) (hi : i ∈ h) := (mem_filter.mp hi).2
  have apart (i) (hl : i ∈ l) (hh : i ∈ h) : False :=
    (neg i hh).not_ge (pos i hl).le
  have ln : l.Nonempty := by
    by_contra empty
    have all (i) (hi : i∈S) : f i<0 := by
      have nz := nonzero i hi
      have ng : ¬ 0<f i := fun h' => empty ⟨i,mem_filter.mpr ⟨hi,h'⟩⟩
      omega
    exact (sum_neg all hs).ne zero
  have eq : l = S.filter (fun i => 0 ≤ f i) := by
    ext i
    simp only [l,mem_filter]
    exact and_congr_right fun hi => ⟨fun z => z.le,fun z => lt_of_le_of_ne z (nonzero i hi).symm⟩
  have part : (∑ i∈l, f i)+(∑ i∈h, f i) = 0 := by
    rw [eq]
    simpa only [h,not_le] using (sum_filter_add_sum_filter_not S (fun i => 0 ≤ f i) f).trans zero
  have ir : Irr l h f (fun i => -f i) P := by
    refine ⟨sum_pos pos ln,pos,fun i hi => neg_pos.mpr (neg i hi),rfl,?_,?_⟩
    · rw [sum_neg_distrib]
      unfold P
      omega
    intro X xl Y yh same
    have dis : Disjoint X Y :=
      disjoint_left.mpr fun i hi hj => apart i (xl hi) (yh hj)
    have inside : X ∪ Y ⊆ S := union_subset
      (xl.trans (filter_subset _ _)) (yh.trans (filter_subset _ _))
    have z : (∑ i∈X ∪ Y,f i) = 0 := by
      rw [sum_union dis]
      rw [sum_neg_distrib] at same
      omega
    rcases eq_empty_or_nonempty (X ∪ Y) with e|ne
    · exact Or.inl (union_eq_empty.mp e)
    have total := mini _ inside ne z
    right
    constructor
    · refine Subset.antisymm xl ?_
      intro i hi
      have all : i∈X ∪ Y := total.symm ▸ (mem_filter.mp hi).1
      exact (mem_union.mp all).resolve_right fun q => apart i hi (yh q)
    · refine Subset.antisymm yh ?_
      intro i hi
      have all : i∈X ∪ Y := total.symm ▸ (mem_filter.mp hi).1
      exact (mem_union.mp all).resolve_left fun q => apart i (xl q) hi
  have ha (i) (hi : i∈l) := (limits i (mem_filter.mp hi).1).2
  have hb (i) (hi : i∈h) : -f i ≤ r := by
    have := (limits i (mem_filter.mp hi).1).1
    omega
  obtain ⟨lo,⟨x,y,nx,xp,my,yr,co,hi⟩,_⟩ := ir.apply_hard (solve_hard (@reach)) ha hb
  have top : m*A+n*B-(a+b)*P ≤ w := poly (by have := ir.card_pos;unfold m;omega)
    (by have := ir.swap.card_pos;unfold n;omega) my nx co.symm lo ((mul_comm x y) ▸ hi) sign
    (fun u v hu hv uy vx => cost.2 u v hu hv (uy.trans yr) (vx.trans xp))
  have partg : (∑ i ∈ l, g i) + (∑ i ∈ h, g i) = ∑ i ∈ S,g i := by
    rw [eq]
    simpa only [h,not_le] using sum_filter_add_sum_filter_not S (fun i => 0 ≤ f i) g
  have hg1 : (∑ i ∈ l, g i) ≤ m*A-a*P := by
    have q := sum_le_sum (s:=l) (fun i hi => (adm i (mem_filter.mp hi).1).2.2.1 (pos i hi))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum] at q
    exact q
  have hg2 : (∑ i ∈ h, g i) ≤ n*B-b*P := by
    have eqC : (∑ i ∈ h, f i) = -P := by unfold P;omega
    have q := sum_le_sum (s:=h) (fun i hi => (adm i (mem_filter.mp hi).1).2.2.2.1 (neg i hi))
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,eqC,mul_neg,←sub_eq_add_neg] at q
    exact q
  rw [← partg]
  linarith only [top,hg1,hg2]

end Tariff30
open Finset

theorem Conjectures.Goldbach.CyclicSignedTariff : (by
  classical
  exact ∀ (d : ℕ) [NeZero d] (p' r A B a b c z : ℤ), 0 ≤ p' → 0 ≤ r → 0 ≤ z →
    (0 ≤ a+b ∨ 0 ≤ A ∧ 0 ≤ B) → (
    (∀ (ι : Type) (s : Finset ι) (p : ι → ℤ × ZMod d) (g : ι → ℤ),
      (∀ i ∈ s, let v := p i;
                -r ≤ v.1 ∧ v.1 ≤ p' ∧ (0 < v.1 → g i ≤ A-a*v.1) ∧
                (v.1 < 0 → g i ≤ B+b*v.1) ∧ (v.1 = 0 → g i ≤ c)) → (∑ i ∈ s, p i) = 0 →
      ∀ x : ℤ, 0 ≤ x → x ≤ (∑ i ∈ s, g i)+z →
      ∃ t ⊆ s, (∑ i ∈ t, p i) = 0 ∧ (∑ i ∈ t, g i) ≤ x ∧ x ≤ (∑ i ∈ t, g i)+z) ↔
    let w := (z+1)/d
    c ≤ w ∧ ∀ m n : ℤ, 1 ≤ m → 1 ≤ n → m ≤ r → n ≤ p' → IsCoprime m n →
      m*A+n*B-(a+b)*(m*n) ≤ w)) := by
  classical
  intro d _ k r A B a b c z hk hr hz sign
  constructor
  · intro hyp w
    have use : Tariff30.request d r k A B a b c z := hyp
    constructor
    · have upper := Tariff30.probe hz use 1 0 1 0 c 0 (by omega) (by omega) (by ring)
        (by unfold Tariff30.allowed;omega) (by intro h;omega)
      simpa only [one_mul,zero_mul,add_zero] using upper
    · intro m n hm hn mr nk co
      obtain ⟨L,R,bez⟩ := co
      rw [show m*A+n*B-(a+b)*(m*n) = m*(A-a*n)+n*(B+b*(-m)) by ring]
      exact Tariff30.probe hz use m n L R _ _ (by omega) (by omega) bez
        (by unfold Tariff30.allowed;omega) (by intro _;unfold Tariff30.allowed;omega)
  intro cost ι s p g hb hp
  let w := (z+1)/(d:ℤ)
  have hd : 0 < (d:ℤ) := by exact_mod_cast NeZero.pos d
  have hw : 0 ≤ w := Int.ediv_nonneg (by omega) hd.le
  have hbnd : (d:ℤ)*w ≤ z+1 := by
    have := Int.emod_nonneg (z+1) hd.ne'
    have := Int.emod_add_mul_ediv (z+1) (d:ℤ)
    unfold w;omega
  apply Two29.interval s p g z hz hp
  intro t ht hn hzero hmin
  refine le_trans (Asym29.blocks d t p g w hw hn hzero hmin ?_) hbnd
  intro u hu un uz um
  exact Tariff30.basic u (fun i => (p i).1) g k r A B a b c w sign cost
    (fun i hi => hb i (ht (hu hi))) un uz um
