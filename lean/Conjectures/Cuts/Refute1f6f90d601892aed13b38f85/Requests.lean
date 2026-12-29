import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Avoidance

/-
SPDX-License-Identifier: Apache-2.0
Encode the simultaneous requirements by a set of cardinal at most continuum.
-/

namespace M0356.Diagonal
open Set TopologicalSpace
open scoped Cardinal

def box (g : Pt) : Set Pt := univ.pi (fun n => Iic (g n))

theorem compact_box (g : Pt) : IsCompact (box g) :=
  isCompact_univ_pi fun n => (finite_Iic (g n)).isCompact

theorem contained_box (K : Set Pt) (k : IsCompact K) : ∃ g, K ⊆ box g := by
  choose g hg using fun n => ((k.image (continuous_apply n)).finite_of_discrete.bddAbove)
  exact ⟨g,fun x hx n _ => hg n ⟨x,hx,rfl⟩⟩

abbrev Probe := C(Pt, Pt × (ℕ → ℝ))

structure Req where
  test : Probe
  large : ¬ Thin (range fun x => (test x).1)
  bound : Pt
  a : ℝ
  b : ℝ
  lt : a < b

def Req.place (r : Req) (x : Pt) := (r.test x).1
def Req.h (r : Req) (x : Pt) := (r.test x).2

theorem pt_card : #Pt = 𝔠 := by
  unfold Pt
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.mk_nat,Cardinal.aleph0_power_aleph0]

private theorem prod_small {A B : Type} (a : #A ≤ 𝔠) (b : #B ≤ 𝔠) :
    #(A × B) ≤ 𝔠 := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' a b).trans_eq Cardinal.continuum_mul_self

private theorem seq_small {A : Type} (a : #A ≤ 𝔠) :
    #(ℕ → A) ≤ 𝔠 := by
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat]
  exact (Cardinal.power_le_power_right a).trans_eq Cardinal.continuum_power_aleph0

theorem req_card : #Req ≤ 𝔠 := by
  obtain ⟨d,hd⟩ := exists_dense_seq Pt
  let code (f : Probe) := (fun n => f (d n))
  have inj : Function.Injective code := by
    intro f g h
    exact DFunLike.coe_injective (hd.equalizer f.continuous g.continuous h)
  have real := Cardinal.mk_real.le
  have pr : #Probe ≤ 𝔠 := (Cardinal.mk_le_of_injective inj).trans
    (seq_small (prod_small pt_card.le (seq_small real)))
  let pack (r : Req) := (r.test,r.bound,r.a,r.b)
  have ip : Function.Injective pack := by
    rintro ⟨f,l,g,a,b,o⟩ ⟨f',l',g',a',b',o'⟩ e
    simp only [pack,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    rfl
  exact (Cardinal.mk_le_of_injective ip).trans
    (prod_small pr (prod_small pt_card.le (prod_small real real)))

structure Answer where
  mark : ℝ
  point : Pt

def Fits (r : Req) (a : Answer) : Prop :=
  a.mark ∈ Ioo r.a r.b ∧ (∀ q : ℚ, (q : ℝ) ≠ a.mark) ∧
    ∀ n : ℕ, r.h a.point n ≠ a.mark

def Compatible (r : Req) (a : Answer) (s : Req) (b : Answer) : Prop :=
  r.place a.point ∈ box s.bound → ∀ n, r.h a.point n ≠ b.mark

/-- Choose an omitted value away from every rational and from all the countably
many readings of each answer already chosen. -/
private theorem choose_mark {I : Type} (hi : #I < 𝔠) (s : I → Req) (w : I → Answer)
    (r : Req) (x : Pt) :
    ∃ t : ℝ, Fits r ⟨t,x⟩ ∧ (∀ i, t ≠ (w i).mark) ∧
      ∀ i n, (s i).h (w i).point n ≠ t := by
  let A := range (fun q : ℚ => (q : ℝ)) ∪ range (r.h x)
  let B := range (fun i => (w i).mark) ∪
    range (fun k : I × ℕ => (s k.1).h (w k.1).point k.2)
  have na : #A < 𝔠 := by
    have ca : A.Countable := (countable_range _).union (countable_range _)
    exact (@Cardinal.mk_le_aleph0 A ca.to_subtype).trans_lt
      Cardinal.aleph0_lt_continuum
  have nb : #B < 𝔠 := by
    have prod : #(I × ℕ) < 𝔠 := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
      exact Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hi Cardinal.aleph0_lt_continuum
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (Cardinal.mk_range_le.trans_lt hi) (Cardinal.mk_range_le.trans_lt prod))
  have nab : #(A ∪ B : Set ℝ) < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum na nb)
  have bad : ¬ Ioo r.a r.b ⊆ A ∪ B := fun sub =>
    (Cardinal.mk_Ioo_real r.lt).not_lt ((Cardinal.mk_le_mk_of_subset sub).trans_lt nab)
  obtain ⟨t,ht,ht'⟩ := not_subset.mp bad
  exact ⟨t, ⟨ht,fun q h => ht' (Or.inl (Or.inl ⟨q,h⟩)),
    fun n h => ht' (Or.inl (Or.inr ⟨n,h⟩))⟩,
    fun i h => ht' (Or.inr (Or.inl ⟨i,h.symm⟩)),
    fun i n h => ht' (Or.inr (Or.inr ⟨(i,n),h⟩))⟩

theorem choose_answer {I : Type} (hi : #I < 𝔠) (s : I → Req) (w : I → Answer) (r : Req) :
    ∃ a, Fits r a ∧ (∀ i, a.mark ≠ (w i).mark) ∧
      (∀ i, Compatible (s i) (w i) r a) ∧
      (Function.Injective (fun i => (w i).mark) → ∀ i, Compatible r a (s i) (w i)) := by
  classical
  have ex : ∃ x, Function.Injective (fun i => (w i).mark) →
      ∀ i, r.place x ∈ box (s i).bound → ∀ n, r.h x n ≠ (w i).mark := by
    by_cases hin : Function.Injective (fun i => (w i).mark)
    · obtain ⟨x,hx⟩ := avoid_previous r.place (continuous_fst.comp r.test.continuous)
        r.large (fun n x => r.h x n)
        (fun n => (continuous_apply n).comp (continuous_snd.comp r.test.continuous))
        hi (fun i => (w i).mark) hin (fun i => box (s i).bound) (fun i => compact_box _)
      exact ⟨x,fun _ => hx⟩
    exact ⟨fun _ => 0, fun h => (hin h).elim⟩
  obtain ⟨x,hx⟩ := ex
  obtain ⟨t,fit,ne,safe⟩ := choose_mark hi s w r x
  exact ⟨⟨t,x⟩,fit,ne,fun i _ => safe i,hx⟩

end M0356.Diagonal