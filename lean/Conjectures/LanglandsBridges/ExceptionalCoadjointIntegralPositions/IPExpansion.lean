import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPOperators
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPFirstOrder
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCoordinates

namespace IP

variable {k : Type} [Field k]

def weight (S : Finset N) (i : N) : ℕ := if i ∈ S then 1 else 0

theorem wt_cross {n : ℕ} {s : D} (S : Finset N) (hs : pos n s) :
    0 < EIC.wt (weight S) s ↔ cross S s := by
  constructor
  · intro h
    by_contra hn
    have hz : EIC.wt (weight S) s = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · have he : s i = 0 := by_contra fun he => hn ⟨i, hi, he⟩
        rw [he, zero_mul]
      · simp [weight, hi]
    exact h.ne hz.symm
  · rintro ⟨i, hi, he⟩
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hs.2.1 j) (by positivity)) ?_
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simpa [weight, hi] using (hs.2.1 i).lt_of_ne (Ne.symm he)

theorem wt_neg_cases {n : ℕ} (S : Finset N) (r : D) (hr : IPMX8.root r)
    (hn : EIC.wt (weight S) r < 0) :
    (pos n (-r) ∧ cross S (-r)) ∨ (∃ i, i ∉ rootsys n ∧ r i < 0) := by
  have hrn : r ≤ 0 := by
    rcases IPMX8.root_sign hr with h | h
    · exact h
    · exact (hn.not_ge (Finset.sum_nonneg fun i _ =>
        mul_nonneg (show 0 ≤ r i from h i) (by positivity))).elim
  by_cases h : ∃ i, i ∉ rootsys n ∧ r i < 0
  · exact Or.inr h
  have hs : supp n (-r) := by
    intro i hi
    rw [Pi.neg_apply, neg_eq_zero]
    exact le_antisymm (hrn i) (le_of_not_gt fun hlt => h ⟨i, hi, hlt⟩)
  have hp : pos n (-r) := ⟨hs, neg_nonneg.mpr hrn, (IPMX8.root_neg_iff _).mpr hr⟩
  exact Or.inl ⟨hp, (wt_cross S hp).mp (by rw [EIC.wt_neg]; exact neg_pos.mpr hn)⟩

/-- A change avoiding S only couples a crossing positive row to another such row. -/
theorem cross_dvd {n m : ℕ} {S : Finset N} {A : Rows k} {w : Word k}
    (hw : good n w) (ht : ∀ g ∈ w, ¬ cross S g.1)
    (ha : ∀ s, pos n s → cross S s → PowerSeries.X ^ m ∣ A.1 s) :
    ∀ s, pos n s → cross S s → PowerSeries.X ^ m ∣ (w.foldl (act n) A).1 s := by
  induction w generalizing A with
  | nil => exact ha
  | cons g w ih =>
    have hw' : good n w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have ht' : ∀ b ∈ w, ¬ cross S b.1 := fun b hb => ht b (List.mem_cons_of_mem _ hb)
    rw [List.foldl_cons]
    apply ih hw' ht'
    intro s hs hc
    have hg := ht g List.mem_cons_self
    have hne : s ≠ g.1 := fun he => hg (he ▸ hc)
    simp only [act, ite_eq_right hne, add_zero]
    apply dvd_add (ha s hs hc)
    obtain ⟨i, hi, hsi⟩ := hc
    have hgi : g.1 i = 0 := by_contra fun h => hg ⟨i,hi,h⟩
    split
    next hedge =>
      have hp : pos n (s - g.1) := by
        apply hedge.resolve_right
        intro h
        have h₁ := h.2.1 i
        have h₂ := hs.2.1 i
        rw [Pi.sub_apply, hgi] at h₁
        omega
      exact dvd_mul_of_dvd_right (ha _ hp ⟨i,hi, by simpa [hgi] using hsi⟩) _
    next => exact dvd_zero _

theorem grade_cross {n : ℕ} {d : V} {S : Finset N} (hd : ∀ i ∈ S, H n < d i)
    {s : D} (hs : pos n s) (hc : cross S s) : H n + 1 ≤ grade d s := by
  obtain ⟨i, hi, hne⟩ := hc
  have hpos : 0 < (s i).toNat := by
    have := hs.2.1 i
    omega
  exact (hd i hi).trans_le ((Nat.le_mul_of_pos_right _ hpos).trans
    (Finset.single_le_sum (f := fun j => d j * (s j).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))

end IP

noncomputable section

namespace IP

open PowerSeries

variable {k : Type} [Field k] {n p : ℕ} {w : Word k}

def wide (p : ℕ) (hp : p ≠ 0) (w : Word k) : Word k :=
  w.map fun g => (g.1, PowerSeries.expand p hp g.2)

theorem spread_dvd (hp : p ≠ 0) {f : R k} {m : ℕ} (hf : X ^ m ∣ f) :
    X ^ (p*m) ∣ PowerSeries.expand p hp f := by
  obtain ⟨u, rfl⟩ := hf
  exact ⟨PowerSeries.expand p hp u, by rw [map_mul, map_pow, expand_X, pow_mul]⟩

theorem spread_first (hp : p ≠ 0) (f : R k) :
    coeff p (PowerSeries.expand p hp f) = coeff 1 f := by
  simpa using coeff_expand_mul p hp f 1

theorem wide_dvd (hp : p ≠ 0) (hw : good n w) :
    ∀ g ∈ wide p hp w, X ^ p ∣ g.2 := by
  intro g hg
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
  simpa using spread_dvd hp (m := 1) (by simpa using (hw u hu).2 : X ^ 1 ∣ u.2)

theorem wide_good (hp : p ≠ 0) (hw : good n w) : good n (wide p hp w) := by
  intro g hg
  refine ⟨?_, dvd_trans (dvd_pow_self _ hp) (wide_dvd hp hw g hg)⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
  exact (hw u hu).1

theorem wide_levi (hp : p ≠ 0) (S : Finset N) (w : Word k) :
    leviPart S (wide p hp w) = wide p hp (leviPart S w) := by
  rw [leviPart, wide, List.filter_map]
  rfl

theorem spread_initial (hp : p ≠ 0) {I : Finset N} {A : Rows k} (ha : Start n I A) :
    First.Initial n (spread p hp A) := by
  have h := First.initial ha
  constructor
  · intro s hs
    simpa [spread] using h.red s hs
  · intro i hi
    simpa [spread] using h.tor i hi

theorem spread_act (hp : p ≠ 0) (n : ℕ) (A : Rows k) (g : D × R k) :
    act n (spread p hp A) (g.1, PowerSeries.expand p hp g.2) =
      spread p hp (act n A g) := by
  apply Prod.ext
  · funext s
    simp [act, spread, apply_ite (PowerSeries.expand p hp)]
  · funext i
    simp [act, spread]

theorem wide_fold (hp : p ≠ 0) (hw : good n w) (A : Rows k) :
    (wide p hp w).foldl (act n) (spread p hp A) = spread p hp (w.foldl (act n) A) := by
  induction w generalizing A with
  | nil => rfl
  | cons g w ih =>
    have hw' : good n w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    rw [wide, List.map_cons, List.foldl_cons, spread_act, List.foldl_cons]
    exact ih hw' _

theorem dvd_run {n m : ℕ} {w : Word k} (hw : ∀ g ∈ w, X ^ m ∣ g.2) (A : Rows k) (s : D) :
    X ^ m ∣ (w.foldl (act n) A).1 s - A.1 s := by
  induction w generalizing A with
  | nil => simp
  | cons g w ih =>
    have hz := hw g List.mem_cons_self
    have hstep : X ^ m ∣ (act n A g).1 s - A.1 s := by
      simp only [act, add_assoc, add_sub_cancel_left]
      apply dvd_add
      · split
        · exact dvd_mul_of_dvd_left hz _
        · exact dvd_zero _
      · split
        · apply dvd_add (dvd_mul_of_dvd_left hz _)
          rw [sq]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz _) _
        · exact dvd_zero _
    have ht := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) (act n A g)
    rw [List.foldl_cons, ← sub_add_sub_cancel _ ((act n A g).1 s) (A.1 s)]
    exact dvd_add ht hstep

end IP
end

namespace IP
open scoped Classical

variable {n : ℕ} {k : Type} {v w : Word k}

theorem non_cross (S : Finset N) (w : Word k) :
    ∀ g ∈ leviPart S w, ¬ cross S g.1 :=
  fun _ hg => of_decide_eq_true (List.mem_filter.mp hg).2

theorem levi_append (S : Finset N) (v w : Word k) :
    leviPart S (v ++ w) = leviPart S v ++ leviPart S w :=
  List.filter_append v w

theorem levi_eq {S : Finset N} (h : ∀ g ∈ w, ¬ cross S g.1) : leviPart S w = w :=
  List.filter_eq_self.mpr fun g hg => decide_eq_true (h g hg)

variable [Field k]

theorem good.append (hv : good n v) (hw : good n w) : good n (v ++ w) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hv g) (hw g)

theorem good.rev (hw : good n w) : good n w.reverse :=
  fun g hg => hw g (List.mem_reverse.mp hg)

theorem good.levi (hw : good n w) (S : Finset N) : good n (leviPart S w) :=
  fun g hg => hw g (List.mem_filter.mp hg).1

variable [CharP k 2]

theorem cancel_rev (hw : good n w) : WOp (emb k) w * WOp (emb k) w.reverse = 1 := by
  let := ring_char k
  induction w with
  | nil => exact one_mul _
  | cons g w ih =>
    have hw' : good n w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    rw [List.reverse_cons, WOp_append, WOp_cons, WOp_cons, WOp_nil, mul_one,
      ← mul_assoc, mul_assoc (IPAffO.T _ _), ih hw', mul_one]
    apply LinearMap.ext
    intro X
    have hc := IPAffO.T_cancel (pos_root (hw g List.mem_cons_self).1) (emb k g.2) X
    rw [CharTwo.neg_eq] at hc
    exact hc

theorem reverse_cancel (hw : good n w) : WOp (emb k) w.reverse * WOp (emb k) w = 1 := by
  simpa only [List.reverse_reverse] using cancel_rev hw.rev

end IP

noncomputable section
open scoped Classical
namespace IP

variable {k : Type} [Field k]

/-! Reduction of a word to its Levi subsequence to precision p+1. -/

open PowerSeries

def Drops (n : ℕ) (p : ℕ) (S : Finset N) (w : Word k) : Prop :=
  ∀ (A : Rows k) (s : D), pos n s →
    X ^ (p+1) ∣ (w.foldl (act n) A).1 s - ((leviPart S w).foldl (act n) A).1 s

theorem in_levi {n : ℕ} {I : Finset N} {r : D} :
    ¬ cross (J n I) r ↔ inside n I r := by
  simp [cross,inside]

omit [Field k] in
theorem word_restricted {n : ℕ} {I : Finset N} {v : Word k}
    (hv : ∀ g ∈ v, inside n I g.1) :
    leviPart (J n I) v.reverse = v.reverse :=
  levi_eq fun g hg => in_levi.mpr (hv g (List.mem_reverse.mp hg))

end IP
end

/-! An arbitrary suffix preserves equality after reduction by a power
of the parameter, including equality on the toral coordinates. -/

namespace IP
open PowerSeries

variable {k : Type} [Field k] {S : Type} [CommRing S] {n : ℕ}

private def SameRows (f : R k →+* S) (A B : Rows k) : Prop :=
  (∀ s, f (A.1 s) = f (B.1 s)) ∧ (∀ i, f (A.2 i) = f (B.2 i))

private theorem same_suffix (f : R k →+* S) (w : Word k) (A B : Rows k)
    (h : SameRows f A B) : SameRows f (w.foldl (act n) A) (w.foldl (act n) B) := by
  induction w generalizing A B with
  | nil => exact h
  | cons g w ih =>
    simp only [List.foldl_cons]
    apply ih
    constructor
    · intro s
      simp only [act,map_add,map_mul,map_sum,apply_ite f,h.1,h.2]
    · intro i
      simp only [act,map_add,map_mul,h.1,h.2]

private theorem zero_prefix (f : R k →+* S) (u : Word k) (hu : ∀ g ∈ u, f g.2 = 0)
    (A : Rows k) : SameRows f (u.foldl (act n) A) A := by
  induction u generalizing A with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons g u ih =>
    have hz := hu g List.mem_cons_self
    have ht := ih (fun a ha => hu a (List.mem_cons_of_mem _ ha)) (act n A g)
    rw [List.foldl_cons]
    constructor
    · intro s
      rw [ht.1]
      simp [act,apply_ite f,hz]
    · intro i
      rw [ht.2]
      simp [act,hz]

theorem prefix_dvd {m n : ℕ} {u : Word k} (hu : ∀ g ∈ u, X ^ m ∣ g.2)
    (w : Word k) (A : Rows k) (s : D) :
    X ^ m ∣ ((u ++ w).foldl (act n) A).1 s - (w.foldl (act n) A).1 s := by
  let I : Ideal (R k) := Ideal.span {X ^ m}
  have hz (g) (hg : g ∈ u) : Ideal.Quotient.mk I g.2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hu g hg))
  rw [List.foldl_append]
  apply Ideal.mem_span_singleton.mp
  exact Ideal.Quotient.eq.mp ((same_suffix (n := n) _ w _ _
    (zero_prefix (n := n) (Ideal.Quotient.mk I) u hz A)).1 s)

end IP
