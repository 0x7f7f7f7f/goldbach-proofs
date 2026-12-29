import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCoordinates
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPSystem
import Conjectures.LanglandsBridges.ExceptionalCoadjointIntegralPositions.IPCorrections

/-! At first order each positive-root change acts on the rows indexed by its
immediate predecessors. In characteristic two any family meeting each such
neighborhood evenly has invariant first-coefficient sum. -/
noncomputable section
namespace IP.First

open PowerSeries

variable {n : ℕ} {k : Type} [Field k] {A : Rows k}

structure Initial (n : ℕ) (A : Rows k) : Prop where
  red : ∀ s, pos n s ∨ pos n (-s) → constantCoeff (A.1 s) = constantCoeff (init n s : R k)
  tor : ∀ i ∈ rootsys n, constantCoeff (A.2 i) = 0

theorem initial {I : Finset N} (h : Start n I A) : Initial n A := by
  constructor
  · intro s hs
    have hz := X_dvd_iff.mp (h.red s hs)
    rwa [map_sub, sub_eq_zero] at hz
  · exact fun i hi => X_dvd_iff.mp (h.tor i hi)

theorem Initial.act {g : D × R k} (h : Initial n A) (hz : X ∣ g.2) :
    Initial n (IP.act n A g) := by
  have hz' := X_dvd_iff.mp hz
  constructor
  · intro s hs
    simp [IP.act, apply_ite constantCoeff, hz', h.red s hs]
  · intro i hi
    simp [IP.act, hz', h.tor i hi]

theorem simple_pos {i : N} (hi : i ∈ rootsys n) : pos n (e i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have hne : i ≠ j := fun he => hj (he ▸ hi)
    simp [e, hne]
  · intro j
    unfold e
    split <;> decide
  · exact (show ∀ j : N, (∑ i, e j i * IP.C (e j) i) = 2 from by decide +kernel) i

def hits (n : ℕ) (s r : D) : ℕ := if ∃ i ∈ rootsys n, s - r = -e i then 1 else 0

theorem first_step (h : Initial n A) {g : D × R k} (hp : pos n g.1) (hz : X ∣ g.2)
    (s : D) :
    coeff 1 ((IP.act n A g).1 s) =
      coeff 1 (A.1 s) + (hits n s g.1 : k) * coeff 1 g.2 := by
  have hz' := X_dvd_iff.mp hz
  have ht : constantCoeff (∑ i, (g.1 i : R k) * A.2 i) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ rootsys n
    · rw [map_mul, h.tor i hi, mul_zero]
    · simp [hp.1 i hi]
  have hs : coeff 1 (if s = g.1 then g.2 * (∑ i, (g.1 i : R k) * A.2 i) +
      g.2 ^ 2 * A.1 (-g.1) else 0) = 0 := by
    split <;> simp [coeff_one_mul, ht, hz', sq]
  simp only [IP.act, map_add, hs, add_zero]
  by_cases hed : pos n (s - g.1) ∨ pos n (g.1 - s)
  · have hj : pos n (s - g.1) ∨ pos n (-(s - g.1)) := by simpa using hed
    rw [ite_eq_left hed, coeff_one_mul, hz', h.red _ hj]
    by_cases hi : ∃ i ∈ rootsys n, s - g.1 = -e i <;> simp [hits, init, hi]
  · have hi : ¬∃ i ∈ rootsys n, s - g.1 = -e i := by
      rintro ⟨i, hi, hei⟩
      apply hed
      right
      rw [← neg_sub s, hei, neg_neg]
      exact simple_pos hi
    simp [hed, hits, hi]

def count (n : ℕ) (r : D) : List ℕ → ℕ
  | [] => 0
  | c :: cs => hits n (vec c) r + count n r cs

def total (A : Rows k) : List ℕ → k
  | [] => 0
  | c :: cs => coeff 1 (A.1 (vec c)) + total A cs

theorem total_step (h : Initial n A) {g : D × R k} (hp : pos n g.1) (hz : X ∣ g.2)
    (cs : List ℕ) :
    total (IP.act n A g) cs = total A cs + (count n g.1 cs : k) * coeff 1 g.2 := by
  induction cs with
  | nil => simp [total, count]
  | cons c cs ih =>
    rw [total, total, count, first_step h hp hz, ih, Nat.cast_add, add_mul]
    abel

def Checked (n : ℕ) (cs : List ℕ) : Prop :=
  ∀ c ∈ cs, ∀ i ∈ rootsys n, pos n (vec c + e i) → 2 ∣ count n (vec c + e i) cs

theorem even_count {cs : List ℕ} (hc : Checked n cs) {r : D} (hr : pos n r) :
    2 ∣ count n r cs := by
  by_cases he : ∃ c ∈ cs, ∃ i ∈ rootsys n, vec c - r = -e i
  · obtain ⟨c, hc', i, hi, hi'⟩ := he
    have eq : r = vec c + e i := by
      calc
        r = vec c - (vec c - r) := by abel
        _ = _ := by rw [hi']; abel
    subst r
    exact hc c hc' i hi hr
  · suffices count n r cs = 0 by rw [this]; exact dvd_zero _
    clear hc
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have hn : ¬∃ i ∈ rootsys n, vec c - r = -e i :=
        fun hh => he ⟨c, List.mem_cons_self, hh⟩
      rw [count, ih (fun ⟨j,hj,h⟩ => he ⟨j,List.mem_cons_of_mem _ hj,h⟩)]
      simp [hits, hn]

theorem invariant [CharP k 2] {cs : List ℕ} (hc : Checked n cs) (h : Initial n A)
    {w : Word k} (hw : good n w) : total (w.foldl (IP.act n) A) cs = total A cs := by
  induction w generalizing A with
  | nil => rfl
  | cons g w ih =>
    have hg := hw g List.mem_cons_self
    have hw' : good n w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    rw [List.foldl_cons, ih (h.act hg.2) hw', total_step h hg.1 hg.2,
      (CharP.cast_eq_zero_iff k 2 _).mpr (even_count hc hg.1), zero_mul, add_zero]

theorem obstruction [CharP k 2] {cs : List ℕ} (hc : Checked n cs) (h : Initial n A)
    (d : V) (hf : feasible n A d) (hp : ∀ c ∈ cs, pos n (vec c))
    (hh : ∀ c ∈ cs, 1 < grade d (vec c)) : total A cs = 0 := by
  obtain ⟨w, hw, he⟩ := hf
  rw [← invariant hc h hw]
  clear hc
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h0 := X_pow_dvd_iff.mp (he _ (hp c List.mem_cons_self)) 1 (hh c List.mem_cons_self)
    rw [total, h0, zero_add]
    exact ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      (fun i hi => hh i (List.mem_cons_of_mem _ hi))

end IP.First
end

namespace IP

variable {k : Type} [Field k] [CharP k 2] {A : Rows k}

/-- A checked row family with a single internal highest root cannot have all
its first coefficients killed by the word. -/
theorem First.isolated {n : ℕ} {I : Finset N} {c : ℕ} {cs : List ℕ}
    (ha : Start n I A) (d : V) (hf : feasible n A d) (ht : top n I (vec c))
    (ho : ∀ b ∈ cs, pos n (vec b) ∧ ¬ inside n I (vec b))
    (hc : First.Checked n (c :: cs)) :
    ∃ r ∈ c :: cs, grade d (vec r) ≤ 1 := by
  have hz : First.total A cs = 0 := by
    clear hc
    induction cs with
    | nil => rfl
    | cons b cs ih =>
      have hb := ho b List.mem_cons_self
      rw [First.total, ha.out _ hb.1 hb.2, map_zero, zero_add]
      exact ih fun j hj => ho j (List.mem_cons_of_mem _ hj)
  by_contra! hn
  have hp : ∀ b ∈ c :: cs, pos n (vec b) := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ht.1
    · exact (ho b h).1
  have he := First.obstruction hc (First.initial ha) d hf hp hn
  rw [First.total, hz, add_zero] at he
  exact ha.lead _ ht he

set_option maxHeartbeats 900000 in
theorem targets6_necessary (ha : Start 6 J0 A) (d : V) (hf : feasible 6 A d) :
    ∃ r ∈ targets 6, grade d (vec r) ≤ 1 := by
  refine First.isolated (c := 21101000) (cs := [11101100,11111000]) ha d hf
    (top_six.mpr rfl) ?_ ?_
  · unfold pos supp inside
    decide +kernel
  · unfold First.Checked pos supp
    decide +kernel

set_option maxHeartbeats 900000 in
theorem targets7_necessary (ha : Start 7 F0 A) (d : V) (hf : feasible 7 A d) :
    ∃ r ∈ targets 7, grade d (vec r) ≤ 1 := by
  refine First.isolated (c := 21102210) (cs := [21112110,21211110]) ha d hf
    (top_seven.mpr rfl) ?_ ?_
  · unfold pos supp inside
    decide +kernel
  · unfold First.Checked pos supp
    decide +kernel

set_option maxHeartbeats 1250000 in
theorem targets8_necessary (ha : Start 8 L0 A) (d : V) (hf : feasible 8 A d) :
    ∃ r ∈ targets 8, grade d (vec r) ≤ 1 := by
  have h := First.isolated (c := 42323210) (cs := [42313211,32213321,42213221]) ha d hf
    (top_eight.mpr rfl) (by unfold pos supp inside; decide +kernel)
    (by unfold First.Checked pos supp; decide +kernel)
  norm_num [targets, grade, Fin.sum_univ_succ, vec] at h ⊢
  omega

end IP

/-! Small coweights are already feasible on the starting rows. The
first coefficient at a highest root is unchanged by an internal word. -/

namespace IP
open PowerSeries

variable {n : ℕ} {I : Finset N} {k : Type} [Field k] {A : Rows k}

theorem small_grade {d : V} (hs : small n I d) {s : D} (hp : pos n s)
    (hi : inside n I s) : grade d s ≤ 1 := by
  have hf : Set.Finite {r | pos n r ∧ inside n I r} :=
    (pos_finite n).subset fun _ h => h.1
  obtain ⟨t,hst,⟨ht,hit⟩,hm⟩ := hf.exists_le_maximal (a := s) ⟨hp,hi⟩
  have htop : top n I t := ⟨ht,hit,fun r hr hir htr => le_antisymm (hm ⟨hr,hir⟩ htr) htr⟩
  apply le_trans _ (hs _ htop)
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Int.toNat_le_toNat (hst i))

theorem small_feasible (ha : Start n I A) (d : V) (hs : small n I d) :
    feasible n A d := by
  refine ⟨[],by simp [good],?_⟩
  intro s hp
  change X ^ grade d s ∣ A.1 s
  by_cases hi : inside n I s
  · apply (pow_dvd_pow _ (small_grade hs hp hi)).trans
    rw [pow_one]
    exact Moves.X_pos ha hp
  · rw [ha.out s hp hi]
    exact dvd_zero _

theorem small_bound (n : ℕ) (I : Finset N) (hI : I ⊆ rootsys n) (d : V) (hs : small n I d) :
    ∀ i ∈ I, d i ≤ 1 := by
  intro i hi
  have hi' : inside n I (e i) := by
    intro j hj
    have hne : i ≠ j := fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    simp [e,hne]
  have he : grade d (e i) = d i := by simp [grade,e,apply_ite Int.toNat,mul_ite]
  exact he ▸ small_grade hs (Moves.e_pos (hI hi)) hi'

theorem small_congr (n : ℕ) (I : Finset N) (d d' : V) (he : ∀ i ∈ I, d i = d' i) :
    small n I d ↔ small n I d' := by
  have hg (s : D) (ht : top n I s) : grade d s = grade d' s := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [he i hi]
    · simp [Moves.subset_zero ht.1 ht.2.1 i hi]
  exact ⟨fun h s ht => (hg s ht) ▸ h s ht, fun h s ht => (hg s ht).symm ▸ h s ht⟩

private theorem top_hits {r s : D} (hp : pos n r) (hi : inside n I r) (hs : top n I s) :
    First.hits n s r = 0 := by
  have hn : ¬ ∃ i ∈ rootsys n, s - r = -e i := by
    rintro ⟨i,hi',he⟩
    have hsr : s ≤ r := by
      apply sub_nonpos.mp
      rw [he]
      exact neg_nonpos.mpr (Moves.e_pos hi').2.1
    rw [hs.2.2 r hp hi hsr,sub_self] at he
    have hh := congrFun he i
    simp [e] at hh
  simp [First.hits,hn]

private theorem top_coeff (h : First.Initial n A) {w : Word k} (hw : good n w)
    (hi : ∀ g ∈ w, inside n I g.1) {s : D} (hs : top n I s) :
    coeff 1 ((w.foldl (act n) A).1 s) = coeff 1 (A.1 s) := by
  induction w generalizing A with
  | nil => rfl
  | cons g w ih =>
    have hg := hw g List.mem_cons_self
    rw [List.foldl_cons,ih (h.act hg.2) (fun a ha => hw _ (List.mem_cons_of_mem _ ha))
      (fun a ha => hi _ (List.mem_cons_of_mem _ ha)), First.first_step h hg.1 hg.2,
      top_hits hg.1 (hi g List.mem_cons_self) hs]
    simp

theorem top_unchanged (ha : Start n I A) {w : Word k} (hw : good n w)
    (hi : ∀ g ∈ w, inside n I g.1) {s : D} (hs : top n I s) :
    coeff 1 ((w.foldl (act n) A).1 s) ≠ 0 := by
  rw [top_coeff (First.initial ha) hw hi hs]
  exact ha.lead _ hs

end IP
