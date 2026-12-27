import Conjectures.TriangleLogSaving.Ph05.PH5Foundations
import Conjectures.TriangleLogSaving.Ph05.PH5Weights

/-!
A three-piece first decomposition. Its last two disjoint pieces, labelled
43 and 441, have union 443. Keeping both measurements until total mass is
known to agree allows a subsequent substitution of the union.

The 176-index total-mass argument extends PH5Mass by adding the third piece.
-/
namespace F.PH5Support.Triple
open Finset
open scoped Classical

def leaves (k : Fin 4) : Finset ℕ :=
  ![{165,166,167,168,169,170,175},{140,141,142,143,144,171},
    {39,43,52,54,76,80,92,96,172},{117,118,119,174}] k
def block (k : Fin 4) := insert (root k) (leaves k)
def mult (k : Fin 4) : ℕ := ![6,5,8,3] k

theorem data : ∀ k : Fin 4, 0 < mult k ∧ root k ∈ range 26 ∧
    (∀ i ∈ leaves k, 26 ≤ i) ∧ (∀ i ∈ block k, i ∈ range 176) ∧
    (∀ j : Fin 4, ∀ i ∈ block k, i ∈ block j → k = j) := by
  decide +kernel

noncomputable def affected (z : ℕ → ℝ) := (range 176).filter fun i => z i ≠ 0

theorem total_zero {z : ℕ → ℝ} {T : ℝ}
    (size : (affected z).card ≤ 4)
    (large : ∑ i ∈ range 26, z i = 20 * T)
    (part : ∀ k, ∑ i ∈ leaves k, z i = z (root k) + mult k * T) :
    T = 0 := by
  by_contra nt
  have sq : 0 < T * T := mul_self_pos.mpr nt
  obtain ⟨a,ha,pa⟩ : ∃ a ∈ range 26, 0 < z a * T := by
    by_contra! hn
    have e := sum_nonpos hn
    rw [← sum_mul,large,mul_assoc] at e
    exact (not_lt.mpr e) (mul_pos (by norm_num) sq)
  have witnesses : ∀ k : Fin 4, ∃ b ∈ block k, z b ≠ 0 ∧ a ≠ b := by
    intro k
    by_cases h : z (root k) * T < 0
    · refine ⟨root k,mem_insert_self _ _,?_,?_⟩
      · intro e
        rw [e,zero_mul] at h
        exact lt_irrefl _ h
      · intro e
        rw [e] at pa
        exact (not_lt.mpr pa.le) h
    have nz : ∑ i ∈ leaves k, z i ≠ 0 := by
      intro e
      have p : 0 < (mult k : ℝ) * (T * T) :=
        mul_pos (by exact_mod_cast (data k).1) sq
      have f := congrArg (fun x : ℝ => x * T) ((part k).symm.trans e)
      change (z (root k) + mult k * T) * T = 0 * T at f
      rw [add_mul,mul_assoc,zero_mul] at f
      exact (not_lt.mpr (le_of_eq f)) (add_pos_of_nonneg_of_pos (le_of_not_gt h) p)
    obtain ⟨b,hb,q⟩ := exists_ne_zero_of_sum_ne_zero nz
    refine ⟨b,mem_insert_of_mem hb,q,?_⟩
    exact ne_of_lt (lt_of_lt_of_le (mem_range.mp ha) ((data k).2.2.1 b hb))
  choose f hf hn he using witnesses
  have inj : Function.Injective f := by
    intro j k h
    exact (data j).2.2.2.2 k _ (hf j) (h.symm ▸ hf k)
  have sub : insert a (univ.image f) ⊆ affected z := by
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact mem_filter.mpr ⟨mem_range.mpr (lt_trans (mem_range.mp ha) (by decide)),
        fun e => (ne_of_gt pa) (by rw [e,zero_mul])⟩
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(data k).2.2.2.1 _ (hf k),hn k⟩
  have na : a ∉ univ.image f := by
    intro h
    obtain ⟨k,_,e⟩ := mem_image.mp h
    exact he k e.symm
  have bad := (card_le_card sub).trans size
  rw [card_insert_of_notMem na,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bad
  exact (by decide : ¬4 + 1 ≤ 4) bad

theorem thin_indexed {A : ℕ → Finset ℕ} {M : Finset (Finset ℕ)}
    {w v : ℕ → ℝ} {C : Finset ℕ} (hf : free M) (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v)
    (sub : ∀ i ∈ range 176, A i ∈ M)
    (hi : Set.InjOn A (↑(range 176) : Set ℕ)) :
    (affected (fun i => lin (A i) w - lin (A i) v)).card ≤ 4 := by
  let z := fun i => lin (A i) w - lin (A i) v
  have incl : (affected z).image A ⊆ M.filter fun U => lin U w ≠ lin U v := by
    intro U hU
    obtain ⟨i,h,rfl⟩ := mem_image.mp hU
    obtain ⟨hh,hn⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨sub i hh,sub_ne_zero.mp hn⟩
  have bound := (card_le_card incl).trans (thin hf hw hv he)
  rw [card_image_of_injOn (hi.mono (show (↑(affected z) : Set ℕ) ⊆ ↑(range 176)
    from fun _ h => (mem_filter.mp h).1))] at bound
  exact bound

def mask (i : ℕ) : ℕ :=
  if i = 169 then em 43 else if i = 175 then em 441 else PH5Support.mask 2 i
def row (i : ℕ) := paint (mask i)
def sign (i x : ℕ) : ℤ := if (mask i).testBit x then -1 else 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem distinct : ∀ i ∈ range 176, ∀ j ∈ range 176,
    mask i % 2^171 = mask j % 2^171 → i = j := by
  decide +kernel

theorem injective : Set.InjOn row (↑(range 176) : Set ℕ) :=
  fun i hi j hj e => distinct i hi j hj (Twin.same e)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem signs : ∀ x ∈ D, (∑ i ∈ range 26, sign i x) = 20 ∧
    ∀ k, (∑ i ∈ leaves k, sign i x) = sign (root k) x + mult k := by
  decide +kernel

theorem expand (i : ℕ) (w : ℕ → ℝ) :
    lin (row i) w = ∑ x ∈ D, (sign i x : ℝ) * w x := by
  apply sum_congr rfl
  intro x hx
  simp only [row,paint,mem_filter,hx,true_and,sign]
  split <;> simp

noncomputable def z (w v : ℕ → ℝ) (i : ℕ) :=
  lin (row i) w - lin (row i) v
theorem sum_over (s : Finset ℕ) (w v : ℕ → ℝ) :
    ∑ i ∈ s, z w v i =
      ∑ x ∈ D, ((∑ i ∈ s, sign i x : ℤ) : ℝ) * (w x - v x) := by
  simp only [z,expand,← sum_sub_distrib,← mul_sub,Int.cast_sum,sum_mul]
  rw [sum_comm]

theorem first26 (w v : ℕ → ℝ) :
    ∑ i ∈ range 26, z w v i = 20 * total w v := by
  rw [sum_over,total,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(signs x hx).1]
  norm_num

theorem parts (w v : ℕ → ℝ) (k : Fin 4) :
    ∑ i ∈ leaves k, z w v i = z w v (root k) + mult k * total w v := by
  rw [sum_over,z,expand,expand,total,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [(signs x hx).2 k,Int.cast_add,Int.cast_natCast,add_mul,mul_sub]

variable {M : Finset (Finset ℕ)} {w v : ℕ → ℝ} {C : Finset ℕ}

theorem equal_mass (hf : free M) (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v) (sub : ∀ i ∈ range 176, row i ∈ M) :
    total w v = 0 :=
  total_zero (thin_indexed hf hw hv he sub injective) (first26 w v) (parts w v)

theorem parts_to_core {M : Finset (Finset ℕ)} (base : B ⊆ M)
    (sub : ∀ i ∈ [43,441,630,4117,849,408,4690], Choices.row i ∈ M) :
    ∀ i ∈ range 176, row i ∈ M := by
  have h : ∀ i ∈ range 176, 169 ≤ i →
      ∃ t ∈ [43,441,630,4117,849,408,4690], mask i = Choices.mask t := by
    decide +kernel
  intro i hi
  by_cases ht : i < 169
  · apply base
    rw [B,← Twin.deck,image_image]
    refine mem_image.mpr ⟨i,mem_range.mpr ht,?_⟩
    rw [row,mask,ite_eq_right (by omega),ite_eq_right (by omega),PH5Support.mask,ite_eq_left ht]
    rfl
  obtain ⟨j,hj,e⟩ := h i hi (by omega)
  rw [row,e]
  exact sub j hj

theorem combine {w v : ℕ → ℝ} (ht : total w v = 0) :
    PH5Support.z 2 w v 169 =
      (lin (paint (em 43)) w - lin (paint (em 43)) v) +
      (lin (paint (em 441)) w - lin (paint (em 441)) v) := by
  have h : ∀ x ∈ D, PH5Support.sign 2 169 x + 1 = sign 169 x + sign 175 x := by
    decide +kernel
  have e : PH5Support.z 2 w v 169 + total w v = z w v 169 + z w v 175 := by
    unfold PH5Support.z z total
    rw [PH5Support.expand,PH5Support.expand,expand,expand,expand,expand,
      ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have eq := congrArg (fun n : ℤ => (n : ℝ)) (h x hx)
    simp only [Int.cast_add,Int.cast_one] at eq
    rw [← mul_sub,← mul_sub,← mul_sub,← add_mul,← eq,add_mul,one_mul]
  rw [ht,add_zero] at e
  exact e

end F.PH5Support.Triple

namespace F.PH5Support

def extraList : List ℕ := [2,4,8,9,13,14,15,17,18,19,20,23,25,27,32,54,55,62,63,67,
  86,87,96,101,109,110,111,126,156,157,192,193,255,292,293,312,313,482]

namespace SplitFirst
open Finset
open scoped Classical

def choices : Finset ℕ := {43,441}
def other (k : ℕ) := if k = 43 then 441 else 43
def witnessMask (k i : ℕ) := if i = 169 then em (other k) else atMask 2 i
def whole (k : ℕ) := pool (insert k extraList.toFinset)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
theorem transfer : ∀ k ∈ choices, ∀ i ∈ whole k, ∀ j ∈ whole k,
    (witnessMask k i % 2^171 = witnessMask k j % 2^171 → i = j) ∧
    (TQuad.adj (witnessMask k i) (witnessMask k j) = true →
      TQuad.adj (atMask 2 i) (atMask 2 j) = true) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem labels : ∀ i ∈ insert 43 (insert 441 extraList.toFinset),
    em i = Choices.mask i := by decide +kernel

end SplitFirst
end F.PH5Support


/-!
The row labelled 443 is represented by a nonzero one of 43 and 441
whenever it changes. Place the other piece among the extra rows.
The representation is injective and preserves adjacency on the original
support. A four-element bound and the single erasure thus carry across.
-/
namespace F.PH5Support
open Finset
open scoped Classical
namespace SplitFirst

variable {M : Finset (Finset ℕ)} {w v : ℕ → ℝ} {C : Finset ℕ}
    {k : ℕ} {q : Finset ℕ}

theorem witness_sub (hk : k ∈ choices)
    (sq : q ⊆ insert k extraList.toFinset)
    (fixed : ∀ i ∈ range 176, Triple.row i ∈ M)
    (extra : ∀ i ∈ q, Choices.row i ∈ M) :
    ∀ i ∈ pool q, paint (witnessMask k i) ∈ M := by
  intro i hi
  rcases mem_union.mp hi with hs | ht
  · have li := mem_range.mp hs
    by_cases he : i = 169
    · subst i
      rcases mem_insert.mp hk with e|e
      · rw [e]
        exact fixed 175 (by decide)
      rw [mem_singleton.mp e]
      exact fixed 169 (by decide)
    have he' : i ≠ 175 := by omega
    have h := fixed i (mem_range.mpr (by omega))
    rw [Triple.row,Triple.mask,ite_eq_right he,ite_eq_right he'] at h
    rwa [witnessMask,ite_eq_right he,atMask,ite_eq_left li]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  have lab : x ∈ insert 43 (insert 441 extraList.toFinset) := by
    rcases mem_insert.mp (sq hx) with rfl|ht
    · rcases mem_insert.mp hk with e|e
      · exact mem_insert.mpr (.inl e)
      exact mem_insert_of_mem (mem_insert.mpr (.inl (mem_singleton.mp e)))
    exact mem_insert_of_mem (mem_insert_of_mem ht)
  rw [witnessMask,ite_eq_right (by omega),atMask,ite_eq_right (by omega),
    Nat.add_sub_cancel_left,labels x lab]
  exact extra x hx

theorem lifted (hf : free M) (hw : pos w) (hv : pos v)
    (he : same (M.erase C) w v) (ht : total w v = 0)
    (hk : k ∈ choices) (sq : q ⊆ insert k extraList.toFinset)
    (sub : ∀ i ∈ pool q, paint (witnessMask k i) ∈ M)
    (pick : z 2 w v 169 ≠ 0 →
      lin (paint (em (other k))) w ≠ lin (paint (em (other k))) v) :
    Pattern 2 q (affected (z 2 w v)) (changedExtras q w v) := by
  let s := affected (z 2 w v)
  let t := changedExtras q w v
  let A := fun i => paint (witnessMask k i)
  have hs : s ⊆ range 175 := filter_subset _ _
  have st : positions s t ⊆ pool q := fun _ h => (changed_at h).1
  have inc : pool q ⊆ whole k := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_union_left _ h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image_of_mem _ (sq hx))
  have hi : Set.InjOn A (↑(pool q) : Set ℕ) :=
    fun i imem j jmem eq => (transfer k hk i (inc imem) j (inc jmem)).1 (Twin.same eq)
  have nz (i : ℕ) (hit : i ∈ positions s t) : lin (A i) w ≠ lin (A i) v := by
    have hn := (changed_at hit).2
    by_cases h : i = 169
    · subst i
      rw [atMask,ite_eq_left (by decide)] at hn
      exact pick (sub_ne_zero.mpr hn)
    have e : witnessMask k i = atMask 2 i := ite_eq_right h
    exact Eq.mpr (congrArg (fun m => lin (paint m) w ≠ lin (paint m) v) e) hn
  refine pattern_of_clique hs (filter_subset _ _) ?_ (residual_of_total 2 ht) ?_
  swap
  · have except : ∃ e : ℕ, ∀ i ∈ pool q, i ≠ e → A i ≠ C := by
      by_cases found : ∃ i ∈ pool q, A i = C
      · obtain ⟨e,emem,rfl⟩ := found
        exact ⟨e,fun _ imem ne eq => ne (hi imem emem eq)⟩
      exact ⟨0,fun i imem _ eq => found ⟨i,imem,eq⟩⟩
    obtain ⟨e,ex⟩ := except
    have bal (i : ℕ) (h : i ∈ positions s t) (ne : i ≠ e) :
        lin (A i) (fun x => w x + v x) = 0 := by
      have mem := st h
      exact balanced (he _ (mem_erase.mpr ⟨ex i mem ne,sub _ mem⟩))
        (sub_ne_zero.mpr (nz i h))
    refine ⟨e,?_⟩
    intro i i' j j' ni nj ij
    apply (transfer k hk i (inc (st i')) j (inc (st j'))).2
    exact TQuad.adj_ok (fun x hx => add_pos (hw x hx) (hv x hx)) (bal i i' ni) (bal j j' nj)
      (fun h => ij (hi (st i') (st j') h))
  have incl : (positions s t).image A ⊆ M.filter (fun U => lin U w ≠ lin U v) := by
    intro U hU
    obtain ⟨i,h,rfl⟩ := mem_image.mp hU
    exact mem_filter.mpr ⟨sub _ (st h),nz i h⟩
  have n := (card_le_card incl).trans (thin hf hw hv he)
  have inj : Set.InjOn A (↑(positions s t) : Set ℕ) := hi.mono st
  rw [card_image_of_injOn inj,positions_size hs] at n
  exact n

end SplitFirst

open SplitFirst

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem safe_three {M : Finset (Finset ℕ)} {y z v : ℕ} {c : ℕ → ℕ → ℤ}
    (hf : free M) (hy : y ∈ extraList) (hz : z ∈ extraList) (hv : v ∈ extraList)
    (co : Coordinates 2 {43,y,z,v} c) (co' : Coordinates 2 {441,y,z,v} c)
    (r : Reject 2 {43,y,z,v} c) (r' : Reject 2 {441,y,z,v} c)
    (base : B ⊆ M) (sub : ∀ i ∈ [43,441,630,4117,849,408,4690,y,z,v], Choices.row i ∈ M) :
    safe pos M := by
  have fix : ∀ i ∈ range 176, Triple.row i ∈ M := by
    apply Triple.parts_to_core base
    intro i hi
    apply sub
    exact List.mem_append_left [y,z,v] hi
  intro C _ w u hw hu he
  have ht := Triple.equal_mass hf hw hu he fix
  have res := residual_of_total 2 ht
  have extra (k : ℕ) (hk : k ∈ choices) :
      ∀ i ∈ ({k,y,z,v} : Finset ℕ), Choices.row i ∈ M := by
    intro i hi
    apply sub
    rcases mem_insert.mp hi with e|e
    · rcases mem_insert.mp hk with hk|hk
      · exact List.mem_cons.mpr (.inl (e.trans hk))
      exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (e.trans (mem_singleton.mp hk)))))
    have he' : i ∈ [y,z,v] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false,mem_insert,mem_singleton] using e
    exact List.mem_append_right [43,441,630,4117,849,408,4690] he'
  have sq (k : ℕ) : ({k,y,z,v} : Finset ℕ) ⊆ insert k extraList.toFinset := by
    intro i hi
    simp only [mem_insert,mem_singleton,List.mem_toFinset] at hi ⊢
    rcases hi with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr hy
    · exact .inr hz
    exact .inr hv
  by_cases h : lin (paint (em 441)) w ≠ lin (paint (em 441)) u
  · have hk : 43 ∈ choices := by decide
    exact equal_of_pattern co r
      (lifted hf hw hu he ht hk (sq 43)
        (witness_sub hk (sq 43) fix (extra 43 hk)) (fun _ => h)) res
  have hk : 441 ∈ choices := by decide
  apply equal_of_pattern co' r' _ res
  apply lifted hf hw hu he ht hk (sq 441) (witness_sub hk (sq 441) fix (extra 441 hk))
  intro hn
  change lin (paint (em 43)) w ≠ lin (paint (em 43)) u
  intro eq
  apply hn
  rw [Triple.combine ht,eq,not_ne_iff.mp h,sub_self,sub_self,add_zero]

end F.PH5Support
