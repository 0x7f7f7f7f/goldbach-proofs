import Conjectures.TriangleLogSaving.Ph05.PH5Axes
import Conjectures.TriangleLogSaving.Ph05.PH5Layout
import Conjectures.TriangleLogSaving.Ph05.PH5Matrix

/- PH5Quiet -/
section
/- SPDX-License-Identifier: Apache-2.0
   Six separation gaps each require one row from a different group.
   Their witnesses have zero response on the base kernel and on the
   four critical probes. The group labels below are computed from hit
   predicates on the actual rows, so distinct labels imply distinct rows
   without any assumption about the enumeration of candidates. -/
namespace F.PH5Quiet
open Finset
open F.PH5Merge (Rows live optimum)
open F.PH5Reduce (row allowed)
open F.PH5Clean (smallMask p3 p4 p5 p6)
open F.PH5Critical (moves vec)
open F.Separation F.Separation.GapSolve

def firstGap (f : ℕ → Bool) : ℕ :=
  if f 379 then 379 else if f 195 then 195 else if f 317 then 317 else
    if f 633 then 633 else if f 595 then 595 else 548

def markMask (m : ℕ) := firstGap fun k => checks m (bad k)
def dot (m : ℕ) (j : Fin 4) : ℤ :=
  ((List.range 171).map fun x => if m.testBit x then -PH5Critical.coord j x else PH5Critical.coord j x).sum

def idle (m k : ℕ) : Bool :=
  decide (markMask m = k ∧ PH4Dual.coeff m 0 = 0 ∧ PH4Dual.coeff m 1 = 0 ∧
    ∀ j : Fin 4, dot m j = 0)

def checked (k : ℕ) (xs : List ℕ) : Bool :=
  decide (k < 784) &&
  (allowed.all fun i => !(checks (smallMask i) (bad k)) || decide (i ∈ xs)) &&
  xs.all fun i => idle (smallMask i) k




set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem facts :
    checked 379 [4117] = true ∧ checked 195 [849] = true ∧
    checked 317 p3 = true ∧ checked 633 p4 = true ∧
    checked 595 p5 = true ∧ checked 548 p6 = true := by
  decide +kernel

open scoped Classical
set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
noncomputable def mark (C : Finset ℕ) := firstGap fun k => decide (hit C (bad k))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem mark_paint (m : ℕ) : mark (paint m) = markMask m := by
  simp only [mark,markMask,firstGap,decide_eq_true_eq,PH5Merge.hit_checks]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem eval_dot (m : ℕ) (j : Fin 4) :
    lin (paint m) (vec (PH5Critical.coord j)) = (dot m j : ℝ) := by
  have h : dot m j = ∑ x ∈ D, if m.testBit x then -PH5Critical.coord j x else PH5Critical.coord j x := by
    rw [D,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
  rw [h,Int.cast_sum]
  apply sum_congr rfl
  intro x hx
  simp only [paint,mem_filter,hx,true_and,vec]
  split <;> simp

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
def silent (C : Finset ℕ) := ¬live C ∧ ¬moves C

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem sound {m k : ℕ} (he : idle m k = true) :
    mark (paint m) = k ∧ silent (paint m) := by
  obtain ⟨tag,h₀,h₁,probe⟩ := of_decide_eq_true he
  refine ⟨(mark_paint m).trans tag,PH4Dual.passive_of_coeff m h₀ h₁,?_⟩
  rintro ⟨j,ne⟩
  exact ne (by rw [eval_dot,probe j,Int.cast_zero])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 40000000 in
theorem required {H : Rows} (ho : H ∈ optimum)
    (hl : ∀ C ∈ H, ∃ i ∈ allowed, C = row i) {k : ℕ} {xs : List ℕ}
    (he : checked k xs = true) :
    ∃ i ∈ xs, row i ∈ H ∧ mark (row i) = k ∧ silent (row i) := by
  obtain ⟨⟨bound,only⟩,data⟩ := Bool.and_eq_true_iff.mp he |>.imp_left Bool.and_eq_true_iff.mp
  have hg := (Petal.listed (mem_range.mpr (of_decide_eq_true bound))).1
  obtain ⟨test,low⟩ := mem_filter.mp hg
  have hs := (mem_filter.mp ho).2.2.2.1
  have high : 2 ≤ count (B ∪ H) (bad k) := by
    by_cases e : (bad k).1 = (bad k).2.2.1
    · exact hs.1 _ test e
    exact hs.2 _ test e
  by_contra no
  apply (not_le_of_gt low)
  apply high.trans
  apply card_le_card
  intro C hC
  obtain ⟨hm,hc⟩ := mem_filter.mp hC
  refine mem_filter.mpr ⟨?_,hc⟩
  rcases mem_union.mp hm with hb | hh
  · exact hb
  obtain ⟨i,hi,rfl⟩ := hl C hh
  have hhit := (PH5Merge.hit_checks (smallMask i) (bad k)).mpr hc
  have hx : i ∈ xs := by
    simpa only [hhit,Bool.not_true,Bool.false_or,decide_eq_true_eq] using
      (List.all_eq_true.mp only i hi)
  exact (no ⟨i,hx,hh,sound (List.all_eq_true.mp data i hx)⟩).elim

end F.PH5Quiet
end

/- PH5SplitData -/
section
/-! Local tests for the four rows outside both the six passive rows and the
four-probe projection. The integer checks use only the canonical OW05 rows. -/
namespace F.PH5Layout.SplitData
open F.PH5Clean (smallMask p3 p4 p5 p6 js)
open F.PH5Reduce (allowed)
open F.PH5Critical (probe)

def mark (i t : ℕ) := Separation.GapSolve.checks (smallMask i) (Separation.bad t)
def first : List ℕ := [106,113,721]
def second : List ℕ := [2,22,24]
def third : List ℕ := [139,140,141,143]
def fourth : List ℕ := [588,608]
def cross : List ℕ := [81,82,87]
def tasks : List ℕ := first ++ second ++ third ++ fourth ++ cross
def ports : List ℕ := [4117,849] ++ p3 ++ p4 ++ p5 ++ p6

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
theorem quiet :
    ∀ i ∈ allowed,
      ((∃ t ∈ tasks, mark i t = true) ∨ (mark i 138 = true ∧ i ≠ 25)) →
      ∀ j : Fin 4, probe (smallMask i) j = 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem silent :
    ∀ i ∈ ports, ∀ t ∈ 138 :: tasks, mark i t = false := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
set_option synthInstance.maxSize 2048 in
theorem partition :
    ∀ i ∈ allowed,
    (mark i 106 = true →
      (∀ t ∈ second ++ third ++ fourth ++ [138], mark i t = false) ∧
      ((∀ t ∈ first, mark i t = true) → i = 11 ∨ i = 12)) ∧
    (mark i 2 = true →
      (∀ t ∈ first ++ third ++ fourth ++ [138], mark i t = false) ∧
      ((∀ t ∈ second, mark i t = true) → i = 4692 ∨ i = 4693)) ∧
    (mark i 139 = true →
      (∀ t ∈ first ++ second ++ fourth ++ cross, mark i t = false) ∧
      ((∀ t ∈ third, mark i t = true) → i = 408 ∨ i = 424)) ∧
    (mark i 588 = true →
      (∀ t ∈ first ++ second ++ third ++ cross ++ [138], mark i t = false) ∧
      ((∀ t ∈ fourth, mark i t = true) → i ∈ js)) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem alignment :
    mark 11 81 = false ∧ mark 4693 81 = false ∧ mark 424 138 = false ∧
    PH5Reduce.block 24 12 12 4692 31 129 = true := by decide +kernel

end F.PH5Layout.SplitData
end

/- PH5Menu -/
section
/- The pool is strictly increasing. A follower is a later item that
   does not form a forbidden pair with the specified item. Taking
   successive followers in pool order produces lexicographic menus. -/
namespace F.PH5Layout
open F.PH5Merge (Rows)

def step (x y : ℕ) := decide (x < y ∧ (x,y) ∉ prohibited)
def followers (x : ℕ) := pool.filter (step x)

def doubleMenu := pool.flatMap fun x =>
  (followers x).flatMap fun y =>
    ((followers y).filter (step x)).map fun z => [x,y,z]

def tripleMenu := pool.flatMap fun x =>
  (followers x).map fun y => [x,y]

def specialMenu := tripleMenu.filter fun z => decide (25 ∈ z)

theorem follows {x y : ℕ} (h : fits x y) (hy : y ∈ pool) : y ∈ followers x :=
  List.mem_filter.mpr ⟨hy,decide_eq_true h⟩

theorem doubleEntry {Z : List ℕ} (h : Z.length = 3) (hp : Z.Pairwise fits)
    (hs : ∀ i ∈ Z, i ∈ pool) : Z ∈ doubleMenu := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp h
  obtain ⟨hx,hy⟩ := List.pairwise_cons.mp hp
  refine List.mem_flatMap.mpr ⟨x,hs x (by simp),List.mem_flatMap.mpr ⟨y,?_,?_⟩⟩
  · exact follows (hx y (by simp)) (hs y (by simp))
  exact List.mem_map.mpr ⟨z,List.mem_filter.mpr
    ⟨follows ((List.pairwise_cons.mp hy).1 z (by simp)) (hs z (by simp)),
      decide_eq_true (hx z (by simp))⟩,rfl⟩

theorem tripleEntry {Z : List ℕ} (h : Z.length = 2) (hp : Z.Pairwise fits)
    (hs : ∀ i ∈ Z, i ∈ pool) : Z ∈ tripleMenu := by
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp h
  exact List.mem_flatMap.mpr ⟨x,hs x (by simp),
    List.mem_map.mpr ⟨y,follows ((List.pairwise_cons.mp hp).1 y (by simp)) (hs y (by simp)),rfl⟩⟩

theorem anchorLengths : (∀ A ∈ doubles, A.length = 2) ∧
    (∀ A ∈ triples, A.length = 3) := by decide +kernel

end F.PH5Layout

open F.PH5Layout
open F.PH5Merge (Rows)

theorem F.PH5Layout.cases {H : Rows} {p : Port} {h q j : ℕ} {A Z : List ℕ}
    (sp : Split H p h q j) (gr : Groups H A Z) (r : Ready q A Z) :
    (q = 408 ∧ A ∈ doubles ∧ Z ∈ doubleMenu) ∨
    (q = 408 ∧ A ∈ triples ∧ Z ∈ tripleMenu) ∨
    (q = 424 ∧ A = [43,665,630] ∧ Z ∈ specialMenu) := by
  have len := gr.length
  rcases sp.hq with e|e
  · rcases gr.anchors with a|a
    · have la := anchorLengths.1 A a
      exact .inl ⟨e,a,doubleEntry (by omega) r.pairs gr.extras⟩
    have la := anchorLengths.2 A a
    exact .inr (.inl ⟨e,a,tripleEntry (by omega) r.pairs gr.extras⟩)
  obtain ⟨a,hz⟩ := r.fixed e
  have la : A.length = 3 := by rw [a]; rfl
  exact .inr (.inr ⟨e,a,List.mem_filter.mpr
    ⟨tripleEntry (by omega) r.pairs gr.extras,decide_eq_true hz⟩⟩)
end

/- PH5Ready -/
section
/- PH05. Nineteen forbidden pairs give an additional dependence among
   the projected measurements. Twelve further pairs have a common
   positive bisector together with two of the original rows. -/
namespace F.PH5Layout
open Finset
open F.PH5Merge (Rows optimum hit_checks)
open F.PH5Reduce (row block)
open F.PH5Clean (smallMask p3 p4 p5 p6 js)
open F.PH5Critical (reading projected detection probe lin_probe)
open F.Separation (bad gaps_eq gaps_one)
open F.Separation.GapSolve (checks)

namespace Proof
def col (x : ℕ) (i : Fin 4) := probe (smallMask x) i
def witnesses : List (ℕ × ℕ × ℕ × ℕ) :=
  [(10,3,129,31),(1,145,129,23),(16,2,129,31),(0,40,145,23)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 25000000 in
theorem exclusions :
    ∀ xy ∈ prohibited, (∀ i, col xy.1 i + col xy.2 i = 0) ∨
      ∃ w ∈ witnesses, block w.1 w.2.1 xy.1 xy.2 w.2.2.1 w.2.2.2 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem redundant :
    ∀ A ∈ doubles ++ triples, ∃ b ∈ A, ∃ a ∈ A.erase b,
      (∀ i, col b i + col a i = 0) ∨
        ∃ c ∈ A.erase b, ∀ i, col b i + (col a i + col c i) = 0 := by
  decide +kernel

theorem cancel {x y : ℕ} (v : Fin 4 → ℝ) (rel : ∀ i, col x i + col y i = 0) :
    reading (row x) v + reading (row y) v = 0 := by
  unfold reading row
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  rw [← mul_add,lin_probe,lin_probe,← Int.cast_add]
  change v i * ((col x i + col y i : ℤ) : ℝ) = 0
  rw [rel i,Int.cast_zero,mul_zero]

theorem cancel3 {x y z : ℕ} (v : Fin 4 → ℝ)
    (rel : ∀ i, col x i + (col y i + col z i) = 0) :
    reading (row x) v + (reading (row y) v + reading (row z) v) = 0 := by
  unfold reading row
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  rw [← mul_add,← mul_add,lin_probe,lin_probe,lin_probe,← Int.cast_add,← Int.cast_add]
  change v i * ((col x i + (col y i + col z i) : ℤ) : ℝ) = 0
  rw [rel i,Int.cast_zero,mul_zero]

variable {H : Rows} {A Z : List ℕ} {x y : ℕ}

theorem independent (hs : safe pos (B ∪ H)) (gr : Groups H A Z)
    (hx : x ∈ Z) (hy : y ∈ Z) (ne : x ≠ y)
    (op : ∀ i, col x i + col y i = 0) : False := by
  obtain ⟨b,hb,a,ha,rel⟩ := redundant A (List.mem_append.mpr gr.anchors)
  have bound : 4 ≤ (rows (A.erase b ++ Z.erase x)).card := by
    apply F.PH5Critical.four
    intro v hv
    have au (i : ℕ) (hi : i ∈ A.erase b) : reading (row i) v = 0 :=
      hv _ (mem_rows.mpr ⟨i,List.mem_append.mpr (.inl hi),rfl⟩)
    have zu (i : ℕ) (hi : i ∈ Z.erase x) : reading (row i) v = 0 :=
      hv _ (mem_rows.mpr ⟨i,List.mem_append.mpr (.inr hi),rfl⟩)
    apply detection hs
    rw [gr.form]
    intro C hc
    obtain ⟨i,hi,rfl⟩ := mem_rows.mp hc
    rcases List.mem_append.mp hi with hi|hi
    · by_cases e : i = b
      · subst i
        rcases rel with r|⟨c,hc,r⟩
        · simpa only [au a ha,add_zero] using cancel v r
        simpa only [au a ha,au c hc,add_zero] using cancel3 v r
      exact au i ((List.mem_erase_of_ne e).mpr hi)
    by_cases e : i = x
    · subst i
      simpa only [zu y ((List.mem_erase_of_ne ne.symm).mpr hy),add_zero] using cancel v op
    exact zu i ((List.mem_erase_of_ne e).mpr hi)
  have hh := bound.trans (List.toFinset_card_le ((A.erase b ++ Z.erase x).map row))
  rw [List.length_map,List.length_append,List.length_erase_of_mem hb,List.length_erase_of_mem hx] at hh
  have la := List.length_pos_of_mem hb
  have lz := List.length_pos_of_mem hx
  have len := gr.length
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem pairwise (ho : H ∈ optimum) (gr : Groups H A Z) : Z.Pairwise fits := by
  classical
  have sub (k : ℕ) (hk : k ∈ Z) : row k ∈ H := by
    have h : row k ∈ projected H := by
      rw [gr.form]
      exact mem_rows.mpr ⟨k,List.mem_append.mpr (.inr hk),rfl⟩
    exact (mem_filter.mp h).1
  apply gr.sorted.imp_of_mem
  intro x y hx hy lt
  refine ⟨lt,?_⟩
  intro hp
  rcases exclusions (x,y) hp with e|⟨w,_,e⟩
  · exact independent (mem_filter.mp ho).2.2.2.2 gr hx hy lt.ne e
  exact PH5Reduce.exclude ho (sub _ hx) (sub _ hy) e

def target : ℕ × ℕ × ℕ × ℕ := (12,46,92,118)
def crosses (i : ℕ) := checks (smallMask i) target
def omitted := [4117,849,11,12,4692,4693,424] ++ p3 ++ p4 ++ p5 ++ p6 ++ js ++ pool

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem special :
    bad 673 = target ∧
    (∀ i ∈ omitted, crosses i = false) ∧
    (∀ A ∈ doubles ++ triples, ∀ i ∈ A, ∀ j ∈ A,
      crosses i = true → crosses j = true → i ≠ j → A = [43,665,630]) ∧
    (∀ i ∈ [43,665,630] ++ pool, smallMask i % 2^171 = smallMask 25 % 2^171 → i = 25) := by
  decide +kernel

theorem outside (p : Port) {h j : ℕ} (hh : h = 11 ∨ h = 12) (hj : j ∈ js)
    {i : ℕ} (hi : i ∈ p.ids ++ [h,h+4681,424,j]) : i ∈ omitted := by
  simp only [Port.ids,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;>
    rcases hh with rfl|rfl <;>
    simp [omitted,p.ha,p.hb,p.hc,p.hd,hj]

variable {p : Port} {h q j : ℕ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem force (ho : H ∈ optimum) (sp : Split H p h q j) (gr : Groups H A Z)
    (hq : q = 424) : A = [43,665,630] ∧ 25 ∈ Z := by
  classical
  subst q
  have ht : target ∈ gaps := by
    rewrite [gaps_eq]
    exact mem_image.mpr ⟨673,by decide,special.1⟩
  have hz : count B target = 0 := by rw [gaps_one _ ht,ite_eq_left (show target = (12,46,92,118) from rfl)]
  have hh : 2 ≤ count (B ∪ H) target :=
    (mem_filter.mp ho).2.2.2.1.2 _ (mem_filter.mp ht).1 (by decide)
  have source (C : Finset ℕ) (hc : C ∈ B ∪ H) (hitC : hit C target) :
      ∃ i ∈ A, row i = C ∧ crosses i = true := by
    rcases mem_union.mp hc with hb|hm
    · have nz : 0 < count B target := card_pos.mpr ⟨C,mem_filter.mpr ⟨hb,hitC⟩⟩
      exact (nz.ne hz.symm).elim
    rw [sp.form,gr.form,← rows_append] at hm
    obtain ⟨i,hi,rfl⟩ := mem_rows.mp hm
    have key : crosses i = true := (hit_checks _ _).mpr hitC
    have keep : i ∉ omitted := fun he => Bool.false_ne_true ((special.2.1 _ he).symm.trans key)
    rcases List.mem_append.mp hi with hi|hi
    · exact (keep (outside p sp.hh sp.hj hi)).elim
    rcases List.mem_append.mp hi with hi|hi
    · exact ⟨i,hi,rfl,key⟩
    exact (keep (by simp only [omitted,List.mem_append,gr.extras i hi,or_true])).elim
  obtain ⟨C,hC,U,hU,ne⟩ := one_lt_card.mp hh
  obtain ⟨i,hi,rfl,ci⟩ := source C (mem_filter.mp hC).1 (mem_filter.mp hC).2
  obtain ⟨k,hk,rfl,ck⟩ := source U (mem_filter.mp hU).1 (mem_filter.mp hU).2
  have eq := special.2.2.1 A (List.mem_append.mpr gr.anchors) i hi k hk ci ck
    (fun e => ne (congrArg row e))
  refine ⟨eq,?_⟩
  have hx := sp.extra rfl
  rw [gr.form,eq] at hx
  obtain ⟨u,hu,he⟩ := mem_rows.mp hx
  have hu' : u ∈ [43,665,630] ++ pool :=
    List.mem_append.mpr ((List.mem_append.mp hu).imp_right (gr.extras u))
  have eu := special.2.2.2 _ hu' (Twin.same he)
  subst u
  exact (List.mem_append.mp hu).resolve_left (by decide)

end Proof
theorem ready {H : Rows} {p : Port} {h q j : ℕ} {A Z : List ℕ}
    (ho : H ∈ optimum) (_hl : limited H) (sp : Split H p h q j) (gr : Groups H A Z) :
    Ready q A Z :=
  ⟨Proof.pairwise ho gr, Proof.force ho sp gr⟩
end F.PH5Layout
end

/- PH5Passive -/
section
/- SPDX-License-Identifier: Apache-2.0
   The six selected rows exhaust the inactive rows of an optimal family
   with nine active rows. None contributes to the four-probe projection. -/
namespace F.PH5Layout
open Finset
open scoped Classical
open F.PH5Merge (Rows optimum act)
open F.PH5Reduce (row)
open F.PH5Quiet (silent required)




set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem of_marks {H : Rows} {p : Port}
    (hp : present H p.ids)
    (ht : (p.ids.map row).map PH5Quiet.mark = [379,195,317,633,595,548])
    (hs : ∀ i ∈ p.ids, silent (row i)) : Passive H p := by
  have all : ∀ C ∈ rows p.ids, silent C := by
    intro C hC
    obtain ⟨i,hi,rfl⟩ := mem_rows.mp hC
    exact hs i hi
  refine ⟨hp,?_,fun C hC => (all C hC).1,?_⟩
  · have nd : (p.ids.map row).Nodup := List.Nodup.of_map PH5Quiet.mark (by rw [ht]; decide)
    rw [rows,List.toFinset_card_of_nodup nd,List.length_map]
    rfl
  exact disjoint_left.mpr fun C hC hq => (all C hC).2 (mem_filter.mp hq).2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem ports_of_limited {H : Rows} (ho : H ∈ optimum)
    (hl : limited H) : ∃ p : Port, Passive H p := by
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆⟩ := PH5Quiet.facts
  obtain ⟨u,hu,uH,um,us⟩ := required ho hl g₁
  obtain ⟨v,hv,vH,vm,vs⟩ := required ho hl g₂
  obtain ⟨a,ha',aH,am,as'⟩ := required ho hl g₃
  obtain ⟨b,hb,bH,bm,bs⟩ := required ho hl g₄
  obtain ⟨c,hc,cH,cm,cs⟩ := required ho hl g₅
  obtain ⟨d,hd,dH,dm,ds⟩ := required ho hl g₆
  simp only [List.mem_singleton] at hu hv
  subst u
  subst v
  refine ⟨⟨a,b,c,d,ha',hb,hc,hd⟩,of_marks ?_ ?_ ?_⟩
  · simp only [present,Port.ids,List.forall_mem_cons]
    exact ⟨uH,vH,aH,bH,cH,dH,by simp⟩
  · simp only [Port.ids,List.map_cons,List.map_nil,um,vm,am,bm,cm,dm]
  · simp only [Port.ids,List.forall_mem_cons]
    exact ⟨us,vs,as',bs,cs,ds,by simp⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem Passive.remaining {H : Rows} {p : Port} (hp : Passive H p)
    (ho : H ∈ optimum) (ha : (act H).card = 9) : H \ rows p.ids = act H := by
  have sub : rows p.ids ⊆ H := by
    intro C hC
    obtain ⟨i,hi,rfl⟩ := mem_rows.mp hC
    exact hp.part i hi
  symm
  apply eq_of_subset_of_card_le
  · intro C hC
    obtain ⟨hh,hl⟩ := mem_filter.mp hC
    exact mem_sdiff.mpr ⟨hh,fun h => hp.inactive C h hl⟩
  have total := (mem_powersetCard.mp (mem_filter.mp ho).1).2
  apply le_of_eq
  rw [card_sdiff_of_subset sub,total,hp.size,ha]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem passive {H : Rows} (ho : H ∈ optimum) (_ha : (act H).card = 9)
    (hl : limited H) : ∃ p : Port, Passive H p :=
  ports_of_limited ho hl

end F.PH5Layout
end

/- PH5Split -/
section
/-! The six passive rows and at least five projected rows leave at most
four places. Four disjoint tests require all of these places. The remaining
tests then identify the possible indices without enumerating quadruples. -/
namespace F.PH5Layout
open Finset
open F.PH5Merge (Rows optimum act)
open F.PH5Reduce (row allowed)
open F.PH5Critical (projected)
open SplitData
open scoped Classical




set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private noncomputable def spare (H : Rows) (p : Port) :=
  H \ (rows p.ids ∪ projected H)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem mark_hit (i t : ℕ) : mark i t = true ↔ hit (row i) (Separation.bad t) :=
  PH5Merge.hit_checks _ _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem distinct {i j t : ℕ} (hi : mark i t = true) (hj : mark j t = false) :
    row i ≠ row j := by
  intro e
  have h := (mark_hit i t).mp hi
  rw [e,←mark_hit,hj] at h
  contradiction

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem needs {H : Rows} (ho : H ∈ optimum) (hl : limited H)
    {t : ℕ} (ht : t < 784) :
    ∃ i ∈ allowed, row i ∈ H ∧ mark i t = true := by
  have hs := (mem_filter.mp ho).2.2.2.1
  obtain ⟨htest,low⟩ := mem_filter.mp (Separation.Petal.listed (mem_range.mpr ht)).1
  have high : 2 ≤ count (B ∪ H) (Separation.bad t) := by
    by_cases he : (Separation.bad t).1 = (Separation.bad t).2.2.1
    · exact hs.1 _ htest he
    exact hs.2 _ htest he
  by_contra hn
  apply not_le_of_gt low
  refine high.trans (card_le_card ?_)
  intro C hC
  obtain ⟨hm,hh⟩ := mem_filter.mp hC
  refine mem_filter.mpr ⟨(mem_union.mp hm).resolve_right ?_,hh⟩
  intro he
  obtain ⟨i,hi,rfl⟩ := hl _ he
  exact hn ⟨i,hi,he,(mark_hit i t).mpr hh⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem listed_port {p : Port} {i : ℕ} (hi : i ∈ p.ids) : i ∈ ports := by
  simp only [Port.ids,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ports,p.ha,p.hb,p.hc,p.hd]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem split_hit {H : Rows} {p : Port} (ho : H ∈ optimum) (hl : limited H)
    {t : ℕ} (ht : t ∈ 138 :: tasks) :
    (∃ i ∈ allowed, row i ∈ spare H p ∧ mark i t = true) ∨
      (t = 138 ∧ row 25 ∈ projected H) := by
  have small : ∀ k ∈ 138 :: tasks, k < 784 := by decide
  obtain ⟨i,hi,hH,hmark⟩ := needs ho hl (small _ ht)
  by_cases hpr : row i ∈ projected H
  · right
    have nz : ¬((∃ k ∈ tasks, mark i k = true) ∨ (mark i 138 = true ∧ i ≠ 25)) := by
      intro hz
      obtain ⟨j,hj⟩ := (mem_filter.mp hpr).2
      apply hj
      rw [row,PH5Critical.lin_probe,quiet i hi hz j,Int.cast_zero]
    have he : t = 138 := (List.mem_cons.mp ht).resolve_right
      (fun h => nz (.inl ⟨t,h,hmark⟩))
    subst t
    have eq : i = 25 := Classical.byContradiction fun h => nz (.inr ⟨hmark,h⟩)
    exact ⟨rfl,eq ▸ hpr⟩
  left
  refine ⟨i,hi,mem_sdiff.mpr ⟨hH,?_⟩,hmark⟩
  intro hm
  obtain ⟨j,hj,he⟩ := mem_rows.mp ((mem_union.mp hm).resolve_right hpr)
  exact distinct hmark (silent _ (listed_port hj) t ht) he.symm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem required {H : Rows} {p : Port} (ho : H ∈ optimum) (hl : limited H)
    {t : ℕ} (ht : t ∈ tasks) :
    ∃ i ∈ allowed, row i ∈ spare H p ∧ mark i t = true := by
  have ne : ∀ k ∈ tasks, k ≠ 138 := by decide
  exact (split_hit ho hl (List.mem_cons_of_mem 138 ht)).resolve_right (fun e => ne _ ht e.1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem account {H : Rows} {p : Port} (hp : Passive H p) :
    rows p.ids ∪ projected H ⊆ H := by
  refine union_subset ?_ (filter_subset _ _)
  intro C hC
  obtain ⟨i,hi,rfl⟩ := mem_rows.mp hC
  exact hp.part i hi

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem count_four {H : Rows} {p : Port} (ho : H ∈ optimum)
    (hp : Passive H p) (hlow : 5 ≤ (projected H).card)
    {T : Rows} (hs : T ⊆ spare H p) (ht : T.card = 4) :
    spare H p = T ∧ (projected H).card = 5 := by
  have sz : H.card = 15 := (mem_powersetCard.mp (mem_filter.mp ho).1).2
  have eq := card_sdiff_of_subset (account hp)
  rw [card_union_of_disjoint hp.flat,hp.size,sz] at eq
  change (spare H p).card = _ at eq
  have le := card_le_card hs
  exact ⟨(eq_of_subset_of_card_le hs (by omega)).symm,by omega⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem spare_mark {H : Rows} {p : Port} {a b c d t i : ℕ}
    (hf : spare H p = {row a,row b,row c,row d}) (hi : row i ∈ spare H p)
    (hitI : mark i t = true) :
    mark a t = true ∨ mark b t = true ∨ mark c t = true ∨ mark d t = true := by
  rw [hf] at hi
  simp only [mem_insert,mem_singleton] at hi
  simp only [mark_hit] at hitI ⊢
  rcases hi with he|he|he|he
  · exact .inl (he ▸ hitI)
  · exact .inr (.inl (he ▸ hitI))
  · exact .inr (.inr (.inl (he ▸ hitI)))
  exact .inr (.inr (.inr (he ▸ hitI)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private def coveredBy (a b c d t : ℕ) : Prop :=
  mark a t = true ∨ mark b t = true ∨ mark c t = true ∨ mark d t = true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem narrow {H : Rows} (ho : H ∈ optimum) {a b c d : ℕ}
    (aH : row a ∈ H) (bH : row b ∈ H)
    (ai : a ∈ allowed) (bi : b ∈ allowed) (ci : c ∈ allowed) (di : d ∈ allowed)
    (ra : mark a 106 = true) (rb : mark b 2 = true)
    (rc : mark c 139 = true) (rd : mark d 588 = true)
    (cover : ∀ t ∈ tasks, coveredBy a b c d t) :
    (a = 11 ∨ a = 12) ∧ b = a + 4681 ∧ (c = 408 ∨ c = 424) ∧
      d ∈ PH5Clean.js ∧ (c = 424 → ¬ coveredBy a b c d 138) := by
  obtain ⟨ax,atop⟩ := (SplitData.partition a ai).1 ra
  obtain ⟨bx,btop⟩ := (SplitData.partition b bi).2.1 rb
  obtain ⟨cx,ctop⟩ := (SplitData.partition c ci).2.2.1 rc
  obtain ⟨dx,dtop⟩ := (SplitData.partition d di).2.2.2 rd
  have choicesA : a = 11 ∨ a = 12 := by
    refine atop fun t ht => ?_
    have hh := cover t (by simp [tasks,ht])
    simpa only [coveredBy,bx t (by simp [ht]),cx t (by simp [ht]),dx t (by simp [ht]),
      Bool.false_eq_true,or_false] using hh
  have choicesB : b = 4692 ∨ b = 4693 := by
    refine btop fun t ht => ?_
    have hh := cover t (by simp [tasks,ht])
    simpa only [coveredBy,ax t (by simp [ht]),cx t (by simp [ht]),dx t (by simp [ht]),
      Bool.false_eq_true,or_false,false_or] using hh
  have choicesC : c = 408 ∨ c = 424 := by
    refine ctop fun t ht => ?_
    have hh := cover t (by simp [tasks,ht])
    simpa only [coveredBy,ax t (by simp [ht]),bx t (by simp [ht]),dx t (by simp [ht]),
      Bool.false_eq_true,or_false,false_or] using hh
  have choicesD : d ∈ PH5Clean.js := by
    refine dtop fun t ht => ?_
    have hh := cover t (by simp [tasks,ht])
    simpa only [coveredBy,ax t (by simp [ht]),bx t (by simp [ht]),cx t (by simp [ht]),
      Bool.false_eq_true,false_or] using hh
  refine ⟨choicesA,?_,choicesC,choicesD,?_⟩
  · rcases choicesA with ea|ea <;> rcases choicesB with eb|eb
    · omega
    · have hh := cover 81 (by decide)
      simp only [coveredBy,ea,eb,alignment.1,alignment.2.1,cx 81 (by decide),dx 81 (by decide),
        Bool.false_eq_true,or_false] at hh
    · rw [ea] at aH
      rw [eb] at bH
      exact (PH5Reduce.exclude ho aH bH alignment.2.2.2).elim
    · omega
  intro ec
  simp only [coveredBy,ec,alignment.2.2.1,ax 138 (by decide),bx 138 (by decide),
    dx 138 (by decide),Bool.false_eq_true,or_false,not_false_eq_true]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
private theorem chosen_four {a b c d : ℕ}
    (ai : a ∈ allowed) (bi : b ∈ allowed) (ci : c ∈ allowed)
    (ra : mark a 106 = true) (rb : mark b 2 = true)
    (rc : mark c 139 = true) (rd : mark d 588 = true) :
    ({row a,row b,row c,row d} : Rows).card = 4 := by
  have ax := ((SplitData.partition a ai).1 ra).1
  have bx := ((SplitData.partition b bi).2.1 rb).1
  have cx := ((SplitData.partition c ci).2.2.1 rc).1
  exact card_eq_four.mpr ⟨row a,row b,row c,row d,
    (distinct rb (ax _ (by decide))).symm,
    (distinct rc (ax _ (by decide))).symm,
    (distinct rd (ax _ (by decide))).symm,
    (distinct rc (bx _ (by decide))).symm,
    (distinct rd (bx _ (by decide))).symm,
    (distinct rd (cx _ (by decide))).symm,rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
theorem split {H : Rows} {p : Port} (ho : H ∈ optimum) (_ha : (act H).card = 9)
    (hl : limited H) (hp : Passive H p) (hlow : 5 ≤ (projected H).card) :
    ∃ h q j, Split H p h q j := by
  obtain ⟨a,ai,am,ra⟩ := required (p := p) (t := 106) ho hl (by decide)
  obtain ⟨b,bi,bm,rb⟩ := required (p := p) (t := 2) ho hl (by decide)
  obtain ⟨c,ci,cm,rc⟩ := required (p := p) (t := 139) ho hl (by decide)
  obtain ⟨d,di,dm,rd⟩ := required (p := p) (t := 588) ho hl (by decide)
  have sub : ({row a,row b,row c,row d} : Rows) ⊆ spare H p := by
    intro C hC
    simp only [mem_insert,mem_singleton] at hC
    rcases hC with rfl|rfl|rfl|rfl
    · exact am
    · exact bm
    · exact cm
    exact dm
  obtain ⟨hf,sz⟩ := count_four ho hp hlow sub (chosen_four ai bi ci ra rb rc rd)
  have cover : ∀ t ∈ tasks, coveredBy a b c d t := by
    intro t ht
    obtain ⟨i,_,hi,hitI⟩ := required (p := p) ho hl ht
    exact spare_mark hf hi hitI
  obtain ⟨ha,hb,hc,hd,hx⟩ := narrow ho (mem_sdiff.mp am).1 (mem_sdiff.mp bm).1
    ai bi ci di ra rb rc rd cover
  refine ⟨a,c,d,ha,hc,hd,sz,?_,?_⟩
  · have pieces : spare H p = rows [a,a+4681,c,d] := by
      rw [hf,hb]
      simp [rows]
    calc
      H = (rows p.ids ∪ projected H) ∪ spare H p := (union_sdiff_of_subset (account hp)).symm
      _ = _ := by rw [pieces,rows_append,union_assoc,union_comm (projected H),←union_assoc]
  intro hc'
  rcases split_hit (p := p) (t := 138) ho hl (by decide) with ⟨i,_,hi,hi'⟩ | h
  · exact (hx hc' (spare_mark hf hi hi')).elim
  exact h.2

end F.PH5Layout
end
